import RTS.Accuracy.BiasSize.PoissonUniqueGaussian

/-!
# Targets that are not log-concave (paper: text after `prop:bias-size`)

`perturb`: if `W` takes values in `[a, b]`, a Poincaré constant `lam` of `exp (-U)` gives `lam * exp (a - b)` for `exp (-(U + W))`.
`bounded_target`: a Gaussian prior with precision `lam` and a negative log-likelihood with values in `[a, b]` satisfy the hypotheses of
`HypoSize` with the Poincaré constant `lam * exp (a - b)`.
`flip_size`: logistic regression in which each label is replaced by a fair coin flip with probability `ε`. With `c = log (2 / ε - 1)`
the negative log-likelihood of one label is `log (1 + exp (-t)) - log (1 + exp (-(t + c)))` up to a constant (`flip_prob`) and lies in
`[0, c]`. `flip_neg`: this posterior need not be log-concave.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.HypoFlip

open KineticRefresh StepExpansion StepSplitting BiasFormula BatchVar HypoBoch HypoGrad HypoSize
open ChainBounds (Force)
open CutSharp (pp BD)
open LogisticBias (err score loss)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### A bounded change of the potential -/

section perturb
variable {U W : E → ℝ} {a b : ℝ}

/-- The means under the two laws. `Z` is the ratio of the normalizing constants. -/
theorem compare (P : IsProbabilityMeasure (volume.tilted fun x : E => -U x)) (cW : Continuous W) (hW : ∀ x, a ≤ W x ∧ W x ≤ b) :
    ∃ Z, 0 < Z ∧ ∀ F : E → ℝ, (∀ x, 0 ≤ F x) → Integrable F (volume.tilted fun x : E => -U x) →
      Z * ∫ x, F x ∂(volume.tilted fun x : E => -(U x + W x)) ≤ exp (-a) * ∫ x, F x ∂(volume.tilted fun x : E => -U x) ∧
      exp (-b) * ∫ x, F x ∂(volume.tilted fun x : E => -U x) ≤ Z * ∫ x, F x ∂(volume.tilted fun x : E => -(U x + W x)) := by
  have hf : Integrable (fun x : E => exp (-U x)) volume := by
    by_contra hn
    have := P.measure_univ
    rw [tilted_of_not_integrable hn] at this
    simp at this
  have e : (volume.tilted fun x : E => -(U x + W x)) = (volume.tilted fun x : E => -U x).tilted fun x => -W x := by
    rw [tilted_tilted hf]
    congr 1; funext x; simp only [Pi.add_apply]; ring
  have me : ∀ F : E → ℝ, Integrable F (volume.tilted fun x : E => -U x) →
      Integrable (fun x => exp (-W x) * F x) (volume.tilted fun x : E => -U x) := fun F iF =>
    iF.bdd_mul (c := exp (-a)) cW.neg.rexp.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr (neg_le_neg (hW x).1))
  have iE : Integrable (fun x => exp (-W x)) (volume.tilted fun x : E => -U x) := by
    have := me (fun _ => 1) (integrable_const _)
    simp only [mul_one] at this; exact this
  have Z0 : 0 < ∫ x, exp (-W x) ∂(volume.tilted fun x : E => -U x) := by
    refine (exp_pos (-b)).trans_le ?_
    have k : ∫ _ : E, exp (-b) ∂(volume.tilted fun x : E => -U x) ≤ ∫ x, exp (-W x) ∂(volume.tilted fun x : E => -U x) :=
      integral_mono (integrable_const _) iE fun x => exp_le_exp.mpr (neg_le_neg (hW x).2)
    rwa [integral_const, probReal_univ, one_smul] at k
  refine ⟨_, Z0, fun F F0 iF => ?_⟩
  have k : (∫ x, exp (-W x) ∂(volume.tilted fun x : E => -U x)) * ∫ x, F x ∂(volume.tilted fun x : E => -(U x + W x)) =
      ∫ x, exp (-W x) * F x ∂(volume.tilted fun x : E => -U x) := by
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ x, exp (-W x) ∂(volume.tilted fun x : E => -U x) := ⟨_, rfl⟩
    rw [← hZ] at Z0 ⊢
    have q : ∫ x, F x ∂((volume.tilted fun x : E => -U x).tilted fun x => -W x) =
        ∫ x, (exp (-W x) / Z) * F x ∂(volume.tilted fun x : E => -U x) := by
      rw [hZ]; exact integral_tilted (fun x => -W x) F
    have q2 : ∀ x, Z * (exp (-W x) / Z * F x) = exp (-W x) * F x := fun x => by
      rw [← mul_assoc, mul_div_cancel₀ _ Z0.ne']
    rw [e, q, ← integral_const_mul]
    simp only [q2]
  rw [k, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono (me F iF) (iF.const_mul _) fun x => mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (hW x).1)) (F0 x),
    integral_mono (iF.const_mul _) (me F iF) fun x => mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (hW x).2)) (F0 x)⟩

/-- **The Poincaré constant after a bounded change of the potential.** -/
theorem perturb (P : IsProbabilityMeasure (volume.tilted fun x : E => -U x))
    (P' : IsProbabilityMeasure (volume.tilted fun x : E => -(U x + W x))) (cW : Continuous W) (hW : ∀ x, a ≤ W x ∧ W x ≤ b)
    {lam : ℝ} (l0 : 0 < lam) {g : E → ℝ} {G : E → ℝ} (G0 : ∀ x, 0 ≤ G x) (mg : MemLp g 2 (volume.tilted fun x : E => -U x))
    (mg' : MemLp g 2 (volume.tilted fun x : E => -(U x + W x))) (iG : Integrable G (volume.tilted fun x : E => -U x))
    (pc : ∫ x, (g x - ∫ y, g y ∂volume.tilted fun x : E => -U x) ^ 2 ∂(volume.tilted fun x : E => -U x) ≤
      (∫ x, G x ∂volume.tilted fun x : E => -U x) / lam) :
    ∫ x, (g x - ∫ y, g y ∂volume.tilted fun x : E => -(U x + W x)) ^ 2 ∂(volume.tilted fun x : E => -(U x + W x)) ≤
      (∫ x, G x ∂volume.tilted fun x : E => -(U x + W x)) / (lam * exp (a - b)) := by
  obtain ⟨Z, Z0, h⟩ := compare P cW hW
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ y, g y ∂volume.tilted fun x : E => -U x := ⟨_, rfl⟩
  rw [← hc] at pc
  have h1 := (h (fun x => (g x - c) ^ 2) (fun x => sq_nonneg _) (mem_center mg c).integrable_sq).1
  have h2 := (h G G0 iG).2
  have k := center (mem_center mg' c)
  have k2 : ∀ x, g x - c - ∫ y, (g y - c) ∂(volume.tilted fun x : E => -(U x + W x)) =
      g x - ∫ y, g y ∂volume.tilted fun x : E => -(U x + W x) := fun x => by
    rw [integral_sub (mg'.integrable (by norm_num)) (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]; ring
  simp only [k2] at k
  obtain ⟨V', hV'⟩ : ∃ V', V' = ∫ x, (g x - ∫ y, g y ∂volume.tilted fun x : E => -(U x + W x)) ^ 2
    ∂(volume.tilted fun x : E => -(U x + W x)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ x, G x ∂(volume.tilted fun x : E => -U x) := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = ∫ x, G x ∂(volume.tilted fun x : E => -(U x + W x)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ x, (g x - c) ^ 2 ∂(volume.tilted fun x : E => -(U x + W x)) := ⟨_, rfl⟩
  rw [← hV'] at k ⊢
  rw [← hA] at pc h2
  rw [← hA'] at h2 ⊢
  rw [← hM] at k h1
  have kM : V' ≤ M := by rw [k]; linarith [sq_nonneg (∫ y, (g y - c) ∂(volume.tilted fun x : E => -(U x + W x)))]
  rw [le_div_iff₀ (by positivity)]
  have s1 : Z * V' ≤ exp (-a) * (A / lam) :=
    (mul_le_mul_of_nonneg_left kM Z0.le).trans (h1.trans (mul_le_mul_of_nonneg_left pc (exp_pos _).le))
  have s2 : exp (-a) * (A / lam) * (lam * exp (a - b)) = exp (-b) * A := by
    rw [show exp (-b) = exp (-a) * exp (a - b) by rw [← exp_add]; congr 1; ring]; field_simp
  have s3 : Z * (V' * (lam * exp (a - b))) ≤ Z * A' := by
    calc Z * (V' * (lam * exp (a - b))) = Z * V' * (lam * exp (a - b)) := by ring
      _ ≤ exp (-a) * (A / lam) * (lam * exp (a - b)) := by gcongr
      _ = exp (-b) * A := s2
      _ ≤ _ := h2
  exact le_of_mul_le_mul_left s3 Z0

variable {ι : Type*} [Fintype ι]

/-- **A Gaussian prior and a bounded negative log-likelihood** `∑ l i` with values in `[a, b]`: the Poincaré constant is
`lam * exp (a - b)`. -/
theorem bounded_target {l : ι → E → ℝ} {r : ι → E → E} (hl : ∀ i, ContDiff ℝ ∞ (l i)) (hr : ∀ i, BD (r i))
    (gr : ∀ i x w, fderiv ℝ (l i) x w = -⟪r i x, w⟫) {lam η : ℝ} (l0 : 0 < lam) (hb : ∀ x, a ≤ ∑ i, l i x ∧ ∑ i, l i x ≤ b)
    (lo : ∀ x w, η * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ (LogisticBias.full r lam) x w, w⟫) :
    Target (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (LogisticBias.full r lam) η (lam * exp (a - b)) := by
  have bP : BD fun x => ∑ i, r i x := BD.sum fun i _ => hr i
  obtain ⟨S, hS⟩ := LogisticBias.force bP lam
  obtain ⟨ζ, hζ⟩ := LogisticBias.inward bP l0
  obtain ⟨g1, g2⟩ := full_grad hl gr lam
  have T := HypoEq.gauss_target (E := E) l0
  obtain ⟨S', hS'⟩ := T.force
  obtain ⟨α, ζ', α0, inw⟩ := T.inward
  have P := GrowTheorem.prd_space one_pos T.smooth T.grad hS' α0 inw
  have P' := GrowTheorem.prd_space one_pos g1 g2 hS (half_pos l0) hζ
  have e : (fun x : E => -(∑ i, l i x + lam / 2 * ‖x‖ ^ 2)) = fun x : E => -(lam / 2 * ‖x‖ ^ 2 + ∑ i, l i x) := by
    funext x; ring
  refine ⟨g1, g2, ⟨S, hS⟩, ⟨_, ζ, half_pos l0, hζ⟩, lo, by positivity, fun g hg => ?_⟩
  have m1 := mem1 ExplSize.quadN P hg.1
  have m2 := mem1 ExplSize.quadN P' hg.1
  have p0 := P.prob
  have p1 := P'.prob
  rw [e] at m2 p1 ⊢
  exact perturb p0 p1 (ContDiff.sum fun i _ => hl i).continuous hb l0 (fun x => sq_nonneg _) m1 m2
    (int1 P (F := fun x => ‖fderiv ℝ g x‖ ^ 2) (d2_sc ExplSize.quadN.nonneg hg)) (T.poinc g hg)

end perturb

/-! ### Logistic regression with label noise -/

section flip

/-- The negative log-likelihood of one label, up to a constant. -/
noncomputable def fl (c : ℝ) (a : E) (y : ℝ) (x : E) : ℝ := loss a y x - log (1 + exp (-(y * ⟪a, x⟫ + c)))

/-- Its score. -/
noncomputable def fs (c : ℝ) (a : E) (y : ℝ) (x : E) : E := score a y x - (sigmoid (-(y * ⟪a, x⟫ + c)) * y) • a

/-- **The model.** With probability `ε` the label is a fair coin flip, and else it has the logistic probability `sigmoid t`. -/
theorem flip_prob {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (t : ℝ) : ε / 2 + (1 - ε) * sigmoid t =
    (1 - ε / 2) * exp (-(log (1 + exp (-t)) - log (1 + exp (-(t + log (2 / ε - 1)))))) := by
  have q : 0 < 2 / ε - 1 := by rw [sub_pos, lt_div_iff₀ h0]; linarith
  have e : exp (-(t + log (2 / ε - 1))) = exp (-t) / (2 / ε - 1) := by rw [neg_add, exp_add, exp_neg (log _), exp_log q]; rfl
  rw [neg_sub, exp_sub, exp_log (by positivity), exp_log (by positivity), e, sigmoid]
  have := exp_pos (-t)
  have q2 : 2 / ε - 1 = (2 - ε) / ε := by field_simp
  have q3 : 0 < 2 - ε := by linarith
  rw [q2]; field_simp; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The negative log-likelihood of one label lies in `[0, c]`. -/
theorem fl_range {c : ℝ} (c0 : 0 ≤ c) (a : E) (y : ℝ) (x : E) : 0 ≤ fl c a y x ∧ fl c a y x ≤ c := by
  obtain ⟨t, ht⟩ : ∃ t, t = y * ⟪a, x⟫ := ⟨_, rfl⟩
  have p := exp_pos (-t)
  have p2 := exp_pos (-(t + c))
  have e : exp (-(t + c)) * exp c = exp (-t) := by rw [← exp_add]; congr 1; ring
  have o : 1 ≤ exp c := one_le_exp c0
  rw [fl, loss, ← ht]
  constructor
  · rw [sub_nonneg]
    refine log_le_log (by positivity) ?_
    nlinarith
  · rw [_root_.sub_le_iff_le_add, ← log_exp c, ← log_mul (exp_pos _).ne' (by positivity), log_exp]
    refine log_le_log (by positivity) ?_
    nlinarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fs_bd (c : ℝ) (a : E) (y : ℝ) : BD (fs c a y) := by
  have b1 : BD fun t : ℝ => sigmoid (-(t + c)) := by
    refine ⟨contDiff_sigmoid.of_le le_top |>.comp (contDiff_id.add contDiff_const).neg, fun k => ?_⟩
    obtain ⟨C, hC⟩ := LogisticBias.bd_sigmoid.2 k
    refine ⟨C, fun t => ?_⟩
    have e := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun u : ℝ => sigmoid (-u)) k c t
    rw [e, show (fun u : ℝ => sigmoid (-u)) = sigmoid ∘ (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) from rfl,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    exact hC _
  have b2 := LogisticBias.bd_comp b1 (y • innerSL ℝ a)
  have b3 := b2.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (y • a))
  refine (LogisticBias.score_bd a y).sub ?_
  refine cast (congrArg BD (funext fun x => ?_)) b3
  simp [smul_smul]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem fl_smooth (c : ℝ) (a : E) (y : ℝ) : ContDiff ℝ ∞ (fl c a y) := by
  refine (LogisticBias.loss_smooth a y).sub ?_
  refine ContDiff.log ?_ fun x => by positivity
  exact contDiff_const.add (((contDiff_const.mul (innerSL ℝ a).contDiff).add contDiff_const).neg.exp)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem lin_fd (c : ℝ) (a : E) (y : ℝ) (x : E) : HasFDerivAt (fun x => -(y * ⟪a, x⟫ + c)) (-(y • innerSL ℝ a)) x :=
  (((innerSL ℝ a).hasFDerivAt.const_mul y).add_const c).neg

omit [MeasurableSpace E] [BorelSpace E] in
theorem fl_grad (c : ℝ) (a : E) (y : ℝ) (x w : E) : fderiv ℝ (fl c a y) x w = -⟪fs c a y x, w⟫ := by
  have h2 := ((lin_fd c a y x).exp.const_add 1).log (by positivity)
  have h1 := ((LogisticBias.loss_smooth a y).differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (fl c a y) _ x := h1.sub h2
  rw [h.fderiv, _root_.sub_apply, LogisticBias.loss_grad, fs, inner_sub_left, real_inner_smul_left, sigmoid, neg_neg]
  simp only [_root_.smul_apply, _root_.neg_apply, innerSL_apply_apply, smul_eq_mul]
  have p := exp_pos (y * ⟪a, x⟫ + c)
  rw [exp_neg]; field_simp; ring

/-- The slope of the sigmoid. -/
noncomputable def sl (t : ℝ) : ℝ := sigmoid t * (1 - sigmoid t)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The second derivative of the negative log-likelihood of one label. -/
theorem fs_deriv (c : ℝ) (a : E) (y : ℝ) (x w : E) : -⟪fderiv ℝ (fs c a y) x w, w⟫ =
    (sl (-(y * ⟪a, x⟫)) - sl (-(y * ⟪a, x⟫ + c))) * ⟪y • a, w⟫ ^ 2 := by
  have d : ∀ c, HasFDerivAt (fun x => (sigmoid (-(y * ⟪a, x⟫ + c)) * y) • a)
      ((y • (sl (-(y * ⟪a, x⟫ + c)) • -(y • innerSL ℝ a))).smulRight a) x := fun c => by
    have h0 := HasDerivAt.comp_hasFDerivAt (h₂ := sigmoid) x (hasDerivAt_sigmoid (-(y * ⟪a, x⟫ + c))) (lin_fd c a y x)
    exact (h0.mul_const y).smul_const a
  have d0 := d 0
  simp only [add_zero] at d0
  have h : HasFDerivAt (fs c a y) _ x := d0.sub (d c)
  rw [h.fderiv]
  simp only [_root_.sub_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply, _root_.neg_apply, innerSL_apply_apply, smul_eq_mul,
    inner_sub_left, real_inner_smul_left]
  ring

variable {ι : Type*} [Fintype ι]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Hessian of the posterior. -/
theorem flip_hess (c : ℝ) (a : ι → E) (y : ι → ℝ) (lam : ℝ) (x w : E) :
    -⟪fderiv ℝ (LogisticBias.full (fun i => fs c (a i) (y i)) lam) x w, w⟫ =
      lam * ‖w‖ ^ 2 + ∑ i, (sl (-(y i * ⟪a i, x⟫)) - sl (-(y i * ⟪a i, x⟫ + c))) * ⟪y i • a i, w⟫ ^ 2 := by
  have h : HasFDerivAt (LogisticBias.full (fun i => fs c (a i) (y i)) lam)
      (∑ i, fderiv ℝ (fs c (a i) (y i)) x - lam • ContinuousLinearMap.id ℝ E) x :=
    (HasFDerivAt.fun_sum fun i _ => ((fs_bd c (a i) (y i)).1.differentiable (by simp) x).hasFDerivAt).sub ((hasFDerivAt_id x).const_smul lam)
  rw [h.fderiv, _root_.sub_apply, _root_.sum_apply, inner_sub_left, sum_inner, _root_.smul_apply, ContinuousLinearMap.id_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq, neg_sub, sub_eq_add_neg, ← sum_neg_distrib]
  simp only [fs_deriv]

/-- **The posterior of logistic regression with label noise** satisfies the hypotheses with `η = lam - Λ / 4`, where
`∑ ⟨y i a i, v⟩² ≤ Λ |v|²`, and the Poincaré constant `lam (ε / (2 - ε)) ^ n` for `n` data. -/
theorem flip_target (a : ι → E) (y : ι → ℝ) {lam Λ ε : ℝ} (l0 : 0 < lam) (h0 : 0 < ε) (h1 : ε < 1)
    (hΛ : ∀ v, ∑ i, ⟪y i • a i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) :
    Target (fun x => ∑ i, fl (log (2 / ε - 1)) (a i) (y i) x + lam / 2 * ‖x‖ ^ 2)
      (LogisticBias.full (fun i => fs (log (2 / ε - 1)) (a i) (y i)) lam) (lam - Λ / 4) (lam * (ε / (2 - ε)) ^ Fintype.card ι) := by
  have q : 1 < 2 / ε - 1 := by rw [lt_sub_iff_add_lt, lt_div_iff₀ h0]; linarith
  have c0 : 0 ≤ log (2 / ε - 1) := log_nonneg q.le
  have e : (ε / (2 - ε)) ^ Fintype.card ι = exp (0 - Fintype.card ι * log (2 / ε - 1)) := by
    rw [zero_sub, exp_neg, mul_comm, exp_mul, exp_log (by linarith), rpow_natCast, ← inv_pow]
    congr 1
    have : 2 - ε ≠ 0 := by linarith
    field_simp
  rw [e]
  refine bounded_target (fun i => fl_smooth _ _ _) (fun i => fs_bd _ _ _) (fun i => fl_grad _ _ _) l0 (fun x => ?_) (fun x w => ?_)
  · refine ⟨sum_nonneg fun i _ => (fl_range c0 _ _ _).1, (sum_le_sum fun i _ => (fl_range c0 _ _ _).2).trans_eq ?_⟩
    rw [sum_const, card_univ, nsmul_eq_mul]
  · rw [flip_hess]
    have : ∑ i, -(1 / 4) * ⟪y i • a i, w⟫ ^ 2 ≤
        ∑ i, (sl (-(y i * ⟪a i, x⟫)) - sl (-(y i * ⟪a i, x⟫ + log (2 / ε - 1)))) * ⟪y i • a i, w⟫ ^ 2 := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have a1 := (RateExample.quarter (-(y i * ⟪a i, x⟫))).1
      have a2 := (RateExample.quarter (-(y i * ⟪a i, x⟫ + log (2 / ε - 1)))).2
      rw [sl, sl]; linarith
    rw [← mul_sum] at this
    linarith [hΛ w]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **This posterior need not be log-concave.** For one datum with `|y a|² = 1` and prior precision `lam` below
`1 / 4 - sl c`, the Hessian has a negative direction at a point `x` with `y ⟨a, x⟩ = -c`. -/
theorem flip_neg {c lam : ℝ} (a : E) (ha : ‖a‖ = 1) (h : lam < 1 / 4 - sl c) :
    ∃ x w : E, w ≠ 0 ∧ -⟪fderiv ℝ (LogisticBias.full (fun _ : Fin 1 => fs c a 1) lam) x w, w⟫ < 0 := by
  refine ⟨-(c • a), a, by intro z; rw [z, norm_zero] at ha; exact zero_ne_one ha, ?_⟩
  rw [flip_hess]
  have s : ⟪a, a⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have z : sl 0 = 1 / 4 := by rw [sl, sigmoid_zero]; norm_num
  simp only [univ_unique, sum_singleton, one_smul, inner_neg_right, real_inner_smul_right, s, ha]
  rw [show -(1 * -(c * 1) + c) = (0 : ℝ) by ring, show -(1 * -(c * 1)) = c by ring, z]
  linarith

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **The size of the bias coefficient for logistic regression with label noise**, at every friction. -/
theorem flip_size [Nonempty ι] (a : ι → E) (y : ι → ℝ) {lam Λ ε γ κ : ℝ} (l0 : 0 < lam) (h0 : 0 < ε) (h1 : ε < 1)
    (hΛ : ∀ v, ∑ i, ⟪y i • a i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      Size (fun x => ∑ i, fl (log (2 / ε - 1)) (a i) (y i) x + lam / 2 * ‖x‖ ^ 2)
        (LogisticBias.full (fun i => fs (log (2 / ε - 1)) (a i) (y i)) lam) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
        (fun i x => err (fun i => fs (log (2 / ε - 1)) (a i) (y i)) i x) ν κ γ
        (Cg (lam - Λ / 4) (lam * (ε / (2 - ε)) ^ Fintype.card ι) γ) :=
  bounded_size (fun i => fs_bd _ _ _) (flip_target a y l0 h0 h1 hΛ) γ0 κ0 hN

end flip

end RTS.HypoFlip
