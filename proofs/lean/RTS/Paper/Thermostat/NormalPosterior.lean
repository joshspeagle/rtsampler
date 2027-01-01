import RTS.Paper.Thermostat.Halves
import RTS.Directional.NoiseLimit.NoiseLimitMatrix

/-!
# The algorithm on a normal posterior

The theorems on the step rule, on the automatic step and on the cost are about the same setting, which the paper describes in Theorem 6:
the posterior is `N(m, H⁻¹)`, and the errors of the single gradients have mean zero and a distribution that does not depend on the position.
The theorems assume finite second moments. This file defines the setting and the three conditions of the step rule.

**Where to look.** `normalScore` are the estimates of the score, `Setting` holds the assumptions, and `StepRule` holds the three
conditions (24), `eq:rule`.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The setting -/

/-- **The estimates of the score.** The score of `N(m, H⁻¹)` at `y` is `-H (y - m)`, and the estimate from the observation `i`
has the error `ζ i` at every position. -/
def normalScore {ι : Type*} (H : E →L[ℝ] E) (m : E) (ζ : ι → E) (i : ι) (y : E) : E := -H (y - m) + ζ i

/-- **The assumptions on the posterior and on the errors.** The error of an estimate is `ζ i` for a random index `i` with the distribution `p`. The
theorems add the assumption that the errors have finite second moments. It always holds if the set `ι` is finite. -/
structure Setting (J : Type*) [Fintype J] {ι : Type*} [MeasurableSpace ι] (p : Measure ι) (H Hinv : E →L[ℝ] E) (ζ : ι → E) (γ : ℝ) :
    Prop where
  /-- The precision matrix `H` is symmetric. -/
  symm : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫
  /-- It is positive definite. -/
  pos : ∀ x, x ≠ 0 → 0 < ⟪x, H x⟫
  /-- The matrix `Hinv` is the posterior covariance `H⁻¹`. -/
  inverse : H * Hinv = 1
  /-- The errors have mean zero. -/
  mean_zero : ∫ i, ζ i ∂p = 0
  /-- The batch size `B = 2 |J|` is at least four. -/
  batch : 2 ≤ Fintype.card J
  /-- The refresh friction is positive. -/
  friction : 0 < γ

variable [FiniteDimensional ℝ E] {J ι : Type*} [Fintype J]

/-- The number `λ̄`: the largest eigenvalue of `½ (X₁ + X₂)` for the batch `b`. The matrices depend only on the errors, because the
differences `g_j - ḡ_a` do not contain the score (`halfCov_normalScore`). -/
noncomputable def meanEigenvalue (h : ℝ) (ζ : ι → E) (b : (J → ι) × (J → ι)) : ℝ :=
  largestEigenvalue ((1 / 2 : ℝ) • (halfCov h (fun j => ζ (b.1 j)) + halfCov h fun j => ζ (b.2 j)))

/-- **The three conditions (24) of the step rule.** `excess h` is the number `max {λ₁ - 3/2, 0}` for the first half of the batch `b`. -/
structure StepRule (J : Type*) [Fintype J] [MeasurableSpace ι] (p : Measure ι) (H : E →L[ℝ] E) (ζ : ι → E) (γ h : ℝ) : Prop where
  /-- `h² λ_max(H) ≤ 0.16` -/
  curvature : h ^ 2 * largestEigenvalue H ≤ 0.16
  /-- `E λ̄ ≤ 0.4` -/
  heat : ∫ b, meanEigenvalue h ζ b ∂batchLaw J p ≤ 0.4
  /-- `E max {λ₁ - 3/2, 0} ≤ 0.41 tanh (γh/2)` -/
  tail : ∫ b, excess h (fun j => ζ (b.1 j)) ∂batchLaw J p ≤ 0.41 * tanh (γ * h / 2)

omit [FiniteDimensional ℝ E] in
/-- A vector that is the same for all observations does not change the estimate from a half. -/
theorem halfCov_shift (hB : 2 ≤ Fintype.card J) (h : ℝ) (a : E) (ζ : ι → E) (β : J → ι) :
    halfCov h (fun j => a + ζ (β j)) = halfCov h fun j => ζ (β j) := by
  have c : (Fintype.card J : ℝ) ≠ 0 := by have : 0 < Fintype.card J := by omega
                                          exact_mod_cast this.ne'
  have k : ∀ j, a + ζ (β j) - halfMean (fun j => a + ζ (β j)) = ζ (β j) - halfMean fun j => ζ (β j) :=
    fun j => by
      simp only [halfMean, sum_add_distrib, sum_const, card_univ, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ c,
        one_smul]
      abel
  simp only [halfCov, k]

omit [FiniteDimensional ℝ E] in
/-- The estimates from a half are the same at every position. -/
theorem halfCov_normalScore (hB : 2 ≤ Fintype.card J) (h : ℝ) (H : E →L[ℝ] E) (m y : E) (ζ : ι → E) (β : J → ι) :
    halfCov h (fun j => normalScore H m ζ (β j) y) = halfCov h fun j => ζ (β j) := halfCov_shift hB h (-H (y - m)) ζ β

/-! ### The setting in the archive -/

section Bridge

omit [FiniteDimensional ℝ E] in
theorem Setting.pos' [MeasurableSpace ι] {p : Measure ι} {H Hinv : E →L[ℝ] E} {ζ : ι → E} {γ : ℝ} (A : Setting J p H Hinv ζ γ) (x : E)
    (hx : x ≠ 0) : 0 < ⟪H x, x⟫ := by rw [real_inner_comm]; exact A.pos x hx

omit [FiniteDimensional ℝ E] in
theorem Setting.inv [MeasurableSpace ι] {p : Measure ι} {H Hinv : E →L[ℝ] E} {ζ : ι → E} {γ : ℝ} (A : Setting J p H Hinv ζ γ) (x : E) :
    H (Hinv x) = x := by
  have := congrArg (fun T : E →L[ℝ] E => T x) A.inverse
  exact this

omit [FiniteDimensional ℝ E] in
/-- The inverse of a positive definite matrix is unique. -/
theorem Setting.unique [MeasurableSpace ι] {p : Measure ι} {H Hinv : E →L[ℝ] E} {ζ : ι → E} {γ : ℝ} (A : Setting J p H Hinv ζ γ)
    {I : E →L[ℝ] E} (hI : ∀ x, H (I x) = x) : I = Hinv := by
  ext x
  by_contra ne
  have := A.pos (I x - Hinv x) (sub_ne_zero.mpr ne)
  rw [map_sub, A.inv, hI, sub_self, inner_zero_right] at this
  exact lt_irrefl _ this

omit [FiniteDimensional ℝ E] in
theorem Setting.symC [MeasurableSpace ι] {p : Measure ι} {H Hinv : E →L[ℝ] E} {ζ : ι → E} {γ : ℝ} (A : Setting J p H Hinv ζ γ) (x y : E) :
    ⟪Hinv x, y⟫ = ⟪x, Hinv y⟫ := by
  conv_lhs => rw [← A.inv y, ← A.symm, A.inv]

/-- The largest eigenvalue bounds the quadratic form. -/
theorem form_le_largest {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {c t : ℝ} (c0 : 0 ≤ c) (h : c * largestEigenvalue A ≤ t) (x : E) :
    c * ⟪A x, x⟫ ≤ t * ‖x‖ ^ 2 := by
  have := CutSharp.lmax_le sA x
  calc c * ⟪A x, x⟫ ≤ c * (largestEigenvalue A * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left this c0
    _ = c * largestEigenvalue A * ‖x‖ ^ 2 := by ring
    _ ≤ t * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- A bound of the quadratic form bounds the largest eigenvalue. -/
theorem largest_le_of_form {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {c t : ℝ} (c0 : 0 ≤ c) (t0 : 0 ≤ t)
    (h : ∀ x, c * ⟪A x, x⟫ ≤ t * ‖x‖ ^ 2) : c * largestEigenvalue A ≤ t := by
  rw [largestEigenvalue, Real.mul_iSup_of_nonneg c0]
  refine Real.iSup_le (fun i => ?_) t0
  have := h (AlgoTwo.eb A i)
  rwa [(AlgoTwo.eb A).orthonormal.1 i, one_pow, mul_one, ← AlgoTwo.ev_form sA] at this

variable [DecidableEq J]

omit [FiniteDimensional ℝ E] in
theorem halfCov_errors [Fintype ι] (h : ℝ) (ζ : ι → E) (hB : 2 ≤ Fintype.card J) (β : J → ι) :
    halfCov h (fun j => ζ (β j)) = CutSharp.Rb ζ h β := by
  have := AlgoTwo.est_batch (ξ := ζ) (h := h) hB 0 β
  simp only [zero_add] at this
  rw [halfCov_eq, CutSharp.hest, this]; rfl

/-- The largest eigenvalue scales with the matrix. -/
theorem largestEigenvalue_smul {R : E →L[ℝ] E} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (R0 : ∀ x, 0 ≤ ⟪R x, x⟫) {t : ℝ} (t0 : 0 ≤ t) :
    largestEigenvalue (t • R) = t * largestEigenvalue R := by
  have s' : ∀ x y, ⟪(t • R) x, y⟫ = ⟪x, (t • R) y⟫ := fun x y => by
    change ⟪t • R x, y⟫ = ⟪x, t • R y⟫
    rw [real_inner_smul_left, real_inner_smul_right, sR]
  have f : ∀ x, ⟪(t • R) x, x⟫ = t * ⟪R x, x⟫ := fun x => by
    change ⟪t • R x, x⟫ = _
    rw [real_inner_smul_left]
  have p' : ∀ x, 0 ≤ ⟪(t • R) x, x⟫ := fun x => by rw [f]; exact mul_nonneg t0 (R0 x)
  refine le_antisymm ?_ (largest_le_of_form sR t0 (CutSharp.lmax_nonneg s' p') fun x => by rw [← f]; exact CutSharp.lmax_le s' x)
  rw [← one_mul (largestEigenvalue (t • R))]
  exact largest_le_of_form s' zero_le_one (mul_nonneg t0 (CutSharp.lmax_nonneg sR R0)) fun x => by
    rw [one_mul, f]; exact form_le_largest sR t0 le_rfl x

/-! #### Weights instead of a probability measure -/

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p] {H Hinv : E →L[ℝ] E}
  {ζ : ι → E} {γ h : ℝ} {m : E}

omit [DecidableEq J] in
theorem weights_sum : ∑ i, p.real {i} = 1 := by
  have := integral_fintype (μ := p) (f := fun _ : ι => (1 : ℝ)) (Integrable.of_finite)
  simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using this.symm

omit [DecidableEq J] in
theorem Setting.mean0 (A : Setting J p H Hinv ζ γ) : ∑ i, p.real {i} • ζ i = 0 := by
  rw [← integral_fintype (Integrable.of_finite)]; exact A.mean_zero

/-- The mean of a function of a batch is a finite sum. -/
theorem integral_batch (f : (J → ι) × (J → ι) → ℝ) :
    ∫ b, f b ∂batchLaw J p = ∑ b, CutSharp.pp (BatchVar.pr fun i => p.real {i}) b * f b := by
  rw [integral_fintype (Integrable.of_finite)]
  exact sum_congr rfl fun b _ => by rw [batch_prob, smul_eq_mul]

theorem excess_eq (hB : 2 ≤ Fintype.card J) (A : Setting J p H Hinv ζ γ) (β : J → ι) :
    excess h (fun j => ζ (β j)) = max (h ^ 2 * HalvesRule.top ζ β - 3 / 2) 0 := by
  have e : CutSharp.Rb ζ h β = h ^ 2 • CutSharp.Rb ζ 1 β := ContinuousLinearMap.ext (HalvesRule.Rb_scale h β)
  rw [excess, halfCov_errors h ζ hB, e, largestEigenvalue_smul (HalvesRule.Rb_sym 1 β)
    ((CutSharp.half_batch (h := 1) (fun _ => measureReal_nonneg) weights_sum A.mean0 hB).nn β) (sq_nonneg h)]
  rfl

theorem meanEigenvalue_eq (hB : 2 ≤ Fintype.card J) (A : Setting J p H Hinv ζ γ) (b : (J → ι) × (J → ι)) :
    meanEigenvalue h ζ b = h ^ 2 * HalvesRule.both ζ b := by
  have T := CutSharp.half_batch (J := J) (h := 1) (fun _ => measureReal_nonneg) weights_sum A.mean0 hB
  have n : ∀ x, 0 ≤ ⟪CutSharp.pool (fun β : J → ι => CutSharp.Rb ζ 1 β) b x, x⟫ := fun x => by
    rw [CutSharp.pool_form]; linarith [T.nn b.1 x, T.nn b.2 x]
  have k : (1 / 2 : ℝ) • (CutSharp.Rb ζ h b.1 + CutSharp.Rb ζ h b.2) = h ^ 2 • CutSharp.pool (fun β : J → ι => CutSharp.Rb ζ 1 β) b := by
    ext x
    change (1 / 2 : ℝ) • (CutSharp.Rb ζ h b.1 x + CutSharp.Rb ζ h b.2 x) = h ^ 2 • (1 / 2 : ℝ) • (CutSharp.Rb ζ 1 b.1 x + CutSharp.Rb ζ 1 b.2 x)
    rw [HalvesRule.Rb_scale h, HalvesRule.Rb_scale h, ← smul_add, smul_comm]
  rw [meanEigenvalue, halfCov_errors h ζ hB, halfCov_errors h ζ hB, k, largestEigenvalue_smul (T.pool_sym b) n (sq_nonneg h)]
  rfl

theorem integral_meanEigenvalue (hB : 2 ≤ Fintype.card J) (A : Setting J p H Hinv ζ γ) : ∫ b, meanEigenvalue h ζ b ∂batchLaw J p =
    h ^ 2 * ∑ b : (J → ι) × (J → ι), CutSharp.pp (BatchVar.pr fun i => p.real {i}) b * HalvesRule.both ζ b := by
  rw [integral_batch, mul_sum]
  exact sum_congr rfl fun b _ => by rw [meanEigenvalue_eq hB A]; ring

theorem integral_excess (hB : 2 ≤ Fintype.card J) (A : Setting J p H Hinv ζ γ) :
    ∫ b, excess h (fun j => ζ (b.1 j)) ∂batchLaw J p = HalvesRule.exc J (fun i => p.real {i}) ζ h := by
  rw [integral_first p fun β => excess h fun j => ζ (β j), HalvesRule.exc]
  exact sum_congr rfl fun β _ => by rw [excess_eq hB A, smul_eq_mul]

/-- The last two conditions are the step rule of the archive. -/
theorem rule_iff (hB : 2 ≤ Fintype.card J) (A : Setting J p H Hinv ζ γ) :
    (∫ b, meanEigenvalue h ζ b ∂batchLaw J p ≤ 0.4 ∧ ∫ b, excess h (fun j => ζ (b.1 j)) ∂batchLaw J p ≤ 0.41 * tanh (γ * h / 2)) ↔
      HalvesRule.Rule J (fun i => p.real {i}) ζ γ h := by
  rw [integral_meanEigenvalue hB A, integral_excess hB A, HalvesRule.Rule]

/-! #### The distribution of the states -/

variable [MeasurableSpace E] [BorelSpace E]

omit [DecidableEq J] [Fintype ι] [MeasurableSingletonClass ι] in
instance (start : Measure (State E)) [IsProbabilityMeasure start] : IsProbabilityMeasure (runLaw J p start) := by
  unfold runLaw; infer_instance

omit [DecidableEq J] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E] [BorelSpace E] [IsProbabilityMeasure p] in
/-- One step with a random number from a finite set: the distribution of the new state is a weighted sum. -/
theorem map_finite {S B U Y : Type*} [MeasurableSpace S] [MeasurableSpace B] [Fintype B] [MeasurableSingletonClass B] [MeasurableSpace U]
    [MeasurableSpace Y] (X : Measure S) (β : Measure B) [IsProbabilityMeasure β] (σ : Measure U) [IsProbabilityMeasure σ]
    {G : S → B → U → Y} (mG : ∀ b, Measurable fun q : S × U => G q.1 b q.2) :
    (X.prod (β.prod σ)).map (fun q => G q.1 q.2.1 q.2.2) = ∑ b, β {b} • (X.prod σ).map fun q => G q.1 b q.2 := by
  have mG' : Measurable fun q : S × (B × U) => G q.1 q.2.1 q.2.2 := by
    have : Measurable fun q : B × (S × U) => G q.2.1 q.1 q.2.2 := measurable_from_prod_countable_right mG
    exact this.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf mG', lintegral_finsetSum_measure]
  have l : ∀ s, ∫⁻ q : B × U, f (G s q.1 q.2) ∂β.prod σ = ∑ b, (∫⁻ u, f (G s b u) ∂σ) * β {b} := fun s => by
    have m : Measurable fun q : B × U => f (G s q.1 q.2) := hf.comp (mG'.comp measurable_prodMk_left)
    rw [lintegral_prod _ m.aemeasurable, lintegral_fintype]
  have m2 : ∀ b, Measurable fun s => ∫⁻ u, f (G s b u) ∂σ := fun b => (hf.comp (mG b)).lintegral_prod_right'
  refine (lintegral_prod (fun q : S × (B × U) => f (G q.1 q.2.1 q.2.2)) (hf.comp mG').aemeasurable).trans ?_
  simp only [l]
  rw [lintegral_finsetSum _ fun b _ => (m2 b).mul_const _]
  refine sum_congr rfl fun b _ => ?_
  have r : ∫⁻ q : S × U, f (G q.1 b q.2) ∂X.prod σ = ∫⁻ s, ∫⁻ u, f (G s b u) ∂σ ∂X :=
    lintegral_prod (fun q : S × U => f (G q.1 b q.2)) (hf.comp (mG b)).aemeasurable
  rw [lintegral_mul_const _ (m2 b), lintegral_smul_measure, lintegral_map hf (mG b), r, mul_comm]
  rfl

omit [FiniteDimensional ℝ E] [DecidableEq J] [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem normalScore_measurable (i : ι) : Measurable (normalScore H m ζ i) := by unfold normalScore; fun_prop

/-- **The distribution of the state after `k` steps** is the distribution that the archive studies. -/
theorem normal_law (start : Measure (State E)) [IsProbabilityMeasure start] (k : ℕ) :
    (runLaw J p start).map (state h γ (normalScore H m ζ) k) = HalvesRule.run J (fun i => p.real {i}) ζ H m h γ start k := by
  rw [state_law p normalScore_measurable, HalvesRule.run]
  congr 1
  funext X
  have mG : ∀ b : (J → ι) × (J → ι), Measurable fun q : State E × E => step h γ (normalScore H m ζ) q.1 (b, q.2) := fun b =>
    (step_measurable normalScore_measurable h γ).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  refine (map_finite X (batchLaw J p) (stdGaussian E) (G := fun z b ξ => step h γ (normalScore H m ζ) z (b, ξ)) mG).trans ?_
  refine sum_congr rfl fun b _ => ?_
  congr 1
  · rw [← batch_prob, ofReal_measureReal]
  · congr 1; funext q; rw [step_eq]; rfl

end Bridge

end RTS.Paper.Thermostat
