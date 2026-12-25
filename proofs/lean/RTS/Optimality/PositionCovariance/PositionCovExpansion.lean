import RTS.Optimality.StrongBatchNoise.StrongNoiseStepExpansion
import RTS.Accuracy.TwoSided.FrictionMatrixDynamics

/-!
# The expansion of the step when the covariance of the batch noise depends on the position (paper: `thm:strong-general`)

The covariance of the batch noise `n_b` at the position `x` is a matrix `A x`. `Sk_expands`: one step of the chain with the noise `(c / e) n_b`
and the step `e ^ 2` acts on test functions as `1 + e² genM s G + e³ T3 + O(e⁴)` with the friction matrix `G = γ + (c² / 2) A`
(`frc`). The generator `genM` is the one of `DuoMatrix`. `genM_sq` is its square field: `genM (φ²) - 2 φ genM φ = 2 ∇_v φ · G ∇_v φ`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.CovaStep

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep BiasTerm BiasFormula MinibatchBias StrnExpand StrnStep DuoMatrix ExplGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E × E → ℝ} {Γ : Set E} {Cv : ℝ}
  {β : Type*} [Fintype β] [MeasurableSpace β] {s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {ν : Measure β}
  {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R c γ : ℝ} {A G : E → E →L[ℝ] E}

/-- **The friction matrix** from the refresh friction `γ` and the noise `(c / √h) n_b` with the covariance `A x` of `n_b`. -/
noncomputable def frc (γ c : ℝ) (A : E → E →L[ℝ] E) (x : E) : E →L[ℝ] E := γ • ContinuousLinearMap.id ℝ E + (c ^ 2 / 2) • A x

omit [FiniteDimensional ℝ E] in
theorem frc_apply (γ c : ℝ) (A : E → E →L[ℝ] E) (x a : E) : frc γ c A x a = γ • a + (c ^ 2 / 2) • A x a := by
  simp [frc]

omit [FiniteDimensional ℝ E] in
theorem dir_pair (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) (a b z : E × E) :
    dir a (dir b φ) z = fderiv ℝ (fderiv ℝ φ) z a b := by
  change along (fun _ => a) (along (fun _ => b) φ) z = _
  rw [along_two h (SC.const hV b)]; simp

/-- The second derivative in the velocity as a bilinear form. -/
noncomputable def hv (φ : E × E → ℝ) (z : E × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (fderiv ℝ (fderiv ℝ φ) z).bilinearComp (ContinuousLinearMap.inr ℝ E E) (ContinuousLinearMap.inr ℝ E E)

/-- The first derivative in the velocity as a linear form. -/
noncomputable def lv (φ : E × E → ℝ) (z : E × E) : E →L[ℝ] ℝ := (fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ E E)

omit [FiniteDimensional ℝ E] in
theorem hv_apply (φ : E × E → ℝ) (z : E × E) (u w : E) : hv φ z u w = fderiv ℝ (fderiv ℝ φ) z (0, u) (0, w) := rfl

omit [FiniteDimensional ℝ E] in
theorem lv_apply (φ : E × E → ℝ) (z : E × E) (u : E) : lv φ z u = fderiv ℝ φ z (0, u) := rfl

/-- The refreshment in terms of the derivatives in the velocity. -/
theorem refM_eq (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) (G : E → E →L[ℝ] E) (z : E × E) :
    refM G φ z = ∑ i, hv φ z (stdOrthonormalBasis ℝ E i) (G z.1 (stdOrthonormalBasis ℝ E i)) - lv φ z (G z.1 z.2) := by
  rw [refM, lv_apply]
  congr 1
  exact sum_congr rfl fun i _ => by rw [dir_pair hV h, hv_apply]

theorem lap_eq (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) (z : E × E) :
    lap φ z = ∑ i, hv φ z (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) :=
  sum_congr rfl fun i _ => by rw [dir_pair hV h, hv_apply]

omit [MeasurableSpace β] in
/-- **A quadratic form averaged over vectors with the covariance `A`** is `∑ i, B (e i) (A (e i))`. -/
theorem cov_sum (B : E →L[ℝ] E →L[ℝ] ℝ) {w : β → ℝ} {a : β → E} {A : E →L[ℝ] E} (cv : ∀ u, ∑ b, w b • ⟪a b, u⟫ • a b = A u) :
    ∑ b, w b * B (a b) (a b) = ∑ i, B (stdOrthonormalBasis ℝ E i) (A (stdOrthonormalBasis ℝ E i)) := by
  let e := stdOrthonormalBasis ℝ E
  have x : ∀ b, B (a b) (a b) = ∑ i, ⟪a b, e i⟫ * B (e i) (a b) := fun b => by
    conv_lhs => rw [show B (a b) = B (∑ i, ⟪e i, a b⟫ • e i) by rw [e.sum_repr']]
    rw [_root_.map_sum, _root_.sum_apply]
    exact sum_congr rfl fun i _ => by rw [map_smul, _root_.smul_apply, smul_eq_mul, real_inner_comm]
  have y : ∀ i, ∑ b, w b * (⟪a b, e i⟫ * B (e i) (a b)) = B (e i) (A (e i)) := fun i => by
    have := congrArg (B (e i)) (cv (e i))
    rw [_root_.map_sum] at this
    simpa only [map_smul, smul_eq_mul] using this
  simp only [x, mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => y i

/-- **The second-order term of the kick** is the force and the refreshment with the friction matrix `(c² / 2) A`: the noise heats the
velocity and its damping cools it. -/
theorem kick_two [IsProbabilityMeasure ν] [MeasurableSingletonClass β] (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R)
    (cv : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = A x w) {φ : E × E → ℝ} (h : SC V φ) (z : E × E) :
    q₂ ν (sA n c) (sB s S c) φ z = along (kf s) φ z + refM (fun x => (c ^ 2 / 2) • A x) φ z := by
  have hV := Q.nonneg
  have t1 : ∀ b, along (sA n c b) (along (sA n c b) φ) z = c ^ 2 * hv φ z (n b z.1) (n b z.1) := fun b => by
    rw [← (frozen (fields_s Q H c) h b z).2.2.1, dir_two hV h, hv_apply]
    simp only [sA, map_smul, _root_.smul_apply, smul_eq_mul, nf]; ring
  have t2 : ∀ b, along (sB s S c b) φ z = along (kf s) φ z - c ^ 2 / 2 * lv φ z (S b z.1 z.2) := fun b => by
    have k : kb S b z = (-(1 / 2 : ℝ)) • ((0 : E), S b z.1 z.2) := by simp [kb]
    simp only [along, sB]
    rw [map_add, map_smul, k, map_smul, lv_apply]; simp only [smul_eq_mul]; ring
  have c1 : ∑ b, ν.real {b} * lv φ z (S b z.1 z.2) = lv φ z (A z.1 z.2) := by
    have := congrArg (lv φ z) (H.cov z.1 z.2)
    rw [cv, _root_.map_sum] at this
    simpa only [map_smul, smul_eq_mul] using this
  have m := w_sum (ν := ν)
  have T : ∀ b, ν.real {b} • ((1 / 2 : ℝ) • along (sA n c b) (along (sA n c b) φ) z + along (sB s S c b) φ z) =
      c ^ 2 / 2 * (ν.real {b} * hv φ z (n b z.1) (n b z.1)) + ν.real {b} * along (kf s) φ z -
        c ^ 2 / 2 * (ν.real {b} * lv φ z (S b z.1 z.2)) := fun b => by rw [t1, t2]; simp only [smul_eq_mul]; ring
  simp only [q₂, T]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, m, cov_sum (hv φ z) (cv z.1), c1, refM_eq hV h]
  simp only [_root_.smul_apply, map_smul, smul_eq_mul, ← mul_sum]; ring

/-- **The generator with the friction matrix `frc`** is the sum of the parts of the step. -/
theorem genM_split (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) (s : E → E) (γ c : ℝ) (A : E → E →L[ℝ] E) (z : E × E) :
    genM s (frc γ c A) φ z =
      gO γ φ z + (2 : ℝ) • along dr φ z + (along (kf s) φ z + refM (fun x => (c ^ 2 / 2) • A x) φ z) := by
  have t : fderiv ℝ φ z (z.2, s z.1) = (2 : ℝ) • along dr φ z + along (kf s) φ z := by
    rw [← gen_zero hV h, gen_split hV h]; simp [gO]
  have v : along velF φ z = lv φ z z.2 := rfl
  rw [genM, t, refM_eq hV h, refM_eq hV h, gO, lap_eq hV h, v]
  simp only [frc_apply, _root_.smul_apply, map_add, map_smul, smul_eq_mul, sum_add_distrib, ← mul_sum]
  ring

/-- **The square field** of the generator with a friction matrix. -/
theorem genM_sq (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) (s : E → E) (G : E → E →L[ℝ] E) (z : E × E) :
    genM s G (fun y => φ y ^ 2) z - 2 * φ z * genM s G φ z = 2 * ⟪gv φ z, G z.1 (gv φ z)⟫ := by
  let b := stdOrthonormalBasis ℝ E
  have d2 : ∀ i, dir (0, b i) (dir (0, G z.1 (b i)) fun y => φ y ^ 2) z =
      2 * φ z * dir (0, b i) (dir (0, G z.1 (b i)) φ) z + 2 * (dir (0, b i) φ z * dir (0, G z.1 (b i)) φ z) := fun i => by
    have e : dir (0, G z.1 (b i)) (fun y => φ y ^ 2) = fun y => 2 * (φ y * dir (0, G z.1 (b i)) φ y) :=
      funext fun y => dir_sq h.1 _ y
    have d : HasFDerivAt φ (fderiv ℝ φ z) z := (h.1.differentiable (by simp)).differentiableAt.hasFDerivAt
    have d' : HasFDerivAt (dir (0, G z.1 (b i)) φ) (fderiv ℝ (dir (0, G z.1 (b i)) φ) z) z :=
      ((contDiff_dir _ h.1).differentiable (by simp)).differentiableAt.hasFDerivAt
    have a3 : HasFDerivAt (fun y => 2 * (φ y * dir (0, G z.1 (b i)) φ y)) _ z := (d.mul d').const_mul 2
    rw [e, dir, a3.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    simp only [dir]; ring
  have g2 : ⟪gv φ z, G z.1 (gv φ z)⟫ = ∑ i, dir (0, b i) φ z * dir (0, G z.1 (b i)) φ z := by
    have := congrArg (fun u => ⟪gv φ z, G z.1 u⟫) (b.sum_repr' (gv φ z))
    simp only [_root_.map_sum, map_smul, inner_sum, real_inner_smul_right] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [gv_inner, real_inner_comm, gv_inner]; rfl
  have t1 : fderiv ℝ (fun y => φ y ^ 2) z (z.2, s z.1) = 2 * (φ z * fderiv ℝ φ z (z.2, s z.1)) := dir_sq h.1 _ z
  have t2 : fderiv ℝ (fun y => φ y ^ 2) z (0, G z.1 z.2) = 2 * (φ z * fderiv ℝ φ z (0, G z.1 z.2)) := dir_sq h.1 _ z
  rw [genM, genM, refM, refM, t1, t2, g2]
  simp only [b] at d2 ⊢
  simp only [d2]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  ring

variable [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure ν]

/-- **The whole step in powers of `e`**, with the friction matrix `frc γ c A`. -/
theorem Sk_expands [MeasurableSingletonClass β] (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R)
    (cv : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = A x w) (g : 0 ≤ γ) (c0 : 0 < c) {e₀ : ℝ} (e1 : e₀ ≤ 1)
    (ce : c * e₀ ≤ h₀) :
    Expands V Γ e₀ (Sk s n ν Kh c γ) (fun _ _ => 0) (genM s (frc γ c A)) (T3 s n S ν c) := by
  have mV := Q.cont.measurable
  have hV := Q.nonneg
  have i1 : ∀ e : ℝ, IsMarkovKernel (drK E (e ^ 2)) := fun e => rk_markov (drF_meas _)
  have i2 : ∀ e : ℝ, IsMarkovKernel (kK s (fun b y => (c / e) • n b y) ν (fun _ => Kh (c * e)) (e ^ 2)) := fun e =>
    rk_markov (GrowKernel.kF_meas (Kh := fun _ => Kh (c * e)) (msr_noise H (c / e) (c * e)))
  have K := congr3 (p₁' := fun _ _ => 0) (p₂' := fun φ z => along (kf s) φ z + refM (fun x => (c ^ 2 / 2) • A x) φ z)
    (p₃' := T3 s n S ν c) (kick_expands Q H c0 e1 ce) (fun φ _ => funext fun z => (kick_one H φ z).symm)
    (fun φ h => funext fun z => (kick_two Q H cv h.1 z).symm) fun φ _ => rfl
  have D := half_expands (Γ := Γ) Q e1
  have O := ref_expands (Γ := Γ) Q g e1
  have c1 := D.comp e1 mV K
  have c2 := c1.comp e1 mV D
  have c3 := c2.comp e1 mV O
  have z1 := along_const_zero (E := E)
  have z2 : ∀ γ' (z : E × E), gO γ' (fun _ => (0 : ℝ)) z = 0 := fun γ' z => by
    have d : ∀ a : E × E, dir a (fun _ : E × E => (0 : ℝ)) = fun _ => 0 := fun a => funext fun z => by simp [dir]
    simp only [gO, lap, d, z1]; simp
  have z3 : ∀ (F : E → E →L[ℝ] E) (z : E × E), refM F (fun _ => (0 : ℝ)) z = 0 := fun F z => by
    have d : ∀ a : E × E, dir a (fun _ : E × E => (0 : ℝ)) = fun _ => 0 := fun a => funext fun z => by simp [dir]
    simp only [refM, d]; simp
  refine congr3 c3 (fun φ _ => funext fun z => ?_) (fun φ h => funext fun z => ?_) fun φ _ => funext fun z => ?_
  · simp
  · rw [genM_split hV h.1]
    simp only [smul_eq_mul]; ring
  · simp only [z1, z2, z3, add_zero, zero_add]

end RTS.CovaStep
