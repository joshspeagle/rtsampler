import RTS.Collapse.RankTwoThree.StrongScoreSemigroup

/-!
# Gaussian factors with general precision matrices (paper: example after `res:collapse-three`)

For factors proportional to `exp (-(x - p)·A (x - p) / 2)` the constants `m` and `M` of `RankStrongGen.Model` are a lower bound of the
quadratic forms and an upper bound of the operator norms of the precision matrices, so the smallest and the largest eigenvalue.
-/

open Real
open scoped RealInnerProductSpace ContDiff

namespace RTS.RankExample

open RankStrongGen

/-- The gradient of a quadratic potential. -/
theorem quad_grad {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {A : F →L[ℝ] F} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (p x w : F) : fderiv ℝ (fun x => 1 / 2 * ⟪x - p, A (x - p)⟫) x w = -⟪-(A (x - p)), w⟫ := by
  have h1 : HasFDerivAt (fun x : F => x - p) (ContinuousLinearMap.id ℝ F) x := (hasFDerivAt_id x).sub_const p
  have h2 : HasFDerivAt (fun x : F => A (x - p)) (A.comp (ContinuousLinearMap.id ℝ F)) x := A.hasFDerivAt.comp x h1
  have h3 := (h1.inner ℝ h2).const_mul (1 / 2 : ℝ)
  rw [h3.fderiv, inner_neg_left, neg_neg]
  have e : ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x - p, A (x - p))).comp
      ((ContinuousLinearMap.id ℝ F).prod (A.comp (ContinuousLinearMap.id ℝ F))))) w = 1 / 2 * (⟪x - p, A w⟫ + ⟪w, A (x - p)⟫) := rfl
  rw [e, ← sA, real_inner_comm w]; ring

theorem quad_smooth {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : F →L[ℝ] F) (p : F) :
    ContDiff ℝ 3 (fun x => 1 / 2 * ⟪x - p, A (x - p)⟫) ∧ ContDiff ℝ 3 fun x => -(A (x - p)) := by
  have h1 : ContDiff ℝ 3 fun x : F => x - p := contDiff_id.sub contDiff_const
  have h2 : ContDiff ℝ 3 fun x : F => A (x - p) := A.contDiff.comp h1
  exact ⟨contDiff_const.mul (h1.inner ℝ h2), h2.neg⟩

theorem quad_low {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {A : F →L[ℝ] F} {m : ℝ}
    (lA : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (p x : F) : m * ‖x - p‖ ^ 2 ≤ -⟪x - p, -(A (x - p))⟫ := by
  rw [inner_neg_right, neg_neg]; exact lA _

theorem quad_up {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {A : F →L[ℝ] F} {M : ℝ} (nA : ‖A‖ ≤ M) (p x : F) :
    ‖fderiv ℝ (fun x => -(A (x - p))) x‖ ≤ M := by
  have h1 : HasFDerivAt (fun x : F => x - p) (ContinuousLinearMap.id ℝ F) x := (hasFDerivAt_id x).sub_const p
  have h2 : HasFDerivAt (fun x : F => -(A (x - p))) (-(A.comp (ContinuousLinearMap.id ℝ F))) x := (A.hasFDerivAt.comp x h1).neg
  rw [h2.fderiv, norm_neg, ContinuousLinearMap.comp_id]; exact nA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}

/-- **Gaussian factors.** Let `A` and `B` be the precision matrices of the two factors, with quadratic forms at least `m |x|²` and operator
norms at most `M`. If `γ_𝓜 ≥ 10⁵ (k (M / m)²)² √(c M)`, they satisfy the hypotheses for an unbounded data score. -/
theorem model_quad {c τ r m M : ℝ} (hc : 0 < c) (hk : 3 ≤ Module.finrank ℝ V) (m0 : 0 < m) (mM : m ≤ M) {A : V →L[ℝ] V}
    {B : Vᗮ →L[ℝ] Vᗮ} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (sB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫) (lA : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    (lB : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, B x⟫) (nA : ‖A‖ ≤ M) (nB : ‖B‖ ≤ M) (x₁ : V) (x₀ : Vᗮ)
    (hγ : 10 ^ 5 * (Module.finrank ℝ V * (M / m) ^ 2) ^ 2 * √(c * M) ≤ AnisoTransverse.rate c τ r) :
    Model V (fun x => 1 / 2 * ⟪x - x₁, A (x - x₁)⟫) (fun x => -(A (x - x₁))) x₁ (fun x => 1 / 2 * ⟪x - x₀, B (x - x₀)⟫)
      (fun x => -(B (x - x₀))) x₀ c τ r m M := by
  have k0 : (0 : ℝ) < Module.finrank ℝ V := by exact_mod_cast (by omega : 0 < Module.finrank ℝ V)
  have M0 : 0 < M := m0.trans_le mM
  exact
    { c0 := hc
      γ0 := lt_of_lt_of_le (by have := Real.sqrt_pos.mpr (mul_pos hc M0); positivity) hγ
      hk := hk
      Ld3 := (quad_smooth A x₁).1
      sd3 := (quad_smooth A x₁).2
      gd := fun x w => quad_grad sA x₁ x w
      Ln3 := (quad_smooth B x₀).1
      sn3 := (quad_smooth B x₀).2
      gn := fun x w => quad_grad sB x₀ x w
      m0 := m0
      mM := mM
      md := fun x => quad_low lA x₁ x
      mn := fun x => quad_low lB x₀ x
      Md := fun x => quad_up nA x₁ x
      Mn := fun x => quad_up nB x₀ x
      strong := hγ }

/-- **The leading order of `R`.** For a Gaussian null factor with covariance `m⁻¹ I` and `δ = 0` the function `R = (1 - w²) + w² b` with
`w² = e^{-η}`, `η = ω² |y|²`, differs from `η + b` by terms of second order. -/
theorem lead {η b : ℝ} (hη : 0 ≤ η) (hb : 0 ≤ b) : |(1 - exp (-η) + exp (-η) * b) - (η + b)| ≤ η ^ 2 / 2 + η * b := by
  have h1 : 1 - η ≤ exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have h2 : exp (-η) ≤ 1 - η + η ^ 2 / 2 := by
    have h := Real.quadratic_le_exp_of_nonneg hη
    have p : 0 < 1 + η + η ^ 2 / 2 := by positivity
    have e : exp (-η) ≤ (1 + η + η ^ 2 / 2)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ p h
    refine e.trans ?_
    rw [inv_le_iff_one_le_mul₀ p]
    nlinarith [sq_nonneg (η ^ 2)]
  have h3 : exp (-η) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h4 : (1 - η) * b ≤ exp (-η) * b := mul_le_mul_of_nonneg_right h1 hb
  have h5 : exp (-η) * b ≤ 1 * b := mul_le_mul_of_nonneg_right h3 hb
  have h6 : 0 ≤ η * b := mul_nonneg hη hb
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg η]

end RTS.RankExample
