import RTS.Accuracy.TwoSided.PoissonThreeTests

/-!
# The statistical error of kinetic Langevin dynamics between two bounds at every friction (paper: `prop:two-sided`)

Let `gen φ = f - c` with `f` a function of the position, `A = E |∇_v φ|²` and `Λ = Δ + s · ∇`. The three identities of the module
`DuoForm` give:
* `low_bound`: `(E_π [(f - c) u])² ≤ A E_π |∇u|²` for every `u` in the class.
* `high_bound`: `(E [φ Λu])² ≤ A (γ² E_π |∇u|² + E_π |∇²u|²)` for every `u` in the class.
* `split_low` and `split_high`: if `Λψ = f - c` then `A = E_π |∇ψ|² + E |∇_v φ - ∇ψ|²` and
  `A = E_π |∇ψ|² + E_π |∇²ψ|² / γ² - E |∇_v φ - ∇ψ - ∇²ψ v / γ|²`.
* `two_sided`: `E_π |∇ψ|² ≤ A ≤ E_π |∇ψ|² + E_π |∇²ψ|² / γ²`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.DuoBound

open DerivNorm StepExpansion CurveTaylor RandomStep KineticRefresh StepSplitting BiasTerm BiasFormula ExplGrad GrowExpand
  HypoBoch HypoGrad ExplThird ExplNoise DuoForm
open ChainGenerator (gauss_second gen)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {Cv γ : ℝ} {s : E → E}

section bounds
variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E} {φ : E × E → ℝ} {f u ψ : E → ℝ} {c : ℝ}

theorem Kf_sq (Q : Quad V Cv) (P : Prd V Γ s pr) (t : Test V Γ fun z : E × E => u z.1) (γ : ℝ) :
    ∫ z, ‖Kf γ u z‖ ^ 2 ∂pr.prod (stdGaussian E) = γ ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂pr + ∫ x, hs2 u x ∂pr := by
  have := P.prob
  rw [integral_prod _ (P.int _ (SC_normsq Q.nonneg (Kf_sc Q t γ)))]
  simp only [(Kf_moment (smooth_of t.1) γ _).2]
  rw [integral_add ((int1 P (F := fun x => ‖fderiv ℝ u x‖ ^ 2) (d2_sc Q.nonneg t)).const_mul _) (int1 P (hs2_sc Q.nonneg t)),
    integral_const_mul]

theorem gvG_sq (P : Prd V Γ s pr) (t : Test V Γ fun z : E × E => u z.1) :
    ∫ z, ‖gv (fun z : E × E => fderiv ℝ u z.1 z.2) z‖ ^ 2 ∂pr.prod (stdGaussian E) = ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂pr := by
  simp only [gvG_norm (smooth_of t.1)]
  exact mean_fst P fun x => ‖fderiv ℝ u x‖ ^ 2

/-- The Cauchy-Schwarz inequality for fields in the class. -/
theorem field_cs (Q : Quad V Cv) (P : Prd V Γ s pr) {X Y : E × E → E} (hX : SC V X) (hY : SC V Y) :
    (∫ z, ⟪X z, Y z⟫ ∂pr.prod (stdGaussian E)) ^ 2 ≤
      (∫ z, ‖X z‖ ^ 2 ∂pr.prod (stdGaussian E)) * ∫ z, ‖Y z‖ ^ 2 ∂pr.prod (stdGaussian E) := by
  have k := pow_le_pow_left₀ (abs_nonneg _) (cs_bound (.of_quad Q) P hX hY) 2
  rwa [sq_abs, mul_pow, sq_sqrt (integral_nonneg fun _ => by positivity), sq_sqrt (integral_nonneg fun _ => by positivity)] at k

/-- **The lower bound for every test function.** `(E_π [(f - c) u])² ≤ E |∇_v φ|² E_π |∇u|²`. -/
theorem low_bound (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (h : Test V Γ φ) (e : ∀ z, gen s γ φ z = f z.1 - c) (t : Test V Γ fun z : E × E => u z.1) :
    (∫ x, (f x - c) * u x ∂pr) ^ 2 ≤ (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂pr := by
  rw [low_id Q P scs ps h e t, neg_sq, ← gvG_sq P t]
  exact field_cs Q P (SC_gv Q.nonneg h.1) (gvG_sc Q t)

/-- **The bound for the mean of `φ Λu`.** `(E [φ Λu])² ≤ E |∇_v φ|² (γ² E_π |∇u|² + E_π |∇²u|²)`. -/
theorem high_bound (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (h : Test V Γ φ) (e : ∀ z, gen s γ φ z = f z.1 - c) (t : Test V Γ fun z : E × E => u z.1) :
    (∫ z, φ z * OverStep.gen s u z.1 ∂pr.prod (stdGaussian E)) ^ 2 ≤ (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) *
      (γ ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂pr + ∫ x, hs2 u x ∂pr) := by
  rw [high_id Q P scs ps h e t, neg_sq, ← Kf_sq Q P t γ]
  exact field_cs Q P (SC_gv Q.nonneg h.1) (Kf_sc Q t γ)

/-- The mean of the square of a difference of fields. -/
theorem field_sub (Q : Quad V Cv) (P : Prd V Γ s pr) {X Y : E × E → E} (hX : SC V X) (hY : SC V Y) :
    ∫ z, ‖X z - Y z‖ ^ 2 ∂pr.prod (stdGaussian E) = ∫ z, ‖X z‖ ^ 2 ∂pr.prod (stdGaussian E) -
      2 * ∫ z, ⟪X z, Y z⟫ ∂pr.prod (stdGaussian E) + ∫ z, ‖Y z‖ ^ 2 ∂pr.prod (stdGaussian E) := by
  have V0 := Q.nonneg
  have i1 := P.int _ (SC_normsq V0 hX)
  have i2 := P.int _ (SC_normsq V0 hY)
  have i3 := P.int _ (SC_inner V0 hX hY)
  have i4 : Integrable (fun z => ‖X z‖ ^ 2 - 2 * ⟪X z, Y z⟫) (pr.prod (stdGaussian E)) := i1.sub (i3.const_mul _)
  simp only [norm_sub_sq_real]
  rw [integral_add i4 i2, integral_sub i1 (i3.const_mul _), integral_const_mul]

/-- **The first identity.** If `Λψ = f - c` then `E |∇_v φ|² = E_π |∇ψ|² + E |∇_v φ - ∇ψ|²`. The field `∇ψ(x)` is the velocity
gradient of `v · ∇ψ(x)`. -/
theorem split_low (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (h : Test V Γ φ) (e : ∀ z, gen s γ φ z = f z.1 - c) (t : Test V Γ fun z : E × E => ψ z.1)
    (l : ∀ x, OverStep.gen s ψ x = f x - c) :
    ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E) = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂pr +
      ∫ z, ‖gv φ z - gv (fun z : E × E => fderiv ℝ ψ z.1 z.2) z‖ ^ 2 ∂pr.prod (stdGaussian E) := by
  have a := low_id Q P scs ps h e t
  have b := ibp Q P scs t t
  simp only [l, ← pow_two, norm_d] at b
  have i1 := int1 P (F := fun x => ‖fderiv ℝ ψ x‖ ^ 2) (d2_sc Q.nonneg t)
  have i2 : Integrable (fun x => ψ x * (f x - c)) pr := by
    simpa only [l] using int1 P (F := fun x => ψ x * OverStep.gen s ψ x) (SC_mul Q.nonneg t.1 (test_L Q scs ps t).1)
  rw [integral_add i1 i2] at b
  simp only [mul_comm (f _ - c)] at a
  rw [field_sub Q P (SC_gv Q.nonneg h.1) (gvG_sc Q t), gvG_sq P t]
  linarith

/-- **The second identity.** If `Λψ = f - c` then
`E |∇_v φ|² = E_π |∇ψ|² + E_π |∇²ψ|² / γ² - E |∇_v φ - (γ ∇ψ + ∇²ψ v) / γ|²`. -/
theorem split_high (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (γ0 : 0 < γ) (h : Test V Γ φ) (e : ∀ z, gen s γ φ z = f z.1 - c) (t : Test V Γ fun z : E × E => ψ z.1)
    (l : ∀ x, OverStep.gen s ψ x = f x - c) :
    ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E) = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂pr + (∫ x, hs2 ψ x ∂pr) / γ ^ 2 -
      ∫ z, ‖gv φ z - γ⁻¹ • Kf γ ψ z‖ ^ 2 ∂pr.prod (stdGaussian E) := by
  have a := high_id Q P scs ps h e t
  simp only [l] at a
  rw [energy Q P scs ps h e, neg_inj] at a
  rw [field_sub Q P (SC_gv Q.nonneg h.1) ((Kf_sc Q t γ).smul γ⁻¹)]
  simp only [norm_smul, mul_pow, real_inner_smul_right, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul, integral_const_mul, ← a, Kf_sq Q P t γ]
  field_simp
  ring

/-- **The two-sided bound at every friction.** If `gen φ = f - c` and `Λψ = f - c`, then
`E_π |∇ψ|² ≤ E |∇_v φ|² ≤ E_π |∇ψ|² + E_π |∇²ψ|² / γ²`. -/
theorem two_sided (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (γ0 : 0 < γ) (h : Test V Γ φ) (e : ∀ z, gen s γ φ z = f z.1 - c) (t : Test V Γ fun z : E × E => ψ z.1)
    (l : ∀ x, OverStep.gen s ψ x = f x - c) :
    ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂pr ≤ ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E) ∧
      ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E) ≤ ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂pr + (∫ x, hs2 ψ x ∂pr) / γ ^ 2 := by
  constructor
  · rw [split_low Q P scs ps h e t l]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => by positivity)
  · rw [split_high Q P scs ps γ0 h e t l]
    exact sub_le_self _ (integral_nonneg fun _ => by positivity)

end bounds

end RTS.DuoBound
