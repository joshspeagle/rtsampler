import RTS.Accuracy.ErrorOfAverages.AverageFrictionChoice
import RTS.Accuracy.TwoSided.TwoSidedGaussian

/-!
# The mean and the variance of a Gaussian target (paper: `prop:two-sided` and the text after it)

The target is `N(0, I / m)` with the score `s(x) = - m x`, and `e` is a vector. `DuoGauss` gives one solution for each of the two functions
`⟨e, x⟩` and `⟨e, x⟩²`. Here the results hold for every solution of the kinetic Poisson equation in the class, and `V(f)` is the supremum
`DuoValue.value`.
* `same_gv`: two solutions have the same velocity gradient, on every target. So `E |∇_v φ|²` depends on the target, the friction and `f`
  alone.
* `lin_all`: for `f(x) = ⟨e, x⟩` one has `E |∇_v φ|² = V(f) = |e|² / m²` at every friction. The lower bound is an equality.
* `quad_var`: the variance of `⟨e, x⟩²` is `2 |e|⁴ / m²`.
* `quad_all`: for `f(x) = ⟨e, x⟩²` one has `V(f) = |e|⁴ / m³` and `E |∇_v φ|² = V(f) + |e|⁴ / (m² γ²)`, which is
  `V(f) + (Var f - m V(f)) / γ²`. The upper bound of `DuoValue.value_two` is an equality at every friction.
* `lin_lead`, `quad_lead`: the two leading terms `2 γ E |∇_v φ|²` for the standard normal target are `2 γ |e|²` and
  `2 (γ + 1 / γ) |e|⁴`. The second one is smallest at `γ = 1`, and at the default friction `0.7` it is less than 7% above this minimum.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.DuoEx

open DerivNorm StepExpansion CurveTaylor RandomStep KineticRefresh StepSplitting BiasTerm BiasFormula ExplGrad GrowExpand HypoBoch
  HypoGrad HypoSize HypoEq DuoForm DuoBound DuoSpace DuoValue DuoGauss
open ChainGenerator (gen)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m γ : ℝ}

/-- **Two solutions have the same velocity gradient.** So `E |∇_v φ|²` depends on the target, the friction and `f` alone. -/
theorem same_gv {U : E → ℝ} {s : E → E} {η lam : ℝ} (T : Target U s η lam) (γ0 : 0 < γ) {φ φ' : E × E → ℝ}
    (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (h' : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ') {f : E → ℝ} {c c' : ℝ}
    (e : ∀ z, gen s γ φ z = f z.1 - c) (e' : ∀ z, gen s γ φ' z = f z.1 - c') (z : E × E) : gv φ z = gv φ' z := by
  have u := HypoEq.unique T γ0 h h' e e'
  refine ext_inner_right ℝ fun w => ?_
  rw [gv_inner, gv_inner, funext u, fderiv_add_const]

/-- **The mean of a Gaussian target attains the lower bound** at every friction, for every solution. -/
theorem lin_all (m0 : 0 < m) (γ0 : 0 < γ) (e : E) {φ : E × E → ℝ} (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {c : ℝ}
    (hφ : ∀ z, gen (fun x : E => -(m • x)) γ φ z = ⟪e, z.1⟫ - c) :
    value (fun x : E => m / 2 * ‖x‖ ^ 2) (fun x => ⟪e, x⟫) = ‖e‖ ^ 2 / m ^ 2 ∧
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) = ‖e‖ ^ 2 / m ^ 2 := by
  have T := gauss_target (E := E) m0
  obtain ⟨φ', ψ, t', g', tψ, l, a, b⟩ := gauss_linear m0 γ e
  refine ⟨?_, ?_⟩
  · rw [value_eq T (ExplSize.mean_fn e).1 tψ (c := 0) (fun x => by rw [l, sub_zero]), a]
  · simp only [same_gv T γ0 h t' (f := fun x => ⟪e, x⟫) (c' := 0) hφ (fun z => by rw [g', sub_zero]), b]

/-- **The variance of `⟨e, x⟩²`** under `N(0, I / m)`, from Bochner's formula. -/
theorem quad_var (m0 : 0 < m) (e : E) :
    ∫ x, (⟪e, x⟫ ^ 2 - ∫ y, ⟪e, y⟫ ^ 2 ∂volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) ^ 2
      ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) = 2 * ‖e‖ ^ 4 / m ^ 2 := by
  have T := gauss_target (E := E) m0
  obtain ⟨P, scs, ps, cs⟩ := setting T
  have V0 := (ExplSize.quadN (E := E)).nonneg
  obtain ⟨-, ψ, -, -, t, l, a, b, -⟩ := gauss_quad m0 one_pos e
  have hs : ∀ x, HasFDerivAt (fun x : E => -(m • x)) (-(m • ContinuousLinearMap.id ℝ E)) x := fun x =>
    ((hasFDerivAt_id x).const_smul m).neg
  have k := (bochner ExplSize.quadN P scs ps (H := fun _ => m • ContinuousLinearMap.id ℝ E) hs cs t).2
  have pt : ∀ x, (∑ i, ∑ j, dir (stdOrthonormalBasis ℝ E j) (dir (stdOrthonormalBasis ℝ E i) ψ) x ^ 2 +
      ∑ i, dir (stdOrthonormalBasis ℝ E i) ψ x * fderiv ℝ ψ x ((m • ContinuousLinearMap.id ℝ E) (stdOrthonormalBasis ℝ E i))) =
      hs2 ψ x + m * ‖fderiv ℝ ψ x‖ ^ 2 := fun x => by
    rw [← norm_d, mul_sum]
    refine congrArg₂ _ rfl (sum_congr rfl fun i _ => ?_)
    have a : (m • ContinuousLinearMap.id ℝ E) (stdOrthonormalBasis ℝ E i) = m • stdOrthonormalBasis ℝ E i := rfl
    rw [a, map_smul, smul_eq_mul, dir]; ring
  simp only [pt, l] at k
  have mean := mean_right T t l
  rw [integral_add (int1 P (hs2_sc V0 t)) ((int1 P (F := fun x => ‖fderiv ℝ ψ x‖ ^ 2) (d2_sc V0 t)).const_mul m),
    integral_const_mul, a, b] at k
  rw [mean, ← k]; field_simp; ring

/-- **The square of a coordinate of a Gaussian target attains the upper bound** at every friction, for every solution. -/
theorem quad_all (m0 : 0 < m) (γ0 : 0 < γ) (e : E) {φ : E × E → ℝ} (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {c : ℝ}
    (hφ : ∀ z, gen (fun x : E => -(m • x)) γ φ z = ⟪e, z.1⟫ ^ 2 - c) :
    value (fun x : E => m / 2 * ‖x‖ ^ 2) (fun x => ⟪e, x⟫ ^ 2) = ‖e‖ ^ 4 / m ^ 3 ∧
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) =
      ‖e‖ ^ 4 / m ^ 3 + ‖e‖ ^ 4 / m ^ 2 / γ ^ 2 ∧
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) =
      value (fun x : E => m / 2 * ‖x‖ ^ 2) (fun x => ⟪e, x⟫ ^ 2) +
        (∫ x, (⟪e, x⟫ ^ 2 - ∫ y, ⟪e, y⟫ ^ 2 ∂volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) ^ 2
          ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) -
            m * value (fun x : E => m / 2 * ‖x‖ ^ 2) (fun x => ⟪e, x⟫ ^ 2)) / γ ^ 2 := by
  have T := gauss_target (E := E) m0
  obtain ⟨φ', ψ, t', g', tψ, l, a, -, b⟩ := gauss_quad m0 γ0 e
  have tf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => (fun x : E => ⟪e, x⟫ ^ 2) z.1 := by
    have := quad_sc 1 0 0 e; simpa using this
  have v : value (fun x : E => m / 2 * ‖x‖ ^ 2) (fun x => ⟪e, x⟫ ^ 2) = ‖e‖ ^ 4 / m ^ 3 := by rw [value_eq T tf tψ l, a]
  have w : ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) =
      ‖e‖ ^ 4 / m ^ 3 + ‖e‖ ^ 4 / m ^ 2 / γ ^ 2 := by
    simp only [same_gv T γ0 h t' (f := fun x => ⟪e, x⟫ ^ 2) hφ g', b]
  refine ⟨v, w, ?_⟩
  rw [w, v, quad_var m0 e]; field_simp; ring

/-- **The leading term for the mean of a standard normal target** is `2 γ |e|²`, which is proportional to the friction. -/
theorem lin_lead (γ0 : 0 < γ) (e : E) {φ : E × E → ℝ} (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {c : ℝ}
    (hφ : ∀ z, gen (fun x : E => -((1 : ℝ) • x)) γ φ z = ⟪e, z.1⟫ - c) :
    2 * γ * ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x : E => -((1 : ℝ) / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) = 2 * γ * ‖e‖ ^ 2 := by
  rw [(lin_all one_pos γ0 e h hφ).2]; ring

/-- **The leading term for the second moment of a standard normal target** is `2 (γ + 1 / γ) |e|⁴`. It is smallest at `γ = 1`, and at the
friction `0.7` it is less than 7% above the minimum. -/
theorem quad_lead (γ0 : 0 < γ) (e : E) {φ : E × E → ℝ} (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {c : ℝ}
    (hφ : ∀ z, gen (fun x : E => -((1 : ℝ) • x)) γ φ z = ⟪e, z.1⟫ ^ 2 - c) :
    2 * γ * ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x : E => -((1 : ℝ) / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) =
        2 * (γ + 1 / γ) * ‖e‖ ^ 4 ∧
      4 * ‖e‖ ^ 4 ≤ 2 * (γ + 1 / γ) * ‖e‖ ^ 4 ∧ (γ = 1 → 2 * (γ + 1 / γ) * ‖e‖ ^ 4 = 4 * ‖e‖ ^ 4) ∧
      (γ = 7 / 10 → 2 * (γ + 1 / γ) * ‖e‖ ^ 4 ≤ 1.07 * (4 * ‖e‖ ^ 4)) := by
  have e0 : 0 ≤ ‖e‖ ^ 4 := by positivity
  refine ⟨?_, ?_, fun g => ?_, fun g => ?_⟩
  · rw [(quad_all one_pos γ0 e h hφ).2.1]; field_simp
  · refine mul_le_mul_of_nonneg_right ?_ e0
    have : 2 * (γ + 1 / γ) - 4 = 2 * (γ - 1) ^ 2 / γ := by field_simp; ring
    have : 0 ≤ 2 * (γ - 1) ^ 2 / γ := by positivity
    linarith
  · rw [g]; ring
  · rw [g, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) e0

end RTS.DuoEx
