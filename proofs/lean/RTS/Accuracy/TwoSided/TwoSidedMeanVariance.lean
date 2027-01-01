import RTS.Accuracy.TwoSided.TwoSidedValue
import RTS.Accuracy.TwoSided.TwoSidedGaussian

/-!
# The variance of a Gaussian target (paper: `prop:two-sided` and the text after it)

The target is `N(0, I / m)` with the score `s(x) = - m x`, and `e` is a vector. `DuoGauss` gives one solution for the function `⟨e, x⟩²`. Here
the results hold for every solution of the kinetic Poisson equation in the class, and `V(f)` is the supremum `DuoValue.value`.
* `same_gv`: two solutions have the same velocity gradient, on every target. So `E |∇_v φ|²` depends on the target, the friction and `f`
  alone.
* `quad_var`: the variance of `⟨e, x⟩²` is `2 |e|⁴ / m²`.
* `quad_all`: for `f(x) = ⟨e, x⟩²` one has `V(f) = |e|⁴ / m³` and `E |∇_v φ|² = V(f) + |e|⁴ / (m² γ²)`, which is
  `V(f) + (Var f - m V(f)) / γ²`. So the upper bound of the proposition is an equality at every friction.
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

end RTS.DuoEx
