import RTS.Optimality.BoundAttained.AttainedMinimax
import RTS.Optimality.BoundAttained.AttainedInstancesData

/-!
# Instances of the final theorem (paper: `thm:optimal`)

* `every_cov`: the theorem holds for every covariance `Σ(x)` of the class. The root `A(x)` exists by `LamExData.bd_root`.
* `normal`: the standard normal target, errors with the covariance `σ₁² I` and `f(x) = e · x`. The constant is `|e|²`.
* `logistic`: logistic regression with a Gaussian prior, for every data set. The covariance of the errors is a diagonal matrix that depends on the position.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamEx

open LamMeth LamMainUsed LamMainVal LamMain LamExData InfoOracle InfoValue OptField OptAll CovaAlgo CovaInst StrnCase
open OverDeriv (Cx)
open LogisticBias (score)

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type v} [Fintype J] {U f : E → ℝ} {s : E → E} {S P A : E → E →L[ℝ] E} {g₀ Λ κ : ℝ}

/-- **The theorem holds for every covariance of the class.** The matrix `Σ(x)` is symmetric and at least `g₀ > 0`, and its derivatives are bounded. -/
theorem every_cov [Nontrivial E] (T : Target U s) (C : Cov S P g₀ Λ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (hf : Cx f) {q : ℕ} {A₀ : ℝ}
    (hp : ∀ x, |f x| ≤ A₀ * (1 + ‖x‖ ^ 2) ^ q) : ∃ (A : E → E →L[ℝ] E) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)),
      (∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = S x a) ∧ ∀ η > 0, LocalMinimax.{u, v, w} J κ T cA iA P hf.1.continuous.measurable η := by
  obtain ⟨A, bA, hA⟩ := bd_root C
  exact ⟨A, bA.1.continuous, root_unit C hA, hA, fun η η0 => minimax T C bA hA κ0 hN hf hp η0⟩

/-- **The standard normal target.** For errors with the covariance `σ₁² I` and `f(x) = e · x` all conditions of the theorem hold, and the constant is `|e|²`. -/
theorem normal [Nontrivial E] {e : E} (he : e ≠ 0) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) :
    val (fun x : E => ‖x‖ ^ 2 / 2) (fun x => ⟪e, x⟫) (fun _ => ContinuousLinearMap.id ℝ E) = ‖e‖ ^ 2 ∧
      ∀ η > 0, LocalMinimax.{u, v, w} J κ (normal_target (E := E)) (A := fun _ => ContinuousLinearMap.id ℝ E) continuous_const (fun _ => isUnit_one)
        (fun _ => ContinuousLinearMap.id ℝ E) (CovaMain.cx_mean e).1.continuous.measurable η :=
  ⟨normal_val he, fun η η0 => minimax (normal_target (E := E)) cov_one (CutSharp.BD.const _) (fun x a => by rw [ContinuousLinearMap.adjoint_id]; rfl) κ0 hN
    (CovaMain.cx_mean e) (linear_growth e) η0⟩

/-- **Logistic regression with a Gaussian prior** of precision `lam`, for every data set `(a i, y i)`, with errors whose covariance is the diagonal matrix with
the entries `σ₁² (1 + σ(e_j · x))²`, where `σ` is the logistic function. The covariance depends on the position. All conditions of the theorem hold for the
posterior mean in every direction `e ≠ 0`, and the constant is positive. -/
theorem logistic [Nontrivial E] {I : Type*} [Fintype I] (a : I → E) (y : I → ℝ) {lam : ℝ} (l0 : 0 < lam) {e : E} (he : e ≠ 0) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) : ∃ (A : E → E →L[ℝ] E) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)),
      (∀ x b, A x (ContinuousLinearMap.adjoint (A x) b) = cov (wx E) wave x b) ∧ (∃ x x' : E, cov (wx E) wave x ≠ cov (wx E) wave x') ∧
      0 < val (fun x => ∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2) (fun x => ⟪e, x⟫) (fun x => Ring.inverse (cov (wx E) wave x)) ∧
      ∀ η > 0, LocalMinimax.{u, v, w} J κ (of_size (logistic_target a y l0)) cA iA (fun x => Ring.inverse (cov (wx E) wave x))
        (CovaMain.cx_mean e).1.continuous.measurable η := by
  obtain ⟨Λ, C⟩ := cov_data (w' := wx E) (ξ := wave) wave_bd one_pos wave_low
  have T := of_size (logistic_target (E := E) a y l0)
  obtain ⟨A, cA, iA, hA, H⟩ := every_cov.{u, v, w} (J := J) T C κ0 hN (CovaMain.cx_mean e) (linear_growth e)
  exact ⟨A, cA, iA, hA, wave_varies, val_pos T C (CovaMain.cx_mean e) ⟨e, 0, by simpa using he⟩, H⟩

end RTS.LamEx
