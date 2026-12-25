import RTS.Optimality.BoundAttained.AttainedMinimax
import RTS.Optimality.BoundAttained.AttainedInstancesData

/-!
# Instances of the final theorem (paper: `thm:optimal`)

* `every_cov`: the theorem holds for every covariance `Σ(x)` of the class. The root `A(x)` exists by `LamExData.bd_root`.
* `exists_run`: the conditions on the step, the number of steps and the start can hold together.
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

/-- **The conditions of the theorem can hold together.** For every start there are a level `σ₁` of the noise, a step `h` and a number `n` of steps with the two
bounds of the theorem. -/
theorem exists_run {T : Target U s} {cA : Continuous A} {iA : ∀ x, IsUnit (A x)} {mf : Measurable f} {η : ℝ}
    (H : LocalMinimax.{u, v, w} J κ T cA iA P mf η) (hN : 0 < Fintype.card J) (z₀ : E × E) :
    ∃ ψ : E → ℝ, CS ψ ∧ 0 < frm U P ψ ψ ∧ ∃ cψ : ContDiff ℝ 1 ψ, ∃ c > 0, ∃ p > 0, ∃ (h : ℝ) (n : ℕ) (σ₁ : ℝ) (σ0 : 0 < σ₁) (m : ℝ),
      0 < h ∧ 0 < m ∧ m * σ₁ ^ 2 = n * (2 * Fintype.card J) ∧
        (Follows (alg J h 0 κ n (dirac z₀) mf) (scores T cψ cA iA σ0) (gain P ψ) ((1 + η) * (m * σ₁ ^ 2 * frm U P ψ ψ)) p ∧
          ∀ t, |t| ≤ c / √m → (alg J h 0 κ n (dirac z₀) mf).mse (scores T cψ cA iA σ0) t (mean U ψ f t) ≤ ENNReal.ofReal ((val U f P + η) / m)) ∧
        ∀ M : Method.{u, w} E, Follows M (scores T cψ cA iA σ0) (gain P ψ) ((1 + η) * (m * σ₁ ^ 2 * frm U P ψ ψ)) p →
          ∃ t, |t| ≤ c / √m ∧ ENNReal.ofReal ((val U f P - η) / ((1 + η) * m)) ≤ M.mse (scores T cψ cA iA σ0) t (mean U ψ f t) := by
  obtain ⟨ψ, hψ, F0, cψ, c, c0, p, p0, Γ, Γ0, K⟩ := H
  have Γ1 : 0 < Γ := Γ0
  obtain ⟨δ, δ0, L⟩ := K Γ le_rfl (dirac z₀) (moment_dirac z₀)
  obtain ⟨h, n, h0, hh, k₁, k₂⟩ := exists_step δ0
  have N1 : (0 : ℝ) < Fintype.card J := by exact_mod_cast hN
  have n1 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with z | z
    · rw [z] at k₁; norm_num at k₁
    · exact_mod_cast z
  have q : 0 < 2 * (2 * (Fintype.card J : ℝ)) * Γ / h := by positivity
  have e : √(2 * (2 * (Fintype.card J : ℝ)) * Γ / h) ^ 2 = 2 * (2 * Fintype.card J) * Γ / h := sq_sqrt q.le
  exact ⟨ψ, hψ, F0, cψ, c, c0, p, p0, h, n, √(2 * (2 * Fintype.card J) * Γ / h), sqrt_pos.mpr q, n * h / (2 * Γ), h0, by positivity, by rw [e]; field_simp,
    L h h0 hh n k₁ k₂ _ _ e _ rfl⟩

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
