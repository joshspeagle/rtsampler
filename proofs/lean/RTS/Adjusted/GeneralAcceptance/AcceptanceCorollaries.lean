import RTS.Adjusted.GeneralAcceptance.AcceptanceGeneralTargets
import RTS.Adjusted.GeneralAcceptance.AcceptanceTargetFamilies

/-!
# The acceptance theorem for logistic regression (paper: `cor:acceptance-examples` and the text after `thm:acceptance`)

`Steps M D ℓ ϑ h K` is the setting of `AccMain.length`: the step is `h = ℓ M^{-1/2} D^{1/4}` with `ℓ ≤ 1/9`, and the trajectory has at most
`ϑ D^{1/4}/ℓ` steps.

`logistic`: in this setting the rejection rate for logistic regression with a normal prior is at most `29/10 · ϑ ℓ²`, for every data set and in
every dimension. `logistic_example` is a statement in numbers: `ℓ = 1/9` and `ϑ = 1` give an acceptance rate of at least `0.96`.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace RTS.AccEx

open Sampler GelScore AccDefs AccExRidge AccExClass AccMainRun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {U : E → ℝ} {s : E → E} {M N : ℝ}

/-- The step and the number of steps in the units of a target with the curvature `M`. -/
structure Steps (M : ℝ) (D : ℕ) (ℓ ϑ h : ℝ) (K : ℕ) : Prop where
  l0 : 0 < ℓ
  l1 : ℓ ≤ 1 / 9
  arc : h = ℓ * M ^ (-(1 / 2) : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ)
  num : (K : ℝ) ≤ ϑ * (D : ℝ) ^ (1 / 4 : ℝ) / ℓ

/-- `AccMain.length` for a class of targets on which the ratio `N M^{-3/2}` is at most `κ`. -/
theorem rate (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {κ ℓ ϑ h : ℝ} {K : ℕ} (hN : N ≤ κ * M ^ (3 / 2 : ℝ))
    (S : Steps M (Module.finrank ℝ E) ℓ ϑ h K) : 1 - pacc U s h K ≤ (5 + κ) / 2 * ϑ * ℓ ^ 2 := by
  have M0 := T.M0
  have D0 := AccMain.dim_pos hD
  have l0 := S.l0
  have t0 : 0 ≤ ϑ := by
    have h1 : 0 ≤ ϑ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) / ℓ := (Nat.cast_nonneg K).trans S.num
    rw [mul_div_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  have r : N * M ^ (-(3 / 2) : ℝ) ≤ κ := by
    rw [rpow_neg M0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact hN
  refine (AccMain.length T hD l0 S.l1 S.arc S.num).trans ?_
  gcongr

section Families

variable {ℓ ϑ h : ℝ} {K : ℕ}

/-- **Logistic regression with a normal prior.** The bound holds for every data set, with `M = λ + Λ/4`, where `Λ` is the largest eigenvalue of
`∑ᵢ aᵢ aᵢᵀ`. -/
theorem logistic {ι : Type*} [Fintype ι] {a : ι → E} {y : ι → ℝ} {lam Λ : ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (l0 : 0 < lam) (Λ0 : 0 ≤ Λ)
    (hΛ : ∀ x, ∑ i, ⟪a i, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2) (hD : 2 ≤ Module.finrank ℝ E) (S : Steps (lam + 1 / 4 * Λ) (Module.finrank ℝ E) ℓ ϑ h K) :
    1 - pacc (nlp a y lam) (LogisticBias.full (fun i => LogisticBias.score (a i) (y i)) lam) h K ≤ 29 / 10 * ϑ * ℓ ^ 2 := by
  have := rate (AccExClass.logistic hy l0 (sqrt_nonneg Λ) (len_le Λ0 hΛ) Λ0 hΛ) hD (logistic_ratio l0 Λ0 le_rfl) S
  refine this.trans (le_of_eq (by ring))

/-- **The bound in numbers**: with the step `h = M^{-1/2} D^{1/4}/9` and at most `9 D^{1/4}` steps, the acceptance rate for the posterior of a logistic
regression is at least `0.96`, for every data set and in every dimension. -/
theorem logistic_example {ι : Type*} [Fintype ι] {a : ι → E} {y : ι → ℝ} {lam Λ : ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (l0 : 0 < lam) (Λ0 : 0 ≤ Λ)
    (hΛ : ∀ x, ∑ i, ⟪a i, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2) (hD : 2 ≤ Module.finrank ℝ E) (S : Steps (lam + 1 / 4 * Λ) (Module.finrank ℝ E) (1 / 9) 1 h K) :
    0.96 ≤ pacc (nlp a y lam) (LogisticBias.full (fun i => LogisticBias.score (a i) (y i)) lam) h K := by
  have := logistic hy l0 Λ0 hΛ hD S
  norm_num at this ⊢
  linarith

end Families

end RTS.AccEx
