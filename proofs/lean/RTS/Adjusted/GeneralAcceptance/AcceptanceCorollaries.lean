import RTS.Adjusted.GeneralAcceptance.AcceptanceGeneralTargets
import RTS.Adjusted.GeneralAcceptance.AcceptanceTargetFamilies
import RTS.Adjusted.GeneralAcceptance.AcceptanceMixture

/-!
# The acceptance theorem on families of targets (paper: `cor:acceptance-examples` and the text after `thm:acceptance`)

`Steps M D ℓ ϑ h K` is the setting of `AccMain.length`: the step is `h = ℓ M^{-1/2} D^{1/4}` with `ℓ ≤ 1/9`, and the trajectory has at most
`ϑ D^{1/4}/ℓ` steps. In this setting the rejection rate is at most `c ϑ ℓ²`, in every dimension, with
* `ridge`: `c = (5 + m₃ m₂^{-3/2})/2` for a quadratic function plus ridge functions, for any number of ridge functions with any directions,
* `normal`: `c = 5/2` for every normal law,
* `product`: `c = (5 + N M^{-3/2})/2` for independent coordinates,
* `logistic`: `c = 29/10` for logistic regression with a normal prior and any data set,
* `mixture`: `c = 29/10` for a mixture of two normal laws at any distance.

`logistic_example` is a statement in numbers: `ℓ = 1/9` and `ϑ = 1` give an acceptance rate of at least `0.96`.

`lipschitz` treats a Hessian that is Lipschitz in the operator norm. The Frobenius norm is larger by a factor of at most `√D`, so the bound allows
steps of a fixed arc `h`.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace RTS.AccEx

open Sampler GelScore AccDefs AccExRidge AccExClass AccExMix AccMainRun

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

/-- The class does not depend on the origin. -/
theorem shift (T : Smo U s M N) (c : E) : Smo (fun x => U (x - c)) (fun x => s (x - c)) M N where
  grad x := by
    have h := (T.grad (x - c)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
    exact hasGradientAt_iff_hasFDerivAt.mpr (by simpa [Function.comp_def] using h)
  C1 := T.C1.comp (contDiff_id.sub contDiff_const)
  M0 := T.M0
  lip x y := by simpa using T.lip (x - c) (y - c)
  int := T.int.comp_sub_right c
  C2 := T.C2.comp (contDiff_id.sub contDiff_const)
  N0 := T.N0
  hes x y := by
    have e : ∀ x, fderiv ℝ (fun x => s (x - c)) x = fderiv ℝ s (x - c) := fun x => fderiv_comp_sub c
    rw [e, e]; simpa using T.hes (x - c) (y - c)

section Families

variable {ℓ ϑ h : ℝ} {K : ℕ}

/-- **Ridge functions.** The bound contains neither the number of the ridge functions nor their directions. -/
theorem ridge {ι : Type*} [Fintype ι] {P : E →L[ℝ] E} {a : ι → E} {ψ : ι → ℝ → ℝ} {lam m₂ m₃ A Λ : ℝ} (R : Ridge P a ψ lam m₂ m₃ A Λ)
    (hD : 2 ≤ Module.finrank ℝ E) (m0 : 0 < m₂) (hA : A ≤ √Λ) (S : Steps (lam + m₂ * Λ) (Module.finrank ℝ E) ℓ ϑ h K) :
    1 - pacc (pot P a ψ) (sco P a ψ) h K ≤ (5 + m₃ / m₂ ^ (3 / 2 : ℝ)) / 2 * ϑ * ℓ ^ 2 :=
  rate R.smo hD (ratio ((norm_nonneg P).trans R.quad) m0 R.m₃0 R.Λ0 hA) S

/-- **Normal laws** with the mean `c` and a precision `P` between `m > 0` and `M`. -/
theorem normal {P : E →L[ℝ] E} (sym : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) {m : ℝ} (m0 : 0 < m) (low : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪P x, x⟫) (M0 : 0 < M) (hP : ‖P‖ ≤ M)
    (c : E) (hD : 2 ≤ Module.finrank ℝ E) (S : Steps M (Module.finrank ℝ E) ℓ ϑ h K) :
    1 - pacc (fun x => ⟪P (x - c), x - c⟫ / 2) (fun x => -P (x - c)) h K ≤ 5 / 2 * ϑ * ℓ ^ 2 := by
  have := rate (κ := 0) (shift (AccExClass.normal sym m0 low M0 hP) c) hD (by simp) S
  simpa using this

/-- **Independent coordinates**, with the density `e^{-φᵢ}` for coordinate `i`. -/
theorem product {k : ℕ} {φ : Fin k → ℝ → ℝ} (C3 : ∀ i, ContDiff ℝ 3 (φ i)) (M0 : 0 < M) (N0 : 0 ≤ N) (snd : ∀ i t, |iteratedDeriv 2 (φ i) t| ≤ M)
    (thd : ∀ i t, |iteratedDeriv 3 (φ i) t| ≤ N) (int : ∀ i, Integrable fun t => exp (-φ i t)) (hk : 2 ≤ k) (S : Steps M k ℓ ϑ h K) :
    1 - pacc (fun x : EuclideanSpace ℝ (Fin k) => ∑ i, φ i (x i)) (fun x => WithLp.toLp 2 fun i => -deriv (φ i) (x i)) h K ≤
      (5 + N * M ^ (-(3 / 2) : ℝ)) / 2 * ϑ * ℓ ^ 2 := by
  have hf : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  refine rate (AccExClass.product C3 M0 N0 snd thd int) (by rwa [hf]) (le_of_eq ?_) (by rwa [hf])
  rw [mul_assoc, ← rpow_add M0]; norm_num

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

/-- **Two modes.** The bound holds for the mixture of the normal laws `N(μ, I)` and `N(-μ, I)` with `M = 1 + |μ|²`, for every `μ`. The chain may still take
a long time to move from one mode to the other. The bound says nothing about this time. -/
theorem mixture (μ : E) (hD : 2 ≤ Module.finrank ℝ E) (S : Steps (1 + ‖μ‖ ^ 2) (Module.finrank ℝ E) ℓ ϑ h K) :
    1 - pacc (mix μ) (mixs μ) h K ≤ 29 / 10 * ϑ * ℓ ^ 2 :=
  (rate (AccExMix.mixture μ) hD (mixture_ratio μ) S).trans (le_of_eq (by ring))

end Families

/-- **A Hessian that is Lipschitz in the operator norm**, with the constant `N₂`, is Lipschitz in the Frobenius norm with the constant `√D N₂`. -/
theorem of_operator (T : Tar U s M) (C2 : ContDiff ℝ 2 s) {N₂ : ℝ} (N0 : 0 ≤ N₂) (hes : ∀ x y, ‖fderiv ℝ s x - fderiv ℝ s y‖ ≤ N₂ * ‖x - y‖) :
    Smo U s M (√(Module.finrank ℝ E) * N₂) where
  toTar := T
  C2 := C2
  N0 := by positivity
  hes x y := by
    refine (AccFro.fro_le_dim (κ := N₂ * ‖x - y‖) fun z => (ContinuousLinearMap.le_opNorm _ z).trans (by gcongr; exact hes x y)).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _)]; ring

/-- **Steps of a fixed arc.** If only the operator norm of the Hessian is Lipschitz, then the theorem allows the step `h = ℓ M^{-1/2}`, which does not grow with
the dimension. A trajectory of length `ϑ (D/M)^{1/2}` then has a number of steps of the order `√D`. -/
theorem lipschitz (T : Tar U s M) (C2 : ContDiff ℝ 2 s) {N₂ : ℝ} (N0 : 0 ≤ N₂) (hes : ∀ x y, ‖fderiv ℝ s x - fderiv ℝ s y‖ ≤ N₂ * ‖x - y‖)
    (hD : 2 ≤ Module.finrank ℝ E) {ℓ ϑ h : ℝ} (l0 : 0 ≤ ℓ) (l1 : ℓ ≤ 1 / 9) (hh : h = ℓ * M ^ (-(1 / 2) : ℝ)) {K : ℕ}
    (hK : K * h ≤ ϑ * √(Module.finrank ℝ E / M)) :
    1 - pacc U s h K ≤ (5 / √(Module.finrank ℝ E) + N₂ * M ^ (-(3 / 2) : ℝ)) / 2 * ϑ * ℓ ^ 2 := by
  have M0 := T.M0
  have D0 := AccMain.dim_pos hD
  have D1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E)
  have m0 : 0 < √M := sqrt_pos.mpr M0
  have w0 : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
  have e1 : M ^ (-(1 / 2) : ℝ) = (√M)⁻¹ := by rw [rpow_neg M0.le, sqrt_eq_rpow]
  have e3 : M ^ (-(3 / 2) : ℝ) = (√M ^ 3)⁻¹ := by rw [rpow_neg M0.le, AccMainRun.pow_eq M0.le]
  have mm : √M ^ 2 = M := sq_sqrt M0.le
  have dd : √(Module.finrank ℝ E : ℝ) ^ 2 = Module.finrank ℝ E := sq_sqrt D0.le
  have sq : M * h ^ 2 = ℓ ^ 2 := by
    rw [hh, e1, mul_pow, inv_pow, mm]; field_simp
  have h0 : 0 ≤ h := by rw [hh]; positivity
  have small : M * h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E) := by
    rw [sq]
    have : 1 ≤ √(Module.finrank ℝ E : ℝ) := one_le_sqrt.mpr D1
    nlinarith
  refine (AccMain.main (of_operator T C2 N0 hes) hD h0 small K).trans ?_
  rw [sqrt_div D0.le] at hK
  have h2 : h ^ 2 = ℓ ^ 2 / √M ^ 2 := by rw [mm, eq_div_iff M0.ne', ← sq]; ring
  rw [e3, AccMainRun.pow_eq M0.le]
  calc (5 * √M ^ 3 + √(Module.finrank ℝ E) * N₂) / 2 * K * h ^ 3 / Module.finrank ℝ E
      = (5 * √M ^ 3 + √(Module.finrank ℝ E) * N₂) / 2 * (K * h) * h ^ 2 / √(Module.finrank ℝ E) ^ 2 := by rw [dd]; ring
    _ ≤ (5 * √M ^ 3 + √(Module.finrank ℝ E) * N₂) / 2 * (ϑ * (√(Module.finrank ℝ E) / √M)) * h ^ 2 / √(Module.finrank ℝ E) ^ 2 := by gcongr
    _ = _ := by rw [h2]; field_simp

end RTS.AccEx
