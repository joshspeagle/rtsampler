import RTS.HighDim.ProductQuartic.QuarticCertifiedValues
import RTS.HighDim.ProductQuartic.ProductBiasEquation

/-!
# The solution of the one-coordinate equation in closed form (paper: `res:product-quartic`(ii))

`explicit`: every solution of `ψ₁'' - L₁' ψ₁' = L₁ - E L₁` whose derivative grows slower than every `e^{ε L₁}` has
`ψ₁'(x) = e^{L₁(x)} ∫_{-∞}^x (L₁ - E L₁) e^{-L₁}`. Hence `coef` states the limit of the bias coefficient for the function `ψ_L`
of the paper, and `langevin` the equation that it solves.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

namespace RTS.MeanPsi

open Sampler MartsLimit MeanStart MeanResponse MeanDuhamel MeanShadow MeanIbp MeanAmplitude MeanSol MeanMoment MeanPhi
open MeanFree (Po)

variable {L l l1 ψ p q : ℝ → ℝ}

/-- The derivative of `ψ₁` in the paper. -/
noncomputable def dpsi (L : ℝ → ℝ) (x : ℝ) : ℝ := exp (L x) * ∫ y in Iic x, (L y - ∫ t, L t ∂pr L) * exp (-L y)

/-- **The closed form of the solution** of slow growth. -/
theorem explicit (P : Po L l l1) (hL : Tendsto L atBot atTop) (S : Sol L l ψ p q) (x : ℝ) : p x = dpsi L x := by
  obtain ⟨F0, -⟩ := zero_mean P
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ t, L t ∂pr L := ⟨_, rfl⟩
  have eq := S.eq
  unfold dpsi
  rw [← hm] at F0 ⊢
  rw [← hm] at eq
  have d : ∀ y ∈ Iic x, HasDerivAt (fun y => exp (-L y) * p y) ((L y - m) * exp (-L y)) y := fun y _ => by
    refine (((P.d0 y).fun_neg.exp).fun_mul (S.d2 y)).congr_deriv ?_
    linear_combination exp (-L y) * eq y
  obtain ⟨C, hC⟩ := S.gr (1 / 2) (by norm_num)
  have t : Tendsto (fun y => exp (-L y) * p y) atBot (𝓝 0) := by
    have t1 : Tendsto (fun y => C * exp (-(1 / 2 * L y))) atBot (𝓝 0) := by
      have := (tendsto_exp_neg_atTop_nhds_zero.comp (hL.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).const_mul C
      rw [mul_zero] at this
      exact this
    refine squeeze_zero_norm (fun y => ?_) t1
    rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (hC y) (exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm, ← exp_add]; congr 2; ring
  have := integral_Iic_of_hasDerivAt_of_tendsto' d F0.integrableOn t
  rw [this, sub_zero, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

theorem quartic_bot : Tendsto L4 atBot atTop := by
  have h : ∀ x : ℝ, x ^ 2 / 2 ≤ L4 x := fun x => by simp only [L4]; nlinarith [sq_nonneg (x ^ 2)]
  refine tendsto_atTop_mono h ?_
  have := (tendsto_pow_atTop (two_ne_zero)).comp (tendsto_neg_atBot_atTop (G := ℝ))
  refine (this.atTop_div_const (by norm_num : (0 : ℝ) < 2)).congr fun x => ?_
  simp

/-- Every antiderivative of the closed form solves the equation. -/
theorem quartic_sol' {ψ : ℝ → ℝ} (hψ : ∀ x, HasDerivAt ψ (dpsi L4 x) x) : ∃ q, Sol L4 l4 ψ (dpsi L4) q := by
  obtain ⟨ψ', p, q, S⟩ := quartic_sol
  have e : p = dpsi L4 := funext (explicit po4 quartic_bot S)
  subst e
  exact ⟨q, hψ, S.d2, S.eq, S.gr⟩

/-- **`res:product-quartic`(ii)** for the function `ψ_L = ∑ ψ₁(x_i)` of the paper, with
`ψ₁'(x) = e^{L₁(x)} ∫_{-∞}^x (L₁ - E L₁) e^{-L₁}`: it solves `L_Lang ψ_L = L - E L`, and the coefficient of the clean
potential bias at small angle converges to the certified value. -/
theorem coef {ψ : ℝ → ℝ} (hψ : ∀ x, HasDerivAt ψ (dpsi L4 x) x) :
    (∃ q : ℝ → ℝ, (∀ x, HasDerivAt (dpsi L4) (q x) x) ∧ ∀ x, q x - l4 x * dpsi L4 x = L4 x - ∫ t, L4 t ∂pr L4) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x : Sp n, ∫ u, deriv (deriv fun θ => ∑ i, ψ ((fl l4 n θ (x, u)).1 i)) 0 ∂unif (Sp n) =
      ∑ i, (L4 (x i) - ∫ t, L4 t ∂pr L4)) ∧
    Tendsto (fun n : ℕ => -∫ z, Ph L4 n z * deriv (deriv fun θ => ∑ i, ψ ((fl l4 n θ z).1 i)) 0 ∂rh L4 n)
      atTop (𝓝 (-((1 + 3 * m2) * (19 - m2 + m2 ^ 2)) / 192)) := by
  obtain ⟨q, S⟩ := quartic_sol' hψ
  obtain ⟨δ, h1, h2, -⟩ := quartic_value
  refine ⟨⟨q, S.d2, S.eq⟩, fun n hn x => MeanLang.poisson po4 S hn x, ?_⟩
  rw [← h1, h2]
  exact MeanCoef.coef_limit po4 S

end RTS.MeanPsi
