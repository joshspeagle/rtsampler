import RTS.Models.Posteriors.ModelTools
import RTS.Directional.MiniBatchBias.LogisticRegressionBias

/-!
# Activation functions of networks

`Act σ κ` collects what the theorem on networks (`MdlNet.model`) asks from an activation function `σ`. It is smooth with derivatives of
polynomial growth, its slope is bounded, and `u σ'(u) = κ σ(u) + O(1)`. The number `κ` is `0` for functions that level off
(`tanh`, `sigmoid`) and `1` for functions that behave like `max(u, 0)` (`softplus`, `silu`).
-/

open Real Finset Filter Topology
open scoped ContDiff

namespace RTS.MdlNetAct

/-- **An activation function** `σ` with `u σ'(u) = κ σ(u) + O(1)`. -/
structure Act (σ : ℝ → ℝ) (κ : ℝ) : Prop where
  temperate : σ.HasTemperateGrowth
  nonneg : 0 ≤ κ
  slope : ∃ C, ∀ u, |deriv σ u| ≤ C
  homog : ∃ C, ∀ u, |u * deriv σ u - κ * σ u| ≤ C

/-- A function of polynomial size whose derivative has temperate growth has temperate growth. -/
theorem temp_of_deriv {f f' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t) (hf : f'.HasTemperateGrowth) {C : ℝ} {k : ℕ}
    (hb : ∀ t, |f t| ≤ C * (1 + |t|) ^ k) : f.HasTemperateGrowth := by
  have e : fderiv ℝ f = fun t => f' t • (1 : ℝ →L[ℝ] ℝ) := by
    funext t
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_eq_smul_deriv, (h t).deriv]
    simp [mul_comm]
  refine Function.HasTemperateGrowth.of_fderiv (k := k) (C := C) ?_ (fun t => (h t).differentiableAt) hb
  rw [e]
  fun_prop

theorem temp_sigmoid : sigmoid.HasTemperateGrowth :=
  ⟨LogisticBias.bd_sigmoid.1, fun n => by
    obtain ⟨C, hC⟩ := LogisticBias.bd_sigmoid.2 n
    exact ⟨0, C, fun x => by simpa using hC x⟩⟩

/-- The slope of the sigmoid decays like `1 / u²`. -/
theorem bump (u : ℝ) : sigmoid u * (1 - sigmoid u) * (4 + u ^ 2 / 2) ≤ 1 := by
  have h1 : 4 + u ^ 2 / 2 ≤ (1 + exp (-u)) * (1 + exp u) := by
    have h2 : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
    have h3 : 2 + u ^ 2 / 2 ≤ exp (-u) + exp u := by
      have h4 := quadratic_le_exp_of_nonneg (abs_nonneg u)
      have h5 := add_one_le_exp (-|u|)
      have h6 : exp (-u) + exp u = exp |u| + exp (-|u|) := by
        rcases abs_choice u with h | h <;> rw [h] <;> simp [add_comm]
      rw [h6]
      nlinarith [sq_abs u]
    nlinarith
  have h7 : 1 - sigmoid u = (1 + exp u)⁻¹ := by rw [← sigmoid_neg, sigmoid_def, neg_neg]
  rw [h7, sigmoid_def, ← mul_inv, inv_mul_le_iff₀ (by positivity)]
  linarith

theorem bump_nonneg (u : ℝ) : 0 ≤ sigmoid u * (1 - sigmoid u) :=
  mul_nonneg (sigmoid_nonneg u) (by linarith [sigmoid_le_one u])

theorem bump_one (u : ℝ) : |u| * (sigmoid u * (1 - sigmoid u)) ≤ 1 := by
  have h1 := bump u
  have h2 := bump_nonneg u
  have h3 : |u| ≤ 4 + u ^ 2 / 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
  nlinarith

theorem bump_two (u : ℝ) : u ^ 2 * (sigmoid u * (1 - sigmoid u)) ≤ 2 := by
  have h1 := bump u
  have h2 := bump_nonneg u
  nlinarith

/-- **The logistic function** is an activation function with `κ = 0`. -/
theorem act_sigmoid : Act sigmoid 0 where
  temperate := temp_sigmoid
  nonneg := le_rfl
  slope := ⟨1, fun u => by
    rw [(hasDerivAt_sigmoid u).deriv, abs_of_nonneg (bump_nonneg u)]
    nlinarith [bump u, bump_nonneg u, sq_nonneg u]⟩
  homog := ⟨1, fun u => by
    rw [(hasDerivAt_sigmoid u).deriv, zero_mul, sub_zero, abs_mul, abs_of_nonneg (bump_nonneg u)]
    exact bump_one u⟩

theorem tanh_sigmoid (u : ℝ) : tanh u = 2 * sigmoid (2 * u) - 1 := by
  rw [tanh_eq, sigmoid_def]
  have h1 : exp (-(2 * u)) = exp (-u) / exp u := by rw [← exp_sub]; ring_nf
  rw [h1]
  have h2 := exp_pos u
  have h3 := exp_pos (-u)
  field_simp
  ring

theorem hasDerivAt_tanh' (u : ℝ) : HasDerivAt tanh (4 * (sigmoid (2 * u) * (1 - sigmoid (2 * u)))) u := by
  have h1 := (hasDerivAt_sigmoid (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)
  have h2 := (h1.const_mul 2).sub_const 1
  refine (h2.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv (by ring)
  simp [tanh_sigmoid v]

/-- **The hyperbolic tangent** is an activation function with `κ = 0`. -/
theorem act_tanh : Act tanh 0 where
  temperate := by
    have e : tanh = fun u : ℝ => 2 * sigmoid (2 * u) - 1 := funext tanh_sigmoid
    have h := temp_sigmoid
    rw [e]
    fun_prop
  nonneg := le_rfl
  slope := ⟨4, fun u => by
    have h2 := bump_nonneg (2 * u)
    rw [(hasDerivAt_tanh' u).deriv, abs_of_nonneg (by positivity)]
    nlinarith [bump (2 * u), sq_nonneg (2 * u)]⟩
  homog := ⟨2, fun u => by
    have h1 := bump_one (2 * u)
    have h2 := bump_nonneg (2 * u)
    rw [(hasDerivAt_tanh' u).deriv, zero_mul, sub_zero, abs_mul,
      abs_of_nonneg (show 0 ≤ 4 * (sigmoid (2 * u) * (1 - sigmoid (2 * u))) by positivity)]
    rw [abs_mul, abs_two] at h1
    linarith⟩

/-- The softplus function `log (1 + e^u)`. -/
noncomputable def softplus (u : ℝ) : ℝ := log (1 + exp u)

theorem hasDerivAt_softplus (u : ℝ) : HasDerivAt softplus (sigmoid u) u := by
  have h1 := ((hasDerivAt_exp u).const_add 1).log (by positivity)
  refine h1.congr_deriv ?_
  rw [sigmoid_def, exp_neg]
  have h2 := exp_pos u
  field_simp
  ring

theorem softplus_nonneg (u : ℝ) : 0 ≤ softplus u := log_nonneg (by linarith [exp_pos u])

theorem softplus_neg (u : ℝ) : softplus (-u) = softplus u - u := by
  have h1 : 1 + exp (-u) = (1 + exp u) * exp (-u) := by
    rw [add_mul, ← exp_add]; simp [add_comm]
  rw [softplus, h1, log_mul (by positivity) (exp_pos _).ne', log_exp, softplus]
  ring

theorem softplus_le (u : ℝ) : softplus u ≤ exp u := by
  have := log_le_sub_one_of_pos (show 0 < 1 + exp u by positivity)
  rw [softplus]; linarith

theorem softplus_abs (u : ℝ) : |softplus u| ≤ 1 + |u| := by
  rw [abs_of_nonneg (softplus_nonneg u)]
  rcases le_total u 0 with h | h
  · have := (softplus_le u).trans (exp_le_one_iff.2 h)
    linarith [abs_nonneg u]
  · have h1 := (softplus_le (-u)).trans (exp_le_one_iff.2 (by linarith))
    rw [softplus_neg] at h1
    linarith [abs_of_nonneg h]

theorem temp_softplus : softplus.HasTemperateGrowth :=
  temp_of_deriv (C := 1) (k := 1) hasDerivAt_softplus temp_sigmoid fun t => by simpa using softplus_abs t

/-- `u ↦ |u| / (1 + e^{|u|})` is at most `1`. -/
theorem mul_sigmoid_le {u : ℝ} (h : u ≤ 0) : -u * sigmoid u ≤ 1 := by
  rw [sigmoid_def, ← div_eq_mul_inv, div_le_one (by positivity)]
  linarith [add_one_le_exp (-u)]

/-- **The softplus function** is an activation function with `κ = 1`. -/
theorem act_softplus : Act softplus 1 where
  temperate := temp_softplus
  nonneg := zero_le_one
  slope := ⟨1, fun u => by
    rw [(hasDerivAt_softplus u).deriv, abs_of_nonneg (sigmoid_nonneg u)]
    exact sigmoid_le_one u⟩
  homog := ⟨2, fun u => by
    rw [(hasDerivAt_softplus u).deriv, one_mul, abs_le]
    rcases le_total u 0 with h | h
    · have h1 := mul_sigmoid_le h
      have h2 := (softplus_le u).trans (exp_le_one_iff.2 h)
      have h3 := softplus_nonneg u
      have h4 : 0 ≤ -u * sigmoid u := mul_nonneg (by linarith) (sigmoid_nonneg u)
      constructor <;> linarith
    · have h1 := mul_sigmoid_le (show -u ≤ 0 by linarith)
      have h2 := (softplus_le (-u)).trans (exp_le_one_iff.2 (by linarith))
      have h3 := softplus_nonneg (-u)
      have h4 : 0 ≤ - -u * sigmoid (-u) := mul_nonneg (by linarith) (sigmoid_nonneg _)
      rw [softplus_neg] at h2 h3
      rw [sigmoid_neg] at h1 h4
      constructor <;> nlinarith⟩

/-- The sigmoid linear unit `u / (1 + e^{-u})`, also called swish. -/
noncomputable def silu (u : ℝ) : ℝ := u * sigmoid u

theorem hasDerivAt_silu (u : ℝ) : HasDerivAt silu (sigmoid u + u * (sigmoid u * (1 - sigmoid u))) u :=
  ((hasDerivAt_id u).mul (hasDerivAt_sigmoid u)).congr_deriv (by simp)

/-- **The sigmoid linear unit** is an activation function with `κ = 1`. -/
theorem act_silu : Act silu 1 where
  temperate := by
    have h := temp_sigmoid
    change (fun u : ℝ => u * sigmoid u).HasTemperateGrowth
    fun_prop
  nonneg := zero_le_one
  slope := ⟨2, fun u => by
    rw [(hasDerivAt_silu u).deriv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (bump_nonneg u), abs_of_nonneg (sigmoid_nonneg u)]
    linarith [bump_one u, sigmoid_le_one u]⟩
  homog := ⟨2, fun u => by
    rw [(hasDerivAt_silu u).deriv, silu, show u * (sigmoid u + u * (sigmoid u * (1 - sigmoid u))) - 1 * (u * sigmoid u) =
      u ^ 2 * (sigmoid u * (1 - sigmoid u)) by ring, abs_of_nonneg (mul_nonneg (sq_nonneg _) (bump_nonneg u))]
    exact bump_two u⟩

end RTS.MdlNetAct
