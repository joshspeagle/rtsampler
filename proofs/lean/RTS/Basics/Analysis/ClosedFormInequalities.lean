import Mathlib

/-!
# Closed forms and inequalities used by the cost, noise and anisotropy results
-/

open Real Matrix

namespace RTS

/-- `prop:damping`(i): for `γ ≥ 1` the worst observable costs `γ`. -/
theorem worst_cost_of_one_le {γ : ℝ} (h : 1 ≤ γ) : max γ ((γ + γ⁻¹) / 2) = γ := by
  have : γ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
  exact max_eq_left (by linarith)

/-- `prop:damping`(ii): the worst cost is at least one, with equality only at `γ = 1`. -/
theorem one_le_worst_cost {γ : ℝ} (h : 0 < γ) : 1 ≤ max γ ((γ + γ⁻¹) / 2) := by
  refine le_max_of_le_right ?_
  rw [le_div_iff₀ two_pos]
  have : γ * γ⁻¹ = 1 := mul_inv_cancel₀ h.ne'
  nlinarith [sq_nonneg (γ - 1), inv_pos.mpr h, sq_nonneg (γ - γ⁻¹)]

theorem worst_cost_eq_one_iff {γ : ℝ} (h : 0 < γ) : max γ ((γ + γ⁻¹) / 2) = 1 ↔ γ = 1 := by
  constructor
  · intro he
    have h1 : γ ≤ 1 := he ▸ le_max_left _ _
    have h2 : (γ + γ⁻¹) / 2 ≤ 1 := he ▸ le_max_right _ _
    have h3 : γ * γ⁻¹ = 1 := mul_inv_cancel₀ h.ne'
    have : (γ - 1) ^ 2 ≤ 0 := by nlinarith
    nlinarith [sq_nonneg (γ - 1)]
  · rintro rfl; norm_num

/-- `thm:ula`: the stationary variance of noisy ULA on the standard Gaussian. -/
theorem ula_variance {h σ V : ℝ} (h0 : 0 < h) (h2 : h < 2) :
    V = (1 - h ^ 2 / 2) ^ 2 * V + h ^ 2 + h ^ 4 * σ ^ 2 / 4 ↔
      V = (4 + σ ^ 2 * h ^ 2) / (4 - h ^ 2) := by
  have : (4 - h ^ 2) ≠ 0 := by nlinarith
  have hh : h ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff this]
  constructor
  · intro e
    refine mul_left_cancel₀ hh ?_
    linear_combination 4 * e
  · intro e
    linear_combination h ^ 2 / 4 * e

/-- `eq:upsilon-full`: directional variance under full refreshes. -/
theorem upsilon_full {a b C V : ℝ} (ha : 1 - a ^ 2 ≠ 0)
    (h : (1 - a ^ 2) * V = b ^ 2 + C * (1 - a ^ 2 - b ^ 2)) :
    V = 1 + (C - 1) * ((1 - a ^ 2 - b ^ 2) / (1 - a ^ 2)) := by
  field_simp
  linear_combination h

/-- `lem:apx-local`: `P_E` solves `Aᵀ P + P A = -I`. -/
theorem local_lyapunov {γ : ℝ} (h : γ ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; -1, -γ]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![γ / 4 + 3 / (4 * γ), 1 / 2; 1 / 2, 3 / (2 * γ)]
    Aᵀ * P + P * A = -1 := by
  intro A P
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, P, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- `lem:apx-local`: `P_E` is positive definite. -/
theorem local_lyapunov_pos {γ : ℝ} (h : 0 < γ) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < (γ / 4 + 3 / (4 * γ)) * a ^ 2 + a * b + 3 / (2 * γ) * b ^ 2 := by
  have e : (γ / 4 + 3 / (4 * γ)) * a ^ 2 + a * b + 3 / (2 * γ) * b ^ 2 =
      ((γ * a + 2 * b) ^ 2 + 3 * a ^ 2 + 2 * b ^ 2) / (4 * γ) := by
    field_simp; ring
  rw [e]
  refine div_pos ?_ (by positivity)
  rcases hab with h1 | h1
  · nlinarith [sq_nonneg (γ * a + 2 * b), sq_nonneg b, sq_pos_of_ne_zero h1]
  · nlinarith [sq_nonneg (γ * a + 2 * b), sq_nonneg a, sq_pos_of_ne_zero h1]

/-- `res:collapse`: characteristic polynomial of the transverse second moments. -/
theorem collapse_charpoly (k G ω μ : ℝ) :
    let p := (k - 2) * G
    let q := 2 * (k - 3) * G
    (!![μ, -2, 0; ω ^ 2, μ + p, -1; 0, 2 * ω ^ 2, μ + 2 * p - 2 * G] :
      Matrix (Fin 3) (Fin 3) ℝ).det =
      μ ^ 3 + (p + q) * μ ^ 2 + (p * q + 4 * ω ^ 2) * μ + 2 * ω ^ 2 * q := by
  intro p q
  simp [Matrix.det_fin_three, p, q]
  ring

/-- `res:collapse`: the Routh-Hurwitz condition holds for `k > 3` (so for `k ≥ 4`). -/
theorem collapse_routh_hurwitz {k G ω : ℝ} (hk : 3 < k) (hG : 0 < G) (hω : ω ≠ 0) :
    let p := (k - 2) * G
    let q := 2 * (k - 3) * G
    0 < p + q ∧ 0 < 2 * ω ^ 2 * q ∧ 2 * ω ^ 2 * q < (p + q) * (p * q + 4 * ω ^ 2) := by
  intro p q
  have hp : 0 < p := mul_pos (by linarith) hG
  have hq : 0 < q := mul_pos (by linarith) hG
  have hw : 0 < ω ^ 2 := by positivity
  refine ⟨by positivity, by positivity, ?_⟩
  nlinarith [mul_pos hp hq, mul_pos hp hw, mul_pos hq hw, mul_pos (mul_pos hp hq) (add_pos hp hq)]

end RTS
