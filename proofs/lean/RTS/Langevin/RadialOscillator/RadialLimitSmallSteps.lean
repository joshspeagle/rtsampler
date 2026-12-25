import RTS.Langevin.RadialOscillator.RadialLinearChain
import RTS.Dynamics.LinearLangevin.LinearChainToLangevin

/-!
# The limit chain of the radial fluctuations for small steps (paper: `res:radial`)

In friction scaling (`LimitLinear.Regime`) and for `h → 0`, with `γ = γₙ + γᵣ`:

* `J_lim`, `N_lim`: `J = 1 + h A_* + o(h)` with `A_* = [[0, 2], [-1, -γ]]`, and `N Nᵀ = h diag (0, 2 γ) + o(h)`.
* `stable_small`: the chain is stable for small steps.
* `S_lim`: the stationary covariance tends to `diag (2, 1)`.
* `time_lim`: `h` times the integrated autocorrelation time `2 ∑ ρ_n - 1` of the squared radius tends to `γ`.
-/

open Filter Topology Matrix Real Finset

namespace RTS.RadiusOscSmall

open LimitLinear RadiusKick RadiusOscLaw RadiusLinPath LinChainLimit LinChainCorr

/-- The matrix of the damped oscillator `ϱ' = 2 w`, `w' = -ϱ - γ w`. -/
def AA (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; -1, -γ]

theorem AA_tr (γ : ℝ) : (AA γ).trace = -γ := by simp [AA, Matrix.trace_fin_two]

theorem AA_det (γ : ℝ) : (AA γ).det = 2 := by simp [AA, Matrix.det_fin_two]

variable {γn γr : ℝ} {h σ T R : ℕ → ℝ}

theorem cQ_lim (H : LimitLinear.Regime γn γr h σ T R) : Tendsto (fun j => cQ (h j) (σ j) (R j)) atTop (𝓝 1) := by
  have := ((coeff_limits H).2.1.mul H.h_lim).add_const 1
  rw [mul_zero, zero_add] at this
  refine this.congr fun j => ?_
  have := (H.h_pos j).ne'
  field_simp; ring

/-- `J = 1 + h A_* + o(h)`. -/
theorem J_lim (H : LimitLinear.Regime γn γr h σ T R) :
    Tendsto (fun j => (h j)⁻¹ • (JJ (h j) (σ j) (T j) (R j) - 1)) atTop (𝓝 (AA (γn + γr))) := by
  obtain ⟨l1, l2, -, -, -⟩ := coeff_limits H
  have hl := H.h_lim
  have lr := rf_lim H
  have hp : ∀ j, h j ≠ 0 := fun j => (H.h_pos j).ne'
  refine tendsto_two ?_ ?_ ?_ ?_
  · have := l1.mul hl
    refine conv this (by simp [AA]) fun j => ?_
    have := hp j
    simp [JJ]; field_simp
  · have := (cQ_lim H).const_add 1
    refine conv this (by simp [AA]; norm_num) fun j => ?_
    have := hp j
    simp [JJ]; field_simp
  · have := lr.mul l1
    refine conv this (by simp [AA]) fun j => ?_
    have := hp j
    simp [JJ]; field_simp
  · have := (lr.mul l2).sub_const γr
    refine conv this (by simp [AA]; ring) fun j => ?_
    have := hp j
    have hr := H.refresh j
    have e : γr = (1 - rf (T j)) / h j := by rw [hr]; field_simp; ring
    simp [JJ]
    nth_rewrite 1 [e]
    field_simp; ring

theorem sn_sq (h σ R : ℝ) : sn h σ R * sn h σ R = ca h σ R ^ 2 + cb h σ R ^ 2 + 2 * ct h σ R ^ 2 := mul_self_sqrt (by positivity)

theorem NN_sq (h σ T R : ℝ) (hT : 0 ≤ T) (hR : 0 ≤ R) : NN h σ T R * (NN h σ T R)ᵀ =
    !![h * h * (ca h σ R ^ 2 + cb h σ R ^ 2 + 2 * ct h σ R ^ 2), h * rf T * (ca h σ R ^ 2 + cb h σ R ^ 2 + 2 * ct h σ R ^ 2);
      h * rf T * (ca h σ R ^ 2 + cb h σ R ^ 2 + 2 * ct h σ R ^ 2),
      rf T ^ 2 * (ca h σ R ^ 2 + cb h σ R ^ 2 + 2 * ct h σ R ^ 2) + (1 - rf T ^ 2) * R] := by
  have r2 : rf T ^ 2 * T = 1 - rf T ^ 2 := by
    rw [rf, div_pow, one_pow, sq_sqrt (by linarith)]
    have : 1 + T ≠ 0 := by linarith
    field_simp; ring
  have t2 : √T * √T = T := mul_self_sqrt hT
  have q2 : √R * √R = R := mul_self_sqrt hR
  rw [← sn_sq, ← r2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [NN, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination rf T ^ 2 * (√R * √R) * t2 + rf T ^ 2 * T * q2

/-- `N Nᵀ = h diag (0, 2 γ) + o(h)`. -/
theorem N_lim (H : LimitLinear.Regime γn γr h σ T R) : Tendsto (fun j => (h j)⁻¹ • (NN (h j) (σ j) (T j) (R j) *
    (NN (h j) (σ j) (T j) (R j))ᵀ)) atTop (𝓝 !![0, 0; 0, 2 * (γn + γr)]) := by
  obtain ⟨-, -, l3, l4, l5⟩ := coeff_limits H
  have hl := H.h_lim
  have lr := rf_lim H
  have hp : ∀ j, h j ≠ 0 := fun j => (H.h_pos j).ne'
  have ls : Tendsto (fun j => (ca (h j) (σ j) (R j) ^ 2 + cb (h j) (σ j) (R j) ^ 2 + 2 * ct (h j) (σ j) (R j) ^ 2) / h j) atTop
      (𝓝 (2 * γn)) := by
    have := (l3.add l4).add (l5.const_mul 2)
    refine conv this (by ring) fun j => ?_
    ring
  simp only [fun j => NN_sq (h j) (σ j) (T j) (R j) (H.T_nonneg j) (H.R_pos j).le]
  refine tendsto_two ?_ ?_ ?_ ?_
  · have := (hl.mul hl).mul ls
    refine conv this (by simp) fun j => ?_
    have := hp j
    simp; field_simp
  · have := (hl.mul lr).mul ls
    refine conv this (by simp) fun j => ?_
    have := hp j
    simp; field_simp
  · have := (hl.mul lr).mul ls
    refine conv this (by simp) fun j => ?_
    have := hp j
    simp; field_simp
  · have := ((lr.pow 2).mul ls).add (((lr.const_add 1).const_mul γr).mul H.R_lim)
    refine conv this (by simp; ring) fun j => ?_
    have := hp j
    have hr := H.refresh j
    have e : γr = (1 - rf (T j)) / h j := by rw [hr]; field_simp; ring
    simp
    nth_rewrite 1 [e]
    field_simp; ring

theorem JJ_eq (hp : ∀ j, 0 < h j) (j : ℕ) : JJ (h j) (σ j) (T j) (R j) =
    1 + h j • ((h j)⁻¹ • (JJ (h j) (σ j) (T j) (R j) - 1)) := by
  rw [smul_smul, mul_inv_cancel₀ (hp j).ne', one_smul]; abel

/-- The chain is stable for small steps. -/
theorem stable_small (H : LimitLinear.Regime γn γr h σ T R) (hγ : 0 < γn + γr) :
    ∀ᶠ j in atTop, ∀ z ∈ spectrum ℂ ((JJ (h j) (σ j) (T j) (R j)).map ((↑) : ℝ → ℂ)), ‖z‖ < 1 := by
  have st := LinChainLimit.stable H.h_pos H.h_lim (J_lim H) (by rw [AA_tr]; linarith) (by rw [AA_det]; norm_num)
  simp only [← JJ_eq H.h_pos] at st
  exact st

/-- **The stationary covariance** tends to `diag (2, 1)`. -/
theorem S_lim (H : LimitLinear.Regime γn γr h σ T R) (hγ : 0 < γn + γr) {S : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (sy : ∀ j, (S j)ᵀ = S j)
    (st : ∀ j, JJ (h j) (σ j) (T j) (R j) * S j * (JJ (h j) (σ j) (T j) (R j))ᵀ + NN (h j) (σ j) (T j) (R j) *
      (NN (h j) (σ j) (T j) (R j))ᵀ = S j) : Tendsto S atTop (𝓝 !![2, 0; 0, 1]) := by
  refine lyapunov_limit H.h_pos H.h_lim (J_lim H) (N_lim H) (by rw [AA_tr, AA_det]; linarith) (.of_forall sy)
      (.of_forall fun j => ?_) ?_ ?_
  · rw [← JJ_eq H.h_pos, smul_smul, mul_inv_cancel₀ (H.h_pos j).ne', one_smul]
    nth_rewrite 1 [← st j]; abel
  · ext i l; fin_cases i <;> fin_cases l <;> simp
  · have dT : (AA (γn + γr))ᵀ = !![0, -1; 2, -(γn + γr)] := by ext i l; fin_cases i <;> fin_cases l <;> rfl
    rw [dT, AA, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i l; fin_cases i <;> fin_cases l <;> simp <;> ring

/-- `h ∑ₖ A^k → -A_*⁻¹`, first row. -/
theorem sum_lim (H : LimitLinear.Regime γn γr h σ T R) (hγ : 0 < γn + γr) :
    Tendsto (fun j => h j * ∑' k, (JJ (h j) (σ j) (T j) (R j) ^ k) 0 0) atTop (𝓝 ((γn + γr) / 2)) ∧
      Tendsto (fun j => h j * ∑' k, (JJ (h j) (σ j) (T j) (R j) ^ k) 0 1) atTop (𝓝 1) := by
  have st := stable_small H hγ
  have col : ∀ (l : Fin 2) (x₀ : Fin 2 → ℝ), AA (γn + γr) *ᵥ x₀ = (fun i => -(1 : Matrix (Fin 2) (Fin 2) ℝ) i l) →
      Tendsto (fun j => fun i => h j * ∑' k, (JJ (h j) (σ j) (T j) (R j) ^ k) i l) atTop (𝓝 x₀) := fun l x₀ hx => by
    refine solve_limit (J_lim H) (by rw [AA_det]; norm_num) (y := fun _ i => -(1 : Matrix (Fin 2) (Fin 2) ℝ) i l)
        tendsto_const_nhds ?_ hx
    filter_upwards [st] with j hj
    obtain ⟨A, hA⟩ : ∃ A, A = JJ (h j) (σ j) (T j) (R j) := ⟨_, rfl⟩
    rw [← hA] at hj ⊢
    have h1 := tsum_pow hj
    have h2 : (A - 1) * (Matrix.of fun i l => ∑' k, (A ^ k) i l) = -1 := by
      rw [sub_mul, one_mul]; nth_rewrite 2 [h1]; abel
    funext i
    have h3 := congrFun (congrFun h2 i) l
    rw [Matrix.mul_apply] at h3
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at h3 ⊢
    have h4 : ∑ x, (h j)⁻¹ * (A - 1) i x * (h j * ∑' k, (A ^ k) x l) = ∑ x, (A - 1) i x * ∑' k, (A ^ k) x l :=
      sum_congr rfl fun x _ => by have := (H.h_pos j).ne'; field_simp
    rw [h4, h3, Matrix.neg_apply]
  constructor
  · have := tendsto_pi_nhds.mp (col 0 ![(γn + γr) / 2, -1 / 2] (by
      funext i; revert i; rw [Fin.forall_fin_two]
      constructor <;> simp [AA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring)) 0
    simpa using this
  · have := tendsto_pi_nhds.mp (col 1 ![1, 0] (by
      funext i; revert i; rw [Fin.forall_fin_two]
      constructor <;> simp [AA, Matrix.mulVec, dotProduct, Fin.sum_univ_two])) 0
    simpa using this

/-- **The autocorrelation time of the squared radius** in orbital time tends to `γ`. -/
theorem time_lim (H : LimitLinear.Regime γn γr h σ T R) (hγ : 0 < γn + γr) {S : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (sy : ∀ j, (S j)ᵀ = S j)
    (st : ∀ j, JJ (h j) (σ j) (T j) (R j) * S j * (JJ (h j) (σ j) (T j) (R j))ᵀ + NN (h j) (σ j) (T j) (R j) *
      (NN (h j) (σ j) (T j) (R j))ᵀ = S j) :
    Tendsto (fun j => h j * (2 * ∑' n, rho (JJ (h j) (σ j) (T j) (R j)) (S j) n - 1)) atTop (𝓝 (γn + γr)) := by
  have lS := S_lim H hγ sy st
  have s0 : Tendsto (fun j => S j 0 0) atTop (𝓝 2) := by simpa using entry lS 0 0
  have s1 : Tendsto (fun j => S j 1 0) atTop (𝓝 0) := by simpa using entry lS 1 0
  obtain ⟨p0, p1⟩ := sum_lim H hγ
  have l := ((p0.const_mul 2).add ((p1.mul (s1.div s0 two_ne_zero)).const_mul 2)).sub H.h_lim
  have e : 2 * ((γn + γr) / 2) + 2 * (1 * (0 / 2)) - 0 = γn + γr := by ring
  rw [e] at l
  refine l.congr' ?_
  filter_upwards [stable_small H hγ, s0.eventually_ne two_ne_zero] with j hj h0
  have q : ∀ n, rho (JJ (h j) (σ j) (T j) (R j)) (S j) n = (JJ (h j) (σ j) (T j) (R j) ^ n) 0 0 +
      (JJ (h j) (σ j) (T j) (R j) ^ n) 0 1 * (S j 1 0 / S j 0 0) := fun n => by
    rw [rho, Matrix.mul_apply, Fin.sum_univ_two]; field_simp
  simp only [q, Pi.div_apply]
  rw [(summable_entry hj 0 0).tsum_add ((summable_entry hj 0 1).mul_right _), tsum_mul_right]
  ring

end RTS.RadiusOscSmall
