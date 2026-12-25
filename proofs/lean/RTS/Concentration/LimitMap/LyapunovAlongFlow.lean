import RTS.Dynamics.Step.LyapunovDissipation
import RTS.Dynamics.Step.LyapunovOneStep

/-!
# The Lyapunov function along the limit flow (paper: `lem:apx-flow`)

Along `R' = 2 Q`, `Q' = 1 - m - γ Q` with `m = R - Q²`, the functions `𝓗 = R - log m` and `Φ = Q g(R)` have the
derivatives used in `lem:apx-flow`, so `𝓥 = 𝓗 + ε Φ` decreases at least at the stated rate.
-/

open Real

namespace RTS.LyapunovFlow

open LyapunovStep

variable {γ : ℝ} {R Q : ℝ → ℝ} {t : ℝ}

/-- `𝓗' = -2 γ Q² / m`. -/
theorem hasDerivAt_HH (hR : HasDerivAt R (2 * Q t) t) (hQ : HasDerivAt Q (1 - (R t - Q t ^ 2) - γ * Q t) t)
    (hm : 0 < R t - Q t ^ 2) : HasDerivAt (fun s => HH (R s) (Q s)) (-(2 * γ * (Q t ^ 2 / (R t - Q t ^ 2)))) t := by
  have h := hR.fun_sub ((hR.fun_sub (hQ.fun_pow 2)).log hm.ne')
  refine h.congr_deriv ?_
  have := hm.ne'
  field_simp; push_cast; ring

/-- `Φ' = (1 - m - γ Q) g(R) + 2 Q² g'(R)`. -/
theorem hasDerivAt_Ph (hR : HasDerivAt R (2 * Q t) t) (hQ : HasDerivAt Q (1 - (R t - Q t ^ 2) - γ * Q t) t)
    (h1 : 0 < R t + 1) : HasDerivAt (fun s => Ph (R s) (Q s)) (dPh γ (R t) (Q t)) t := by
  have h := hQ.fun_mul ((hR.sub_const 1).fun_div (hR.add_const 1) h1.ne')
  refine h.congr_deriv ?_
  have := h1.ne'
  rw [dPh]; field_simp; ring

/-- `lem:apx-flow` for the function itself: `𝓥 = 𝓗 + ε Φ` falls along the flow at least at the rate of the lemma. -/
theorem dissipation {ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (h1 : ε ≤ 2 * γ / 8) (h2 : ε * (4 * γ ^ 2) ≤ 2 * γ)
    (hR : HasDerivAt R (2 * Q t) t) (hQ : HasDerivAt Q (1 - (R t - Q t ^ 2) - γ * Q t) t) (hm : 0 < R t - Q t ^ 2) :
    ∃ v, HasDerivAt (fun s => VV ε (R s) (Q s)) v t ∧ v ≤ -(ε / 12 * min 1 ((R t - 1) ^ 2 + Q t ^ 2)) := by
  have R0 : 0 < R t + 1 := by nlinarith [sq_nonneg (Q t)]
  refine ⟨_, (hasDerivAt_HH hR hQ hm).fun_add ((hasDerivAt_Ph hR hQ R0).const_mul ε), ?_⟩
  have := lyapunov_dissipation hm hε h1 h2
  rw [dPh]; linarith

end RTS.LyapunovFlow
