import RTS.Dynamics.GaussianEnergy.MartsEnergyError
import RTS.Adjusted.NoisyTests.PenaltyExample

/-!
# How far the constant of the acceptance theorem is from the limit on the normal law (paper: text after `thm:acceptance`)

On `N(0, I_D)` with the step `h/√D = ℓ D^{-1/4}` and a trajectory of orbital length `ϑ` the rejection rate converges to `1 - 2 Φ(-σ/2)` with
`σ² = ℓ⁴ sin²(ϑ/√2)/18` (`thm:energy`(iii)). `rejection_le` shows that this limit is at most `ϑ ℓ²/15`. The bound of `AccMain.length` for a normal law is `5 ϑ ℓ²/2`.
-/

open MeasureTheory Real Filter ProbabilityTheory
open scoped Topology

namespace RTS.AccExLimit

open Tuning

theorem phi_le (x : ℝ) : phi x ≤ 0.4 := by
  rw [phi_eq]
  have h1 : (2.5 : ℝ) ≤ √(2 * π) := le_sqrt_of_sq_le (by nlinarith [pi_gt_d2])
  have h2 : (√(2 * π))⁻¹ ≤ 0.4 := (inv_anti₀ (by norm_num) h1).trans (by norm_num)
  have h3 : exp (-x ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  calc _ ≤ (0.4 : ℝ) * 1 := by gcongr
    _ = _ := mul_one _

/-- **The limit of the rejection rate is at most `ϑ ℓ²/15`.** -/
theorem rejection_le {ℓ ϑ σ : ℝ} (hϑ : 0 ≤ ϑ) (σ0 : 0 ≤ σ) (hσ : σ ^ 2 = ℓ ^ 4 * (1 / 18 * sin (ϑ / √2) ^ 2)) : 1 - 2 * Phi (-σ / 2) ≤ ϑ * ℓ ^ 2 / 15 := by
  have s1 : σ ≤ ϑ * ℓ ^ 2 / 6 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : sin (ϑ / √2) ^ 2 ≤ (ϑ / √2) ^ 2 := by
      rw [← sq_abs (sin _), ← sq_abs (ϑ / √2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs) 2
    rw [div_pow, sq_sqrt (by norm_num)] at h1
    rw [hσ]
    calc ℓ ^ 4 * (1 / 18 * sin (ϑ / √2) ^ 2) ≤ ℓ ^ 4 * (1 / 18 * (ϑ ^ 2 / 2)) := by gcongr
      _ = _ := by ring
  have s2 : Phi 0 - Phi (-σ / 2) ≤ 0.4 * (0 - -σ / 2) :=
    Convex.image_sub_le_mul_sub_of_deriv_le (convex_univ) (fun x _ => (hasDerivAt_Phi x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_Phi x).differentiableAt.differentiableWithinAt) (fun x _ => by rw [(hasDerivAt_Phi x).deriv]; exact phi_le x)
      (-σ / 2) (Set.mem_univ _) 0 (Set.mem_univ _) (by linarith)
  rw [ExPenalty.Phi_zero] at s2
  linarith

end RTS.AccExLimit
