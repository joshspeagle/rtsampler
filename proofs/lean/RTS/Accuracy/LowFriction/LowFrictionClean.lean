import RTS.Accuracy.LowFriction.LowFrictionChain
import RTS.Accuracy.LowFriction.LowFrictionNumbers
import RTS.Accuracy.Contraction.LogisticContraction

/-!
# Bounds for the form and for the rate at low friction (paper: `prop:low-friction`)

`Vz_up` and `Vz_low` compare the form with the squares of the midpoint, the velocity and the position. `low_num` has explicit constants for
small steps. `rat_small` is the order of the rate.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ExplClean

open RateTarget RatePair RateEnergy RateKernel RateTransport RandomStep RefreshExpansion ExplCircle ExplStep ExplLow ExplNum
open ChainStep (mid)

section bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b c h : ℝ}

/-- The form is at most a sum of the squares of the midpoint and of the velocity. -/
theorem Vz_up (c0 : 0 < c) (bc : b ^ 2 ≤ c) (z : E × E) :
    Vz b c h z ≤ 2 * (1 + c - 2 * b) * ‖mid h z‖ ^ 2 + h ^ 2 * ((1 + c) ^ 2 / (2 * c)) * ‖z.2‖ ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = h * (1 + c) / 2 / c := ⟨_, rfl⟩
  have n := Wf_nonneg bc (mid h z) (mid h z + t • z.2)
  have e : Wf b c (mid h z) (mid h z - t • z.2) + Wf b c (mid h z) (mid h z + t • z.2) =
      2 * (1 + c - 2 * b) * ‖mid h z‖ ^ 2 + 2 * c * t ^ 2 * ‖z.2‖ ^ 2 := by
    unfold Wf
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have e2 : 2 * c * t ^ 2 = h ^ 2 * ((1 + c) ^ 2 / (2 * c)) := by rw [ht]; field_simp
  rw [e2] at e
  rw [Vz, ← ht]; linarith

/-- The position of a state. -/
theorem Vz_low (c0 : 0 < c) (bc : b ^ 2 < c) (z : E × E) : ‖z.1‖ ^ 2 ≤ 2 * c / ((1 + c) * (c - b ^ 2)) * Vz b c h z :=
  pos_le c0 bc (Vz_pos c0 h z)

/-- Explicit constants for small steps. -/
theorem low_num {γ m M : ℝ} (h0 : 0 < h) (W0 : 0 < Wt γ m M) (c0 : 9 / 25 ≤ c) (c1 : c ≤ 1) (bc : b ^ 2 < c)
    (D1 : Wt γ m M * h ^ 2 / 12 ≤ 1 - b ^ 2 / c) (D2 : 1 + c - 2 * b ≤ 4 * (Wt γ m M * h ^ 2)) (z : E × E) :
    ‖z.1‖ ^ 2 ≤ 18 / (Wt γ m M * h ^ 2) * Vz b c h z ∧
      Vz b c h z ≤ 8 * (Wt γ m M * h ^ 2) * ‖mid h z‖ ^ 2 + 13 / 5 * h ^ 2 * ‖z.2‖ ^ 2 := by
  have cp : 0 < c := by linarith
  have k0 : 0 < c - b ^ 2 := by linarith
  have V0 : 0 ≤ Vz b c h z := Wf_nonneg bc.le _ _
  refine ⟨(Vz_low cp bc z).trans (mul_le_mul_of_nonneg_right ?_ V0), (Vz_up cp bc.le z).trans ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have a1 : c * (Wt γ m M * h ^ 2 / 12) ≤ c - b ^ 2 := by
      calc _ ≤ c * (1 - b ^ 2 / c) := by gcongr
        _ = _ := by field_simp
    have a2 : 0 < Wt γ m M * h ^ 2 := by positivity
    have a3 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 18 * (1 + c) by positivity)
    have a4 : 0 ≤ c * (Wt γ m M * h ^ 2) * (3 * c - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  · have a1 : (1 + c) ^ 2 / (2 * c) ≤ 13 / 5 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr c0) (sub_nonneg.mpr c1)]
    have a2 : h ^ 2 * ((1 + c) ^ 2 / (2 * c)) ≤ 13 / 5 * h ^ 2 := by
      calc _ ≤ h ^ 2 * (13 / 5) := by gcongr
        _ = _ := by ring
    calc _ ≤ 2 * (4 * (Wt γ m M * h ^ 2)) * ‖mid h z‖ ^ 2 + 13 / 5 * h ^ 2 * ‖z.2‖ ^ 2 := by gcongr
      _ = _ := by ring

end bounds

/-- **The order of the rate**: it is at least a multiple of `h` for small steps. -/
theorem rat_small {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M)
    (hh : γ ^ 2 * (γ ^ 2 + √(m * M)) * h ^ 2 ≤ 2 * (γ ^ 2 - (√M - √m) ^ 2)) :
    √(m * M) * min (γ ^ 2 - (√M - √m) ^ 2) (4 * √(m * M)) / (6 * (m + M) * γ) * h ≤ rat γ h m M := by
  have M0 : 0 < M := m0.trans_le mM
  have g := gap_small m0 mM hh
  have a : min (γ ^ 2 - (√M - √m) ^ 2) (4 * √(m * M)) / 2 * h ^ 2 ≤ min (gap γ h m M) (2 * √(m * M) * h ^ 2) := by
    refine le_min (le_trans ?_ g) ?_
    · gcongr; exact min_le_left _ _
    · calc _ ≤ 4 * √(m * M) / 2 * h ^ 2 := by gcongr; exact min_le_right _ _
        _ = _ := by ring
  unfold rat
  calc _ = √(m * M) * (min (γ ^ 2 - (√M - √m) ^ 2) (4 * √(m * M)) / 2 * h ^ 2) / (3 * (m + M) * (γ * h)) := by field_simp; ring
    _ ≤ _ := by gcongr

end RTS.ExplClean
