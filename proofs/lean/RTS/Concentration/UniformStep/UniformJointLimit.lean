import RTS.Concentration.UniformStep.UniformExistence

/-!
# The distance to a point `(r, 0)` of the plane, and its powers (`thm:uniform`(ii), `cor:joint`)
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.DstarJoint

open Sampler NoisyStep StepMoments StepDrift Existence DstarState

/-- The distance of a point of the plane from `(r, 0)`. -/
noncomputable def rad (r : ℝ) (z : ℝ × ℝ) : ℝ := √((z.1 - r) ^ 2 + z.2 ^ 2)

theorem rad_nonneg (r : ℝ) (z : ℝ × ℝ) : 0 ≤ rad r z := sqrt_nonneg _

theorem rad_sq (r : ℝ) (z : ℝ × ℝ) : rad r z ^ 2 = (z.1 - r) ^ 2 + z.2 ^ 2 := sq_sqrt (by positivity)

theorem rad_le (r r' : ℝ) (z : ℝ × ℝ) : rad r' z ≤ rad r z + |r - r'| := by
  have h0 := rad_nonneg r z
  have h1 := abs_nonneg (r - r')
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h2 : |z.1 - r| ≤ rad r z := abs_le_of_sq_le_sq (by rw [rad_sq]; linarith [sq_nonneg z.2]) h0
  have h3 : (z.1 - r) * (r - r') ≤ rad r z * |r - r'| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2 h1
  have h4 := rad_sq r z
  have h5 : |r - r'| ^ 2 = (r - r') ^ 2 := sq_abs _
  nlinarith

theorem continuous_rad (r : ℝ) : Continuous (rad r) := by unfold rad; fun_prop

/-- A power is controlled by a higher even power. -/
theorem rpow_le_one_add {t p : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) {k : ℕ} (hk : p ≤ 2 * ((k : ℝ) + 1)) :
    t ^ p ≤ 1 + (t ^ 2) ^ (k + 1) := by
  rcases le_total t 1 with h | h
  · have h1 : t ^ p ≤ 1 := rpow_le_one ht h hp
    have h2 : 0 ≤ (t ^ 2) ^ (k + 1) := by positivity
    linarith
  · have h1 : t ^ p ≤ t ^ (2 * ((k : ℝ) + 1)) := rpow_le_rpow_of_exponent_le h hk
    have h2 : t ^ (2 * ((k : ℝ) + 1)) = (t ^ 2) ^ (k + 1) := by
      rw [← pow_mul, ← rpow_natCast]; congr 1; push_cast; ring
    rw [h2] at h1; linarith

theorem add_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) : (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : 0 ≤ max a b := ha.trans (le_max_left _ _)
  have h3 : max a b ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [rpow_nonneg ha p]
    · rw [max_eq_left h]; linarith [rpow_nonneg hb p]
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := rpow_le_rpow (by positivity) h1 hp
    _ = 2 ^ p * max a b ^ p := mul_rpow (by norm_num) h2
    _ ≤ _ := by gcongr

end RTS.DstarJoint
