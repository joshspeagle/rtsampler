import RTS.Adjusted.RadialLimit.TaggedCoordinate
import RTS.Adjusted.RadialLimit.AdjustedLimitKernel
import RTS.Dynamics.ProductTargets.ProductStartLaw
import RTS.Adjusted.Exactness.ExactnessInstances

/-!
# The pair of a position in the limit of large `D` (paper: `res:radial-chain`)

`pr n x` is the pair `((|x|² - D)/√(2D), x_0)` of a position `x` in dimension `D = n + 1`.
`norm_lim`: `|x|²/D` tends to one along positions for which the first number of the pair converges.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeRadialChain

open Sampler GaussianStart RadialStep Trajectory MartsLimit LargeTag LargeNoise LargeLimitChain LargeFeller ReversibleChain
open ProductStart (dir dir_of dir_meas dir_law)

local notation "N" => gaussianReal 0 1

/-- `((|x|² - D)/√(2D), x_0)`, `D = n + 1`. -/
noncomputable def pr (n : ℕ) (x : LargeNoise.Sp n) : R2 := !₂[rad n x, x 0]

theorem measurable_pr (n : ℕ) : Measurable (pr n) := by
  have := measurable_rad n
  unfold pr; fun_prop

/-! ### Large `D` -/

theorem tt_sq (n : ℕ) : EnergyLaw.tt n ^ 2 = ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ) := by
  rw [EnergyLaw.tt, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num

theorem hh_tt (ℓ : ℝ) (n : ℕ) : ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) = hh ℓ (EnergyLaw.tt n) := by
  rw [hh, tt_sq, rpow_neg (by positivity), div_inv_eq_mul]

theorem tt_four (n : ℕ) : (EnergyLaw.tt n ^ 4)⁻¹ = √((n : ℝ) + 1) := by
  rw [EnergyLaw.tt, ← rpow_natCast, ← rpow_mul (by positivity), ← rpow_neg (by positivity), sqrt_eq_rpow]; norm_num

section det

variable {n : ℕ → ℕ} {x : ∀ i, LargeNoise.Sp (n i)}

theorem D_tendsto (hn : Tendsto n atTop atTop) : Tendsto (fun i => (n i : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hn)

/-- The squared norm along points whose image under `pr` converges. -/
theorem norm_lim (hn : Tendsto n atTop atTop) {r : ℝ} (hx : Tendsto (fun i => rad (n i) (x i)) atTop (𝓝 r)) :
    Tendsto (fun i => ‖x i‖ ^ 2 / ((n i : ℝ) + 1)) atTop (𝓝 1) := by
  have D := D_tendsto hn
  have a : Tendsto (fun i => √2 * rad (n i) (x i) / √((n i : ℝ) + 1)) atTop (𝓝 0) :=
    (hx.const_mul √2).div_atTop (tendsto_sqrt_atTop.comp D)
  have := a.add_const 1
  rw [zero_add] at this
  refine this.congr fun i => ?_
  have p : (0 : ℝ) < (n i : ℝ) + 1 := by positivity
  have s := sq_sqrt p.le
  have s0 := sqrt_pos.mpr p
  have s2 : √(2 : ℝ) ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  rw [rad, sqrt_mul two_pos.le]
  field_simp
  rw [s]; ring

end det

end RTS.LargeRadialChain
