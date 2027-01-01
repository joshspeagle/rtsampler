import RTS.Bias.NoisySchemes.NoiseShiftWithRecords
import RTS.Bias.NoisySchemes.LongTrajectoryNoiseConstant

/-!
# The noise constant of random splittings (paper: `tab:integrators`)

* `mean`: the mean of a function of independent choices of the steps, which are DKD with probability `p` and KDK otherwise.
* `mean_kgam`: with one evaluation at every position each further step adds `1 - p/2 + p²/2` to the constant `κ_γ` in the mean. For `p = 1/2`
  this is `7/8`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.ShelConst

open Sampler FlowSteps AvgStep AvgSchemes
open AvgSource (kap sub)

/-! ### Independent choices -/

/-- The mean of a function of `m` independent coins that show `true` with probability `p`. -/
noncomputable def mean (p : ℝ) (f : List Bool → ℝ) : ℕ → ℝ
  | 0 => f []
  | m + 1 => p * mean p (fun l => f (true :: l)) m + (1 - p) * mean p (fun l => f (false :: l)) m

theorem mean_add (p : ℝ) (f : List Bool → ℝ) (a : ℝ) (m : ℕ) : mean p (fun l => a + f l) m = a + mean p f m := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => rw [mean, mean, ih, ih]; ring

theorem mean_kgam (p : ℝ) (m : ℕ) :
    mean p (fun l => kgam (rword false l)) (m + 1) = (1 + p) / 2 + (1 - p / 2 + p ^ 2 / 2) * m ∧
    mean p (fun l => kgam (rword true l)) (m + 1) = 5 / 4 + (1 - p / 2 + p ^ 2 / 2) * m := by
  induction m with
  | zero =>
    simp only [mean, kgam_step]
    simp only [rword, kgam]
    constructor <;> norm_num <;> ring
  | succ m ih =>
    constructor
    · rw [mean]
      simp only [kgam_step, mean_add]
      rw [ih.1, ih.2]; push_cast; ring
    · rw [mean]
      simp only [kgam_step, mean_add]
      rw [ih.1, ih.2]; push_cast; ring

end RTS.ShelConst
