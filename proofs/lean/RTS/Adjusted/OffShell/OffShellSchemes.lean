import RTS.Adjusted.OffShell.QuarterTurnsFromMode

/-!
# The mean constant of DKD and KDK, and the sign of `r² - m(θ)` (paper: `prop:off-shell`)

* `bbar_coin`: the mean constant `β̄` is `(3p - 1)/24` for DKD with probability `p` and KDK otherwise.
* `sign`: the sign of `r² - m(θ)`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelMain

open Sampler FlowSteps ShadowThm ShadowDensity ShadowGauss MixtWord ShelPlane ShelLim ShelFlow ShelSign ShelRand ShelList ShelChain ShelNext ShelPath ShelQuarter

/-- DKD for `true` and KDK for `false`. -/
noncomputable def two (b : Bool) : List Sub := if b then DKD 1 else KDK 1

/-- **The mean constant of DKD with probability `p` and KDK with probability `1 - p`.** It vanishes at `p = 1/3`. -/
theorem bbar_coin (P : Measure Bool) [IsProbabilityMeasure P] {p : ℝ} (hp : P.real {true} = p) : bbar P two = (3 * p - 1) / 24 := by
  have h : P.real {true} + P.real {false} = 1 := by
    have : ∑ j, P.real {j} = 1 := by rw [sum_measureReal_singleton, Finset.coe_univ]; exact probReal_univ
    rwa [Fintype.sum_bool] at this
  have h' : P.real {false} = 1 - p := by linarith
  have a : ShadowWord.beta (DKD 1) = 1 / 12 := ShadowWord.const_DKD.2
  have b : ShadowWord.beta (KDK 1) = -(1 / 24) := ShadowWord.const_KDK.2
  rw [bbar, Fintype.sum_bool, hp, h', two, two, if_pos rfl, if_neg (by simp), a, b]; ring

/-- **The sign of `r² - m(θ)`** at every `θ` at which the solution is not back at its start. -/
theorem sign {r θ : ℝ} (r0 : 0 < r) (h : ShelFlow.mt r θ ≠ r ^ 2) (r1 : r ≠ 1) : 0 < r ^ 2 - ShelFlow.mt r θ ↔ 1 < r := by
  constructor
  · intro a
    by_contra hc
    have := gt_of_lt r0 (lt_of_le_of_ne (not_lt.mp hc) r1) h
    linarith
  · intro a
    exact sub_pos.mpr (lt_of_gt a h)

end RTS.ShelMain
