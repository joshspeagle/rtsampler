import RTS.Models.ModelAlgorithm.CheckedAlgorithm
import RTS.Models.ModelAlgorithm.RadiusCheck
import RTS.Models.ModelAlgorithm.TwoStepSizes
import RTS.Models.PoissonModels.PoissonEveryModel

/-!
# Algorithm 2 on general models (paper: `thm:models`)

`models` is the theorem: bias, averages and the effect of the check for Algorithm 2 with the check `|x|² + |v|² ≤ K log (1 / h) ^ (3 / 2)`
on every model `MdlDefs.Model L F` whose score is a weighted mean of scores of data points. The statement is written out in the
definition `MdlRunMain.Works`. `models_level` has the check `L(x) + |v|² ≤ l h` instead and needs no condition on the growth of the
scores. `MdlRunRich.richardson` applies to the bias in `Works` and combines the steps `h` and `h / 2`. The runs without a check are
in `MdlRunCor`, examples in `MdlRunLin`, `MdlRunEx` and `MdlRunNoise`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRun

open MdlDefs StepExpansion StepBias CutSharp BatchVar GrowData MdlRunRegion MdlRunBatch MdlRunMain MdlRunRadius

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {L M : E → ℝ} {F : E → E} {w : ι → ℝ} {g : ι → E → E} {κ γ : ℝ} {l : ℝ → ℝ}

/-- **The theorem for any check.** `M` is a gauge, for example `L` or `|x|²`, and the level `l` satisfies the condition
`MdlRunRegion.Check`: it grows faster than `log (1 / h)`, and below it everything that occurs in one step is at most `h ^ (-1 / 16)`. -/
theorem models_check (P : Split L F w g) (U : Gauge L M) (κ0 : 0 < κ) (γ0 : 0 < γ) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b)
    (T : Check L M F (ms w g) (nB (J := J) (er w g)) (SB (er w g)) (fun x => ∑ i, ‖er w g i x‖ ^ 2) l) (z₀ : E × E) :
    Works.{w} L M w g ν γ κ l z₀ :=
  works P U κ0 γ0 hN hν T z₀ (MdlCutAll.solvable P.model P.mean γ0)

/-- **Algorithm 2 on general models.** `L` is a potential in the class `Model`, which needs no bound on the derivatives of the
scores. The score `-∇L` is the mean of the scores `g i` of the data points with the weights `w i` (`Split`). The potential grows at
least quadratically, and the `g i` and their first derivatives are at most `C e^{C |x|}`. The batch consists of two halves with at
least two data points each, drawn independently with the probabilities `w i`. Then for every friction `γ > 0`, every cut `κ > 0`,
every constant `K > 0` and every state `z₀`, the algorithm that goes back to `z₀` before a step from a state with
`|x|² + |v|² > K log (1 / h) ^ (3 / 2)` has all properties in `MdlRunMain.Works`: exactly one stationary law, the bias
`h² b + O(h³)`, the error bounds for averages, and runs that agree with the runs without this check outside an event whose
probability is below every power of `h`. -/
theorem models (P : Split L F w g) {c C G : ℝ} (c0 : 0 < c) (low : ∀ x, c * ‖x‖ ^ 2 - C ≤ L x) (G0 : 0 ≤ G)
    (b0 : ∀ i x, ‖g i x‖ ≤ G * exp (G * ‖x‖)) (b1 : ∀ i x, ‖fderiv ℝ (g i) x‖ ≤ G * exp (G * ‖x‖)) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) (γ0 : 0 < γ) (κ0 : 0 < κ) {K : ℝ} (K0 : 0 < K) (z₀ : E × E) :
    Works.{w} L (fun x => ‖x‖ ^ 2) w g ν γ κ (radius K) z₀ := by
  obtain ⟨D, D0, hD⟩ := size_le (J := J) P hN G0 b0 b1
  exact models_check P (gauge_sq c0 P.model.one low) κ0 γ0 hN hν
    (check_radius D0 hD (radius_top K0) (radius_small K)) z₀

/-- **A check with the potential**, for every model. The level depends on the model. -/
theorem models_level (P : Split L F w g) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (γ0 : 0 < γ)
    (κ0 : 0 < κ) : ∃ l : ℝ → ℝ, Tendsto (fun h => l h / log (1 / h)) (𝓝[>] 0) atTop ∧
      ∀ z₀ : E × E, Works.{w} L L w g ν γ κ l z₀ := by
  obtain ⟨l, T⟩ := check_self (data P (Gauge.self P.model) hN hν κ0)
  exact ⟨l, T.top, fun z₀ => models_check P (Gauge.self P.model) κ0 γ0 hN hν T z₀⟩

end RTS.MdlRun
