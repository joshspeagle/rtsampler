import RTS.Models.ModelAlgorithm.CheckedAlgorithm
import RTS.Models.ModelAlgorithm.RadiusCheck
import RTS.Models.PoissonModels.PoissonEveryModel

/-!
# Algorithm 2 on general models (paper: `thm:models`)

`models_check` is the theorem for any check: bias, averages and the effect of the check for Algorithm 2 on every model
`MdlDefs.Model L F` whose score is a weighted mean of scores of data points. The statement is written out in the definition
`MdlRunMain.Works`. `models_level` has the check `L(x) + |v|² ≤ l h` and needs no condition on the growth of the scores. The runs
without a check are in `MdlRunCor`.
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

/-- **A check with the potential**, for every model. The level depends on the model. -/
theorem models_level (P : Split L F w g) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (γ0 : 0 < γ)
    (κ0 : 0 < κ) : ∃ l : ℝ → ℝ, Tendsto (fun h => l h / log (1 / h)) (𝓝[>] 0) atTop ∧
      ∀ z₀ : E × E, Works.{w} L L w g ν γ κ l z₀ := by
  obtain ⟨l, T⟩ := check_self (data P (Gauge.self P.model) hN hν κ0)
  exact ⟨l, T.top, fun z₀ => models_check P (Gauge.self P.model) κ0 γ0 hN hν T z₀⟩

end RTS.MdlRun
