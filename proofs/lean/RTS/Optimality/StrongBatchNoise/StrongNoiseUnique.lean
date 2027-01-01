import RTS.Optimality.StrongBatchNoise.StrongNoiseExistence
import RTS.Directional.Harris.HarrisExistence

/-!
# One stationary law from a weight and a common part (paper: `thm:strong-general`)

`unique_of`: if a weight contracts and the laws after two steps from all starts of a bounded set have a common part, there is exactly one
stationary law. `CovaUniq.unique_law` applies it to the algorithm with strong noise and a refresh.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnUniq

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds MinibatchBias MinibatchTheorem MinibatchInstances
  CutSharp BatchVar GrowData GrowKernel GrowRuns GrowBatch GrowScores GrowWeight StrnBatch StrnSpace StrnAlgo StrnStat
open StepLyap (Vq)
open HarrisKernel (Har)

/-- **A drift of a weight and a common part after two steps give one stationary law.** -/
theorem unique_of {X : Type*} [MeasurableSpace X] [Nonempty X] {P : Kernel X X} [IsMarkovKernel P] {w : X → ℝ} (mw : Measurable w)
    (w1 : ∀ z, 1 ≤ w z) {c D h : ℝ} (h0 : 0 < h) (c0 : 0 < c) (D0 : 0 ≤ D) (ch : c * h < 1)
    (d1 : ∀ z, ∫⁻ y, ENNReal.ofReal (w y) ∂P z ≤ ENNReal.ofReal ((1 - c * h) * w z + D * h))
    (sm : ∃ η : Measure X, η ≠ 0 ∧ ∀ z, w z ≤ 8 * (D + 1) / c + 1 → η ≤ (P ∘ₖ P) z) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ P ∘ₘ μ = μ ∧
      ∀ μ' : Measure X, IsProbabilityMeasure μ' → P ∘ₘ μ' = μ' → μ' = μ := by
  have mE : Measurable fun z => ENNReal.ofReal (w z) := mw.ennreal_ofReal
  have w0 : ∀ z, 0 ≤ w z := fun z => zero_le_one.trans (w1 z)
  have q0 : 0 ≤ 1 - c * h := by linarith
  have chp : 0 < c * h := by positivity
  have d2 : ∀ z, ∫⁻ y, ENNReal.ofReal (w y) ∂(P ∘ₖ P) z ≤
      ENNReal.ofReal ((1 - c * h) ^ 2 * w z + 2 * (D + 1) * h) := fun z => by
    rw [Kernel.lintegral_comp _ _ _ mE]
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (1 - c * h) * ENNReal.ofReal (w x) + ENNReal.ofReal (D * h) ∂P z := by
          refine lintegral_mono fun x => (d1 x).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_add (mul_nonneg q0 (w0 x)) (by positivity), ENNReal.ofReal_mul q0]
      _ = ENNReal.ofReal (1 - c * h) * ∫⁻ x, ENNReal.ofReal (w x) ∂P z + ENNReal.ofReal (D * h) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ mE, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (1 - c * h) * ENNReal.ofReal ((1 - c * h) * w z + D * h) + ENNReal.ofReal (D * h) := by
          gcongr; exact d1 z
      _ = ENNReal.ofReal ((1 - c * h) * ((1 - c * h) * w z + D * h) + D * h) := by
          rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add (mul_nonneg q0 (add_nonneg (mul_nonneg q0 (w0 z)) (by positivity)))
            (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ c * h * (D * h) := by positivity
          nlinarith
  obtain ⟨η, η0, hη⟩ := sm
  have har : Har (P ∘ₖ P) w ((1 - c * h) ^ 2) (2 * (D + 1) * h) (8 * (D + 1) / c + 1) η := by
    refine ⟨mw, w1, by positivity, by nlinarith, by positivity, d2, ?_, hη, η0⟩
    have e : 1 - (1 - c * h) ^ 2 = c * h * (2 - c * h) := by ring
    have k : 4 * (2 * (D + 1) * h) / (1 - (1 - c * h) ^ 2) ≤ 8 * (D + 1) / c := by
      rw [e, div_le_div_iff₀ (by nlinarith) c0]
      have : 0 ≤ (D + 1) * (c * h) * (1 - c * h) := by positivity
      nlinarith
    linarith
  exact HarrisLaw.stationary_two har

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Without a symmetry, a stationary law is a law that the kernel leaves unchanged. -/
theorem stat_bind {k : Kernel (E × E) (E × E)} {μ : Measure (E × E)} : Stat {0} k μ ↔ k ∘ₘ μ = μ := by
  constructor
  · intro H
    refine Measure.ext_of_lintegral _ fun f mf => ?_
    rw [Measure.lintegral_bind k.aemeasurable mf.aemeasurable]
    refine H f mf fun g hg z => ?_
    have e : z + (g, (0 : E)) = z := by rw [Set.mem_singleton_iff.mp hg]; exact add_zero z
    rw [e]
  · intro H f mf _
    rw [← Measure.lintegral_bind k.aemeasurable mf.aemeasurable, H]

end RTS.StrnUniq
