import RTS.Bias.RandomLength.TrajectorySecondDifferences
import RTS.Bias.RandomLength.NearShortLength

/-!
# Two trajectories in almost opposite directions (paper: `prop:random-length`)

* `Pair`: the hypotheses for two trajectories `F₁, F₂` that are close to trajectories `G₁, G₂` with `G₂ ∘ flip ∘ G₁ = flip ∘ G`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.ZigLan

open Sampler FlowMap FlowSteps BiasPath NoisyStep GapSteer VaryShort ZigRev ZigSec

section short

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Two trajectories `F₁`, `F₂` near `G₁`, `G₂`, where `G₂` retraces a part of `G₁` and leaves the trajectory `G`. The bounds hold on the ball of radius `R`, and `l` is a bound of the path length. -/
structure Pair (F₁ F₂ G₁ G₂ G : Phase E → Phase E) (R l C e : ℝ) : Prop where
  m1 : Measurable F₁
  m2 : Measurable F₂
  path1 : ∀ z, ‖(F₁ z).1 - z.1‖ ≤ l
  path2 : ∀ z, ‖(G₁ z).1 - z.1‖ ≤ l
  sd1 : ∀ lm : ℝ, 0 ≤ lm → ∀ z₀ z₁ z₂ : Phase E, ‖z₀.1‖ ≤ R → ‖z₁.1‖ ≤ R → ‖z₂.1‖ ≤ R → Ph lm (F₁ z₀) (F₁ z₁) (F₁ z₂) ≤ C * Ph lm z₀ z₁ z₂
  sd2 : ∀ lm : ℝ, 0 ≤ lm → ∀ z₀ z₁ z₂ : Phase E, ‖z₀.1‖ ≤ R + l → ‖z₁.1‖ ≤ R + l → ‖z₂.1‖ ≤ R + l → Ph lm (F₂ z₀) (F₂ z₁) (F₂ z₂) ≤ C * Ph lm z₀ z₁ z₂
  sd3 : ∀ lm : ℝ, 0 ≤ lm → ∀ z₀ z₁ z₂ : Phase E, ‖z₀.1‖ ≤ R → ‖z₁.1‖ ≤ R → ‖z₂.1‖ ≤ R → Ph lm (G z₀) (G z₁) (G z₂) ≤ C * Ph lm z₀ z₁ z₂
  lip : ∀ z z' : Phase E, ‖z.1‖ ≤ R + l → ‖z'.1‖ ≤ R + l → ‖(G₂ z).1 - (G₂ z').1‖ ≤ C * (‖z.1 - z'.1‖ + ‖(z.2 : E) - z'.2‖)
  near1 : ∀ z : Phase E, ‖z.1‖ ≤ R → ‖(F₁ z).1 - (G₁ z).1‖ + ‖((F₁ z).2 : E) - (G₁ z).2‖ ≤ e
  near2 : ∀ z : Phase E, ‖z.1‖ ≤ R + l → ‖(F₂ z).1 - (G₂ z).1‖ ≤ e
  back : ∀ z, (G₂ (Sampler.flip (G₁ z))).1 = (G z).1

end short

end RTS.ZigLan
