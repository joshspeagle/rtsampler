import RTS.Bias.NoisySchemes.NoisyErgodicEveryTarget
import RTS.Bias.EveryLength.BiasEveryLength
import RTS.Bias.ShortTrajectories.MixturesLogisticRegular

/-!
# The function of a composition, for every regular target (paper: `prop:random-scheme`)

* `pot_any`, `pot_same`: for every regular target in dimension `D ≥ 2` and every trajectory length `S > 0`, the equation for the
  function `a` of a composition has exactly one solution with the growth bound and mean zero.
* `pot_gauss`: on the Gaussian this function is `12 β₂` times that of DKD.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.NanyMix

open FlowSteps hiding Pot
open Sampler FlowMap ShadowThm ShadowDensity ShadowWord ShadowGauss BiasHarris BiasAbstract BiasKernel BiasMain BiasTame
  BiasSource BiasRun BiasErgodic BiasDrift BiasGauss BiasEqui BiasRadial BiasPot BiasExp GaussianStart MixtWord
  MixtBias
open ClasDoeb ClasNear
open BiasNoise (Pot)
open ZigNoise (Reg)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {L : E → ℝ} {l : J → List Sub} {m b M Γ γ S lam : ℝ}

variable (P : Measure J) [IsProbabilityMeasure P]

/-! ### The function of a composition -/

/-- The equation for the function `a` of a composition has a solution, at every length. -/
theorem pot_any (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l₀ : List Sub} (hl : Scheme L l₀) (S0 : 0 < S)
    (l0 : 0 < lam) : ∃ a, Pot L S lam (src L l₀ S) a := by
  obtain ⟨-, -, -, -, -, a, -, -, a1, a2, a3, a4, -⟩ := ClasMain.clean_every h hD hl S0 l0
  exact ⟨a, a1, a2, a3, a4⟩

/-- The solution is determined by the equation, the growth bound and the mean. -/
theorem pot_same (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {q a a' : E → ℝ}
    (ha : Pot L S lam q a) (ha' : Pot L S lam q a') : a = a' := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨_, _, _, _, _, D, Er⟩ := ClasUErg.erg_flow_every h hD S0 l0
  exact ha.unique h D Er ha'

/-- On the Gaussian the function of a composition is `12 β₂` times that of DKD. -/
theorem pot_gauss (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {l₀ : List Sub} {a a' : E → ℝ}
    (ha : Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a) (ha' : Pot (L0 : E → ℝ) S lam (src L0 l₀ S) a') :
    a' = fun x => 12 * beta l₀ * a x := by
  refine pot_same tame_L0 hD S0 l0 ha' ⟨continuous_const.mul ha.cont, ?_, fun x => ?_, ?_⟩
  · obtain ⟨A, hA⟩ := ha.bd
    refine ⟨|12 * beta l₀| * A, fun x => ?_⟩
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA x) (abs_nonneg _)
  · rw [integral_const_mul, src_gauss l₀, ← ha.eq x]; ring
  · rw [integral_const_mul, ha.mean, mul_zero]

end RTS.NanyMix
