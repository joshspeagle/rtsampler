import RTS.Bias.NoisySchemes.NoisyTrajectoryDifferences

/-!
# Uniform ergodicity with noisy scores and random steps for every regular target (paper: `prop:noisy-scheme`(i))

`erg_any`: for every regular target in dimension `D ≥ 2` and every length `S > 0` the refreshed chains are geometrically ergodic
with constants that do not depend on the number of steps and on the noise level. The common part of the transition laws comes
from trajectories of the flow with full rank (`CommonPartOfChain.erg_near_flow`), without any symmetry of the target.
If the target is radial, then the stationary laws are invariant under rotations.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.NanyErg

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    MixtWord
open BiasHarris BiasAbstract BiasErgodic BiasEqui BiasRadial
open NmixWord NmixMerge NmixSum NmixChain NmixErg NanyReg
open ClasDoeb ClasNear
open CoordPath (seqL)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L : E → ℝ} {m b M Γ γ : ℝ}
  {J : Type} [MeasurableSpace J] [Finite J] [MeasurableSingletonClass J] {α : J → ℝ} {T : J → List Sub} (P : Measure J)
  [IsProbabilityMeasure P]

/-- **Uniform geometric ergodicity** of the chains with noisy scores and random steps for every regular target. -/
theorem erg_any [Nontrivial E] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg lam : ℝ}
    (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    ∃ q K₁ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ σ, |σ| ≤ Sg → Drift (Xk L α T S K σ P) (wt lam) q K₁ ∧
      ∃ μ, Erg (Xk L α T S K σ P) (wt lam) C ρ M' μ ∧
        ((∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) → ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ) := by
  obtain ⟨q, K₁, q0, q1, k1, K₂, D⟩ := drift_x (Sg := Sg) P h hT hD S0 l0
  choose! C _ _ HN using fun R (R0 : 0 ≤ R) => good_x P h hT hD (R := R) (S := S) R0 S0 Sg0
  obtain ⟨R₀, R₁, δ, R00, R10, δ0, e⟩ := CommonPartOfChain.erg_near_flow h hD S0 q0 q1 k1 l0 C
  obtain ⟨C', ρ, e⟩ := e (1 / 4) (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨K₃, -, N₀⟩ := HN R₀ R00 δ δ0
  obtain ⟨K₄, -, N₁⟩ := HN R₁ R10 δ δ0
  refine ⟨q, K₁, C', ρ, K₁ / (1 - q), max K₂ (max K₃ K₄), fun K hK σ hσ => ?_⟩
  obtain ⟨hK2, hK3, hK4⟩ : K₂ ≤ K ∧ K₃ ≤ K ∧ K₄ ≤ K := by simpa using hK
  have d : Drift (Xk L α T S K σ P) (wt lam) q K₁ := D K hK2 σ hσ
  have mY : Measurable fun p : Phase E × ((ℕ → J) × (ℕ → E)) => rn L σ (xw α T S K p.2.1) p.2.2 p.1 :=
    (meas_x h α T S K σ).1.comp (f := fun p : Phase E × ((ℕ → J) × (ℕ → E)) => (p.1.1, (p.1.2, p.2)))
      ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have H : ∃ μ, Erg (Xk L α T S K σ P) (wt lam) C' ρ (K₁ / (1 - q)) μ := e ((ℕ → J) × (ℕ → E)) ((seqL P).prod (seqL (stdGaussian E)))
    (fun q z => rn L σ (xw α T S K q.1) q.2 z) mY (N₀ K hK3 σ hσ) (N₁ K hK4 σ hσ) d
  obtain ⟨μ, hμ⟩ := H
  refine ⟨d, μ, hμ, fun hrot g => ?_⟩
  have : IsMarkovKernel (Xk L α T S K σ P) := markov_x P h α T S K σ
  haveI := hμ.prob
  have eq : Equi (Xk L α T S K σ P) := equi_x P h (scr_rot (h.smooth.differentiable (by norm_num)) hrot) α T S K σ
  exact hμ.uniq _ ((Measure.isProbabilityMeasure_map_iff g.continuous.measurable.aemeasurable).mpr inferInstance)
    (stat_rot (T := Xk L α T S K σ P) eq hμ.stat g)

end RTS.NanyErg
