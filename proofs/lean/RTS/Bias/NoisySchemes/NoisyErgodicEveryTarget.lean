import RTS.Bias.NoisySchemes.NoisyTrajectoryDifferences

/-!
# Uniform ergodicity with noisy scores and random steps for every regular target (paper: `prop:noisy-scheme`(i))

`erg_any`: for every regular target in dimension `D ≥ 2` and every length `S > 0` the refreshed chains are geometrically ergodic
with constants that do not depend on the number of steps and on the noise level. The common part of the transition laws comes
from trajectories of the flow with full rank (`ClasDoeb.doeblin_fix`, `ClasNear.far_all`), without any symmetry of the target.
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
  have hF := fld_lip h
  obtain ⟨q, K₁, q0, q1, k1, K₂, D⟩ := drift_x (Sg := Sg) P h hT hD S0 l0
  obtain ⟨R, r, hR, -, hr⟩ := GapErg.radius (E := E) q1 k1 l0
  have pth : ∀ z, ‖(fl L S z).1 - z.1‖ ≤ S := fun z => (disp_flow hF S z).trans (by rw [abs_of_pos S0])
  obtain ⟨R₀, R00, dob⟩ := doeblin_fix (continuous_flow_right hF S) (flow_flip_flow hF S) S0.le pth (far_all h hD S0)
  obtain ⟨C, C1, rf, HN⟩ := good_x P h hT hD (R := R₀) (S := S) R00 S0 Sg0
  obtain ⟨δ₂, δ20, dob⟩ := dob C (by linarith) rf
  obtain ⟨n, R₁, δ₁, n1, R10, δ10, dob⟩ := dob r
  obtain ⟨ε, ε0, dob⟩ := dob (1 / 4) (by norm_num)
  obtain ⟨C₀, -, -, HN'⟩ := good_x P h hT hD (R := R₁) (S := S) R10 S0 Sg0
  obtain ⟨K₄, -, HN⟩ := HN δ₂ δ20
  obtain ⟨K₅, -, HN'⟩ := HN' δ₁ δ10
  obtain ⟨C'', ρ, e⟩ := erg_of (X := E) q0 q1 k1 ε0 n1 hR
  refine ⟨q, K₁, C'', ρ, K₁ / (1 - q), max K₂ (max K₄ K₅), fun K hK σ hσ => ?_⟩
  have d : Drift (Xk L α T S K σ P) (wt lam) q K₁ := D K ((le_max_left _ _).trans hK) σ hσ
  haveI : IsMarkovKernel (Xk L α T S K σ P) := markov_x P h α T S K σ
  obtain ⟨G, mG, pG, hG⟩ := HN K (((le_max_left _ _).trans (le_max_right _ _)).trans hK) σ hσ
  obtain ⟨G', -, pG', hG'⟩ := HN' K (((le_max_right _ _).trans (le_max_right _ _)).trans hK) σ hσ
  have mY : Measurable fun p : Phase E × ((ℕ → J) × (ℕ → E)) => rn L σ (xw α T S K p.2.1) p.2.2 p.1 :=
    (meas_x h α T S K σ).1.comp (f := fun p : Phase E × ((ℕ → J) × (ℕ → E)) => (p.1.1, (p.1.2, p.2)))
      ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨ζ, ζ1, ζ2⟩ := dob ((ℕ → J) × (ℕ → E)) ((seqL P).prod (seqL (stdGaussian E)))
    (fun q z => rn L σ (xw α T S K q.1) q.2 z) G' G mY pG' mG pG (fun q hq z hz => (hG' q hq).2 z hz) (fun q hq => hG q hq)
  obtain ⟨μ, hμ⟩ := e (Xk L α T S K σ P) _ d ⟨ζ, ζ1, fun z hz => ζ2 z (hr z hz)⟩
  refine ⟨d, μ, hμ, fun hrot g => ?_⟩
  haveI := hμ.prob
  have eq : Equi (Xk L α T S K σ P) := equi_x P h (scr_rot (h.smooth.differentiable (by norm_num)) hrot) α T S K σ
  exact hμ.uniq _ ((Measure.isProbabilityMeasure_map_iff g.continuous.measurable.aemeasurable).mpr inferInstance)
    (stat_rot (T := Xk L α T S K σ P) eq hμ.stat g)

end RTS.NanyErg
