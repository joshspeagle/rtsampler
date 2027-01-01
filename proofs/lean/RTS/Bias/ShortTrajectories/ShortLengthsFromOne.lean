import RTS.Bias.ShortTrajectories.FlowContractsL2

/-!
# Inequalities in `L²`

* `tri`, `cs`: the triangle inequality and the Cauchy-Schwarz inequality in `L²`, written with integrals.
* `mp_pos`: the projection to the position maps `ρ₀` to the law of the position.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapSmall

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasErgodic BiasPot ReversibleChain
  GapL2

section l2

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F G : Z → ℝ}

theorem nrm (hF : MemLp F 2 μ) : ‖hF.toLp F‖ = √(∫ z, F z ^ 2 ∂μ) := by
  have : ‖hF.toLp F‖ ^ 2 = ∫ z, F z ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with z hz
    rw [hz]; simp [sq]
  rw [← this, sqrt_sq (norm_nonneg _)]

/-- The triangle inequality in `L²`. -/
theorem tri (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : √(∫ z, (F z + G z) ^ 2 ∂μ) ≤ √(∫ z, F z ^ 2 ∂μ) + √(∫ z, G z ^ 2 ∂μ) := by
  rw [← nrm hF, ← nrm hG]
  have := nrm (hF.add hG)
  simp only [Pi.add_apply] at this
  rw [← this, MemLp.toLp_add]
  exact norm_add_le _ _

/-- The Cauchy-Schwarz inequality in `L²`. -/
theorem cs (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : Integrable (fun z => F z * G z) μ ∧ |∫ z, F z * G z ∂μ| ≤ √(∫ z, F z ^ 2 ∂μ) * √(∫ z, G z ^ 2 ∂μ) := by
  refine ⟨hF.integrable_mul hG, ?_⟩
  have e : ⟪hF.toLp F, hG.toLp G⟫ = ∫ z, F z * G z ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with z h1 h2
    rw [h1, h2]; simp [mul_comm]
  rw [← e, ← nrm hF, ← nrm hG]
  exact abs_real_inner_le_norm _ _

end l2

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

variable [Nontrivial E]

theorem mp_pos : MeasurePreserving (Prod.fst : Phase E → E) (rho L) (pos L) := measurePreserving_fst

end RTS.GapSmall
