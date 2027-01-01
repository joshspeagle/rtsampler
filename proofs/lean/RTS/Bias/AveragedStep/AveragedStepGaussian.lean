import RTS.Bias.AveragedStep.SphericalLaplacian
import RTS.Bias.AveragedStep.AveragedStepExamples
import RTS.Bias.AveragedStep.SchemeNoiseConstants
import RTS.Bias.Shadow.ShadowGaussianFourthOrder

/-!
# The averaged step under friction scaling (paper: `prop:friction`)

`friction_limit`: the generator per unit arc under friction scaling, for every target of `prop:friction`.
-/

open Real MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgInst

open Sampler AvgStep AvgSource AvgOneStep AvgTemper AvgFriction AvgG4 AvgFourth ShadowThm GaussianStart FlowSteps
open FlowMap AvgSchemes AvgWord AvgLapQ AvgExample AvgShadowNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

/-- **Generator under friction scaling.** If `σ(h)² h = Γ` for all steps, then `(𝓕_σ - I) f / h` converges to
`(𝒜 + ℬ + ½ Γ c² Δ_S) f` as `h → 0`. -/
theorem friction_limit {c : ℝ} (c0 : 0 ≤ c) {s : E → E} (hs : ContDiff ℝ 2 s) {f : E × E → ℝ} (hf : ContDiff ℝ 4 f)
    {Γ : ℝ} (Γ0 : 0 ≤ Γ) {σ : ℝ → ℝ} (σ0 : ∀ h, 0 ≤ σ h) (hσ : ∀ h, 0 < h → σ h ^ 2 * h = Γ) (z : Phase E) :
    Tendsto (fun h => h⁻¹ * (Fn c s (σ h) h f z - f (emb z))) (𝓝[>] 0)
      (𝓝 (opA f (emb z) + opB c s f (emb z) + 1 / 2 * Γ * c ^ 2 * lapS f z)) := by
  obtain ⟨C, C0, H⟩ := friction_ii c0 hs hf ‖z.1‖ Γ0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have k : Tendsto (fun h : ℝ => C * h) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => C * h) (𝓝 0) (𝓝 (C * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun h => norm_nonneg _) ?_ k
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with h hh
  have hp : 0 < h := hh.1
  have b := H z h (σ h) le_rfl hp.le hh.2 (σ0 h) (hσ h hp).le
  have e : h⁻¹ * (Fn c s (σ h) h f z - f (emb z)) - (opA f (emb z) + opB c s f (emb z) + 1 / 2 * Γ * c ^ 2 * lapS f z) =
      h⁻¹ * (Fn c s (σ h) h f z - f (emb z) - h * (opA f (emb z) + opB c s f (emb z)) -
        1 / 2 * σ h ^ 2 * c ^ 2 * h ^ 2 * lapS f z) := by
    rw [← hσ h hp]; field_simp; ring
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  calc h⁻¹ * _ ≤ h⁻¹ * (C * h ^ 2) := by gcongr
    _ = C * h := by field_simp

end RTS.AvgInst
