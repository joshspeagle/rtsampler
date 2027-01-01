import RTS.Collapse.LowRankNoise.CollapseLimitSemigroup

/-!
# Weak limits of stationary laws of the chain (paper: `res:collapse`(i))

`P_t` (`AnisoLimitCollapse.PE`) is the limit semigroup with noise matrix `r P_V`, that is `C = r² P_V`. The paper has `r² = D / k`.

* `limit_of_stationary`: weak limits of stationary laws of the chain are invariant laws of `(P_t)`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal ContDiff

set_option linter.unusedSectionVars false

namespace RTS.ExAnisoLimit

open Sampler FlowMap FlowInvariance AnisoKick AnisoGenerator AnisoCompare AnisoScheme AnisoChains AnisoSemigroup AnisoKernel AnisoPlain
  AnisoInvariance AnisoProcess AnisoCollapse AnisoLimitLaw AnisoLimitCollapse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {V : Submodule ℝ E}

/-- Weak limits of stationary laws of the chain are invariant under the limit semigroup, hence carried by the manifold. -/
theorem limit_of_stationary {sd : V → V} (hd : LocallyLipschitz sd) {sn : Vᗮ → Vᗮ} (hn : LocallyLipschitz sn) (r c τ : ℝ)
    {ι : Type*} {l : Filter ι} [l.NeBot] {h : ι → ℝ} (h0 : ∀ i, 0 < h i) (h1 : ∀ i, h i ≤ 1) (hh : Tendsto h l (𝓝 0))
    {μs : ι → ProbabilityMeasure (Phase E)}
    (st : ∀ i, Stationary (stdGaussian E) (step KK (score V sd sn) (fun _ => r • V.starProjection) c τ (h i)) (μs i : Measure (Phase E)))
    {μ : ProbabilityMeasure (Phase E)} (hμ : Tendsto μs l (𝓝 μ)) (t : ℝ≥0) : (PE hd hn r c τ t).Invariant (μ : Measure (Phase E)) := by
  have R := plain_reg measurable_KK shear_KK c τ ((ll_score hd hn).comp lfst) ((LocallyLipschitz.const (r • V.starProjection)).comp lfst)
  exact stationary_limit R R h0 h1 hh st hμ t

end RTS.ExAnisoLimit
