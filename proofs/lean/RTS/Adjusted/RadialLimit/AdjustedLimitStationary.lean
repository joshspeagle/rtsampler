import RTS.Adjusted.RadialLimit.HmcLimitChain

/-!
# The stationary limit chains (paper: `res:radial-chain`)

The hypotheses of `radial_chain` and `hmc_chain` hold for the chains of the kernels from the start `N(0, I_D)`, and the limit
chains are reversible: the pair for `N(0, I_2)`, the radial mode alone for `N(0, 1)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeRadialStat

open RadialStep LargeNoise LargeLimitChain LargeFeller ReversibleChain LargeRadialChain LargeRadialLimit LargeHmcChain EssSharp

local notation "N" => gaussianReal 0 1

/-- `res:radial-chain` for the stationary adjusted ray tracer: from `x_0 ~ N(0, I_D)` the pairs `((|x_k|² - D)/√(2D), (x_k)_0)`,
`k ≤ m`, converge in law to the stationary limit chain. -/
theorem ray_stationary {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (m : ℕ) :
    TendstoInDistribution (fun n (ω : ℕ → LargeNoise.Sp n) => WithLp.toLp 2 fun k : Fin (m + 1) => pr n (ω k)) atTop
      (fun ω : ℕ → R2 => WithLp.toLp 2 fun k : Fin (m + 1) => ω k)
      (fun n => pathLaw (trajK ℓ ϑ n) (stdGaussian (LargeNoise.Sp n)))
      (pathLaw (limK (kap ℓ) (cos (√2 * ϑ)) (cos ϑ) (sin ϑ)) (stdGaussian R2)) :=
  radial_chain hℓ hϑ (fun n => exists_chain (trajK ℓ ϑ n) (stdGaussian (LargeNoise.Sp n))) (exists_chain _ _) stationary_start m

/-- `res:radial-chain` for stationary adjusted HMC. -/
theorem hmc_stationary {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (m : ℕ) :
    TendstoInDistribution (fun n (ω : ℕ → LargeNoise.Sp n) => WithLp.toLp 2 fun k : Fin (m + 1) => pr n (ω k)) atTop
      (fun ω : ℕ → R2 => WithLp.toLp 2 fun k : Fin (m + 1) => ω k)
      (fun n => pathLaw (hmcK ℓ ϑ n) (stdGaussian (LargeNoise.Sp n)))
      (pathLaw (limK (kaph ℓ) (cos ϑ ^ 2) (cos ϑ) (sin ϑ)) (stdGaussian R2)) :=
  hmc_chain hℓ hϑ (fun n => exists_chain (hmcK ℓ ϑ n) (stdGaussian (LargeNoise.Sp n))) (exists_chain _ _) stationary_start m

/-- The two limit kernels are reversible for `N(0, I_2)`. -/
theorem pair_reversible (ℓ ϑ : ℝ) :
    (limK (kap ℓ) (cos (√2 * ϑ)) (cos ϑ) (sin ϑ)).IsReversible (stdGaussian R2) ∧
      (limK (kaph ℓ) (cos ϑ ^ 2) (cos ϑ) (sin ϑ)).IsReversible (stdGaussian R2) := by
  have h : ∀ y, cos y ^ 2 ≤ 1 := cos_sq_le_one
  have t := cos_sq_add_sin_sq ϑ
  refine ⟨limK_reversible (h _) t, limK_reversible ?_ t⟩
  have := h ϑ
  nlinarith [sq_nonneg (cos ϑ)]

/-- The radial mode alone. If `ζ` is a chain with the limit kernel, its first component is a chain with the Metropolis kernel
`radK κ r`, and the kernels of both samplers are reversible for `N(0, 1)`. -/
theorem radial_mode (ℓ ϑ : ℝ) {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} {ℱ : Filtration ℕ m0} {κ r c s : ℝ}
    {μ : Measure R2} {ζ : ℕ → Ω → R2} (C : Chain Q ℱ (limK κ r c s) μ ζ) :
    Chain Q ℱ (radK κ r) (μ.map fun y => y 0) (fun k ω => ζ k ω 0) ∧
      (radK (kap ℓ) (cos (√2 * ϑ))).IsReversible N ∧ (radK (kaph ℓ) (cos ϑ ^ 2)).IsReversible N := by
  have h : ∀ y, cos y ^ 2 ≤ 1 := cos_sq_le_one
  refine ⟨first_chain C, radK_reversible (h _), radK_reversible ?_⟩
  have := h ϑ
  nlinarith [sq_nonneg (cos ϑ)]

end RTS.LargeRadialStat
