import RTS.HighDim.ExactGradients.RefreshedAutocorrelations
import RTS.HighDim.ExactGradients.RefreshedCoordinates
import RTS.HighDim.ExactGradients.UnadjustedHmc

/-!
# The limit chain over the range of trajectories (paper: `thm:limit-chain`(ii)-(iv), `ass:C`(i))

`Fam h K E μ`: the dimensions of `E i` tend to infinity and `μ i` is a rotation-invariant stationary law of the refreshed DKD
chain with exact gradients on `N(0, I_D)`, at the step `h` with `K` steps per trajectory.

* `limit_chain`: their limits as `D → ∞`, for `h ≤ h₀` and `ϑ₀ ≤ K h ≤ ϑ₁ < π/√2`: the law of `k` coordinates in total variation,
  the process of `k` coordinates, the process of the fluctuations of `|x|²`, and the midpoint scalars at every step.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusRange

open Sampler RadialChain RadiusStep RadiusChain RadiusPolar RadiusMean RadiusLimit RadiusGauss RadiusTV CoordProb CoordPath
  CoordWeak
open RadiusHmc RadiusJac RadiusPair
open RadiusCoord (Ch Ch_meas AR AR_meas)
open RadiusFluct (fl fl_meas Vr br)

/-- Rotation-invariant stationary laws of the refreshed chain, in dimensions that tend to infinity. -/
structure Fam (h : ℝ) (K : ℕ) (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (μ : ∀ i, Measure (E i)) : Prop where
  dim : Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop
  rot : ∀ i, Rot (μ i)
  inv : ∀ i, (ends (ray (E i) (√(Module.finrank ℝ (E i)) * h) K)).Invariant (μ i)

section families

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, Nontrivial (E i)]

/-- The limits of `thm:limit-chain` for the step `h`, `K` steps per trajectory and the rapidity `δ`. With `Θ = K θ` and
`R_c = δ/sinh δ`: `marginal` is (ii), `coords` is (iii), `radius` is (iv), and `mid` is `ass:C`(i). -/
structure Limits (h : ℝ) (K : ℕ) (δ : ℝ) (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] : Prop where
  marginal : ∀ (k : ℕ) (f : ∀ i, Fin k → E i), (∀ i, Orthonormal ℝ (f i)) →
    Tendsto (fun i => tvDist ((μ i).map (co (f i))) ((stdGaussian (EuclideanSpace ℝ (Fin k))).map fun t => √(δ / sinh δ) • t))
      atTop (𝓝 0)
  coords : ∀ (k : ℕ) (f : ∀ i, Fin k → E i), (∀ i, Orthonormal ℝ (f i)) → ∀ (e : ∀ i, Dir (E i)) (n : ℕ),
    Tendsto (fun i => fdd (Ch_meas (e i) (√(Module.finrank ℝ (E i)) * h) K) (co_meas (f i)) (stdGaussian (E i)) (μ i) n) atTop
      (𝓝 (fdd (AR_meas k (cos (K * LimitOrbit.angle δ)) (√(δ / sinh δ) * sin (K * LimitOrbit.angle δ))) measurable_id
        (stdGaussian (EuclideanSpace ℝ (Fin k))) ((stdGaussian (EuclideanSpace ℝ (Fin k))).map fun t => √(δ / sinh δ) • t) n))
  radius : ∀ (e : ∀ i, Dir (E i)) (n : ℕ),
    Tendsto (fun i => fdd (Ch_meas (e i) (√(Module.finrank ℝ (E i)) * h) K) (fl_meas (δ / sinh δ)) (stdGaussian (E i)) (μ i) n)
        atTop
      (𝓝 (fdd (RadiusProcess.G_meas (mulL (cos (K * ra δ)))) measurable_id (gl (br h δ K)) (gl (Vr h δ)) n))
  mid : ∀ j : ℕ, Small atTop (fun i => (μ i).prod (unif (E i))) fun i z =>
    (‖mid (√(Module.finrank ℝ (E i)) * h) (ray (E i) (√(Module.finrank ℝ (E i)) * h) j z)‖ ^ 2 / Module.finrank ℝ (E i),
      ⟪mid (√(Module.finrank ℝ (E i)) * h) (ray (E i) (√(Module.finrank ℝ (E i)) * h) j z),
        ((ray (E i) (√(Module.finrank ℝ (E i)) * h) j z).2 : E i)⟫ / √(Module.finrank ℝ (E i))) - (δ / sinh δ + h ^ 2 / 4, h / 2)

end families

/-- **`thm:limit-chain`(ii), (iii), (iv) and `ass:C`(i)** for `h ≤ h₀` and `ϑ₀ ≤ K h ≤ ϑ₁ < π/√2`. -/
theorem limit_chain {ϑ₀ ϑ₁ : ℝ} (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) (hϑ₁ : ϑ₁ * √2 < π) : ∃ h₀, 0 < h₀ ∧
    ∀ (h : ℝ) (K : ℕ), 0 < h → h ≤ h₀ → ϑ₀ ≤ K * h → K * h ≤ ϑ₁ → ∀ δ, 0 < δ → 2 * δ * tanh (δ / 2) = h ^ 2 →
      ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
        [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, Nontrivial (E i)] (μ : ∀ i, Measure (E i))
        [∀ i, IsProbabilityMeasure (μ i)], Fam h K E μ → Limits h K δ μ := by
  obtain ⟨h₀, h00, h2, H⟩ := RadiusLag.range hϑ h01 hϑ₁
  refine ⟨h₀, h00, ?_⟩
  intro h K h0 hh k0 k1 δ d0 hd E _ _ _ _ _ _ μ _ F
  obtain ⟨hK, G⟩ := H h K h0 hh k0 k1 δ d0 hd
  have r := G E μ F.dim F.inv
  have c := r.conc
  have R0 : 0 < δ / sinh δ := div_pos d0 (sinh_pos_iff.mpr d0)
  exact ⟨fun k f hf => RadiusMarginal.marginal c R0 F.rot hf, fun k f hf e n =>
      RadiusCoord.process h0 d0 hd c F.rot F.inv e hf n,
    fun e n => RadiusFluct.process r h0 (hh.trans_lt h2) d0 hd e F.inv hK n, fun j => midpoint c h0 R0.le (fix_Rc h0 d0 hd) j⟩

end RTS.RadiusRange
