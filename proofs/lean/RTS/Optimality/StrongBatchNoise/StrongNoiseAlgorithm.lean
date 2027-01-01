import RTS.Optimality.StrongBatchNoise.StrongNoiseAverages
import RTS.Optimality.StrongBatchNoise.StrongNoiseBatches
import RTS.Accuracy.ErrorOfAverages.AlgorithmAverages

/-!
# Averages of Algorithm 2 with score noise of order `h ^ (-1/2)` (paper: `thm:strong-general`)

At the step `h` the score computed from the data point `i` is `s x + loud J γn ξ h i x`, where the error is `√(2 B γn / h) ξ i x` with
the batch size `B = 2 |J|` and `∑ w i ξ i ξ iᵀ = I`. The noise of the batches then acts as the friction `γn`, and the limit has the
friction `γ = γr + γn` with the refresh friction `γr ≥ 0`. `StrongRun` is the statement for stationary laws and for runs. It is proved in
`CovaInst.iso_run`, as the case `Σ = I` of the theorem for errors whose covariance `Σ(x)` depends on the position.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnAlgo

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds MinibatchBias MinibatchTheorem MinibatchInstances
  ExplGrad TavgAlgo CutSharp BatchVar GrowData GrowKernel GrowRuns GrowBatch GrowScores StrnBatch StrnSpace
open ExplThird (tri)
open ReversibleChain (Chain)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]

variable (J) in
/-- **The errors of the scores** at the step `h`: their size is `√(2 B γn / h)` with the batch size `B = 2 |J|`. -/
noncomputable def loud (γn : ℝ) (ξ : ι → E → E) (h : ℝ) (i : ι) (x : E) : E := √(2 * (2 * Fintype.card J) * γn / h) • ξ i x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq J] [Fintype ι] [MeasurableSpace (J → ι)] in
theorem loud_eq {γn : ℝ} (g : 0 < γn) (ξ : ι → E → E) (h : ℝ) :
    loud J γn ξ h = big √(2 * (2 * Fintype.card J) * γn) ξ h := by
  funext i x; rw [loud, big, sqrt_div (by positivity)]

/-- **The statement for the algorithm.** `f` is a test function of the position with polynomial growth, `φ` a solution of the Poisson
equation of the Langevin dynamics with the friction `γr + γn`, and `j` is the order of the error in powers of `√h`. -/
def StrongRun (ν : Measure ((J → ι) × (J → ι))) (κ γr γn : ℝ) (s : E → E) (ξ : ι → E → E) (pr : Measure E) (j : ℕ) : Prop :=
  ∀ f : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) →
    ∀ (p : ℕ) (A : ℝ), (∀ x, |f x| ≤ A * (1 + ‖x‖ ^ 2) ^ p) →
    (∃ φ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧ ∀ z, gen s (γr + γn) φ z = f z.1 - ∫ x, f x ∂pr) ∧
    ∀ φ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ → (∀ z, gen s (γr + γn) φ z = f z.1 - ∫ x, f x ∂pr) → ∀ θ, 0 < θ →
      ∃ h₂, 0 < h₂ ∧ h₂ ≤ 1 ∧ ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ →
      (∀ μ : Measure (E × E), IsProbabilityMeasure μ →
        Stat {0} (Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h) μ →
        Integrable (fun z => f z.1) μ ∧ |∫ z, f z.1 ∂μ - ∫ x, f x ∂pr| ≤ C * √h ^ j) ∧
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (z₀ : E × E)
        (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        Run Q ℱ (fun i y => s y + loud J γn ξ h i y) ν h γr κ (dirac z₀) u z → ∀ k : ℕ, 0 < k →
        MemLp (fun o => (∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) 2 Q ∧
        √(∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
          √(2 * (γr + γn) * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (k * h)) +
            C * exp (θ * ‖z₀‖ ^ 2) * (1 / (k * h) + √h ^ j)

variable {s : E → E} {ξ : ι → E → E}

omit [MeasurableSpace (J → ι)] in
/-- One step is measurable for continuous scores. -/
theorem msr_cont {ζ : ι → E → E} (hs : Continuous s) (hζ : ∀ i, Continuous (ζ i)) (κ h : ℝ) :
    Msr s (nB (J := J) ζ) (KB κ (fun _ => ζ) h) where
  s := hs.measurable
  n := fun b => by
    have a : ∀ a : J → ι, Continuous fun y => av (fun i => ζ i y) a := fun a =>
      (continuous_finsetSum _ fun j _ => hζ (a j)).const_smul _
    exact (((a b.1).add (a b.2)).const_smul (1 / 2 : ℝ)).measurable
  K := fun b => by
    have c : Continuous (KB κ (fun _ => ζ) h b) := Kx_cont (fun a => Rb_cont hζ a) fun a y => Rb_sy
    exact ((c.comp continuous_fst).clm_apply continuous_snd).measurable

end RTS.StrnAlgo
