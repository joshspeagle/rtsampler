import RTS.Accuracy.ErrorOfAverages.AlgorithmAsChain
import RTS.Accuracy.GrowingNoise.SmallBatchRuns

/-!
# Runs of the algorithm (paper: `thm:averages`)

`Run` is a run of the algorithm: in step `k` the random numbers `u k`, which are two halves of a batch and a Gaussian refresh
vector, are independent of the past, and the next state is `GrowRuns.move`. `Run.chain` says that a run is a
Markov chain. `run_exists` says that there is a run from every start law.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.TavgAlgo

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds BiasFormula MinibatchBias ExplGrad
  TavgChain TavgRun TavgSpace CutSharp AlgoTwo BatchVar GrowData GrowKernel GrowRuns
open NfxBias (One Order2)
open LogisticBias (err)
open ReversibleChain (Chain)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]

/-- **A run of the algorithm** with the step `h`, the friction `γ` and the cut `κ`. The score of the data point `i` is `g i`. In
step `k` the two halves of the batch with the law `ν` and the refresh vector with the law `N(0, I)` are drawn independently of
the past. -/
structure Run {Ω : Type*} {m0 : MeasurableSpace Ω} (Q : Measure Ω) (ℱ : Filtration ℕ m0) (g : ι → E → E)
    (ν : Measure ((J → ι) × (J → ι))) (h γ κ : ℝ) (p₀ : Measure (E × E)) (u : ℕ → Ω → ((J → ι) × (J → ι)) × E)
    (z : ℕ → Ω → E × E) : Prop where
  start_meas : Measurable[ℱ 0] (z 0)
  start : Q.map (z 0) = p₀
  meas : ∀ k, Measurable[ℱ (k + 1)] (u k)
  law : ∀ k, Q.map (u k) = ν.prod (stdGaussian E)
  fresh : ∀ k, Indep (MeasurableSpace.comap (u k) inferInstance) (ℱ k) Q
  step : ∀ k o, z (k + 1) o = move h γ κ g (z k o) (u k o)

variable [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {κ γ : ℝ} {s : E → E} {ξ : ι → E → E}

/-- **A run is a Markov chain** with the kernel of the bias theorem. -/
theorem Run.chain {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {h : ℝ}
    {p₀ : Measure (E × E)} {u : ℕ → Ω → ((J → ι) × (J → ι)) × E} {z : ℕ → Ω → E × E} (hN : 2 ≤ Fintype.card J)
    (M : Msr s (nB (J := J) ξ) (KB κ (fun _ => ξ) h)) (R : Run Q ℱ (fun i y => s y + ξ i y) ν h γ κ p₀ u z) :
    Chain Q ℱ (Pk s (nB ξ) ν (KB κ fun _ => ξ) γ h) p₀ z := by
  refine rec_chain (N := ν.prod (stdGaussian E)) (move_meas (γ := γ) (ξ := fun _ => ξ) hN M) (fun x => ?_) R.start_meas R.start
    R.meas R.law R.fresh R.step
  rw [← GrowMain.trans_eq (ν := ν) (γ := γ) (ξ := fun _ => ξ) hN M]
  rfl

omit [DecidableEq J] [MeasurableSingletonClass ((J → ι) × (J → ι))] [Fintype ι] in
/-- **There is a run from every start law**, on the space of the start and of a sequence of independent draws. -/
theorem run_exists (g : ι → E → E) (h γ κ : ℝ) (p₀ : Measure (E × E)) [IsProbabilityMeasure p₀] :
    ∃ (Q : Measure ((E × E) × (ℕ → ((J → ι) × (J → ι)) × E))) (ℱ : Filtration ℕ inferInstance)
      (u : ℕ → (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) → ((J → ι) × (J → ι)) × E)
      (z : ℕ → (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) → E × E),
      IsProbabilityMeasure Q ∧ Run Q ℱ g ν h γ κ p₀ u z := by
  refine ⟨p₀.prod (CoordPath.seqL (ν.prod (stdGaussian E))), pastF _ _, fun k p => p.2 k,
    fun k p => CoordPath.run (fun q => move h γ κ g q.1 q.2) p.1 p.2 k, inferInstance, past_start, ?_, past_adapted,
    past_noise, past_indep p₀, fun k p => rfl⟩
  change (p₀.prod _).map Prod.fst = p₀
  rw [Measure.map_fst_prod, measure_univ, one_smul]

end RTS.TavgAlgo
