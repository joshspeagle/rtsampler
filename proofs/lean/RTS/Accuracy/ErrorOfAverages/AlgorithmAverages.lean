import RTS.Accuracy.ErrorOfAverages.AlgorithmAsChain
import RTS.Accuracy.GrowingNoise.SmallBatchRuns

/-!
# The error of averages of the algorithm (paper: `thm:averages`)

`Run` is a run of the algorithm: in step `k` the random numbers `u k`, which are two halves of a batch and a Gaussian refresh
vector, are independent of the past, and the next state is `GrowRuns.move`. `AveragesRun` is the theorem for such runs:
part (i) for the stationary start and part (ii) for every start `z₀`. `algo2` proves it for scores `s y + ξ i y` with bounded
smooth errors `ξ i`. `run_exists` says that there is a run from every start law. `TavgCor` has the examples.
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

variable (ν κ γ s ξ) in
/-- **The theorem for runs of the algorithm.** The target is `pr`, the score of the data point `i` is `s y + ξ i y`, and test
functions and solutions have derivatives that grow more slowly than `exp (θ |z|²)` for every `θ > 0`. -/
def AveragesRun (pr : Measure E) : Prop :=
  ∃ h₂, 0 < h₂ ∧ (∀ h, 0 < h → h ≤ h₂ → One {0} (Pk s (nB ξ) ν (KB κ fun _ => ξ) γ h)) ∧
    ∀ f : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) →
      (∃ φ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧ (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) ∧
        ∫ z, φ z ∂pr.prod (stdGaussian E) = 0) ∧
      ∀ φ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ → (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) →
        ∃ b, b = -∫ z, T0 s γ φ z ∂pr.prod (stdGaussian E) -
            ∫ z, noiseTerm s (nB ξ) (SB ξ) ν φ z ∂pr.prod (stdGaussian E) ∧
          Order2 {0} pr (Pk s (nB ξ) ν (KB κ fun _ => ξ) γ) h₂ f b ∧
          (∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
            (ℱ : Filtration ℕ m0) (μ : Measure (E × E)) (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
            IsProbabilityMeasure μ → Stat {0} (Pk s (nB ξ) ν (KB κ fun _ => ξ) γ h) μ →
            Run Q ℱ (fun i y => s y + ξ i y) ν h γ κ μ u z → ∀ k : ℕ, 0 < k →
            MemLp (fun o => (∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) 2 Q ∧
            √(∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
              √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (k * h)) +
                2 / (k * h) * √(∫ z, φ z ^ 2 ∂pr.prod (stdGaussian E)) + h ^ 2 * |b| +
                C * (h / √(k * h) + h / (k * h) + h ^ 3)) ∧
          ∀ θ, 0 < θ → ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
            [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (z₀ : E × E) (u : ℕ → Ω → ((J → ι) × (J → ι)) × E)
            (z : ℕ → Ω → E × E),
            Run Q ℱ (fun i y => s y + ξ i y) ν h γ κ (dirac z₀) u z → ∀ k : ℕ, 0 < k →
            MemLp (fun o => (∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) 2 Q ∧
            √(∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
              √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (k * h)) + h ^ 2 * |b| +
                C * exp (θ * ‖z₀‖ ^ 2) * (1 / (k * h) + h / √(k * h) + h ^ 3)

omit [DecidableEq J] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] in
/-- Measurability of one step from the conditions on the batch. -/
theorem msr {β : Type*} [Fintype β] [MeasurableSpace β] {Γ : Set E} {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β}
    {Kh : ℝ → β → E → E →L[ℝ] E} {M : ℕ → ℝ} {h₀ R h : ℝ} (B : BatchP Γ n Sh ν Kh M h₀ R) (hs : Continuous s) (h0 : 0 < h)
    (h1 : h ≤ h₀) : Msr s n (Kh h) := by
  refine ⟨hs.measurable, fun b => (B.sn b).continuous.measurable, fun b => ?_⟩
  have c : Continuous (Kh h b) := by
    have l : LipschitzWith (Real.toNNReal (R * h)) (Kh h b) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg B.R0 h0.le)]
      exact B.lipK h h0 h1 b x y
    exact l.continuous
  exact ((c.comp continuous_fst).clm_apply continuous_snd).measurable

/-- From the kernel to the runs. -/
theorem to_runs {pr : Measure E} {M : ℕ → ℝ} {h₀ R : ℝ} (hN : 2 ≤ Fintype.card J) (hs : Continuous s)
    (B : BatchP ({0} : Set E) (nB (J := J) ξ) (SB ξ) ν (KB κ fun _ => ξ) M h₀ R)
    (A : Averages.{w} (fun z : E × E => ‖z‖ ^ 2) {0} pr s (nB (J := J) ξ) (SB ξ) ν (KB κ fun _ => ξ) γ) :
    AveragesRun.{w} (J := J) ν κ γ s ξ pr := by
  obtain ⟨h₂, h20, O, A⟩ := A
  refine ⟨min h₂ h₀, lt_min h20 B.h0, fun h k0 k1 => O h k0 (k1.trans (min_le_left _ _)), fun f hf =>
    ⟨(A f hf).1, fun φ t e => ?_⟩⟩
  obtain ⟨b, hb, O2, ⟨C, C0, H⟩, D⟩ := (A f hf).2 φ t e
  have ms : ∀ h, 0 < h → h ≤ min h₂ h₀ → Msr s (nB (J := J) ξ) (KB κ (fun _ => ξ) h) := fun h k0 k1 =>
    msr B hs k0 (k1.trans (min_le_right _ _))
  refine ⟨b, hb, O2.mono (min_le_left _ _), ⟨C, C0, fun h k0 k1 {Ω m0} Q _ ℱ μ u z hμ sμ hR k hk => ?_⟩, fun θ θ0 => ?_⟩
  · exact H h k0 (k1.trans (min_le_left _ _)) Q ℱ z μ hμ sμ (hR.chain hN (ms h k0 k1)) k hk
  · obtain ⟨C, C0, H⟩ := D θ θ0
    refine ⟨C, C0, fun h k0 k1 {Ω m0} Q _ ℱ z₀ u z hR k hk => ?_⟩
    refine H h k0 (k1.trans (min_le_left _ _)) Q ℱ z (dirac z₀) (hR.chain hN (ms h k0 k1)) (exp (θ * ‖z₀‖ ^ 2))
      (one_le_exp (by positivity)) (le_of_eq ?_) k hk
    rw [lintegral_dirac' _ (by fun_prop)]

/-- **The error of averages of the algorithm on the whole space.** The hypotheses are those of `NfxBias.algo2`. -/
theorem algo2 {w : ι → ℝ} {U : E → ℝ} {S : ℕ → ℝ} {α ζ : ℝ} (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w i • ξ i x = 0)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) : AveragesRun.{w} (J := J) ν κ γ s ξ (volume.tilted fun x => -U x) := by
  obtain ⟨M, h₀, R, B⟩ := batch_ok (Γ := ({0} : Set E)) (S := fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a)
      (v := fun a x => av (fun i => ξ i x) a)
    (fun x => half_batch (h := 1) w0 w1 (m0 x) hN) κ0 (fun a => bd_av hξ a) (fun a => bd_Rb hξ a)
    (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
        (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hν
  exact to_runs hN hs.smooth.continuous B (space.{w} hγ hU gr hs α0 inw B)

end RTS.TavgAlgo
