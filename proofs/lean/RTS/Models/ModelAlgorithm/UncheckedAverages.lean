import RTS.Models.ModelAlgorithm.ModelsTheorem

/-!
# Averages of the algorithm without a check (paper: `thm:models`)

The statements of this module are about Algorithm 2 itself, on every model and without a check. `plain` says that the average over `n`
steps is equal, outside an event whose probability is below every power of the step `h`, to a random variable with the error bound of
`thm:averages`. This random variable is the average along the run with a check that uses the same random numbers. `tail` bounds the
probability of an error larger than `δ`, and `consistent` is the limit `h → 0`, `n h → ∞` with `n` at most a power of `1 / h`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunCor

open MdlDefs StepExpansion StepBias ChainGenerator ChainPoisson BatchVar CutSharp ExplGrad GrowRuns MdlRunSame MdlRunBatch MdlRunMain MdlRunAve MdlRun
open ReversibleChain (Chain)
open CostSequential (past past_mono past_le next)

/-- The law of the random numbers of a run: independent draws from `ρ`. -/
local notation "draws" => CostSequential.draws

section chains

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]

/-- The σ-algebras of the first draws. -/
def drawn (W : Type*) [MeasurableSpace W] : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → W)) :=
  ⟨past W, fun _ _ => past_mono, past_le⟩

/-- **A run with independent draws is a Markov chain**, and its kernel is the law of one step. -/
theorem run_chain {F : Z → W → Z} (mF : Measurable fun q : Z × W => F q.1 q.2) {k : Kernel Z Z} (hk : ∀ z, k z = ρ.map (F z))
    (z : Z) : Chain (draws ρ) (drawn W) k (dirac z) fun n u => run F z u n where
  adapted n := run_meas mF z n
  start := by
    change (draws ρ).map (fun _ => z) = dirac z
    rw [Measure.map_const, measure_univ, one_smul]
  next n A hA G hG := by
    have mz : ∀ y, Measurable (F y) := fun y => mF.comp measurable_prodMk_left
    have hG' : MeasurableSet G := past_le n _ hG
    have mr : Measurable fun u => run F z u (n + 1) := (run_meas mF z (n + 1)).mono (past_le _) le_rfl
    have i1 : Measurable[past W n] (G.indicator (1 : (ℕ → W) → ℝ≥0∞)) :=
      Measurable.indicator (show Measurable[past W n] fun _ => (1 : ℝ≥0∞) from measurable_const) hG
    have mX : Measurable[past W n] fun u => (G.indicator (1 : (ℕ → W) → ℝ≥0∞) u, run F z u n) := i1.prodMk (run_meas mF z n)
    have mf : Measurable fun q : (ℝ≥0∞ × Z) × W => q.1.1 * A.indicator (1 : Z → ℝ≥0∞) (F q.1.2 q.2) :=
      measurable_fst.fst.mul ((measurable_one.indicator hA).comp (mF.comp (measurable_fst.snd.prodMk measurable_snd)))
    have e := next (ν := ρ) mX mf
    simp only at e
    calc (draws ρ) (G ∩ (fun u => run F z u (n + 1)) ⁻¹' A)
        = ∫⁻ u, G.indicator 1 u * A.indicator 1 (F (run F z u n) (u n)) ∂draws ρ := by
          rw [← lintegral_indicator_one (hG'.inter (mr hA))]
          refine lintegral_congr fun u => ?_
          have r1 : run F z u (n + 1) = F (run F z u n) (u n) := rfl
          by_cases a : u ∈ G <;> by_cases b : F (run F z u n) (u n) ∈ A <;> simp [a, b, r1]
      _ = _ := e
      _ = _ := by
          rw [← lintegral_indicator hG']
          refine lintegral_congr fun u => ?_
          have i : ∫⁻ w, A.indicator (1 : Z → ℝ≥0∞) (F (run F z u n) w) ∂ρ = k (run F z u n) A := by
            rw [hk, Measure.map_apply (mz _) hA, ← lintegral_indicator_one (mz _ hA)]; rfl
          have mm : Measurable fun w => A.indicator (1 : Z → ℝ≥0∞) (F (run F z u n) w) := (measurable_one.indicator hA).comp (mz _)
          rw [lintegral_const_mul _ mm, i]
          by_cases h : u ∈ G <;> simp [h]

end chains

universe u₁ u₂ u₃

variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type u₂} [Fintype J] [DecidableEq J] {ι : Type u₃} [Fintype ι] [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {L M : E → ℝ} {F : E → E} {w : ι → ℝ} {g : ι → E → E} {κ γ : ℝ} {l : ℝ → ℝ} {f : E → ℝ} {φ : E × E → ℝ}

/-- The average of `f` over the steps `1, …, n` of a run of the algorithm from the state `z` with the random numbers `u`. -/
noncomputable def avg (h γ κ : ℝ) (g : ι → E → E) (f : E → ℝ) (z : E × E) (n : ℕ) (u : ℕ → ((J → ι) × (J → ι)) × E) : ℝ :=
  (∑ i ∈ range n, f (run (move h γ κ g) z u (i + 1)).1) / n

/-- The bound for the error: the statistical error of a run of the length `T = n h`, the bias, and terms of higher order. -/
noncomputable def err (L : E → ℝ) (w : ι → ℝ) (g : ι → E → E) (ν : Measure ((J → ι) × (J → ι))) (γ : ℝ) (φ : E × E → ℝ) (C h : ℝ)
    (n : ℕ) : ℝ :=
  √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -L x).prod (stdGaussian E)) / (n * h)) + h ^ 2 * |coeff L w g ν γ φ| +
    C * (1 / (n * h) + h / √(n * h) + h ^ 3)

/-- **Averages of the algorithm.** The algorithm runs on any model, without a check, from any state `z`. Let `f` be a function of the
position with slow derivatives and `φ` a solution of its Poisson equation. For every power `q` and every `θ > 0` there is `C` such
that for all steps `h ≤ h₁` and all `n ≥ 1` the average of `f` over `n` steps is equal to a random variable `Y` outside an event of
probability at most `C n h^q e^{θ N(z)}`, where `N = L(x) + |v|²`, and the root mean square of `Y - E f` is at most
`(2 γ E|∇_v φ|² / (n h))^(1/2) + h² |b| + C e^{θ N(z)} (1 / (n h) + h / (n h)^(1/2) + h³)`. -/
theorem plain (P : Split L F w g) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (γ0 : 0 < γ) (κ0 : 0 < κ) :
    ∃ h₁, 0 < h₁ ∧ ∀ (f : E → ℝ) (φ : E × E → ℝ), Test (Nm L) {0} (fun z : E × E => f z.1) → Test (Nm L) {0} φ →
      (∀ z, gen (ms w g) γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -L x) → ∀ (q : ℕ) (θ : ℝ), 0 < θ →
      ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ (z : E × E) (n : ℕ), 0 < n → ∃ Y : (ℕ → ((J → ι) × (J → ι)) × E) → ℝ,
        (draws (ν.prod (stdGaussian E))).real {u | avg h γ κ g f z n u ≠ Y u} ≤ C * n * h ^ q * exp (θ * Nm L z) ∧
        MemLp (fun u => Y u - ∫ x, f x ∂volume.tilted fun x => -L x) 2 (draws (ν.prod (stdGaussian E))) ∧
        √(∫ u, (Y u - ∫ x, f x ∂volume.tilted fun x => -L x) ^ 2 ∂draws (ν.prod (stdGaussian E))) ≤
          err L w g ν γ φ (C * exp (θ * Nm L z)) h n := by
  have H : ∃ l : ℝ → ℝ, Tendsto (fun h => l h / log (1 / h)) (𝓝[>] 0) atTop ∧
      ∀ z₀ : E × E, Works.{max u₁ u₂ u₃} L L w g ν γ κ l z₀ := models_level P hN hν γ0 κ0
  obtain ⟨l, -, H⟩ := H
  obtain ⟨h₁, k, h0, hk, -, -, H1, H2⟩ := H 0
  have N0 := MdlCutLaw.Nm_nonneg P.model.one
  refine ⟨h₁, h0, fun f φ hf t e q θ θ0 => ?_⟩
  obtain ⟨C₁, c1, B1⟩ := ((H1 f hf).2 φ t e).2.2 θ θ0
  obtain ⟨C₂, c2, B2⟩ := H2 q θ θ0
  refine ⟨C₁ + C₂, by positivity, fun h p1 p2 z n n0 => ?_⟩
  have X := run_chain (ρ := ν.prod (stdGaussian E)) (checked_meas P P.model.smooth.continuous hN l 0 h γ κ) (hk h) z
  have E1 : 1 ≤ exp (θ * Nm L z) := one_le_exp (mul_nonneg θ0.le (N0 z))
  obtain ⟨a1, a2⟩ := B1 h p1 p2 _ _ _ _ X (exp (θ * Nm L z)) E1 (by rw [lintegral_dirac]) n n0
  refine ⟨fun u => (∑ i ∈ range n, f (run (checked L l 0 h γ κ g) z u (i + 1)).1) / n, ?_, a1, a2.trans ?_⟩
  · have sb : {u : ℕ → ((J → ι) × (J → ι)) × E | avg h γ κ g f z n u ≠
        (∑ i ∈ range n, f (run (checked L l 0 h γ κ g) z u (i + 1)).1) / n} ⊆
        {u | ∃ k ≤ n, run (move h γ κ g) z u k ≠ run (checked L l 0 h γ κ g) z u k} := fun u hu => by
      by_contra hc
      refine hu ?_
      have hc' : ∀ k ≤ n, run (move h γ κ g) z u k = run (checked L l 0 h γ κ g) z u k := fun k hk => by
        by_contra h'; exact hc ⟨k, hk, h'⟩
      unfold avg
      congr 1
      exact sum_congr rfl fun i hi => by rw [hc' (i + 1) (mem_range.mp hi)]
    refine (measureReal_mono sb).trans ((B2 h p1 p2 z n).trans ?_)
    gcongr; linarith
  · unfold err
    gcongr
    linarith

/-- **The probability of a large error** of an average along a run of the algorithm, on any model and without a check. -/
theorem tail (P : Split L F w g) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (γ0 : 0 < γ) (κ0 : 0 < κ) :
    ∃ h₁, 0 < h₁ ∧ ∀ (f : E → ℝ) (φ : E × E → ℝ), Test (Nm L) {0} (fun z : E × E => f z.1) → Test (Nm L) {0} φ →
      (∀ z, gen (ms w g) γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -L x) → ∀ (q : ℕ) (θ : ℝ), 0 < θ →
      ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ (z : E × E) (n : ℕ), 0 < n → ∀ δ, 0 < δ →
        (draws (ν.prod (stdGaussian E))).real {u | δ ≤ |avg h γ κ g f z n u - ∫ x, f x ∂volume.tilted fun x => -L x|} ≤
          C * n * h ^ q * exp (θ * Nm L z) + (err L w g ν γ φ (C * exp (θ * Nm L z)) h n / δ) ^ 2 := by
  obtain ⟨h₁, h0, H⟩ := plain P hN hν γ0 κ0
  refine ⟨h₁, h0, fun f φ hf t e q θ θ0 => ?_⟩
  obtain ⟨C, C0, B⟩ := H f φ hf t e q θ θ0
  refine ⟨C, C0, fun h p1 p2 z n n0 δ δ0 => ?_⟩
  obtain ⟨Y, b1, b2, b3⟩ := B h p1 p2 z n n0
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, f x ∂volume.tilted fun x => -L x := ⟨_, rfl⟩
  rw [← hm] at b2 b3 ⊢
  have sb : {u | δ ≤ |avg h γ κ g f z n u - m|} ⊆ {u | avg h γ κ g f z n u ≠ Y u} ∪ {u | δ ^ 2 ≤ (Y u - m) ^ 2} := fun u hu => by
    by_cases a : avg h γ κ g f z n u = Y u
    · refine Or.inr ?_
      have hu' : δ ≤ |Y u - m| := a ▸ hu
      change δ ^ 2 ≤ (Y u - m) ^ 2
      rw [← sq_abs (Y u - m)]; gcongr
    · exact Or.inl a
  have ch : (draws (ν.prod (stdGaussian E))).real {u | δ ^ 2 ≤ (Y u - m) ^ 2} ≤
      (err L w g ν γ φ (C * exp (θ * Nm L z)) h n / δ) ^ 2 := by
    have c1 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun u => sq_nonneg (Y u - m)) b2.integrable_sq (δ ^ 2)
    have c2 : ∫ u, (Y u - m) ^ 2 ∂draws (ν.prod (stdGaussian E)) ≤ err L w g ν γ φ (C * exp (θ * Nm L z)) h n ^ 2 := by
      rw [← sq_sqrt (integral_nonneg fun u => sq_nonneg (Y u - m))]
      exact pow_le_pow_left₀ (sqrt_nonneg _) b3 2
    rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
    exact c1.trans c2
  exact (measureReal_mono sb).trans ((measureReal_union_le _ _).trans (add_le_add b1 ch))

/-- The bound for the error tends to zero if the step tends to zero and the length of the run to infinity. -/
theorem err_tendsto (C : ℝ) {h : ℕ → ℝ} {n : ℕ → ℕ} (h1 : Tendsto h atTop (𝓝 0)) (hT : Tendsto (fun j => n j * h j) atTop atTop) :
    Tendsto (fun j => err L w g ν γ φ C (h j) (n j)) atTop (𝓝 0) := by
  have a1 := (continuous_sqrt.tendsto 0).comp
    (hT.const_div_atTop (2 * γ * ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -L x).prod (stdGaussian E)))
  have a2 := (h1.pow 2).mul_const |coeff L w g ν γ φ|
  have a3 := hT.const_div_atTop 1
  have a4 := h1.mul (tendsto_sqrt_atTop.comp hT).inv_tendsto_atTop
  have a5 := h1.pow 3
  have := (a1.add a2).add (((a3.add a4).add a5).const_mul C)
  simp only [sqrt_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, mul_zero] at this
  exact this

/-- **Consistency.** The step `h` tends to zero, the length `n h` of the runs tends to infinity, and `n` is at most a power of `1 / h`.
Then the averages of the algorithm converge to `E f` in probability, on any model, from any state and without a check. -/
theorem consistent (P : Split L F w g) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (hf : Test (Nm L) {0} fun z : E × E => f z.1) (z : E × E) {h : ℕ → ℝ} {n : ℕ → ℕ} (h0 : ∀ j, 0 < h j)
    (h1 : Tendsto h atTop (𝓝 0)) (hT : Tendsto (fun j => n j * h j) atTop atTop) {q : ℕ} (hq : ∀ j, n j * h j ^ q ≤ 1) {δ : ℝ}
    (δ0 : 0 < δ) : Tendsto (fun j => (draws (ν.prod (stdGaussian E))).real
      {u | δ ≤ |avg (h j) γ κ g f z (n j) u - ∫ x, f x ∂volume.tilted fun x => -L x|}) atTop (𝓝 0) := by
  obtain ⟨φ, t, e, -⟩ := solve_zero P.model P.mean P.cm (MdlCutAll.solvable P.model P.mean γ0) hf
  obtain ⟨h₁, p, H⟩ := tail P hN hν γ0 κ0
  obtain ⟨C, C0, B⟩ := H f φ hf t e (q + 1) 1 one_pos
  have lim : Tendsto (fun j => C * exp (1 * Nm L z) * h j + (err L w g ν γ φ (C * exp (1 * Nm L z)) (h j) (n j) / δ) ^ 2)
      atTop (𝓝 0) := by
    have := (h1.const_mul (C * exp (1 * Nm L z))).add
      (((err_tendsto (L := L) (w := w) (g := g) (ν := ν) (γ := γ) (φ := φ) (C * exp (1 * Nm L z)) h1 hT).div_const δ).pow 2)
    simpa using this
  refine squeeze_zero' (.of_forall fun j => measureReal_nonneg) ?_ lim
  filter_upwards [h1.eventually_le_const p, hT.eventually_gt_atTop 0] with j j1 j2
  have nj : 0 < n j := by
    rcases Nat.eq_zero_or_pos (n j) with a | a
    · rw [a] at j2; simp at j2
    · exact a
  refine (B (h j) (h0 j) j1 z (n j) nj δ δ0).trans (add_le_add ?_ le_rfl)
  calc C * n j * h j ^ (q + 1) * exp (1 * Nm L z) = C * exp (1 * Nm L z) * h j * (n j * h j ^ q) := by ring
    _ ≤ C * exp (1 * Nm L z) * h j * 1 := by
        have := h0 j
        gcongr; exact hq j
    _ = _ := mul_one _

end RTS.MdlRunCor
