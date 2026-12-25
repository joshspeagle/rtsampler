import RTS.LargeData.Window.AlgorithmToReferenceLaw
import RTS.LargeData.Window.StepRuleManyData
import RTS.LargeData.ReferencePath.AlgorithmLargeData

/-!
# The algorithm samples a stationary law close to the posterior (paper: `thm:large-data`, part (ii))

Between `C log (1 / ε) N` and `T N` steps the state of the algorithm is close to a draw from the stationary law of the reference chain. The mean of this law is the mode, and its covariance is between two multiples of `(N H)⁻¹`.

* `rate`: the theorem with the dependence on the accuracy `ε`. It needs `N ≥ M / ε ^ 5` data.
* `window`: the same for a given accuracy, with the numbers `T₀` and `N₀`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigWin

open BigDefs BigWinOf BigWinRef BigWinRate BigDataBall
open ChainStep (mid)
open BatchVar (pr)
open CutSharp (pp)

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A smaller accuracy and a smaller time are the stronger conclusion. -/
theorem Win.mono {J : Type*} [Fintype J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)] {g : ι → E → E} {m q₀ : E} {H : E →L[ℝ] E}
    {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {h γ a' a δ ε T₁ T₀ T : ℝ} {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (W : Win g m H q₀ ν h γ μ a' a δ T₁ T) (hε : δ ≤ ε) (hT : T₁ ≤ T₀) : Win g m H q₀ ν h γ μ a' a ε T₀ T := by
  obtain ⟨μs, f2, inv, uni, mean, cov, cpl⟩ := W
  refine ⟨μs, f2, inv, uni, mean, cov, fun k k0 k1 => ?_⟩
  obtain ⟨Q, hQ, far⟩ := cpl k ((mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _)).trans k0) k1
  have : IsProbabilityMeasure μs := f2.1
  have pQ : IsProbabilityMeasure Q := ⟨by
    have := congrArg (fun m => m Set.univ) hQ.2
    simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using this⟩
  exact ⟨Q, hQ, ((measureReal_mono fun o ho => hε.trans ho).trans far).trans hε⟩

variable {J : Type w} [Fintype J] [DecidableEq J]

/-- **A run of Algorithm 2 on a large data set is close to a stationary law.** The batch size `2 |J|` is fixed. The step is between `β₀ / N` and `β₁ / N`, and the friction between `γ₀` and `γ₁`. The start has bounded fourth
moments in the units of the posterior. There are constants `a₁` and `C`, and `M` for every horizon `T`, that do not depend on the data set. For every accuracy `ε ≤ 1/2`, every data set with `N ≥ M / ε ^ 5` data and
`C log (1 / ε) N ≤ k ≤ T N` the position after `k` steps has a coupling with the stationary law of the reference chain in which the distance is less than `ε N ^ (-1/2)`, except with probability `ε`. The mean of the stationary law
is the mode `m`. Its covariance is between `0.514` and `a₁` times `(N H)⁻¹`. If the step satisfies the rule of `thm:step-rule`, the numbers are `0.841` and `1.146`, and if it satisfies the rule with both thresholds multiplied by
`4/3`, they are `0.716` and `1.267`. -/
theorem rate (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) : ∃ a₁ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], M / ε ^ 5 ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → γ₀ ≤ γ → γ ≤ γ₁ → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ →
      Win g m H q₀ ν h γ μ 0.514 a₁ ε (C * log (1 / ε)) T ∧
      (HalvesRule.Rule J (unif ι) (fun i => err g i q₀) γ h → Win g m H q₀ ν h γ μ 0.841 1.146 ε (C * log (1 / ε)) T) ∧
      (WarmRule.Relax (pr (unif ι)) (HalvesRule.both (J := J) fun i => err g i q₀) (HalvesRule.top fun i => err g i q₀) (1 / 4) γ h →
        Win g m H q₀ ν h γ μ 0.716 1.267 ε (C * log (1 / ε)) T) := by
  by_cases hc : 1 ≤ κ ∧ 0 < l ∧ 0 < ς ∧ 0 < r ∧ β₀ ≤ β₁ ∧ γ₀ ≤ γ₁
  swap
  · refine ⟨0, 1, one_pos, fun T => ⟨1, one_pos, fun ε _ _ => ?_⟩⟩
    intro ι _ _ _ _ g m H D q₀ _ ν _ _ h γ h1 h2 g1 g2
    exact absurd ⟨D.κ1, D.l0, D.ς0, D.r0, h1.trans h2, g1.trans g2⟩ hc
  obtain ⟨κ1, l0, ς0, r0, β01, γ01⟩ := hc
  obtain ⟨a₁, C, C0, N₁, N1, main⟩ := ref_rate.{u, v} (E := E) (C₀ := C₀) hN κ1 l0 ς0 r0 β0 β01 γ0 γ01
  refine ⟨a₁, 2 * C, by positivity, fun T => ?_⟩
  obtain ⟨M, N₂, M0, -, near⟩ := BigAlgo.path.{u} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (T := T) (C₀ := C₀) hN β0
  refine ⟨32 * M + N₁ + N₂, by positivity, fun ε ε0 ε1 => ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν h γ h1 h2 g1 g2 μ _ mom
  have ε5 : 0 < ε ^ 5 := by positivity
  rw [div_le_iff₀ ε5] at hn
  have hn' : 32 * M + N₁ + N₂ ≤ Fintype.card ι := hn.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ ε0.le (by linarith)))
  have n1 : N₁ ≤ Fintype.card ι := by
    have : (N₁ : ℝ) ≤ Fintype.card ι := by linarith [Nat.cast_nonneg (α := ℝ) N₂]
    exact_mod_cast this
  have n2 : N₂ ≤ Fintype.card ι := by
    have : (N₂ : ℝ) ≤ Fintype.card ι := by linarith [Nat.cast_nonneg (α := ℝ) N₁]
    exact_mod_cast this
  have card0 : 0 < Fintype.card ι := N1.trans_le n1
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card0
  have h0 : 0 < h := (mul_pos_iff_of_pos_left N0).mp (β0.trans_le h1)
  have γp : 0 < γ := γ0.trans_le g1
  obtain ⟨cur, μs, f2, inv, uni, mean, cov, cpl⟩ := main n1 D q₀ hq ν hν h γ h1 h2 g1 g2 μ mom
  have cl : ∀ k : ℕ, k ≤ T * Fintype.card ι → (paths μ ν).real {o | ε / 2 ≤ √(Fintype.card ι) *
      ‖(GrowRuns.run (alg g h γ) o.1 o.2 k).1 - (GrowRuns.run (ref g H m q₀ h γ) o.1 o.2 k).1‖} ≤ ε / 2 := fun k hk => by
    refine (measureReal_mono fun o ho => ?_).trans ((near n2 D q₀ hq ν hν h γ h1 h2 γp g2 μ mom (ε / 2) (by positivity) (by linarith)).1.trans ?_)
    · exact ⟨k, hk, ho⟩
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) N₁, Nat.cast_nonneg (α := ℝ) N₂]
  have cp : ∀ k : ℕ, 2 * C * log (1 / ε) * Fintype.card ι ≤ k → ∃ Q ∈ RateTransport.Cpl μs ((GsrMain.Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ^ k : Kernel _ _) ∘ₘ μ),
      Q.real {o | ε / 2 ≤ √(Fintype.card ι) * ‖o.1.1 - o.2.1‖} ≤ ε / 2 := fun k hk => by
    refine cpl (ε / 2) (by positivity) (by linarith) k (le_trans ?_ hk)
    have a : log (1 / (ε / 2)) ≤ 2 * log (1 / ε) := by
      have b : log 2 ≤ log (1 / ε) := log_le_log (by norm_num) (by rw [le_div_iff₀ ε0]; linarith)
      have e : 1 / (ε / 2) = 2 * (1 / ε) := by field_simp
      rw [e, log_mul (by norm_num) (by positivity)]; linarith
    calc C * log (1 / (ε / 2)) * Fintype.card ι ≤ C * (2 * log (1 / ε)) * Fintype.card ι := by gcongr
      _ = _ := by ring
  have w0 := unif_nonneg (ι := ι)
  have w1 := unif_sum (ι := ι) card0
  have hξ := err_mean card0 g q₀
  have sH := BigWinNoise.symm_N D (Fintype.card ι)
  have pH := BigWinNoise.pos_N D N0
  refine ⟨win_of hN D card0 f2 inv uni mean cov cp cl, fun rule => win_of hN D card0 f2 inv uni mean ?_ cp cl, fun rel => win_of hN D card0 f2 inv uni mean ?_ cp cl⟩
  · exact cov_scale N0 (rule_bounds hN hν w0 w1 hξ sH pH γp h0 cur rule f2 inv)
  · obtain ⟨I, HI, b⟩ := relax_bounds hN hν w0 w1 hξ sH pH γp h0 (g := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (fun x => (cur x).trans (by gcongr; norm_num)) rel f2 inv
    refine cov_scale N0 ⟨I, HI, fun y => ?_⟩
    have p : 0 ≤ ⟪y, I y⟫ := by
      rcases eq_or_ne (I y) 0 with h | h
      · rw [h, inner_zero_right]
      · have := (pH _ h).le; rwa [HI] at this
    exact ⟨(mul_le_mul_of_nonneg_right WarmBounds.num_half.1 p).trans (b y).1, (b y).2.trans (mul_le_mul_of_nonneg_right WarmBounds.num_half.2 p)⟩

/-- **The same for a given accuracy `ε`.** The numbers `T₀` and `N₀` do not depend on the data set, `T₀` depends on `ε`, and `N₀` on `ε` and on the horizon `T`. For `N ≥ N₀` data the conclusion holds for `T₀ N ≤ k ≤ T N`. -/
theorem window (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) : ∃ a₁ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ N₀ : ℕ,
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → γ₀ ≤ γ → γ ≤ γ₁ → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ →
      Win g m H q₀ ν h γ μ 0.514 a₁ ε T₀ T ∧ (HalvesRule.Rule J (unif ι) (fun i => err g i q₀) γ h → Win g m H q₀ ν h γ μ 0.841 1.146 ε T₀ T) ∧
      (WarmRule.Relax (pr (unif ι)) (HalvesRule.both (J := J) fun i => err g i q₀) (HalvesRule.top fun i => err g i q₀) (1 / 4) γ h →
        Win g m H q₀ ν h γ μ 0.716 1.267 ε T₀ T) := by
  obtain ⟨a₁, C, C0, k⟩ := rate.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₀) hN β0 γ0
  refine ⟨a₁, fun ε ε0 => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min ε (1 / 2) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : δ ≤ 1 / 2 := by rw [hδ]; exact min_le_right _ _
  have δε : δ ≤ ε := by rw [hδ]; exact min_le_left _ _
  have l0 : 0 < log (1 / δ) := log_pos (by rw [lt_div_iff₀ δ0]; linarith)
  refine ⟨C * log (1 / δ), by positivity, fun T => ?_⟩
  obtain ⟨M, -, k⟩ := k T
  refine ⟨⌈M / δ ^ 5⌉₊, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν h γ h1 h2 g1 g2 μ _ mom
  obtain ⟨a, b, c⟩ := k δ δ0 δ1 ((Nat.le_ceil _).trans (by exact_mod_cast hn)) D q₀ hq ν hν h γ h1 h2 g1 g2 μ mom
  exact ⟨a.mono δε le_rfl, fun x => (b x).mono δε le_rfl, fun x => (c x).mono δε le_rfl⟩

end RTS.BigWin
