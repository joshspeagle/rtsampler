import RTS.LargeData.LongRuns.SafeguardTheorem

/-!
# Long runs of the algorithm (paper: `prop:long-runs`)

Part (ii) of `thm:large-data` is about a number of steps of at most a multiple of `N`. Here it goes up to `N ^ (q + 1)`, for every number `q`. The reason is that a run of this length does
not use a safeguard with a fixed radius, except with a small probability. So the theorem `BigLongEver.always` about the algorithm with the safeguard applies.

* `win_of`: the conclusion for the algorithm itself, from the one for the algorithm with the safeguard;
* `agree`: the runs with and without the safeguard are the same for `k ≤ N ^ (q + 1)` steps, except with a small probability;
* `window`: the theorem.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLong

open BigDefs GrowRuns BigDataCmp BigWin BigLongRun BigLongGuard BigLongRestart BigLongPos BigLongAll BigWinGlue
open RateTransport (Cpl)
open ChainStep (mid)
open BatchVar (pr)
open CutSharp (pp)
open RefreshExpansion (ca cs)
open RateAlgo (nb Kb)
open CostSequential (draws)

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type w} [Fintype J]

/-- **The algorithm without the safeguard.** Its run of `k ≤ T N` steps is the run with the safeguard, except with probability `ε₂`. So the state is as close to the stationary law of the
reference chain as the one of the algorithm with the safeguard, with `ε₁ + ε₂` in place of `ε₁`. -/
theorem win_of {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] {g : ι → E → E} {m q₀ : E} {H : E →L[ℝ] E} {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
    {h γ r' C₀ a' a ε₁ ε₂ ε T₁ T₀ T : ℝ} (mF : Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => alg g h γ q.1 q.2) (W : Ever g m H q₀ ν h γ r' C₀ a' a ε₁ T₁) {μ : Measure (E × E)}
    [IsProbabilityMeasure μ] (hμ : ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀) (hT : T₁ ≤ T₀) (ε20 : 0 ≤ ε₂) (hε : ε₂ + ε₁ ≤ ε)
    (far : ∀ k : ℕ, k ≤ T * Fintype.card ι → (paths μ ν).real {o | run (alg g h γ) o.1 o.2 k ≠ run (safe g h γ q₀ r') o.1 o.2 k} ≤ ε₂) : Win g m H q₀ ν h γ μ a' a ε T₀ T := by
  obtain ⟨μs, μ₁, f2, inv, uni, mean, cov, cl, -⟩ := W
  refine ⟨μs, f2, inv, uni, mean, cov, fun k k0 k1 => ?_⟩
  have mG : Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => safe g h γ q₀ r' q.1 q.2 := gd_meas (ball_meas h q₀ r') mF
  have p : IsProbabilityMeasure μs := f2.1
  obtain ⟨Q₂, hQ₂, b₂⟩ := (cl μ).1 hμ k (le_trans (by gcongr) k0)
  have pQ : IsProbabilityMeasure Q₂ := by
    have : IsProbabilityMeasure (Q₂.map Prod.snd) := by rw [hQ₂.2]; exact p
    exact (isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mp this
  have mU : MeasurableSet {o : (E × E) × (E × E) | ε ≤ √(Fintype.card ι) * ‖o.1.1 - o.2.1‖} :=
    measurableSet_le measurable_const (((measurable_fst.fst.sub measurable_snd.fst).norm).const_mul _)
  have mS : MeasurableSet {o : (E × E) × (E × E) | o.1 ≠ o.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have ε12 : ε₁ ≤ ε := by linarith
  have b₂' : Q₂.real {o | ε ≤ √(Fintype.card ι) * ‖o.1.1 - o.2.1‖} ≤ ε₁ := by
    refine le_trans (measureReal_mono ?_) b₂
    exact fun o ho => ε12.trans ho
  have mk : Measurable fun o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) => (run (alg g h γ) o.1 o.2 k, run (safe g h γ q₀ r') o.1 o.2 k) :=
    (GelRun.run_joint mF k).prodMk (GelRun.run_joint mG k)
  have b₁ : ((paths μ ν).map fun o => (run (alg g h γ) o.1 o.2 k, run (safe g h γ q₀ r') o.1 o.2 k)).real {o | o.1 ≠ o.2} ≤ ε₂ := by
    rw [map_measureReal_apply mk mS]; exact far k k1
  obtain ⟨Q, hQ, b⟩ := glue_far (runs_cpl (ρ := ν.prod (stdGaussian E)) mF mG μ k) hQ₂ mU mS mU (fun x y z hz => by
    by_cases c : x = y
    · right; rw [← c]; exact hz
    · left; exact c)
  exact ⟨Q, hQ, b.trans ((add_le_add b₁ b₂').trans hε)⟩

variable [DecidableEq J]

/-- **A run of at most `N ^ (q + 1)` steps does not use the safeguard**, except with probability `ε`. The batch size `2 |J|` is fixed. The step is between `β₀ / N` and `β₁ / N`, and the start
has bounded fourth moments in the units of the posterior. The radius `r' ≤ r₂` of the safeguard is fixed, and `r₂` depends on `q`, on the constants of the data set and on the dimension.
For `N ≥ N₀` data and `k ≤ N ^ (q + 1)` steps the runs with and without the safeguard, with the same batches and the same Gaussian vectors, have the same state after `k` steps, except with
probability `ε`. -/
theorem agree (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (q : ℕ) : ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ r', 0 < r' → r' ≤ r₂ → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → 0 < γ → γ ≤ γ₁ → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ →
    ∀ k : ℕ, (k : ℝ) ≤ (Fintype.card ι : ℝ) ^ (q + 1) → (paths μ ν).real {o | run (alg g h γ) o.1 o.2 k ≠ run (safe g h γ q₀ r') o.1 o.2 k} ≤ ε := by
  by_cases c : 1 ≤ κ ∧ 0 < l ∧ 0 < ς ∧ 0 < r ∧ β₀ ≤ β₁ ∧ 0 < γ₁ ∧ 0 ≤ C₀
  swap
  · refine ⟨1, one_pos, fun r' _ _ ε _ => ⟨1, one_pos, ?_⟩⟩
    intro ι _ _ _ _ g m H D q₀ hq ν _ _ h γ h0 h1 γ0 γ1
    exact absurd ⟨D.κ1, D.l0, D.ς0, D.r0, h0.trans h1, γ0.trans_le γ1, le_trans (by positivity) hq⟩ c
  obtain ⟨κ1, l0, ς0, r0, β01, γ10, C00⟩ := c
  obtain ⟨C, α, ρ, α0, ρ0, N₁, N10, main⟩ := cmp.{u} (E := E) (l := l) hN κ1 ς0 r0 β0 β01 γ10 C00
  have bl : 0 < β₀ * l := by positivity
  obtain ⟨r₄, a, A₀, r40, r41, a0, a1, A1, gu⟩ := BigLongSafe.guarded.{v, max u w} (E := E) (q + 1) (by omega) (C := C) α0 β0 bl
  refine ⟨min r₄ (ρ / 2), lt_min r40 (by positivity), fun r' r'0 r'r ε ε0 => ?_⟩
  have r'4 : r' ≤ r₄ := r'r.trans (min_le_left _ _)
  have r'ρ : 2 * r' ≤ ρ := by have := r'r.trans (min_le_right _ _); linarith
  have r'1 : r' ≤ 1 := r'4.trans r41
  -- the size of the start
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + C₀ + 4 * C₀ / ε := ⟨_, rfl⟩
  have R3 : 0 ≤ 4 * C₀ / ε := by positivity
  have R1 : 1 ≤ R := by rw [hR]; linarith
  obtain ⟨X, hX⟩ : ∃ X, X = A₀ * (1 + (1 + R) ^ (4 * (q + 1 + 1))) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have q1 : 0 ≤ (R + C₀) ^ 2 / r' ^ 4 := by positivity
  have q2 : 0 ≤ A₀ ^ 2 / r' ^ 4 := by positivity
  have q3 : 0 ≤ 2 * X / (r' ^ (2 * (q + 1 + 1)) * ε) := by positivity
  refine ⟨N₁ + ⌈(R + C₀) ^ 2 / r' ^ 4 + A₀ ^ 2 / r' ^ 4 + 2 * X / (r' ^ (2 * (q + 1 + 1)) * ε)⌉₊, by omega, ?_⟩
  intro ι _ _ _ hc g m H D q₀ hq ν _ hν h γ h0 h1 γ0 γ1 μ _ hμ k k1
  have hc1 : N₁ ≤ Fintype.card ι := le_trans (Nat.le_add_right _ _) hc
  obtain ⟨hqρ, Q⟩ := main hc1 D q₀ hq h γ h0 h1 γ0 γ1
  have card0 : 0 < Fintype.card ι := N10.trans_le hc1
  obtain ⟨N, hN'⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  have big : (R + C₀) ^ 2 / r' ^ 4 + A₀ ^ 2 / r' ^ 4 + 2 * X / (r' ^ (2 * (q + 1 + 1)) * ε) ≤ N := by
    rw [hN']; exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_left _ _).trans hc)
  have n0 : 0 < N := by rw [hN']; exact_mod_cast card0
  have big1 : (R + C₀) ^ 2 ≤ N * r' ^ 4 := by rw [← div_le_iff₀ (by positivity)]; linarith
  have big2 : A₀ ^ 2 ≤ N * r' ^ 4 := by rw [← div_le_iff₀ (by positivity)]; linarith
  have big3 : 2 * X ≤ N * (r' ^ (2 * (q + 1 + 1)) * ε) := by rw [← div_le_iff₀ (by positivity)]; linarith
  have big4 : N * r' ^ 4 ≤ N * r' ^ 2 := by
    gcongr N * ?_
    exact pow_le_pow_of_le_one r'0.le r'1 (by norm_num)
  have sn : 0 < √N := Real.sqrt_pos.mpr n0
  -- the unit of length
  obtain ⟨e, he⟩ : ∃ e, e = (√N)⁻¹ := ⟨_, rfl⟩
  rw [← hN', ← he] at Q
  have e2 : e ^ 2 = N⁻¹ := by rw [he, inv_pow, Real.sq_sqrt n0.le]
  have hq1 : ‖q₀ - m‖ ≤ C₀ * e := by rw [he, ← div_eq_mul_inv, le_div_iff₀ sn, mul_comm, hN']; exact hq
  have hq2 : ‖q₀ - m‖ ≤ r' := by
    refine hq1.trans ?_
    have k2 : C₀ ≤ √N * r' := by
      rw [← Real.sqrt_sq r'0.le, ← Real.sqrt_mul n0.le]
      refine Real.le_sqrt_of_sq_le ?_
      have : C₀ ^ 2 ≤ (R + C₀) ^ 2 := by gcongr; linarith
      linarith
    rw [he, ← div_eq_mul_inv, div_le_iff₀ sn]; linarith
  have hA : A₀ * e ≤ r' ^ 2 := by
    have k2 : A₀ ≤ √N * r' ^ 2 := by
      rw [← Real.sqrt_sq (sq_nonneg r'), ← Real.sqrt_mul n0.le]
      refine Real.le_sqrt_of_sq_le ?_
      rw [show (r' ^ 2) ^ 2 = r' ^ 4 by ring]; exact big2
    rw [he, ← div_eq_mul_inv, div_le_iff₀ sn]; linarith
  have L : Low (N • H) h e β₀ (β₀ * l) := by rw [← hN'] at h0; exact low_data D β0 n0 h0 e2
  have mF : Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => alg g h γ q.1 q.2 := BigWinOf.alg_meas hN card0 D.cg
  have eq : ∀ z ∈ ball h m (2 * r'), ∀ w, alg g h γ z w =
      F1 (score (near g m ρ)) (nb (err (near g m ρ))) (Kb (err (near g m ρ)) h) h (ca γ h) (cs γ h) z w := fun z hz w => near_step hN ρ0 (le_trans hz r'ρ) w
  -- the start, and the run from there
  have S0 : ((q₀, 0) : E × E) ∈ reg h q₀ m r' R e := reg_mem h r'0.le (by linarith) (hq1.trans (by have := Q.e0; gcongr; linarith))
  have mt : Measurable (trunc (reg h q₀ m r' R e) ((q₀, 0) : E × E)) := trunc_meas (reg_meas h q₀ m r' R e)
  obtain ⟨-, -, ex⟩ := gu Q L ν hν r' r'0 r'4 hA mF eq (show 0 ≤ R by linarith) μ mt (trunc_mem S0)
  have ex := ex k
  have ch : μ.real {z | trunc (reg h q₀ m r' R e) (q₀, 0) z ≠ z} ≤ ε / 4 := by
    have out : μ.real (reg h q₀ m r' R e)ᶜ ≤ ε / 4 := by
      rw [he]
      exact reg_out n0 ε0 C00 R1 (by rw [hR]; linarith) r'0.le (big1.trans big4) (by rw [hN']; exact hq) μ (by rw [hN']; exact hμ)
    refine le_trans (measureReal_mono ?_) out
    exact fun z hz k => hz (trunc_eq k)
  have no : (paths μ ν).real {o | run (alg g h γ) (trunc (reg h q₀ m r' R e) (q₀, 0) o.1) o.2 k ≠ run (safe g h γ q₀ r') (trunc (reg h q₀ m r' R e) (q₀, 0) o.1) o.2 k} ≤ ε / 2 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ex (ENNReal.ofReal_le_ofReal ?_))
    have k2 : (e / r') ^ (2 * (q + 1 + 1)) = (N ^ (q + 1) * N * r' ^ (2 * (q + 1 + 1)))⁻¹ := by
      rw [div_pow, pow_mul e, e2, inv_pow, pow_succ N (q + 1), mul_inv (N ^ (q + 1) * N), div_eq_mul_inv]
    rw [← hX, k2, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc X * k ≤ X * N ^ (q + 1) := by gcongr; rw [hN']; exact k1
      _ ≤ (N * (r' ^ (2 * (q + 1 + 1)) * ε) / 2) * N ^ (q + 1) := by gcongr; linarith
      _ = _ := by ring
  exact (differ (ρ := ν.prod (stdGaussian E)) ch no).trans (by linarith)

/-- **Long runs of Algorithm 2 on a large data set.** The batch size `2 |J|` is fixed. The step is between `β₀ / N` and `β₁ / N`, and the friction between `γ₀` and `γ₁`. The start has
bounded fourth moments in the units of the posterior. There are constants `a₁` and `C`, and for every accuracy `ε ≤ 1/2` and every number `q` a number `N₀`, none of which depends on the
data set, such that the following holds for every data set with `N ≥ N₀` data. The reference chain has exactly one stationary law, its mean is the mode, and its covariance is between
`0.514` and `a₁` times `(N H)⁻¹`. For every number `k` of steps with `C log (1 / ε) N ≤ k ≤ N ^ (q + 1)` the state of the algorithm after `k` steps has a coupling with this law in which
the distance of the positions is less than `ε N ^ (-1/2)`, except with probability `ε`. If the step satisfies the rule of `thm:step-rule`, the two numbers are `0.841` and `1.146`, and with
the thresholds multiplied by `4/3` they are `0.716` and `1.267`. The constant `C` does not depend on `q`. -/
theorem window [Nontrivial E] (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) : ∃ a₁ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ q : ℕ,
    ∃ N₀ : ℕ, ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → γ₀ ≤ γ → γ ≤ γ₁ → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ →
      Win g m H q₀ ν h γ μ 0.514 a₁ ε (C * log (1 / ε)) ((Fintype.card ι : ℝ) ^ q) ∧
      (HalvesRule.Rule J (unif ι) (fun i => err g i q₀) γ h → Win g m H q₀ ν h γ μ 0.841 1.146 ε (C * log (1 / ε)) ((Fintype.card ι : ℝ) ^ q)) ∧
      (WarmRule.Relax (pr (unif ι)) (HalvesRule.both (J := J) fun i => err g i q₀) (HalvesRule.top fun i => err g i q₀) (1 / 4) γ h →
        Win g m H q₀ ν h γ μ 0.716 1.267 ε (C * log (1 / ε)) ((Fintype.card ι : ℝ) ^ q)) := by
  obtain ⟨a₁, r₀, C, r00, C0, al⟩ := BigLongEver.always.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₀) hN β0 γ0
  refine ⟨a₁, 2 * C, by positivity, fun ε ε0 ε1 q => ?_⟩
  obtain ⟨r₂, r20, ag⟩ := agree.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₀) hN β0 q
  obtain ⟨r', hr'⟩ : ∃ r', r' = min r₀ r₂ := ⟨_, rfl⟩
  have r'0 : 0 < r' := by rw [hr']; exact lt_min r00 r20
  have ε20 : 0 < ε / 2 := by positivity
  obtain ⟨A, A0, al⟩ := al (ε / 2) ε20 (by linarith)
  obtain ⟨N₂, N20, ag⟩ := ag r' r'0 (by rw [hr']; exact min_le_right _ _) (ε / 2) ε20
  refine ⟨N₂ + ⌈A / r' ^ 4⌉₊, ?_⟩
  intro ι _ _ _ hc g m H D q₀ hq ν _ hν h γ h0 h1 g0 g1 μ _ hμ
  have hc1 : N₂ ≤ Fintype.card ι := le_trans (Nat.le_add_right _ _) hc
  have big : A ≤ Fintype.card ι * r' ^ 4 := by
    rw [← div_le_iff₀ (by positivity)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_left _ _).trans hc)
  have mF : Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => alg g h γ q.1 q.2 := BigWinOf.alg_meas hN (N20.trans_le hc1) D.cg
  obtain ⟨W, W', W''⟩ := al D q₀ hq ν hν h γ h0 h1 g0 g1 r' r'0 (by rw [hr']; exact min_le_left _ _) big
  have far : ∀ k : ℕ, k ≤ (Fintype.card ι : ℝ) ^ q * Fintype.card ι → (paths μ ν).real {o | run (alg g h γ) o.1 o.2 k ≠ run (safe g h γ q₀ r') o.1 o.2 k} ≤ ε / 2 := fun k hk =>
    ag hc1 D q₀ hq ν hν h γ h0 h1 (γ0.trans_le g0) g1 μ hμ k (by rw [pow_succ]; exact hk)
  have T : C * log (1 / (ε / 2)) ≤ 2 * C * log (1 / ε) := by
    have k1 : log (1 / (ε / 2)) = log 2 + log (1 / ε) := by rw [← log_mul two_ne_zero (by positivity)]; congr 1; field_simp
    have k2 : log 2 ≤ log (1 / ε) := log_le_log two_pos (by rw [le_div_iff₀ ε0]; linarith)
    rw [k1]
    calc C * (log 2 + log (1 / ε)) ≤ C * (log (1 / ε) + log (1 / ε)) := by gcongr
      _ = _ := by ring
  have hε : ε / 2 + ε / 2 ≤ ε := by linarith
  exact ⟨win_of mF W hμ T ε20.le hε far, fun x => win_of mF (W' x) hμ T ε20.le hε far, fun x => win_of mF (W'' x) hμ T ε20.le hε far⟩

end RTS.BigLong
