import RTS.LargeData.CostLargeData.AverageErrorAlgorithm
import RTS.LargeData.Window.PosteriorCovariance

/-!
# The cost of averages on large data sets (paper: `cor:ld-cost`)

For large data sets the average of the positions of Algorithm 2 has, up to a small part of its standard deviation and an event of small probability, the error of the average of the reference chain. The target of the reference chain
is Gaussian, so `thm:cost-law` gives the cost of one effective sample.

* `law`, `main`: the cost of the reference chain. The two bounds of the cost law, the size of the cost, and the cost of the first `K` positions from every start.
* `near`: the averages of the algorithm and of the reference chain, for all `K ≤ T N` at the same time.
* `core`, `window`: the average of the algorithm in units of the standard deviation that the cost predicts, for all `K ≤ T N` and all directions at the same time. `BigCost.AvgErr.tail` turns it into a bound for the error.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCost

open BigDefs BatchVar HalvesRule
open BigWinSoft (Soft)
open CutSharp (pp)
open ChainStep (mid)
open GrowRuns (run)
open CostHalves (Limit Within lam)
open CostLaw (unit)

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type w} [Fintype J] [DecidableEq J]

/-- **The cost of the reference chain**, with the rule for many data. `main` is the version with the step rule. -/
theorem law (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) : ∃ f C η : ℝ, 0 < C ∧ 0 < η ∧ ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → γ₀ ≤ γ → γ ≤ γ₁ →
      ∃ (I : E →L[ℝ] E) (c : Bool → E → ℝ), IsCost J g m H q₀ h γ I c ∧ Bounds J g H q₀ h γ I f 0.264 C c ∧
        (Soft J (unif ι) (fun i => err g i q₀) η h → Bounds J g H q₀ h γ I 1.361 0.707 C c) ∧
        (WarmRule.Relax (pr (unif ι)) (both (J := J) fun i => err g i q₀) (top fun i => err g i q₀) (1 / 4) γ h → Soft J (unif ι) (fun i => err g i q₀) η h) ∧
        Size J g q₀ h γ I C ∧
        ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ], ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ →
          Conv g m H q₀ h γ I ν μ C (c false) := by
  by_cases hc : 1 ≤ κ ∧ 0 < l ∧ 0 < ς ∧ 0 < r ∧ β₀ ≤ β₁ ∧ γ₀ ≤ γ₁
  swap
  · refine ⟨0, 1, 1, one_pos, one_pos, 1, one_pos, ?_⟩
    intro ι _ _ _ _ g m H D q₀ _ ν _ _ h γ h1 h2 g1 g2
    exact absurd ⟨D.κ1, D.l0, D.ς0, D.r0, h1.trans h2, g1.trans g2⟩ hc
  obtain ⟨κ1, l0, ς0, r0, β01, γ01⟩ := hc
  obtain ⟨f, C, η, C0, η0, N₀, N0, main⟩ := BigCostRef.ref_cost.{u, v} (E := E) (J := J) (C₀ := C₀) hN κ1 l0 ς0 r0 β0 β01 γ0 γ01
  refine ⟨f, C + C ^ 2, η, by positivity, η0, N₀, N0, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν h γ h1 h2 g1 g2
  have card0 : 0 < Fintype.card ι := N0.trans_le hn
  have n0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card0
  have CC : C ≤ C + C ^ 2 := by have := sq_nonneg C; linarith
  have CC' : C ^ 2 ≤ C + C ^ 2 := by linarith
  obtain ⟨I, c, HI, lim, W, soft, rel, size, path⟩ := main hn D q₀ hq ν hν h γ h1 h2 g1 g2
  have U0 : ∀ w, w ≠ 0 → 0 ≤ noise g q₀ I w := fun w hw => (mul_nonneg_iff_of_pos_left C0).mp (n0.le.trans (size w hw).1)
  have more : ∀ {f' l₀ : ℝ} {c' : E → ℝ}, Within (Cv (unif ι) fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) I (lam J h γ) f' l₀ c' → ∀ w, w ≠ 0 →
      c' w ≤ (f' + (C + C ^ 2) / Fintype.card ι) * noise g q₀ I w := fun W w hw => by
    refine (ratio W n0 C0.le hw (size w hw).1 (size w hw).2.2.2).trans ?_
    have := U0 w hw
    gcongr
  refine ⟨I, c, ⟨HI, lim⟩, fun mid => ⟨W mid, more (W mid)⟩, fun s mid => ⟨soft s mid, more (soft s mid)⟩, rel, fun w hw => ?_, fun μ _ mom w hw => ?_⟩
  · obtain ⟨a, b, c, d⟩ := size w hw
    have := U0 w hw
    exact ⟨a.trans (by gcongr), b.trans (by gcongr), c, d.trans CC⟩
  · obtain ⟨p1, p2⟩ := path μ mom w hw
    refine ⟨fun K => ?_, fun K K0 => ?_⟩
    · rcases Nat.eq_zero_or_pos K with rfl | K0
      · simp only [avg, range_zero, sum_empty, smul_zero]
        exact memLp_const _
      · have e : (fun o => ⟪w, avg (ref (J := J) g H m q₀ h γ) o K - m⟫) = fun o => (K : ℝ)⁻¹ * ∑ j ∈ range K, ⟪w, (run (ref (J := J) g H m q₀ h γ) o.1 o.2 (j + 1)).1 - m⟫ :=
          funext fun o => inner_avg _ _ _ _ K0
        rw [e]
        exact (memLp_finsetSum _ fun j _ => p1 (j + 1)).const_mul _
    · have k := p2 K K0
      rw [cost_avg hN hν μ w K0] at k
      refine k.trans ?_
      have c0 : 0 ≤ c false w := le_trans (by
        have := (size w hw).2.2.1
        have := U0 w hw
        rw [mul_assoc]; positivity) ((W false).1 w hw).1
      gcongr

/-- **The cost of the average of the positions of the reference chain.** The batch size `2 |J|` is fixed, the step is between `β₀ / N` and `β₁ / N`, and the friction between `γ₀` and `γ₁`. There are constants `f`, `C` and `N₀` such that the
following holds for every data set with `N ≥ N₀` data. Let `Σ₁` be the covariance of the errors of the scores of single data at `q₀`, `I = (N H)⁻¹`, and `c` the number of `thm:cost-law` for the target `N(m, (N H)⁻¹)` and these errors.
It satisfies the bounds of the cost law with the numbers `f` and `0.264`. If the step satisfies the rule of `thm:step-rule`, or this rule with both right sides multiplied by `4/3`, the numbers are `1.361` and `0.707`. The cost
of the noise is between `N / C` and `C N`, and the part of the refresh is at most `C`, so `c` is at most `f + C / N` times the cost of the noise. From every start with bounded fourth moments in the units of the posterior the cost
of the average of the first `K` positions differs from `c` by at most the factor `C N / K`. -/
theorem main (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) : ∃ f C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → γ₀ ≤ γ → γ ≤ γ₁ →
      ∃ (I : E →L[ℝ] E) (c : Bool → E → ℝ), IsCost J g m H q₀ h γ I c ∧ Bounds J g H q₀ h γ I f 0.264 C c ∧
        (Rule J (unif ι) (fun i => err g i q₀) γ h ∨ WarmRule.Relax (pr (unif ι)) (both (J := J) fun i => err g i q₀) (top fun i => err g i q₀) (1 / 4) γ h →
          Bounds J g H q₀ h γ I 1.361 0.707 C c) ∧ Size J g q₀ h γ I C ∧
        ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ], ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ →
          Conv g m H q₀ h γ I ν μ C (c false) := by
  obtain ⟨f, C, η, C0, -, N₀, N0, k⟩ := law.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₀) hN β0 γ0
  refine ⟨f, C, C0, N₀, N0, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν h γ h1 h2 g1 g2
  obtain ⟨I, c, k1, k2, soft, rel, k3, k4⟩ := k hn D q₀ hq ν hν h γ h1 h2 g1 g2
  have h0 : 0 < h := (mul_pos_iff_of_pos_left (by exact_mod_cast N0.trans_le hn)).mp (β0.trans_le h1)
  exact ⟨I, c, k1, k2, fun rule => soft (rel (rule.elim (relax_of_rule h0 (γ0.trans_le g1)) id)), k3, k4⟩

/-- **The averages of the algorithm and of the reference chain.** Both runs use the same start, batches and refresh vectors. -/
theorem near (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₁ T C₀ : ℝ} (β0 : 0 < β₀) : ∃ M : ℝ, 0 ≤ M ∧ ∀ {ι : Type u} [Fintype ι]
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], 0 < Fintype.card ι → ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r →
    ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = pp (pr (unif ι)) b) →
    ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → 0 < γ → γ ≤ γ₁ → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → ∀ ε, 0 < ε → ε ≤ 1 →
      (paths μ ν).real {o | ∃ K : ℕ, 0 < K ∧ K ≤ T * Fintype.card ι ∧ ε ≤ √(Fintype.card ι) * ‖avg (alg g h γ) o K - avg (ref g H m q₀ h γ) o K‖} ≤ M / (Fintype.card ι * ε ^ 4) := by
  obtain ⟨M, M0, k⟩ := BigAlgo.main.{u} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (T := T) (C₀ := C₀) hN β0
  refine ⟨M, M0, ?_⟩
  intro ι _ _ _ n0 g m H D q₀ hq ν _ hν h γ h1 h2 γ0 g2 μ _ mom ε ε0 ε1
  refine (measureReal_mono fun o ho => ?_).trans (k n0 D q₀ hq ν hν h γ h1 h2 γ0 g2 μ mom ε ε0 ε1).1
  obtain ⟨K, K0, KT, far⟩ := ho
  by_contra no
  refine absurd (avg_lt _ _ o (sqrt_nonneg _) K0 fun k hk => ?_) (not_lt.mpr far)
  by_contra x
  exact no ⟨k, le_trans (by exact_mod_cast hk) KT, not_lt.mp x⟩

/-- **The core of `window` and `BigCostPost.posterior`.** The point `x` is close to the mode, and the variances `V` are close to those of `N(m, (N H)⁻¹)`. -/
theorem core (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) {δ : ℝ} (δ0 : 0 < δ) : ∃ T₀ η : ℝ, 0 < T₀ ∧ 0 < η ∧ ∀ T : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → γ₀ ≤ γ → γ ≤ γ₁ →
    ∀ (I : E →L[ℝ] E) (c : Bool → E → ℝ), IsCost J g m H q₀ h γ I c →
    ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ], ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ →
    ∀ (x : E) (V : E → ℝ), √(Fintype.card ι) * ‖x - m‖ ≤ ε → (∀ w, (1 - η) * ⟪w, I w⟫ ≤ V w ∧ V w ≤ (1 + η) * ⟪w, I w⟫) → AvgErr g m H q₀ ν h γ μ x V (c false) δ T₀ T := by
  obtain ⟨f, C, C0, N₁, N1, main⟩ := main.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₀) hN β0 γ0
  have J0 : 0 < Fintype.card J := by omega
  have J1 : (0 : ℝ) < Fintype.card J := by exact_mod_cast J0
  -- the constants
  obtain ⟨t, ht⟩ : ∃ t, t = min δ 1 / 4 := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t ≤ 1 / 4 := by have := min_le_right δ 1
                            rw [ht]; linarith
  have tδ : 4 * t ≤ δ := by have := min_le_left δ 1
                            rw [ht]; linarith
  refine ⟨C / t, t, by positivity, t0, fun T => ?_⟩
  obtain ⟨M, M0, near⟩ := near.{u} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (T := T) (C₀ := C₀) hN β0
  obtain ⟨T', hT'⟩ : ∃ T', T' = max T 1 := ⟨_, rfl⟩
  have T0 : 0 < T' := by rw [hT']; positivity
  have TT : T ≤ T' := by rw [hT']; exact le_max_left _ _
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = max κ 1 := ⟨_, rfl⟩
  have κ0 : 0 < κ' := by rw [hκ']; positivity
  have κκ : κ ≤ κ' := by rw [hκ']; exact le_max_left _ _
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * Fintype.card J * C * T' * (2 * κ') := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (δ / √P) / 2 := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1 := by have := min_le_left 1 (δ / √P)
                        rw [hε]; linarith
  have ε2 : 2 * ε ≤ δ / √P := by have := min_le_right 1 (δ / √P)
                                 rw [hε]; linarith
  refine ⟨ε, ε0, N₁ + ⌈M / (δ * ε ^ 4)⌉₊, by omega, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν h γ h1 h2 g1 g2 I c ⟨HI, lim⟩ μ _ mom x V hx hV
  have card0 : 0 < Fintype.card ι := by omega
  have n0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card0
  have big : M / (δ * ε ^ 4) ≤ Fintype.card ι := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  obtain ⟨I', c', ⟨HI', lim'⟩, W, -, size, path⟩ := main (by omega) D q₀ hq ν hν h γ h1 h2 g1 g2
  have posH := BigWinNoise.pos_N D n0
  have e := BigCostRef.inv_unique posH HI HI'
  subst e
  -- the sizes of the cost and of the variance
  have facts : ∀ w, w ≠ 0 → 0 < c false w ∧ Fintype.card ι ≤ C * c false w ∧ 0 < V w ∧ ‖w‖ ^ 2 ≤ 2 * κ' * Fintype.card ι * V w := fun w hw => by
    have v0 := BigCostSize.target_pos D card0 HI hw
    have a : Fintype.card ι ≤ C * c false w := by
      rw [CostHalves.Limit.unique lim lim' false hw]
      have k := ((W false).1.1 w hw).1
      have s := size w hw
      refine s.1.trans (mul_le_mul_of_nonneg_left ?_ C0.le)
      rw [mul_assoc] at k
      linarith [s.2.2.1]
    have b := (hV w).1
    have b' : ⟪w, I' w⟫ ≤ 2 * V w := by nlinarith
    refine ⟨(mul_pos_iff_of_pos_left C0).mp (n0.trans_le a), a, by linarith, ?_⟩
    have k := BigPost.inv_low (κ := κ' * Fintype.card ι) (by positivity) (BigWinNoise.symm_N D _) (fun x => by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · exact (posH x hx).le) (fun x => by
        have := D.top x
        change ‖(Fintype.card ι : ℝ) • H x‖ ≤ _
        rw [norm_smul, norm_natCast]
        calc (Fintype.card ι : ℝ) * ‖H x‖ ≤ Fintype.card ι * (κ' * ‖x‖) := by gcongr; exact this.trans (by gcongr)
          _ = _ := by ring) HI w
    calc _ ≤ κ' * Fintype.card ι * ⟪w, I' w⟫ := k
      _ ≤ κ' * Fintype.card ι * (2 * V w) := by gcongr
      _ = _ := by ring
  refine ⟨le_trans (measureReal_mono ?_) ((near card0 D q₀ hq ν hν h γ h1 h2 (γ0.trans_le g1) g2 μ mom ε ε0 ε1).trans ?_), fun K w hK hw => ?_⟩
  · -- the distance of the averages
    rintro o ⟨K, w, K0, KT, hw, far⟩
    refine ⟨K, K0, KT, ?_⟩
    by_contra no
    rw [not_le] at no
    obtain ⟨c0, c1, V0, w1⟩ := facts w hw
    have s := norm_le_sd J0 n0 C0 (by positivity : 0 < 2 * κ') V0.le c0.le c1 w1 K0 (KT.trans (mul_le_mul_of_nonneg_right TT n0.le))
    rw [← hP] at s
    refine absurd (far_lt (d := avg (alg g h γ) o K - avg (ref g H m q₀ h γ) o K - (x - m)) n0 P0 (sd_pos J0 c0 V0 K0) δ0 ε2 s ?_) (not_lt.mpr (far.trans_eq ?_))
    · have := mul_le_mul_of_nonneg_left (norm_sub_le (avg (alg g h γ) o K - avg (ref g H m q₀ h γ) o K) (x - m)) (Real.sqrt_nonneg (Fintype.card ι))
      rw [mul_add] at this
      linarith
    · rw [← inner_sub_right]; congr 2; abel
  · rw [div_le_iff₀ (by positivity)] at big ⊢
    linarith
  · -- the mean square error of the reference chain
    obtain ⟨c0, c1, V0, w1⟩ := facts w hw
    have v0 := BigCostSize.target_pos D card0 HI hw
    have K1 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
    have K0 : 0 < K := by exact_mod_cast K1
    obtain ⟨p1, p2⟩ := path μ mom w hw
    have p2 := p2 K K0
    rw [← CostHalves.Limit.unique lim lim' false hw] at p2
    obtain ⟨X, hX⟩ : ∃ X, X = ∫ o, ⟪w, avg (ref (J := J) g H m q₀ h γ) o K - m⟫ ^ 2 ∂paths μ ν := ⟨_, rfl⟩
    rw [← hX] at p2 ⊢
    have small : C * (Fintype.card ι / K) ≤ t := by
      rw [← mul_div_assoc, div_le_iff₀ K1]
      rw [div_mul_eq_mul_div, div_le_iff₀ t0] at hK
      linarith
    obtain ⟨a, b⟩ := abs_le.mp (p2.trans (mul_le_mul_of_nonneg_right small c0.le))
    have a' : (1 - t) * (c false w * ⟪w, I' w⟫) ≤ 2 * Fintype.card J * K * X := by
      have : (1 - t) * c false w ≤ 2 * Fintype.card J * K * X / ⟪w, I' w⟫ := by linarith
      rw [le_div_iff₀ v0] at this; linarith
    have b' : 2 * Fintype.card J * K * X ≤ (1 + t) * (c false w * ⟪w, I' w⟫) := by
      have : 2 * Fintype.card J * K * X / ⟪w, I' w⟫ ≤ (1 + t) * c false w := by linarith
      rw [div_le_iff₀ v0] at this; linarith
    obtain ⟨v1, v2⟩ := hV w
    have q0 : 0 < c false w * V w := by positivity
    have q1 := mul_le_mul_of_nonneg_left v1 c0.le
    have q2 := mul_le_mul_of_nonneg_left v2 c0.le
    refine ⟨sd_pos J0 c0 V0 K0, p1 K, ?_, ?_⟩
    · rw [sd_sq c0.le V0.le, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have : (1 - δ) * (c false w * V w) ≤ (1 - 4 * t) * (c false w * V w) := by gcongr
      nlinarith
    · rw [sd_sq c0.le V0.le, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have : (1 + 4 * t) * (c false w * V w) ≤ (1 + δ) * (c false w * V w) := by gcongr
      nlinarith

/-- **The average of the algorithm in units of the standard deviation that the cost predicts.** For every `δ > 0` there is a number `T₀`, and for every horizon `T` a number `N₀` of data, that do not depend on the data set. For `N ≥ N₀` data,
except with probability `δ`, for all `K ≤ T N` and all directions `w` the error of the average of the algorithm along `w` is that of the reference chain up to `δ` standard deviations. For `K ≥ T₀ N` the mean square error of the average of the
reference chain is `c(w) (w · (N H)⁻¹ w) / (2 |J| K)` up to the factor `1 ± δ`, where `c(w)` is the number of `thm:cost-law`. -/
theorem window (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) {δ : ℝ} (δ0 : 0 < δ) : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → γ₀ ≤ γ → γ ≤ γ₁ →
    ∀ (I : E →L[ℝ] E) (c : Bool → E → ℝ), IsCost J g m H q₀ h γ I c →
    ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ], ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ →
      AvgErr g m H q₀ ν h γ μ m (fun w => ⟪w, I w⟫) (c false) δ T₀ T := by
  obtain ⟨T₀, η, T0, η0, k⟩ := core.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₀) hN β0 γ0 δ0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨ε, ε0, N₀, N0, k⟩ := k T
  refine ⟨N₀, N0, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν h γ h1 h2 g1 g2 I c hc μ _ mom
  refine k hn D q₀ hq ν hν h γ h1 h2 g1 g2 I c hc μ mom m _ (by simpa using ε0.le) fun w => ?_
  have v0 : 0 ≤ ⟪w, I w⟫ := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact (BigCostSize.target_pos D (N0.trans_le hn) hc.1 hw).le
  constructor <;> nlinarith

end RTS.BigCost
