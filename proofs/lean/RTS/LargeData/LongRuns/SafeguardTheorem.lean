import RTS.LargeData.Window.WindowTheorem
import RTS.LargeData.LongRuns.LongRunsEveryNumber
import RTS.LargeData.LongRuns.SafeguardChain
import RTS.LargeData.LongRuns.LongRunRestart
import RTS.LargeData.LongRuns.SafeguardStationaryLaw

/-!
# The theorem on the algorithm with a safeguard (paper: `prop:long-runs`)

* `later`: the number of steps after which the influence of the start is gone;
* `always`: with the safeguard of radius `r'` the state of the algorithm is close to a draw from the stationary law of the reference chain at every time after `C log (1 / ε) N` steps, and so
  is its only stationary law. The radius may be between a multiple of `N ^ (-1/4)` and a constant.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLongEver

open BigDefs GrowRuns BigDataCmp BigWin BigLongRun BigLongGuard BigLongRestart BigLongPos BigLongAll
open RateTransport (Cpl)
open ChainStep (mid)
open BatchVar (pr)
open CutSharp (pp)
open RefreshExpansion (ca cs)
open RateAlgo (nb Kb)
open CostSequential (draws)
open GsrMain (Pg)

universe u v w

/-- **The influence of the start.** The number `C₃` depends on `a` and `C₀` only. After `C₃ log (1 / ε) N` steps the factor `(1 - a / N) ^ i` has removed the eighth power of a start of the
size `1 + C₀ + 4 C₀ / ε`. -/
theorem later {a C₀ : ℝ} (a0 : 0 < a) (C00 : 0 ≤ C₀) : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ N : ℝ, 0 < N → a * N⁻¹ ≤ 1 → ∀ i : ℕ, C₃ * log (1 / ε) * N ≤ i →
    (1 + (1 + C₀ + 4 * C₀ / ε)) ^ (4 * (1 + 1)) * (1 - a * N⁻¹) ^ i ≤ 1 := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + 5 * C₀ := ⟨_, rfl⟩
  have c1 : 1 ≤ c := by rw [hc]; linarith
  have lc := log_nonneg c1
  have l2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨8 / a * (log c / log 2 + 1), by positivity, fun ε ε0 ε1 N N0 aN i hi => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = log (1 / ε) := ⟨_, rfl⟩
  have e2 : 2 ≤ 1 / ε := by rw [le_div_iff₀ ε0]; linarith
  have t0 : log 2 ≤ t := by rw [ht]; exact log_le_log two_pos e2
  rw [← ht] at hi
  have k1 : log c ≤ log c / log 2 * t := by rw [div_mul_eq_mul_div, le_div_iff₀ l2]; gcongr
  have k2 : 8 * (log c + t) ≤ a * N⁻¹ * i := by
    calc 8 * (log c + t) ≤ 8 * ((log c / log 2 + 1) * t) := by linarith
      _ = a * N⁻¹ * (8 / a * (log c / log 2 + 1) * t * N) := by field_simp
      _ ≤ _ := by gcongr
  have k3 : 1 + (1 + C₀ + 4 * C₀ / ε) ≤ exp (log c + t) := by
    rw [exp_add, exp_log (by linarith), ht, exp_log (by positivity), hc]
    have : C₀ * 1 ≤ C₀ * (1 / ε) := by gcongr; linarith
    calc _ = 2 + C₀ * 1 + 4 * (C₀ * (1 / ε)) := by ring
      _ ≤ 1 / ε + C₀ * (1 / ε) + 4 * (C₀ * (1 / ε)) := by gcongr
      _ = _ := by ring
  have k4 : (1 - a * N⁻¹) ^ i ≤ exp (-(8 * (log c + t))) := by
    calc _ ≤ exp (-(a * N⁻¹)) ^ i := pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg _) i
      _ = exp (-(a * N⁻¹ * i)) := by rw [← exp_nat_mul]; congr 1; ring
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have k5 : 0 ≤ 4 * C₀ / ε := by positivity
  calc _ ≤ exp (log c + t) ^ 8 * exp (-(8 * (log c + t))) := by
        refine mul_le_mul (pow_le_pow_left₀ (by linarith) k3 8) k4 (pow_nonneg (by linarith) _) (by positivity)
    _ = 1 := by rw [← exp_nat_mul, ← exp_add]; simp

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type w} [Fintype J] [DecidableEq J]

/-- **The algorithm with a safeguard, for every number of steps.** The batch size `2 |J|` is fixed. The step is between `β₀ / N` and `β₁ / N`, and the friction between `γ₀` and `γ₁`.
There are constants `a₁`, `r₀` and `C`, and for every accuracy `ε ≤ 1/2` a number `A`, none of which depends on the data set, such that the following holds for every data set and every
radius `r' ≤ r₀` with `N r' ^ 4 ≥ A`. The reference chain has exactly one stationary law, its mean is the mode, and its covariance is between `0.514` and `a₁` times `(N H)⁻¹`. If the
start has fourth moments of at most `C₀` in the units of the posterior, the state of the algorithm with the safeguard after `k` steps has, for every `k ≥ C log (1 / ε) N`, a coupling with
this law in which the distance of the positions is less than `ε N ^ (-1/2)`, except with probability `ε`. For every other start this holds for all large `k`. The algorithm with the
safeguard has exactly one stationary law, and this law has such a coupling too. If the step satisfies the rule of `thm:step-rule`, the two numbers are `0.841` and `1.146`, and with the
thresholds multiplied by `4/3` they are `0.716` and `1.267`. -/
theorem always (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) : ∃ a₁ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ A : ℝ, 0 < A ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → γ₀ ≤ γ → γ ≤ γ₁ →
    ∀ r', 0 < r' → r' ≤ r₀ → A ≤ Fintype.card ι * r' ^ 4 →
      Ever g m H q₀ ν h γ r' C₀ 0.514 a₁ ε (C * log (1 / ε)) ∧
      (HalvesRule.Rule J (unif ι) (fun i => err g i q₀) γ h → Ever g m H q₀ ν h γ r' C₀ 0.841 1.146 ε (C * log (1 / ε))) ∧
      (WarmRule.Relax (pr (unif ι)) (HalvesRule.both (J := J) fun i => err g i q₀) (HalvesRule.top fun i => err g i q₀) (1 / 4) γ h →
        Ever g m H q₀ ν h γ r' C₀ 0.716 1.267 ε (C * log (1 / ε))) := by
  by_cases c : 1 ≤ κ ∧ 0 < l ∧ 0 < ς ∧ 0 < r ∧ β₀ ≤ β₁ ∧ γ₀ ≤ γ₁ ∧ 0 ≤ C₀
  swap
  · refine ⟨0, 1, 1, one_pos, one_pos, fun ε _ _ => ⟨1, one_pos, ?_⟩⟩
    intro ι _ _ _ g m H D q₀ hq ν _ _ h γ h0 h1 g1 g2
    exact absurd ⟨D.κ1, D.l0, D.ς0, D.r0, h0.trans h1, g1.trans g2, le_trans (by positivity) hq⟩ c
  obtain ⟨κ1, l0, ς0, r0, β01, γ01, C00⟩ := c
  have γ10 : 0 < γ₁ := γ0.trans_le γ01
  obtain ⟨C, α, ρ, α0, ρ0, N₁, N10, main⟩ := cmp.{u} (E := E) (l := l) hN κ1 ς0 r0 β0 β01 γ10 C00
  have bl : 0 < β₀ * l := by positivity
  obtain ⟨r₄, a, A₀, r40, r41, a0, a1, A1, gu⟩ := BigLongSafe.guarded.{v, max u w} (E := E) 1 le_rfl (C := C) α0 β0 bl
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = max (max C₀ (C₀ ^ 4)) (2 * A₀) := ⟨_, rfl⟩
  obtain ⟨a₁, C₂, C20, win⟩ := BigWin.rate.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₁) hN β0 γ0
  obtain ⟨C₃, C30, lat⟩ := later a0 C00
  have l2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨a₁, min r₄ (ρ / 2), C₃ + 2 * C₂ + 1 / log 2, lt_min r40 (by positivity), by positivity, fun ε ε0 ε1 => ?_⟩
  -- the time for the last steps
  obtain ⟨t, ht⟩ : ∃ t, t = log (1 / ε) := ⟨_, rfl⟩
  have t0 : log 2 ≤ t := by rw [ht]; exact log_le_log two_pos (by rw [le_div_iff₀ ε0]; linarith)
  have tp : 0 < t := l2.trans_le t0
  obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = C₂ * log (1 / (ε / 2)) := ⟨_, rfl⟩
  have T2 : T₂ ≤ 2 * C₂ * t := by
    have : log (1 / (ε / 2)) = log 2 + t := by rw [ht, ← log_mul two_ne_zero (by positivity)]; congr 1; field_simp
    rw [hT₂, this]
    calc C₂ * (log 2 + t) ≤ C₂ * (t + t) := by gcongr
      _ = _ := by ring
  have T20 : 0 ≤ T₂ := by rw [hT₂]; exact mul_nonneg C20.le (log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith))
  have T1 : 1 ≤ 1 / log 2 * t := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ l2, one_mul]; exact t0
  obtain ⟨M, M0, win⟩ := win (T₂ + 1)
  have ε20 : 0 < ε / 2 := by positivity
  have ε21 : ε / 2 ≤ 1 / 2 := by linarith
  rw [← ht]
  -- the size of the start
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + C₀ + 4 * C₀ / ε := ⟨_, rfl⟩
  have R3 : 0 ≤ 4 * C₀ / ε := by positivity
  have R1 : 1 ≤ R := by rw [hR]; linarith
  have R2 : C₀ ≤ R := by rw [hR]; linarith
  have q1 : 0 ≤ 8 * A₀ * (T₂ + 1) / ε := by positivity
  have q2 : 0 < M / (ε / 2) ^ 5 := by positivity
  refine ⟨N₁ + M / (ε / 2) ^ 5 + A₀ ^ 2 + 8 * A₀ * (T₂ + 1) / ε + (R + C₀) ^ 2, by positivity, ?_⟩
  intro ι _ _ _ g m H D q₀ hq ν _ hν h γ h0 h1 g1 g2 r' r'0 r'r big
  have r'4 : r' ≤ r₄ := r'r.trans (min_le_left _ _)
  have r'ρ : 2 * r' ≤ ρ := by have := r'r.trans (min_le_right _ _); linarith
  have r'1 : r' ≤ 1 := r'4.trans r41
  obtain ⟨N, hN'⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  have NN : 0 ≤ N := by rw [hN']; positivity
  rw [← hN'] at big
  have s2 : 0 ≤ (R + C₀) ^ 2 := sq_nonneg _
  have s3 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
  have s4 := sq_nonneg A₀
  have big1 : N * r' ^ 4 ≤ N * r' ^ 2 := by
    gcongr N * ?_
    exact pow_le_pow_of_le_one r'0.le r'1 (by norm_num)
  have big2 : N * r' ^ 4 ≤ N := by
    calc _ ≤ N * 1 := by gcongr; exact pow_le_one₀ r'0.le r'1
      _ = N := mul_one N
  have hc1 : N₁ ≤ Fintype.card ι := by
    have : (N₁ : ℝ) ≤ Fintype.card ι := by rw [← hN']; linarith
    exact_mod_cast this
  have hc2 : M / (ε / 2) ^ 5 ≤ Fintype.card ι := by rw [← hN']; linarith
  obtain ⟨hqρ, Q⟩ := main hc1 D q₀ hq h γ h0 h1 (γ0.trans_le g1) g2
  have card0 : 0 < Fintype.card ι := N10.trans_le hc1
  have n1 : (1 : ℝ) ≤ N := by rw [hN']; exact_mod_cast card0
  have n0 : 0 < N := by linarith
  have sn : 0 < √N := Real.sqrt_pos.mpr n0
  -- the unit of length
  obtain ⟨e, he⟩ : ∃ e, e = (√N)⁻¹ := ⟨_, rfl⟩
  rw [← hN', ← he] at Q
  have e0 := Q.e0
  have e2 : e ^ 2 = N⁻¹ := by rw [he, inv_pow, Real.sq_sqrt n0.le]
  have dv : ∀ x : ℝ, √N * x = x / e := fun x => by rw [he, div_inv_eq_mul, mul_comm]
  have hq1 : ‖q₀ - m‖ ≤ C₀ * e := by rw [← div_le_iff₀ e0, ← dv, hN']; exact hq
  have hq2 : ‖q₀ - m‖ ≤ r' := by
    refine hq1.trans ?_
    have k : C₀ ≤ √N * r' := by
      rw [← Real.sqrt_sq r'0.le, ← Real.sqrt_mul n0.le]
      refine Real.le_sqrt_of_sq_le ?_
      have : C₀ ^ 2 ≤ (R + C₀) ^ 2 := by gcongr; linarith
      linarith
    rw [he, ← div_eq_mul_inv, div_le_iff₀ sn]; linarith
  have hA : A₀ * e ≤ r' ^ 2 := by
    have k : A₀ ≤ √N * r' ^ 2 := by
      rw [← Real.sqrt_sq (sq_nonneg r'), ← Real.sqrt_mul n0.le]
      refine Real.le_sqrt_of_sq_le ?_
      rw [show (r' ^ 2) ^ 2 = r' ^ 4 by ring]; linarith
    rw [he, ← div_eq_mul_inv, div_le_iff₀ sn]; linarith
  -- the matrix and the step
  have L : Low (N • H) h e β₀ (β₀ * l) := by rw [← hN'] at h0; exact low_data D β0 n0 h0 e2
  have mF : Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => alg g h γ q.1 q.2 := BigWinOf.alg_meas hN card0 D.cg
  have mG : Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => safe g h γ q₀ r' q.1 q.2 := gd_meas (ball_meas h q₀ r') mF
  have agree : ∀ z ∈ ball h m (2 * r'), ∀ w, alg g h γ z w =
      F1 (score (near g m ρ)) (nb (err (near g m ρ))) (Kb (err (near g m ρ)) h) h (ca γ h) (cs γ h) z w := fun z hz w => near_step hN ρ0 (le_trans hz r'ρ) w
  -- the stationary law of the reference chain
  have hq' : √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₁ := hq.trans (by rw [hC₁]; exact (le_max_left _ _).trans (le_max_left _ _))
  have st0 : ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂(dirac ((q₀, 0) : E × E)) ≤ ENNReal.ofReal C₁ := by
    rw [lintegral_dirac' _ (quart_meas h _ m).ennreal_ofReal, mid_zero]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (show C₀ ^ 4 ≤ C₁ by rw [hC₁]; exact (le_max_right _ _).trans (le_max_left _ _)))
    have : (√(Fintype.card ι) * ‖q₀ - m‖) ^ 4 ≤ C₀ ^ 4 := pow_le_pow_left₀ (by positivity) hq 4
    simpa using this
  obtain ⟨W, W', W''⟩ := win (ε / 2) ε20 ε21 hc2 D q₀ hq' ν hν h γ h0 h1 g1 g2 (dirac (q₀, 0)) st0
  obtain ⟨μs, f2, inv, uni, -⟩ := id W
  have p : IsProbabilityMeasure μs := f2.1
  -- the last `j` steps
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌈T₂ * N⌉₊ := ⟨_, rfl⟩
  have j0 : T₂ * N ≤ j := by rw [hj]; exact Nat.le_ceil _
  have j1 : (j : ℝ) ≤ T₂ * N + 1 := by rw [hj]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have j2 : (j : ℝ) ≤ (T₂ + 1) * N := by linarith
  have b0 : 0 ≤ 1 - a * e ^ 2 := by
    have : a * e ^ 2 ≤ 1 * 1 := mul_le_mul a1 (pow_le_one₀ e0.le Q.e1) (sq_nonneg e) zero_le_one
    linarith
  have close : ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ] (R : ℝ), C₀ ≤ R → μ.real (reg h q₀ m r' R e)ᶜ ≤ ε / 4 →
      ∀ i : ℕ, (1 + R) ^ (4 * (1 + 1)) * (1 - a * e ^ 2) ^ i ≤ 1 → Close (Fintype.card ι) ε ((paths μ ν).map fun o => run (safe g h γ q₀ r') o.1 o.2 (i + j)) μs :=
      fun μ _ R hR out i hi => by
    have R0 : 0 ≤ R := C00.trans hR
    have S0 : ((q₀, 0) : E × E) ∈ reg h q₀ m r' R e := reg_mem h r'0.le R0 (hq1.trans (by gcongr))
    have mt : Measurable (trunc (reg h q₀ m r' R e) ((q₀, 0) : E × E)) := trunc_meas (reg_meas h q₀ m r' R e)
    obtain ⟨mom, ex, -⟩ := gu Q L ν hν r' r'0 r'4 hA mF agree R0 μ mt (trunc_mem S0)
    have mom := mom i
    have ex := ex i j
    have le2 : A₀ * (1 + (1 + R) ^ (4 * (1 + 1)) * (1 - a * e ^ 2) ^ i) ≤ 2 * A₀ := by
      calc _ ≤ A₀ * (1 + 1) := by gcongr
        _ = _ := by ring
    have mr : Measurable fun o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) => run (safe g h γ q₀ r') (trunc (reg h q₀ m r' R e) (q₀, 0) o.1) o.2 i := BigIter.run_meas2 mG mt i
    obtain ⟨η, hη⟩ : ∃ η, η = (paths μ ν).map fun o => run (safe g h γ q₀ r') (trunc (reg h q₀ m r' R e) (q₀, 0) o.1) o.2 i := ⟨_, rfl⟩
    have pη : IsProbabilityMeasure η := by rw [hη]; exact (isProbabilityMeasure_map_iff mr.aemeasurable).mpr inferInstance
    have mη : ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂η ≤ ENNReal.ofReal C₁ := by
      rw [← hN', hη, lintegral_map (quart_meas h N m).ennreal_ofReal mr]
      simp only [dv]
      exact mom.trans (ENNReal.ofReal_le_ofReal (le2.trans (by rw [hC₁]; exact le_max_right _ _)))
    obtain ⟨μs', f2', inv', -, -, -, cpl'⟩ := (win (ε / 2) ε20 ε21 hc2 D q₀ hq' ν hν h γ h0 h1 g1 g2 η mη).1
    have eq := uni μs' f2'.1 inv'
    rw [← hN', ← hT₂] at cpl'
    obtain ⟨Q₂, hQ₂, far₂⟩ := cpl' j j0 j2
    rw [eq] at hQ₂
    have mU : MeasurableSet {o : (E × E) × (E × E) | ε ≤ √N * ‖o.1.1 - o.2.1‖} :=
      measurableSet_le measurable_const (((measurable_fst.fst.sub measurable_snd.fst).norm).const_mul _)
    have pQ : IsProbabilityMeasure Q₂ := by
      have : IsProbabilityMeasure (Q₂.map Prod.snd) := by rw [hQ₂.2]; exact p
      exact (isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mp this
    have εε : ε / 2 ≤ ε := by linarith
    have far₃ : Q₂.real {o | ε ≤ √N * ‖o.1.1 - o.2.1‖} ≤ ε / 2 := (measureReal_mono fun o ho => εε.trans ho).trans far₂
    -- the safeguard is not used in the last steps
    have no : (η.prod (draws (ν.prod (stdGaussian E)))).real {o | run (alg g h γ) o.1 o.2 j ≠ run (safe g h γ q₀ r') o.1 o.2 j} ≤ ε / 4 := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [hη]
      refine le_trans ex (ENNReal.ofReal_le_ofReal ?_)
      have k1 : (e / r') ^ (2 * (1 + 1)) = (N * (N * r' ^ 4))⁻¹ := by
        rw [div_pow, show e ^ (2 * (1 + 1)) = (e ^ 2) ^ 2 by ring, e2]; field_simp
      have k2 : 0 < N * r' ^ 4 := by positivity
      have k3 : 8 * A₀ * (T₂ + 1) ≤ N * r' ^ 4 * ε := by rw [← div_le_iff₀ ε0]; linarith
      calc _ ≤ 2 * A₀ * ((T₂ + 1) * N) * (e / r') ^ (2 * (1 + 1)) := by gcongr
        _ = 2 * A₀ * (T₂ + 1) / (N * r' ^ 4) := by rw [k1]; field_simp
        _ ≤ ε / 4 := by rw [div_le_iff₀ k2]; linarith
    have ch : μ.real {z | trunc (reg h q₀ m r' R e) (q₀, 0) z ≠ z} ≤ ε / 4 := by
      refine le_trans (measureReal_mono ?_) out
      exact fun z hz k => hz (trunc_eq k)
    rw [hη] at hQ₂ no
    obtain ⟨Q, hQ, b⟩ := late (ρ := ν.prod (stdGaussian E)) mF mG mt ch no hQ₂ mU far₃
    refine ⟨Q, hQ, ?_⟩
    rw [← hN']; linarith
  have all : ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
      (∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → ∀ k : ℕ, (C₃ + 2 * C₂ + 1 / log 2) * t * Fintype.card ι ≤ k →
        Close (Fintype.card ι) ε ((paths μ ν).map fun o => run (safe g h γ q₀ r') o.1 o.2 k) μs) ∧
      (∃ k₀ : ℕ, ∀ k, k₀ ≤ k → Close (Fintype.card ι) ε ((paths μ ν).map fun o => run (safe g h γ q₀ r') o.1 o.2 k) μs) := fun μ _ => by
    constructor
    · -- a start with bounded fourth moments
      intro hμ k k0
      rw [← hN'] at k0 hμ
      have k1 : C₃ * t * N + T₂ * N + 1 ≤ k := by
        refine le_trans ?_ k0
        calc C₃ * t * N + T₂ * N + 1 ≤ C₃ * t * N + 2 * C₂ * t * N + 1 / log 2 * t * N := by
              have k3 : 1 * 1 ≤ 1 / log 2 * t * N := mul_le_mul T1 n1 zero_le_one (by positivity)
              have k4 : T₂ * N ≤ 2 * C₂ * t * N := by gcongr
              linarith
          _ = _ := by ring
      have s0 : 0 ≤ C₃ * t * N := by positivity
      have jk : j ≤ k := by
        have : (j : ℝ) ≤ k := by linarith
        exact_mod_cast this
      obtain ⟨i, rfl⟩ : ∃ i, k = i + j := ⟨k - j, by omega⟩
      rw [Nat.cast_add] at k1
      refine close μ R R2 ?_ i ?_
      · rw [he]
        exact reg_out n0 ε0 C00 R1 (by rw [hR]; linarith) r'0.le (by linarith) (by rw [hN']; exact hq) μ hμ
      · rw [hR, e2]
        exact lat ε ε0 ε1 N n0 (by rw [← e2]; linarith) i (by rw [← ht]; linarith)
    · -- any other start: after one step the state is in the ball
      obtain ⟨μ₁, hμ₁⟩ : ∃ μ₁, μ₁ = (paths μ ν).map fun o => run (safe g h γ q₀ r') o.1 o.2 1 := ⟨_, rfl⟩
      have m1 : Measurable fun o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) => run (safe g h γ q₀ r') o.1 o.2 1 := GelRun.run_joint mG 1
      have p1 : IsProbabilityMeasure μ₁ := by rw [hμ₁]; exact (isProbabilityMeasure_map_iff m1.aemeasurable).mpr inferInstance
      have in1 : μ₁.real (ball h q₀ r')ᶜ = 0 := by
        rw [hμ₁, map_measureReal_apply m1 (ball_meas h q₀ r').compl]
        have : (fun o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) => run (safe g h γ q₀ r') o.1 o.2 1) ⁻¹' (ball h q₀ r')ᶜ = ∅ := by
          ext o
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
          exact gd_mem (mode_mem h q₀ r'0.le) _ _ _
        rw [this, measureReal_empty]
      obtain ⟨R', hR', far⟩ := spread μ₁ (f := fun z : E × E => max (‖mid h z - m‖ / e) ‖z.2‖) (((mid_cont h m).measurable.div_const e).max continuous_snd.norm.measurable)
        (show 0 < ε / 4 by positivity) C₀
      have far' : μ₁.real (reg h q₀ m r' R' e)ᶜ ≤ ε / 4 := by
        calc _ ≤ μ₁.real ((ball h q₀ r')ᶜ ∪ {z | R' < max (‖mid h z - m‖ / e) ‖z.2‖}) := measureReal_mono fun z hz => by
              by_cases k : z ∈ ball h q₀ r'
              · right
                by_contra x
                have x' : max (‖mid h z - m‖ / e) ‖z.2‖ ≤ R' := not_lt.mp x
                exact hz ⟨k, (div_le_iff₀ e0).mp ((le_max_left _ _).trans x'), (le_max_right _ _).trans x'⟩
              · left; exact k
          _ ≤ μ₁.real (ball h q₀ r')ᶜ + μ₁.real {z | R' < max (‖mid h z - m‖ / e) ‖z.2‖} := measureReal_union_le _ _
          _ ≤ _ := by rw [in1, zero_add]; exact far
      have b1 : 1 - a * e ^ 2 < 1 := by have : 0 < a * e ^ 2 := by positivity
                                        linarith
      have X0 : 0 < (1 + R') ^ (4 * (1 + 1)) := pow_pos (by linarith) _
      obtain ⟨i₀, hi₀⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (1 + R') ^ (4 * (1 + 1)) by positivity) b1
      refine ⟨1 + (i₀ + j), fun k hk => ?_⟩
      obtain ⟨i, hi, rfl⟩ : ∃ i, i₀ ≤ i ∧ k = 1 + (i + j) := ⟨k - 1 - j, by omega, by omega⟩
      have k1 : (1 + R') ^ (4 * (1 + 1)) * (1 - a * e ^ 2) ^ i ≤ 1 := by
        have k2 := (pow_le_pow_of_le_one b0 b1.le hi).trans hi₀.le
        rwa [le_div_iff₀ X0, mul_comm] at k2
      have := close μ₁ R' hR' far' i k1
      rw [hμ₁] at this
      have la := law_add (ρ := ν.prod (stdGaussian E)) mG μ 1 (i + j)
      unfold paths at this ⊢
      rw [la] at this
      exact this
  -- the stationary law of the algorithm with the safeguard
  obtain ⟨μ₁, p₁, inv₁, uni₁⟩ := BigLongStat.stat Q (RefreshExpansion.cs_pos (γ0.trans_le g1) Q.h0) ν hν r'0 mF (fun z hz w => agree z (ball_sub hq2 hz) w)
  have cl₁ : Close (Fintype.card ι) ε μ₁ μs := by
    obtain ⟨k₀, hk⟩ := (all μ₁).2
    have := hk k₀ le_rfl
    rwa [show (paths μ₁ ν).map (fun o => run (safe g h γ q₀ r') o.1 o.2 k₀) = μ₁ from still mG μ₁ inv₁ k₀] at this
  have st := And.intro p₁ (And.intro inv₁ (And.intro uni₁ cl₁))
  exact ⟨ever_of W p inv all st, fun x => ever_of (W' x) p inv all st, fun x => ever_of (W'' x) p inv all st⟩

end RTS.BigLongEver
