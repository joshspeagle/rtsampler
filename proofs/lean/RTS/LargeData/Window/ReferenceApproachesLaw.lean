import RTS.LargeData.Window.ReferenceNoiseRate
import RTS.LargeData.Window.PosteriorUnitsStart
import RTS.LargeData.Window.ReferenceFullRank

/-!
# The reference chain approaches its stationary law (paper: `thm:large-data`)

The reference chain has the Gaussian target `N(m, (N H)⁻¹)` and the errors of the scores at one point near the mode. With steps `h = β / N` it has one stationary law. After `C log (1 / ε) N`
steps its position has a coupling with this law in which the distance times `√N` is less than `ε`, except with probability `ε`. The constant `C` depends only on the constants of the data set, the bounds of `β` and of
the friction, and the start.

* `cov_scale`: from `N H` to `H`.
* `inv_form_le`: the quadratic form of the inverse of `H` is at most `|u|² / l`.
* `time_log`: the number of time units for the accuracy `ε`, of the order `log (1 / ε)`.
* `ref_rate`: the statement above, with the covariance of the stationary law between `0.514` and `a₁` times `(N H)⁻¹`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigWinRef

open BigDefs BigDataBall BigWinNoise BigWinStart BigWinRate CutSharp AlgoTwo BatchVar DampCov NoiseLimit HalvesRule RateTransport GsrForm GsrStep GsrCore GsrMain
open ChainStep (mid)

section forms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- From the target `N(m, (N H)⁻¹)` to the shape `H⁻¹` in the units of the posterior. -/
theorem cov_scale {H : E →L[ℝ] E} {N a' a : ℝ} (N0 : 0 < N) {V : E → ℝ}
    (h : ∃ I : E →L[ℝ] E, (∀ x, (N • H) (I x) = x) ∧ ∀ y, a' * ⟪y, I y⟫ ≤ V y ∧ V y ≤ a * ⟪y, I y⟫) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ y, a' * ⟪y, I y⟫ ≤ N * V y ∧ N * V y ≤ a * ⟪y, I y⟫ := by
  obtain ⟨I, HI, b⟩ := h
  have e : ∀ y, ⟪y, (N • I) y⟫ = N * ⟪y, I y⟫ := fun y => by
    change ⟪y, N • I y⟫ = _
    rw [real_inner_smul_right]
  refine ⟨N • I, fun x => ?_, fun y => ?_⟩
  · have : N • H (I x) = x := HI x
    change H (N • I x) = x
    rw [map_smul, this]
  · rw [e]
    have := b y
    constructor <;> nlinarith

/-- The quadratic form of the inverse. -/
theorem inv_form_le {H I : E →L[ℝ] E} {l : ℝ} (l0 : 0 < l) (low : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (HI : ∀ x, H (I x) = x) (u : E) : ⟪u, I u⟫ ≤ 1 / l * ‖u‖ ^ 2 := by
  have a := low (I u)
  rw [HI] at a
  have b := real_inner_le_norm u (I u)
  have c : 0 ≤ (l * ‖I u‖ - ‖u‖) ^ 2 := sq_nonneg _
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ l0]
  nlinarith [mul_le_mul_of_nonneg_left a l0.le, mul_le_mul_of_nonneg_left b l0.le]

end forms

/-- **The number of time units.** The bound `A exp (-R t)` of the distance is at most `ε` after `t = (3 + 2 A) / R * log (1 / ε)` time units. The factor `ε⁻²` comes from Markov's inequality. -/
theorem time_log {A R ε : ℝ} (A0 : 0 ≤ A) (R0 : 0 < R) (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 2) : A / ε ^ 2 * exp (-(R * ((3 + 2 * A) / R * log (1 / ε)))) ≤ ε := by
  obtain ⟨s, hs⟩ : ∃ s, s = log (1 / ε) := ⟨_, rfl⟩
  have e1 : exp (-s) = ε := by rw [hs, one_div, log_inv, neg_neg, exp_log ε0]
  have s1 : 1 / 2 ≤ s := by
    have a : log 2 ≤ log (1 / ε) := log_le_log (by norm_num) (by rw [le_div_iff₀ ε0]; linarith)
    rw [← hs] at a; linarith [log_two_gt_d9]
  rw [← hs]
  have e2 : -(R * ((3 + 2 * A) / R * s)) = ((3 : ℕ) : ℝ) * (-s) + -(2 * A * s) := by push_cast; field_simp; ring
  rw [e2, exp_add, exp_nat_mul, e1, exp_neg]
  have b : A ≤ exp (2 * A * s) := by nlinarith [add_one_le_exp (2 * A * s)]
  calc A / ε ^ 2 * (ε ^ 3 * (exp (2 * A * s))⁻¹) = ε * (A / exp (2 * A * s)) := by field_simp
    _ ≤ ε * 1 := by gcongr; exact (div_le_one (exp_pos _)).mpr b
    _ = ε := mul_one ε

universe u v

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **The approach of the reference chain to its stationary law, uniformly for all large data sets.** The bound `a₁` of the covariance and the constant `C` come before the
data set. The accuracy `ε` is reached after `C log (1 / ε)` time units of `N` steps. The first conclusion is the condition of `thm:step-rule` on the curvature. -/
theorem ref_rate (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ} (κ1 : 1 ≤ κ) (l0 : 0 < l) (ς0 : 0 < ς) (r0 : 0 < r) (β0 : 0 < β₀)
    (β01 : β₀ ≤ β₁) (γ0 : 0 < γ₀) (γ01 : γ₀ ≤ γ₁) : ∃ a₁ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ {ι : Type u} [Fintype ι]
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r →
    ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = pp (pr (unif ι)) b) →
    ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → γ₀ ≤ γ → γ ≤ γ₁ → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ →
      (∀ x, h ^ 2 * ⟪((Fintype.card ι : ℝ) • H) x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) ∧ ∃ μs : Measure (E × E), Fin2 m μs ∧
        Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ∘ₘ μs = μs ∧
        (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ∘ₘ μ' = μ' → μ' = μs) ∧
        (∀ y, ∫ o, ⟪y, o.1⟫ ∂μs = ⟪y, m⟫) ∧
        (∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ y, 0.514 * ⟪y, I y⟫ ≤ Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ∧
          Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ≤ a₁ * ⟪y, I y⟫) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ k : ℕ, C * log (1 / ε) * Fintype.card ι ≤ k → ∃ Q ∈ Cpl μs ((Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ^ k : Kernel _ _) ∘ₘ μ),
          Q.real {o | ε ≤ √(Fintype.card ι) * ‖o.1.1 - o.2.1‖} ≤ ε := by
  have κ0 : 0 < κ := zero_lt_one.trans_le κ1
  have β10 : 0 < β₁ := β0.trans_le β01
  have γ10 : 0 < γ₁ := γ0.trans_le γ01
  obtain ⟨α, L, α0, L0, N₁, N1, noise⟩ := noise_start.{u, v} (E := E) (l := l) hN κ1 ς0 r0 β0 β01 C₀
  -- the constants
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = 1.485 * (1 + L / α) := ⟨_, rfl⟩
  have a10 : 1 ≤ a₁ := by have : 0 ≤ L / α := by positivity
                          rw [ha₁]; linarith
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁, Q₁ = 2 * γ₁ / (β₀ * l) := ⟨_, rfl⟩
  have Q10 : 0 < Q₁ := by rw [hQ₁]; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = γ₀ * β₀ / (4.375 + 2.5 * Q₁) := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = (2 * κ + κ * β₁ ^ 2 / 2 + 5 / 3) * (2 + max C₀ 0) := ⟨_, rfl⟩
  have D00 : 0 ≤ D₀ := by have := le_max_right C₀ 0
                          rw [hD₀]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = Module.finrank ℝ E * ((1.1 + 0.4 * Q₁) * (1 / l) * (5 / 3 * a₁ + D₀)) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨a₁, (3 + 2 * A) / R, by positivity, N₁ + ⌈2 * γ₁ * β₁ + κ * β₁ ^ 2 / 0.16⌉₊, by omega, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν h γ h1 h2 g1 g2 μ _ mom
  obtain ⟨N, hNN⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  have card0 : 0 < Fintype.card ι := by omega
  have t2 : 0 ≤ 2 * γ₁ * β₁ := by positivity
  have t3 : 0 ≤ κ * β₁ ^ 2 / 0.16 := by positivity
  have N1' : 1 ≤ N := by rw [hNN]; exact_mod_cast card0
  have N0 : 0 < N := by linarith
  have big : 2 * γ₁ * β₁ + κ * β₁ ^ 2 / 0.16 ≤ N := (Nat.le_ceil _).trans (by rw [hNN]; exact_mod_cast (by omega))
  obtain ⟨n1, n2⟩ := noise (by omega) D q₀ hq h h1 h2
  rw [← hNN] at hq h1 h2 mom ⊢
  have h0 : 0 < h := (mul_pos_iff_of_pos_left N0).mp (β0.trans_le h1)
  have γp : 0 < γ := γ0.trans_le g1
  have w0 := unif_nonneg (ι := ι)
  have w1 := unif_sum (ι := ι) card0
  have hξ := err_mean card0 g q₀
  have cur : ∀ x, h ^ 2 * ⟪(N • H) x, x⟫ ≤ 0.16 * ‖x‖ ^ 2 := curv D N0 h0.le h2 (by
    have : κ * β₁ ^ 2 / 0.16 ≤ N := by linarith
    rw [div_le_iff₀ (by norm_num)] at this; linarith)
  refine ⟨cur, ?_⟩
  have sH := symm_N D N
  have low := low_N D N0.le
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  have hS : ∀ e, ⟪Cv (unif ι) (fun i => err g i q₀) e, e⟫ ≤ ‖Cv (unif ι) (fun i => err g i q₀)‖ * ‖e‖ ^ 2 := fun e => by
    refine (real_inner_le_norm _ _).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  obtain ⟨I, V, dat, Γ, b1, lim⟩ := algo_full (m := m) (z := 3 / 2) (g := 0.16) (a := a₁) w0 w1 hξ hN sH (mul_pos N0 l0) low h0 γp (by norm_num) le_rfl
    (by norm_num) le_rfl cur hS (norm_nonneg _) (Half.top T.p0 T.p1) α0 n1 a10 (by
      have e : 1 + exc J (unif ι) (fun i => err g i q₀) h / α ≤ 1 + L / α := by gcongr
      have k : 1 ≤ 1.485 * (1 - 3 / 16 * Gu (3 / 2) (19 / 16 * (3 / 2) + 0.16)) := by unfold Gu; norm_num
      have p : 0 ≤ 1 + L / α := by positivity
      rw [ha₁]; nlinarith)
  obtain ⟨μs, f2, inv, uni, mean, cov, cpl⟩ := stat_core (n := nv (av fun i => err g i q₀)) (m := m) (ν := ν) (a' := 0.514) dat hν T.noise_mean
    (zero_le_one.trans a10) (fun z => ⟨le_trans (mul_le_mul_of_nonneg_right (by unfold WarmBounds.lo WarmBounds.uu; norm_num) (dat.st.Gs_nonneg z)) (b1 z).1, (b1 z).2⟩) lim
  rw [← Pg_eq hN] at inv uni cpl
  have en := start_energy (m := m) (C₀ := C₀) N1' h0.le h2 κ0.le (top_form D) mom
  rw [← hD₀] at en
  refine ⟨μs, f2, inv, uni, mean, cov_scale N0 ⟨I, dat.st.HJ, cov⟩, fun ε ε0 ε1 k hk => ?_⟩
  obtain ⟨Q, hQ, far⟩ := cpl μ D₀ (start_fin2 (mul_pos N0 l0) low en) D00 en k
  refine ⟨Q, hQ, ?_⟩
  have pμ : IsProbabilityMeasure μs := f2.1
  have pQ : IsProbabilityMeasure Q := cpl_prob hQ
  obtain ⟨α', hα'⟩ : ∃ α', α' = 19 / 32 * min (h ^ 2 * ‖Cv (unif ι) (fun i => err g i q₀)‖ / (2 * Fintype.card J)) (3 / 2) := ⟨_, rfl⟩
  have α'0 : 0 ≤ α' := by rw [hα']; positivity
  have α'1 : α' ≤ 1 := by
    have := min_le_right (h ^ 2 * ‖Cv (unif ι) (fun i => err g i q₀)‖ / (2 * Fintype.card J)) (3 / 2)
    rw [hα']; linarith
  rw [← hα'] at far
  obtain ⟨q0, q1, r1, r2⟩ := rate_low (N := N) (h := h) (α := α') N0 l0 β0 γ0 h1 h2 g1 g2 α'0 α'1 (by linarith)
  rw [← hQ₁] at q1 r1
  rw [← hR] at r1
  have pw := pow_exp N0 R0.le r1 r2 hk
  have pw0 : 0 ≤ (1 - rg h (exp (-γ * h)) α' (N * l)) ^ k := pow_nonneg (by linarith) k
  obtain ⟨K, hK⟩ : ∃ K, K = kap h (exp (-γ * h)) α' (N * l) * (1 - rg h (exp (-γ * h)) α' (N * l)) ^ k * (1 / (N * l)) * (5 / 3 * a₁ + D₀) := ⟨_, rfl⟩
  have kp : 0 ≤ kap h (exp (-γ * h)) α' (N * l) := by unfold kap; positivity
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have F := far_le (Q := Q) (ε := ε) N0 K0 ε0 fun u => (far u).trans (ENNReal.ofReal_le_ofReal (by
    have := inv_form_le (mul_pos N0 l0) low dat.st.HJ u
    calc _ ≤ kap h (exp (-γ * h)) α' (N * l) * (1 - rg h (exp (-γ * h)) α' (N * l)) ^ k * (1 / (N * l) * ‖u‖ ^ 2) * (5 / 3 * a₁ + D₀) := by gcongr
      _ = _ := by rw [hK]; ring))
  refine F.trans (le_trans ?_ (time_log A0 R0 ε0 ε1))
  calc N * (Module.finrank ℝ E * K) / ε ^ 2 = Module.finrank ℝ E * (kap h (exp (-γ * h)) α' (N * l) * (1 / l) * (5 / 3 * a₁ + D₀)) / ε ^ 2 *
        (1 - rg h (exp (-γ * h)) α' (N * l)) ^ k := by rw [hK]; field_simp
    _ ≤ A / ε ^ 2 * exp (-(R * ((3 + 2 * A) / R * log (1 / ε)))) := by
        have : kap h (exp (-γ * h)) α' (N * l) ≤ 1.1 + 0.4 * Q₁ := by unfold kap; linarith
        exact mul_le_mul (by rw [hA]; gcongr) pw pw0 (by positivity)

end RTS.BigWinRef
