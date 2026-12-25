import RTS.Cost.CostLaw.BatchDampingCost
import RTS.Cost.CostLaw.EffectiveSampleCost
import RTS.Directional.StepRule.TwoHalvesDamping

/-!
# The cost law of the algorithm with the damping from two halves of the batch (paper: `thm:cost-law`)

`halves_law` is the law for two independent halves with a cut. `Law` is the statement for `CutSharp.algo2`, the algorithm as it
is run, with the refresh, from every start with finite second moments, for the average of the recorded positions and for the
average of the midpoints. In datum-gradients for one effective sample along `u`, the cost lies between
`unit C u + 0.707 λ unit 1 u` and `f unit C u + λ unit 1 u`, where `C` is the covariance of the score of one datum and `λ` is
the part of the refresh. `algo2_step_rule` has `f = 1.361` under the condition of the step rule, `algo2_moments` has a smaller
`f` from the fourth moments of the scores, and `algo2_small` has `f = 1 + ρ h²`. `Law` contains the sum over uncorrelated
coordinates and the worst direction. The lower bounds are `CostLaw.needed` and `CostLaw.needed_unit`. -/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.CostHalves

open DampCov (Gs Step ee chi)
open CutRule (diag diag_norm)
open AlgoTwo (eb ev ev_nonneg spec)
open CutSharp
open CostStep (Data loss rate rr cc)
open CostStep.Data (nu)
open CostLinear (Fin3 to_average)
open CostLaw (unit)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {R : Ω → E →L[ℝ] E} {v : Ω → E} {ω h : ℝ}

/-! ### The spread of the damping -/

/-- The cut lowers the size of the estimate. -/
theorem cutm_norm (ω0 : 0 ≤ ω) {R : E →L[ℝ] E} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (R0 : ∀ x, 0 ≤ ⟪R x, x⟫)
    (e : E) : ‖cutm ω R e‖ ^ 2 ≤ ‖R e‖ ^ 2 := by
  rw [← spec sR e, cutm, diag_norm, diag_norm]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have := ev_nonneg sR R0 i
  exact pow_le_pow_left₀ (le_min this ω0) (min_le_left _ _) 2

/-- The variance of the average of the two estimates, compared with the noise of the score through the second moments of the
estimate. -/
theorem spread (T : Half μ R v h) (ω0 : 0 < ω) {σ : ℝ} (sq : ∀ e, ∑ a, μ a * ‖R a e‖ ^ 2 ≤ σ * ∑ a, μ a * ⟪R a e, e⟫) (e : E) :
    U (pp μ) (fun b => cutm ω (R b.1)) (fun b => cutm ω (R b.2)) (Cm μ R ω) e ≤ σ / 2 * ∑ a, μ a * ⟪R a e, e⟫ := by
  have P := T.pair ω0
  obtain ⟨y, hy⟩ : ∃ y, y = Cm μ R ω e := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Ω → E, f = fun a => cutm ω (R a) e := ⟨_, rfl⟩
  have m : ∑ a, μ a • f a = y := by rw [hy, Cm_apply, hf]
  have one : ∑ a, μ a * ‖f a - y‖ ^ 2 ≤ ∑ a, μ a * ‖R a e‖ ^ 2 := by
    have k : ∀ a, μ a * ‖f a - y‖ ^ 2 = μ a * ‖f a‖ ^ 2 - 2 * ⟪μ a • f a, y⟫ + μ a * ‖y‖ ^ 2 := fun a => by
      rw [norm_sub_sq_real, real_inner_smul_left]; ring
    simp only [k]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, m, ← sum_mul, T.p1, real_inner_self_eq_norm_sq]
    have : ∑ a, μ a * ‖f a‖ ^ 2 ≤ ∑ a, μ a * ‖R a e‖ ^ 2 := sum_le_sum fun a _ => by
      rw [hf]; exact mul_le_mul_of_nonneg_left (cutm_norm ω0.le (T.sym a) (T.nn a) e) (T.p0 a)
    linarith [sq_nonneg ‖y‖]
  rw [P.split]
  have e1 : ∑ b : Ω × Ω, pp μ b * ‖cutm ω (R b.1) e - Cm μ R ω e‖ ^ 2 = ∑ a, μ a * ‖f a - y‖ ^ 2 := by
    rw [Fintype.sum_prod_type, hf, hy]
    refine sum_congr rfl fun a _ => ?_
    simp only [pp]
    rw [← sum_mul, ← mul_sum, T.p1, mul_one]
  have e2 : ∑ b : Ω × Ω, pp μ b * ‖cutm ω (R b.2) e - Cm μ R ω e‖ ^ 2 = ∑ a, μ a * ‖f a - y‖ ^ 2 := by
    rw [Fintype.sum_prod_type, sum_comm, hf, hy]
    refine sum_congr rfl fun a _ => ?_
    simp only [pp]
    rw [← sum_mul, ← sum_mul, T.p1, one_mul]
  rw [e1, e2]
  have := sq e
  linarith

/-- The variance of the average is at most `ω / 2` times the noise of the score. -/
theorem spread_cut (T : Half μ R v h) (ω0 : 0 < ω) (e : E) :
    U (pp μ) (fun b => cutm ω (R b.1)) (fun b => cutm ω (R b.2)) (Cm μ R ω) e ≤ ω / 2 * ∑ a, μ a * ⟪R a e, e⟫ :=
  ((T.pair ω0).U_le e).trans (mul_le_mul_of_nonneg_left (T.below e) (by linarith))

/-! ### The law for two halves -/

variable [MeasurableSpace E] [BorelSpace E] {H : E →L[ℝ] E} {m : E} {c s q z g a t L ζ : ℝ}

/-- The law of the state and the sum of the centered points after `k` steps with the damping from two halves. The points are the
midpoints for `mid = true` and the positions after each step for `mid = false`. -/
noncomputable def sums (mid : Bool) (μ : Ω → ℝ) (R : Ω → E →L[ℝ] E) (v : Ω → E) (ω : ℝ) (H : E →L[ℝ] E) (m : E) (h c s : ℝ)
    (X : Measure ((E × E) × E)) (k : ℕ) : Measure ((E × E) × E) :=
  CostLinear.law (pp μ) (fun b => CostStep.stpB mid H (Ks (fun b => cutm ω (R b.1)) (fun b =>
      cutm ω (R b.2)) b) m h c s (nv v b)) X k

/-- **`thm:cost-law`(i) for two halves.** The sum of `k` points along `u` has the variance `k r` up to `C (√k + 1)`, from every
start. The number `r` is the variance of the score error plus the part of the refresh, up to the spread of the damping. `L` is
the noise that the cut removes. -/
theorem halves_law (T : Half μ R v h) (ω0 : 0 < ω) (ω8 : ω ≤ 8) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (h0 : 0 < h) (cs1 : c ^ 2 + s ^ 2 = 1) (c0 : 0 ≤ c) (hd : s ≠ 0 ∨ ∀ e, e ≠ 0 → 0 < ⟪Cm μ R ω e, e⟫)
    (hz : ∀ e, ⟪Cm μ R ω e, e⟫ ≤ z * ‖e‖ ^ 2) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (hq : q = (1 + ω / 8) * z + g)
        (q0 : 0 < q) (q4 : q < 4)
    (lo : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ t * ⟪Cm μ R ω e, e⟫ + L * ‖e‖ ^ 2) (a1 : 1 ≤ a) (t0 : 0 < t) (L0 : 0 ≤ L)
    (ha : t ≤ a * (1 - ω / 8 * Gu ω q)) (hL : L * (1 + c) ≤ 4 * (1 - q / 4) ^ 2 * (1 - c) * (a - 1))
    (var : ∀ e, U (pp μ) (fun b => cutm ω (R b.1)) (fun b => cutm ω (R b.2)) (Cm μ R ω) e ≤ ζ * ∑ a, μ a * ⟪R a e, e⟫) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ r : Bool → E → ℝ,
      (∀ mid u, ∑ b, pp μ b * ⟪I u, nv v b⟫ ^ 2 + (1 - q / 4) ^ 2 * ((2 * s / (h * (1 + c))) ^ 2 * ‖I u‖ ^ 2) ≤ r mid u ∧
        r mid u ≤ (1 + a * ((Gu ω q + 1) / 4 * ζ)) * ∑ b, pp μ b * ⟪I u, nv v b⟫ ^ 2 + (2 * s / (h * (1 + c))) ^ 2 * ‖I u‖ ^ 2) ∧
      ∀ mid X, Fin3 m X → ∀ u, ∃ C, 0 ≤ C ∧ ∀ k : ℕ, |∫ x, ⟪u, x.2⟫ ∂sums mid μ R v ω H m h c s X k| ≤ C ∧
        |∫ x, ⟪u, x.2⟫ ^ 2 ∂sums mid μ R v ω H m h c s X k - k * r mid u| ≤ C * (√k + 1) := by
  have P := T.pair ω0
  have C0 := P.A_nonneg
  have r1 : 0 < 1 - q / 4 := by linarith
  have e4 : ω / 2 / 4 = ω / 8 := by ring
  have pos : 0 < 1 - ω / 8 * Gu ω q := by
    by_contra k
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a) (not_lt.mp k)
    linarith
  obtain ⟨I, V, S0⟩ := NoiseLimit.mk (p := pp μ) (Zb := fun b : Ω × Ω => Xm (cutm ω (R b.1)) (cutm ω (R b.2)))
    (Z := XM (pp μ) (fun b => cutm ω (R b.1)) fun b => cutm ω (R b.2)) (H := H) (h := h) (c := c) (s := s)
        (q := q) P.p0 P.p1 sH posH h0 cs1
    (fun e => (XM_apply e).symm) P.sym (fun e => by rw [form P]; linarith [C0 e, P.U_nonneg e]) q0
    (fun x => by
      rw [form P, hq]
      have k0 := P.U_le x
      have k1 := mul_le_mul_of_nonneg_left (hz x) (by linarith : 0 ≤ 1 + ω / 8)
      have k2 := hH x
      linarith) q4
  obtain ⟨A, hA⟩ : ∃ A, A = ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • XM (pp μ) (fun b => cutm ω (R b.1)) fun b =>
      cutm ω (R b.2) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = Ks (fun b : Ω × Ω => cutm ω (R b.1)) fun b => cutm ω (R b.2) := ⟨_, rfl⟩
  have S1 : Step (pp μ) K A H I V h c s q := by rw [hA, hK]; exact S0
  have S : Data (pp μ) K (fun _ => 0) (nv v) A H I V h c s q := Data.zeroCurv S1 T.noise_mean
  have bal := balance P ω8 q4 q0 (by linarith : 0 ≤ ω / 2) P.U_le
  rw [e4, ← hA, ← hK] at bal
  -- the loss
  have low : ∀ e, (1 - ω / 8 * Gu ω q) * ⟪Cm μ R ω e, e⟫ ≤ loss (pp μ) K (fun _ => 0) A I V h e := fun e =>
      (bal e).1.trans (S.loss_low e)
  have l0 : ∀ e, 0 ≤ loss (pp μ) K (fun _ => 0) A I V h e := fun e => (mul_nonneg pos.le (C0 e)).trans (low e)
  have lt : ∀ z, z ≠ 0 → CostDecay.Op (pp μ) (fun b => CostStep.TT (H + (fun _ => 0) b) (K b) h c)
      (CostDecay.Op (pp μ) (fun b => CostStep.TT (H + (fun _ => 0) b) (K b) h c) (Gs I V)) z < Gs I V z := by
    by_cases hs : s = 0
    · have c1 : 0 < c := by
        rcases c0.eq_or_lt with k | k
        · rw [← k, hs] at cs1; norm_num at cs1
        · exact k
      exact S.lt_noise c1 fun e he => (mul_pos pos ((hd.resolve_left (not_not.mpr hs)) e he)).trans_le (low e)
    · exact S.lt_refresh l0 hs
  obtain ⟨Γ, g1, g2, g3, g4, -⟩ := S.limit c0 l0 lt
  have nuE : ∀ e, nu (pp μ) (nv v) h e = ∑ a, μ a * ⟪R a e, e⟫ := fun e => T.noise_cov e
  have up := g4 a L a1 L0 (fun e => by
    rw [nuE]
    have k1 := mul_le_mul_of_nonneg_left (low e) (by linarith : 0 ≤ a)
    have k2 := mul_le_mul_of_nonneg_right ha (C0 e)
    have k3 := lo e
    linarith) hL
  have gu : 0 < Gu ω q + 1 := by unfold Gu; rw [sub_add_cancel]; positivity
  have chi_le : ∀ e, chi (pp μ) K A e / (1 - q / 4) ≤ (Gu ω q + 1) / 4 * ζ * nu (pp μ) (nv v) h e := fun e => by
    have k1 := (P.error ω8 e).2
    rw [← chi_eq, ← hA, ← hK] at k1
    have k2 := mul_le_mul_of_nonneg_left (var e) (by positivity : 0 ≤ (1 + ω / 8) ^ 2)
    rw [nuE, div_le_iff₀ r1]
    have k4 : (Gu ω q + 1) / 4 * ζ * (∑ a, μ a * ⟪R a e, e⟫) * (1 - q / 4) = (1 + ω / 8) ^ 2 *
        (ζ * ∑ a, μ a * ⟪R a e, e⟫) / 4 := by
      unfold Gu; field_simp; ring
    rw [k4]; linarith
  have c1 : 1 + c ≠ 0 := by linarith
  have dd : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ := fun e => by
    have := S.loss_up e
    have k : 0 ≤ chi (pp μ) K A e := sum_nonneg fun b _ => mul_nonneg (P.p0 b) (sq_nonneg _)
    linarith [l0 e]
  refine ⟨I, S0.HJ, fun mid => rate (CostStep.ob mid) (pp μ) K (fun _ => 0) (nv v) A I h c s Γ, fun mid u => ?_,
      fun mid X hX u => ?_⟩
  · obtain ⟨N, hN⟩ : ∃ N, N = ∑ b, pp μ b * ⟪I u, nv v b⟫ ^ 2 := ⟨_, rfl⟩
    have nN : nu (pp μ) (nv v) h (I u) = h ^ 2 * N := by
      rw [hN, nu, mul_sum]; exact sum_congr rfl fun b _ => by ring
    have e1 : ∀ b, ((-((fun _ => 0 : Ω × Ω → E →L[ℝ] E) b (I u)), h⁻¹ • (K b (I u) - A (I u)) -
        (h / 2) • (fun _ => 0 : Ω × Ω → E →L[ℝ] E) b (I u)) : E × E) =
        (0, h⁻¹ • (K b (I u) - A (I u))) := fun b => by simp
    have t1 : 0 ≤ ∑ b, pp μ b * Γ (0, h⁻¹ • (K b (I u) - A (I u))) := sum_nonneg fun b _ => mul_nonneg (P.p0 b) (g2 _)
    have t2 : ∑ b, pp μ b * Γ (0, h⁻¹ • (K b (I u) - A (I u))) ≤ a * ((Gu ω q + 1) / 4 * ζ) * N := by
      have k : ∀ b, pp μ b * Γ (0, h⁻¹ • (K b (I u) - A (I u))) ≤ a * (h⁻¹ ^ 2 / (1 - q / 4)) *
          (pp μ b * ‖K b (I u) - A (I u)‖ ^ 2) := fun b => by
        have k1 := up (0, h⁻¹ • (K b (I u) - A (I u)))
        have k2 : Gs I V (0, h⁻¹ • (K b (I u) - A (I u))) ≤ h⁻¹ ^ 2 / (1 - q / 4) * ‖K b (I u) - A (I u)‖ ^ 2 := by
          have := S1.V_le (h⁻¹ • (K b (I u) - A (I u)))
          rw [norm_smul, mul_pow, norm_eq_abs, sq_abs] at this
          simp only [Gs, inner_zero_left, zero_add]
          rw [div_mul_eq_mul_div, le_div_iff₀ r1]; linarith
        have k3 := mul_le_mul_of_nonneg_left (k1.trans (mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ a))) (P.p0 b)
        linarith
      refine (sum_le_sum fun b _ => k b).trans ?_
      rw [← mul_sum]
      have k1 := chi_le (I u)
      rw [nN] at k1
      have k2 : h⁻¹ ^ 2 * h ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0.ne', one_pow]
      have k3 := mul_le_mul_of_nonneg_left k1 (mul_nonneg (by linarith : 0 ≤ a) (sq_nonneg h⁻¹))
      calc _ = a * h⁻¹ ^ 2 * (chi (pp μ) K A (I u) / (1 - q / 4)) := by rw [chi]; ring
        _ ≤ _ := k3
        _ = a * ((Gu ω q + 1) / 4 * ζ) * N * (h⁻¹ ^ 2 * h ^ 2) := by ring
        _ = _ := by rw [k2, mul_one]
    have o0 := CostStep.ob_nonneg mid
    have o1 := CostStep.ob_le mid
    have r0 : 0 ≤ (1 - CostStep.ob mid) * (h ^ 2 / 2) := mul_nonneg (by linarith) (by positivity)
    have r2 : (1 - CostStep.ob mid) * (h ^ 2 / 2) ≤ h ^ 2 / 2 := mul_le_of_le_one_left (by positivity) (by linarith)
    have b1 := mul_le_mul_of_nonneg_left (S.half_low r2 (I u)) (sq_nonneg (s / (h * (1 + c))))
    have b2 := mul_le_mul_of_nonneg_left (S.half_up dd r0 r2 (I u)) (sq_nonneg (s / (h * (1 + c))))
    rw [S0.HJ] at b1 b2
    have b3 : (2 * s / (h * (1 + c))) ^ 2 = 4 * (s / (h * (1 + c))) ^ 2 := by ring
    simp only [rate, e1]
    rw [← hN, b3]
    constructor <;> linarith
  · obtain ⟨C, C1, hC⟩ := S.cost_both l0 lt c1 g1 g2 g3 mid hX u
    refine ⟨C, C1, fun k => ?_⟩
    have := hC k
    simp only [add_zero] at this
    rw [hK] at this ⊢
    exact this

/-! ### Costs in datum-gradients -/

section units

variable {C I : E →L[ℝ] E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unit_one (u : E) : unit I (ContinuousLinearMap.id ℝ E) u = ‖I u‖ ^ 2 / ⟪u, I u⟫ := by
  rw [unit]; change ⟪I u, I u⟫ / _ = _; rw [real_inner_self_eq_norm_sq]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `thm:cost-law`(iii), the sum over `D` uncorrelated coordinates, for a cost with given bounds. -/
theorem total_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (sI : ∀ x y, ⟪I x, y⟫ = ⟪x, I y⟫) {u : ι → E}
    (hu : ∀ i j, ⟪u i, I (u j)⟫ = if i = j then 1 else 0) (hc : Fintype.card ι = Module.finrank ℝ E) {κ : E → ℝ} {l₁ l₂ r : ℝ}
    (b : ∀ u, u ≠ 0 → unit I C u + l₁ * unit I (ContinuousLinearMap.id ℝ E) u ≤ κ u ∧
      κ u ≤ r * unit I C u + l₂ * unit I (ContinuousLinearMap.id ℝ E) u) :
    LinearMap.trace ℝ E (I ∘L C : E →L[ℝ] E).toLinearMap + l₁ * LinearMap.trace ℝ E I.toLinearMap ≤ ∑ i, κ (u i) ∧
      ∑ i, κ (u i) ≤ r * LinearMap.trace ℝ E (I ∘L C : E →L[ℝ] E).toLinearMap + l₂ * LinearMap.trace ℝ E I.toLinearMap := by
  have u0 : ∀ i, u i ≠ 0 := fun i h => by have := hu i i; rw [h, inner_zero_left, if_pos rfl] at this; exact zero_ne_one this
  have t1 := CostLaw.total (C := C) sI hu hc
  have t2 := CostLaw.total (C := ContinuousLinearMap.id ℝ E) sI hu hc
  rw [ContinuousLinearMap.comp_id] at t2
  rw [← t1, ← t2, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact ⟨sum_le_sum fun i _ => (b _ (u0 i)).1, sum_le_sum fun i _ => (b _ (u0 i)).2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `thm:cost-law`(iii), the worst direction, for a cost with given bounds. -/
theorem worst_bounds (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HI : ∀ x, H (I x) = x) {κ : E → ℝ} {l₁ l₂ r M : ℝ}
    (b : ∀ u, u ≠ 0 → unit I C u + l₁ * unit I (ContinuousLinearMap.id ℝ E) u ≤ κ u ∧
      κ u ≤ r * unit I C u + l₂ * unit I (ContinuousLinearMap.id ℝ E) u) :
    ((∀ x, r * ⟪C x, x⟫ + l₂ * ‖x‖ ^ 2 ≤ M * ⟪H x, x⟫) → ∀ u, u ≠ 0 → κ u ≤ M) ∧
      ((∀ u, u ≠ 0 → κ u ≤ M) → ∀ x, ⟪C x, x⟫ + l₁ * ‖x‖ ^ 2 ≤ M * ⟪H x, x⟫) := by
  have e : ∀ (r l : ℝ) u, unit I (r • C + l • ContinuousLinearMap.id ℝ E) u = r * unit I C u + l *
      unit I (ContinuousLinearMap.id ℝ E) u := fun r l u => by
    simp only [unit]
    change ⟪r • C (I u) + l • I u, I u⟫ / _ = _ + l * (⟪I u, I u⟫ / _)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have f : ∀ (r l : ℝ) x, ⟪(r • C + l • ContinuousLinearMap.id ℝ E) x, x⟫ = r * ⟪C x, x⟫ + l * ‖x‖ ^ 2 := fun r l x => by
    change ⟪r • C x + l • x, x⟫ = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  constructor
  · intro h u hu
    refine (b u hu).2.trans ?_
    rw [← e]
    exact (CostLaw.worst posH HI).mpr (fun x => by rw [f]; exact h x) u hu
  · intro h x
    have := (CostLaw.worst (C := (1 : ℝ) • C + l₁ • ContinuousLinearMap.id ℝ E) posH HI (κ := M)).mp
      (fun u hu => by rw [e, one_mul]; exact (b u hu).1.trans (h u hu)) x
    rwa [f, one_mul] at this

end units

/-! ### The algorithm -/

section algorithm

open BatchVar

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {γ κ σ : ℝ}

/-- One step of the algorithm with the half batches `β.1` and `β.2`, together with the sum of the centered points: of the
midpoints for `mid = true`, and of the positions that the algorithm records after each step for `mid = false`. -/
noncomputable def run2 (mid : Bool) (ξ : ι → E) (ω : ℝ) (H : E →L[ℝ] E) (m : E) (h γ : ℝ) (β : (J → ι) × (J → ι))
    (x : ((E × E) × E) × E) : (E × E) × E :=
  (algo2 h γ ω (fun y j => -H (y - m) + ξ (β.1 j)) (fun y j => -H (y - m) + ξ (β.2 j)) x.1.1.1 x.1.1.2 x.2,
    x.1.2 + ((if mid then x.1.1.1 + (h / 2) • x.1.1.2 else
      (algo2 h γ ω (fun y j => -H (y - m) + ξ (β.1 j)) (fun y j => -H (y - m) + ξ (β.2 j)) x.1.1.1 x.1.1.2 x.2).1) - m))

/-- The law of the state of the algorithm and of the sum of the centered points after `k` steps. -/
noncomputable def law3 (mid : Bool) (J : Type*) [Fintype J] [DecidableEq J] (w : ι → ℝ) (ξ : ι → E) (ω : ℝ) (H : E →L[ℝ] E)
    (m : E) (h γ : ℝ)
    (X : Measure ((E × E) × E)) (k : ℕ) : Measure ((E × E) × E) :=
  CostLinear.law (pp (pr w)) (run2 (J := J) mid ξ ω H m h γ) X k

theorem law3_eq (hN : 2 ≤ Fintype.card J) (mid : Bool) (X : Measure ((E × E) × E)) (k : ℕ) : law3 mid J w ξ ω H m h γ X k =
    sums mid (pr w) (fun β : J → ι => Rb ξ h β) (av ξ) ω H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k := by
  have : run2 (J := J) mid ξ ω H m h γ = fun b => CostStep.stpB mid H (Ks (fun b => cutm ω (Rb ξ h b.1)) (fun b =>
      cutm ω (Rb ξ h b.2)) b) m h
      (exp (-γ * h)) √(1 - exp (-2 * γ * h)) (nv (av ξ) b) := by
    funext β x
    simp only [run2, CostStep.stpB, algo2_eq hN β]
  rw [law3, sums, this]

/-- The number of datum-gradients of `k` steps times the mean square error of the average of the `k` points along `u`, in units
of the variance of the target along `u`: the cost of one effective sample. -/
noncomputable def cost (mid : Bool) (J : Type*) [Fintype J] [DecidableEq J] (w : ι → ℝ) (ξ : ι → E) (ω : ℝ) (H I : E →L[ℝ] E)
    (m : E) (h γ : ℝ)
    (X : Measure ((E × E) × E)) (u : E) (k : ℕ) : ℝ :=
  (k * (2 * Fintype.card J)) * (∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂law3 mid J w ξ ω H m h γ X k) / ⟪u, I u⟫

/-- The part of the refresh. It adds to the cost like a score noise with the covariance `lam` times the identity. -/
noncomputable def lam (J : Type*) [Fintype J] (h γ : ℝ) : ℝ := 4 * (2 * Fintype.card J) / h ^ 2 * tanh (γ * h / 2)

theorem lam_nonneg (h0 : 0 < h) (γ0 : 0 ≤ γ) : 0 ≤ lam J h γ :=
  mul_nonneg (by positivity) (by
    rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.mpr (by positivity)) (cosh_pos _).le)

omit [DecidableEq J] in
theorem lam_eq (h0 : 0 < h) (γ0 : 0 ≤ γ) :
    (2 * Fintype.card J) * (2 * √(1 - exp (-2 * γ * h)) / (h * (1 + exp (-γ * h)))) ^ 2 = lam J h γ := by
  obtain ⟨c, hc⟩ : ∃ c, c = exp (-γ * h) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact exp_pos _
  have e2 : exp (-2 * γ * h) = c ^ 2 := by rw [hc, ← exp_nat_mul]; push_cast; ring_nf
  have c1 : c ≤ 1 := by rw [hc, exp_le_one_iff]; nlinarith [mul_nonneg γ0 h0.le]
  have t : tanh (γ * h / 2) = (1 - c) / (1 + c) := by
    have a : c = exp (-(γ * h / 2)) * exp (-(γ * h / 2)) := by rw [hc, ← exp_add]; ring_nf
    have b : exp (γ * h / 2) * exp (-(γ * h / 2)) = 1 := by rw [← exp_add]; simp
    have p := exp_pos (-(γ * h / 2))
    have p' := exp_pos (γ * h / 2)
    rw [tanh_eq, a, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 * exp (-(γ * h / 2))) * b
  have d : 0 ≤ 1 - c ^ 2 := by nlinarith
  rw [lam, t, ← hc, e2, div_pow, mul_pow, sq_sqrt d]
  field_simp; ring

/-- The second moments of the estimate from one half. The largest eigenvalue averages at most `z`, and `κ` bounds the fourth
moments. -/
theorem half_sq (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (κ0 : 0 ≤ κ) (z0 : 0 < z) (l : (J → ι) → ℝ) (l0 : ∀ β, 0 ≤ l β) (hl : ∀ β x, ⟪Rb ξ h β x, x⟫ ≤ l β * ‖x‖ ^ 2)
    (hz : ∑ β : J → ι, pr w β * l β ≤ z) (hκ : ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫) (e : E) :
    ∑ β : J → ι, pr w β * ‖Rb ξ h β e‖ ^ 2 ≤ (z + StepRule.zeta J κ z) * ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ := by
  have T := half_batch (h := h) w0 w1 hξ hN
  have re : ∀ (β : J → ι) x, Zh ξ h β x = (2 : ℝ) • Rb ξ h β x := fun β x => by
    change _ = (2 : ℝ) • ((1 / 2 : ℝ) • Zh ξ h β x); rw [smul_smul]; norm_num
  obtain ⟨r1, r2⟩ := BatchVar.rule (J := J) (h := h) (z := 2 * z) w0 w1 hξ hN κ0 (by linarith) (fun β => 2 * l β)
      (fun β => by linarith [l0 β])
    (fun β x => by rw [re, real_inner_smul_left]; linarith [hl β x]) (by
      have : ∑ β : J → ι, pr w β * (2 * l β) = 2 * ∑ β : J → ι, pr w β * l β := by
        rw [mul_sum]; exact sum_congr rfl fun β _ => by ring
      rw [this]; linarith) hκ
  have Z0 : ∀ e, 0 ≤ ⟪((h ^ 2 / Fintype.card J : ℝ) • Cv w ξ) e, e⟫ := fun e => by
    change 0 ≤ ⟪(h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e, e⟫
    rw [cov w1 hξ (by omega)]; exact sum_nonneg fun b _ => mul_nonneg (pr_nonneg w0 b) (sq_nonneg _)
  have k1 := StepRule.mean_sq (K := fun β : J → ι => Zh ξ h β) (Z := (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ) (pr_nonneg w0)
      (pr_sum w1)
    (mean w1 hξ hN h) (Zh_sym h) Z0 (by linarith : 0 < 2 * z) r1 r2 e
  have k2 : ∑ β : J → ι, pr w β * ‖Zh ξ h β e‖ ^ 2 = 4 * ∑ β : J → ι, pr w β * ‖Rb ξ h β e‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [re, norm_smul, mul_pow]; norm_num; ring
  have k3 : ⟪((h ^ 2 / Fintype.card J : ℝ) • Cv w ξ) e, e⟫ = 2 * ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ := by
    change ⟪(h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e, e⟫ = _
    rw [T.unb, ← cov w1 hξ (by omega) h e]; ring
  rw [k2, k3] at k1
  have k4 : (κ * (1 - 1 / (Fintype.card J : ℝ)) + 1 / (Fintype.card J - 1)) * (2 * z) = 2 * StepRule.zeta J κ z :=
      by unfold StepRule.zeta; ring
  rw [k4] at k1
  linarith

/-- **`thm:cost-law` for the algorithm, general form.** The damping compensates the noise of the score up to the factor `t` and
the amount `L`, `σ` bounds the spread of the estimate, and `z` bounds the mean estimate after the cut. The cost of one effective
sample tends to `κ u` from every start. -/
theorem algo2_core {l₀ b : ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (γ0 : 0 ≤ γ)
    (hd : 0 < γ ∨ ∀ e, e ≠ 0 → 0 < ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) 
    (hz : ∀ e, ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ ≤ z * ‖e‖ ^ 2) (hq : q = (1 + 3 / 2 / 8) * z + 0.16)
        (q0 : 0 < q) (q4 : q < 4)
    (kl : l₀ ≤ (1 - q / 4) ^ 2) (kb : (Gu (3 / 2) q + 1) / 8 ≤ b)
    (lo : ∀ e, ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ ≤ t * ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ + L * ‖e‖ ^ 2)
    (t0 : 0 < t) (L0 : 0 ≤ L) (a1 : 1 ≤ a) (ha : t ≤ a * (1 - 3 / 2 / 8 * Gu (3 / 2) q))
    (hL : L * (1 + exp (-γ * h)) ≤ 4 * (1 - q / 4) ^ 2 * (1 - exp (-γ * h)) * (a - 1)) (σ0 : 0 ≤ σ)
    (var : ∀ e, U (pp (pr w)) (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) (fun b => cutm (3 / 2) (Rb ξ h b.2))
      (Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2)) e ≤ σ / 2 * ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ κ : Bool → E → ℝ,
      (∀ mid u, u ≠ 0 → unit I (Cv w ξ) u + l₀ * lam J h γ * unit I (ContinuousLinearMap.id ℝ E) u ≤ κ mid u ∧
        κ mid u ≤ (1 + b * a * σ) * unit I (Cv w ξ) u + lam J h γ * unit I (ContinuousLinearMap.id ℝ E) u) ∧
      ∀ mid X, Fin3 m X → ∀ u, u ≠ 0 → ∃ C, 0 ≤ C ∧ ∀ k : ℕ, 0 < k →
        |∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ∂law3 mid J w ξ (3 / 2) H m h γ X k| ≤ C / k ∧
        |cost mid J w ξ (3 / 2) H I m h γ X u k - κ mid u| ≤ C / √k := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  obtain ⟨c, hc⟩ : ∃ c, c = exp (-γ * h) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = √(1 - exp (-2 * γ * h)) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact exp_pos _
  have c1 : c ≤ 1 := by rw [hc, exp_le_one_iff]; nlinarith [mul_nonneg γ0 h0.le]
  have e2 : exp (-2 * γ * h) = c ^ 2 := by rw [hc, ← exp_nat_mul]; push_cast; ring_nf
  have d : 0 ≤ 1 - c ^ 2 := by nlinarith
  have cs1 : c ^ 2 + s ^ 2 = 1 := by rw [hs, e2, sq_sqrt d]; ring
  have J0 : (0:ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
  rw [← hc] at hL
  obtain ⟨I, HI, r, hr, main⟩ := halves_law (m := m) (c := c) (s := s) (a := a) (t := t) (L := L) (z := z) (g := 0.16) (q := q)
      (ζ := σ / 2) T
    (by norm_num : (0:ℝ) < 3 / 2) (by norm_num) sH posH h0 cs1 c0.le (by
      rcases hd with h | h
      · left
        rw [hs]
        have : c < 1 := by rw [hc, exp_lt_one_iff]; nlinarith [mul_pos h h0]
        exact (sqrt_pos.mpr (by rw [e2]; nlinarith)).ne'
      · exact Or.inr h) hz hH hq q0 q4 lo a1 t0 L0 ha hL var
  refine ⟨I, HI, fun mid u => (2 * Fintype.card J) * r mid u / ⟪u, I u⟫, fun mid u hu => ?_, fun mid X hX u hu => ?_⟩
  · have V0 := CostLaw.posJ posH HI hu
    obtain ⟨V, hV⟩ : ∃ V, V = ⟪u, I u⟫ := ⟨_, rfl⟩
    obtain ⟨N, hN'⟩ : ∃ N, N = ∑ b : (J → ι) × (J → ι), pp (pr w) b * ⟪I u, nv (av ξ) b⟫ ^ 2 := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F, F = (2 * s / (h * (1 + c))) ^ 2 * ‖I u‖ ^ 2 := ⟨_, rfl⟩
    have n1 : (2 * Fintype.card J) * N = ⟪Cv w ξ (I u), I u⟫ := by
      have k1 := T.noise_cov (I u)
      rw [half_cov w0 w1 hξ hN, real_inner_smul_left] at k1
      have k2 : ∑ b : (J → ι) × (J → ι), pp (pr w) b * (h * ⟪I u, nv (av ξ) b⟫) ^ 2 = h ^ 2 * N := by
        rw [hN', mul_sum]; exact sum_congr rfl fun b _ => by ring
      rw [k2] at k1
      have h2 : h ^ 2 ≠ 0 := by positivity
      field_simp at k1
      linarith
    have n2 : (2 * Fintype.card J) * F = lam J h γ * ‖I u‖ ^ 2 := by
      rw [← lam_eq h0 γ0, ← hc, ← hs, hF]; ring
    have u1 : unit I (Cv w ξ) u = (2 * Fintype.card J) * N / V := by rw [unit, n1, hV]
    have u2 : lam J h γ * unit I (ContinuousLinearMap.id ℝ E) u = (2 * Fintype.card J) * F / V := by
      rw [unit_one, n2, hV]; ring
    have N0 : 0 ≤ N := by rw [hN']; exact sum_nonneg fun b _ => mul_nonneg (mul_nonneg (T.p0 _) (T.p0 _)) (sq_nonneg _)
    have F0 : 0 ≤ F := by rw [hF]; positivity
    have bd := hr mid u
    rw [← hN', ← hF] at bd
    have low : N + l₀ * F ≤ r mid u := by linarith [mul_le_mul_of_nonneg_right kl F0, bd.1]
    have up : r mid u ≤ (1 + b * a * σ) * N + F := by
      have k1 : (Gu (3 / 2) q + 1) / 4 * (σ / 2) ≤ b * σ := by linarith [mul_le_mul_of_nonneg_right kb σ0]
      have k2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ a)) N0
      linarith [bd.2]
    have B0 : (0:ℝ) < 2 * Fintype.card J := by linarith
    have u3 : l₀ * lam J h γ * unit I (ContinuousLinearMap.id ℝ E) u = l₀ * ((2 * Fintype.card J) * F / V) :=
        by rw [mul_assoc, u2]
    rw [u1, u3, u2]
    rw [← hV] at V0
    simp only [← hV]
    constructor
    · calc _ = (2 * Fintype.card J) * (N + l₀ * F) / V := by ring
        _ ≤ _ := by gcongr
    · calc _ ≤ (2 * Fintype.card J) * ((1 + b * a * σ) * N + F) / V := by gcongr
        _ = _ := by ring
  · have V0 := CostLaw.posJ posH HI hu
    obtain ⟨C, C0, hC⟩ := main mid X hX u
    refine ⟨C + 2 * (2 * Fintype.card J) * C / ⟪u, I u⟫, by positivity, fun k hk => ?_⟩
    have k0 : (0:ℝ) < k := by exact_mod_cast hk
    obtain ⟨h1, h2⟩ := hC k
    have el : law3 mid J w ξ (3 / 2) H m h γ X k = sums mid (pr w) (fun β : J → ι => Rb ξ h β) (av ξ) (3 / 2) H m h c s X k := by
      rw [law3_eq hN, hc, hs]
    have x1 : 0 ≤ 2 * (2 * Fintype.card J) * C / ⟪u, I u⟫ := by positivity
    constructor
    · have e1 : ∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ∂law3 mid J w ξ (3 / 2) H m h γ X k =
          (k:ℝ)⁻¹ * ∫ x, ⟪u, x.2⟫ ∂sums mid (pr w) (fun β : J → ι => Rb ξ h β) (av ξ) (3 / 2) H m h c s X k := by
        rw [el, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [real_inner_smul_right])
      rw [e1, abs_mul, abs_of_pos (inv_pos.mpr k0), ← div_eq_inv_mul]
      gcongr; linarith
    · have e1 : ∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂law3 mid J w ξ (3 / 2) H m h γ X k =
          (k:ℝ)⁻¹ ^ 2 * ∫ x, ⟪u, x.2⟫ ^ 2 ∂sums mid (pr w) (fun β : J → ι => Rb ξ h β) (av ξ) (3 / 2) H m h c s X k := by
        rw [el, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [real_inner_smul_right]; ring)
      rw [cost, e1]
      refine (to_average V0 (by positivity) C0 hk h2).trans ?_
      gcongr; linarith

/-- The general form when the noise of one kick has eigenvalues at most `0.4`. -/
theorem algo2_gen (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (γ0 : 0 ≤ γ)
    (hd : 0 < γ ∨ ∀ e, e ≠ 0 → 0 < ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ⟪(h ^ 2 / (2 * Fintype.card J) : ℝ) • Cv w ξ e, e⟫ ≤ 0.4 * ‖e‖ ^ 2)
    (lo : ∀ e, ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ ≤ t * ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ + L * ‖e‖ ^ 2)
    (t0 : 0 < t) (L0 : 0 ≤ L) (a1 : 1 ≤ a) (ha : 1.146 * t ≤ a) (hL : 0.354 * L * (1 + exp (-γ * h)) ≤ (1 - exp (-γ * h)) *
        (a - 1)) (σ0 : 0 ≤ σ)
    (var : ∀ e, U (pp (pr w)) (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) (fun b => cutm (3 / 2) (Rb ξ h b.2))
      (Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2)) e ≤ σ / 2 * ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ κ : Bool → E → ℝ,
      (∀ mid u, u ≠ 0 → unit I (Cv w ξ) u + 0.707 * lam J h γ * unit I (ContinuousLinearMap.id ℝ E) u ≤ κ mid u ∧
        κ mid u ≤ (1 + 0.21 * a * σ) * unit I (Cv w ξ) u + lam J h γ * unit I (ContinuousLinearMap.id ℝ E) u) ∧
      ∀ mid X, Fin3 m X → ∀ u, u ≠ 0 → ∃ C, 0 ≤ C ∧ ∀ k : ℕ, 0 < k →
        |∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ∂law3 mid J w ξ (3 / 2) H m h γ X k| ≤ C / k ∧
        |cost mid J w ξ (3 / 2) H I m h γ X u k - κ mid u| ≤ C / √k := by
  have g1 : Gu (3 / 2) 0.635 ≤ 0.67627 := by unfold Gu; norm_num
  have g2 : 0 ≤ Gu (3 / 2) 0.635 := by unfold Gu; norm_num
  have p : 0 ≤ L * (1 + exp (-γ * h)) := mul_nonneg L0 (by positivity)
  refine algo2_core (z := 0.4) (q := 0.635) (t := t) (L := L) w0 w1 hξ hN sH posH h0 γ0 hd hH
    (fun e => ((half_batch (J := J) (h := h) w0 w1 hξ hN).below e).trans (by rw [half_cov w0 w1 hξ hN]; exact hz e))
        (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) lo t0 L0 a1 (by nlinarith) ?_ σ0 var
  have := mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 4 * (1 - 0.635 / 4) ^ 2)
  nlinarith

/-- From every start, the cost of one effective sample along `u` tends to `κ u`, for the average of the positions that the
algorithm records (`mid = false`) and for the average of the midpoints (`mid = true`). `I` is the inverse of `H`. -/
def Limit (J : Type*) [Fintype J] [DecidableEq J] (w : ι → ℝ) (ξ : ι → E) (H I : E →L[ℝ] E) (m : E) (h γ : ℝ)
    (κ : Bool → E → ℝ) : Prop :=
  ∀ mid X, Fin3 m X → ∀ u, u ≠ 0 → ∃ C, 0 ≤ C ∧ ∀ k : ℕ, 0 < k →
    |∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ∂law3 mid J w ξ (3 / 2) H m h γ X k| ≤ C / k ∧
      |cost mid J w ξ (3 / 2) H I m h γ X u k - κ mid u| ≤ C / √k

/-- The bounds of the cost law. `C` is the covariance of the score of one datum, `f` is the factor of the noise of the score,
`l` is the part of the refresh and `l₀` is the share of it in the lower bound. -/
def Within (C H I : E →L[ℝ] E) (l f l₀ : ℝ) (κ : E → ℝ) : Prop :=
  -- every direction
  (∀ u, u ≠ 0 → unit I C u + l₀ * l * unit I (ContinuousLinearMap.id ℝ E) u ≤ κ u ∧
    κ u ≤ f * unit I C u + l * unit I (ContinuousLinearMap.id ℝ E) u) ∧
  -- the sum over uncorrelated coordinates
  (∀ u : Fin (Module.finrank ℝ E) → E, (∀ i j, ⟪u i, I (u j)⟫ = if i = j then 1 else 0) →
    LinearMap.trace ℝ E (I ∘L C : E →L[ℝ] E).toLinearMap + l₀ * l * LinearMap.trace ℝ E I.toLinearMap ≤ ∑ i, κ (u i) ∧
      ∑ i, κ (u i) ≤ f * LinearMap.trace ℝ E (I ∘L C : E →L[ℝ] E).toLinearMap + l * LinearMap.trace ℝ E I.toLinearMap) ∧
  -- the worst direction
  ∀ M, ((∀ x, f * ⟪C x, x⟫ + l * ‖x‖ ^ 2 ≤ M * ⟪H x, x⟫) → ∀ u, u ≠ 0 → κ u ≤ M) ∧
    ((∀ u, u ≠ 0 → κ u ≤ M) → ∀ x, ⟪C x, x⟫ + l₀ * l * ‖x‖ ^ 2 ≤ M * ⟪H x, x⟫)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The bounds in every direction give the other two. -/
theorem Within.of {C I : E →L[ℝ] E} {l f l₀ : ℝ} {κ : E → ℝ} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (HI : ∀ x, H (I x) = x) (b : ∀ u, u ≠ 0 → unit I C u + l₀ * l * unit I (ContinuousLinearMap.id ℝ E) u ≤ κ u ∧
      κ u ≤ f * unit I C u + l * unit I (ContinuousLinearMap.id ℝ E) u) : Within C H I l f l₀ κ :=
  ⟨b, fun _ hu => total_bounds (CostLaw.symJ sH HI) hu (Fintype.card_fin _) b, fun _ => worst_bounds posH HI b⟩

/-- The statement of the cost law for one step size: the limit of the cost exists and has the bounds. -/
def Law (J : Type*) [Fintype J] [DecidableEq J] (w : ι → ℝ) (ξ : ι → E) (H : E →L[ℝ] E) (m : E) (h γ f l₀ : ℝ) : Prop :=
  ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ κ : Bool → E → ℝ, Limit J w ξ H I m h γ κ ∧ ∀ mid,
      Within (Cv w ξ) H I (lam J h γ) f l₀ (κ mid)

/-- The law from the bounds in every direction. -/
theorem Law.of {f l₀ : ℝ} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (b : ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ κ : Bool → E → ℝ,
      (∀ mid u, u ≠ 0 → unit I (Cv w ξ) u + l₀ * lam J h γ * unit I (ContinuousLinearMap.id ℝ E) u ≤ κ mid u ∧
        κ mid u ≤ f * unit I (Cv w ξ) u + lam J h γ * unit I (ContinuousLinearMap.id ℝ E) u) ∧
      ∀ mid X, Fin3 m X → ∀ u, u ≠ 0 → ∃ C, 0 ≤ C ∧ ∀ k : ℕ, 0 < k →
        |∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ∂law3 mid J w ξ (3 / 2) H m h γ X k| ≤ C / k ∧
        |cost mid J w ξ (3 / 2) H I m h γ X u k - κ mid u| ≤ C / √k) : Law J w ξ H m h γ f l₀ := by
  obtain ⟨I, HI, κ, h1, h2⟩ := b
  exact ⟨I, HI, κ, h2, fun mid => Within.of sH posH HI (h1 mid)⟩

/-- A larger factor gives a weaker law. -/
theorem Law.mono {f f' l₀ : ℝ} (w0 : ∀ i, 0 ≤ w i) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (ff : f ≤ f')
    (L : Law J w ξ H m h γ f l₀) : Law J w ξ H m h γ f' l₀ := by
  obtain ⟨I, HI, κ, h1, h2⟩ := L
  refine ⟨I, HI, κ, h1, fun mid => Within.of sH posH HI fun u hu => ⟨((h2 mid).1 u hu).1, ((h2 mid).1 u hu).2.trans ?_⟩⟩
  have C0 : 0 ≤ ⟪Cv w ξ (I u), I u⟫ := by
    rw [Cv_apply, sum_inner]
    exact sum_nonneg fun x _ => by
      rw [real_inner_smul_left, real_inner_smul_left]; exact mul_nonneg (w0 x) (mul_self_nonneg _)
  have u0 : 0 ≤ unit I (Cv w ξ) u := div_nonneg C0 (CostLaw.posJ posH HI hu).le
  exact add_le_add (mul_le_mul_of_nonneg_right ff u0) le_rfl

/-- A start with finite second moments. -/
theorem fin3_dirac (m : E) : Fin3 m (Measure.dirac ((m, (0 : E)), (0 : E))) := by
  refine ⟨inferInstance, fun z w => ?_⟩
  exact (memLp_const (NoiseCost.fn m z w ((m, 0), 0))).ae_eq (by rw [ae_dirac_eq]; rfl)

/-- The limit of the cost is unique. -/
theorem Limit.unique {I : E →L[ℝ] E} {κ₁ κ₂ : Bool → E → ℝ} (h₁ : Limit J w ξ H I m h γ κ₁) (h₂ : Limit J w ξ H I m h γ κ₂)
    (mid : Bool) {u : E}
    (hu : u ≠ 0) : κ₁ mid u = κ₂ mid u := by
  have lim : ∀ {κ : Bool → E → ℝ}, Limit J w ξ H I m h γ κ →
      Tendsto (fun k : ℕ => cost mid J w ξ (3 / 2) H I m h γ (Measure.dirac ((m, (0 : E)), (0 : E))) u k) atTop (𝓝 (κ mid u)) :=
          fun h => by
    obtain ⟨C, -, hC⟩ := h mid _ (fin3_dirac m) u hu
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_gt_atTop 0).mono fun k hk => (hC k hk).2) ?_
    exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_nhds_unique (lim h₁) (lim h₂)

/-- **`thm:cost-law`, the cost of the algorithm from the second moments of the estimate.** With `σ` from the second moments the
factor of the noise is `1 + 0.241 min (σ, 3/2) / (1 - σ/6)`. Without refresh (`γ = 0`) the noise has to reach every direction.
-/
theorem algo2_sq (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (γ0 : 0 ≤ γ)
    (hd : 0 < γ ∨ ∀ e, e ≠ 0 → 0 < ⟪Cv w ξ e, e⟫)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ⟪(h ^ 2 / (2 * Fintype.card J) : ℝ) • Cv w ξ e, e⟫ ≤ 0.4 * ‖e‖ ^ 2)
    (sq : ∀ e, ∑ β : J → ι, pr w β * ‖Rb ξ h β e‖ ^ 2 ≤ σ * ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫) (σ0 : 0 < σ) (hs : σ < 6) :
    Law J w ξ H m h γ (1 + 0.241 * ((1 - σ / 6)⁻¹ * min σ (3 / 2))) 0.707 := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  have sh := T.share (ω := 3 / 2) (by norm_num) sq (by linarith)
  rw [show σ / (4 * (3 / 2)) = σ / 6 by ring] at sh
  obtain ⟨t, ht⟩ : ∃ t, t = (1 - σ / 6)⁻¹ := ⟨_, rfl⟩
  have d0 : 0 < 1 - σ / 6 := by linarith
  have t1 : 1 ≤ t := by rw [ht]; exact (one_le_inv₀ d0).mpr (by linarith)
  rw [← ht] at sh ⊢
  have N0 : ∀ e, 0 ≤ ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ := fun e => sum_nonneg fun β _ => mul_nonneg (T.p0 β) (T.nn β e)
  have σ1 : 0 ≤ min σ (3 / 2) := le_min σ0.le (by norm_num)
  have c1 : 0 ≤ 1 - exp (-γ * h) := by
    have : exp (-γ * h) ≤ 1 := by rw [exp_le_one_iff]; nlinarith [mul_nonneg γ0 h0.le]
    linarith
  have main := algo2_gen (J := J) (m := m) (t := t) (L := 0) (a := 1.146 * t) (σ := min σ (3 / 2)) w0 w1 hξ hN sH posH h0 γ0
    (hd.imp id fun k e he => by
      have k1 := sh e
      rw [half_cov w0 w1 hξ hN, zero_mul, add_zero, real_inner_smul_left] at k1
      have k2 := k e he
      have J0 : (0:ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
      have k3 : 0 < h ^ 2 / (2 * Fintype.card J) * ⟪Cv w ξ e, e⟫ := by positivity
      exact pos_of_mul_pos_right (k3.trans_le k1) (by linarith)) hH hz sh (by linarith) le_rfl (by linarith) le_rfl
    (by rw [mul_zero, zero_mul]; exact mul_nonneg c1 (by linarith)) σ1 fun e => by
      rcases le_total σ (3 / 2) with k | k
      · rw [min_eq_left k]; exact spread T (by norm_num) sq e
      · rw [min_eq_right k]; exact spread_cut T (by norm_num) e
  obtain ⟨I, HI, κ', h1, h2⟩ := main
  refine Law.of sH posH ⟨I, HI, κ', fun mid u hu => ⟨(h1 mid u hu).1, (h1 mid u hu).2.trans ?_⟩, h2⟩
  have C0 : 0 ≤ ⟪Cv w ξ (I u), I u⟫ := by
    rw [Cv_apply, sum_inner]
    exact sum_nonneg fun x _ => by
      rw [real_inner_smul_left, real_inner_smul_left]; exact mul_nonneg (w0 x) (mul_self_nonneg _)
  have u0 : 0 ≤ unit I (Cv w ξ) u := div_nonneg C0 (CostLaw.posJ posH HI hu).le
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ u0) le_rfl
  have : 0 ≤ t * min σ (3 / 2) := by positivity
  linarith

/-- The law with the fourth moments of the scores: the largest eigenvalue of the estimate from one half averages at most `z`,
`κ` bounds the fourth moments, and `σ = z + zeta J κ z`. -/
theorem algo2_law (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (γ0 : 0 ≤ γ)
    (hd : 0 < γ ∨ ∀ e, e ≠ 0 → 0 < ⟪Cv w ξ e, e⟫)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ⟪(h ^ 2 / (2 * Fintype.card J) : ℝ) • Cv w ξ e, e⟫ ≤ 0.4 * ‖e‖ ^ 2)
    (κ0 : 0 ≤ κ) (z0 : 0 < z) (l : (J → ι) → ℝ) (l0 : ∀ β, 0 ≤ l β) (hl : ∀ β x, ⟪Rb ξ h β x, x⟫ ≤ l β * ‖x‖ ^ 2)
    (hl' : ∑ β : J → ι, pr w β * l β ≤ z) (hκ : ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫)
    (hσ : σ = z + StepRule.zeta J κ z) (hs : σ < 6) : Law J w ξ H m h γ (1 + 0.241 * ((1 - σ / 6)⁻¹ * min σ (3 / 2))) 0.707 :=
  algo2_sq w0 w1 hξ hN sH posH h0 γ0 hd hH hz (by rw [hσ]; exact half_sq (h := h) w0 w1 hξ hN κ0 z0 l l0 hl hl' hκ)
    (by rw [hσ]; linarith [StepRule.zeta_nonneg hN κ0 z0]) hs

omit [MeasurableSpace E] [BorelSpace E] in
/-- The second moments of the estimate from one half, when the largest eigenvalue of the mean of the two estimates averages at
most `z`. -/
theorem rule_sq (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) (κ0 : 0 ≤ κ)
    (z0 : 0 < z)
    (hr : ∑ b : (J → ι) × (J → ι), pp (pr w) b * lmax (pool (fun β : J → ι => Rb ξ h β) b) ≤ z)
    (hκ : ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫) (e : E) :
    ∑ β : J → ι, pr w β * ‖Rb ξ h β e‖ ^ 2 ≤ (z + StepRule.zeta J κ (2 * z)) * ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ := by
  have T := half_batch (h := h) w0 w1 hξ hN
  obtain ⟨l, l0, hl, lz⟩ := T.rule_half hr
  have re : ∀ (β : J → ι) x, Zh ξ h β x = (2 : ℝ) • Rb ξ h β x := fun β x => by
    change _ = (2 : ℝ) • ((1 / 2 : ℝ) • Zh ξ h β x); rw [smul_smul]; norm_num
  obtain ⟨-, r2⟩ := BatchVar.rule (J := J) (h := h) (z := 2 * (2 * z)) w0 w1 hξ hN κ0 (by linarith) (fun β => 2 * l β)
      (fun β => by linarith [l0 β])
    (fun β x => by rw [re, real_inner_smul_left]; linarith [hl β x]) (by
      have : ∑ β : J → ι, pr w β * (2 * l β) = 2 * ∑ β : J → ι, pr w β * l β := by
        rw [mul_sum]; exact sum_congr rfl fun β _ => by ring
      rw [this]; linarith) hκ
  let Z : E →L[ℝ] E := (1 / 2 : ℝ) • ((h ^ 2 / Fintype.card J : ℝ) • Cv w ξ)
  have Ze : ∀ e, Z e = (1 / 2 : ℝ) • ((h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e) := fun e => rfl
  have hZ : ∀ e, ∑ β : J → ι, pr w β • Rb ξ h β e = Z e := fun e => by
    rw [Ze, ← mean (J := J) w1 hξ hN h e, smul_sum]
    refine sum_congr rfl fun β _ => ?_
    change pr w β • ((1 / 2 : ℝ) • Zh ξ h β e) = _
    rw [smul_comm]
  have f : ∀ e, ⟪Z e, e⟫ = ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ := fun e => by
    rw [← hZ, sum_inner]; exact sum_congr rfl fun a _ => by rw [real_inner_smul_left]
  rw [← f]
  refine StepRule.mean_sq T.p0 T.p1 hZ T.sym (fun e => by rw [f]; exact sum_nonneg fun a _ => mul_nonneg (T.p0 a) (T.nn a e)) z0
    (fun e => by rw [f]; exact T.rule_mean hr e) (fun e => ?_) e
  have k : ∀ β : J → ι, ‖Rb ξ h β e - Z e‖ ^ 2 = 1 / 4 * ‖Zh ξ h β e - (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e‖ ^ 2 := fun β =>
      by
    rw [Ze]
    change ‖(1 / 2 : ℝ) • Zh ξ h β e - _‖ ^ 2 = _
    rw [← smul_sub, norm_smul, mul_pow]; norm_num
  simp only [k, mul_left_comm _ (1 / 4 : ℝ), ← mul_sum]
  rw [Ze, real_inner_smul_left]
  have := r2 e
  unfold StepRule.zeta
  linarith

/-- **`thm:cost-law` with the fourth moments of the scores.** The largest eigenvalue of the mean of the two half estimates
averages at most `z ≤ 0.4`, and `κ` bounds the fourth moments. -/
theorem algo2_moments (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (γ0 : 0 ≤ γ)
    (hd : 0 < γ ∨ ∀ e, e ≠ 0 → 0 < ⟪Cv w ξ e, e⟫) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (κ0 : 0 ≤ κ) (z0 : 0 < z)
        (z1 : z ≤ 0.4)
    (hr : ∑ b : (J → ι) × (J → ι), pp (pr w) b * lmax (pool (fun β : J → ι => Rb ξ h β) b) ≤ z)
    (hκ : ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫) (hσ : σ = z + StepRule.zeta J κ (2 * z))
        (hs : σ < 6) :
    Law J w ξ H m h γ (1 + 0.241 * ((1 - σ / 6)⁻¹ * min σ (3 / 2))) 0.707 :=
  algo2_sq w0 w1 hξ hN sH posH h0 γ0 hd hH
    (fun e => by
      rw [← half_cov w0 w1 hξ hN]
      exact ((half_batch (h := h) w0 w1 hξ hN).rule_mean hr e).trans (mul_le_mul_of_nonneg_right z1 (sq_nonneg _)))
    (by rw [hσ]; exact rule_sq w0 w1 hξ hN κ0 z0 hr hκ) (by rw [hσ]; linarith [StepRule.zeta_nonneg hN κ0 (by linarith : 0 < 2 *
        z)]) hs

/-- `tanh (γ h / 2)` in terms of the factor of the refresh. -/
theorem tanh_half (γ h : ℝ) : tanh (γ * h / 2) = (1 - exp (-γ * h)) / (1 + exp (-γ * h)) := by
  have a : exp (-γ * h) = exp (-(γ * h / 2)) * exp (-(γ * h / 2)) := by rw [← exp_add]; ring_nf
  have b : exp (γ * h / 2) * exp (-(γ * h / 2)) = 1 := by rw [← exp_add]; simp
  have p := exp_pos (-(γ * h / 2))
  have p' := exp_pos (γ * h / 2)
  rw [tanh_eq, a, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2 * exp (-(γ * h / 2))) * b

/-- **The cost of the algorithm without a condition on the moments.** `l β` is the amount by which the largest eigenvalue of a
half estimate exceeds the cut. The refresh has to be on. -/
theorem algo2_excess (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (γ0 : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ⟪(h ^ 2 / (2 * Fintype.card J) : ℝ) • Cv w ξ e, e⟫ ≤ 0.4 * ‖e‖ ^ 2)
    {l : (J → ι) → ℝ} (l0 : ∀ β, 0 ≤ l β) (hl : ∀ β x, ⟪Rb ξ h β x, x⟫ ≤ (3 / 2 + l β) * ‖x‖ ^ 2) :
    Law J w ξ H m h γ (1 + 0.315 * max 1.146 (1 + 0.354 * ((∑ β : J → ι, pr w β * l β) / tanh (γ * h / 2)))) 0.707 := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ β : J → ι, pr w β * l β := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; exact sum_nonneg fun β _ => mul_nonneg (T.p0 β) (l0 β)
  have c1 : 0 < 1 - exp (-γ * h) := by
    have : exp (-γ * h) < 1 := by rw [exp_lt_one_iff]; nlinarith [mul_pos γ0 h0]
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = max 1.146 (1 + 0.354 * (L / tanh (γ * h / 2))) := ⟨_, rfl⟩
  have a1 : 1.146 ≤ a := by rw [ha]; exact le_max_left _ _
  have a2 : 1 + 0.354 * (L / tanh (γ * h / 2)) ≤ a := by rw [ha]; exact le_max_right _ _
  rw [← hL, ← ha]
  have main := algo2_gen (J := J) (m := m) (t := 1) (L := L) (a := a) (σ := 3 / 2) w0 w1 hξ hN sH posH h0 γ0.le (Or.inl γ0) hH hz
    (fun e => by rw [hL]; exact T.missed l0 hl e) one_pos L0 (by linarith) (by linarith) (by
      calc _ = (1 - exp (-γ * h)) * (0.354 * (L / tanh (γ * h / 2))) := by
            have := c1.ne'
            rw [tanh_half]
            generalize exp (-γ * h) = c at this ⊢
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) c1.le) (by norm_num) fun e => spread_cut T (by norm_num) e
  obtain ⟨I, HI, κ', h1, h2⟩ := main
  exact Law.of sH posH ⟨I, HI, κ', fun mid u hu => ⟨(h1 mid u hu).1, (h1 mid u hu).2.trans (le_of_eq (by ring))⟩, h2⟩

/-- **The cost of the algorithm for every noise.** The noise of one kick may be large. -/
theorem algo2_every (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (γ0 : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2)
    {l : (J → ι) → ℝ} (l0 : ∀ β, 0 ≤ l β) (hl : ∀ β x, ⟪Rb ξ h β x, x⟫ ≤ (3 / 2 + l β) * ‖x‖ ^ 2) :
    Law J w ξ H m h γ (1 + 0.514 * max 1.485 (1 + 0.944 * ((∑ β : J → ι, pr w β * l β) / tanh (γ * h / 2)))) 0.264 := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ β : J → ι, pr w β * l β := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; exact sum_nonneg fun β _ => mul_nonneg (T.p0 β) (l0 β)
  have c1 : 0 < 1 - exp (-γ * h) := by
    have : exp (-γ * h) < 1 := by rw [exp_lt_one_iff]; nlinarith [mul_pos γ0 h0]
    linarith
  have th : 0 < tanh (γ * h / 2) := by rw [tanh_half]; positivity
  obtain ⟨a, ha⟩ : ∃ a, a = max 1.485 (1 + 0.944 * (L / tanh (γ * h / 2))) := ⟨_, rfl⟩
  have a1 : 1.485 ≤ a := by rw [ha]; exact le_max_left _ _
  have a2 : 1 + 0.944 * (L / tanh (γ * h / 2)) ≤ a := by rw [ha]; exact le_max_right _ _
  rw [← hL, ← ha]
  have g1 : Gu (3 / 2) 1.94125 ≤ 1.73984 := by unfold Gu; norm_num
  have main := algo2_core (J := J) (m := m) (t := 1) (L := L) (a := a) (σ := 3 / 2) (z := 3 / 2) (q := 1.94125) (l₀ := 0.264)
      (b := 0.34249)
    w0 w1 hξ hN sH posH h0 γ0.le (Or.inl γ0) hH (Half.top T.p0 T.p1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith)
    (fun e => by rw [hL]; exact T.missed l0 hl e) one_pos L0 (by linarith) (by nlinarith) (by
      have k : L * (1 + exp (-γ * h)) = (1 - exp (-γ * h)) * (L / tanh (γ * h / 2)) := by
        have := c1.ne'
        rw [tanh_half]
        generalize exp (-γ * h) = c at this ⊢
        field_simp
      have p : 0 ≤ L / tanh (γ * h / 2) := div_nonneg L0 th.le
      rw [k]
      calc _ ≤ (1 - exp (-γ * h)) * (4 * (1 - 1.94125 / 4) ^ 2 * (a - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ c1.le
            norm_num
            linarith
        _ = _ := by ring) (by norm_num) fun e => spread_cut T (by norm_num) e
  exact Law.mono w0 sH posH (by linarith) (Law.of sH posH main)

omit [MeasurableSpace E] [BorelSpace E] in
theorem Rb_scale (h : ℝ) (β : J → ι) (x : E) : Rb ξ h β x = h ^ 2 • Rb ξ 1 β x := by
  change (1 / 2 : ℝ) • Zh ξ h β x = h ^ 2 • (1 / 2 : ℝ) • Zh ξ 1 β x
  rw [Zh_apply, Zh_apply, smul_smul, smul_smul, smul_smul]; congr 1; ring

/-- **Small steps attain the noise bound.** For every model there are a largest step `h₀` and a number `ρ` such that the cost
law holds with the factor `1 + ρ h²` for every `h ≤ h₀` and every refresh. In particular the hypotheses of `algo2_gen` hold for
every model. -/
theorem algo2_small (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) :
    ∃ h₀ ρ, 0 < h₀ ∧ 0 ≤ ρ ∧ ∀ h γ, 0 < h → h ≤ h₀ → 0 ≤ γ → (0 < γ ∨ ∀ e, e ≠ 0 → 0 < ⟪Cv w ξ e, e⟫) →
        Law J w ξ H m h γ (1 + ρ * h ^ 2) 0.707 := by
  obtain ⟨M, hM⟩ : ∃ M, M = ‖H‖ + ‖Cv w ξ‖ + ∑ β : J → ι, ‖Rb ξ 1 β‖ := ⟨_, rfl⟩
  have s0 : 0 ≤ ∑ β : J → ι, ‖Rb ξ 1 β‖ := sum_nonneg fun _ _ => norm_nonneg _
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have q : ∀ (T : E →L[ℝ] E) x, ⟪T x, x⟫ ≤ ‖T‖ * ‖x‖ ^ 2 := fun T x => by
    calc _ ≤ ‖T x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ ‖T‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg _)
      _ = _ := by ring
  have J1 : (1:ℝ) ≤ 2 * Fintype.card J := by
    have : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast hN
    linarith
  refine ⟨√(0.16 / (M + 1)), 0.241 * (M + 1), by positivity, by positivity, fun h γ h0 h1 γ0 hd => ?_⟩
  have h2 : h ^ 2 * (M + 1) ≤ 0.16 := by
    have := pow_le_pow_left₀ h0.le h1 2
    rw [sq_sqrt (by positivity)] at this
    rwa [← le_div_iff₀ (by positivity)]
  have hh : 0 < h ^ 2 := by positivity
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  have b1 : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2 := fun x => by
    have k1 := mul_le_mul_of_nonneg_left (q H x) hh.le
    have k2 : ‖H‖ ≤ M + 1 := by rw [hM]; linarith [norm_nonneg (Cv w ξ)]
    calc _ ≤ h ^ 2 * (‖H‖ * ‖x‖ ^ 2) := k1
      _ ≤ h ^ 2 * ((M + 1) * ‖x‖ ^ 2) := by gcongr
      _ = h ^ 2 * (M + 1) * ‖x‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have b2 : ∀ e, ⟪(h ^ 2 / (2 * Fintype.card J) : ℝ) • Cv w ξ e, e⟫ ≤ 0.4 * ‖e‖ ^ 2 := fun e => by
    rw [real_inner_smul_left]
    have k2 : ‖Cv w ξ‖ ≤ M + 1 := by rw [hM]; linarith [norm_nonneg H]
    have k3 : h ^ 2 / (2 * Fintype.card J) ≤ h ^ 2 := div_le_self hh.le J1
    calc _ ≤ h ^ 2 / (2 * Fintype.card J) * (‖Cv w ξ‖ * ‖e‖ ^ 2) := mul_le_mul_of_nonneg_left (q _ e) (by positivity)
      _ ≤ h ^ 2 * ((M + 1) * ‖e‖ ^ 2) := by gcongr
      _ = h ^ 2 * (M + 1) * ‖e‖ ^ 2 := by ring
      _ ≤ 0.4 * ‖e‖ ^ 2 := by gcongr; linarith
  have b3 : ∀ (β : J → ι) x, ⟪Rb ξ h β x, x⟫ ≤ h ^ 2 * (M + 1) * ‖x‖ ^ 2 := fun β x => by
    rw [Rb_scale, real_inner_smul_left, mul_assoc]
    have k2 : ‖Rb ξ 1 β‖ ≤ M + 1 := by
      have := single_le_sum (f := fun β : J → ι => ‖Rb ξ 1 β‖) (fun _ _ => norm_nonneg _) (mem_univ β)
      rw [hM]; linarith [norm_nonneg H, norm_nonneg (Cv w ξ)]
    calc _ ≤ h ^ 2 * (‖Rb ξ 1 β‖ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (q _ x) hh.le
      _ ≤ _ := by gcongr
  have cut : ∀ β : J → ι, cutm (3 / 2) (Rb ξ h β) = Rb ξ h β := fun β => cutm_eq (T.sym β) fun x =>
      (b3 β x).trans (by gcongr; linarith)
  have cm : ∀ e, ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ = ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ := fun e => by
    rw [Cm_apply, sum_inner]; exact sum_congr rfl fun β _ => by rw [cut, real_inner_smul_left]
  have c1 : 0 ≤ 1 - exp (-γ * h) := by
    have : exp (-γ * h) ≤ 1 := by rw [exp_le_one_iff]; nlinarith [mul_nonneg γ0 h0.le]
    linarith
  have main := algo2_gen (J := J) (m := m) (t := 1) (L := 0) (a := 1.146) (σ := h ^ 2 * (M + 1)) w0 w1 hξ hN sH posH h0 γ0
    (hd.imp id fun k e he => by
      rw [cm, half_cov w0 w1 hξ hN, real_inner_smul_left]
      have := k e he
      positivity) b1 b2 (fun e => by rw [cm]; linarith) one_pos le_rfl (by norm_num) (by norm_num)
    (by rw [mul_zero, zero_mul]; exact mul_nonneg c1 (by norm_num)) (by positivity) fun e => spread T (by norm_num) (fun e => by
      rw [mul_sum]
      refine sum_le_sum fun β _ => ?_
      have := DampCov.cs (T.sym β) (T.nn β) (b3 β) (by positivity) e
      have := mul_le_mul_of_nonneg_left this (T.p0 β)
      linarith) e
  obtain ⟨I, HI, κ', h1, h2⟩ := main
  refine Law.of sH posH ⟨I, HI, κ', fun mid u hu => ⟨(h1 mid u hu).1, (h1 mid u hu).2.trans ?_⟩, h2⟩
  have C0 : 0 ≤ ⟪Cv w ξ (I u), I u⟫ := by
    rw [Cv_apply, sum_inner]
    exact sum_nonneg fun x _ => by
      rw [real_inner_smul_left, real_inner_smul_left]; exact mul_nonneg (w0 x) (mul_self_nonneg _)
  have u0 : 0 ≤ unit I (Cv w ξ) u := div_nonneg C0 (CostLaw.posJ posH HI hu).le
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ u0) le_rfl
  have : 0 ≤ h ^ 2 * (M + 1) := by positivity
  linarith

end algorithm

end RTS.CostHalves
