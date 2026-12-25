import RTS.LargeData.DataSets.MeanDampingShare
import RTS.LargeData.DataSets.DataNearMode
import RTS.Cost.CostLaw.CostUnderStepRule
import RTS.LargeData.GaussianRates.EveryFrictionForm

/-!
# The noise and the rate of the reference chain (paper: `thm:large-data`)

The errors of the reference chain are those of the scores at one point `q₀` near the mode. With the step `h = β / N` the kicks from single data have a size that
does not depend on `N`. So the mean cut estimate has a lower bound `α`, and the mean excess over the cut has an upper bound `L`, and both depend only on the
constants of the data set. The rate of the chain is at least `ρ / N`.

* `cut_full`, `exc_le`: the two bounds for errors with `|h| |ξ i| ≤ B` and with a lower bound of the covariance.
* `near_mode`, `near_start`: `√N |q₀ - m| ≤ C₀` puts `q₀` into a ball of fixed radius for large `N`.
* `noise_at`, `noise_start`: the constants `α` and `L` for all large data sets, at a point in a ball around the mode and at a point with `√N |q₀ - m| ≤ C₀`.
* `symm_N`, `low_N`, `pos_N`, `curv`: the matrix `N H` of the target. With `h = β / N` the curvature `h² N H` is as small as we like for large `N`.
* `rate_low`, `pow_exp`: the rate of the reference chain and the size of `(1 - r) ^ k` after `T₀ N` steps.
-/

open Finset Real
open scoped RealInnerProductSpace

namespace RTS.BigWinNoise

open BigDefs BigDataBall BigDataGap CutSharp BatchVar AlgoTwo RateBatch HalvesRule GsrForm

section noise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {h B s : ℝ}

/-- **The mean cut estimate has full rank.** `B` bounds the kicks from single data, and `s` is a lower bound of their covariance. -/
theorem cut_full (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ξ i = 0) (hN : 2 ≤ Fintype.card J) (B0 : 0 < B)
    (hn : ∀ i, |h| * ‖ξ i‖ ≤ B) (low : ∀ v, s * ‖v‖ ^ 2 ≤ h ^ 2 * ∑ i, w i * ⟪ξ i, v⟫ ^ 2) (v : E) :
    min 1 (3 / B ^ 2) * (s / (2 * Fintype.card J)) * ‖v‖ ^ 2 ≤ ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) v, v⟫ := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have T := half_batch (J := J) (h := h) w0 w1 m0 hN
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have t0 : 0 ≤ min 1 (3 / B ^ 2) := by positivity
  have a : min 1 (3 / B ^ 2) * ∑ β : J → ι, pr w β * ⟪Rb ξ h β v, v⟫ ≤ ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) v, v⟫ := by
    rw [Cm_apply, sum_inner, mul_sum]
    refine sum_le_sum fun β _ => ?_
    rw [real_inner_smul_left, ← mul_assoc, mul_comm _ (pr w β), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (T.p0 β)
    have k := cut_low (ω := 3 / 2) (Z := B ^ 2 / 2) (T.sym β) (T.nn β) (by norm_num) (by positivity) (half_le hN hn β) v
    have z : (3 : ℝ) / 2 / (B ^ 2 / 2) = 3 / B ^ 2 := by field_simp
    rw [z] at k
    exact k
  rw [half_cov w0 w1 m0 hN, real_inner_smul_left, Cv_form] at a
  refine le_trans ?_ a
  have l : s / (2 * Fintype.card J) * ‖v‖ ^ 2 ≤ h ^ 2 / (2 * Fintype.card J) * ∑ i, w i * ⟪ξ i, v⟫ ^ 2 := by
    calc _ = s * ‖v‖ ^ 2 / (2 * Fintype.card J) := by ring
      _ ≤ (h ^ 2 * ∑ i, w i * ⟪ξ i, v⟫ ^ 2) / (2 * Fintype.card J) := div_le_div_of_nonneg_right (low v) (by positivity)
      _ = _ := by ring
  calc _ = min 1 (3 / B ^ 2) * (s / (2 * Fintype.card J) * ‖v‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left l t0

/-- The largest eigenvalue of a half estimate is bounded if the kicks from single data are. -/
theorem top_le (hN : 2 ≤ Fintype.card J) (hn : ∀ i, |h| * ‖ξ i‖ ≤ B) (β : J → ι) : h ^ 2 * top ξ β ≤ B ^ 2 / 2 := by
  rcases eq_or_ne h 0 with rfl | h0
  · have : 0 ≤ B ^ 2 / 2 := by positivity
    simpa using this
  have h2 : 0 < h ^ 2 := by positivity
  have k : top ξ β ≤ B ^ 2 / 2 / h ^ 2 := CostRule.lmax_le_of (Rb_sym 1 β) (by positivity) fun x => by
    have a := half_le hN hn β x
    rw [← CutSharp.Rb_scale ξ h β] at a
    change ⟪h ^ 2 • Rb ξ 1 β x, x⟫ ≤ _ at a
    rw [real_inner_smul_left] at a
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]; linarith
  rw [le_div_iff₀ h2] at k; linarith

/-- The mean excess over the cut is bounded if the kicks from single data are. -/
theorem exc_le (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hN : 2 ≤ Fintype.card J) (hn : ∀ i, |h| * ‖ξ i‖ ≤ B) : exc J w ξ h ≤ B ^ 2 / 2 := by
  have p0 : ∀ β : J → ι, 0 ≤ pr w β := pr_nonneg w0
  have p1 : ∑ β : J → ι, pr w β = 1 := pr_sum w1
  calc exc J w ξ h ≤ ∑ β : J → ι, pr w β * (B ^ 2 / 2) := sum_le_sum fun β _ =>
        mul_le_mul_of_nonneg_left (max_le (by linarith [top_le (ξ := ξ) hN hn β]) (by positivity)) (p0 β)
    _ = B ^ 2 / 2 := by rw [← sum_mul, p1, one_mul]

end noise

/-- For large `N` the bound `√N d ≤ C₀` gives `d ≤ ρ`. -/
theorem near_mode {N d C₀ ρ : ℝ} (ρ0 : 0 < ρ) (d0 : 0 ≤ d) (N0 : 0 < N) (h : √N * d ≤ C₀) (big : (C₀ / ρ) ^ 2 ≤ N) : d ≤ ρ := by
  have s0 : 0 < √N := sqrt_pos.mpr N0
  have C0 : 0 ≤ C₀ := (mul_nonneg s0.le d0).trans h
  have a : C₀ / ρ ≤ √N := le_sqrt_of_sq_le big
  rw [div_le_iff₀ ρ0] at a
  exact le_of_mul_le_mul_left (h.trans a) s0

/-- **The start is near the mode.** For large `N` the bound `√N d ≤ C₀` puts the start into the ball in which the noise has a lower bound. -/
theorem near_start {κ ς r : ℝ} (κ1 : 1 ≤ κ) (ς0 : 0 < ς) (r0 : 0 < r) (C₀ : ℝ) : ∃ ρ : ℝ, ρ ≤ r ∧ 16 * (κ * ρ) ^ 2 ≤ ς ∧ ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ (n : ℕ) (d : ℝ), N₀ ≤ n → 0 ≤ d → √n * d ≤ C₀ → d ≤ ρ := by
  have κ0 : 0 < κ := zero_lt_one.trans_le κ1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min r (√ς / (4 * κ)) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; exact lt_min r0 (by positivity)
  refine ⟨ρ, by rw [hρ]; exact min_le_left _ _, ?_, ⌈(C₀ / ρ) ^ 2⌉₊ + 1, by omega, fun n d hn d0 hd => ?_⟩
  · have a : κ * ρ ≤ √ς / 4 := by
      calc κ * ρ ≤ κ * (√ς / (4 * κ)) := by gcongr; rw [hρ]; exact min_le_right _ _
        _ = √ς / 4 := by field_simp
    calc 16 * (κ * ρ) ^ 2 ≤ 16 * (√ς / 4) ^ 2 := by gcongr
      _ = ς := by rw [div_pow, sq_sqrt ς0.le]; ring
  · have n0 : 0 < n := by omega
    have b : (C₀ / ρ) ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(C₀ / ρ) ^ 2⌉₊ ≤ n))
    exact near_mode ρ0 d0 (by exact_mod_cast n0) hd b

universe u v

/-- **The noise at a point near the mode.** The lower bound `α` of the mean cut estimate and the bound `L` of the mean excess come before the data set. -/
theorem noise_at {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J : Type*} [Fintype J] [DecidableEq J]
    (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ ρ : ℝ} (κ1 : 1 ≤ κ) (ς0 : 0 < ς) (r0 : 0 < r) (β0 : 0 < β₀) (β01 : β₀ ≤ β₁) (ρr : ρ ≤ r)
    (ρς : 16 * (κ * ρ) ^ 2 ≤ ς) : ∃ α L : ℝ, 0 < α ∧ 0 ≤ L ∧ ∀ {ι : Type u} [Fintype ι], 0 < Fintype.card ι → ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E},
      Data g m H κ l ς r → ∀ q₀, ‖q₀ - m‖ ≤ ρ → ∀ h, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ →
        (∀ e, α * ‖e‖ ^ 2 ≤ ⟪Cm (pr (unif ι)) (fun β : J → ι => Rb (fun i => err g i q₀) h β) (3 / 2) e, e⟫) ∧
          exc J (unif ι) (fun i => err g i q₀) h ≤ L := by
  have κ0 : 0 < κ := zero_lt_one.trans_le κ1
  have β10 : 0 < β₁ := β0.trans_le β01
  have J0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast (show 0 < Fintype.card J by omega)
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * β₁ * (κ * (1 + r)) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  refine ⟨min 1 (3 / B ^ 2) * (β₀ ^ 2 * (ς / 4) / (2 * Fintype.card J)), B ^ 2 / 2, by positivity, by positivity, ?_⟩
  intro ι _ N0 g m H D q₀ hq h h1 h2
  obtain ⟨N, hNN⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  have N1 : 0 < N := by rw [hNN]; exact_mod_cast N0
  rw [← hNN] at h1 h2
  have h0 : 0 < h := by
    have : 0 < N * h := β0.trans_le h1
    exact (mul_pos_iff_of_pos_left N1).mp this
  have hn : ∀ i, |h| * ‖err g i q₀‖ ≤ B := fun i => by
    rw [abs_of_pos h0]
    calc h * ‖err g i q₀‖ ≤ h * (2 * Fintype.card ι * (κ * (1 + r))) := by gcongr; exact err_le D i (hq.trans ρr)
      _ = 2 * (N * h) * (κ * (1 + r)) := by rw [hNN]; ring
      _ ≤ _ := by rw [hB]; gcongr
  refine ⟨cut_full unif_nonneg (unif_sum N0) (err_mean N0 g q₀) hN B0 hn fun v => ?_, exc_le unif_nonneg (unif_sum N0) hN hn⟩
  calc β₀ ^ 2 * (ς / 4) * ‖v‖ ^ 2 ≤ (N * h) ^ 2 * (ς / 4) * ‖v‖ ^ 2 := by gcongr
    _ = h ^ 2 * ((Fintype.card ι : ℝ) ^ 2 * (ς / 4 * ‖v‖ ^ 2)) := by rw [hNN]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (err_low D N0 ρr ρς hq v) (sq_nonneg h)

/-- **The noise at the start.** The same bounds for all points `q₀` with `√N |q₀ - m| ≤ C₀`, for large `N`. -/
theorem noise_start {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J : Type*} [Fintype J] [DecidableEq J]
    (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ : ℝ} (κ1 : 1 ≤ κ) (ς0 : 0 < ς) (r0 : 0 < r) (β0 : 0 < β₀) (β01 : β₀ ≤ β₁) (C₀ : ℝ) :
    ∃ α L : ℝ, 0 < α ∧ 0 ≤ L ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ {ι : Type u} [Fintype ι], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E},
      Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ h, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ →
        (∀ e, α * ‖e‖ ^ 2 ≤ ⟪Cm (pr (unif ι)) (fun β : J → ι => Rb (fun i => err g i q₀) h β) (3 / 2) e, e⟫) ∧
          exc J (unif ι) (fun i => err g i q₀) h ≤ L := by
  obtain ⟨ρ, ρr, ρς, N₀, N1, near⟩ := near_start κ1 ς0 r0 C₀
  obtain ⟨α, L, α0, L0, noise⟩ := noise_at.{u, v} (E := E) (l := l) hN κ1 ς0 r0 β0 β01 ρr ρς
  refine ⟨α, L, α0, L0, N₀, N1, ?_⟩
  intro ι _ hn g m H D q₀ hq
  exact noise (N1.trans_le hn) D q₀ (near _ _ hn (norm_nonneg _) hq)

/-! ### The target -/

section target

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] {g : ι → E → E} {m : E} {H : E →L[ℝ] E} {κ l ς r N : ℝ}

theorem form_N (N : ℝ) (H : E →L[ℝ] E) (x : E) : ⟪(N • H) x, x⟫ = N * ⟪H x, x⟫ := by
  change ⟪N • H x, x⟫ = _
  rw [real_inner_smul_left]

theorem symm_N (D : Data g m H κ l ς r) (N : ℝ) (x y : E) : ⟪(N • H) x, y⟫ = ⟪x, (N • H) y⟫ := by
  change ⟪N • H x, y⟫ = ⟪x, N • H y⟫
  rw [real_inner_smul_left, real_inner_smul_right, D.symm]

theorem low_N (D : Data g m H κ l ς r) (N0 : 0 ≤ N) (x : E) : N * l * ‖x‖ ^ 2 ≤ ⟪(N • H) x, x⟫ := by
  rw [form_N, mul_assoc]; exact mul_le_mul_of_nonneg_left (D.low x) N0

theorem pos_N (D : Data g m H κ l ς r) (N0 : 0 < N) (x : E) (hx : x ≠ 0) : 0 < ⟪(N • H) x, x⟫ :=
  (mul_pos (mul_pos N0 D.l0) (pow_pos (norm_pos_iff.mpr hx) 2)).trans_le (low_N D N0.le x)

theorem top_form (D : Data g m H κ l ς r) (x : E) : ⟪H x, x⟫ ≤ κ * ‖x‖ ^ 2 :=
  calc ⟪H x, x⟫ ≤ ‖H x‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ κ * ‖x‖ * ‖x‖ := by gcongr; exact D.top x
    _ = _ := by ring

/-- The curvature `h² N H` is small for large `N`. -/
theorem curv (D : Data g m H κ l ς r) {h β₁ t : ℝ} (N0 : 0 < N) (h0 : 0 ≤ h) (h2 : N * h ≤ β₁) (big : κ * β₁ ^ 2 ≤ t * N) (x : E) :
    h ^ 2 * ⟪(N • H) x, x⟫ ≤ t * ‖x‖ ^ 2 := by
  have κ0 : 0 ≤ κ := zero_le_one.trans D.κ1
  have b : N * (h ^ 2 * N * κ) ≤ N * t := by
    calc N * (h ^ 2 * N * κ) = κ * (N * h) ^ 2 := by ring
      _ ≤ κ * β₁ ^ 2 := by gcongr
      _ ≤ _ := by linarith
  have b' := le_of_mul_le_mul_left b N0
  rw [form_N]
  calc h ^ 2 * (N * ⟪H x, x⟫) ≤ h ^ 2 * (N * (κ * ‖x‖ ^ 2)) := by gcongr; exact top_form D x
    _ = h ^ 2 * N * κ * ‖x‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

end target

/-! ### The rate -/

/-- **The rate of the reference chain is of the order `1 / N`.** `Qh` and `rg` are the constants of `prop:gauss-rate` for the target with the smallest curvature
`N l`. -/
theorem rate_low {N h γ α l β₀ β₁ γ₀ γ₁ : ℝ} (N0 : 0 < N) (l0 : 0 < l) (β0 : 0 < β₀) (γ0 : 0 < γ₀) (h1 : β₀ ≤ N * h) (h2 : N * h ≤ β₁) (g1 : γ₀ ≤ γ)
    (g2 : γ ≤ γ₁) (α0 : 0 ≤ α) (α1 : α ≤ 1) (big : 2 * γ₁ * β₁ ≤ N) :
    0 ≤ Qh h (exp (-γ * h)) α (N * l) ∧ Qh h (exp (-γ * h)) α (N * l) ≤ 2 * γ₁ / (β₀ * l) ∧
      γ₀ * β₀ / (4.375 + 2.5 * (2 * γ₁ / (β₀ * l))) / N ≤ rg h (exp (-γ * h)) α (N * l) ∧ rg h (exp (-γ * h)) α (N * l) ≤ 1 := by
  have h0 : 0 < h := (mul_pos_iff_of_pos_left N0).mp (β0.trans_le h1)
  have γp : 0 < γ := γ0.trans_le g1
  have γ1 : 0 < γ₁ := γp.trans_le g2
  obtain ⟨c, hc⟩ : ∃ c, c = exp (-γ * h) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * γ * h := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t ≤ 1 := by
    have a : N * t ≤ N * 1 := by
      calc N * t = 2 * γ * (N * h) := by rw [ht]; ring
        _ ≤ 2 * γ₁ * β₁ := by gcongr
        _ ≤ N * 1 := by linarith
    exact le_of_mul_le_mul_left a N0
  have c0 : 0 < c := by rw [hc]; exact exp_pos _
  have c1 : 1 - c ≤ γ * h := by have := add_one_le_exp (-γ * h); rw [hc]; linarith
  have c2 : c < 1 := by rw [hc, exp_lt_one_iff]; nlinarith [mul_pos γp h0]
  have c3 : t / 2 ≤ 1 - c ^ 2 := by
    have e : c ^ 2 = (exp t)⁻¹ := by rw [hc, ← exp_nat_mul, ← exp_neg, ht]; congr 1; push_cast; ring
    have a : (exp t)⁻¹ ≤ (1 + t)⁻¹ := inv_anti₀ (by linarith) (by linarith [add_one_le_exp t])
    have b : (1 + t)⁻¹ ≤ 1 - t / 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    rw [e]; linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Qh h c α (N * l) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by
    rw [hQ, Qh]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have Q1 : Q ≤ 2 * γ₁ / (β₀ * l) := by
    rw [hQ, Qh, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (1 - c) * (1 - c + α) * (β₀ * l) ≤ γ * h * 2 * (N * h * l) := by
          refine mul_le_mul ?_ (by gcongr) (by positivity) (by positivity)
          exact mul_le_mul c1 (by linarith) (by linarith) (by positivity)
      _ = 2 * γ * (h ^ 2 * (N * l)) := by ring
      _ ≤ _ := by gcongr
  rw [← hc, ← hQ, rg, ← hQ]
  have d0 : 0 < 4.375 + 2.5 * Q := by positivity
  refine ⟨Q0, Q1, ?_, ?_⟩
  · have a : γ₀ * β₀ / N ≤ 1 - c ^ 2 := by
      refine le_trans ?_ c3
      rw [div_le_iff₀ N0]
      calc γ₀ * β₀ ≤ γ * (N * h) := by gcongr
        _ = t / 2 * N := by rw [ht]; ring
    calc _ = γ₀ * β₀ / N / (4.375 + 2.5 * (2 * γ₁ / (β₀ * l))) := by ring
      _ ≤ (1 - c ^ 2) / (4.375 + 2.5 * Q) := div_le_div₀ (by nlinarith) a d0 (by gcongr)
  · rw [div_le_one d0]; nlinarith

/-- After `T₀ N` steps the factor `(1 - r) ^ k` is at most `exp (-ρ T₀)`, if the rate `r` is at least `ρ / N`. -/
theorem pow_exp {N r ρ T₀ : ℝ} {k : ℕ} (N0 : 0 < N) (ρ0 : 0 ≤ ρ) (h1 : ρ / N ≤ r) (h2 : r ≤ 1) (hk : T₀ * N ≤ k) : (1 - r) ^ k ≤ exp (-(ρ * T₀)) := by
  have a : (1 - r) ^ k ≤ exp (-r) ^ k := pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg r) k
  refine a.trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  have b : ρ / N * (T₀ * N) ≤ r * k := by
    calc ρ / N * (T₀ * N) ≤ ρ / N * k := by gcongr
      _ ≤ r * k := by gcongr
  have e : ρ / N * (T₀ * N) = ρ * T₀ := by field_simp
  linarith

end RTS.BigWinNoise
