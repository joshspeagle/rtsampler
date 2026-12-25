import RTS.HighDim.ExactGradients.PeriodTwoCycle

/-!
# Period doubling of the limit map at `h = 2` (paper: `thm:limit-chain`(i))

* `exchange`: two states `(R, ±Q)` with `Q ≠ 0` and `Q² < R` that the limit map exchanges exist only for `h > 2`.
* `branch`: such a pair exists for `h > 2` and tends to the fixed point as `h` decreases to `2`.

With `P a = a tanh (a/2)`, an exchanged pair has two midpoint rapidities `a > b` with `P a + P b = h²` and
`a / cosh (a/2) = b / cosh (b/2)`. The trapezoidal rule for the convex function `P` of `log a` gives `P a + P b > 4`.
-/

open Real Filter Topology Set

namespace RTS.LimitDoubling

open LimitOrbit LimitTwoCycle

/-- `a P'(a)`. -/
noncomputable def kk (a : ℝ) : ℝ := a * tanh (a / 2) + a ^ 2 / 2 * (1 - tanh (a / 2) ^ 2)

theorem hasDerivAt_half (a : ℝ) :
    HasDerivAt (fun a : ℝ => tanh (a / 2)) ((1 - tanh (a / 2) ^ 2) * (1 / 2)) a := by
  have hc := (cosh_pos (a / 2)).ne'
  have i := (hasDerivAt_id' a).div_const 2
  have := ((hasDerivAt_sinh _).comp a i).div ((hasDerivAt_cosh _).comp a i) hc
  simp only [Function.comp_def] at this
  refine (this.congr_of_eventuallyEq (.of_forall fun a => tanh_eq_sinh_div_cosh _)).congr_deriv ?_
  rw [tanh_eq_sinh_div_cosh]; field_simp

theorem hasDerivAt_kk (a : ℝ) :
    HasDerivAt kk (tanh (a / 2) + (1 - tanh (a / 2) ^ 2) * (a * (3 / 2 - a * tanh (a / 2) / 2))) a := by
  have h1 := hasDerivAt_half a
  have h2 := ((hasDerivAt_id' a).fun_mul h1).fun_add
    (((hasDerivAt_pow 2 a).div_const 2).fun_mul ((h1.fun_pow 2).const_sub 1))
  exact h2.congr_deriv (by push_cast; ring)

theorem deriv_pos {a : ℝ} (a0 : 0 < a) :
    0 < tanh (a / 2) + (1 - tanh (a / 2) ^ 2) * (a * (3 / 2 - a * tanh (a / 2) / 2)) := by
  have t0 := tanh_pos (by linarith : 0 < a / 2)
  have s0 : 0 < 1 - tanh (a / 2) ^ 2 := by linarith [tanh_sq_lt_one (a / 2)]
  have s1 : (1 - tanh (a / 2) ^ 2) * cosh (a / 2) ^ 2 = 1 := by
    have := (cosh_pos (a / 2)).ne'
    rw [tanh_eq_sinh_div_cosh]; field_simp; linarith [cosh_sq (a / 2)]
  have c1 : 1 + a ^ 2 / 8 ≤ cosh (a / 2) := by
    have e : cosh (a / 2) = 1 + 2 * sinh (a / 4) ^ 2 := by
      rw [show a / 2 = 2 * (a / 4) by ring, cosh_two_mul, cosh_sq]; ring
    have : a / 4 ≤ sinh (a / 4) := self_le_sinh_iff.mpr (by linarith)
    rw [e]; nlinarith
  have c2 : a ^ 2 / 2 ≤ cosh (a / 2) ^ 2 := by nlinarith [sq_nonneg (1 - a ^ 2 / 8), sq_nonneg a]
  have s2 : (1 - tanh (a / 2) ^ 2) * (a ^ 2 / 2) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left c2 s0.le).trans s1.le
  have s3 := mul_le_mul_of_nonneg_right s2 t0.le
  have s4 := mul_pos a0 s0
  nlinarith

theorem kk_strictMono : StrictMonoOn kk (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun a _ => (hasDerivAt_kk a).continuousAt.continuousWithinAt)
    fun a ha => by rw [interior_Ioi] at ha; rw [(hasDerivAt_kk a).deriv]; exact deriv_pos ha

/-- `P` lies above its tangent at `a`, as a function of `log a`. -/
theorem tangent {a b : ℝ} (b0 : 0 < b) (hab : b < a) : P a - P b < (log a - log b) * kk a := by
  have d : ∀ y, 0 < y → HasDerivAt (fun y => P y - P a + (log a - log y) * kk a) ((kk y - kk a) / y) y :=
    fun y y0 => by
      have h1 := ((hasDerivAt_P y0).sub_const (P a)).fun_add
        (((hasDerivAt_log y0.ne').const_sub (log a)).mul_const (kk a))
      refine h1.congr_deriv ?_
      generalize kk a = K
      rw [kk]; field_simp; ring
  have m := strictAntiOn_of_deriv_neg (convex_Icc b a)
    (fun y hy => (d y (b0.trans_le hy.1)).continuousAt.continuousWithinAt) (fun y hy => by
      rw [interior_Icc] at hy
      have y0 := b0.trans hy.1
      rw [(d y y0).deriv]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (kk_strictMono y0 (b0.trans hab) hy.2)) y0)
  have := m (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  simp only [sub_self, zero_mul, add_zero] at this
  linarith

/-- The trapezoidal rule for `log cosh (a/2) = ∫ P(a)/2 d(log a)`. -/
theorem trapezoid {a b : ℝ} (b0 : 0 < b) (hab : b < a) :
    log (cosh (a / 2)) - log (cosh (b / 2)) < (log a - log b) * (P a + P b) / 4 := by
  have d : ∀ x, 0 < x → HasDerivAt
      (fun x => (log x - log b) * (P x + P b) / 4 - (log (cosh (x / 2)) - log (cosh (b / 2))))
      ((P b - P x + (log x - log b) * kk x) / (4 * x)) x := fun x x0 => by
    have h1 := (((hasDerivAt_log x0.ne').sub_const (log b)).fun_mul ((hasDerivAt_P x0).add_const (P b))).div_const 4
    have h2 := (((hasDerivAt_id' x).div_const 2).cosh.log (cosh_pos _).ne').sub_const (log (cosh (b / 2)))
    refine (h1.fun_sub h2).congr_deriv ?_
    have := (cosh_pos (x / 2)).ne'
    generalize P b = p
    rw [P_of_nonneg x0.le, kk, tanh_eq_sinh_div_cosh]
    field_simp; ring
  have m := strictMonoOn_of_deriv_pos (convex_Icc b a)
    (fun y hy => (d y (b0.trans_le hy.1)).continuousAt.continuousWithinAt) (fun y hy => by
      rw [interior_Icc] at hy
      have y0 := b0.trans hy.1
      rw [(d y y0).deriv]
      have := tangent b0 hy.1
      exact div_pos (by linarith) (by linarith))
  have := m (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  simp only [sub_self, zero_mul, zero_div] at this
  linarith

/-- `a / cosh (a/2)` is larger at `a` than at `b` when `P a + P b ≤ 4` and `b < a`. -/
theorem level_lt {a b : ℝ} (b0 : 0 < b) (hab : b < a) (e : P a + P b ≤ 4) :
    b ^ 2 - P b ^ 2 < a ^ 2 - P a ^ 2 := by
  have a0 := b0.trans hab
  have t := trapezoid b0 hab
  have l : 0 < log a - log b := sub_pos.mpr (log_lt_log b0 hab)
  have t' : log (cosh (a / 2)) - log (cosh (b / 2)) < log a - log b := by nlinarith
  have key : ∀ x, 0 < x → x ^ 2 - P x ^ 2 = (x / cosh (x / 2)) ^ 2 := fun x x0 => by
    have h1 := (cosh_pos (x / 2)).ne'
    have h2 := cosh_sq (x / 2)
    rw [P_of_nonneg x0.le, tanh_eq_sinh_div_cosh]
    field_simp; linarith
  have ca := cosh_pos (a / 2)
  have cb := cosh_pos (b / 2)
  have lt : b / cosh (b / 2) < a / cosh (a / 2) := by
    rw [← log_lt_log_iff (by positivity) (by positivity), log_div b0.ne' cb.ne', log_div a0.ne' ca.ne']
    linarith
  rw [key a a0, key b b0]
  exact pow_lt_pow_left₀ lt (by positivity) two_ne_zero

variable {h : ℝ}

/-- The midpoint rapidity of a state that the limit map reflects (the converse of `LimitTwoCycle.flip`). -/
theorem rapidity {R Q : ℝ} (h0 : 0 < h) (hm : Q ^ 2 < R) (hF : F h (R, Q) = (R, -Q)) :
    ∃ a, 0 < a ∧ h ^ 2 * rr h R Q = a ^ 2 ∧ h * (Q + h / 2) = P a := by
  obtain ⟨r, hrd⟩ : ∃ r, r = rr h R Q := ⟨_, rfl⟩
  obtain ⟨p, hpd⟩ : ∃ p, p = pp h Q := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrd, rr]; nlinarith [sq_nonneg (Q + h / 2)]
  have hp : p ^ 2 < r := by rw [hrd, hpd, rr, pp]; nlinarith
  have e1 : ee h r p + h / 2 = -Q := by rw [hrd, hpd]; exact congrArg Prod.snd hF
  have hs := sqrt_pos.mpr hr
  have hs2 : √r ^ 2 = r := sq_sqrt hr.le
  have hlt : |p / √r| < 1 := by
    rw [abs_div, abs_of_pos hs, div_lt_one hs]
    exact abs_lt_of_sq_lt_sq (by rwa [hs2]) hs.le
  have hη := tanh_atanh hlt
  set η := atanh (p / √r)
  have pe : p = √r * tanh η := by rw [hη]; field_simp
  have pq : p = Q + h / 2 := hpd
  have ev : √r * tanh (η - h * √r) = -(√r * tanh η) := by
    rw [← ee_tanh hr, ← pe]; linarith
  have et : tanh (η - h * √r) = tanh (-η) := by
    rw [tanh_neg]; exact mul_left_cancel₀ hs.ne' (by linarith)
  have eη : h * √r = 2 * η := by linarith [tanh_injective et]
  refine ⟨h * √r, by positivity, by rw [mul_pow, hs2, hrd], ?_⟩
  rw [P_of_nonneg (by positivity), show h * √r / 2 = η by linarith, ← pq]
  nth_rewrite 1 [pe]
  ring

theorem exchange_pos {R Q : ℝ} (h0 : 0 < h) (hm : Q ^ 2 < R) (q0 : 0 < Q) (h1 : F h (R, Q) = (R, -Q))
    (h2 : F h (R, -Q) = (R, Q)) : 2 < h := by
  obtain ⟨a, a0, a1, a2⟩ := rapidity h0 hm h1
  obtain ⟨b, b0, b1, b2⟩ := rapidity (R := R) (Q := -Q) h0 (by rw [neg_sq]; exact hm) (by rw [neg_neg]; exact h2)
  by_contra hc
  have hc : h ≤ 2 := not_lt.mp hc
  have hab : b < a := by
    refine lt_of_pow_lt_pow_left₀ 2 a0.le ?_
    rw [← a1, ← b1, rr, rr]
    nlinarith [mul_pos (mul_pos h0 h0) (mul_pos h0 q0)]
  have := level_lt b0 hab (by rw [← a2, ← b2]; nlinarith)
  rw [← a1, ← b1, ← a2, ← b2, rr, rr] at this
  have e : h ^ 2 * (R + h * -Q + h ^ 2 / 4) - (h * (-Q + h / 2)) ^ 2 =
      h ^ 2 * (R + h * Q + h ^ 2 / 4) - (h * (Q + h / 2)) ^ 2 := by ring
  exact absurd this (by rw [e]; exact lt_irrefl _)

/-- `thm:limit-chain`(i): the limit map exchanges two states `(R, ±Q)` with `Q ≠ 0` only for `h > 2`. -/
theorem exchange {R Q : ℝ} (h0 : 0 < h) (hm : Q ^ 2 < R) (hQ : Q ≠ 0) (h1 : F h (R, Q) = (R, -Q))
    (h2 : F h (R, -Q) = (R, Q)) : 2 < h := by
  rcases lt_or_gt_of_ne hQ with q | q
  · exact exchange_pos (Q := -Q) h0 (by rw [neg_sq]; exact hm) (neg_pos.mpr q) (by rw [neg_neg]; exact h2)
      (by rw [neg_neg]; exact h1)
  · exact exchange_pos h0 hm q h1 h2

/-- Two midpoint rapidities on one level give a pair of states that the limit map exchanges. -/
theorem pair {a b : ℝ} (h0 : 0 < h) (b0 : 0 < b) (hab : b < a) (e1 : P a + P b = h ^ 2)
    (e2 : a ^ 2 - h ^ 2 * P a = b ^ 2 - h ^ 2 * P b) {R Q : ℝ} (hQ : Q = (P a - P b) / (2 * h))
    (hR : R = (a ^ 2 + b ^ 2) / (2 * h ^ 2) - h ^ 2 / 4) :
    Q ≠ 0 ∧ Q ^ 2 < R ∧ F h (R, Q) = (R, -Q) ∧ F h (R, -Q) = (R, Q) := by
  have a0 := b0.trans hab
  have pa := P_of_nonneg a0.le
  have pb := P_of_nonneg b0.le
  have hne : P b < P a := P_strictMono hab
  generalize P a = pA at *
  generalize P b = pB at *
  have hQ' : 2 * h * Q = pA - pB := by rw [hQ]; field_simp
  have e3 : h ^ 2 * (pA - pB) = a ^ 2 - b ^ 2 := by linarith
  have f1 := flip (R := R) (Q := Q) h0 a0 (by
    rw [rr, hR]
    have : h * Q = (a ^ 2 - b ^ 2) / (2 * h ^ 2) := by
      rw [← e3]; field_simp; linarith
    rw [this]; field_simp; ring) (by rw [← pa]; linarith)
  have f2 := flip (R := R) (Q := -Q) h0 b0 (by
    rw [rr, hR]
    have : h * -Q = -((a ^ 2 - b ^ 2) / (2 * h ^ 2)) := by
      rw [← e3]; field_simp; linarith
    rw [this]; field_simp; ring) (by rw [← pb]; linarith)
  rw [neg_neg] at f2
  exact ⟨by rw [hQ]; exact div_ne_zero (by linarith) (by positivity), f1.2, f1.1, f2.1⟩

/-- For `h > 2`, just below the rapidity `δ` of the fixed point, `a² - h² P a` is larger at `b` than at its partner. -/
theorem below {δ b₀ : ℝ} (h2 : 2 < h) (d0 : 0 < δ) (hd : P δ = h ^ 2 / 2) (hb : b₀ < δ) :
    ∃ b, b₀ < b ∧ b < δ ∧ G (h ^ 2 - P b) ^ 2 - h ^ 2 * P (G (h ^ 2 - P b)) < b ^ 2 - h ^ 2 * P b := by
  have h0 : 0 < h := by linarith
  have hd' : 2 * δ * tanh (δ / 2) = h ^ 2 := by rw [P_of_nonneg d0.le] at hd; linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun a => a ^ 2 - h ^ 2 * P a := ⟨_, rfl⟩
  have k2 : kap δ < -2 := by
    have := (stable_iff h0 d0 hd').2.2.mpr h2
    rw [J, Matrix.trace_fin_two_of] at this; linarith
  obtain ⟨w', hw', w0⟩ : ∃ w', HasDerivAt W w' δ ∧ w' < 0 := by
    refine ⟨2 * δ - h ^ 2 * (tanh (δ / 2) + δ / 2 * (1 - tanh (δ / 2) ^ 2)), ?_, ?_⟩
    · rw [hW]
      exact ((hasDerivAt_pow 2 δ).congr_deriv (by simp)).fun_sub ((hasDerivAt_P d0).const_mul _)
    · rw [← hd']
      have : 2 * δ - 2 * δ * tanh (δ / 2) * (tanh (δ / 2) + δ / 2 * (1 - tanh (δ / 2) ^ 2)) = δ * (2 + kap δ) := by
        rw [kap]; ring
      rw [this]; exact mul_neg_of_pos_of_neg d0 (by linarith)
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ, 0 < ρ ∧ ∀ x, |x - δ| < ρ → x ≠ δ → (W x - W δ) / (x - δ) < 0 := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hw').eventually_lt_const w0
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨ρ, ρ0, h1⟩ := h1
    refine ⟨ρ, ρ0, fun x hx hne => ?_⟩
    have := h1 (y := x) (by rwa [dist_eq]) hne
    rwa [slope_def_field] at this
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun b => G (h ^ 2 - P b) := ⟨_, rfl⟩
  have cA : Continuous A := by
    rw [hA]; exact G.continuous.comp (continuous_const.sub P_continuous)
  have PA : ∀ b, P (A b) + P b = h ^ 2 := fun b => by rw [hA]; simp only [P_G]; ring
  have Aδ : A δ = δ := by rw [hA]; simp only; rw [hd, show h ^ 2 - h ^ 2 / 2 = P δ by rw [hd]; ring, G_P]
  have Agt : ∀ b, b < δ → δ < A b := fun b hb => by
    have h1 := P_strictMono hb
    have h2 := PA b
    exact P_strictMono.lt_iff_lt.mp (by linarith)
  have e1 : ∀ᶠ b in 𝓝 δ, |A b - δ| < ρ := by
    have := (cA.tendsto δ).eventually (Metric.ball_mem_nhds _ ρ0)
    filter_upwards [this] with b hb
    have hb : dist (A b) (A δ) < ρ := hb
    rwa [Aδ, dist_eq] at hb
  have e2 : ∀ᶠ b in 𝓝 δ, |b - δ| < ρ := by
    filter_upwards [Metric.ball_mem_nhds δ ρ0] with b hb
    have hb : dist b δ < ρ := hb
    rwa [dist_eq] at hb
  have e3 := (e1.and (e2.and (lt_mem_nhds hb))).filter_mono (nhdsWithin_le_nhds (s := Iio δ))
  obtain ⟨b, ⟨i1, i2, i3⟩, i4⟩ := (e3.and self_mem_nhdsWithin).exists
  have i4 : b < δ := i4
  have j1 := hρ _ i1 (Agt b i4).ne'
  have j2 := hρ _ i2 i4.ne
  rw [div_neg_iff] at j1 j2
  have l1 := Agt b i4
  have goal : W (A b) < W b := by
    rcases j1 with ⟨-, j1⟩ | ⟨j1, -⟩
    · linarith
    · rcases j2 with ⟨j2, -⟩ | ⟨-, j2⟩
      · linarith
      · linarith
  rw [hW, hA] at goal
  exact ⟨b, i3, i4, goal⟩

/-- `thm:limit-chain`(i): for `h > 2` the limit map exchanges two states `(R, ±Q)`, and they tend to the fixed point as `h`
decreases to `2`. -/
theorem branch {ε : ℝ} (ε0 : 0 < ε) : ∃ h₁, 2 < h₁ ∧ ∀ h, 2 < h → h < h₁ → ∃ R Q : ℝ, Q ≠ 0 ∧ Q ^ 2 < R ∧
    F h (R, Q) = (R, -Q) ∧ F h (R, -Q) = (R, Q) ∧ |Q| < ε ∧
    ∀ δ, 0 < δ → 2 * δ * tanh (δ / 2) = h ^ 2 → |R - δ / sinh δ| < ε := by
  obtain ⟨d, hd⟩ : ∃ d, d = G 2 := ⟨_, rfl⟩
  have Pd : P d = 2 := by rw [hd, P_G]
  have P0 : P 0 = 0 := by simp [P]
  have d0 : 0 < d := P_strictMono.lt_iff_lt.mp (by rw [Pd, P0]; norm_num)
  have cG : Continuous G := G.continuous
  have cP := P_continuous
  obtain ⟨A, hA⟩ : ∃ A : ℝ × ℝ → ℝ, A = fun w => G (w.1 ^ 2 - P w.2) := ⟨_, rfl⟩
  have cA : Continuous A := by rw [hA]; fun_prop
  have Ad : A (2, d) = d := by rw [hA]; simp only; rw [Pd, hd]; norm_num
  -- closeness to the fixed point near `(2, d)`
  obtain ⟨ρ1, hρ1⟩ : ∃ ρ1 : ℝ × ℝ → ℝ, ρ1 = fun w =>
    ((A w ^ 2 + w.2 ^ 2) / (2 * w.1 ^ 2) - w.1 ^ 2 / 4) - ((G (w.1 ^ 2 / 2) / w.1) ^ 2 - w.1 ^ 2 / 4) := ⟨_, rfl⟩
  obtain ⟨ρ2, hρ2⟩ : ∃ ρ2 : ℝ × ℝ → ℝ, ρ2 = fun w => (P (A w) - P w.2) / (2 * w.1) := ⟨_, rfl⟩
  have c1 : ContinuousAt ρ1 (2, d) := by
    rw [hρ1]
    have s1 : Continuous fun w : ℝ × ℝ => A w ^ 2 + w.2 ^ 2 := by fun_prop
    have s2 : Continuous fun w : ℝ × ℝ => 2 * w.1 ^ 2 := by fun_prop
    have s3 : Continuous fun w : ℝ × ℝ => G (w.1 ^ 2 / 2) := cG.comp (by fun_prop)
    have s4 : Continuous fun w : ℝ × ℝ => w.1 ^ 2 / 4 := by fun_prop
    have h1 : ContinuousAt (fun w : ℝ × ℝ => (A w ^ 2 + w.2 ^ 2) / (2 * w.1 ^ 2)) (2, d) :=
      ContinuousAt.div₀ s1.continuousAt s2.continuousAt (by norm_num)
    have h2 : ContinuousAt (fun w : ℝ × ℝ => G (w.1 ^ 2 / 2) / w.1) (2, d) :=
      ContinuousAt.div₀ s3.continuousAt continuous_fst.continuousAt (by norm_num)
    exact ContinuousAt.sub (ContinuousAt.sub h1 s4.continuousAt) (ContinuousAt.sub (ContinuousAt.pow h2 2) s4.continuousAt)
  have c2 : ContinuousAt ρ2 (2, d) := by
    rw [hρ2]
    have s1 : Continuous fun w : ℝ × ℝ => P (A w) - P w.2 := (cP.comp cA).sub (cP.comp continuous_snd)
    have s2 : Continuous fun w : ℝ × ℝ => 2 * w.1 := by fun_prop
    exact ContinuousAt.div₀ s1.continuousAt s2.continuousAt (by norm_num)
  have v1 : ρ1 (2, d) = 0 := by
    rw [hρ1]; simp only [Ad]
    rw [show ((2 : ℝ) ^ 2 / 2) = 2 by norm_num, ← hd]; ring
  have v2 : ρ2 (2, d) = 0 := by rw [hρ2]; simp only [Ad]; ring
  have n1 : ∀ᶠ w in 𝓝 ((2 : ℝ), d), |ρ1 w| < ε := by
    have := c1.eventually (Metric.ball_mem_nhds _ ε0)
    filter_upwards [this] with w hw
    have hw : dist (ρ1 w) (ρ1 (2, d)) < ε := hw
    rwa [v1, dist_zero_right, norm_eq_abs] at hw
  have n2 : ∀ᶠ w in 𝓝 ((2 : ℝ), d), |ρ2 w| < ε := by
    have := c2.eventually (Metric.ball_mem_nhds _ ε0)
    filter_upwards [this] with w hw
    have hw : dist (ρ2 w) (ρ2 (2, d)) < ε := hw
    rwa [v2, dist_zero_right, norm_eq_abs] at hw
  obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff.mp (n1.and n2)
  -- the lower end of the interval for `b`
  obtain ⟨b₀, b1, b2, b3⟩ : ∃ b₀, 0 < b₀ ∧ b₀ < d ∧ d - b₀ < η := by
    refine ⟨max (d / 2) (d - η / 2), ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact max_lt (by linarith) (by linarith)
    · linarith [le_max_right (d / 2) (d - η / 2)]
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → ℝ, f = fun w => (A w ^ 2 - w.1 ^ 2 * P (A w)) - (w.2 ^ 2 - w.1 ^ 2 * P w.2) := ⟨_, rfl⟩
  have cf : Continuous f := by rw [hf]; fun_prop
  have PA : ∀ w, P (A w) = w.1 ^ 2 - P w.2 := fun w => by rw [hA]; simp only [P_G]
  have f0 : 0 < f (2, b₀) := by
    have e := PA (2, b₀)
    simp only at e
    have lt : P b₀ < 2 := by rw [← Pd]; exact P_strictMono b2
    have hab : b₀ < A (2, b₀) := P_strictMono.lt_iff_lt.mp (by rw [e]; linarith)
    have := level_lt b1 hab (by rw [e]; linarith)
    rw [hf]; simp only
    rw [e] at this ⊢
    nlinarith
  have n3 : ∀ᶠ h in 𝓝 (2 : ℝ), 0 < f (h, b₀) :=
    (cf.comp (Continuous.prodMk_left b₀)).continuousAt.eventually (lt_mem_nhds f0)
  have n4 : ∀ᶠ h in 𝓝 (2 : ℝ), G (h ^ 2 / 2) < d + η := by
    have : Continuous fun h : ℝ => G (h ^ 2 / 2) := cG.comp (by fun_prop)
    refine this.continuousAt.eventually (gt_mem_nhds ?_)
    change G ((2 : ℝ) ^ 2 / 2) < d + η
    rw [show ((2 : ℝ) ^ 2 / 2) = 2 by norm_num, ← hd]; linarith
  obtain ⟨η', η0', hη'⟩ := Metric.eventually_nhds_iff.mp (n3.and n4)
  refine ⟨2 + min η η', by linarith [lt_min η0 η0'], fun h h2 hh => ?_⟩
  have h0 : 0 < h := by linarith
  have g1 : dist h 2 < η := by rw [dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left η η']
  have g2 : dist h 2 < η' := by rw [dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right η η']
  obtain ⟨m1, m2⟩ := hη' g2
  obtain ⟨D, hD⟩ : ∃ D, D = G (h ^ 2 / 2) := ⟨_, rfl⟩
  have PD : P D = h ^ 2 / 2 := by rw [hD, P_G]
  have dD : d < D := P_strictMono.lt_iff_lt.mp (by rw [Pd, PD]; nlinarith)
  obtain ⟨b', k1, k2, k3⟩ := below h2 (d0.trans dD) PD (b2.trans dD)
  -- the intermediate value theorem on `[b₀, b']`
  have cont : ContinuousOn (fun b => f (h, b)) (Icc b₀ b') := (cf.comp (Continuous.prodMk_right h)).continuousOn
  have neg : f (h, b') < 0 := by rw [hf, hA]; simp only; linarith
  obtain ⟨b, ⟨hb0, hb1⟩, hb⟩ := intermediate_value_Ioo' k1.le cont ⟨neg, m1⟩
  have hb : f (h, b) = 0 := hb
  have bD : b < D := hb1.trans k2
  have e1 := PA (h, b)
  simp only at e1
  have hab : b < A (h, b) := by
    refine P_strictMono.lt_iff_lt.mp ?_
    have := P_strictMono bD
    rw [e1]; linarith
  have hb' := hb
  rw [hf] at hb'
  simp only at hb'
  obtain ⟨q1, q2, q3, q4⟩ := pair h0 (b1.trans hb0) hab (by rw [e1]; ring) (by linarith) rfl rfl
  have near : dist (h, b) ((2 : ℝ), d) < η := by
    rw [Prod.dist_eq]
    refine max_lt g1 ?_
    change dist b d < η
    rw [dist_eq, abs_lt]
    rw [← hD] at m2
    constructor <;> linarith
  obtain ⟨r1, r2⟩ := hη near
  refine ⟨_, _, q1, q2, q3, q4, ?_, fun δ δ0 hδ => ?_⟩
  · rw [hρ2] at r2; exact r2
  · have eδ : δ = D := P_strictMono.injective (by rw [PD, P_of_nonneg δ0.le]; linarith)
    have hm := mid_eq h0 δ0 hδ
    rw [hρ1] at r1
    simp only at r1
    rw [← hD, ← eδ] at r1
    rw [show δ / sinh δ = (δ / h) ^ 2 - h ^ 2 / 4 by linarith]
    exact r1

end RTS.LimitDoubling
