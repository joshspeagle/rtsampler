import Mathlib

/-!
# The trajectory length of the unadjusted limit chain (paper: `thm:unadjusted`)

`ess P X n` is the number of independent values whose mean has the variance of the mean of `X₀, …, X_{n-1}`. For an
autoregression with lag-one autocorrelation `r` the effective sample size per value tends to `(1 - r)/(1 + r)` (`ess_limit`).
With trajectories of `ϑ/h` gradients this gives `eff r h ϑ` effective samples per gradient. The smallest efficiency of the
three observables is at most `(2/π) h`, with equality exactly at the quarter turn (`optimum`).
-/

open Real MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RTS.RadiusUnadjusted

/-- The variance factor `∑_{i, j < n} r^{|i - j|}` of the sum of `n` values of an autoregression. -/
noncomputable def SS (r : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, r ^ (max i j - min i j)

theorem geo (r : ℝ) (n : ℕ) : (1 - r) * ∑ i ∈ Finset.range n, r ^ (n - i) = r * (1 - r ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ∑ i ∈ Finset.range (n + 1), r ^ (n + 1 - i) = r * ∑ i ∈ Finset.range n, r ^ (n - i) + r := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.mp hi
        rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ']
      · simp
    rw [e, mul_add, mul_left_comm, ih, pow_succ]; ring

theorem SS_succ (r : ℝ) (n : ℕ) : SS r (n + 1) = SS r n + 2 * ∑ i ∈ Finset.range n, r ^ (n - i) + 1 := by
  have e : ∀ i ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1), r ^ (max i j - min i j) =
      ∑ j ∈ Finset.range n, r ^ (max i j - min i j) + r ^ (n - i) := fun i hi => by
    have := Finset.mem_range.mp hi
    rw [Finset.sum_range_succ, max_eq_right this.le, min_eq_left this.le]
  have e2 : ∑ j ∈ Finset.range (n + 1), r ^ (max n j - min n j) = ∑ i ∈ Finset.range n, r ^ (n - i) + 1 := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [max_eq_left this.le, min_eq_right this.le]
    · simp
  rw [SS, Finset.sum_range_succ, Finset.sum_congr rfl e, Finset.sum_add_distrib, e2, SS]; ring

theorem SS_closed (r : ℝ) (n : ℕ) : (1 - r) ^ 2 * SS r n = n * (1 - r ^ 2) - 2 * r * (1 - r ^ n) := by
  induction n with
  | zero => simp [SS]
  | succ n ih =>
    have g := geo r n
    rw [SS_succ]
    push_cast
    rw [pow_succ]
    linear_combination ih + 2 * (1 - r) * g

theorem SS_one (n : ℕ) : SS 1 n = (n : ℝ) ^ 2 := by simp [SS]; ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The effective sample size of the mean of `X₀, …, X_{n-1}`. -/
noncomputable def ess (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal Var[X 0; P] / ENNReal.ofReal Var[fun ω => (∑ i ∈ Finset.range n, X i ω) / n; P]

theorem var_mean [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) {v r : ℝ}
    (hc : ∀ i j, cov[X i, X j; P] = v * r ^ (max i j - min i j)) (n : ℕ) :
    Var[fun ω => (∑ i ∈ Finset.range n, X i ω) / n; P] = v * SS r n / (n : ℝ) ^ 2 := by
  have e : (fun ω => (∑ i ∈ Finset.range n, X i ω) / n) = fun ω => (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω) := by
    funext ω; rw [div_eq_inv_mul]
  rw [e, variance_const_mul, variance_fun_sum' fun i _ => hX i]
  simp only [hc, ← Finset.mul_sum]
  rw [SS, inv_pow]; ring

/-- Effective samples per value of an autoregression with lag-one autocorrelation `r`. -/
noncomputable def per (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 - r) / ENNReal.ofReal (1 + r)

/-- **The effective sample size of an autoregression.** If `X` has the autocorrelations `r^k`, `r ∈ [-1, 1]`, then the effective
sample size of `n` values divided by `n` tends to `(1 - r)/(1 + r)` (infinite at `r = -1`, zero at `r = 1`). -/
theorem ess_limit [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) {v r : ℝ} (v0 : 0 < v)
    (hc : ∀ i j, cov[X i, X j; P] = v * r ^ (max i j - min i j)) (h1 : -1 ≤ r) (h2 : r ≤ 1) :
    Tendsto (fun n : ℕ => ess P X n / n) atTop (𝓝 (per r)) := by
  have hv : Var[X 0; P] = v := by
    rw [← covariance_self (hX 0).aestronglyMeasurable.aemeasurable, hc]; simp
  have e : ∀ᶠ n : ℕ in atTop, ess P X n / n = 1 / ENNReal.ofReal (SS r n / n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [ess, hv, var_mean hX hc, ← ENNReal.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ← ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul' n0.le,
      show v * SS r n / (n : ℝ) ^ 2 * n = v * (SS r n / n) by field_simp, ENNReal.ofReal_mul v0.le,
      ENNReal.mul_inv (.inl (by simpa using v0)) (.inl ENNReal.ofReal_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simpa using v0) ENNReal.ofReal_ne_top, one_div, one_mul]
  refine Tendsto.congr' (EventuallyEq.symm e) ?_
  rcases h2.lt_or_eq with h | h
  · have l : Tendsto (fun n : ℕ => SS r n / n) atTop (𝓝 ((1 + r) / (1 - r))) := by
      have k : (1 - r) ≠ 0 := by linarith
      have l0 : Tendsto (fun n : ℕ => (1 + r) / (1 - r) - 2 * r / (1 - r) ^ 2 * ((1 - r ^ n) / n)) atTop
          (𝓝 ((1 + r) / (1 - r) - 2 * r / (1 - r) ^ 2 * 0)) := by
        refine tendsto_const_nhds.sub (Tendsto.const_mul _ ?_)
        refine squeeze_zero_norm (a := fun n : ℕ => 2 / (n : ℝ)) (fun n => ?_)
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [norm_div, Real.norm_natCast]
        refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (Nat.cast_nonneg n)
        have : ‖r ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (abs_le.mpr ⟨h1, h2⟩)
        rw [norm_one]; linarith
      rw [mul_zero, sub_zero] at l0
      refine l0.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have c := SS_closed r n
      have : SS r n = (n * (1 - r ^ 2) - 2 * r * (1 - r ^ n)) / (1 - r) ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 k), mul_comm]; exact c
      rw [this]; field_simp; ring
    have l2 := ENNReal.Tendsto.const_div (a := 1) (ENNReal.tendsto_ofReal l) (.inr ENNReal.one_ne_top)
    convert l2 using 2
    rw [per, ENNReal.ofReal_div_of_pos (by linarith), one_div, ENNReal.inv_div (.inl ENNReal.ofReal_ne_top)]
    left; simpa using h
  · subst h
    have l : Tendsto (fun n : ℕ => ENNReal.ofReal (SS 1 n / n)) atTop (𝓝 ∞) := by
      refine ENNReal.tendsto_ofReal_atTop.comp (Tendsto.congr' ?_ tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_gt_atTop 0] with n hn
      have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [SS_one]; field_simp
    have l2 := ENNReal.Tendsto.const_div (a := 1) l (.inr ENNReal.one_ne_top)
    convert l2 using 2
    simp [per]

/-- Effective samples per gradient, for trajectories of `ϑ/h` gradients. -/
noncomputable def eff (r h ϑ : ℝ) : ℝ≥0∞ := per r * ENNReal.ofReal (h / ϑ)

/-- The effective sample size after `n` trajectories, divided by the `n ϑ/h` gradients, tends to `eff r h ϑ`. -/
theorem eff_limit [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) {v r h ϑ : ℝ} (v0 : 0 < v)
    (hc : ∀ i j, cov[X i, X j; P] = v * r ^ (max i j - min i j)) (h1 : -1 ≤ r) (h2 : r ≤ 1) (h0 : 0 < h) (ϑ0 : 0 < ϑ) :
    Tendsto (fun n : ℕ => ess P X n / (n * ENNReal.ofReal (ϑ / h))) atTop (𝓝 (eff r h ϑ)) := by
  have q : 0 < ϑ / h := by positivity
  have e : (ENNReal.ofReal (ϑ / h))⁻¹ = ENNReal.ofReal (h / ϑ) := by
    rw [← ENNReal.ofReal_inv_of_pos q, inv_div]
  have := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (h / ϑ)) (ess_limit hX v0 hc h1 h2) (.inr ENNReal.ofReal_ne_top)
  refine this.congr fun n => ?_
  change ess P X n / n * ENNReal.ofReal (h / ϑ) = ess P X n / (n * ENNReal.ofReal (ϑ / h))
  rw [← e, div_eq_mul_inv (ess P X n), div_eq_mul_inv (ess P X n),
    ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inr (by simpa using q)), mul_assoc]

theorem eff_of_lt {r h ϑ : ℝ} (hr : -1 < r) (h2 : r ≤ 1) : eff r h ϑ = ENNReal.ofReal ((1 - r) / (1 + r) * (h / ϑ)) := by
  rw [eff, per, ← ENNReal.ofReal_div_of_pos (by linarith), ← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]

/-- `(1 - cos ϑ)/((1 + cos ϑ) ϑ) < 2/π` below the quarter turn. -/
theorem below {ϑ : ℝ} (h0 : 0 < ϑ) (h1 : ϑ < π / 2) : π * (1 - cos ϑ) < 2 * ϑ * (1 + cos ϑ) := by
  let g : ℝ → ℝ := fun x => 2 * x * (1 + cos x) - π * (1 - cos x)
  let g' : ℝ → ℝ := fun x => 2 * (1 + cos x) - 2 * x * sin x - π * sin x
  have d1 : ∀ x, HasDerivAt g (g' x) x := fun x => by
    refine ((((hasDerivAt_id x).const_mul 2).fun_mul ((hasDerivAt_cos x).const_add 1)).fun_sub
      (((hasDerivAt_cos x).const_sub 1).const_mul π)).congr_deriv ?_
    simp only [g', id]; ring
  have d2 : ∀ x, HasDerivAt g' (-(4 * sin x + 2 * x * cos x + π * cos x)) x := fun x => by
    refine (((((hasDerivAt_cos x).const_add 1).const_mul 2).fun_sub (((hasDerivAt_id x).const_mul 2).fun_mul
      (hasDerivAt_sin x))).fun_sub ((hasDerivAt_sin x).const_mul π)).congr_deriv ?_
    simp only [id]; ring
  have e1 : deriv g = g' := funext fun x => (d1 x).deriv
  have conc : StrictConcaveOn ℝ (Icc 0 (π / 2)) g := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc _ _) (fun x _ => (d1 x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have : deriv^[2] g x = -(4 * sin x + 2 * x * cos x + π * cos x) := by
      rw [Function.iterate_succ_apply', Function.iterate_one, e1, (d2 x).deriv]
    rw [this]
    have s := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
    have c := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩
    have := mul_pos hx.1 c
    have := mul_pos pi_pos c
    linarith
  have hπ := pi_pos
  have a : ϑ / (π / 2) < 1 := by rwa [div_lt_one (by positivity)]
  have a0 : 0 < ϑ / (π / 2) := by positivity
  obtain ⟨-, conc⟩ := conc
  have := conc (x := 0) ⟨le_rfl, by positivity⟩ (y := π / 2) ⟨by positivity, le_rfl⟩ (by positivity)
    (a := 1 - ϑ / (π / 2)) (b := ϑ / (π / 2)) (by linarith) a0 (by ring)
  have g0 : g 0 = 0 := by simp [g]
  have g1 : g (π / 2) = 0 := by simp [g]; ring
  rw [g0, g1] at this
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at this
  rw [div_mul_cancel₀ _ (by positivity)] at this
  simp only [g] at this
  linarith

/-- **`thm:unadjusted`, the optimization.** The ray tracer has the radial lag-one autocorrelation `cos (√2 ϑ)` and HMC has
`cos² ϑ`. For every trajectory angle `ϑ > 0` the smallest efficiency of `x₁`, `x₁²` and `|x|²/D` is at most `(2/π) h`, and it
equals this value exactly at the quarter turn. -/
theorem optimum {h ϑ ρ : ℝ} (h0 : 0 < h) (ϑ0 : 0 < ϑ) (hρ : ρ = cos (√2 * ϑ) ∨ ρ = cos ϑ ^ 2) :
    min (eff (cos ϑ) h ϑ) (min (eff (cos ϑ ^ 2) h ϑ) (eff ρ h ϑ)) ≤ ENNReal.ofReal (2 / π * h) ∧
      (min (eff (cos ϑ) h ϑ) (min (eff (cos ϑ ^ 2) h ϑ) (eff ρ h ϑ)) = ENNReal.ofReal (2 / π * h) ↔ ϑ = π / 2) := by
  have hπ := pi_pos
  have b0 : 0 < 2 / π * h := by positivity
  rcases lt_trichotomy ϑ (π / 2) with l | l | l
  · have c := cos_pos_of_mem_Ioo ⟨by linarith, l⟩
    have k := below ϑ0 l
    have : eff (cos ϑ) h ϑ < ENNReal.ofReal (2 / π * h) := by
      rw [eff_of_lt (by linarith) (cos_le_one _), ENNReal.ofReal_lt_ofReal_iff b0, ← mul_div_assoc, div_lt_iff₀ ϑ0,
        div_mul_eq_mul_div, div_lt_iff₀ (by linarith), div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        lt_div_iff₀ hπ]
      nlinarith
    have m := (min_le_left (eff (cos ϑ) h ϑ) (min (eff (cos ϑ ^ 2) h ϑ) (eff ρ h ϑ))).trans_lt this
    exact ⟨m.le, fun e => absurd e m.ne, fun e => absurd e l.ne⟩
  · subst l
    have e : 1 * (h / (π / 2)) = 2 / π * h := by field_simp
    have e1 : eff (cos (π / 2)) h (π / 2) = ENNReal.ofReal (2 / π * h) := by
      rw [cos_pi_div_two, eff_of_lt (by norm_num) zero_le_one, ← e]; norm_num
    have e2 : eff (cos (π / 2) ^ 2) h (π / 2) = ENNReal.ofReal (2 / π * h) := by
      rw [cos_pi_div_two, eff_of_lt (by norm_num) (by norm_num), ← e]; norm_num
    have e3 : ENNReal.ofReal (2 / π * h) ≤ eff ρ h (π / 2) := by
      rcases hρ with q | q
      · have s0 : 1 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
        have s1 : √2 < 3 / 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
        have c1 : cos (√2 * (π / 2)) < 0 := cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
        have c2 : -1 < cos (√2 * (π / 2)) := by
          have := strictAntiOn_cos ⟨by positivity, by nlinarith⟩ ⟨hπ.le, le_rfl⟩ (by nlinarith : √2 * (π / 2) < π)
          rwa [cos_pi] at this
        rw [q, eff_of_lt c2 (cos_le_one _), ← e]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [le_div_iff₀ (by linarith)]; linarith
      · rw [q, e2]
    rw [e1, e2, min_eq_left e3, min_self]
    exact ⟨le_rfl, fun _ => rfl, fun _ => rfl⟩
  · have : eff (cos ϑ ^ 2) h ϑ < ENNReal.ofReal (2 / π * h) := by
      have c0 := sq_nonneg (cos ϑ)
      rw [eff_of_lt (by linarith) (cos_sq_le_one _), ENNReal.ofReal_lt_ofReal_iff b0]
      have a1 : (1 - cos ϑ ^ 2) / (1 + cos ϑ ^ 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have a2 : h / ϑ < 2 / π * h := by
        rw [div_lt_iff₀ ϑ0, div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hπ]; nlinarith
      exact (mul_le_mul_of_nonneg_right a1 (by positivity)).trans_lt (by rwa [one_mul])
    have m := ((min_le_right (eff (cos ϑ) h ϑ) _).trans (min_le_left (eff (cos ϑ ^ 2) h ϑ) (eff ρ h ϑ))).trans_lt this
    exact ⟨m.le, fun e => absurd e m.ne, fun e => absurd e l.ne'⟩

end RTS.RadiusUnadjusted
