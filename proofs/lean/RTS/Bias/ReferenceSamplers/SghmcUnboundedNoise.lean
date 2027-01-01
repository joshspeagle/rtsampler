import RTS.Bias.ReferenceSamplers.ConstantFrictionBias

/-!
# SGHMC has no stationary distribution when the noise grows exponentially in one direction (paper: `prop:f-unbounded`)

The variance of the errors depends on one coordinate `y` and lies between `c exp (β y)` and `C exp (k |y|)`. The proof follows
the logarithm of the size of the state. In one step it falls by at most a constant on average (`fall`). Under a stationary law
a nonnegative function rises on average by at most as much as it falls (`up_le_down`), so the mean rise is
finite. The logarithm has a finite mean after three steps and an infinite mean after four, from every state, and this
contradicts a finite mean rise (`no_law_line`). `no_law` is the theorem. The friction `1 / h` is excluded, because the next
state then depends on the position `x + h v` only.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.SghmcUnbounded

open ConstFriction ConstFrictionChain

section growth

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- Along a stationary chain a nonnegative function grows on average by at most as much as it falls, also when its
integral is infinite. -/
theorem up_le_down {ν : Measure α} {ρ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {S : α × Ω → α}
    (mS : Measurable S) (st : (ν.prod ρ).map S = ν) {g : α → ℝ} (mg : Measurable g) (g0 : ∀ q, 0 ≤ g q) :
    ∫⁻ p, ENNReal.ofReal (g (S p) - g p.1) ∂ν.prod ρ ≤ ∫⁻ p, ENNReal.ofReal (g p.1 - g (S p)) ∂ν.prod ρ := by
  have cut : ∀ n : ℕ, ∫⁻ p, ENNReal.ofReal (min (g (S p)) n - min (g p.1) n) ∂ν.prod ρ ≤
      ∫⁻ p, ENNReal.ofReal (g p.1 - g (S p)) ∂ν.prod ρ := fun n => by
    have e1 : ∫⁻ p, ENNReal.ofReal (min (g p.1) n) ∂ν.prod ρ = ∫⁻ q, ENNReal.ofReal (min (g q) n) ∂ν := by
      rw [← lintegral_map (f := fun q => ENNReal.ofReal (min (g q) n)) (by fun_prop) measurable_fst]
      congr 1; simp [Measure.map_fst_prod]
    have e2 : ∫⁻ p, ENNReal.ofReal (min (g (S p)) n) ∂ν.prod ρ = ∫⁻ q, ENNReal.ofReal (min (g q) n) ∂ν := by
      rw [← lintegral_map (f := fun q => ENNReal.ofReal (min (g q) n)) (by fun_prop) mS, st]
    have fin : ∫⁻ q, ENNReal.ofReal (min (g q) n) ∂ν ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal n) ENNReal.ofReal_ne_top ?_
      calc _ ≤ ∫⁻ _q, ENNReal.ofReal n ∂ν := lintegral_mono fun q => ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ = _ := by simp
    have k : ∫⁻ p, ENNReal.ofReal (min (g (S p)) n - min (g p.1) n) ∂ν.prod ρ + ∫⁻ q, ENNReal.ofReal (min (g q) n) ∂ν ≤
        ∫⁻ p, ENNReal.ofReal (g p.1 - g (S p)) ∂ν.prod ρ + ∫⁻ q, ENNReal.ofReal (min (g q) n) ∂ν := by
      nth_rewrite 1 [← e1]
      rw [← e2, ← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop)]
      refine lintegral_mono fun p => ?_
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have a0 := le_min (g0 (S p)) n0
      have b0 := le_min (g0 p.1) n0
      rcases le_total (g p.1) (g (S p)) with l | l
      · rw [← ENNReal.ofReal_add (sub_nonneg.mpr (min_le_min_right _ l)) b0, sub_add_cancel]
        exact le_add_self
      · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (min_le_min_right _ l)), zero_add,
          ← ENNReal.ofReal_add (sub_nonneg.mpr l) a0]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases min_cases (g p.1) (n : ℝ) with h | h <;> rcases min_cases (g (S p)) (n : ℝ) with h' | h' <;> linarith
    exact (ENNReal.add_le_add_iff_right fin).mp k
  have lim : ∀ p, Tendsto (fun n : ℕ => ENNReal.ofReal (min (g (S p)) n - min (g p.1) n)) atTop
      (𝓝 (ENNReal.ofReal (g (S p) - g p.1))) := fun p => by
    obtain ⟨n, hn⟩ := exists_nat_ge (max (g (S p)) (g p.1))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    have : (n : ℝ) ≤ m := Nat.cast_le.mpr hm
    rw [min_eq_left ((le_max_left _ _).trans (hn.trans this)), min_eq_left ((le_max_right _ _).trans (hn.trans this))]
  calc _ = ∫⁻ p, liminf (fun n : ℕ => ENNReal.ofReal (min (g (S p)) n - min (g p.1) n)) atTop ∂ν.prod ρ :=
        lintegral_congr fun p => (lim p).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ p, ENNReal.ofReal (min (g (S p)) n - min (g p.1) n) ∂ν.prod ρ) atTop :=
        lintegral_liminf_le fun n => by fun_prop
    _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (cut n)

end growth

/-- The negative part of `log |1 + s t|` for a standard normal `t` has a mean that is bounded over all `s`. -/
theorem log_near : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : ℝ, ∫⁻ t, ENNReal.ofReal (-log |1 + s * t|) ∂gaussianReal 0 1 ≤ C := by
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ u in Set.Ioc (-1 : ℝ) 1, ENNReal.ofReal (-log |u|) := ⟨_, rfl⟩
  have fI : I ≠ ∞ := by
    have i : IntervalIntegrable (fun u : ℝ => -log |u|) volume (-1) 1 := by
      simp only [log_abs]
      exact (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).neg
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at i
    rw [hI]
    exact (i.lintegral_lt_top).ne
  refine ⟨I + 1, by finiteness, fun s => ?_⟩
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  obtain ⟨w, hw⟩ : ∃ w : NNReal, w = NNReal.mk (s ^ 2) (sq_nonneg s) * 1 := ⟨_, rfl⟩
  have wr : (w : ℝ) = s ^ 2 := by rw [hw, mul_one]; rfl
  have mm : (gaussianReal 0 1).map (fun t => 1 + s * t) = gaussianReal 1 w := by
    have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) s
    have h2 := gaussianReal_map_const_add (μ := s * 0) (v := w) 1
    rw [hw, ← h1, Measure.map_map (by fun_prop) (by fun_prop), ← hw, mul_zero, zero_add] at h2
    exact h2
  have v0 : w ≠ 0 := fun h => hs (by simpa [h] using wr.symm)
  rw [← lintegral_map (f := fun u => ENNReal.ofReal (-log |u|)) (by fun_prop) (by fun_prop), mm]
  have sp : ∀ u : ℝ, ENNReal.ofReal (-log |u|) ≤ (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator
      (fun u => ENNReal.ofReal (-log |u|)) u + 1 := fun u => by
    by_cases hu : u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
    · rw [Set.indicator_of_mem hu]; exact le_self_add
    · rw [Set.indicator_of_notMem hu, zero_add]
      have : 1 / 2 < |u| := by
        by_contra h; exact hu (abs_le.mp (not_lt.mp h))
      refine ENNReal.ofReal_le_one.mpr ?_
      have l := log_le_log (by norm_num) this.le
      have : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, log_inv]
      linarith [log_two_lt_d9]
  refine (lintegral_mono sp).trans ?_
  rw [lintegral_add_right _ measurable_const]
  refine add_le_add ?_ (by rw [lintegral_const, measure_univ, mul_one])
  rw [lintegral_indicator measurableSet_Icc, gaussianReal_of_var_ne_zero _ v0, restrict_withDensity measurableSet_Icc,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop), hI]
  refine (setLIntegral_mono' (g := fun u => ENNReal.ofReal (-log |u|)) measurableSet_Icc fun u hu => ?_).trans
    (lintegral_mono_set fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  rw [Pi.mul_apply]
  refine mul_le_of_le_one_left zero_le ?_
  rw [gaussianPDF]
  refine ENNReal.ofReal_le_one.mpr ?_
  have s0 : 0 < |s| := abs_pos.mpr hs
  have pdf : gaussianPDFReal 1 w u = (√(2 * π) * |s|)⁻¹ * exp (-(u - 1) ^ 2 / (2 * s ^ 2)) := by
    rw [gaussianPDFReal, wr]
    rw [sqrt_mul (by positivity), sqrt_sq_eq_abs]
  rw [pdf]
  have u1 : 1 / 4 ≤ (u - 1) ^ 2 := by nlinarith [hu.2]
  have e1 : exp (-(u - 1) ^ 2 / (2 * s ^ 2)) ≤ 2 * |s| := by
    rw [neg_div, exp_neg]
    refine inv_le_of_inv_le₀ (by positivity) ?_
    have k1 : 1 / (8 * s ^ 2) ≤ (u - 1) ^ 2 / (2 * s ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg s]
    refine le_trans ?_ (exp_le_exp.mpr k1)
    have k2 := quadratic_le_exp_of_nonneg (x := 1 / (8 * s ^ 2)) (by positivity)
    refine le_trans ?_ k2
    obtain ⟨r, hr⟩ : ∃ r, r = |s|⁻¹ := ⟨_, rfl⟩
    have r0 : 0 < r := by rw [hr]; positivity
    have : 1 / (8 * s ^ 2) = r ^ 2 / 8 := by rw [hr, ← sq_abs s]; field_simp
    rw [this, mul_inv, ← hr]
    nlinarith [sq_nonneg (r ^ 2), sq_nonneg (r - 2)]
  have q1 : 2 ≤ √(2 * π) := le_sqrt_of_sq_le (by nlinarith [pi_gt_three])
  calc _ ≤ (√(2 * π) * |s|)⁻¹ * (2 * |s|) := by gcongr
    _ = 2 / √(2 * π) := by field_simp
    _ ≤ 1 := (div_le_one (by positivity)).mpr q1

/-- A kick does not bring the logarithm of a coordinate down by more than a constant on average. -/
theorem kick_down : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ m r : ℝ,
    ∫⁻ t, ENNReal.ofReal (log ((1 + |m|) / (1 + |m + r * t|))) ∂gaussianReal 0 1 ≤ C := by
  obtain ⟨C, hC, key⟩ := log_near
  refine ⟨C, hC, fun m r => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · refine le_trans (le_of_eq ?_) zero_le
    rw [lintegral_eq_zero_iff (by fun_prop)]
    refine .of_forall fun t => ENNReal.ofReal_of_nonpos (log_nonpos (by positivity) ?_)
    rw [div_le_one (by positivity)]; simp [abs_mul]; positivity
  refine (lintegral_mono_ae ?_).trans (key (r / m))
  have na : ∀ᵐ t ∂gaussianReal 0 1, 1 + r / m * t ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have h := (Set.countable_singleton (-(m / r))).ae_notMem (gaussianReal 0 1)
    filter_upwards [h] with t ht h0
    rcases eq_or_ne r 0 with rfl | hr
    · simp at h0
    · refine ht ?_
      rw [Set.mem_singleton_iff]; field_simp at h0 ⊢; linarith
  filter_upwards [na] with t ht
  obtain ⟨u, hu⟩ : ∃ u, u = |1 + r / m * t| := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have e : |m + r * t| = |m| * u := by rw [hu, ← abs_mul]; congr 1; field_simp
  rw [e, ← hu]
  have m0 := abs_nonneg m
  refine ENNReal.ofReal_le_ofReal_iff'.mpr ?_
  rcases le_total 1 u with h | h
  · right
    refine log_nonpos (by positivity) ?_
    rw [div_le_one (by positivity)]; nlinarith
  · left
    rw [← log_inv]
    refine log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    have : u⁻¹ * (1 + |m| * u) = u⁻¹ + |m| := by field_simp
    rw [this]
    linarith [one_le_inv_iff₀.mpr ⟨u0, h⟩]

variable {h Γ : ℝ} {R : ℝ → ℝ}

/-- One step for a given kick. -/
def go (h Γ : ℝ) (R : ℝ → ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  (p.1.1 + h * p.1.2, (1 - Γ * h) * p.1.2 - h * (p.1.1 + h * p.1.2) + R (p.1.1 + h * p.1.2) * p.2)

theorem go_meas (mR : Measurable R) : Measurable (go h Γ R) := by unfold go; fun_prop

/-- The size of a state. -/
def sz (q : ℝ × ℝ) : ℝ := |q.1| + |q.2|

theorem sz_nonneg (q : ℝ × ℝ) : 0 ≤ sz q := by unfold sz; positivity

theorem one_le_sz (q : ℝ × ℝ) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + sz q) := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [sz_nonneg q])

theorem abs_exp_top (b : ℝ) : ∫⁻ t, ENNReal.ofReal (exp (b * |t|)) ∂gaussianReal 0 1 ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (exp (b ^ 2 / 2)) + ENNReal.ofReal (exp ((-b) ^ 2 / 2))) (by finiteness) ?_
  rw [← gauss_exp, ← gauss_exp, ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun t => ?_
  rcases abs_cases t with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e]; exact le_self_add
  · rw [e, mul_neg, ← neg_mul]; exact le_add_self

section bounds

variable {C k : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k) (R0 : ∀ y, 0 ≤ R y) (Rk : ∀ y, R y ≤ C * exp (k * |y|))

/-- The part of a step without noise is linear. -/
theorem move (h Γ : ℝ) : ∃ J : ℝ, 0 ≤ J ∧ ∀ q : ℝ × ℝ, |q.1 + h * q.2| ≤ J * sz q ∧
    |(1 - Γ * h) * q.2 - h * (q.1 + h * q.2)| ≤ J * sz q := by
  refine ⟨1 + |h| + |1 - Γ * h| + |h| * (1 + |h|), by positivity, fun q => ?_⟩
  have a := abs_nonneg q.1
  have b := abs_nonneg q.2
  have c := abs_nonneg h
  have d := abs_nonneg (1 - Γ * h)
  have y1 : |q.1 + h * q.2| ≤ |q.1| + |h| * |q.2| := (abs_add_le _ _).trans (by rw [abs_mul])
  have y2 : |q.1| + |h| * |q.2| ≤ (1 + |h|) * sz q := by unfold sz; nlinarith [mul_nonneg c a]
  have s0 := sz_nonneg q
  refine ⟨y1.trans (y2.trans (mul_le_mul_of_nonneg_right
    (by linarith [mul_nonneg c (by positivity : 0 ≤ 1 + |h|)]) s0)), ?_⟩
  calc _ ≤ |1 - Γ * h| * |q.2| + |h| * |q.1 + h * q.2| := (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ |1 - Γ * h| * sz q + |h| * ((1 + |h|) * sz q) := by
        gcongr
        · unfold sz; linarith
        · exact y1.trans y2
    _ ≤ _ := by nlinarith [mul_nonneg c s0]

include R0

/-- One step of a function with exponential growth is finite. -/
theorem exp_fin {f : ℝ × ℝ → ℝ≥0∞} {K : ℝ≥0∞} {k' : ℝ} (hK : K ≠ ∞) (k0 : 0 ≤ k')
    (le : ∀ q, f q ≤ K * ENNReal.ofReal (exp (k' * sz q))) (q : ℝ × ℝ) : step1 h Γ R f q ≠ ∞ := by
  obtain ⟨y, hy⟩ : ∃ y, y = q.1 + h * q.2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - Γ * h) * q.2 - h * y := ⟨_, rfl⟩
  have fin := abs_exp_top (k' * R y)
  refine ne_top_of_le_ne_top (b := K * ENNReal.ofReal (exp (k' * (|y| + |m|))) *
    ∫⁻ t, ENNReal.ofReal (exp (k' * R y * |t|)) ∂gaussianReal 0 1) (by finiteness) ?_
  rw [← lintegral_const_mul _ (by fun_prop)]
  unfold step1
  simp only [← hy, ← hm]
  refine lintegral_mono fun t => (le _).trans ?_
  rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← exp_add]
  gcongr
  unfold sz
  have := abs_add_le m (R y * t)
  rw [abs_mul, abs_of_nonneg (R0 y)] at this
  simp only
  nlinarith

include hC hk Rk

/-- One step turns linear growth into exponential growth. -/
theorem lin_exp {f : ℝ × ℝ → ℝ≥0∞} {K : ℝ≥0∞} (hK : K ≠ ∞) (le : ∀ q, f q ≤ K * ENNReal.ofReal (1 + sz q)) :
    ∃ K' : ℝ≥0∞, ∃ k' : ℝ, K' ≠ ∞ ∧ 0 ≤ k' ∧ ∀ q, step1 h Γ R f q ≤ K' * ENNReal.ofReal (exp (k' * sz q)) := by
  obtain ⟨J, hJ, mv⟩ := move h Γ
  have fin := abs_exp_top 1
  refine ⟨K * ENNReal.ofReal (1 + 2 * J + C) * ∫⁻ t, ENNReal.ofReal (exp (1 * |t|)) ∂gaussianReal 0 1, 1 + k * J,
    by finiteness, by positivity, fun q => ?_⟩
  obtain ⟨m1, m2⟩ := mv q
  have s0 := sz_nonneg q
  have key : ∀ t : ℝ, 1 + sz (go h Γ R (q, t)) ≤ (1 + 2 * J + C) * exp ((1 + k * J) * sz q) * exp (1 * |t|) := fun t => by
    have r1 : R (q.1 + h * q.2) ≤ C * exp (k * J * sz q) := (Rk _).trans (by
      rw [mul_assoc]; gcongr)
    have e1 : 1 ≤ exp (k * J * sz q) := one_le_exp (by positivity)
    have e2 : 1 + sz q ≤ exp (sz q) := by linarith [add_one_le_exp (sz q)]
    have e3 : 1 + |t| ≤ exp (1 * |t|) := by rw [one_mul]; linarith [add_one_le_exp |t|]
    have t0 := abs_nonneg t
    obtain ⟨X, hX⟩ : ∃ X, X = exp (k * J * sz q) := ⟨_, rfl⟩
    rw [← hX] at r1 e1
    have b1 : 1 + sz (go h Γ R (q, t)) ≤ 1 + J * sz q + (J * sz q + C * X * |t|) := by
      unfold sz go
      have := abs_add_le ((1 - Γ * h) * q.2 - h * (q.1 + h * q.2)) (R (q.1 + h * q.2) * t)
      rw [abs_mul, abs_of_nonneg (R0 _)] at this
      have := mul_le_mul_of_nonneg_right r1 t0
      simp only [sz] at m1 m2 ⊢
      linarith
    have b2 : 1 + J * sz q + (J * sz q + C * X * |t|) ≤ (1 + 2 * J + C) * ((1 + sz q) * X) * (1 + |t|) := by
      have h1 : 1 + sz q ≤ (1 + sz q) * X := le_mul_of_one_le_right (by positivity) e1
      have h2 : X ≤ (1 + sz q) * X := le_mul_of_one_le_left (by positivity) (by linarith)
      have h3 : (1 + sz q) * X ≤ (1 + sz q) * X * (1 + |t|) := le_mul_of_one_le_right (by positivity) (by linarith)
      have h4 : X * |t| ≤ (1 + sz q) * X * (1 + |t|) := mul_le_mul h2 (by linarith) t0 (by positivity)
      have h5 : J * sz q ≤ J * ((1 + sz q) * X * (1 + |t|)) := mul_le_mul_of_nonneg_left (by linarith) hJ
      have h6 := mul_le_mul_of_nonneg_left h4 hC
      have h7 : 1 ≤ (1 + sz q) * X * (1 + |t|) := by linarith
      nlinarith
    refine b1.trans (b2.trans ?_)
    have : exp ((1 + k * J) * sz q) = exp (sz q) * X := by rw [hX, ← exp_add]; ring_nf
    rw [this]; gcongr
  calc step1 h Γ R f q ≤ ∫⁻ t, K * ENNReal.ofReal (1 + 2 * J + C) * ENNReal.ofReal (exp ((1 + k * J) * sz q)) *
        ENNReal.ofReal (exp (1 * |t|)) ∂gaussianReal 0 1 := by
        refine lintegral_mono fun t => (le _).trans ?_
        rw [mul_assoc K, mul_assoc K, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        exact key t
    _ = _ := by rw [lintegral_const_mul _ (by fun_prop)]; ring

/-- One step raises the logarithm of the size to linear growth only. -/
theorem log_lin : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ q, step1 h Γ R (fun q => ENNReal.ofReal (log (1 + sz q))) q ≤
    K * ENNReal.ofReal (1 + sz q) := by
  obtain ⟨J, hJ, mv⟩ := move h Γ
  have fin := abs_exp_top 1
  refine ⟨ENNReal.ofReal (2 * J + C + k * J) + ∫⁻ t, ENNReal.ofReal (exp (1 * |t|)) ∂gaussianReal 0 1, by finiteness,
    fun q => ?_⟩
  obtain ⟨m1, m2⟩ := mv q
  have s0 := sz_nonneg q
  have key : ∀ t : ℝ, log (1 + sz (go h Γ R (q, t))) ≤ (2 * J + C + k * J) * (1 + sz q) + exp (1 * |t|) := fun t => by
    have r1 : 1 + R (q.1 + h * q.2) ≤ exp (C + k * J * sz q) := by
      have e1 : 1 ≤ exp (k * J * sz q) := one_le_exp (by positivity)
      have e2 : R (q.1 + h * q.2) ≤ C * exp (k * J * sz q) := (Rk _).trans (by rw [mul_assoc]; gcongr)
      have e3 := add_one_le_exp C
      rw [exp_add]; nlinarith
    have e2 : 1 + 2 * J * sz q ≤ exp (2 * J * sz q) := by linarith [add_one_le_exp (2 * J * sz q)]
    have e3 : 1 + |t| ≤ exp |t| := by linarith [add_one_le_exp |t|]
    have t0 := abs_nonneg t
    have r0 := R0 (q.1 + h * q.2)
    have b1 : 1 + sz (go h Γ R (q, t)) ≤ (1 + 2 * J * sz q) * (1 + R (q.1 + h * q.2)) * (1 + |t|) := by
      have b2 : 1 + sz (go h Γ R (q, t)) ≤ 1 + 2 * J * sz q + R (q.1 + h * q.2) * |t| := by
        unfold sz go
        have := abs_add_le ((1 - Γ * h) * q.2 - h * (q.1 + h * q.2)) (R (q.1 + h * q.2) * t)
        rw [abs_mul, abs_of_nonneg r0] at this
        simp only [sz] at m1 m2 ⊢
        linarith
      have j0 : 0 ≤ 2 * J * sz q := by positivity
      have rt := mul_nonneg r0 t0
      nlinarith [mul_nonneg j0 r0, mul_nonneg j0 t0, mul_nonneg j0 rt]
    have l : log (1 + sz (go h Γ R (q, t))) ≤ 2 * J * sz q + (C + k * J * sz q) + |t| := by
      rw [log_le_iff_le_exp (by linarith [sz_nonneg (go h Γ R (q, t))]), exp_add, exp_add]
      refine b1.trans ?_
      gcongr
    have kj : 0 ≤ k * J := by positivity
    rw [one_mul]
    have cs := mul_nonneg hC s0
    nlinarith
  have one := one_le_sz q
  calc _ ≤ ∫⁻ t, (ENNReal.ofReal (2 * J + C + k * J) * ENNReal.ofReal (1 + sz q) +
          ENNReal.ofReal (exp (1 * |t|))) ∂gaussianReal 0 1 := by
        refine lintegral_mono fun t => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (key t)
    _ = ENNReal.ofReal (2 * J + C + k * J) * ENNReal.ofReal (1 + sz q) +
          ∫⁻ t, ENNReal.ofReal (exp (1 * |t|)) ∂gaussianReal 0 1 := by
        rw [lintegral_add_left measurable_const]; simp
    _ ≤ _ := by rw [add_mul]; gcongr; exact le_mul_of_one_le_right' one

end bounds


section law

variable {β c C k : ℝ} (hh : 0 < h) (ne : Γ * h ≠ 1) (hβ : 0 < β) (hc : 0 < c) (Rp : ∀ y, 0 < R y)
  (hR : ∀ y, c * exp (β * y) ≤ R y ^ 2)

include ne in
/-- The logarithm of the size falls by at most a constant on average. -/
theorem fall : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ q,
    ∫⁻ t, ENNReal.ofReal (log (1 + sz q) - log (1 + sz (go h Γ R (q, t)))) ∂gaussianReal 0 1 ≤ K := by
  obtain ⟨K, hK, kd⟩ := kick_down
  obtain ⟨d, hd⟩ : ∃ d, d = |1 - Γ * h|⁻¹ := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + (1 + |h|) * (1 + d * (1 + |h|)) := ⟨_, rfl⟩
  have L1 : 1 ≤ L := by rw [hL]; have := abs_nonneg h; nlinarith [mul_nonneg d0 this, mul_nonneg this (mul_nonneg d0 this)]
  refine ⟨ENNReal.ofReal (log L) + K, by finiteness, fun q => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = q.1 + h * q.2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - Γ * h) * q.2 - h * y := ⟨_, rfl⟩
  have back : 1 + sz q ≤ L * (1 + |y| + |m|) := by
    have g0 : 1 - Γ * h ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
    have v1 : |q.2| ≤ d * (|m| + |h| * |y|) := by
      have : q.2 = (1 - Γ * h)⁻¹ * (m + h * y) := by rw [hm]; field_simp; ring
      calc |q.2| = d * |m + h * y| := by rw [this, abs_mul, abs_inv, ← hd]
        _ ≤ _ := by gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul])
    have x1 : |q.1| ≤ |y| + |h| * |q.2| := by
      have : q.1 = y - h * q.2 := by rw [hy]; ring
      calc |q.1| = |y - h * q.2| := by rw [← this]
        _ ≤ _ := (abs_sub _ _).trans (by rw [abs_mul])
    have h0 := abs_nonneg h
    have y0 := abs_nonneg y
    have n0 := abs_nonneg m
    have v2 : |q.2| ≤ d * (1 + |h|) * (1 + |y| + |m|) := by
      refine v1.trans ?_
      rw [mul_assoc]; gcongr; nlinarith [mul_nonneg h0 n0]
    have : 1 + sz q ≤ 1 + |y| + (1 + |h|) * |q.2| := by unfold sz; linarith
    have v3 := mul_le_mul_of_nonneg_left v2 (by positivity : 0 ≤ 1 + |h|)
    rw [hL]
    nlinarith [mul_nonneg h0 (by positivity : 0 ≤ 1 + |y| + |m|)]
  have pt : ∀ t : ℝ, ENNReal.ofReal (log (1 + sz q) - log (1 + sz (go h Γ R (q, t)))) ≤
      ENNReal.ofReal (log L) + ENNReal.ofReal (log ((1 + |m|) / (1 + |m + R y * t|))) := fun t => by
    have e : 1 + sz (go h Γ R (q, t)) = 1 + |y| + |m + R y * t| := by
      unfold sz go; simp only [← hy, ← hm]; ring
    rw [e]
    obtain ⟨m', hm'⟩ : ∃ m', m' = |m + R y * t| := ⟨_, rfl⟩
    rw [← hm']
    have m0 : 0 ≤ m' := by rw [hm']; positivity
    have y0 := abs_nonneg y
    have n0 := abs_nonneg m
    have l1 : log (1 + sz q) ≤ log L + log (1 + |y| + |m|) := by
      rw [← log_mul (by positivity) (by positivity)]
      exact log_le_log (by linarith [sz_nonneg q]) back
    rcases le_total |m| m' with l | l
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
      have := log_le_log (by positivity) (by linarith : 1 + |y| + |m| ≤ 1 + |y| + m')
      linarith
    · rw [← ENNReal.ofReal_add (log_nonneg L1) (log_nonneg ((one_le_div (by positivity)).mpr (by linarith)))]
      refine ENNReal.ofReal_le_ofReal ?_
      have : log ((1 + |y| + |m|) / (1 + |y| + m')) ≤ log ((1 + |m|) / (1 + m')) := by
        refine log_le_log (by positivity) ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg y0 (sub_nonneg.mpr l)]
      rw [log_div (by positivity) (by positivity)] at this
      linarith
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left measurable_const]
  refine add_le_add (by simp) (kd m (R y))

include hc Rp hR in
/-- After one step the logarithm of the size has a part that grows with the position. -/
theorem rise_one : ∃ p K : ℝ≥0∞, p ≠ 0 ∧ p ≠ ∞ ∧ K ≠ ∞ ∧ ∀ q : ℝ × ℝ, p * ENNReal.ofReal (β / 2 * (q.1 + h * q.2)) ≤
    step1 h Γ R (fun q => ENNReal.ofReal (log (1 + sz q))) q + K := by
  obtain ⟨p, hp⟩ : ∃ p, p = min (gaussianReal 0 1 (Set.Ici 1)) (gaussianReal 0 1 (Set.Iic (-1))) := ⟨_, rfl⟩
  have op := (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero)
  have pos : p ≠ 0 := by
    rw [hp]
    refine (lt_min (pos_iff_ne_zero.mpr fun z => ?_) (pos_iff_ne_zero.mpr fun z => ?_)).ne'
    · have := op z; simp at this
    · have := op z; simp at this
  have p1 : p ≤ 1 := by rw [hp]; exact (min_le_left _ _).trans prob_le_one
  refine ⟨p, ENNReal.ofReal (|log c| / 2), pos, ne_top_of_le_ne_top ENNReal.one_ne_top p1, by finiteness, fun q => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = q.1 + h * q.2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - Γ * h) * q.2 - h * y := ⟨_, rfl⟩
  have lg : (log c + β * y) / 2 ≤ log (R y) := by
    have := log_le_log (by positivity) (hR y)
    rw [log_mul (by positivity) (by positivity), log_exp, log_pow] at this
    push_cast at this; linarith
  have on : ∀ A : Set ℝ, MeasurableSet A → p ≤ gaussianReal 0 1 A → (∀ t ∈ A, R y ≤ |m + R y * t|) →
      p * ENNReal.ofReal ((log c + β * y) / 2) ≤ step1 h Γ R (fun q => ENNReal.ofReal (log (1 + sz q))) q := by
    intro A mA pA big
    calc _ ≤ ∫⁻ _t in A, ENNReal.ofReal ((log c + β * y) / 2) ∂gaussianReal 0 1 := by
          rw [setLIntegral_const, mul_comm]; gcongr
      _ ≤ ∫⁻ t in A, ENNReal.ofReal (log (1 + sz (go h Γ R (q, t)))) ∂gaussianReal 0 1 := by
          refine setLIntegral_mono' mA fun t ht => ENNReal.ofReal_le_ofReal (lg.trans (log_le_log (Rp y) ?_))
          unfold sz go
          simp only [← hy, ← hm]
          linarith [big t ht, abs_nonneg y]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have main : p * ENNReal.ofReal ((log c + β * y) / 2) ≤ step1 h Γ R (fun q => ENNReal.ofReal (log (1 + sz q))) q := by
    have Ry := Rp y
    rcases le_total 0 m with s | s
    · refine on _ measurableSet_Ici (hp ▸ min_le_left _ _) fun t ht => le_trans ?_ (le_abs_self _)
      have : (1 : ℝ) ≤ t := ht
      nlinarith
    · refine on _ measurableSet_Iic (hp ▸ min_le_right _ _) fun t ht => le_trans ?_ (neg_le_abs _)
      have : t ≤ -1 := ht
      nlinarith
  rw [← hy]
  calc p * ENNReal.ofReal (β / 2 * y) ≤ p * (ENNReal.ofReal ((log c + β * y) / 2) + ENNReal.ofReal (|log c| / 2)) := by
        gcongr
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
        linarith [neg_abs_le (log c)]
    _ ≤ _ := by rw [mul_add]; exact add_le_add main (mul_le_of_le_one_left zero_le p1)

include hh hβ Rp in
/-- After one more step the position has the size of the noise. -/
theorem rise_two : ∃ e : ℝ≥0∞, e ≠ 0 ∧ ∀ q : ℝ × ℝ, e * ENNReal.ofReal (R (q.1 + h * q.2)) ≤
    step1 h Γ R (fun q => ENNReal.ofReal (β / 2 * (q.1 + h * q.2))) q +
      ENNReal.ofReal (β / 2 * (1 + h)) * ENNReal.ofReal (|q.1 + h * q.2| + |(1 - Γ * h) * q.2 - h * (q.1 + h * q.2)|) := by
  refine ⟨ENNReal.ofReal (β / 2 * h) * gaussianReal 0 1 (Set.Ici 1),
    mul_ne_zero (by simpa using by positivity) fun z => ?_, fun q => ?_⟩
  · have := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero z; simp at this
  obtain ⟨y, hy⟩ : ∃ y, y = q.1 + h * q.2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - Γ * h) * q.2 - h * y := ⟨_, rfl⟩
  rw [← hy, ← hm]
  have Ry := Rp y
  calc _ = ∫⁻ _t in Set.Ici (1 : ℝ), ENNReal.ofReal (β / 2 * h * R y) ∂gaussianReal 0 1 := by
        rw [setLIntegral_const, ENNReal.ofReal_mul (by positivity : 0 ≤ β / 2 * h)]; ring
    _ ≤ ∫⁻ t in Set.Ici (1 : ℝ), (ENNReal.ofReal (β / 2 * (y + h * (m + R y * t))) +
          ENNReal.ofReal (β / 2 * (1 + h)) * ENNReal.ofReal (|y| + |m|)) ∂gaussianReal 0 1 := by
        refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
        have t1 : (1 : ℝ) ≤ t := ht
        have a1 : β / 2 * h * R y ≤ β / 2 * h * R y * t := le_mul_of_one_le_right (by positivity) t1
        have a2 : -(y + h * m) ≤ (1 + h) * (|y| + |m|) := by
          nlinarith [neg_abs_le y, neg_abs_le m, abs_nonneg y, abs_nonneg m, mul_nonneg hh.le (abs_nonneg y)]
        nlinarith [mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ β / 2)]
    _ ≤ ∫⁻ t, (ENNReal.ofReal (β / 2 * (y + h * (m + R y * t))) +
          ENNReal.ofReal (β / 2 * (1 + h)) * ENNReal.ofReal (|y| + |m|)) ∂gaussianReal 0 1 := setLIntegral_le_lintegral _ _
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        congr 1
        unfold step1
        simp only [← hy, ← hm]

include hh ne hβ hc Rp hR in
/-- **No stationary law along one direction.** If the variance of a kick at the position `y` is at least `c exp (β y)` and
at most exponential in `|y|`, then the chain has no stationary law, except possibly for `Γ h = 1`. -/
theorem no_law_line (hC : 0 ≤ C) (hk : 0 ≤ k) (Rk : ∀ y, R y ≤ C * exp (k * |y|)) (mR : Measurable R)
    {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (st : ∀ G : ℝ × ℝ → ℝ≥0∞, Measurable G → ∫⁻ q, G q ∂ν = ∫⁻ q, step1 h Γ R G q ∂ν) : False := by
  have R0 : ∀ y, 0 ≤ R y := fun y => (Rp y).le
  have msz : Measurable sz := by unfold sz; fun_prop
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → ℝ, g = fun q => log (1 + sz q) := ⟨_, rfl⟩
  have mg : Measurable g := by rw [hg]; fun_prop
  have g0 : ∀ q, 0 ≤ g q := fun q => by rw [hg]; exact log_nonneg (by linarith [sz_nonneg q])
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → ℝ≥0∞, f = fun q => ENNReal.ofReal (g q) := ⟨_, rfl⟩
  have mf : Measurable f := by rw [hf]; fun_prop
  have mgo := go_meas (h := h) (Γ := Γ) mR
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ × ℝ → ℝ≥0∞,
    ψ = fun q => ∫⁻ t, ENNReal.ofReal (g (go h Γ R (q, t)) - g q) ∂gaussianReal 0 1 := ⟨_, rfl⟩
  have mψ : Measurable ψ := by
    rw [hψ]
    exact Measurable.lintegral_prod_right' (f := fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (g (go h Γ R p) - g p.1)) (by fun_prop)
  have fub : ∀ F : (ℝ × ℝ) × ℝ → ℝ≥0∞, Measurable F →
      ∫⁻ p, F p ∂ν.prod (gaussianReal 0 1) = ∫⁻ q, ∫⁻ t, F (q, t) ∂gaussianReal 0 1 ∂ν := fun F mF =>
    lintegral_prod F mF.aemeasurable
  -- the rise has a finite mean
  have push : (ν.prod (gaussianReal 0 1)).map (go h Γ R) = ν := by
    refine Measure.ext fun A mA => ?_
    have := st (A.indicator 1) (measurable_one.indicator mA)
    rw [lintegral_indicator_one mA] at this
    rw [this, ← lintegral_indicator_one mA, lintegral_map (measurable_one.indicator mA) mgo,
      fub (fun p => A.indicator 1 (go h Γ R p)) ((measurable_one.indicator mA).comp mgo)]
    rfl
  obtain ⟨K, hK, fa⟩ := fall (R := R) ne
  have fin : ∫⁻ q, ψ q ∂ν ≠ ∞ := by
    have ud := up_le_down mgo push mg g0
    rw [fub (fun p => ENNReal.ofReal (g (go h Γ R p) - g p.1)) (by fun_prop),
      fub (fun p => ENNReal.ofReal (g p.1 - g (go h Γ R p))) (by fun_prop)] at ud
    refine ne_top_of_le_ne_top hK ?_
    calc _ ≤ ∫⁻ q, ∫⁻ t, ENNReal.ofReal (g q - g (go h Γ R (q, t))) ∂gaussianReal 0 1 ∂ν := by rw [hψ]; exact ud
      _ ≤ ∫⁻ _q, K ∂ν := lintegral_mono fun q => by simpa only [hg] using fa q
      _ = K := by simp
  -- one step adds the rise
  have add1 : ∀ q, step1 h Γ R f q ≤ ψ q + f q := fun q => by
    have : ψ q + f q = ∫⁻ t, (ENNReal.ofReal (g (go h Γ R (q, t)) - g q) + f q) ∂gaussianReal 0 1 := by
      rw [lintegral_add_right _ measurable_const, hψ]; simp
    rw [this]
    refine lintegral_mono fun t => ?_
    simp only [hf]
    refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
    rw [sub_add_cancel]; rfl
  -- three steps are finite
  obtain ⟨K₁, hK₁, l1⟩ := log_lin (h := h) (Γ := Γ) hC hk R0 Rk
  obtain ⟨K₂, k₂, hK₂, k2, l2⟩ := lin_exp (h := h) (Γ := Γ) hC hk R0 Rk hK₁ l1
  have three : ∀ q, step1 h Γ R (step1 h Γ R (step1 h Γ R f)) q ≠ ∞ := fun q => by
    have := exp_fin (h := h) (Γ := Γ) R0 hK₂ k2 l2 q
    rw [hf, hg]; exact this
  -- four steps are infinite
  obtain ⟨p, K₃, p0, p1, hK₃, r1⟩ := rise_one (h := h) (Γ := Γ) hc Rp hR
  have r1 : ∀ q : ℝ × ℝ, p * ENNReal.ofReal (β / 2 * (q.1 + h * q.2)) ≤ step1 h Γ R f q + K₃ := by rw [hf, hg]; exact r1
  obtain ⟨e, e0, r2⟩ := rise_two (h := h) (Γ := Γ) hh hβ Rp
  obtain ⟨J, hJ, mv⟩ := move h Γ
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ → ℝ≥0∞, D = fun q => K₃ + p * (ENNReal.ofReal (β / 2 * (1 + h)) *
    ENNReal.ofReal (|q.1 + h * q.2| + |(1 - Γ * h) * q.2 - h * (q.1 + h * q.2)|)) := ⟨_, rfl⟩
  have mD : Measurable D := by rw [hD]; fun_prop
  have D1 : ∀ q, D q ≤ (K₃ + p * ENNReal.ofReal (β / 2 * (1 + h)) * ENNReal.ofReal (2 * J)) *
      ENNReal.ofReal (1 + sz q) := fun q => by
    have s0 := sz_nonneg q
    have one := one_le_sz q
    rw [hD, add_mul]
    refine add_le_add (le_mul_of_one_le_right' one) ?_
    simp only [mul_assoc]
    gcongr
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨m1, m2⟩ := mv q
    nlinarith
  obtain ⟨K₄, k₄, hK₄, k4, l4⟩ := lin_exp (h := h) (Γ := Γ) hC hk R0 Rk (by finiteness) D1
  have fD : ∀ q, step1 h Γ R (step1 h Γ R D) q ≠ ∞ := exp_fin (h := h) (Γ := Γ) R0 hK₄ k4 l4
  have m1 := step1_meas (h := h) (Γ := Γ) mR mf
  have m2 := step1_meas (h := h) (Γ := Γ) mR m1
  have m3 := step1_meas (h := h) (Γ := Γ) mR m2
  have two : ∀ q : ℝ × ℝ, p * e * ENNReal.ofReal (R (q.1 + h * q.2)) ≤ step1 h Γ R (step1 h Γ R f) q + D q := fun q => by
    have mm : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (β / 2 * (q.1 + h * q.2)) := by fun_prop
    have a := step1_mono (h := h) (Γ := Γ) (R := R) r1 q
    rw [step1_mul mR mm, step1_add mR m1, step1_const] at a
    calc _ = p * (e * ENNReal.ofReal (R (q.1 + h * q.2))) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_right (r2 q) p
      _ ≤ _ := by rw [mul_add, hD, ← add_assoc]; exact add_le_add_left a _
  have four : ∀ q, step1 h Γ R (step1 h Γ R (step1 h Γ R (step1 h Γ R f))) q = ∞ := fun q => by
    have low : ∀ q : ℝ × ℝ, ENNReal.ofReal (√c * exp (β / 2 * (q.1 + h * q.2))) ≤
        ENNReal.ofReal (R (q.1 + h * q.2)) := fun q => by
      refine ENNReal.ofReal_le_ofReal (abs_le_of_sq_le_sq' ?_ (R0 _)).2
      refine le_trans (le_of_eq ?_) (hR _)
      rw [mul_pow, sq_sqrt hc.le, ← exp_natCast_mul]; congr 2; push_cast; ring
    have top : step1 h Γ R (step1 h Γ R fun q => ENNReal.ofReal (R (q.1 + h * q.2))) q = ∞ :=
      four_top hh hβ (by positivity) (by positivity) Rp (three_ge (by positivity) hR low) q
    have mr : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (R (q.1 + h * q.2)) := by fun_prop
    have a := step1_mono (h := h) (Γ := Γ) (R := R) (step1_mono (h := h) (Γ := Γ) (R := R) two) q
    have e1 : step1 h Γ R (fun q : ℝ × ℝ => p * e * ENNReal.ofReal (R (q.1 + h * q.2))) =
        fun q => p * e * step1 h Γ R (fun q => ENNReal.ofReal (R (q.1 + h * q.2))) q := funext (step1_mul mR mr _)
    have e2 : step1 h Γ R (fun q => step1 h Γ R (step1 h Γ R f) q + D q) =
        fun q => step1 h Γ R (step1 h Γ R (step1 h Γ R f)) q + step1 h Γ R D q := funext (step1_add mR m2)
    rw [e1, e2, step1_mul mR (step1_meas mR mr), top, step1_add mR m3, ENNReal.mul_top (mul_ne_zero p0 e0), top_le_iff,
      ENNReal.add_eq_top] at a
    exact a.resolve_right (fD q)
  have all : ∀ q, step1 h Γ R (step1 h Γ R (step1 h Γ R ψ)) q = ∞ := fun q => by
    have a := step1_mono (h := h) (Γ := Γ) (R := R) (step1_mono (h := h) (Γ := Γ) (R := R)
      (step1_mono (h := h) (Γ := Γ) (R := R) add1)) q
    have e1 : step1 h Γ R (fun q => ψ q + f q) = fun q => step1 h Γ R ψ q + step1 h Γ R f q := funext (step1_add mR mψ)
    have n1 := step1_meas (h := h) (Γ := Γ) mR mψ
    have e2 : step1 h Γ R (fun q => step1 h Γ R ψ q + step1 h Γ R f q) =
      fun q => step1 h Γ R (step1 h Γ R ψ) q + step1 h Γ R (step1 h Γ R f) q := funext (step1_add mR n1)
    rw [four, e1, e2, step1_add mR (step1_meas mR n1), top_le_iff, ENNReal.add_eq_top] at a
    exact a.resolve_right (three q)
  have n1 := step1_meas (h := h) (Γ := Γ) mR mψ
  have n2 := step1_meas (h := h) (Γ := Γ) mR n1
  apply fin
  rw [st _ mψ, st _ n1, st _ n2]
  simp [all]

end law

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **No stationary distribution under unbounded noise.** Let the variance of the errors depend on one coordinate `y` and
lie between `c exp (β y)` and `C exp (k |y|)`. Then SGHMC has no stationary distribution, at every step size `h`, every
added noise and every friction `Γ` except `Γ = 1 / h`. -/
theorem no_law {h Γ Q₀ c β C k : ℝ} (hh : 0 < h) (ne : Γ * h ≠ 1) (hc : 0 < c) (hβ : 0 < β) {s : ℝ → ℝ} (ms : Measurable s) (low : ∀ y, c * exp (β * y) ≤ s y ^ 2) (high : ∀ y, s y ^ 2 ≤ C * exp (k * |y|))
    {a : E} (ha : ‖a‖ = 1) {μ : Measure (Fin 2 → E)} [IsProbabilityMeasure μ] :
    next h Γ Q₀ (fun x => s ⟪a, x⟫) μ ≠ μ := fun st => by
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun y => √((h * s y) ^ 2 + √Q₀ ^ 2) := ⟨_, rfl⟩
  have mR : Measurable R := by rw [hR]; fun_prop
  obtain ⟨Rp, Rl⟩ := noise_low (Q₀ := Q₀) hh hc low hR
  have mp : Measurable fun z : Fin 2 → E => (⟪a, z 0⟫, ⟪a, z 1⟫) := by fun_prop
  have hC : 0 ≤ C := by simpa using (by positivity : 0 ≤ c * exp (β * 0)).trans ((low 0).trans (high 0))
  have up : ∀ y, R y ≤ √(h ^ 2 * C + √Q₀ ^ 2) * exp (|k| / 2 * |y|) := fun y => by
    have e : exp (|k| / 2 * |y|) = √(exp (|k| * |y|)) := by
      rw [← exp_half]; ring_nf
    rw [hR, e, ← sqrt_mul (by positivity)]
    refine sqrt_le_sqrt ?_
    have e1 : 1 ≤ exp (|k| * |y|) := one_le_exp (by positivity)
    have e2 : s y ^ 2 ≤ C * exp (|k| * |y|) := (high y).trans (by gcongr; exact le_abs_self k)
    nlinarith [mul_le_mul_of_nonneg_left e2 (sq_nonneg h), mul_le_mul_of_nonneg_left e1 (sq_nonneg √Q₀)]
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) mp.aemeasurable).mpr inferInstance
  refine no_law_line hh ne hβ (by positivity : 0 < h ^ 2 * c) Rp Rl (sqrt_nonneg _) (by positivity) up mR
    (ν := μ.map fun z => (⟪a, z 0⟫, ⟪a, z 1⟫)) fun G mG => ?_
  rw [lintegral_map mG mp, lintegral_map (step1_meas mR mG) mp]
  exact line_step ms hR ha st mG

/-- The example of the paper: the variance `v exp (β y - β ^ 2 / 2)` has the mean `v` under the normal distribution. -/
theorem no_law_loglinear {h Γ Q₀ v β : ℝ} (hh : 0 < h) (ne : Γ * h ≠ 1) (hv : 0 < v) (hβ : 0 < β) {a : E} (ha : ‖a‖ = 1)
    {μ : Measure (Fin 2 → E)} [IsProbabilityMeasure μ] :
    next h Γ Q₀ (fun x => √(v * exp (β * ⟪a, x⟫ - β ^ 2 / 2))) μ ≠ μ := by
  have e : ∀ y, √(v * exp (β * y - β ^ 2 / 2)) ^ 2 = v * exp (-(β ^ 2 / 2)) * exp (β * y) := fun y => by
    rw [sq_sqrt (by positivity), mul_assoc, ← exp_add]; ring_nf
  refine no_law (c := v * exp (-(β ^ 2 / 2))) (C := v * exp (-(β ^ 2 / 2))) (β := β) (k := β) hh ne (by positivity) hβ
    (s := fun y => √(v * exp (β * y - β ^ 2 / 2))) (by fun_prop) (fun y => (e y).ge) (fun y => ?_) ha
  rw [e]
  gcongr
  exact le_abs_self y

end RTS.SghmcUnbounded
