import RTS.Bias.Overdamped.OverdampedStartDerivatives

/-!
# Exponential moments and the semigroup property (paper: `prop:langevin-poisson`)

* `V x = √(1 + |x|²)`. The weights are `exp (θ V)` with any `θ > 0`.
* `Dr`, `drift_exists`: for a force with linear growth and `x · s(x) ≤ b - m |x|²`, and for every `θ₀`, the weights `exp (θ V)`, `θ ≤ θ₀`, contract in one step
  of size `1/n` up to a constant, for all large `n`.
* `moment`: exponential moments, uniformly in the number of steps.
* `semigroup`: expectations after `m + l` steps.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.OverDrift

open ShiftedNoise OverChain OverBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exponent of the weights. -/
noncomputable def V (x : E) : ℝ := √(1 + ‖x‖ ^ 2)

theorem V_cont : Continuous (V : E → ℝ) := by unfold V; fun_prop

theorem V_sq (x : E) : V x ^ 2 = 1 + ‖x‖ ^ 2 := sq_sqrt (by positivity)

theorem V_nonneg (x : E) : 0 ≤ V x := sqrt_nonneg _

theorem V_one (x : E) : 1 ≤ V x := by
  have := V_sq x; have := V_nonneg x; nlinarith [sq_nonneg ‖x‖]

theorem norm_le_V (x : E) : ‖x‖ ≤ V x := by
  have := V_sq x; have := V_nonneg x; nlinarith [norm_nonneg x]

theorem V_le (x : E) : V x ≤ 1 + ‖x‖ := by
  have := V_sq x; have := V_nonneg x; nlinarith [norm_nonneg x]

/-- The exponent along a displacement. -/
theorem V_step (y w : E) : V (y + w) ≤ V y + ⟪(V y)⁻¹ • y, w⟫ + ‖w‖ ^ 2 / 2 := by
  have a := V_sq y
  have b := V_sq (y + w)
  have p := V_one y
  have q := V_nonneg (y + w)
  rw [norm_add_sq_real] at b
  have e : ⟪(V y)⁻¹ • y, w⟫ = ⟪y, w⟫ / V y := by rw [real_inner_smul_left]; ring
  rw [e]
  have p0 : 0 < V y := by linarith
  have k : V (y + w) * V y ≤ V y ^ 2 + ⟪y, w⟫ + ‖w‖ ^ 2 / 2 := by nlinarith [sq_nonneg (V (y + w) - V y)]
  have k2 : ‖w‖ ^ 2 / 2 ≤ ‖w‖ ^ 2 / 2 * V y := le_mul_of_one_le_right (by positivity) p
  have : V (y + w) * V y ≤ (V y + ⟪y, w⟫ / V y + ‖w‖ ^ 2 / 2) * V y := by
    have : (V y + ⟪y, w⟫ / V y + ‖w‖ ^ 2 / 2) * V y = V y ^ 2 + ⟪y, w⟫ + ‖w‖ ^ 2 / 2 * V y := by field_simp
    rw [this]; linarith
  exact le_of_mul_le_mul_right this p0

theorem V_add (x w : E) : V (x + w) ≤ V x + ‖w‖ := by
  have a := V_sq x
  have b := V_sq (x + w)
  have c := norm_le_V x
  have q := V_nonneg (x + w)
  have p := V_nonneg x
  rw [norm_add_sq_real] at b
  have i := (abs_le.mp (abs_real_inner_le_norm x w)).2
  have w0 := norm_nonneg w
  have : V (x + w) ^ 2 ≤ (V x + ‖w‖) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right c w0]
  exact (abs_le_of_sq_le_sq' this (by positivity)).2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The weights contract in one step of size `1/n`, `n ≥ n₀`, up to a constant. -/
structure Dr (s : E → E) (κ K θ₀ : ℝ) (n₀ : ℕ) : Prop where
  κ0 : 0 < κ
  κ1 : κ ≤ 1
  K0 : 0 ≤ K
  θ0 : 0 < θ₀
  n2 : 2 ≤ n₀
  drift : ∀ n ≥ n₀, ∀ θ, 0 ≤ θ → θ ≤ θ₀ → ∀ z : E,
    ∫⁻ ζ, ENNReal.ofReal (exp (θ * V (stp s (1 / n) z ζ))) ∂stdGaussian E ≤ ENNReal.ofReal (exp (θ * ((1 - κ / n) * V z + K / n)))

/-- The drift of the deterministic part. -/
theorem V_euler {s : E → E} {c M m b h : ℝ} (M0 : 0 ≤ M) (m0 : 0 < m) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (hg : ∀ x, ‖s x‖ ≤ c + M * ‖x‖)
    (hd : ∀ x, ⟪x, s x⟫ ≤ b - m * ‖x‖ ^ 2) (h0 : 0 < h) (h1 : h ≤ 1) (h2 : h * (2 * M ^ 2) ≤ m) (h3 : h * m ≤ 1) (x : E) :
    V (x + h • s x) ≤ (1 - h * m / 2) * V x + h * (m + 2 * b + 2 * c ^ 2) := by
  have v1 := V_one x
  have v2 := V_sq x
  have x0 := norm_nonneg x
  have a1 : ‖s x‖ ^ 2 ≤ 2 * c ^ 2 + 2 * M ^ 2 * ‖x‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hg x) 2
    nlinarith [sq_nonneg (c - M * ‖x‖)]
  have a2 : h ^ 2 * ‖s x‖ ^ 2 ≤ h * (2 * c ^ 2) + h * m * ‖x‖ ^ 2 := by
    calc h ^ 2 * ‖s x‖ ^ 2 ≤ h ^ 2 * (2 * c ^ 2 + 2 * M ^ 2 * ‖x‖ ^ 2) := by gcongr
      _ = h * (h * (2 * c ^ 2)) + h * (h * (2 * M ^ 2)) * ‖x‖ ^ 2 := by ring
      _ ≤ h * (1 * (2 * c ^ 2)) + h * m * ‖x‖ ^ 2 := by gcongr
      _ = _ := by ring
  have a3 : V (x + h • s x) ^ 2 ≤ (1 - h * m) * V x ^ 2 + h * (m + 2 * b + 2 * c ^ 2) := by
    rw [V_sq, v2, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos h0, mul_pow]
    have := mul_le_mul_of_nonneg_left (hd x) h0.le
    nlinarith
  obtain ⟨u, hu⟩ : ∃ u, u = h * m := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = h * (m + 2 * b + 2 * c ^ 2) := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by rw [hk]; positivity
  have u0 : 0 < u := by rw [hu]; positivity
  rw [← hu] at a3 h3 ⊢
  rw [← hk] at a3 ⊢
  generalize V x = v at v1 a3 ⊢
  have p : 0 ≤ (1 - u / 2) * v + k := by
    have : 0 ≤ 1 - u / 2 := by linarith
    positivity
  refine (abs_le_of_sq_le_sq' (a3.trans ?_) p).2
  have q : 1 ≤ 2 * ((1 - u / 2) * v) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right q k0, sq_nonneg (u * v), sq_nonneg k]

/-- The noise of one step. -/
theorem V_noise {θ θ₀ h : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ θ₀) (h0 : 0 < h) (h1 : 8 * θ₀ * h ≤ 1) (y : E) :
    ∫⁻ ζ, ENNReal.ofReal (exp (θ * V (y + √(2 * h) • ζ))) ∂stdGaussian E ≤
      ENNReal.ofReal (exp (θ * (V y + h * (4 * θ₀ + 4 * Module.finrank ℝ E)))) := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Module.finrank ℝ E := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; exact Nat.cast_nonneg _
  rw [← hd]
  have th : θ * h ≤ θ₀ * h := by gcongr
  have hh : 0 ≤ θ * h := by positivity
  let e : E := (2 * θ * √(2 * h)) • (V y)⁻¹ • y
  have ne : ‖e‖ ^ 2 / 2 ≤ θ * h * (4 * θ₀ + 4 * d) := by
    have v1 := V_one y
    have v0 : 0 < V y := by linarith
    have : ‖(V y)⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr v0), inv_mul_le_iff₀ v0, mul_one]; exact norm_le_V y
    have k : ‖e‖ ^ 2 ≤ (2 * θ * √(2 * h)) ^ 2 * 1 := by
      change ‖(2 * θ * √(2 * h)) • (V y)⁻¹ • y‖ ^ 2 ≤ _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have := pow_le_one₀ (n := 2) (norm_nonneg _) this
      gcongr
    have sq := sq_sqrt (by positivity : 0 ≤ 2 * h)
    have : (2 * θ * √(2 * h)) ^ 2 = 8 * θ * (θ * h) := by rw [mul_pow, sq]; ring
    rw [this] at k
    have : θ * (θ * h) ≤ θ₀ * (θ * h) := by gcongr
    have : 0 ≤ θ * h * (4 * d) := by positivity
    nlinarith
  have I1 : ∫⁻ ζ, ENNReal.ofReal (exp ⟪ζ, e⟫) ∂stdGaussian E ≤ ENNReal.ofReal (exp (θ * h * (4 * θ₀ + 4 * d))) := by
    rw [lintegral_exp_inner]; exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ne)
  have I2 : ∫⁻ ζ : E, ENNReal.ofReal (exp (2 * θ * h * ‖ζ‖ ^ 2)) ∂stdGaussian E ≤ ENNReal.ofReal (exp (θ * h * (4 * θ₀ + 4 * d))) := by
    rw [NoiseMoments.lintegral_exp_sq (E := E) (t := 2 * θ * h) (by nlinarith), ← hd]
    refine ENNReal.ofReal_le_ofReal ?_
    have b : exp (-(8 * (θ * h))) ≤ 1 - 2 * (2 * θ * h) := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by nlinarith)]
      refine le_trans ?_ (add_one_le_exp _)
      rw [inv_le_iff_one_le_mul₀ (by nlinarith)]
      nlinarith
    refine (Real.rpow_le_rpow_of_nonpos (exp_pos _) b (by linarith : -(d / 2) ≤ 0)).trans ?_
    rw [← Real.exp_mul]
    refine exp_le_exp.mpr ?_
    have : 0 ≤ θ₀ := t0.trans t1
    have : 0 ≤ θ * h * (4 * θ₀) := by positivity
    linarith
  have pt : ∀ ζ : E, ENNReal.ofReal (exp (θ * V (y + √(2 * h) • ζ))) ≤
      ENNReal.ofReal (exp (θ * V y) / 2) * (ENNReal.ofReal (exp ⟪ζ, e⟫) + ENNReal.ofReal (exp (2 * θ * h * ‖ζ‖ ^ 2))) := fun ζ => by
    rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a := mul_le_mul_of_nonneg_left (V_step y (√(2 * h) • ζ)) t0
    have sq := sq_sqrt (by positivity : 0 ≤ 2 * h)
    have n : ‖√(2 * h) • ζ‖ ^ 2 = 2 * h * ‖ζ‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq]
    have i : ⟪ζ, e⟫ = 2 * (θ * ⟪(V y)⁻¹ • y, √(2 * h) • ζ⟫) := by
      change ⟪ζ, (2 * θ * √(2 * h)) • (V y)⁻¹ • y⟫ = _
      rw [inner_smul_right, inner_smul_right, real_inner_smul_left, inner_smul_right, real_inner_comm ζ y]; ring
    rw [n] at a
    obtain ⟨u, hu⟩ : ∃ u, u = θ * ⟪(V y)⁻¹ • y, √(2 * h) • ζ⟫ := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = θ * h * ‖ζ‖ ^ 2 := ⟨_, rfl⟩
    have e2 : exp (2 * θ * h * ‖ζ‖ ^ 2) = exp v ^ 2 := by rw [← exp_nat_mul, hv]; congr 1; push_cast; ring
    have e1 : exp ⟪ζ, e⟫ = exp u ^ 2 := by rw [← exp_nat_mul, i, ← hu]; congr 1
    rw [e1, e2]
    calc _ ≤ exp (θ * V y + (u + v)) := exp_le_exp.mpr (by rw [hu, hv]; linarith)
      _ = exp (θ * V y) / 2 * (2 * exp u * exp v) := by rw [exp_add, exp_add]; ring
      _ ≤ _ := by gcongr; exact two_mul_le_add_sq _ _
  calc _ ≤ _ := lintegral_mono pt
    _ = ENNReal.ofReal (exp (θ * V y) / 2) * (∫⁻ ζ, ENNReal.ofReal (exp ⟪ζ, e⟫) ∂stdGaussian E +
          ∫⁻ ζ : E, ENNReal.ofReal (exp (2 * θ * h * ‖ζ‖ ^ 2)) ∂stdGaussian E) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop)]
    _ ≤ ENNReal.ofReal (exp (θ * V y) / 2) * (ENNReal.ofReal (exp (θ * h * (4 * θ₀ + 4 * d))) +
          ENNReal.ofReal (exp (θ * h * (4 * θ₀ + 4 * d)))) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show θ * (V y + h * (4 * θ₀ + 4 * d)) = θ * V y + θ * h * (4 * θ₀ + 4 * d) by ring, exp_add]; ring

/-- **The drift condition for every weight.** -/
theorem drift_exists {s : E → E} {c M m b : ℝ} (M0 : 0 ≤ M) (m0 : 0 < m) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (hg : ∀ x, ‖s x‖ ≤ c + M * ‖x‖)
    (hd : ∀ x, ⟪x, s x⟫ ≤ b - m * ‖x‖ ^ 2) {θ₀ : ℝ} (θ00 : 0 < θ₀) : ∃ κ K : ℝ, ∃ n₀ : ℕ, Dr s κ K θ₀ n₀ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M ^ 2 / m + m + 8 * θ₀)
  have M2 : 0 ≤ 2 * M ^ 2 / m := by positivity
  refine ⟨min (m / 2) 1, (m + 2 * b + 2 * c ^ 2) + (4 * θ₀ + 4 * Module.finrank ℝ E), max 2 N, by positivity, min_le_right _ _, by positivity, θ00,
    le_max_left _ _, fun n hn θ t0 t1 x => ?_⟩
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left 2 N).trans hn
  have nN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 2 N).trans hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = 1 / (n : ℝ) := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have nh : n * h = 1 := by rw [hh]; field_simp
  have h1 : h ≤ 1 := by nlinarith
  have h2 : h * (2 * M ^ 2) ≤ m := by
    have : 2 * M ^ 2 / m ≤ n := by linarith
    rw [div_le_iff₀ m0] at this
    nlinarith [mul_le_mul_of_nonneg_left this h0.le]
  have h3 : h * m ≤ 1 := by nlinarith
  have h4 : 8 * θ₀ * h ≤ 1 := by nlinarith
  have e1 : ∀ r : ℝ, r / n = r * h := fun r => by rw [hh]; ring
  rw [← hh, e1, e1]
  refine (V_noise t0 t1 h0 h4 (x + h • s x)).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ t0)))
  have a := V_euler M0 m0 b0 c0 hg hd h0 h1 h2 h3 x
  have k : min (m / 2) 1 * h * V x ≤ m / 2 * h * V x := by
    have := V_nonneg x
    gcongr; exact min_le_left _ _
  nlinarith

variable {s : E → E} {κ K θ₀ : ℝ} {n₀ : ℕ}

theorem moment (hs : Continuous s) (L : Dr s κ K θ₀ n₀) {n : ℕ} (hn : n₀ ≤ n) (z : E)
    (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ₀) :
    ∫⁻ o, ENNReal.ofReal (exp (θ * V (pth s (1 / n) z m o))) ∂PN E ≤
      ENNReal.ofReal (exp (θ * ((1 - κ / n) ^ m * V z + K / κ))) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by have := L.n2; omega : 1 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  have κ0 := L.κ0
  have q0 : 0 ≤ 1 - κ / n := by
    have : κ / n ≤ 1 := by rw [div_le_one n0]; linarith [L.κ1]
    linarith
  have q1 : 1 - κ / n ≤ 1 := by have : 0 ≤ κ / n := by positivity
                                linarith
  have mV := (V_cont (E := E)).measurable
  induction m generalizing θ with
  | zero =>
    simp only [pth, pow_zero, one_mul, lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ h0))
    have := div_nonneg L.K0 κ0.le
    linarith
  | succ m ih =>
    have ms := (continuous_stp (h := 1 / n) hs).measurable
    have l := lintegral_next (measurable_pth (h := 1 / n) hs z m)
      (f := fun p => ENNReal.ofReal (exp (θ * V (stp s (1 / n) p.1 p.2))))
      ((mV.comp ms).const_mul θ).exp.ennreal_ofReal
    have θ' : θ * (1 - κ / n) ≤ θ₀ := (mul_le_of_le_one_right h0 q1).trans h1
    have mm := (measurable_pth (h := 1 / n) hs z m).mono (past_le m) le_rfl
    calc _ = _ := l
      _ ≤ ∫⁻ o, ENNReal.ofReal (exp (θ * (1 - κ / n) * V (pth s (1 / n) z m o))) *
          ENNReal.ofReal (exp (θ * (K / n))) ∂PN E := by
          refine lintegral_mono fun o => (L.drift n hn θ h0 h1 _).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
      _ ≤ ENNReal.ofReal (exp (θ * (1 - κ / n) * ((1 - κ / n) ^ m * V z + K / κ))) *
          ENNReal.ofReal (exp (θ * (K / n))) := by
          have m3 : Measurable fun o => ENNReal.ofReal
              (exp (θ * (1 - κ / n) * V (pth s (1 / n) z m o))) :=
            ((mV.comp mm).const_mul _).exp.ennreal_ofReal
          rw [lintegral_mul_const _ m3]
          gcongr
          exact ih (mul_nonneg h0 q0) θ'
      _ = _ := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2
          rw [pow_succ]; field_simp; ring

theorem moment' (hs : Continuous s) (L : Dr s κ K θ₀ n₀) {n : ℕ} (hn : n₀ ≤ n) (z : E)
    (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ₀) :
    ∫⁻ o, ENNReal.ofReal (exp (θ * V (pth s (1 / n) z m o))) ∂PN E ≤
      ENNReal.ofReal (exp (θ₀ * (K / κ)) * exp (θ * V z)) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by have := L.n2; omega : 1 ≤ n)
  have κ0 := L.κ0
  have q0 : 0 ≤ 1 - κ / n := by
    have : κ / n ≤ 1 := by rw [div_le_one (by linarith)]; linarith [L.κ1]
    linarith
  have q1 : (1 - κ / n) ^ m ≤ 1 := pow_le_one₀ q0 (by
    have := div_nonneg κ0.le (by linarith : (0 : ℝ) ≤ n)
    linarith)
  refine (moment hs L hn z m h0 h1).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  have a1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (V_nonneg z) q1) h0
  have a2 := mul_le_mul_of_nonneg_right h1 (div_nonneg L.K0 κ0.le)
  linarith

/-- The expectation of `f` after `m` steps of size `1/n`. -/
noncomputable def Ex (s : E → E) (n : ℕ) (f : E → ℝ) (m : ℕ) (z : E) : ℝ :=
  ∫ o, f (pth s (1 / n) z m o) ∂PN E

/-- Measurable functions with exponential growth in `V`. -/
def Gr (θ A : ℝ) (f : E → ℝ) : Prop :=
  Measurable f ∧ ∀ z, |f z| ≤ A * exp (θ * V z)

theorem Gr.nonneg {θ A : ℝ} {f : E → ℝ} (h : Gr θ A f) : 0 ≤ A := by
  have := (abs_nonneg _).trans (h.2 0)
  exact nonneg_of_mul_nonneg_left this (exp_pos _)

theorem integrable_pth (hs : Continuous s) (L : Dr s κ K θ₀ n₀) {n : ℕ} (hn : n₀ ≤ n)
    {θ A : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ₀) {f : E → ℝ} (hf : Gr θ A f) (z : E) (m : ℕ) :
    Integrable (fun o => f (pth s (1 / n) z m o)) (PN E) := by
  have mm := (measurable_pth (h := 1 / n) hs z m).mono (past_le m) le_rfl
  have i1 : Integrable (fun o => exp (θ * V (pth s (1 / n) z m o))) (PN E) := by
    refine ⟨((V_cont.measurable.comp mm).const_mul θ).exp.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun o => (exp_pos _).le)).mpr
      ((moment' hs L hn z m h0 h1).trans_lt ENNReal.ofReal_lt_top)
  exact (i1.const_mul A).mono' (hf.1.comp mm).aestronglyMeasurable (.of_forall fun o => hf.2 _)

theorem measurable_Ex (hs : Continuous s) {n : ℕ} {f : E → ℝ} (hf : Measurable f) (m : ℕ) :
    Measurable (Ex s n f m) := by
  have m1 : ∀ m, Measurable fun p : E × (ℕ → E) => pth s (1 / n) p.1 m p.2 := by
    intro m; induction m with
    | zero => exact measurable_fst
    | succ m ih =>
      exact (continuous_stp hs).measurable.comp (ih.prodMk ((measurable_pi_apply m).comp measurable_snd))
  have m2 : StronglyMeasurable fun p : E × (ℕ → E) => f (pth s (1 / n) p.1 m p.2) :=
    (hf.comp (m1 m)).stronglyMeasurable
  exact (m2.integral_prod_right' (ν := PN E)).measurable

theorem Ex_le (hs : Continuous s) (L : Dr s κ K θ₀ n₀) {n : ℕ} (hn : n₀ ≤ n)
    {θ A : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ₀) {f : E → ℝ} (hf : Gr θ A f) (m : ℕ) :
    Gr θ (A * exp (θ₀ * (K / κ))) (Ex s n f m) := by
  refine ⟨measurable_Ex hs hf.1 m, fun z => ?_⟩
  refine (norm_integral_le_lintegral_norm (μ := PN E)
    fun o => f (pth s (1 / n) z m o)).trans ?_
  have A0 := hf.nonneg
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc _ ≤ ∫⁻ o, ENNReal.ofReal A * ENNReal.ofReal (exp (θ * V (pth s (1 / n) z m o))) ∂PN E := by
        refine lintegral_mono fun o => ?_
        rw [← ENNReal.ofReal_mul A0]; exact ENNReal.ofReal_le_ofReal (hf.2 _)
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (exp (θ₀ * (K / κ)) * exp (θ * V z)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr; exact moment' hs L hn z m h0 h1
    _ = _ := by rw [← ENNReal.ofReal_mul A0, mul_assoc]

theorem Ex_succ (hs : Continuous s) (L : Dr s κ K θ₀ n₀) {n : ℕ} (hn : n₀ ≤ n)
    {θ A : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ₀) {f : E → ℝ} (hf : Gr θ A f) (m : ℕ) (z : E) :
    Ex s n f (m + 1) z = Ex s n (Ex s n f 1) m z := by
  have ms := (continuous_stp (h := 1 / n) hs).measurable
  have l := integral_next (measurable_pth (h := 1 / n) hs z m)
    (f := fun p => f (stp s (1 / n) p.1 p.2)) (hf.1.comp ms) (integrable_pth hs L hn h0 h1 hf z (m + 1))
  refine Eq.trans l (integral_congr_ae (.of_forall fun o => ?_))
  have k := integral_next (n := 0) (X := fun _ : ℕ → E => pth s (1 / n) z m o) measurable_const
    (f := fun p => f (stp s (1 / n) p.1 p.2)) (hf.1.comp ms)
    (integrable_pth hs L hn h0 h1 hf (pth s (1 / n) z m o) 1)
  simp only [integral_const, probReal_univ, one_smul] at k
  exact k.symm

theorem semigroup (hs : Continuous s) (L : Dr s κ K θ₀ n₀) {n : ℕ} (hn : n₀ ≤ n)
    {θ A : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ₀) {f : E → ℝ} (hf : Gr θ A f) (m l : ℕ) (z : E) :
    Ex s n f (m + l) z = Ex s n (Ex s n f l) m z := by
  induction l generalizing A f with
  | zero =>
    have : Ex s n f 0 = f := funext fun z => by simp [Ex, pth]
    rw [this, add_zero]
  | succ l ih =>
    rw [← add_assoc, Ex_succ hs L hn h0 h1 hf, ih (Ex_le hs L hn h0 h1 hf 1)]
    congr 1
    funext z'
    exact (Ex_succ hs L hn h0 h1 hf l z').symm

end RTS.OverDrift
