import RTS.Accuracy.Epochs.CostLongWindow

/-!
# The price of symmetric epochs, part 10: long epochs with a small friction (online appendix: `prop:f-symmetric`)

For frictions `γ ≤ Γ` and durations `T ≥ 1/2` the excess is at least `c min (1, γ T)²` with `c > 0` (`small_friction`). A small excess then requires a
small `γ T`, and a draw becomes expensive.

For durations up to 23 and for frictions above one this follows from `small_window`. For `γ ≤ 1` and longer epochs we use three values of the response
`S r + S (2 T - r)` of the first double epoch at the distance of half a period. They cancel the second term and every constant (`small_long`).
-/

open Filter Topology Set MeasureTheory

namespace RTS.EpochCost

open EpoHeat Langevin

variable {γ T : ℝ}

/-! ### Half a period -/

/-- The flow for a friction below two is a damped rotation with the frequency `ω`. -/
theorem rotation {ω : ℝ} (hω : ω ^ 2 = 1 - γ ^ 2 / 4) (t : ℝ) :
    ω * S γ t = Real.exp (-(γ / 2 * t)) * Real.sin (ω * t) ∧ C γ t - γ / 2 * S γ t = Real.exp (-(γ / 2 * t)) * Real.cos (ω * t) := by
  have dE : ∀ t, HasDerivAt (fun t => Real.exp (γ / 2 * t)) (Real.exp (γ / 2 * t) * (γ / 2)) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (γ / 2)).exp
  have dc : ∀ t, HasDerivAt (fun t => Real.cos (ω * t)) (-Real.sin (ω * t) * ω) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul ω).cos
  have ds : ∀ t, HasDerivAt (fun t => Real.sin (ω * t)) (Real.cos (ω * t) * ω) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul ω).sin
  have dw : ∀ t, HasDerivAt (fun t => C γ t - γ / 2 * S γ t) (-S γ t - γ / 2 * (C γ t - γ * S γ t)) t := fun t =>
    (hasDerivAt_C γ t).sub ((hasDerivAt_S γ t).const_mul (γ / 2))
  have du : ∀ t, HasDerivAt (fun t => ω * S γ t) (ω * (C γ t - γ * S γ t)) t := fun t => (hasDerivAt_S γ t).const_mul ω
  have h1 : ∀ t, HasDerivAt (fun t => Real.exp (γ / 2 * t) * ((C γ t - γ / 2 * S γ t) * Real.cos (ω * t) + ω * S γ t * Real.sin (ω * t))) 0 t := fun t =>
    ((dE t).mul (((dw t).mul (dc t)).add ((du t).mul (ds t)))).congr_deriv (by
      simp only [Pi.add_apply, Pi.mul_apply]
      linear_combination (Real.exp (γ / 2 * t) * Real.cos (ω * t) * S γ t) * hω)
  have h2 : ∀ t, HasDerivAt (fun t => Real.exp (γ / 2 * t) * (ω * S γ t * Real.cos (ω * t) - (C γ t - γ / 2 * S γ t) * Real.sin (ω * t))) 0 t := fun t =>
    ((dE t).mul (((du t).mul (dc t)).sub ((dw t).mul (ds t)))).congr_deriv (by
      simp only [Pi.sub_apply, Pi.mul_apply]
      linear_combination (-(Real.exp (γ / 2 * t) * Real.sin (ω * t) * S γ t)) * hω)
  have c1 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
  have c2 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv) t 0
  simp only [mul_zero, Real.exp_zero, C_zero, S_zero, sub_zero, mul_one, Real.cos_zero, Real.sin_zero, add_zero] at c1 c2
  have p := Real.sin_sq_add_cos_sq (ω * t)
  have q : Real.exp (-(γ / 2 * t)) * Real.exp (γ / 2 * t) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (γ / 2 * t) := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = Real.exp (-(γ / 2 * t)) := ⟨_, rfl⟩
  rw [← hE] at c1 c2 q
  rw [← hE'] at q ⊢
  constructor
  · linear_combination (-(ω * S γ t) * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2)) * q + (E' * Real.sin (ω * t)) * c1 +
      (E' * Real.cos (ω * t)) * c2 - (ω * S γ t) * p
  · linear_combination (-(C γ t - γ / 2 * S γ t) * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2)) * q + (E' * Real.cos (ω * t)) * c1 -
      (E' * Real.sin (ω * t)) * c2 - (C γ t - γ / 2 * S γ t) * p

/-- After half a period `P = π/ω` the response has changed its sign and is damped by the factor `exp (-γ P / 2)`. -/
theorem half_period {ω : ℝ} (ω0 : 0 < ω) (hω : ω ^ 2 = 1 - γ ^ 2 / 4) (t : ℝ) :
    S γ (t + Real.pi / ω) = -(Real.exp (-(γ / 2 * (Real.pi / ω))) * S γ t) := by
  have h1 := (rotation hω (t + Real.pi / ω)).1
  have h2 := (rotation hω t).1
  have e : ω * (t + Real.pi / ω) = ω * t + Real.pi := by field_simp
  have e2 : Real.exp (-(γ / 2 * (t + Real.pi / ω))) = Real.exp (-(γ / 2 * t)) * Real.exp (-(γ / 2 * (Real.pi / ω))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, Real.sin_add_pi, e2] at h1
  refine mul_left_cancel₀ ω0.ne' ?_
  linear_combination h1 + Real.exp (-(γ / 2 * (Real.pi / ω))) * h2

/-- The integral of `S²` over `n` half periods. -/
theorem period_integral {ω : ℝ} (hγ : 0 < γ) (ω0 : 0 < ω) (hω : ω ^ 2 = 1 - γ ^ 2 / 4) (n : ℕ) :
    ∫ s in (0 : ℝ)..n * (Real.pi / ω), S γ s ^ 2 = (1 - Real.exp (-(γ * (n * (Real.pi / ω))))) / (2 * γ) := by
  obtain ⟨h1, h2⟩ := rotation hω (n * (Real.pi / ω))
  have e : ω * (n * (Real.pi / ω)) = n * Real.pi := by field_simp
  rw [e] at h1 h2
  rw [Real.sin_nat_mul_pi, mul_zero] at h1
  have s0 : S γ (n * (Real.pi / ω)) = 0 := (mul_eq_zero.mp h1).resolve_left ω0.ne'
  rw [s0, mul_zero, sub_zero] at h2
  have o := one_sub γ (n * (Real.pi / ω))
  have c : Real.cos (n * Real.pi) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (n * Real.pi)
    rw [Real.sin_nat_mul_pi] at this; linarith
  have x : Real.exp (-(γ / 2 * (n * (Real.pi / ω)))) ^ 2 = Real.exp (-(γ * (n * (Real.pi / ω)))) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [s0, h2, mul_pow, c, x] at o
  rw [eq_div_iff (by positivity)]
  linarith

theorem exp_gap {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) : y / (1 + y) ≤ 1 - Real.exp (-x) := by
  have h1 : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (neg_le_neg h)
  have h2 : Real.exp (-y) ≤ 1 / (1 + y) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp y])
  have h3 : y / (1 + y) = 1 - 1 / (1 + y) := by field_simp; ring
  linarith

/-- **Long epochs with a friction of at most one**, by the values of the response at the distance of half a period. -/
theorem small_long (hγ : 0 < γ) (g1 : γ ≤ 1) (hT : 23 ≤ T) : (γ * T) ^ 2 / (32 * (2 + γ * T)) ≤ spread 0 T (pairAt (S γ) T) := by
  have T0 : 0 < T := by linarith
  have cS := continuous_S γ
  obtain ⟨ω, eω⟩ : ∃ ω, ω = √(1 - γ ^ 2 / 4) := ⟨_, rfl⟩
  have hω : ω ^ 2 = 1 - γ ^ 2 / 4 := by rw [eω]; exact Real.sq_sqrt (by nlinarith)
  have ω1 : 0.86 ≤ ω := by rw [eω]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have ω0 : 0 < ω := by linarith
  have ω2 : ω ≤ 1 := by nlinarith
  obtain ⟨P, hP⟩ : ∃ P, P = Real.pi / ω := ⟨_, rfl⟩
  have P1 : 3 ≤ P := by rw [hP, le_div_iff₀ ω0]; nlinarith [Real.pi_gt_three]
  have P2 : P ≤ 3.7 := by rw [hP, div_le_iff₀ ω0]; linarith [Real.pi_lt_d2]
  have P0 : 0 < P := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(γ / 2 * P)) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; exact Real.exp_pos _
  have q1 : q < 1 := by rw [hq]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have shift : ∀ t, S γ (t + P) = -(q * S γ t) := fun t => by rw [hq, hP]; exact half_period ω0 hω t
  -- the number of half periods
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((n : ℝ) + 2) * P ≤ T ∧ T < ((n : ℝ) + 3) * P := by
    have h1 := Nat.floor_le (show 0 ≤ T / P by positivity)
    have h2 := Nat.lt_floor_add_one (T / P)
    have h3 : 2 ≤ ⌊T / P⌋₊ := Nat.le_floor (by rw [le_div_iff₀ P0]; push_cast; linarith)
    refine ⟨⌊T / P⌋₊ - 2, ?_⟩
    rw [Nat.cast_sub h3]
    rw [le_div_iff₀ P0] at h1
    rw [div_lt_iff₀ P0] at h2
    constructor <;> push_cast <;> linarith
  obtain ⟨L, hL⟩ : ∃ L, L = (n : ℝ) * P := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have LT : L + 2 * P ≤ T := by rw [hL]; linarith [hn.1]
  have L2 : T / 2 ≤ L := by rw [hL]; linarith [hn.2]
  obtain ⟨K, hK⟩ := first_center γ T0
  let e : ℝ → ℝ := fun r => S γ r + S γ (2 * T - r) - K
  have ce : Continuous e := by simp only [e]; fun_prop
  have he : ∀ r, S γ r + S γ (2 * T - r) - K = e r := fun r => rfl
  -- three values of the response
  have three : ∀ r, e r - (1 - q) * e (r + P) - q * e (r + 2 * P) = (1 + q) * (1 - q ^ 2) * S γ r := fun r => by
    have a1 := shift r
    have a2 := shift (r + P)
    have b1 := shift (2 * T - (r + 2 * P))
    have b2 := shift (2 * T - (r + 2 * P) + P)
    rw [show r + P + P = r + 2 * P by ring, a1] at a2
    rw [show 2 * T - (r + 2 * P) + P + P = 2 * T - r by ring, b1] at b2
    rw [show 2 * T - (r + 2 * P) + P = 2 * T - (r + P) by ring] at b1
    simp only [e]
    rw [a1, a2, b1, b2]; ring
  have pt : ∀ r, ((1 + q) * (1 - q ^ 2)) ^ 2 * S γ r ^ 2 ≤ 2 * e r ^ 2 + (2 * (1 - q) * e (r + P) ^ 2 + 2 * q * e (r + 2 * P) ^ 2) := fun r => by
    rw [← mul_pow, ← three r]
    obtain ⟨x, hx⟩ : ∃ x, x = e r := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = e (r + P) := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = e (r + 2 * P) := ⟨_, rfl⟩
    rw [← hx, ← hy, ← hz]
    have h1 : 0 ≤ q * (1 - q) * (y - z) ^ 2 := mul_nonneg (mul_nonneg q0.le (by linarith)) (sq_nonneg _)
    linarith [sq_nonneg (x + (1 - q) * y + q * z), show 2 * x ^ 2 + (2 * (1 - q) * y ^ 2 + 2 * q * z ^ 2) - (x - (1 - q) * y - q * z) ^ 2 =
      (x + (1 - q) * y + q * z) ^ 2 + 2 * (q * (1 - q) * (y - z) ^ 2) by ring]
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ r in (0 : ℝ)..T, e r ^ 2 := ⟨_, rfl⟩
  have part : ∀ d, 0 ≤ d → L + d ≤ T → ∫ r in (0 : ℝ)..L, e (r + d) ^ 2 ≤ J := fun d d0 hd => by
    rw [intervalIntegral.integral_comp_add_right (fun r => e r ^ 2) d, hJ, zero_add]
    exact intervalIntegral.integral_mono_interval d0 (by linarith) hd (.of_forall fun r => sq_nonneg _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have i1 : IntervalIntegrable (fun r => 2 * e r ^ 2) volume 0 L := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun r => 2 * (1 - q) * e (r + P) ^ 2) volume 0 L := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun r => 2 * q * e (r + 2 * P) ^ 2) volume 0 L := (by fun_prop : Continuous _).intervalIntegrable _ _
  have main : ((1 + q) * (1 - q ^ 2)) ^ 2 * ((1 - Real.exp (-(γ * L))) / (2 * γ)) ≤ 4 * J := by
    have h := intervalIntegral.integral_mono_on L0 ((by fun_prop : Continuous fun r => ((1 + q) * (1 - q ^ 2)) ^ 2 * S γ r ^ 2).intervalIntegrable _ _)
      (i1.add (i2.add i3)) fun r _ => pt r
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 (i2.add i3), intervalIntegral.integral_add i2 i3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    have p1 := part 0 le_rfl (by linarith)
    simp only [add_zero] at p1
    have p2 := part P P0.le (by linarith)
    have p3 := part (2 * P) (by linarith) LT
    have pI := period_integral hγ ω0 hω n
    rw [← hP, ← hL] at pI
    rw [pI] at h
    have m2 := mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ 2 * (1 - q))
    have m3 := mul_le_mul_of_nonneg_left p3 (by linarith : 0 ≤ 2 * q)
    linarith
  -- numbers
  have f1 : γ / 2 ≤ 1 - q ^ 2 := by
    have e1 : q ^ 2 = Real.exp (-(γ * P)) := by rw [hq, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [e1]
    refine le_trans ?_ (exp_gap (y := γ * P) (by positivity) le_rfl)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_pos hγ P0, mul_le_mul g1 P2 P0.le zero_le_one]
  have f2 : γ * T / (2 + γ * T) ≤ 1 - Real.exp (-(γ * L)) := by
    refine le_trans (le_of_eq ?_) (exp_gap (y := γ * T / 2) (by positivity) (by nlinarith))
    field_simp
  have f3 : (γ / 2) ^ 2 ≤ ((1 + q) * (1 - q ^ 2)) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) (f1.trans ?_) 2
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have f4 : (γ / 2) ^ 2 * (γ * T / (2 + γ * T) / (2 * γ)) ≤ 4 * J := by
    refine le_trans ?_ main
    exact mul_le_mul f3 (div_le_div_of_nonneg_right f2 (by positivity)) (by positivity) (sq_nonneg _)
  rw [hK]
  simp only [he]
  rw [← hJ]
  calc (γ * T) ^ 2 / (32 * (2 + γ * T)) = T * ((γ / 2) ^ 2 * (γ * T / (2 + γ * T) / (2 * γ)) / 4) := by field_simp; ring
    _ ≤ T * J := mul_le_mul_of_nonneg_left (by linarith) T0.le

/-! ### All durations -/

/-- **Long epochs with a friction of at most `Γ`**: the excess is at least `c min (1, γ T)²`. -/
theorem small_friction {Γ : ℝ} (hΓ : 1 ≤ Γ) :
    ∃ c, 0 < c ∧ ∀ γ T, 0 < γ → γ ≤ Γ → 1 / 2 ≤ T → c * min 1 (γ * T) ^ 2 ≤ unitSym γ T := by
  obtain ⟨c, c0, hc⟩ := small_window hΓ
  refine ⟨min (c / 23) (1 / 96), by positivity, fun γ T hγ gΓ hT => ?_⟩
  have T0 : 0 < T := by linarith
  have b0 : 0 < γ * T := mul_pos hγ T0
  have first : spread 0 T (pairAt (S γ) T) ≤ unitSym γ T := by
    have h := (unitSym_bounds hγ T0).1.le_tsum 0 fun k _ => spread_nonneg T0.le (pairAt_continuous (continuous_S γ) _)
    simpa [unitSym] using h
  refine le_trans ?_ first
  obtain ⟨m, hm⟩ : ∃ m, m = min 1 (γ * T) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  have m1 : m ≤ 1 := by rw [hm]; exact min_le_left _ _
  have m2 : m ≤ γ * T := by rw [hm]; exact min_le_right _ _
  have sm : m ^ 2 ≤ (γ * T) ^ 2 := pow_le_pow_left₀ m0.le m2 2
  have so : m ^ 2 ≤ 1 := pow_le_one₀ m0.le m1
  rw [← hm]
  have k1 : min (c / 23) (1 / 96) * m ^ 2 ≤ c / 23 * m ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have k2 : min (c / 23) (1 / 96) * m ^ 2 ≤ 1 / 96 * m ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  rcases le_total T 23 with t | t
  · refine k1.trans (le_trans ?_ (hc γ T hγ gΓ hT))
    calc c / 23 * m ^ 2 ≤ c / 23 * (γ * T) ^ 2 := mul_le_mul_of_nonneg_left sm (by positivity)
      _ = c * (γ ^ 2 * T) * (T / 23) := by ring
      _ ≤ c * (γ ^ 2 * T) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := mul_one _
  · rcases le_total γ 1 with g | g
    · refine k2.trans (le_trans ?_ (small_long hγ g t))
      rw [le_div_iff₀ (by positivity)]
      rcases le_total (γ * T) 1 with b | b
      · nlinarith
      · nlinarith
    · refine k1.trans (le_trans ?_ (hc γ T hγ gΓ hT))
      have g2 : 1 ≤ γ ^ 2 := one_le_pow₀ g
      calc c / 23 * m ^ 2 ≤ c / 23 * 1 := mul_le_mul_of_nonneg_left so (by positivity)
        _ ≤ c * (1 * 23) := by linarith
        _ ≤ c * (γ ^ 2 * T) := mul_le_mul_of_nonneg_left (mul_le_mul g2 t (by norm_num) (by positivity)) c0.le

end RTS.EpochCost
