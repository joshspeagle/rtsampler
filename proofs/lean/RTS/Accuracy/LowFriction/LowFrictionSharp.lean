import RTS.Accuracy.LowFriction.LowFrictionForm

/-!
# The range of the friction is sharp for quadratic forms (paper: `prop:low-friction`)

`sharp`: if a positive definite quadratic form in the differences of the midpoints and of the velocities does not grow in one step for
the curvature `m` and for the curvature `M`, then `gap γ h m M ≥ 0`. The assumption `m cosh² (γ h / 2) ≤ M` holds for all small steps
if `m < M`. `gap_up`: the gap is at most `(γ² - (√M - √m)²) h²`, so it is negative for `γ < √M - √m` at every step.
-/

open Real

namespace RTS.ExplSharp

open ExplCircle

/-- One curvature: `y = 1 - 2 X` with `X = h² λ / 4`. -/
theorem one_curv {b c C y : ℝ} (c0 : 0 < c) (C0 : 0 < C) (bC : b ^ 2 < C)
    (dec : ∀ d p : ℝ, ((1 + c) * y * d - c * p) ^ 2 - 2 * b * ((1 + c) * y * d - c * p) * d + C * d ^ 2 ≤ d ^ 2 - 2 * b * d * p + C * p ^ 2) :
    ((C + c) * y - b * (1 + c)) ^ 2 ≤ (1 - y ^ 2) * (C * (1 + c) ^ 2 - (C + c) ^ 2) ∧ y ^ 2 ≤ 1 := by
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + c) * y := ⟨_, rfl⟩
  simp only [← hD] at dec
  have a1 : c ^ 2 ≤ C := by have := dec 0 1; nlinarith
  -- the determinant of the difference of the two forms
  have a2 : (c * D - b * (1 + c)) ^ 2 ≤ (C - c ^ 2) * (1 - D ^ 2 + 2 * b * D - C) := by
    have q : ∀ t : ℝ, 0 ≤ (C - c ^ 2) * (t * t) + 2 * (c * D - b * (1 + c)) * t + (1 - D ^ 2 + 2 * b * D - C) := fun t => by
      have := dec 1 t; nlinarith
    have := discrim_le_zero q
    unfold discrim at this
    nlinarith
  have a3 : C * D ^ 2 - 2 * b * (C + c) * D + b ^ 2 * (1 + c) ^ 2 ≤ (C - c ^ 2) * (1 - C) := by nlinarith
  have N0 : 0 ≤ (C - c ^ 2) * (1 - C) := by
    have k1 : C * (C * D ^ 2 - 2 * b * (C + c) * D + b ^ 2 * (1 + c) ^ 2) = (C * D - b * (C + c)) ^ 2 + b ^ 2 * ((C - c ^ 2) * (1 - C)) := by ring
    have k2 := mul_le_mul_of_nonneg_left a3 C0.le
    rw [k1] at k2
    have k3 : 0 ≤ (C - b ^ 2) * ((C - c ^ 2) * (1 - C)) := by nlinarith [sq_nonneg (C * D - b * (C + c))]
    exact nonneg_of_mul_nonneg_right k3 (by linarith)
  have eN : C * (1 + c) ^ 2 - (C + c) ^ 2 = (C - c ^ 2) * (1 - C) := by ring
  have key : ((C + c) * y - b * (1 + c)) ^ 2 ≤ (1 - y ^ 2) * (C * (1 + c) ^ 2 - (C + c) ^ 2) := by
    rw [hD] at a3; nlinarith
  refine ⟨key, ?_⟩
  rw [eN] at key
  rcases N0.eq_or_lt with z | z
  · rw [← z, mul_zero] at key
    have e : (C + c) * y = b * (1 + c) := by nlinarith [sq_nonneg ((C + c) * y - b * (1 + c))]
    have P0 : 0 < (C + c) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ P0
    have : (C + c) ^ 2 * y ^ 2 = b ^ 2 * (1 + c) ^ 2 := by rw [← mul_pow, e]; ring
    rw [this]
    have : b ^ 2 * (1 + c) ^ 2 ≤ C * (1 + c) ^ 2 := by gcongr
    linarith
  · by_contra bad
    have : (1 - y ^ 2) * ((C - c ^ 2) * (1 - C)) < 0 := mul_neg_of_neg_of_pos (by linarith [not_le.mp bad]) z
    linarith [sq_nonneg ((C + c) * y - b * (1 + c))]

/-- The same in the variables of `two_roots`, with `κ² = 4 c / (1 + c)²`. -/
theorem one_root {b c C κ u : ℝ} (c0 : 0 < c) (C0 : 0 < C) (bC : b ^ 2 < C) (hκ : κ ^ 2 * (1 + c) ^ 2 = 4 * c)
    (dec : ∀ d p : ℝ, ((1 + c) * (1 - 2 * u ^ 2) * d - c * p) ^ 2 - 2 * b * ((1 + c) * (1 - 2 * u ^ 2) * d - c * p) * d + C * d ^ 2 ≤
      d ^ 2 - 2 * b * d * p + C * p ^ 2) :
    u ^ 2 ≤ 1 ∧ u ^ 2 * u ^ 2 - (1 - κ ^ 2 + 2 * κ * (κ * (1 - b * (1 + c) / (C + c)) / 2)) * u ^ 2 +
      (κ * (1 - b * (1 + c) / (C + c)) / 2) ^ 2 ≤ 0 := by
  obtain ⟨a, y1⟩ := one_curv c0 C0 bC dec
  have u0 := sq_nonneg u
  have u1 : u ^ 2 ≤ 1 := by nlinarith
  refine ⟨u1, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X, X = u ^ 2 := ⟨_, rfl⟩
  rw [← hX] at a u0 u1 ⊢
  obtain ⟨P, hP⟩ : ∃ P, P = C + c := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = b * (1 + c) := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; linarith
  rw [← hP, ← hQ] at a ⊢
  have X0 : 0 ≤ X * (1 - X) := mul_nonneg u0 (by linarith)
  have a2 : (P - Q) ^ 2 + 4 * P * Q * X ≤ 4 * (C * (1 + c) ^ 2) * (X * (1 - X)) := by nlinarith
  have a3 : κ ^ 2 * (4 * (C * (1 + c) ^ 2)) ≤ 4 * P ^ 2 := by
    have : κ ^ 2 * (4 * (C * (1 + c) ^ 2)) = 4 * C * (κ ^ 2 * (1 + c) ^ 2) := by ring
    rw [this, hκ, hP]; nlinarith [sq_nonneg (C - c)]
  have a4 : κ ^ 2 * ((P - Q) ^ 2 + 4 * P * Q * X) ≤ 4 * P ^ 2 * (X * (1 - X)) := by
    calc _ ≤ κ ^ 2 * (4 * (C * (1 + c) ^ 2) * (X * (1 - X))) := by gcongr
      _ = κ ^ 2 * (4 * (C * (1 + c) ^ 2)) * (X * (1 - X)) := by ring
      _ ≤ _ := by gcongr
  have e : X * X - (1 - κ ^ 2 + 2 * κ * (κ * (1 - Q / P) / 2)) * X + (κ * (1 - Q / P) / 2) ^ 2 =
      (κ ^ 2 * ((P - Q) ^ 2 + 4 * P * Q * X) - 4 * P ^ 2 * (X * (1 - X))) / (4 * P ^ 2) := by field_simp; ring
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- **Below the range no quadratic form works.** `d` is the difference of the midpoints and `f` the difference of the velocities. -/
theorem sharp {γ h m M P Q R : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m * cosh (γ * h / 2) ^ 2 ≤ M)
    (pos : ∀ d f : ℝ, d ≠ 0 ∨ f ≠ 0 → 0 < P * d ^ 2 + 2 * Q * d * f + R * f ^ 2)
    (dec : ∀ l ∈ ({m, M} : Set ℝ), ∀ d f : ℝ,
      P * (d + h * (1 + exp (-γ * h)) / 2 * (f - h * l * d)) ^ 2 +
          2 * Q * (d + h * (1 + exp (-γ * h)) / 2 * (f - h * l * d)) * (exp (-γ * h) * (f - h * l * d)) +
          R * (exp (-γ * h) * (f - h * l * d)) ^ 2 ≤ P * d ^ 2 + 2 * Q * d * f + R * f ^ 2) : 0 ≤ gap γ h m M := by
  obtain ⟨x, hx⟩ : ∃ x, x = γ * h / 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = exp (-γ * h) := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ exp_pos _
  have ec : c = exp (-x) ^ 2 := by rw [hc, ← exp_nat_mul, hx]; congr 1; push_cast; ring
  have ch0 := cosh_pos x
  have ch1 := one_le_cosh x
  rw [← hx] at mM
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) mM
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / cosh x := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ1 : κ ≤ 1 := by rw [hκ, div_le_one ch0]; exact ch1
  have kc : κ ^ 2 * (1 + c) ^ 2 = 4 * c := by
    rw [hκ, cosh_q, ec]; have := exp_pos (-x); field_simp; ring
  rw [← hc] at dec
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = h * (1 + c) / 2 := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  rw [← hθ] at dec
  -- the form in the midpoint and the previous midpoint
  obtain ⟨t, ht⟩ : ∃ t, t = c / θ := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  obtain ⟨a, ha⟩ : ∃ a, a = P + 2 * Q * t + R * t ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Q * t + R * t ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = R * t ^ 2 := ⟨_, rfl⟩
  have ex : ∀ d p : ℝ, P * d ^ 2 + 2 * Q * d * (t * (d - p)) + R * (t * (d - p)) ^ 2 = a * d ^ 2 - 2 * b * d * p + C * p ^ 2 := fun d p => by
    rw [ha, hb, hC]; ring
  have a0 : 0 < a := by have := pos 1 t (.inl one_ne_zero); rw [ha]; linarith
  have C0 : 0 < C := by have := pos 0 (-t) (.inr (by linarith)); rw [hC]; linarith
  have bC : b ^ 2 < a * C := by
    have p1 : 0 < C * (a * C - b ^ 2) := by
      have := pos C (t * (C - b)) (.inl C0.ne')
      rw [ex] at this
      nlinarith
    have := pos_of_mul_pos_right p1 C0.le
    linarith
  have st : ∀ l ∈ ({m, M} : Set ℝ), ∀ d p : ℝ, ((1 + c) * (1 - 2 * (h * √l / 2) ^ 2) * d - c * p) ^ 2 -
      2 * (b / a) * ((1 + c) * (1 - 2 * (h * √l / 2) ^ 2) * d - c * p) * d + C / a * d ^ 2 ≤ d ^ 2 - 2 * (b / a) * d * p + C / a * p ^ 2 := by
    intro l hl d p
    have l0 : 0 ≤ l := by
      rcases hl with r | r
      · rw [r]; exact m0.le
      · rw [Set.mem_singleton_iff.mp r]; exact M0.le
    have k := dec l hl d (t * (d - p))
    obtain ⟨d', hd⟩ : ∃ d', d' = (1 + c) * (1 - 2 * (h * √l / 2) ^ 2) * d - c * p := ⟨_, rfl⟩
    have e1 : d + θ * (t * (d - p) - h * l * d) = d' := by
      have : (h * √l / 2) ^ 2 = h ^ 2 * l / 4 := by rw [div_pow, mul_pow, sq_sqrt l0]; ring
      rw [hd, this, ht, hθ]; field_simp; ring
    have e2 : c * (t * (d - p) - h * l * d) = t * (d' - d) := by
      rw [← e1, ht]; field_simp; ring
    rw [e1, e2, ex, ex] at k
    rw [← hd]
    have k2 : (a * d' ^ 2 - 2 * b * d' * d + C * d ^ 2) / a ≤ (a * d ^ 2 - 2 * b * d * p + C * p ^ 2) / a := by gcongr
    have e3 : (a * d' ^ 2 - 2 * b * d' * d + C * d ^ 2) / a = d' ^ 2 - 2 * (b / a) * d' * d + C / a * d ^ 2 := by field_simp
    have e4 : (a * d ^ 2 - 2 * b * d * p + C * p ^ 2) / a = d ^ 2 - 2 * (b / a) * d * p + C / a * p ^ 2 := by field_simp
    rwa [e3, e4] at k2
  have bC' : (b / a) ^ 2 < C / a := by
    rw [div_pow, div_lt_div_iff₀ (by positivity) a0]
    nlinarith
  obtain ⟨x1, hx1⟩ := one_root c0 (by positivity) bC' kc (st m (.inl rfl))
  obtain ⟨y1, hy1⟩ := one_root c0 (by positivity) bC' kc (st M (.inr rfl))
  have sm : 0 < √m := sqrt_pos.mpr m0
  have sM : 0 < √M := sqrt_pos.mpr M0
  have xy : h * √m / 2 ≤ κ * (h * √M / 2) := by
    have : √m * cosh x ≤ √M := by
      refine le_of_sq_le_sq ?_ sM.le
      rw [mul_pow, sq_sqrt m0.le, sq_sqrt M0.le]; exact mM
    have : √m ≤ κ * √M := by rw [hκ, one_div_mul_eq_div, le_div_iff₀ ch0]; exact this
    calc _ = h / 2 * √m := by ring
      _ ≤ h / 2 * (κ * √M) := by gcongr
      _ = _ := by ring
  have fin := two_roots κ0.le κ1 (x := h * √m / 2) (y := h * √M / 2) (by positivity) (by positivity)
    (by nlinarith [show 0 < h * √m / 2 by positivity]) (by nlinarith [show 0 < h * √M / 2 by positivity]) xy hx1 hy1
  have e5 : tanh x ^ 2 = 1 - κ ^ 2 := by
    rw [hκ, tanh_eq_sinh_div_cosh, div_pow, div_pow]
    have := cosh_sq x
    field_simp; linarith
  have e6 : gap γ h m M = 4 * (1 - κ ^ 2 - ((h * √m / 2) ^ 2 + (h * √M / 2) ^ 2 - 2 * κ * (h * √m / 2 * (h * √M / 2)))) := by
    have h1 := sq_sqrt m0.le
    have h2 := sq_sqrt M0.le
    rw [gap, ← hx, e5, sqrt_mul m0.le, hκ]
    have : (h * √m / 2) ^ 2 + (h * √M / 2) ^ 2 = h ^ 2 * (m + M) / 4 := by
      rw [div_pow, div_pow, mul_pow, mul_pow, h1, h2]; ring
    rw [this]; ring
  rw [e6]; linarith

/-- **The gap is at most its value for small steps.** So `γ ≥ √M - √m` is necessary for a positive gap at any step. -/
theorem gap_up {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M) : gap γ h m M ≤ (γ ^ 2 - (√M - √m) ^ 2) * h ^ 2 := by
  have M0 : 0 < M := m0.trans_le mM
  obtain ⟨g, hg⟩ : ∃ g, g = √(m * M) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  have δ : (√M - √m) ^ 2 = m + M - 2 * g := by
    rw [hg, sqrt_mul m0.le]
    linear_combination sq_sqrt m0.le + sq_sqrt M0.le
  obtain ⟨x, hx⟩ : ∃ x, x = γ * h / 2 := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have t0 : 0 ≤ tanh x := by rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.mpr x0.le) (cosh_pos x).le
  have t1 : tanh x ≤ x := by
    have th := RateSharp.tanh_bound (x := x) x0.le
    rw [tanh_q, div_le_iff₀ (by positivity)]; exact th
  have t2 : tanh x ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ t0 t1 2
  have k : 2 * g / cosh x ≤ 2 * g := div_le_self (by positivity) (one_le_cosh x)
  have k2 : 2 * g / cosh x * h ^ 2 ≤ 2 * g * h ^ 2 := by gcongr
  have e : γ ^ 2 * h ^ 2 = 4 * x ^ 2 := by rw [hx]; ring
  have e3 : (γ ^ 2 - (m + M - 2 * g)) * h ^ 2 = 4 * x ^ 2 - (m + M - 2 * g) * h ^ 2 := by rw [← e]; ring
  have e2 : (m + M - 2 * g / cosh x) * h ^ 2 = (m + M) * h ^ 2 - 2 * g / cosh x * h ^ 2 := by ring
  rw [δ, gap, ← hx, ← hg, e3, e2]; linarith

/-- The two bounds for the rate. -/
theorem rat_le {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M) (G0 : 0 < gap γ h m M) :
    0 < rat γ h m M ∧ rat γ h m M ≤ γ * h / 6 := by
  obtain ⟨a, b, -⟩ := cir_rate γ0 h0 m0 mM G0
  have x0 : 0 ≤ γ * h / 2 := by positivity
  have t1 : tanh (γ * h / 2) ≤ γ * h / 2 := by
    have th := RateSharp.tanh_bound (x := γ * h / 2) x0
    rw [tanh_q, div_le_iff₀ (by positivity)]; exact th
  exact ⟨a, by linarith⟩

end RTS.ExplSharp
