import RTS.LargeData.AllTimes.LongLangevinDrift
/-!
# The drift of the Lyapunov function for a large friction (paper: `thm:long-langevin`)

`LngDrift.drift_le` needs a friction of the order `M^{3/2}/m`, because its coefficient `β = (M + m)/2 + ε γ` only uses the Lipschitz constant of
`s + (M + m)/2`. Here `β = √(m M) + ε γ`. With `g = s(x') - s(x)`, `X = x - x'` and `G = X·g` the target satisfies

  `|g - √(m M) X|² ≤ (√M - √m)² G`  and  `G ≥ m |X|²`  (`cocoercive`),

and the damping is `ε G`. The coefficients are `ε = γ/10` and `η = √m γ/10`, and the friction `γ ≥ 2 M/√m` is enough (`drift_le`).

* `form_num`: the three mixed terms of second order are smaller than the damping.
* `drift_num`: the drift in terms of the lengths `a = |Z|`, `c = |u·X|`, `x = |X|` and `y = √G`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.LngHigh
open Sampler AnisoKick GelKick LngForm LngDrift

section num

/-- **The mixed terms of second order are smaller than the damping.** Here `p = √m` and `q = √M`. -/
theorem form_num {p q γ r : ℝ} (p0 : 0 < p) (pq : p ≤ q) (hγ : 2 * q ^ 2 ≤ γ * p) (r0 : 0 ≤ r) (r2 : r ^ 2 = 2) (a y c : ℝ) :
    (q - p) * a * y + γ / 10 * (q - p + r * q) * y * c + γ / 10 * (r * q) * a * c ≤
      868 / 1000 * γ * a ^ 2 + 967 / 10000 * γ * y ^ 2 + 97 / 1000 * (γ * (p * (γ - q))) * c ^ 2 := by
  have q0 : 0 < q := by linarith
  have g0 : 0 < γ := pos_of_mul_pos_left (by nlinarith [sq_pos_of_pos q0]) p0.le
  have k0 : 2 * q ^ 2 - p * q ≤ p * (γ - q) := by linarith
  have k1 : q ^ 2 ≤ p * (γ - q) := by nlinarith
  have k2 : 0 < p * (γ - q) := lt_of_lt_of_le (by positivity) k1
  have r3 : r ≤ 1415 / 1000 := by nlinarith
  have y1 := young2 (k := q - p) (p := 403 / 1000 * γ) (q := 985 / 100000 * γ) (by positivity) (by positivity) (by
    -- `p (q - p) ≤ q²/4 ≤ γ p/8`
    have h : 8 * (q - p) ≤ γ := le_of_mul_le_mul_right (by nlinarith [sq_nonneg (q - 2 * p)]) p0
    nlinarith [mul_self_nonneg (q - p), mul_le_mul h h (by linarith) g0.le]) a y
  have y2 := young2 (k := γ / 10 * (r * q)) (p := 4644 / 10000 * γ) (q := 1115 / 100000 * (γ * (p * (γ - q)))) (by positivity) (by positivity) (by
    have e : (γ / 10 * (r * q)) ^ 2 = γ ^ 2 / 50 * q ^ 2 := by rw [mul_pow, mul_pow, r2]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left k1 (sq_nonneg γ)
    have z : 0 ≤ γ ^ 2 * (p * (γ - q)) := by positivity
    linarith) a c
  have y3 := young2 (k := γ / 10 * (q - p + r * q)) (p := 868 / 10000 * γ) (q := 852 / 10000 * (γ * (p * (γ - q)))) (by positivity) (by positivity) (by
    have h : (q - p + r * q) ^ 2 ≤ 2958 / 1000 * (p * (γ - q)) := by
      have e : (q - p + r * q) ^ 2 = (3 + 2 * r) * q ^ 2 - 2 * (1 + r) * (p * q) + p ^ 2 := by
        have : (q - p + r * q) ^ 2 = (1 + 2 * r + r ^ 2) * q ^ 2 - 2 * (1 + r) * (p * q) + p ^ 2 := by ring
        rw [this, r2]; ring
      rw [e]
      have z1 : 0 ≤ p * q := by positivity
      have z2 : p ^ 2 ≤ p * q := by nlinarith
      have z3 := mul_le_mul_of_nonneg_right r3 (sq_nonneg q)
      have z4 := mul_nonneg r0 z1
      have r4 : 1 ≤ r := by nlinarith
      have z5 := mul_le_mul_of_nonneg_right r4 z1
      linarith
    calc (γ / 10 * (q - p + r * q)) ^ 2 = γ ^ 2 / 100 * (q - p + r * q) ^ 2 := by ring
      _ ≤ γ ^ 2 / 100 * (2958 / 1000 * (p * (γ - q))) := by gcongr
      _ ≤ _ := by
        have z : 0 ≤ γ ^ 2 * (p * (γ - q)) := by positivity
        linarith) y c
  have z1 : 0 ≤ γ * (p * (γ - q)) * c ^ 2 := by positivity
  have z2 : 0 ≤ γ * a ^ 2 := by positivity
  have z3 : 0 ≤ γ * y ^ 2 := by positivity
  linarith

/-- The bound for the drift from the bounds for its terms. -/
theorem drift_num {p q γ ε η K B e a b c x d y Δ N Dr zg zr xr pg uu ss w₁ w₂ w₃ : ℝ} (p0 : 0 < p) (pq : p ≤ q) (hγ : 2 * q ^ 2 ≤ γ * p)
    (hε : ε = γ / 10) (hη : η = p * γ / 10) (hK : K = √2 * q) (hΔ : Δ = (q ^ 2 - p ^ 2) / 2) (hN : N = (q ^ 2 + p ^ 2) / 2)
    (hB : B = 1 + q ^ 2 + K + 2 * ε + η) (e0 : 0 ≤ e) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (d0 : 0 ≤ d) (bx : b ≤ x) (cx : c ≤ x)
    (xy : p * x ≤ y)
    (hD : Dr = -((γ - ε) * a ^ 2) + zg + zr + uu + ε * (-(y ^ 2) + xr + pg + p * q * c ^ 2 + w₁ + w₂) + η * ss - η * γ * c ^ 2 + η * w₃)
    (h1 : zg ≤ a * ((q - p) * y)) (h2 : zr ≤ a * d) (h3 : xr ≤ x * d) (h4 : pg ≤ c * ((q - p) * y)) (h5 : w₁ ≤ c * (a * (K + e) + e)) (h6 : w₂ ≤ c * d)
    (h7 : ss ≤ c * (b * ((K + e) + q ^ 2 * x + d))) (h8 : uu ≤ (a * (K + e) + e + N * c + (Δ * x + d)) * ((a ^ 2 + e) / 2))
    (h9 : w₃ ≤ c * ((a ^ 2 + e) / 2)) :
    Dr ≤ -(32 / 1000 * γ * a ^ 2) - 33 / 10000 * γ * y ^ 2 +
      (a * d + (a * (B + e) + e + B * c + B * x + d) * ((a ^ 2 + e) / 2) + B * x * d + B * c * (a * e + e) + B * c * x * (e + B * x + d) +
        B * c * ((a ^ 2 + e) / 2)) := by
  have q0 : 0 < q := by linarith
  have x0 : 0 ≤ x := c0.trans cx
  have g0 : 0 < γ := pos_of_mul_pos_left (by nlinarith [sq_pos_of_pos q0]) p0.le
  have ε0 : 0 < ε := by rw [hε]; positivity
  have η0 : 0 < η := by rw [hη]; positivity
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have F := form_num p0 pq hγ (sqrt_nonneg 2) (sq_sqrt zero_le_two) a y c
  have pq2 : p ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ p0.le pq 2
  have B0 : 0 ≤ B := by rw [hB]; positivity
  -- the terms of second order
  have s1 : ε * K * a * c = γ / 10 * (√2 * q) * a * c := by rw [hε, hK]
  have s2 : η * (c * (b * K)) ≤ γ / 10 * (√2 * q) * y * c := by
    have : p * b ≤ y := (mul_le_mul_of_nonneg_left bx p0.le).trans xy
    calc η * (c * (b * K)) = γ / 10 * (√2 * q) * c * (p * b) := by rw [hη, hK]; ring
      _ ≤ γ / 10 * (√2 * q) * c * y := by gcongr
      _ = _ := by ring
  have s3 : η * γ * c ^ 2 - ε * (p * q * c ^ 2) = 1 / 10 * (γ * (p * (γ - q))) * c ^ 2 := by rw [hη, hε]; ring
  have s4 : 0 ≤ γ * (p * (γ - q)) * c ^ 2 := by
    have : 0 ≤ p * (γ - q) := by nlinarith
    positivity
  have s5 : (γ - ε) * a ^ 2 = 9 / 10 * γ * a ^ 2 := by rw [hε]; ring
  have s6 : ε * y ^ 2 = 1 / 10 * γ * y ^ 2 := by rw [hε]; ring
  -- the terms of higher order
  have r1 : (a * (K + e) + e + N * c + (Δ * x + d)) * ((a ^ 2 + e) / 2) ≤ (a * (B + e) + e + B * c + B * x + d) * ((a ^ 2 + e) / 2) := by
    have k1 : K ≤ B := by rw [hB]; linarith [sq_nonneg q]
    have k2 : N ≤ B := by rw [hB, hN]; linarith
    have k3 : Δ ≤ B := by rw [hB, hΔ]; linarith [sq_nonneg p, sq_nonneg q]
    have := add_le_add (add_le_add (mul_le_mul_of_nonneg_left k1 a0) (mul_le_mul_of_nonneg_right k2 c0)) (mul_le_mul_of_nonneg_right k3 x0)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have eB : 2 * ε ≤ B := by rw [hB]; linarith [sq_nonneg q]
  have nB : η ≤ B := by rw [hB]; linarith [sq_nonneg q]
  have MB : q ^ 2 ≤ B := by rw [hB]; linarith
  have t1 : ε * (x * d) + ε * (c * d) ≤ B * x * d := by
    have u1 : ε * (c * d) ≤ ε * (x * d) := by gcongr
    have u2 := mul_le_mul_of_nonneg_right eB (mul_nonneg x0 d0)
    linarith
  have t2 : ε * (c * (a * e + e)) ≤ B * c * (a * e + e) := by
    rw [mul_assoc B]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have t3 : η * (c * (b * (e + q ^ 2 * x + d))) ≤ B * c * x * (e + B * x + d) := by
    calc _ ≤ B * (c * (x * (e + B * x + d))) := by gcongr
      _ = _ := by ring
  have t4 : η * (c * ((a ^ 2 + e) / 2)) ≤ B * c * ((a ^ 2 + e) / 2) := by
    rw [mul_assoc B]; exact mul_le_mul_of_nonneg_right nB (by positivity)
  have v3 := mul_le_mul_of_nonneg_left h3 ε0.le
  have v4 := mul_le_mul_of_nonneg_left h4 ε0.le
  have v5 := mul_le_mul_of_nonneg_left h5 ε0.le
  have v6 := mul_le_mul_of_nonneg_left h6 ε0.le
  have v7 := mul_le_mul_of_nonneg_left h7 η0.le
  have v9 := mul_le_mul_of_nonneg_left h9 η0.le
  have w5 : ε * (c * (a * (K + e) + e)) = ε * K * a * c + ε * (c * (a * e + e)) := by ring
  have w7 : η * (c * (b * ((K + e) + q ^ 2 * x + d))) = η * (c * (b * K)) + η * (c * (b * (e + q ^ 2 * x + d))) := by ring
  have w4 : ε * (c * ((q - p) * y)) = γ / 10 * (q - p) * y * c := by rw [hε]; ring
  have w8 := h8.trans r1
  have eq : Dr = -((γ - ε) * a ^ 2) + zg + zr + uu - ε * y ^ 2 + ε * xr + ε * pg + ε * (p * q * c ^ 2) + ε * w₁ + ε * w₂ + η * ss - η * γ * c ^ 2 +
      η * w₃ := by rw [hD]; ring
  have f : γ / 10 * (q - p + √2 * q) * y * c = γ / 10 * (q - p) * y * c + γ / 10 * (√2 * q) * y * c := by ring
  have f1 : a * ((q - p) * y) = (q - p) * a * y := by ring
  rw [f] at F
  rw [f1] at h1
  rw [w4] at v4
  rw [w5, s1] at v5
  rw [w7] at v7
  rw [eq, s5, s6]
  generalize (a * (B + e) + e + B * c + B * x + d) * ((a ^ 2 + e) / 2) = Q1 at *
  linarith

end num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector of length at most `r + d` is the sum of a vector of length at most `r` and one of length at most `d`. -/
theorem split_norm {r d : ℝ} (r0 : 0 ≤ r) (d0 : 0 ≤ d) {Y : E} (h : ‖Y‖ ≤ r + d) : ∃ Y₀ R : E, Y = Y₀ + R ∧ ‖Y₀‖ ≤ r ∧ ‖R‖ ≤ d := by
  rcases eq_or_lt_of_le (add_nonneg r0 d0) with s | s
  · have : Y = 0 := norm_le_zero_iff.mp (h.trans_eq s.symm)
    exact ⟨0, 0, by rw [this, add_zero], by simpa using r0, by simpa using d0⟩
  · refine ⟨(r / (r + d)) • Y, (d / (r + d)) • Y, by rw [← add_smul, ← add_div, div_self s.ne', one_smul], ?_, ?_⟩ <;>
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ s]
      gcongr

/-- **The two inequalities for the scores.** `g` is the difference of the scores with the sign reversed, `m = p²` and `M = q²`. -/
theorem cocoercive {p q : ℝ} (X : E) {g : E} (h : ‖((q ^ 2 + p ^ 2) / 2) • X - g‖ ≤ (q ^ 2 - p ^ 2) / 2 * ‖X‖) :
    ‖g - (p * q) • X‖ ^ 2 ≤ (q - p) ^ 2 * ⟪X, g⟫ ∧ p ^ 2 * ‖X‖ ^ 2 ≤ ⟪X, g⟫ := by
  have s := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left, mul_pow] at s
  constructor
  · rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_comm X g]
    linarith
  · have a := (real_inner_le_norm X (((q ^ 2 + p ^ 2) / 2) • X - g)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg X))
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at a
    linarith

/-- The drift for a distance `n ≤ 1`. -/
theorem drift_small {p q γ ε η B c n h e : ℝ} (p0 : 0 < p) (pq : p ≤ q) (hγ : 2 * q ^ 2 ≤ γ * p) (hε : ε = γ / 10) (hη : η = p * γ / 10)
    (hB : B = 1 + q ^ 2 + √(2 * q ^ 2) + 2 * ε + η) (hc : c = min (32 / 1000 * γ) (33 / 10000 * γ * p ^ 2)) {X Z u S T : E}
    (hn : n = √(‖X‖ ^ 2 + ‖Z‖ ^ 2)) (n1 : n ≤ 1) (hu : ‖u‖ = 1) (h0 : 0 ≤ h) (he : h ≤ e) (l1 : |⟪u - Z, T⟫| ≤ e) (l2 : |1 - ‖u - Z‖ ^ 2| ≤ e)
    (l3 : ‖T‖ ≤ √(2 * q ^ 2) + e) (hS : ‖S - T + ((q ^ 2 + p ^ 2) / 2) • X‖ ≤ (q ^ 2 - p ^ 2) / 2 * ‖X‖ + q ^ 2 * h / 2) :
    drift (p * q + ε * γ) ε η γ X Z u S T ≤ -(c * n ^ 2) + 11 * B ^ 2 * (n ^ 3 + n * e + e ^ 2) := by
  have q0 : 0 < q := by linarith
  have g0 : 0 < γ := pos_of_mul_pos_left (by nlinarith [sq_pos_of_pos q0]) p0.le
  have pq2 : p ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ p0.le pq 2
  have p2 : 0 < p ^ 2 := by positivity
  have e0 : 0 ≤ e := h0.trans he
  have n0 : 0 ≤ n := by rw [hn]; exact sqrt_nonneg _
  have n2 : n ^ 2 = ‖X‖ ^ 2 + ‖Z‖ ^ 2 := by rw [hn]; exact sq_sqrt (by positivity)
  have zn : ‖Z‖ ≤ n := by rw [hn]; exact le_sqrt_of_sq_le (by linarith [sq_nonneg ‖X‖])
  have xn : ‖X‖ ≤ n := by rw [hn]; exact le_sqrt_of_sq_le (by linarith [sq_nonneg ‖Z‖])
  have ux : |⟪u, X⟫| ≤ ‖X‖ := by simpa [hu] using abs_real_inner_le_norm u X
  have px : ‖proj u X‖ ≤ ‖X‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_proj_sq hu X]; linarith [sq_nonneg ⟪u, X⟫]
  -- the difference of the scores without the error of the midpoint
  obtain ⟨Y₀, R, hY, y1, rd⟩ := split_norm (by have := norm_nonneg X; nlinarith) (by positivity : 0 ≤ q ^ 2 * h / 2) hS
  obtain ⟨g, hg⟩ : ∃ g, g = ((q ^ 2 + p ^ 2) / 2) • X - Y₀ := ⟨_, rfl⟩
  have eS : S = T - g + R := by
    have : S = (S - T + ((q ^ 2 + p ^ 2) / 2) • X) + T - ((q ^ 2 + p ^ 2) / 2) • X := by abel
    rw [this, hY, hg]; abel
  obtain ⟨f1, f2⟩ := cocoercive (p := p) (q := q) X (g := g) (by rw [hg, sub_sub_cancel]; exact y1)
  have G0 : 0 ≤ ⟪X, g⟫ := le_trans (by positivity) f2
  have y2 : √⟪X, g⟫ ^ 2 = ⟪X, g⟫ := sq_sqrt G0
  have xy : p * ‖X‖ ≤ √⟪X, g⟫ := le_sqrt_of_sq_le (by rw [mul_pow]; exact f2)
  have gy : ‖g - (p * q) • X‖ ≤ (q - p) * √⟪X, g⟫ :=
    le_of_sq_le_sq (by rw [mul_pow, y2]; exact f1) (mul_nonneg (by linarith) (sqrt_nonneg _))
  have K0 : √(2 * q ^ 2) = √2 * q := by rw [sqrt_mul zero_le_two, sqrt_sq q0.le]
  have i3 : |⟪Z, T⟫| ≤ ‖Z‖ * (√(2 * q ^ 2) + e) := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left l3 (norm_nonneg _))
  have i4 := uz_le hu l2
  have i5 := s_le p2 pq2 l3 hS
  have i7 := us_le p2 pq2 hu l1 l3 hS
  have A := drift_num (Dr := drift (p * q + ε * γ) ε η γ X Z u S T) (K := √(2 * q ^ 2)) (B := B) (e := e) (a := ‖Z‖) (b := ‖proj u X‖) (c := |⟪u, X⟫|)
    (x := ‖X‖) (d := q ^ 2 * h / 2) (y := √⟪X, g⟫) (zg := -⟪Z, g - (p * q) • X⟫) (zr := ⟪Z, R⟫) (xr := ⟪X, R⟫) (pg := ⟪u, X⟫ * ⟪u, g - (p * q) • X⟫)
    (uu := -(⟪u, S⟫ * ⟪u, Z⟫)) (ss := ⟪u, X⟫ * ⟪proj u X, S⟫) (w₁ := -(⟪u, X⟫ * (⟪Z, T⟫ + ⟪u - Z, T⟫))) (w₂ := -(⟪u, X⟫ * ⟪u, R⟫))
    (w₃ := ⟪u, X⟫ * ⟪u, Z⟫) p0 pq hγ hε hη K0 rfl rfl hB e0 (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) (by positivity) px ux xy
    (by
      have j : ∀ v : E, ⟪v, S⟫ = ⟪v, T⟫ - ⟪v, g⟫ + ⟪v, R⟫ := fun v => by rw [eS, inner_add_right, inner_sub_right]
      rw [drift, difV, dirV, proj, y2, sq_abs]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, j]
      rw [real_inner_comm X Z, real_inner_comm X u, real_inner_comm Z u]
      ring)
    ((neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left gy (norm_nonneg _))))
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left rd (norm_nonneg _)))
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left rd (norm_nonneg _)))
    ((le_abs_self _).trans (by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
      rw [hu, one_mul]; exact gy))
    ((neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add i3 l1)) (abs_nonneg _)))
    ((neg_le_abs _).trans (by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
      rw [hu, one_mul]; exact rd))
    ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left i5 (norm_nonneg _))) (abs_nonneg _)))
    ((neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul i7 i4 (abs_nonneg _) ((abs_nonneg _).trans i7)))
    ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left i4 (abs_nonneg _)))
  have ε0 : 0 < ε := by rw [hε]; positivity
  have η0 : 0 < η := by rw [hη]; positivity
  have B1 : 1 ≤ B := by rw [hB]; linarith [sqrt_nonneg (2 * q ^ 2), sq_nonneg q]
  have dn : q ^ 2 * h / 2 ≤ B * e := by
    have MB : q ^ 2 ≤ B := by rw [hB]; linarith [sqrt_nonneg (2 * q ^ 2)]
    have := mul_le_mul MB he h0 (by linarith)
    linarith [mul_nonneg (sq_nonneg q) h0]
  have O := rest_num (B := B) (n := n) (e := e) (a := ‖Z‖) (b := ‖X‖) (c := |⟪u, X⟫|) (x := ‖X‖) (d := q ^ 2 * h / 2) B1 n0 n1 e0
    (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) (norm_nonneg _) (by positivity) zn xn (ux.trans xn) xn dn
  have mn : c * n ^ 2 ≤ 32 / 1000 * γ * ‖Z‖ ^ 2 + 33 / 10000 * γ * √⟪X, g⟫ ^ 2 := by
    have q1 := mul_le_mul_of_nonneg_right (hc.trans_le (min_le_left _ _)) (sq_nonneg ‖Z‖)
    have q2 := mul_le_mul_of_nonneg_right (hc.trans_le (min_le_right _ _)) (sq_nonneg ‖X‖)
    have q3 := mul_le_mul_of_nonneg_left f2 (by positivity : 0 ≤ 33 / 10000 * γ)
    rw [n2, y2, mul_add]; linarith
  linarith

/-- **Close to the reference chain the Lyapunov function decreases** if the friction is at least `2 M/√m`. The coefficients are `β = √(m M) + γ²/10`,
`ε = γ/10` and `η = √m γ/10`. The hypotheses for the vectors are those of `LngDrift.drift_le`. -/
theorem drift_le.{u} {m M γ : ℝ} (m0 : 0 < m) (mM : m ≤ M) (hγ : 2 * M / √m ≤ γ) :
    ∃ c C₀ δ : ℝ, 0 < c ∧ 0 ≤ C₀ ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X Z u S T : E) (h e : ℝ),
      ‖u‖ = 1 → 0 ≤ h → h ≤ e → |⟪u - Z, T⟫| ≤ e → |1 - ‖u - Z‖ ^ 2| ≤ e → ‖T‖ ≤ √(2 * M) + e →
      ‖S - T + ((M + m) / 2) • X‖ ≤ (M - m) / 2 * ‖X‖ + M * h / 2 → phi (√m * √M + γ / 10 * γ) (γ / 10) (√m * γ / 10) X Z ⟪u, X⟫ ≤ δ →
      ‖X‖ ^ 2 + ‖Z‖ ^ 2 ≤ 1 ∧ drift (√m * √M + γ / 10 * γ) (γ / 10) (√m * γ / 10) γ X Z u S T ≤
        -(c * phi (√m * √M + γ / 10 * γ) (γ / 10) (√m * γ / 10) X Z ⟪u, X⟫) + C₀ * e ^ 2 := by
  have M0 : 0 < M := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = √m := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = √M := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; exact sqrt_pos.mpr m0
  have q0 : 0 < q := by rw [hq]; exact sqrt_pos.mpr M0
  have pq : p ≤ q := by rw [hp, hq]; exact sqrt_le_sqrt mM
  have em : m = p ^ 2 := by rw [hp, sq_sqrt m0.le]
  have eM : M = q ^ 2 := by rw [hq, sq_sqrt M0.le]
  rw [← hp, ← hq]
  rw [← hp, eM, div_le_iff₀ p0] at hγ
  rw [em, eM]
  have g0 : 0 < γ := pos_of_mul_pos_left (by nlinarith [sq_pos_of_pos q0]) p0.le
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + q ^ 2 + √(2 * q ^ 2) + 2 * (γ / 10) + p * γ / 10 := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by
    have : 0 ≤ p * γ / 10 := by positivity
    rw [hB]; linarith [sqrt_nonneg (2 * q ^ 2), sq_nonneg q]
  have b0 : 0 < p * q := by positivity
  exact of_small (by positivity) (by nlinarith) (by positivity) (lt_min (by positivity) (by positivity)) B1
    fun E _ _ X Z u S T h e n hn n1 hu h0 he l1 l2 l3 hS => drift_small p0 pq hγ rfl rfl hB rfl hn n1 hu h0 he l1 l2 l3 hS

/-- **Enough friction gives a Lyapunov function that decreases** close to the reference chain. The coefficients depend on which of the two numbers in
`thr m M` is smaller. The last condition for `ε` is the one under which two copies of the reference chain come together. -/
theorem exists_drift.{u} {m M γ : ℝ} (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ) (hγ : LngDefs.thr m M ≤ γ) :
    ∃ β ε η c C₀ δ : ℝ, 0 < β ∧ ε ^ 2 ≤ β / 2 ∧ 0 < ε ∧ ε ≤ γ / 10 ∧ 0 < η ∧ (M - m) ^ 2 ≤ 8 * ((γ - ε) * (ε * m)) ∧ 0 < c ∧ 0 ≤ C₀ ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X Z u S T : E) (h e : ℝ),
        ‖u‖ = 1 → 0 ≤ h → h ≤ e → |⟪u - Z, T⟫| ≤ e → |1 - ‖u - Z‖ ^ 2| ≤ e → ‖T‖ ≤ √(2 * M) + e →
        ‖S - T + ((M + m) / 2) • X‖ ≤ (M - m) / 2 * ‖X‖ + M * h / 2 → phi β ε η X Z ⟪u, X⟫ ≤ δ →
        ‖X‖ ^ 2 + ‖Z‖ ^ 2 ≤ 1 ∧ drift β ε η γ X Z u S T ≤ -(c * phi β ε η X Z ⟪u, X⟫) + C₀ * e ^ 2 := by
  have M0 : 0 < M := by linarith
  rcases min_le_iff.mp hγ with hγ | hγ
  · obtain ⟨ε, η, C⟩ := exists_coef m0 mM g0 hγ
    obtain ⟨c, C₀, δ, c0, C0, δ0, δ1, hd⟩ := LngDrift.drift_le.{u} C m0 mM g0
    have ε0 := C.ε0
    refine ⟨_, ε, η, c, C₀, δ, by positivity, by nlinarith [mul_le_mul_of_nonneg_left C.ε1 ε0.le], ε0, C.ε1, C.η0, ?_, c0, C0, δ0, δ1, hd⟩
    have t := C.t1
    have k0 : 0 ≤ ε * m := by positivity
    have k1 : 9 / 10 * γ * (ε * m) ≤ (γ - ε) * (ε * m) := mul_le_mul_of_nonneg_right (by linarith [C.ε1]) k0
    have k2 : 0 ≤ γ * (ε * m) := by positivity
    linarith
  · obtain ⟨c, C₀, δ, c0, C0, δ0, δ1, hd⟩ := drift_le.{u} m0 mM hγ
    refine ⟨_, _, _, c, C₀, δ, by positivity, ?_, by positivity, le_rfl, by positivity, ?_, c0, C0, δ0, δ1, hd⟩
    · have : 0 ≤ √m * √M := by positivity
      nlinarith [sq_nonneg γ]
    · have k : 4 * M ^ 2 ≤ γ ^ 2 * m := by
        rw [div_le_iff₀ (sqrt_pos.mpr m0)] at hγ
        have := pow_le_pow_left₀ (by positivity) hγ 2
        rw [mul_pow, mul_pow, sq_sqrt m0.le] at this
        linarith
      nlinarith

end RTS.LngHigh
