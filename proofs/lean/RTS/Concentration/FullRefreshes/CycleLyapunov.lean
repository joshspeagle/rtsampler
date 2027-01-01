import RTS.Concentration.FullRefreshes.CycleDrift

/-!
# The Lyapunov function over one refreshed cycle (paper: `ass:C`(ii) with full refreshes)

`cycle_drop`: for a cycle that starts at `(R, 0)` in a bounded region and has `ϑ₀ ≤ K h ≤ ϑ₁`, the refreshed endpoint satisfies
`𝓗(R_K, 0) ≤ 𝓗(R, 0) - c min(1, (R-1)²) + C h`.
-/

open Real

namespace RTS.CoordCycleLyap

open LyapunovStep LocalContraction Attraction CoordCycleLarge CoordCycleDrift

/-- `v = (R-1)² + Q²`. -/
def vv (z : ℝ × ℝ) : ℝ := (z.1 - 1) ^ 2 + z.2 ^ 2

theorem vv_nonneg (z : ℝ × ℝ) : 0 ≤ vv z := by unfold vv; positivity

theorem mn_eq (z : ℝ × ℝ) : mn z.1 z.2 = min 1 (vv z) := rfl

theorem F_eq (γn h : ℝ) (z : ℝ × ℝ) : F γn 0 h z =
    (z.1 + 2 * h * z.2 + h ^ 2 * (1 - KK γn h z.1 z.2), z.2 + h * (1 - KK γn h z.1 z.2)) := by
  simp only [F]; rw [F1_eq, F2_eq]; norm_num

theorem F_two (γn h : ℝ) (z : ℝ × ℝ) : F γn 0 h z = (F1 h (2 * γn * h) z.1 z.2, F2 h (2 * γn * h) 1 z.1 z.2) := by
  simp [F]

theorem alg {a b k h B C : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (B0 : 0 ≤ B) (C0 : 0 ≤ C) (hk : |k| ≤ B * (|a| + |b|) + C * h) :
    |(a + 2 * h * b + h ^ 2 * k) ^ 2 + (b + h * k) ^ 2 - (a ^ 2 + b ^ 2)| ≤
      (24 + 8 * B + 4 * C + 12 * B ^ 2 + 6 * C ^ 2) * h * (a ^ 2 + b ^ 2) +
      (24 + 8 * B + 4 * C + 12 * B ^ 2 + 6 * C ^ 2) * h ^ 2 := by
  obtain ⟨p, hp⟩ : ∃ p, p = |a| + |b| := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = |k| := ⟨_, rfl⟩
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  have p0 : 0 ≤ p := by rw [hp]; positivity
  have q0 : 0 ≤ q := by rw [hq]; positivity
  rw [← hp, ← hq] at hk
  have pa : |a| ≤ p := by linarith
  have pb : |b| ≤ p := by linarith
  have p2 : p ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    rw [hp, ← sq_abs a, ← sq_abs b]; nlinarith [sq_nonneg (|a| - |b|)]
  have hh : h ^ 2 ≤ h := by nlinarith
  have h4 : h ^ 4 ≤ h ^ 2 := by nlinarith [sq_nonneg h, mul_nonneg (sq_nonneg h) (sub_nonneg.mpr (hh.trans h1))]
  have t1 : |a * b| ≤ p ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul pa pb b0 p0
  have t2 : |a * k| ≤ p * q := by rw [abs_mul, ← hq]; exact mul_le_mul_of_nonneg_right pa q0
  have t4 : |b * k| ≤ p * q := by rw [abs_mul, ← hq]; exact mul_le_mul_of_nonneg_right pb q0
  have b2 : b ^ 2 ≤ p ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ b0 pb 2
  have k2 : k ^ 2 = q ^ 2 := by rw [hq, sq_abs]
  have t3 : (2 * h * b + h ^ 2 * k) ^ 2 ≤ 8 * h ^ 2 * p ^ 2 + 2 * h ^ 4 * q ^ 2 := by
    have e1 : (2 * h * b + h ^ 2 * k) ^ 2 ≤ 8 * h ^ 2 * b ^ 2 + 2 * h ^ 4 * k ^ 2 := by
      nlinarith [sq_nonneg (2 * h * b - h ^ 2 * k)]
    have e2 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 8 * h ^ 2)
    rw [k2] at e1; linarith
  have e : (a + 2 * h * b + h ^ 2 * k) ^ 2 + (b + h * k) ^ 2 - (a ^ 2 + b ^ 2) =
      4 * h * (a * b) + 2 * h ^ 2 * (a * k) + (2 * h * b + h ^ 2 * k) ^ 2 + 2 * h * (b * k) + h ^ 2 * k ^ 2 := by ring
  have pq : 0 ≤ p * q := by positivity
  have m1 : |(a + 2 * h * b + h ^ 2 * k) ^ 2 + (b + h * k) ^ 2 - (a ^ 2 + b ^ 2)| ≤
      12 * h * p ^ 2 + 4 * h * (p * q) + 3 * h ^ 2 * q ^ 2 := by
    rw [e, k2]
    have r1 := abs_le.mp t1
    have r2 := abs_le.mp t2
    have r4 := abs_le.mp t4
    have s0 := sq_nonneg (2 * h * b + h ^ 2 * k)
    have w1 := mul_le_mul_of_nonneg_right hh (sq_nonneg p)
    have w2 := mul_le_mul_of_nonneg_right hh pq
    have w3 := mul_le_mul_of_nonneg_right h4 (sq_nonneg q)
    have x1 := mul_le_mul_of_nonneg_left r1.2 h0.le
    have x1' := mul_le_mul_of_nonneg_left r1.1 h0.le
    have x2 := mul_le_mul_of_nonneg_left r2.2 (sq_nonneg h)
    have x2' := mul_le_mul_of_nonneg_left r2.1 (sq_nonneg h)
    have x4 := mul_le_mul_of_nonneg_left r4.2 h0.le
    have x4' := mul_le_mul_of_nonneg_left r4.1 h0.le
    have y1 := mul_nonneg (sq_nonneg h) (sq_nonneg q)
    have y2 := mul_nonneg h0.le (sq_nonneg p)
    rw [abs_le]; constructor <;> linarith
  refine m1.trans ?_
  have n1 : 4 * h * (p * q) ≤ 4 * B * (h * p ^ 2) + 2 * C * h ^ 2 + 2 * C * (h * p ^ 2) := by
    have e1 := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 4 * h * p)
    have e2 : 0 ≤ 2 * C * h ^ 2 * (p - 1) ^ 2 := by positivity
    have e3 := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * C * p ^ 2)
    linarith
  have n2 : 3 * h ^ 2 * q ^ 2 ≤ 6 * B ^ 2 * (h * p ^ 2) + 6 * C ^ 2 * h ^ 2 := by
    have e1 : q ^ 2 ≤ 2 * B ^ 2 * p ^ 2 + 2 * C ^ 2 * h ^ 2 := by
      nlinarith [pow_le_pow_left₀ q0 hk 2, sq_nonneg (B * p - C * h)]
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 3 * h ^ 2)
    have e3 := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 6 * B ^ 2 * p ^ 2)
    have e4 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 6 * C ^ 2)
    linarith
  have n3 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ (12 + 4 * B + 2 * C + 6 * B ^ 2) * h)
  have n4 : 0 ≤ (24 + 8 * B + 2 * C + 12 * B ^ 2) * h ^ 2 := by positivity
  have n5 : 0 ≤ 6 * C ^ 2 * h * (a ^ 2 + b ^ 2) := by positivity
  linarith

/-- One step moves `v` by at most `C h v + C h²`. -/
theorem vv_step {γn : ℝ} (hγ : 0 < γn) (R5 : ℝ) : ∃ u, 0 < u ∧ u ≤ 1 ∧ ∃ C, 0 < C ∧ ∀ (h : ℝ) (z : ℝ × ℝ), 0 < h → h ≤ u →
    0 < mz z → z.1 ≤ R5 → |vv (F γn 0 h z) - vv z| ≤ C * h * vv z + C * h ^ 2 := by
  obtain ⟨u, u0, u1, C, C0, H⟩ := region hγ R5
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + (|R5| + 1) + γn := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨u, u0, u1, 24 + 8 * B + 4 * C + 12 * B ^ 2 + 6 * C ^ 2, by positivity, fun h z h0 hu hz hR => ?_⟩
  have k1 := (H h z.1 z.2 h0 hu hz hR).1
  have q1 : |z.2| ≤ |R5| + 1 := by
    have : z.2 ^ 2 ≤ |R5| := by have := le_abs_self R5; simp only [mz] at hz; linarith
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z.2 - 1), sq_nonneg (z.2 + 1)]
  have a := alg (a := z.1 - 1) (b := z.2) (k := 1 - KK γn h z.1 z.2) h0 (hu.trans u1) B0 C0 (by
    have e : 1 - KK γn h z.1 z.2 = -(KK γn h z.1 z.2 - (z.1 - z.2 ^ 2 + γn * z.2)) + -(z.1 - 1) + z.2 * (z.2 - γn) := by ring
    have a2 := abs_nonneg z.2
    have t : |z.2 * (z.2 - γn)| ≤ |z.2| * ((|R5| + 1) + γn) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) a2
      rw [abs_of_pos hγ]; linarith
    have b1 := abs_nonneg (z.1 - 1)
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_neg, hB]
    nlinarith [mul_nonneg b1 (by positivity : 0 ≤ |R5| + 1 + γn)])
  rw [F_eq]
  simp only [vv]
  rw [show z.1 + 2 * h * z.2 + h ^ 2 * (1 - KK γn h z.1 z.2) - 1 =
    z.1 - 1 + 2 * h * z.2 + h ^ 2 * (1 - KK γn h z.1 z.2) by ring]
  exact a

theorem up {y : ℕ → ℝ} {η h : ℝ} (e0 : 0 ≤ η) (h0 : 0 ≤ h) (n : ℕ) (H : ∀ j < n, y (j + 1) ≤ (1 + η) * y j + η * h) :
    y n ≤ (1 + η) ^ n * (y 0 + n * η * h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have i := ih fun j hj => H j (by omega)
    have s := H n (Nat.lt_succ_self n)
    have a := mul_le_mul_of_nonneg_left i (by linarith : 0 ≤ 1 + η)
    have b : 1 * (η * h) ≤ (1 + η) ^ (n + 1) * (η * h) :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith)) (by positivity)
    push_cast
    calc _ ≤ _ := s
      _ ≤ (1 + η) * ((1 + η) ^ n * (y 0 + n * η * h)) + 1 * (η * h) := by linarith
      _ ≤ (1 + η) * ((1 + η) ^ n * (y 0 + n * η * h)) + (1 + η) ^ (n + 1) * (η * h) := by linarith
      _ = _ := by ring

/-- A sequence with small relative increments stays comparable to its values at both ends. -/
theorem orbit {x : ℕ → ℝ} {δ h : ℝ} (x0 : ∀ j, 0 ≤ x j) (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 2) (h0 : 0 ≤ h) {K : ℕ}
    (H : ∀ j < K, |x (j + 1) - x j| ≤ δ * x j + δ * h) {j : ℕ} (hj : j ≤ K) :
    x 0 ≤ exp (2 * δ * K) * (x j + 2 * δ * K * h) ∧ x K ≤ exp (2 * δ * K) * (x j + 2 * δ * K * h) := by
  have fin : ∀ n : ℕ, n ≤ K → (1 + 2 * δ) ^ n * (x j + n * (2 * δ) * h) ≤ exp (2 * δ * K) * (x j + 2 * δ * K * h) := by
    intro n hn
    have hn' : (n : ℝ) ≤ K := by exact_mod_cast hn
    have a : (1 + 2 * δ) ^ n ≤ exp (2 * δ * K) := by
      calc (1 + 2 * δ) ^ n ≤ exp (2 * δ) ^ n := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (2 * δ)]) n
        _ = exp (2 * δ * n) := by rw [← exp_nat_mul]; ring_nf
        _ ≤ _ := exp_le_exp.mpr (by gcongr)
    have b : x j + n * (2 * δ) * h ≤ x j + 2 * δ * K * h := by
      have : n * (2 * δ) * h ≤ K * (2 * δ) * h := by gcongr
      linarith
    have := x0 j
    exact mul_le_mul a b (by positivity) (exp_pos _).le
  constructor
  · have a := up (y := fun i => x (j - i)) (η := 2 * δ) (by positivity) h0 j fun i hi => by
      have c := H (j - (i + 1)) (by omega)
      rw [show j - (i + 1) + 1 = j - i by omega] at c
      have c1 := (abs_le.mp c).1
      have p := x0 (j - (i + 1))
      have q := x0 (j - i)
      beta_reduce
      generalize x (j - (i + 1)) = s at *
      generalize x (j - i) = t at *
      have k1 : (1 - δ) * s ≤ t + δ * h := by linarith
      have k2 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 1 + 2 * δ)
      have k3 : 0 ≤ δ * (1 - 2 * δ) * s := by have : 0 ≤ 1 - 2 * δ := by linarith
                                              positivity
      have k4 : 0 ≤ δ * (1 - 2 * δ) * h := by have : 0 ≤ 1 - 2 * δ := by linarith
                                              positivity
      linarith
    simp only [Nat.sub_self, Nat.sub_zero] at a
    exact a.trans (fin j hj)
  · have a := up (y := fun i => x (j + i)) (η := 2 * δ) (by positivity) h0 (K - j) fun i hi => by
      have c := H (j + i) (by omega)
      have c1 := (abs_le.mp c).2
      have p := x0 (j + i)
      beta_reduce
      rw [← add_assoc]
      have k1 := mul_nonneg d0 p
      have k2 := mul_nonneg d0 h0
      linarith
    simp only [add_zero] at a
    rw [show j + (K - j) = K by omega] at a
    exact a.trans (fin (K - j) (Nat.sub_le _ _))

theorem fst_le {h : ℝ} (h0 : 0 < h) {z : ℝ × ℝ} (hz : 0 < mz z) : z.1 ≤ (rad h z + h) ^ 2 := by
  obtain ⟨p0, p1, p2, p3, -⟩ := rad_spec (h := h) hz
  simp only [rr, pp] at p1 p2
  nlinarith [mul_nonneg (mul_pos h0 p0).le (by linarith : 0 ≤ cs h z + 1)]

/-- A full refresh raises the perturbed function only to second order in the perturbation. -/
theorem refresh_jump {e R Q : ℝ} (hm : 0 < R - Q ^ 2) : HH R 0 ≤ VV e R Q + e ^ 2 * R * mn R 0 / 4 := by
  have R0 : 0 < R := by nlinarith [sq_nonneg Q]
  have l : log (R - Q ^ 2) ≤ log R - Q ^ 2 / R := by
    have a := log_le_sub_one_of_pos (div_pos hm R0)
    rw [log_div hm.ne' R0.ne', sub_div, div_self R0.ne'] at a
    linarith
  obtain ⟨g, hg⟩ : ∃ g, g = (R - 1) / (R + 1) := ⟨_, rfl⟩
  have g1 : g ^ 2 ≤ mn R 0 := by
    have p : 0 < (R + 1) ^ 2 := by positivity
    rw [mn, hg, div_pow]
    refine le_min ?_ ?_
    · rw [div_le_one p]; nlinarith
    · rw [div_le_iff₀ p]; nlinarith [mul_nonneg (sq_nonneg (R - 1)) (by nlinarith : 0 ≤ (R + 1) ^ 2 - 1)]
  have s : -(Q ^ 2 / R) - e * (Q * g) ≤ e ^ 2 * R * g ^ 2 / 4 := by
    have : -(Q ^ 2 / R) - e * (Q * g) = e ^ 2 * R * g ^ 2 / 4 - (Q + e * R * g / 2) ^ 2 / R := by field_simp; ring
    rw [this]
    have : 0 ≤ (Q + e * R * g / 2) ^ 2 / R := by positivity
    linarith
  have t := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ e ^ 2 * R / 4)
  simp only [HH, VV, Ph]
  rw [← hg]
  norm_num
  linarith

theorem min_orbit {x y E B : ℝ} (E1 : 1 ≤ E) (B0 : 0 ≤ B) (H : x ≤ E * (y + B)) : min 1 x ≤ E * (min 1 y + B) := by
  rcases le_total y 1 with c | c
  · rw [min_eq_right c]; exact (min_le_right _ _).trans H
  · rw [min_eq_left c]
    exact (min_le_left _ _).trans (by nlinarith [mul_nonneg (by linarith : 0 ≤ E) B0])

/-- **Decrease over a refreshed cycle.** -/
theorem cycle_drop {γn : ℝ} (hγ : 0 < γn) (ρ5 : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : ∃ u, 0 < u ∧ u ≤ 1 ∧ ∃ c, 0 < c ∧
    ∃ C, 0 ≤ C ∧ ∀ (h R : ℝ) (K : ℕ), 0 < h → h ≤ u → 0 < R → rad h (R, 0) ≤ ρ5 → a ≤ K * h → K * h ≤ b →
      HH ((F γn 0 h)^[K] (R, 0)).1 0 ≤ HH R 0 - c * mn R 0 + C * h := by
  obtain ⟨R5, hR5⟩ : ∃ R5, R5 = (|ρ5| + b + 1) ^ 2 := ⟨_, rfl⟩
  have R50 : 0 ≤ R5 := by rw [hR5]; positivity
  obtain ⟨u1, u10, u11, C1, C10, H1⟩ := region hγ R5
  obtain ⟨u2, u20, u21, C2, C20, H2⟩ := vv_step hγ R5
  obtain ⟨u3, u30, C3, C30, H3⟩ := lyapunov_decrease hγ le_rfl (le_refl (0 : ℝ)) R5
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (γn / 8) (γn / (4 * (γn + 0) ^ 2)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  rw [← hε] at H3
  obtain ⟨E, hE⟩ : ∃ E, E = exp (2 * C2 * b) := ⟨_, rfl⟩
  have E1 : 1 ≤ E := by rw [hE]; exact one_le_exp (by positivity)
  have E0 : 0 < E := by linarith
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * C2 * b := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨e, e0, e1, e2⟩ : ∃ e, 0 < e ∧ e ≤ ε ∧ e * R5 ≤ a / (6 * E) := by
    refine ⟨min ε (a / (6 * E * (R5 + 1))), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ a / (6 * E * (R5 + 1)) * (R5 + 1) := mul_le_mul (min_le_right _ _) (by linarith) R50 (by positivity)
      _ = _ := by field_simp
  refine ⟨min (min u1 u2) (min u3 (min (1 / (2 * ε)) (1 / (2 * C2)))), by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans u11), e * a / (24 * E), by positivity,
    e * b * B / 12 + (C3 + C1) * b, by positivity, fun h R K h0 hu hR hr hKa hKb => ?_⟩
  have v1 : h ≤ u1 := hu.trans ((min_le_left _ _).trans (min_le_left _ _))
  have v2 : h ≤ u2 := hu.trans ((min_le_left _ _).trans (min_le_right _ _))
  have v3 : h ≤ u3 := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have v4 : ε * h ≤ 1 / 2 := by
    have := hu.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have v5 : C2 * h ≤ 1 / 2 := by
    have := hu.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have z0 : 0 < mz (R, 0) := by simpa [mz] using hR
  have pos := mz_iter hγ le_rfl h0 (by simp) z0
  have suc : ∀ j, (F γn 0 h)^[j + 1] (R, 0) = F γn 0 h ((F γn 0 h)^[j] (R, 0)) := fun j => Function.iterate_succ_apply' _ _ _
  have reg : ∀ j ≤ K, ((F γn 0 h)^[j] (R, 0)).1 ≤ R5 := fun j hj => by
    refine (fst_le h0 (pos j)).trans ?_
    have r1 := rad_iter hγ h0 z0 j
    have r2 : (j : ℝ) * h ≤ K * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h0.le
    have r3 := le_abs_self ρ5
    have r4 := (rad_spec (h := h) (pos j)).1
    rw [hR5]
    exact pow_le_pow_left₀ (by positivity) (by linarith [v1.trans u11]) 2
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ × ℝ, z = fun j => (F γn 0 h)^[j] (R, 0) := ⟨_, rfl⟩
  have hzj : ∀ j, (F γn 0 h)^[j] (R, 0) = z j := fun j => by rw [hz]
  simp only [hzj] at pos suc reg ⊢
  have zz : z 0 = (R, 0) := by rw [hz]; rfl
  have orb : ∀ j ≤ K, mn R 0 ≤ E * (mn (z j).1 (z j).2 + B * h) ∧ mn (z K).1 (z K).2 ≤ E * (mn (z j).1 (z j).2 + B * h) := by
    intro j hj
    obtain ⟨o1, o2⟩ := orbit (x := fun j => vv (z j)) (δ := C2 * h) (fun j => vv_nonneg _) (by positivity) v5 h0.le (K := K)
      (fun j hj => by
        have := H2 h (z j) h0 v2 (pos j) (reg j hj.le)
        rw [suc]; exact this.trans_eq (by ring)) hj
    have k1 : 2 * (C2 * h) * K ≤ 2 * C2 * b := by
      have := mul_le_mul_of_nonneg_left hKb (by positivity : 0 ≤ 2 * C2)
      linarith
    have k2 : ∀ x : ℝ, 0 ≤ x → exp (2 * (C2 * h) * K) * (x + 2 * (C2 * h) * K * h) ≤ E * (x + B * h) := fun x hx => by
      rw [hE, hB]
      have := mul_le_mul_of_nonneg_right k1 h0.le
      exact mul_le_mul (exp_le_exp.mpr k1) (by linarith) (by positivity) (exp_pos _).le
    have n0 : mn R 0 = min 1 (vv (z 0)) := by rw [zz]; exact mn_eq (R, 0)
    rw [n0, mn_eq, mn_eq]
    exact ⟨min_orbit E1 (by positivity) (o1.trans (k2 _ (vv_nonneg _))),
      min_orbit E1 (by positivity) (o2.trans (k2 _ (vv_nonneg _)))⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (mn R 0 + mn (z K).1 (z K).2) / (2 * E) - B * h := ⟨_, rfl⟩
  have low : ∀ j ≤ K, μ ≤ mn (z j).1 (z j).2 := fun j hj => by
    obtain ⟨o1, o2⟩ := orb j hj
    rw [hμ, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  have ind : ∀ j ≤ K, VV e (z j).1 (z j).2 ≤ HH R 0 - j * (e * h / 12 * μ) + j * ((C3 + C1) * h ^ 2) := by
    intro j
    induction j with
    | zero => intro _; rw [zz]; simp [VV, Ph]
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have p1 := (H1 h (z j).1 (z j).2 h0 v1 (pos j) (reg j (by omega))).2
      have p3 := H3 h 0 (z j).1 (z j).2 h0 v3 le_rfl le_rfl (by simp) (pos j) (reg j (by omega))
      have m1 : mn (z j).1 (z j).2 ≤ 1 := min_le_left _ _
      have m2 := mul_le_mul_of_nonneg_left (low j (by omega)) (by positivity : 0 ≤ e * h / 12)
      rw [zero_mul, sub_zero] at p3
      have p4 : VV ε (F1 h (2 * γn * h) (z j).1 (z j).2) (F2 h (2 * γn * h) 1 (z j).1 (z j).2) - VV ε (z j).1 (z j).2 ≤
          -(ε * h / 12) * mn (z j).1 (z j).2 + C3 * h ^ 2 := by
        rcases p3 with q | q
        · have := mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ ε * h / 12)
          have : 0 ≤ C3 * h ^ 2 := by positivity
          linarith
        · exact q
      rw [suc, F_two]
      push_cast
      generalize F1 h (2 * γn * h) (z j).1 (z j).2 = x1 at *
      generalize F2 h (2 * γn * h) 1 (z j).1 (z j).2 = x2 at *
      generalize (z j).1 = y1 at *
      generalize (z j).2 = y2 at *
      obtain ⟨t, ht⟩ : ∃ t, t = e / ε := ⟨_, rfl⟩
      have t0 : 0 ≤ t := by rw [ht]; positivity
      have t1 : t ≤ 1 := by rw [ht, div_le_one ε0]; exact e1
      have et : t * ε = e := by rw [ht]; field_simp
      have s1 := mul_le_mul_of_nonneg_left p4 t0
      have s2 := mul_le_mul_of_nonneg_left p1 (sub_nonneg.mpr t1)
      have s3 : (1 - t) * (C1 * h ^ 2) ≤ C1 * h ^ 2 := by nlinarith [mul_nonneg t0 (by positivity : 0 ≤ C1 * h ^ 2)]
      have s4 : t * (C3 * h ^ 2) ≤ C3 * h ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr t1) (by positivity : 0 ≤ C3 * h ^ 2)]
      have s5 : t * (-(ε * h / 12) * mn y1 y2) = -(e * h / 12) * mn y1 y2 := by rw [← et]; ring
      simp only [VV] at i s1 ⊢
      rw [← et] at i ⊢
      rw [← et] at m2 s5
      linarith
  have fin := ind K le_rfl
  have jump := refresh_jump (e := e) (pos K)
  have m3 : mn (z K).1 0 ≤ mn (z K).1 (z K).2 := by
    unfold mn
    exact min_le_min_left _ (by nlinarith [sq_nonneg (z K).2])
  have n0 : 0 ≤ mn R 0 := le_min zero_le_one (by positivity)
  have nK : 0 ≤ mn (z K).1 (z K).2 := le_min zero_le_one (by positivity)
  have j1 : e ^ 2 * (z K).1 * mn (z K).1 0 / 4 ≤ e * a / (24 * E) * mn (z K).1 (z K).2 := by
    have q0 : 0 ≤ mn (z K).1 0 := le_min zero_le_one (by positivity)
    have q1 : e ^ 2 * (z K).1 ≤ e * (a / (6 * E)) := by
      have := mul_le_mul_of_nonneg_left (reg K le_rfl) (sq_nonneg e)
      have := mul_le_mul_of_nonneg_left e2 e0.le
      linarith
    have q2 := mul_le_mul q1 m3 q0 (by positivity)
    have : e * (a / (6 * E)) * mn (z K).1 (z K).2 / 4 = e * a / (24 * E) * mn (z K).1 (z K).2 := by field_simp; ring
    linarith
  have j2 : e * a / (24 * E) * (mn R 0 + mn (z K).1 (z K).2) - e * b * B / 12 * h ≤ K * (e * h / 12 * μ) := by
    have w0 : 0 ≤ (mn R 0 + mn (z K).1 (z K).2) / (2 * E) := by positivity
    have w1 := mul_le_mul_of_nonneg_right hKa w0
    have w2 := mul_le_mul_of_nonneg_right hKb (by positivity : 0 ≤ B * h)
    have w3 := mul_le_mul_of_nonneg_left (sub_le_sub w1 w2) (by positivity : 0 ≤ e / 12)
    calc _ = e / 12 * (a * ((mn R 0 + mn (z K).1 (z K).2) / (2 * E)) - b * (B * h)) := by field_simp; ring
      _ ≤ _ := w3
      _ = _ := by rw [hμ]; ring
  have j3 : (K : ℝ) * ((C3 + C1) * h ^ 2) ≤ (C3 + C1) * b * h := by
    have := mul_le_mul_of_nonneg_right hKb (by positivity : 0 ≤ (C3 + C1) * h)
    linarith
  linarith

end RTS.CoordCycleLyap
