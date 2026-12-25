import RTS.Concentration.LimitMap.GlobalAttraction

/-!
# The limit map at small steps, and its Lyapunov function (paper: `lem:apx-flow` and the text before it)

* `expansion`: `F_h(z) = z + h V(z) + O(h²)` with `V(R, Q) = (2Q, 1 - m - γ Q)`, uniformly on bounded subsets of `{Q² ≤ R}`.
* `coercive`: `𝓥 ≥ R/2 - 3` and `𝓥 ≥ -log m - 1`, so `𝓥` tends to infinity as `R → ∞` and as `m → 0`.
* `third_case`: the two bounds of the third case in the proof of `lem:apx-flow`.
-/

open Real Set

namespace RTS.LimitField

open LyapunovStep LocalContraction Attraction

theorem quot {N Z A c1 c2 c4 h : ℝ} (a : |N - A| ≤ c1 * h) (b : |Z - 1| ≤ c2 * h) (c : c2 * h ≤ 1 / 2)
    (d : |A| ≤ c4) : |N / Z - A| ≤ 2 * (c1 + c4 * c2) * h := by
  have z0 : 1 / 2 ≤ Z := by linarith [(abs_le.mp b).1]
  have z1 : 0 < Z := by linarith
  have e : N / Z - A = ((N - A) - A * (Z - 1)) / Z := by field_simp; ring
  have t : |(N - A) - A * (Z - 1)| ≤ c1 * h + c4 * (c2 * h) := by
    refine (abs_sub _ _).trans (add_le_add a ?_)
    rw [abs_mul]
    exact mul_le_mul d b (abs_nonneg _) ((abs_nonneg _).trans d)
  have p : 0 ≤ c1 * h + c4 * (c2 * h) := (abs_nonneg _).trans t
  rw [e, abs_div, abs_of_pos z1, div_le_iff₀ z1]
  nlinarith [mul_le_mul_of_nonneg_left z0 p]

set_option maxHeartbeats 1000000 in
/-- **The limit map at small steps.** -/
theorem expansion {γn : ℝ} (hγ : 0 < γn) (γr : ℝ) {M : ℝ} (hM : 0 ≤ M) : ∃ h₀, 0 < h₀ ∧ ∃ C, 0 ≤ C ∧ ∀ h R Q : ℝ,
    0 < h → h ≤ h₀ → Q ^ 2 ≤ R → R ≤ M →
      |(F γn γr h (R, Q)).1 - (R + h * (2 * Q))| ≤ C * h ^ 2 ∧
      |(F γn γr h (R, Q)).2 - (Q + h * (1 - (R - Q ^ 2) - (γn + γr) * Q))| ≤ C * h ^ 2 := by
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * M + 2 + 2 * γn := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨c1, hc1⟩ : ∃ c, c = M * B + 2 * γn * (B * (M + 2)) + γn := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = 2 * B + 2 * (M + 2) := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ c, c = M + γn * (M + 1) := ⟨_, rfl⟩
  have p1 : 0 < c1 := by rw [hc1]; positivity
  have p2 : 0 < c2 := by rw [hc2]; positivity
  have p4 : 0 ≤ c4 := by rw [hc4]; positivity
  obtain ⟨c5, hc5⟩ : ∃ c, c = 2 * (c1 + c4 * c2) := ⟨_, rfl⟩
  have p5 : 0 < c5 := by rw [hc5]; positivity
  refine ⟨min 1 (min (1 / B) (1 / (2 * c2))), by positivity, (1 + |γr|) * (1 + c4 + c5) + c5, by positivity,
    fun h R Q h0 hh hQ hR => ?_⟩
  have h1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have hBh : B * h ≤ 1 := by
    calc B * h ≤ B * (1 / B) := by gcongr; exact hh.trans ((min_le_right _ _).trans (min_le_left _ _))
      _ = 1 := by field_simp
  have hc : c2 * h ≤ 1 / 2 := by
    calc c2 * h ≤ c2 * (1 / (2 * c2)) := by gcongr; exact hh.trans ((min_le_right _ _).trans (min_le_right _ _))
      _ = 1 / 2 := by field_simp
  have Q1 : |Q| ≤ M + 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Q - 1), sq_nonneg (Q + 1)]
  obtain ⟨q1, q2⟩ := abs_le.mp Q1
  have R0 : 0 ≤ R := (sq_nonneg Q).trans hQ
  -- the argument `x = δ²`
  obtain ⟨x, hx⟩ : ∃ x, x = xx h (2 * γn * h) R Q := ⟨_, rfl⟩
  have r0 : 0 ≤ rr h R Q := by have := rr_sub h R Q; nlinarith [sq_nonneg (pp h Q)]
  have x0 : 0 < x := by rw [hx, xx]; positivity
  have x1 : x ≤ B * h := by
    have r1 : rr h R Q ≤ 2 * M + 2 := by
      have : h * Q ≤ 1 * (M + 1) := (mul_le_mul_of_nonneg_left q2 h0.le).trans (by gcongr)
      have : h ^ 2 ≤ 1 := by nlinarith
      unfold rr; linarith
    have a := mul_le_mul_of_nonneg_left h1 (mul_nonneg h0.le r0)
    have b := mul_le_mul_of_nonneg_left r1 h0.le
    rw [hx, xx, hB]; nlinarith
  have x2 : x ≤ 1 := x1.trans hBh
  obtain ⟨s1, s2, s3⟩ := series_bounds x0 x2
  rw [one_mul, abs_of_pos (mul_pos x0 x0)] at s1
  rw [one_mul, abs_of_pos x0] at s2 s3
  have p0 : |pp h Q| ≤ M + 2 := by unfold pp; rw [abs_le]; constructor <;> linarith
  have n1 : |NN γn h R Q - (R - Q ^ 2 + γn * Q)| ≤ c1 * h := by
    have e : NN γn h R Q - (R - Q ^ 2 + γn * Q) =
        (R - Q ^ 2) * (a1 x - 1) + 2 * γn * ((a2 x - 1 / 2) * pp h Q) + γn * (h / 2) := by
      rw [NN, ← hx]; simp only [pp]; ring
    have t1 : |(R - Q ^ 2) * (a1 x - 1)| ≤ M * (B * h) := by
      rw [abs_mul]
      exact mul_le_mul (by rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg Q]) (s2.trans x1) (abs_nonneg _) hM
    have t2 : |2 * γn * ((a2 x - 1 / 2) * pp h Q)| ≤ 2 * γn * (B * h * (M + 2)) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * γn), abs_mul]
      gcongr
      exact s3.trans x1
    have t3 : |γn * (h / 2)| ≤ γn * h := by
      rw [abs_of_pos (by positivity)]; nlinarith [mul_pos hγ h0]
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
    rw [hc1]; exact le_of_eq (by ring)
  have n2 : |ZZ h (2 * γn * h) R Q - 1| ≤ c2 * h := by
    have e : ZZ h (2 * γn * h) R Q - 1 = (cosh √x - 1 - x / 2) + x / 2 - h * (pp h Q * a1 x) := by
      rw [ZZ, ← hx]; ring
    have t1 : |a1 x| ≤ 2 := by rw [abs_le] at s2 ⊢; constructor <;> linarith [s2.1, s2.2]
    have t2 : |h * (pp h Q * a1 x)| ≤ h * ((M + 2) * 2) := by
      rw [abs_mul, abs_of_pos h0, abs_mul]; gcongr
    have t3 : x * x ≤ x := by nlinarith
    have t4 : |x / 2| ≤ x / 2 := (abs_of_pos (by positivity)).le
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (s1.trans t3) t4)) t2).trans ?_)
    rw [hc2]; linarith
  have n3 : |R - Q ^ 2 + γn * Q| ≤ c4 := by
    have g1 := mul_le_mul_of_nonneg_left q1 hγ.le
    have g2 := mul_le_mul_of_nonneg_left q2 hγ.le
    rw [hc4, abs_le]; constructor <;> nlinarith [sq_nonneg Q]
  have k := quot n1 n2 hc n3
  rw [← hc5] at k
  have k : |KK γn h R Q - (R - Q ^ 2 + γn * Q)| ≤ c5 * h := k
  have k1 : |1 - KK γn h R Q| ≤ 1 + c4 + c5 := by
    have e : 1 - KK γn h R Q = 1 - (R - Q ^ 2 + γn * Q) - (KK γn h R Q - (R - Q ^ 2 + γn * Q)) := by ring
    have : c5 * h ≤ c5 := by nlinarith
    rw [e]
    refine (abs_sub _ _).trans ?_
    have := abs_sub (1 : ℝ) (R - Q ^ 2 + γn * Q)
    rw [abs_one] at this
    linarith
  have h2 : 0 ≤ h ^ 2 := sq_nonneg h
  have k2 : |h ^ 2 * (1 - KK γn h R Q)| ≤ (1 + c4 + c5) * h ^ 2 := by
    rw [abs_mul, abs_of_nonneg h2, mul_comm]; gcongr
  have c0 : 0 ≤ 1 + c4 + c5 := by positivity
  constructor
  · have e : (F γn γr h (R, Q)).1 - (R + h * (2 * Q)) = h ^ 2 * (1 - KK γn h R Q) := by
      simp only [F]; rw [F1_eq]; ring
    rw [e]
    refine k2.trans (mul_le_mul_of_nonneg_right ?_ h2)
    nlinarith [mul_nonneg (abs_nonneg γr) c0]
  · have e : (F γn γr h (R, Q)).2 - (Q + h * (1 - (R - Q ^ 2) - (γn + γr) * Q)) =
        -(h * (KK γn h R Q - (R - Q ^ 2 + γn * Q))) - γr * (h ^ 2 * (1 - KK γn h R Q)) := by
      simp only [F]; rw [F2_eq]; ring
    have t1 : |-(h * (KK γn h R Q - (R - Q ^ 2 + γn * Q)))| ≤ c5 * h ^ 2 := by
      rw [abs_neg, abs_mul, abs_of_pos h0]
      calc _ ≤ h * (c5 * h) := by gcongr
        _ = _ := by ring
    have t2 : |γr * (h ^ 2 * (1 - KK γn h R Q))| ≤ |γr| * ((1 + c4 + c5) * h ^ 2) := by
      rw [abs_mul]; gcongr
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add t1 t2).trans ?_)
    nlinarith [mul_nonneg c0 h2]

/-- The coefficient `ε_V` of the Lyapunov function is at most one. -/
theorem eps_le {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) : min (γn / 8) (γn / (4 * (γn + γr) ^ 2)) ≤ 1 := by
  rcases le_or_gt γn 8 with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · refine (min_le_right _ _).trans ?_
    rw [div_le_one (by positivity)]
    nlinarith [mul_nonneg hγ.le hr, sq_nonneg γr]

/-- `𝓥 → ∞` as `R → ∞` and as `m → 0`. -/
theorem coercive {ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1) {R Q : ℝ} (hm : 0 < R - Q ^ 2) :
    R / 2 - 3 ≤ VV ε R Q ∧ -log (R - Q ^ 2) - 1 ≤ VV ε R Q := by
  have R0 : 0 < R := by linarith [sq_nonneg Q]
  have q : |Q| ≤ R / 4 + 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Q / 2 - 1), sq_nonneg (Q / 2 + 1)]
  have g : |(R - 1) / (R + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < R + 1), div_le_one (by linarith), abs_le]
    constructor <;> linarith
  have t : |ε * Ph R Q| ≤ R / 4 + 1 := by
    rw [Ph, abs_mul, abs_of_nonneg e0, abs_mul]
    calc ε * (|Q| * |(R - 1) / (R + 1)|) ≤ 1 * (|Q| * 1) := by gcongr
      _ ≤ _ := by linarith
  have l : log (R - Q ^ 2) ≤ R / 4 + 1 := by
    have h1 := log_le_sub_one_of_pos (by positivity : 0 < (R - Q ^ 2) / 4)
    rw [log_div hm.ne' four_ne_zero] at h1
    have h2 : log 4 ≤ 2 := by
      have : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
      rw [this]; linarith [log_two_lt_d9]
    linarith [sq_nonneg Q]
  have := (abs_le.mp t).1
  rw [VV, HH]
  constructor <;> linarith

/-- The case `R > 1`, `Q² > (R - 1)/2` of the proof of `lem:apx-flow`: `J ≥ -w` and `w ≥ min(1, |z - z*|²)/6`. -/
theorem third_case {R Q : ℝ} (hm : 0 < R - Q ^ 2) (h1 : 1 < R) (h2 : (R - 1) / 2 < Q ^ 2) :
    -(Q ^ 2 / (R - Q ^ 2)) ≤ (R - Q ^ 2 - 1) * ((R - 1) / (R + 1)) - (R - Q ^ 2) * ((R - 1) / (R + 1)) ^ 2 / 4 ∧
      1 / 6 * min 1 ((R - 1) ^ 2 + Q ^ 2) ≤ Q ^ 2 / (R - Q ^ 2) := by
  obtain ⟨m, hmdef⟩ : ∃ m, m = R - Q ^ 2 := ⟨_, rfl⟩
  rw [← hmdef] at hm ⊢
  have hQ := sq_nonneg Q
  have hR1 : 0 < R + 1 := by linarith
  have hw : 0 ≤ Q ^ 2 / m := by positivity
  obtain ⟨g, hg⟩ : ∃ g, g = (R - 1) / (R + 1) := ⟨_, rfl⟩
  rw [← hg]
  have hg1 : g < 1 := by rw [hg, div_lt_one hR1]; linarith
  have hg0 : 0 < g := by rw [hg]; exact div_pos (by linarith) hR1
  have hgQ : g ≤ Q ^ 2 := by rw [hg, div_le_iff₀ hR1]; nlinarith
  have min1 := min_le_left (1 : ℝ) ((R - 1) ^ 2 + Q ^ 2)
  have min2 := min_le_right (1 : ℝ) ((R - 1) ^ 2 + Q ^ 2)
  have c0 : (R - 1) ^ 2 < 4 * (Q ^ 2) ^ 2 := by nlinarith
  constructor
  · have h5 : -(g * (1 - 3 / 4 * m)) ≤ (m - 1) * g - m * g ^ 2 / 4 := by
      have : m * g ^ 2 ≤ m * g := by nlinarith [mul_pos hm hg0]
      nlinarith
    rcases le_or_gt (4 / 3) m with h3 | h3
    · have : 0 ≤ -(g * (1 - 3 / 4 * m)) := by nlinarith
      linarith
    · have e : Q ^ 2 / m * m = Q ^ 2 := by field_simp
      refine le_of_mul_le_mul_right ?_ hm
      have h6 : m * (1 - 3 / 4 * m) ≤ 1 / 3 := by nlinarith [sq_nonneg (m - 2 / 3)]
      have h7 : g * (m * (1 - 3 / 4 * m)) ≤ g * (1 / 3) := by gcongr
      have h8 := mul_le_mul_of_nonneg_right h5 hm.le
      calc -(Q ^ 2 / m) * m = -Q ^ 2 := by rw [neg_mul, e]
        _ ≤ -(g * (1 - 3 / 4 * m)) * m := by nlinarith
        _ ≤ _ := h8
  · rcases le_or_gt (m / 3) (Q ^ 2) with h3 | h3
    · have : 1 / 3 ≤ Q ^ 2 / m := by rw [le_div_iff₀ hm]; linarith
      linarith
    · have m1 : m < 3 / 2 := by linarith
      have : 1 / 6 * ((R - 1) ^ 2 + Q ^ 2) ≤ Q ^ 2 / m := by
        rw [le_div_iff₀ hm]
        have q1 : Q ^ 2 < 1 / 2 := by linarith
        have : (R - 1) ^ 2 + Q ^ 2 ≤ 3 * Q ^ 2 := by nlinarith
        nlinarith
      linarith

end RTS.LimitField
