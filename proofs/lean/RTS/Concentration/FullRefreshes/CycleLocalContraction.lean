import RTS.Concentration.FullRefreshes.CycleLyapunov

/-!
# Local contraction of a refreshed cycle (paper: `ass:C`(ii) with full refreshes)

Close to the fixed point `(R_σ, 0)` the energy `a² + 2 b² + ε a b` with `a = R - R_σ`, `b = Q` decreases by a factor `1 - ε
h/12` per step. A full refresh sets `b = 0` and costs a factor `1/(1 - ε²/8)`. For `ε` small against the length of a cycle the
refreshed cycle contracts `R - R_σ`.
-/

open Real

namespace RTS.CoordCycleLocal

open LyapunovStep LocalContraction Attraction CoordCycleLyap

/-- `a² + 2 b² + ε a b`. -/
def en (ε a b : ℝ) : ℝ := a ^ 2 + 2 * b ^ 2 + ε * (a * b)

theorem en_le {ε a b : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1) : en ε a b ≤ 3 * (a ^ 2 + b ^ 2) := by
  have : ε * (a * b) ≤ (a ^ 2 + b ^ 2) / 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b), mul_nonneg e0 (sq_nonneg (a - b)), mul_nonneg (sub_nonneg.mpr e1)
      (sq_nonneg (a - b)),
      mul_nonneg (sub_nonneg.mpr e1) (sq_nonneg (a + b))]
  unfold en; nlinarith [sq_nonneg a, sq_nonneg b]

theorem en_ge {ε a b : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1) : a ^ 2 / 2 + b ^ 2 ≤ en ε a b := by
  have : -((a ^ 2 + b ^ 2) / 2) ≤ ε * (a * b) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b), mul_nonneg e0 (sq_nonneg (a + b)), mul_nonneg (sub_nonneg.mpr e1)
      (sq_nonneg (a - b)),
      mul_nonneg (sub_nonneg.mpr e1) (sq_nonneg (a + b))]
  unfold en; nlinarith [sq_nonneg a, sq_nonneg b]

theorem en_refresh (ε a b : ℝ) : (1 - ε ^ 2 / 8) * a ^ 2 ≤ en ε a b := by
  unfold en; nlinarith [sq_nonneg (4 * b + ε * a)]

/-- One step of the perturbed linear flow. -/
theorem en_step {ε γ h k a b η₁ η₂ : ℝ} (hγ : 0 < γ) (e0 : 0 < ε) (e1 : ε ≤ 1) (e2 : ε * (5 + γ ^ 2) ≤ 8 * γ) (h0 : 0 < h)
    (k1 : k ≤ 1) (hk : 16 * k + 6 * (9 + (2 + γ) ^ 2) * h ≤ ε / 4)
    (b1 : |η₁| ≤ k * (|a| + |b|)) (b2 : |η₂| ≤ k * (|a| + |b|)) :
    en ε (a + h * (2 * b + η₁)) (b + h * (-a - γ * b + η₂)) ≤ (1 - ε * h / 12) * en ε a b := by
  obtain ⟨s, hs⟩ : ∃ s, s = |a| + |b| := ⟨_, rfl⟩
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  rw [← hs] at b1 b2
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have sa : |a| ≤ s := by linarith
  have sb : |b| ≤ s := by linarith
  have s2 : s ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    rw [hs, ← sq_abs a, ← sq_abs b]; nlinarith [sq_nonneg (|a| - |b|)]
  have ks : k * s ≤ s := by nlinarith
  have pr : ∀ x y, |x| ≤ s → |y| ≤ k * s → |x * y| ≤ k * s ^ 2 := fun x y hx hy => by
    rw [abs_mul]
    calc |x| * |y| ≤ s * (k * s) := mul_le_mul hx hy (abs_nonneg _) s0
      _ = _ := by ring
  have c1 := (abs_le.mp (pr a η₁ sa b1)).2
  have c2 := (abs_le.mp (pr b η₂ sb b2)).2
  have c3 := (abs_le.mp (pr a η₂ sa b2)).2
  have c4 := (abs_le.mp (pr b η₁ sb b1)).2
  have t1 : |2 * b + η₁| ≤ 3 * s := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]; linarith
  have t2 : |-a - γ * b + η₂| ≤ (2 + γ) * s := by
    refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_sub _ _) le_rfl) ?_)
    rw [abs_neg, abs_mul, abs_of_pos hγ]
    nlinarith [mul_le_mul_of_nonneg_left sb hγ.le]
  have q1 := pow_le_pow_left₀ (abs_nonneg _) t1 2
  have q2 := pow_le_pow_left₀ (abs_nonneg _) t2 2
  rw [sq_abs] at q1 q2
  have qe := en_le (a := 2 * b + η₁) (b := -a - γ * b + η₂) e0.le e1
  have id : en ε (a + h * (2 * b + η₁)) (b + h * (-a - γ * b + η₂)) = en ε a b +
      h * (-(4 * γ * b ^ 2) + ε * (-(a ^ 2) - γ * (a * b) + 2 * b ^ 2)) +
      h * (2 * (a * η₁) + 4 * (b * η₂) + ε * (a * η₂ + b * η₁)) + h ^ 2 * en ε (2 * b + η₁) (-a - γ * b + η₂) := by
    unfold en; ring
  have m1 : -(4 * γ * b ^ 2) + ε * (-(a ^ 2) - γ * (a * b) + 2 * b ^ 2) ≤ -(ε / 2) * (a ^ 2 + b ^ 2) := by
    have u1 := mul_nonneg e0.le (sq_nonneg (a + γ * b))
    have u2 := mul_nonneg (sub_nonneg.mpr e2) (sq_nonneg b)
    nlinarith
  have m2 : 2 * (a * η₁) + 4 * (b * η₂) + ε * (a * η₂ + b * η₁) ≤ 16 * k * (a ^ 2 + b ^ 2) := by
    have k0 : 0 ≤ k * s ^ 2 := le_trans (abs_nonneg _) (pr a η₁ sa b1)
    have v1 : ε * (a * η₂ + b * η₁) ≤ ε * (2 * (k * s ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) e0.le
    have v2 : ε * (2 * (k * s ^ 2)) ≤ 1 * (2 * (k * s ^ 2)) := mul_le_mul_of_nonneg_right e1 (by linarith)
    rcases eq_or_lt_of_le s0 with z | z
    · have a00 : a = 0 := abs_eq_zero.mp (by linarith)
      have b00 : b = 0 := abs_eq_zero.mp (by linarith)
      rw [a00, b00]; simp
    · have k0' : 0 ≤ k := by
        have := pow_pos z 2
        exact nonneg_of_mul_nonneg_left k0 this
      have := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ 8 * k)
      linarith
  have m3 : en ε (2 * b + η₁) (-a - γ * b + η₂) ≤ 6 * (9 + (2 + γ) ^ 2) * (a ^ 2 + b ^ 2) := by
    have := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ 3 * (9 + (2 + γ) ^ 2))
    linarith
  have n0 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have e3 := en_le (a := a) (b := b) e0.le e1
  have w1 := mul_le_mul_of_nonneg_left m1 h0.le
  have w2 := mul_le_mul_of_nonneg_left m2 h0.le
  have w3 := mul_le_mul_of_nonneg_left m3 (sq_nonneg h)
  have w4 := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ h * (a ^ 2 + b ^ 2))
  have w5 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ ε * h / 12)
  rw [id]
  linarith

/-- **Local contraction of a refreshed cycle.** -/
theorem contract {γn : ℝ} (hγ : 0 < γn) {Cs : ℝ} (hCs : 0 ≤ Cs) {a : ℝ} (ha : 0 < a) : ∃ r, 0 < r ∧ ∃ u, 0 < u ∧ ∃ q, 0 ≤ q ∧
    q < 1 ∧
    ∀ (h Rs R : ℝ) (K : ℕ), 0 < h → h ≤ u → |Rs - 1| ≤ Cs * h → F γn 0 h (Rs, 0) = (Rs, 0) → |R - Rs| ≤ r → a ≤ K * h →
      |((F γn 0 h)^[K] (R, 0)).1 - Rs| ≤ q * |R - Rs| := by
  obtain ⟨t0, t0p, t01, C, C0, key⟩ := KK_bounds hγ
  obtain ⟨ε, e0, e1, e2, e3, e4⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ε * (5 + γn ^ 2) ≤ 8 * γn ∧ ε ≤ a / 6 ∧ ε * a ≤ 12 := by
    refine ⟨min (min 1 (8 * γn / (5 + γn ^ 2))) (min (a / 6) (12 / a)),
      by positivity, (min_le_left _ _).trans (min_le_left _ _), ?_,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    · rw [← le_div_iff₀ (by positivity)]; exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [← le_div_iff₀ ha]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨A, hA⟩ : ∃ A, A = 16 * (1 + γn + C) + 6 * (9 + (2 + γn) ^ 2) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  obtain ⟨t, tp, t1, t2⟩ : ∃ t, 0 < t ∧ t ≤ t0 ∧ A * t ≤ ε / 4 := by
    refine ⟨min t0 (ε / (4 * A)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ A * (ε / (4 * A)) := mul_le_mul_of_nonneg_left (min_le_right _ _) A0.le
      _ = _ := by field_simp
  have kt : (1 + γn + C) * t ≤ 1 := by
    have : 0 ≤ (15 * (1 + γn + C) + 6 * (9 + (2 + γn) ^ 2)) * t := by positivity
    rw [hA] at t2; nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = ε * a / 12 := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : x ≤ 1 := by rw [hx]; linarith
  have ex : exp (-x) ≤ 1 - x / 2 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by linarith)]
    refine le_trans ?_ (add_one_le_exp x)
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have e8 : ε ^ 2 / 8 ≤ x / 4 := by rw [hx]; nlinarith
  have d0 : 0 < 1 - ε ^ 2 / 8 := by linarith
  refine ⟨t / 4, by positivity, min t (t / (2 * (Cs + 1))), by positivity, √(exp (-x) / (1 - ε ^ 2 / 8)), sqrt_nonneg _, ?_,
    fun h Rs R K h0 hu hs fix hR hK => ?_⟩
  · rw [sqrt_lt' one_pos, one_pow, div_lt_one d0]; linarith
  have ht : h ≤ t := hu.trans (min_le_left _ _)
  have hst : |Rs - 1| ≤ t / 2 := by
    have := hu.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    refine hs.trans ?_
    nlinarith
  have K1 : KK γn h Rs 0 = 1 := by
    have := congrArg Prod.fst fix
    rw [F_eq] at this
    simp only [mul_zero, add_zero] at this
    have : h ^ 2 * (1 - KK γn h Rs 0) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by positivity)
    linarith
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ × ℝ, z = fun j => (F γn 0 h)^[j] (R, 0) := ⟨_, rfl⟩
  have suc : ∀ j, z (j + 1) = F γn 0 h (z j) := fun j => by rw [hz]; exact Function.iterate_succ_apply' _ _ _
  have zz : z 0 = (R, 0) := by rw [hz]; rfl
  have c0 : 0 ≤ 1 - ε * h / 12 := by
    have : h ≤ 1 := ht.trans (t1.trans t01)
    nlinarith
  have ind : ∀ j, en ε ((z j).1 - Rs) (z j).2 ≤ (1 - ε * h / 12) ^ j * (R - Rs) ^ 2 := by
    intro j
    induction j with
    | zero => rw [zz]; simp [en]
    | succ j ih =>
      have small : en ε ((z j).1 - Rs) (z j).2 ≤ (t / 4) ^ 2 := by
        refine ih.trans ?_
        have p1 : (1 - ε * h / 12) ^ j ≤ 1 := pow_le_one₀ c0 (by have : 0 ≤ ε * h / 12 := by positivity
                                                                 linarith)
        have p2 : (R - Rs) ^ 2 ≤ (t / 4) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR 2
        calc _ ≤ 1 * (t / 4) ^ 2 := mul_le_mul p1 p2 (sq_nonneg _) zero_le_one
          _ = _ := one_mul _
      have ge := en_ge (a := (z j).1 - Rs) (b := (z j).2) e0.le e1
      have ba : |(z j).1 - Rs| ≤ t / 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (z j).2]) (by positivity)
      have bb : |(z j).2| ≤ t := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((z j).1 - Rs)]) tp.le
      have br : |(z j).1 - 1| ≤ t := by
        have := abs_add_le ((z j).1 - Rs) (Rs - 1)
        rw [sub_add_sub_cancel] at this; linarith
      have kd := (key t h (z j).1 (z j).2 Rs 0 tp t1 h0 ht br bb (hst.trans (by linarith)) (by simpa using tp.le)).2
      rw [K1, sub_zero] at kd
      rw [suc, F_eq]
      simp only
      generalize (z j).1 = y1 at *
      generalize (z j).2 = y2 at *
      obtain ⟨η, hη⟩ : ∃ η, η = KK γn h y1 y2 - 1 - (y1 - Rs + γn * y2) := ⟨_, rfl⟩
      rw [← hη] at kd
      have e : 1 - KK γn h y1 y2 = -(y1 - Rs) - γn * y2 + -η := by rw [hη]; ring
      rw [e]
      have s0 : 0 ≤ |y1 - Rs| + |y2| := by positivity
      have step := en_step (ε := ε) (γ := γn) (h := h) (k := (1 + γn + C) * t) (a := y1 - Rs) (b := y2)
        (η₁ := h * (-(y1 - Rs) - γn * y2 + -η)) (η₂ := -η) hγ e0 e1 e2 h0 kt
        (by have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 6 * (9 + (2 + γn) ^ 2))
            rw [hA] at t2; linarith)
        (by
          rw [abs_mul, abs_of_pos h0]
          have q1 : |-(y1 - Rs) - γn * y2 + -η| ≤ (1 + γn + C) * (|y1 - Rs| + |y2|) := by
            refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_sub _ _) le_rfl) ?_)
            rw [abs_neg, abs_neg, abs_mul, abs_of_pos hγ]
            have q2 : C * t * (|y1 - Rs| + |y2|) ≤ C * 1 * (|y1 - Rs| + |y2|) := by gcongr; exact t1.trans t01
            have := abs_nonneg (y1 - Rs)
            have := abs_nonneg y2
            nlinarith
          calc _ ≤ t * ((1 + γn + C) * (|y1 - Rs| + |y2|)) := mul_le_mul ht q1 (abs_nonneg _) tp.le
            _ = _ := by ring)
        (by
          rw [abs_neg]
          refine kd.trans (mul_le_mul_of_nonneg_right ?_ s0)
          nlinarith)
      calc _ = en ε (y1 - Rs + h * (2 * y2 + h * (-(y1 - Rs) - γn * y2 + -η))) (y2 + h * (-(y1 - Rs) - γn * y2 + -η)) := by
            congr 1; ring
        _ ≤ _ := step
        _ ≤ (1 - ε * h / 12) * ((1 - ε * h / 12) ^ j * (R - Rs) ^ 2) := mul_le_mul_of_nonneg_left ih c0
        _ = _ := by ring
  have fin := (en_refresh ε ((z K).1 - Rs) (z K).2).trans (ind K)
  have pw : (1 - ε * h / 12) ^ K ≤ exp (-x) := by
    calc _ ≤ exp (-(ε * h / 12)) ^ K := pow_le_pow_left₀ c0 (by linarith [add_one_le_exp (-(ε * h / 12))]) K
      _ = exp (-(ε * (K * h) / 12)) := by rw [← exp_nat_mul]; ring_nf
      _ ≤ _ := exp_le_exp.mpr (by rw [hx]; have := mul_le_mul_of_nonneg_left hK e0.le; linarith)
  have hzK : (F γn 0 h)^[K] (R, 0) = z K := by rw [hz]
  rw [hzK]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.mpr
  rw [mul_pow, sq_abs, sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ d0]
  have := mul_le_mul_of_nonneg_right pw (sq_nonneg (R - Rs))
  linarith

end RTS.CoordCycleLocal
