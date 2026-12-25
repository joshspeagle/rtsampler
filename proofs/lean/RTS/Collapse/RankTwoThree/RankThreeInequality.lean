import RTS.Collapse.RankTwoThree.SecondOrderCalculus

/-!
# The inequality behind the collapse for `k ≥ 3` and a small data score (paper: `res:collapse-three`)
-/

open Real

namespace RTS.RankReal

/-- The common lower bound: the quadratic terms absorb the cross terms. Here `w = σ²`, `D = 1 + δ - w a`, `T = w a b / D`,
`y = |x_null - x₀|²`, `Y = - c (x_null - x₀)·s_null` and `ν = u_null·(x_null - x₀)`. -/
theorem lower {γ ω k κ ε δ b σ ν Y q y D : ℝ} (hγ : 0 < γ) (hω : 0 < ω) (hk : 3 ≤ k) (κγ : κ ≤ γ) (ε0 : 0 < ε)
    (δ0 : 0 < δ) (b0 : 0 ≤ b) (b1 : b ≤ 1) (σ0 : 0 < σ) (σ1 : σ ≤ 1) (hq : |q| ≤ κ) (y0 : 0 ≤ y)
    (hν : ν ^ 2 ≤ b * y) (hY : ω ^ 2 * y ≤ Y) (hw : σ ^ 2 * (ω ^ 2 * y) ≤ 1 - σ ^ 2) (hD : D = 1 + δ - σ ^ 2 * (1 - b)) :
    σ ^ 2 * b * (q + γ * (k - 3 * (1 - b)) + γ * (σ ^ 2 * (1 - b) * b / D)) + ε * σ *
      (Y / 2 - (1 + (γ + γ * k) ^ 2 / (2 * ω ^ 2) + (γ + γ * k + 3 * γ) / ω) * b) ≤
    σ ^ 2 * b * (q + γ * (k - 3 * (1 - b)) + γ * (σ ^ 2 * (1 - b) * b / D)) + ε * σ *
      (Y - b + (q + γ * (k - 2 * (1 - b))) * ν) - ε * (σ ^ 2 * b) * (σ * ν / D) *
        (q + γ * (k - 5 * (1 - b)) + 3 * γ * (σ ^ 2 * (1 - b) * b / D)) := by
  have w1 : σ ^ 2 ≤ σ := by nlinarith
  have w0 : 0 < σ ^ 2 := by positivity
  have w2 : σ ^ 2 ≤ 1 := w1.trans σ1
  have Y0 : 0 ≤ Y := le_trans (by positivity) hY
  have a0 : 0 ≤ 1 - b := by linarith
  have q1 := abs_le.mp (hq.trans κγ)
  have Db : b ≤ D := by rw [hD]; nlinarith [mul_nonneg (sub_nonneg.mpr w2) a0]
  have Dw : 1 - σ ^ 2 ≤ D := by rw [hD]; nlinarith [mul_nonneg w0.le b0]
  have D0 : 0 < D := by rw [hD]; nlinarith [mul_nonneg (sub_nonneg.mpr w2) a0]
  have T0 : 0 ≤ σ ^ 2 * (1 - b) * b / D := by positivity
  have T1 : σ ^ 2 * (1 - b) * b / D ≤ 1 := by
    rw [div_le_one D0]
    have h1 : σ ^ 2 * (1 - b) ≤ 1 := by nlinarith
    nlinarith
  obtain ⟨T, hT⟩ : ∃ T, T = σ ^ 2 * (1 - b) * b / D := ⟨_, rfl⟩
  rw [← hT] at T0 T1 ⊢
  obtain ⟨R, hR⟩ : ∃ R, R = γ + γ * k := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; nlinarith [mul_pos hγ (by linarith : (0 : ℝ) < k)]
  -- the first cross term
  have c1 : -(Y / 2 + R ^ 2 / (2 * ω ^ 2) * b) ≤ (q + γ * (k - 2 * (1 - b))) * ν := by
    have h1 : |q + γ * (k - 2 * (1 - b))| ≤ R := by
      rw [abs_le, hR]
      constructor <;> nlinarith [mul_nonneg hγ.le a0, mul_nonneg hγ.le b0, q1.1, q1.2]
    have h2 : abs (R * |ν|) ≤ Y / 2 + R ^ 2 / (2 * ω ^ 2) * b := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h3 : (R * |ν|) ^ 2 ≤ R ^ 2 * (b * (Y / ω ^ 2)) := by
        rw [mul_pow, sq_abs]
        refine mul_le_mul_of_nonneg_left (hν.trans (mul_le_mul_of_nonneg_left ?_ b0)) (sq_nonneg _)
        rw [le_div_iff₀ (by positivity)]; linarith
      have h4 : (Y / 2 + R ^ 2 / (2 * ω ^ 2) * b) ^ 2 - R ^ 2 * (b * (Y / ω ^ 2)) =
          (Y / 2 - R ^ 2 / (2 * ω ^ 2) * b) ^ 2 := by field_simp; ring
      nlinarith [sq_nonneg (Y / 2 - R ^ 2 / (2 * ω ^ 2) * b)]
    have h5 : |(q + γ * (k - 2 * (1 - b))) * ν| ≤ R * |ν| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have h6 := (abs_le.mp h5).1
    have h7 := (abs_le.mp h2).2
    linarith
  -- the second cross term
  have n1 : |σ * ν / D| ≤ 1 / ω := by
    rw [abs_div, abs_of_pos D0, div_le_div_iff₀ D0 hω, one_mul]
    have h1 : |(σ * ν) * ω| ≤ D := by
      refine abs_le_of_sq_le_sq ?_ D0.le
      have h2 : (σ * ν * ω) ^ 2 ≤ b * (σ ^ 2 * (ω ^ 2 * y)) := by
        have := mul_le_mul_of_nonneg_left hν (by positivity : 0 ≤ σ ^ 2 * ω ^ 2)
        nlinarith
      calc _ ≤ b * (σ ^ 2 * (ω ^ 2 * y)) := h2
        _ ≤ D * D := mul_le_mul Db (hw.trans Dw) (by positivity) D0.le
        _ = D ^ 2 := by ring
    rwa [abs_mul, abs_of_pos hω] at h1
  have c2 : (σ ^ 2 * b) * (σ * ν / D) * (q + γ * (k - 5 * (1 - b)) + 3 * γ * T) ≤ σ * ((R + 3 * γ) / ω * b) := by
    have h1 : |q + γ * (k - 5 * (1 - b)) + 3 * γ * T| ≤ R + 3 * γ := by
      rw [abs_le, hR]
      constructor <;> nlinarith [mul_nonneg hγ.le a0, mul_nonneg hγ.le b0, q1.1, q1.2, mul_nonneg hγ.le T0,
        mul_le_mul_of_nonneg_left T1 hγ.le, mul_nonneg hγ.le (sub_nonneg.mpr hk)]
    have h2 : (σ * ν / D) * (q + γ * (k - 5 * (1 - b)) + 3 * γ * T) ≤ 1 / ω * (R + 3 * γ) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul n1 h1 (abs_nonneg _) (by positivity)
    calc _ = (σ ^ 2 * b) * ((σ * ν / D) * (q + γ * (k - 5 * (1 - b)) + 3 * γ * T)) := by ring
      _ ≤ (σ ^ 2 * b) * (1 / ω * (R + 3 * γ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (σ * b) * (1 / ω * (R + 3 * γ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w1 b0) (by positivity)
      _ = _ := by ring
  have c3 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ ε * σ)
  have c4 := mul_le_mul_of_nonneg_left c2 ε0.le
  rw [← hR]
  have e1 : ε * (σ ^ 2 * b) * (σ * ν / D) * (q + γ * (k - 5 * (1 - b)) + 3 * γ * T) =
      ε * ((σ ^ 2 * b) * (σ * ν / D) * (q + γ * (k - 5 * (1 - b)) + 3 * γ * T)) := by ring
  rw [e1]
  have e2 : ε * σ * (Y / 2 - (1 + R ^ 2 / (2 * ω ^ 2) + (R + 3 * γ) / ω) * b) =
      ε * σ * (Y - b) + ε * σ * (-(Y / 2 + R ^ 2 / (2 * ω ^ 2) * b)) - ε * (σ * ((R + 3 * γ) / ω * b)) := by ring
  rw [e2]
  have e3 : ε * σ * (Y - b + (q + γ * (k - 2 * (1 - b))) * ν) = ε * σ * (Y - b) +
      ε * σ * ((q + γ * (k - 2 * (1 - b))) * ν) := by ring
  rw [e3]
  linarith

/-- The constant that collects the cross terms. -/
noncomputable def aa (γ ω k : ℝ) : ℝ := 1 + (γ + γ * k) ^ 2 / (2 * ω ^ 2) + (γ + γ * k + 3 * γ) / ω

/-- The bound for the data score: `κ = γ e^{-2 Λ B} / (4 A (Λ B + 2))` with `A = aa γ ω k` and `B = 4 A + 8`. -/
noncomputable def kap (γ ω Λ k : ℝ) : ℝ :=
  γ * exp (-(Λ * (4 * aa γ ω k + 8))) ^ 2 / (4 * aa γ ω k * (Λ * (4 * aa γ ω k + 8) + 2))

theorem one_le_aa {γ ω k : ℝ} (hγ : 0 < γ) (hω : 0 < ω) (hk : 0 ≤ k) : 1 ≤ aa γ ω k := by
  have h1 : 0 ≤ (γ + γ * k) ^ 2 / (2 * ω ^ 2) := by positivity
  have h2 : 0 ≤ (γ + γ * k + 3 * γ) / ω := by positivity
  rw [aa]; linarith

theorem kap_pos {γ ω Λ k : ℝ} (hγ : 0 < γ) (hω : 0 < ω) (hΛ : 0 < Λ) (hk : 0 ≤ k) : 0 < kap γ ω Λ k := by
  have := one_le_aa hγ hω hk
  rw [kap]; positivity

/-- The three cases: large `Y`, small `b`, and the rest. -/
theorem cases {G w₀ A ε δ b σ Y Br : ℝ} (A1 : 1 ≤ A) (ε0 : 0 < ε) (εG : ε ≤ G / 4) (ε2 : ε * A ≤ G / 4 * w₀)
    (δ0 : 0 < δ) (b0 : 0 ≤ b) (σ0 : 0 < σ) (σ1 : σ ≤ 1) (Y0 : 0 ≤ Y) (br : -ε ≤ Br)
    (big : Y < (4 * A + 8) * b → δ ≤ b → w₀ ≤ σ ^ 2 ∧ 3 / 4 * G ≤ Br) :
    ε * (σ ^ 2 * b) - ε * (2 + A) * δ ≤ σ ^ 2 * b * Br + ε * σ * (Y / 2 - A * b) := by
  have w1 : σ ^ 2 ≤ σ := by nlinarith
  have wσ : σ ^ 2 * b ≤ σ * b := mul_le_mul_of_nonneg_right w1 b0
  have wb : 0 ≤ σ ^ 2 * b := by positivity
  have br' := mul_le_mul_of_nonneg_left br wb
  have h2 : ε * (σ ^ 2 * b) ≤ ε * (σ * b) := mul_le_mul_of_nonneg_left wσ ε0.le
  by_cases h : (4 * A + 8) * b ≤ Y
  · have h1 : ε * σ * (3 * b) ≤ ε * σ * (Y / 2 - A * b) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h4 : 0 ≤ ε * (2 + A) * δ := by positivity
    have h5 : 0 ≤ ε * (σ * b) := by positivity
    linarith
  · rw [not_le] at h
    have h1 : -(ε * A * (σ * b)) ≤ ε * σ * (Y / 2 - A * b) := by
      have : 0 ≤ ε * σ * (Y / 2) := by positivity
      linarith
    by_cases hb : b < δ
    · have s1 : σ * b ≤ δ := by nlinarith
      have h3 : ε * (σ ^ 2 * b) ≤ ε * δ := mul_le_mul_of_nonneg_left (wσ.trans s1) ε0.le
      have h4 : ε * A * (σ * b) ≤ ε * A * δ := mul_le_mul_of_nonneg_left s1 (by positivity)
      linarith
    · obtain ⟨e3, e7⟩ := big h (not_lt.mp hb)
      have G0 : 0 < G := by linarith
      have e8 : ε * A * (σ * b) ≤ G / 4 * (σ ^ 2 * b) := by
        have h2 : w₀ * σ ≤ σ ^ 2 := by nlinarith
        calc ε * A * (σ * b) ≤ G / 4 * w₀ * (σ * b) := mul_le_mul_of_nonneg_right ε2 (by positivity)
          _ = G / 4 * ((w₀ * σ) * b) := by ring
          _ ≤ G / 4 * (σ ^ 2 * b) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 b0) (by positivity)
      have e9 := mul_le_mul_of_nonneg_left e7 wb
      have e10 : ε * (σ ^ 2 * b) ≤ G / 4 * (σ ^ 2 * b) := mul_le_mul_of_nonneg_right εG wb
      have e11 : 0 ≤ ε * (2 + A) * δ := by positivity
      have e12 : 0 ≤ G / 4 * (σ ^ 2 * b) := by positivity
      linarith

/-- Off the case of large `Y` the bracket is bounded below. -/
theorem bracket {γ Λ k A w₀ ε δ b σ q t D : ℝ} (hγ : 0 < γ) (hΛ : 0 < Λ) (hk : 3 ≤ k) (A1 : 1 ≤ A)
    (hw₀ : w₀ = exp (-(Λ * (4 * A + 8)))) (εG : ε ≤ γ * (w₀ / (Λ * (4 * A + 8) + 2)) / 4) (hq : |q| ≤ ε) (δ0 : 0 < δ)
    (b1 : b ≤ 1) (w2 : σ ^ 2 ≤ 1) (D0 : 0 < D) (ht : t ≤ (4 * A + 8) * b) (he : exp (-(Λ * t)) ≤ σ ^ 2)
    (hD : D = 1 + δ - σ ^ 2 * (1 - b)) (hb : δ ≤ b) : w₀ ≤ σ ^ 2 ∧
      3 / 4 * (γ * (w₀ / (Λ * (4 * A + 8) + 2))) ≤ q + γ * (k - 3 * (1 - b)) + γ * (σ ^ 2 * (1 - b) * b / D) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 4 * A + 8 := ⟨_, rfl⟩
  rw [← hB] at hw₀ εG ht ⊢
  have bp : 0 < b := lt_of_lt_of_le δ0 hb
  have B0 : 0 < B := by rw [hB]; linarith
  have ΛB : 0 < Λ * B := mul_pos hΛ B0
  have w₀0 : 0 < w₀ := by rw [hw₀]; exact exp_pos _
  have w₀1 : w₀ ≤ 1 := by rw [hw₀, exp_le_one_iff]; linarith
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = w₀ / (Λ * B + 2) := ⟨_, rfl⟩
  have t₀0 : 0 < t₀ := by rw [ht₀]; positivity
  have t₀1 : t₀ ≤ 1 := by rw [ht₀, div_le_one (by linarith)]; linarith
  have a0 : 0 ≤ 1 - b := by linarith
  have e1 : Λ * t ≤ Λ * (B * b) := mul_le_mul_of_nonneg_left ht hΛ.le
  have e2 : Λ * (B * b) ≤ Λ * B := by
    have := mul_le_mul_of_nonneg_left b1 ΛB.le
    linarith
  have e3 : w₀ ≤ σ ^ 2 := by
    refine le_trans ?_ he
    rw [hw₀, exp_le_exp]; linarith
  refine ⟨e3, ?_⟩
  have e4 : 1 - σ ^ 2 ≤ Λ * B * b := by
    have := add_one_le_exp (-(Λ * t))
    linarith
  have e5 : D ≤ (Λ * B + 2) * b := by
    have := mul_le_mul_of_nonneg_right w2 bp.le
    rw [hD]; linarith
  have e6 : t₀ * (1 - b) ≤ σ ^ 2 * (1 - b) * b / D := by
    rw [le_div_iff₀ D0, ht₀]
    calc w₀ / (Λ * B + 2) * (1 - b) * D ≤ w₀ / (Λ * B + 2) * (1 - b) * ((Λ * B + 2) * b) :=
          mul_le_mul_of_nonneg_left e5 (by positivity)
      _ = w₀ * ((1 - b) * b) := by field_simp
      _ ≤ σ ^ 2 * ((1 - b) * b) := mul_le_mul_of_nonneg_right e3 (by positivity)
      _ = _ := by ring
  rw [← ht₀] at εG ⊢
  have h2 := mul_le_mul_of_nonneg_left e6 hγ.le
  have h3 : γ * (t₀ * b) ≤ γ * (3 * b) := mul_le_mul_of_nonneg_left (by nlinarith) hγ.le
  have h4 : 0 ≤ γ * (k - 3) := mul_nonneg hγ.le (by linarith)
  have h5 := (abs_le.mp hq).1
  linarith

/-- The generator on the test function is positive off the manifold, up to an error of the order of the regularization `δ`. -/
theorem rank3 {γ ω Λ k δ b σ ν Y q y D : ℝ} (hγ : 0 < γ) (hω : 0 < ω) (hΛ : 0 < Λ) (hk : 3 ≤ k) (δ0 : 0 < δ)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) (σ0 : 0 < σ) (σ1 : σ ≤ 1) (hq : |q| ≤ kap γ ω Λ k) (y0 : 0 ≤ y) (hν : ν ^ 2 ≤ b * y)
    (hY : ω ^ 2 * y ≤ Y) (hw : σ ^ 2 * (ω ^ 2 * y) ≤ 1 - σ ^ 2) (he : exp (-(Λ * (ω ^ 2 * y))) ≤ σ ^ 2)
    (hD : D = 1 + δ - σ ^ 2 * (1 - b)) :
    kap γ ω Λ k * (σ ^ 2 * b) - kap γ ω Λ k * (2 + aa γ ω k) * δ ≤
      σ ^ 2 * b * (q + γ * (k - 3 * (1 - b)) + γ * (σ ^ 2 * (1 - b) * b / D)) + kap γ ω Λ k * σ *
        (Y - b + (q + γ * (k - 2 * (1 - b))) * ν) - kap γ ω Λ k * (σ ^ 2 * b) * (σ * ν / D) *
          (q + γ * (k - 5 * (1 - b)) + 3 * γ * (σ ^ 2 * (1 - b) * b / D)) := by
  have k0 : 0 ≤ k := by linarith
  have ε0 := kap_pos hγ hω hΛ k0
  have A1 := one_le_aa hγ hω k0
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = exp (-(Λ * (4 * aa γ ω k + 8))) := ⟨_, rfl⟩
  have hB : 0 < Λ * (4 * aa γ ω k + 8) := mul_pos hΛ (by linarith)
  have w₀0 : 0 < w₀ := by rw [hw₀]; exact exp_pos _
  have w₀1 : w₀ ≤ 1 := by rw [hw₀, exp_le_one_iff]; linarith
  have eκ : kap γ ω Λ k * aa γ ω k = γ * (w₀ / (Λ * (4 * aa γ ω k + 8) + 2)) / 4 * w₀ := by
    rw [kap, ← hw₀]; field_simp
  have G0 : 0 < γ * (w₀ / (Λ * (4 * aa γ ω k + 8) + 2)) := by positivity
  have εG : kap γ ω Λ k ≤ γ * (w₀ / (Λ * (4 * aa γ ω k + 8) + 2)) / 4 := by
    calc kap γ ω Λ k ≤ kap γ ω Λ k * aa γ ω k := le_mul_of_one_le_right ε0.le A1
      _ = _ := eκ
      _ ≤ _ := mul_le_of_le_one_right (by positivity) w₀1
  have κγ : kap γ ω Λ k ≤ γ := by
    have h1 : w₀ / (Λ * (4 * aa γ ω k + 8) + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hγ.le
    linarith
  have w2 : σ ^ 2 ≤ 1 := by nlinarith
  have Y0 : 0 ≤ Y := le_trans (by positivity) hY
  have a0 : 0 ≤ 1 - b := by linarith
  have D0 : 0 < D := by rw [hD]; nlinarith [mul_nonneg (sub_nonneg.mpr w2) a0]
  have T0 : 0 ≤ σ ^ 2 * (1 - b) * b / D := by positivity
  refine le_trans ?_ (lower hγ hω hk κγ ε0 δ0 b0 b1 σ0 σ1 hq y0 hν hY hw hD)
  refine cases A1 ε0 εG eκ.le δ0 b0 σ0 σ1 Y0 ?_ fun h1 h2 =>
    bracket hγ hΛ hk A1 hw₀ εG hq δ0 b1 w2 D0 (hY.trans h1.le) he hD h2
  have p1 : 0 ≤ γ * (k - 3 * (1 - b)) := mul_nonneg hγ.le (by linarith)
  have p2 := mul_nonneg hγ.le T0
  have p3 := (abs_le.mp hq).1
  linarith

end RTS.RankReal
