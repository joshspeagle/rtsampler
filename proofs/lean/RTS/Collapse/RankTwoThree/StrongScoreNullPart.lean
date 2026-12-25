import RTS.Collapse.RankTwoThree.StrongScoreInequalities

/-!
# The null part for noise of rank `k ≥ 3` and an unbounded data score (paper: `res:collapse-three`)

* `regI`: where `S² ≤ σ = ε / (32 k Λ)`, the generator on `U` satisfies `(𝓛U/γ + ρ U) U ≤ Γ(U, U) / (2γ)` with `ρ = ε² / (8 k Λ²)`, so
  that `𝓛` is negative on small powers of `U`.
* `regII`: where `S² ≥ σ`, `𝓛 U ≤ 120 γ Q U` with `Q = S² / (S + 2)`.
* `noise_uu`: `Γ(U, U) ≤ 900 γ U²`.
-/

namespace RTS.RankStrongNull

open RankStrongReal

variable {k Λ ε b qd qn hd hn Sd Sn Pd Pn κ ν l σ : ℝ}

/-- The terms of `𝓛 U / γ` that are treated in the same way in both regions. -/
theorem terms (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (n0 : 0 < ν)
    (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) (hl : |qd * l| ≤ ε ^ 2) :
    ll k κ b qd qn hd hn Sd Sn ν l ≤ -Sn ^ 2 + qn ^ 2 + |qd * qn| + 3 * ε ^ 2 * b + 2 * b * (Sd * (1 - ν)) - 6 * b ^ 2 +
      12 * b ^ 2 * (Sd * ν) + 3 * b * ν * |(qd + qn) * qd| := by
  obtain ⟨ν1, -, -⟩ := nu_facts n0 n1 h.Sd0
  have b0 := h.b0; have b1 := h.b1
  have κν : 0 ≤ κ * ν := mul_nonneg k0 n0.le
  have κν1 : κ * ν ≤ ν := by nlinarith
  have q1 := abs_le.mp h.qd_le
  have e2 : 0 ≤ ε ^ 2 := sq_nonneg _
  have t2 : (1 - 2 * (κ * ν)) * (qd * qn) ≤ |qd * qn| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have : |1 - 2 * (κ * ν)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (qd * qn)]
  have t3 : -hn ≤ ε ^ 2 * b := by linarith [(abs_le.mp h.hn').1]
  have t4 : -(2 * b * qd * (1 - ν)) ≤ 2 * b * (Sd * (1 - ν)) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith : -qd ≤ Sd) (sub_nonneg.mpr ν1)) b0
    linarith
  have t6 : 12 * κ * ν * b ^ 2 * qd ≤ 12 * b ^ 2 * (Sd * ν) := by
    have h1 : (κ * ν) * qd ≤ Sd * ν := by
      calc (κ * ν) * qd ≤ (κ * ν) * Sd := mul_le_mul_of_nonneg_left q1.2 κν
        _ ≤ ν * Sd := mul_le_mul_of_nonneg_right κν1 h.Sd0
        _ = Sd * ν := mul_comm _ _
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
    linarith
  have t7a : 0 ≤ κ * ν * (b * Sd ^ 2) := mul_nonneg κν (mul_nonneg b0 (sq_nonneg _))
  have t7b : -(κ * ν * (b * hd)) ≤ ε ^ 2 * b := by
    have h1 : -hd ≤ ε ^ 2 := by
      have h2 := (abs_le.mp h.hd').1
      nlinarith [mul_nonneg e2 b0]
    have h3 : (κ * ν * b) * (-hd) ≤ (κ * ν * b) * ε ^ 2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg κν b0)
    have h4 : (κ * ν) * (b * ε ^ 2) ≤ 1 * (b * ε ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg b0 e2)
    linarith
  have t7c : 3 * (κ * ν) * (b * ((qd + qn) * qd)) ≤ 3 * b * ν * |(qd + qn) * qd| := by
    have h1 : (κ * ν * b) * ((qd + qn) * qd) ≤ (κ * ν * b) * |(qd + qn) * qd| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg κν b0)
    have h2 : (κ * ν) * (b * |(qd + qn) * qd|) ≤ ν * (b * |(qd + qn) * qd|) :=
      mul_le_mul_of_nonneg_right κν1 (mul_nonneg b0 (abs_nonneg _))
    linarith
  have t8 : -(κ * b * (qd * l)) ≤ ε ^ 2 * b := by
    have h1 : -(qd * l) ≤ ε ^ 2 := by linarith [(abs_le.mp hl).1]
    have h2 : (κ * b) * (-(qd * l)) ≤ (κ * b) * ε ^ 2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg k0 b0)
    have h3 : κ * (b * ε ^ 2) ≤ 1 * (b * ε ^ 2) := mul_le_mul_of_nonneg_right k1 (mul_nonneg b0 e2)
    linarith
  have t5 : 0 ≤ 2 * b * (k - 3) := mul_nonneg (by linarith) (by linarith [h.hk])
  rw [ll]
  linarith

/-- The bound near the minimum. -/
theorem near (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (n0 : 0 < ν)
    (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) (hl : |qd * l| ≤ ε ^ 2) (hS : Sd ^ 2 + Sn ^ 2 ≤ σ) (σ1 : 480 * ε ^ 2 ≤ σ)
    (σ2 : σ ≤ 1 / 10 ^ 6) : ll k κ b qd qn hd hn Sd Sn ν l ≤ -(3 / 4) * Sn ^ 2 - 5 * b ^ 2 + 8 * σ * b := by
  obtain ⟨ν1, -, ν3⟩ := nu_facts n0 n1 h.Sd0
  have b0 := h.b0; have b1 := h.b1; have d0 := h.Sd0; have m0 := h.Sn0
  have s1 : Sd ≤ 1 / 12 := by
    have : Sd ^ 2 ≤ (1 / 12) ^ 2 := by nlinarith [sq_nonneg Sn]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq this (by norm_num))
  have t1 : qn ^ 2 ≤ σ * b := h.cn.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg Sd]) b0)
  have t2 : |qd * qn| ≤ Sn ^ 2 / 4 + Sd ^ 2 * b := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h4 : (qd * qn) ^ 2 ≤ Sd ^ 2 * (Sn ^ 2 * b) := by
      rw [mul_pow]
      refine mul_le_mul (h.cd.trans ?_) h.cn (sq_nonneg _) (sq_nonneg _)
      nlinarith [mul_nonneg (sq_nonneg Sd) b0]
    nlinarith [sq_nonneg (Sn ^ 2 / 4 - Sd ^ 2 * b)]
  have t4 : 2 * b * (Sd * (1 - ν)) ≤ b * Sd ^ 2 := by
    have h1 : 1 - ν ≤ 4 * Sd ^ 2 := ν3.trans (by
      have : ν ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg Sd])
    have h2 : Sd * (1 - ν) ≤ Sd * (4 * Sd ^ 2) := mul_le_mul_of_nonneg_left h1 d0
    have h3 : Sd * (4 * Sd ^ 2) ≤ Sd ^ 2 / 2 := by nlinarith [sq_nonneg Sd]
    have := mul_le_mul_of_nonneg_left (h2.trans h3) b0
    linarith
  have t6 : 12 * b ^ 2 * (Sd * ν) ≤ b ^ 2 := by
    have h1 : Sd * ν ≤ 1 / 12 := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
    linarith
  have t7 : 3 * b * ν * |(qd + qn) * qd| ≤ 3 * b * (Sd ^ 2 + Sd * Sn) := by
    have h1 : |(qd + qn) * qd| ≤ Sd ^ 2 + Sd * Sn := by
      rw [abs_mul]
      calc |qd + qn| * |qd| ≤ (Sd + Sn) * Sd :=
            mul_le_mul ((abs_add_le _ _).trans (add_le_add h.qd_le h.qn_le')) h.qd_le (abs_nonneg _) (by linarith)
        _ = _ := by ring
    have h2 : ν * |(qd + qn) * qd| ≤ 1 * (Sd ^ 2 + Sd * Sn) := mul_le_mul ν1 h1 (abs_nonneg _) zero_le_one
    have := mul_le_mul_of_nonneg_left h2 b0
    linarith
  have t9 : b * (Sd ^ 2 + b * 0 + Sd ^ 2 + 3 * (Sd ^ 2 + Sd * Sn)) ≤ b * (13 / 2 * σ) := by
    refine mul_le_mul_of_nonneg_left ?_ b0
    nlinarith [sq_nonneg (Sd - Sn), sq_nonneg Sn]
  have t10 : 3 * ε ^ 2 * b ≤ σ / 2 * b := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ε]) b0
  have := terms h k0 k1 n0 n1 hl
  linarith

/-- The choice of `σ`. -/
theorem sigma (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (hσ : σ * (32 * (k * Λ)) = ε) :
    0 < σ ∧ 480 * ε ^ 2 ≤ σ ∧ σ ≤ 1 / 10 ^ 6 ∧ k * Λ ^ 2 * σ ^ 2 ≤ ε ^ 2 / 3072 := by
  obtain ⟨e1, e2, e3⟩ := h.eps
  have e0 := h.ε0
  have kΛ : 3 ≤ k * Λ := by nlinarith [h.hk, h.hΛ]
  have σ0 : 0 < σ := by
    by_contra h1
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h1) (by linarith : 0 ≤ 32 * (k * Λ))
    linarith
  refine ⟨σ0, ?_, ?_, ?_⟩
  · -- `480 ε² = 480 ε σ 32 k Λ`
    have h1 : ε ^ 2 = σ * (32 * (k * Λ) * ε) := by nlinarith
    have h2 : 32 * (k * Λ) * ε ≤ 32 / (3 * 10 ^ 5) := by linarith
    have := mul_le_mul_of_nonneg_left h2 σ0.le
    rw [h1]; linarith
  · nlinarith
  · have h1 : ε ^ 2 = 1024 * (k * (k * Λ ^ 2 * σ ^ 2)) := by rw [← hσ]; ring
    have h2 : 0 ≤ k * Λ ^ 2 * σ ^ 2 := by have := h.hk; positivity
    have := mul_le_mul_of_nonneg_right h.hk h2
    linarith

/-- The sum of the generator and `ρ U` near the minimum. -/
theorem tot (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (n0 : 0 < ν)
    (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) (hl : |qd * l| ≤ ε ^ 2) (hσ : σ * (32 * (k * Λ)) = ε) (hS : Sd ^ 2 + Sn ^ 2 ≤ σ)
    {ρ : ℝ} (hρ : ρ * (8 * (k * Λ ^ 2)) = ε ^ 2) :
    ll k κ b qd qn hd hn Sd Sn ν l + ρ * uu k κ b qd qn Pn ν ≤ -(5 / 8) * Sn ^ 2 - 5 * b ^ 2 + 9 * σ * b := by
  obtain ⟨σ0, σ1, σ2, -⟩ := sigma h hσ
  have b0 := h.b0; have y := h.y3
  have ρ0 : 0 < ρ := by
    by_contra h1
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h1) (by linarith : 0 ≤ 8 * (k * Λ ^ 2))
    have : 0 < ε ^ 2 := by have := h.ε0; positivity
    linarith
  have m := near h k0 k1 n0 n1 hl hS σ1 σ2
  have h1 : ρ * (2 * (k * Pn)) ≤ Sn ^ 2 / 8 := by
    have h2 : ρ * (8 * (k * Λ ^ 2)) * Pn ≤ Λ ^ 2 * Sn ^ 2 / 2 := by rw [hρ]; linarith [h.n2]
    have L : 0 < Λ ^ 2 := by have := h.hΛ; positivity
    have h3 : Λ ^ 2 * (ρ * (8 * k) * Pn) ≤ Λ ^ 2 * (Sn ^ 2 / 2) := by linarith
    have := le_of_mul_le_mul_left h3 L
    linarith
  have h2 : ρ * 2 ≤ σ := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 b0
  have h4 := mul_le_mul_of_nonneg_left (h.up k0 k1 n0 n1) ρ0.le
  linarith

/-- The noise on `U` where `b` and `q_n` are small. -/
theorem noise_low (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (n0 : 0 < ν)
    (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) (c1 : Sn ^ 2 ≤ b / 256) (c2 : b ≤ 1 / 100) (s1 : Sd ≤ 1 / 100) :
    b ^ 2 ≤ gq (Sd ^ 2) qd (1 - b) (-(κ * b * ν)) (qn - 2 * b + 3 * κ * b * (qd * ν)) (-(κ * b * ν))
          (qn - 2 * b + 3 * κ * b * (qd * ν)) / 2 := by
  obtain ⟨ν1, -, -⟩ := nu_facts n0 n1 h.Sd0
  have b0 := h.b0
  have q1 : |qn| ≤ b / 16 := by
    refine abs_le_of_sq_le_sq (h.cn.trans ?_) (by linarith)
    have := mul_le_mul_of_nonneg_right c1 b0
    linarith
  have q2 : |κ * (qd * ν)| ≤ 1 / 100 := by
    rw [abs_mul, abs_mul, abs_of_nonneg k0, abs_of_pos n0]
    have h3 : |qd| * ν ≤ 1 / 100 * 1 := mul_le_mul (h.qd_le.trans s1) ν1 n0.le (by norm_num)
    have h4 : κ * (|qd| * ν) ≤ 1 * (|qd| * ν) := mul_le_mul_of_nonneg_right k1 (mul_nonneg (abs_nonneg _) n0.le)
    linarith
  have q3 := abs_le.mp q1
  have q4 := abs_le.mp q2
  obtain ⟨B, hB⟩ : ∃ B, B = qn - 2 * b + 3 * κ * b * (qd * ν) := ⟨_, rfl⟩
  have w1 := mul_le_mul_of_nonneg_left q4.2 b0
  have w2 := mul_le_mul_of_nonneg_left q4.1 b0
  have B1 : B ≤ -(3 / 2) * b := by rw [hB]; linarith
  have B2 : -(5 / 2) * b ≤ B := by rw [hB]; linarith
  have g1 : (9 / 4) * b ^ 2 ≤ B ^ 2 := by nlinarith
  have g2 : B ^ 2 * (99 / 100) ≤ B ^ 2 * (1 - b) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have g3 : |b * (κ * (qd * ν)) * B| ≤ b * (1 / 100) * (5 / 2 * b) := by
    rw [abs_mul, abs_mul, abs_of_nonneg b0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left q2 b0) (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
  have g4 : gq (Sd ^ 2) qd (1 - b) (-(κ * b * ν)) B (-(κ * b * ν)) B =
      (κ * b * ν * Sd) ^ 2 - 2 * (b * (κ * (qd * ν)) * B) + B ^ 2 * (1 - b) := by rw [gq]; ring
  rw [← hB, g4]
  linarith [sq_nonneg (κ * b * ν * Sd), (abs_le.mp g3).2, sq_nonneg b]

/-- **Region near the minimum.** -/
theorem regI (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (n0 : 0 < ν)
    (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) (hl : |qd * l| ≤ ε ^ 2) (hσ : σ * (32 * (k * Λ)) = ε) (hS : Sd ^ 2 + Sn ^ 2 ≤ σ)
    {ρ : ℝ} (hρ : ρ * (8 * (k * Λ ^ 2)) = ε ^ 2) :
    ll k κ b qd qn hd hn Sd Sn ν l + ρ * uu k κ b qd qn Pn ν ≤ b ∧
      (ll k κ b qd qn hd hn Sd Sn ν l + ρ * uu k κ b qd qn Pn ν) * uu k κ b qd qn Pn ν ≤
        gq (Sd ^ 2) qd (1 - b) (-(κ * b * ν)) (qn - 2 * b + 3 * κ * b * (qd * ν)) (-(κ * b * ν))
          (qn - 2 * b + 3 * κ * b * (qd * ν)) / 2 := by
  obtain ⟨σ0, σ1, σ2, σ3⟩ := sigma h hσ
  have T := tot h k0 k1 n0 n1 hl hσ hS hρ
  have b0 := h.b0; have b1 := h.b1; have y := h.y3; have p := h.pn0; have e0 := h.ε0; have k3 := h.hk
  have u1 := h.up k0 k1 n0 n1
  have U0 : 0 ≤ uu k κ b qd qn Pn ν := le_trans (by positivity) (h.low k0 k1 n0 n1)
  have G0 := gq_nonneg (sq_nonneg Sd) (sub_nonneg.mpr b1) h.cd (-(κ * b * ν)) (qn - 2 * b + 3 * κ * b * (qd * ν))
  have low := noise_low h k0 k1 n0 n1
  generalize gq (Sd ^ 2) qd (1 - b) (-(κ * b * ν)) (qn - 2 * b + 3 * κ * b * (qd * ν)) (-(κ * b * ν))
          (qn - 2 * b + 3 * κ * b * (qd * ν)) = G at *
  generalize uu k κ b qd qn Pn ν = U at *
  generalize ll k κ b qd qn hd hn Sd Sn ν l + ρ * U = L at *
  have σb : 0 ≤ σ * b := mul_nonneg σ0.le b0
  constructor
  · have : 9 * σ * b ≤ 1 * b := mul_le_mul_of_nonneg_right (by linarith) b0
    linarith [sq_nonneg Sn, sq_nonneg b]
  · rcases le_total (9 * σ * b) (5 / 8 * Sn ^ 2 + 5 * b ^ 2) with c | c
    · have h1 := mul_nonpos_of_nonpos_of_nonneg (by linarith : L ≤ 0) U0
      linarith
    · -- here `S_n² ≤ 16 σ b` and `b ≤ 2 σ`
      have c1 : Sn ^ 2 ≤ 16 * (σ * b) := by linarith [sq_nonneg b]
      have c2 : b * b ≤ b * (1 / 100) := by
        have : σ * b ≤ 1 / 10 ^ 6 * b := mul_le_mul_of_nonneg_right σ2 b0
        linarith [sq_nonneg Sn, (by ring : b ^ 2 = b * b)]
      rcases eq_or_lt_of_le b0 with h0 | h0
      · have s0 : Sn ^ 2 ≤ 0 := by rw [← h0] at c1; linarith
        have h1 : L ≤ 0 := by rw [← h0] at T; linarith [sq_nonneg Sn]
        have := mul_nonpos_of_nonpos_of_nonneg h1 U0
        linarith
      have c3 : b ≤ 1 / 100 := le_of_mul_le_mul_left c2 h0
      have s1 : Sd ≤ 1 / 100 := by
        have : Sd ^ 2 ≤ (1 / 100) ^ 2 := by linarith [sq_nonneg Sn]
        exact (le_abs_self _).trans (abs_le_of_sq_le_sq this (by norm_num))
      have c4 : Sn ^ 2 ≤ b / 256 := by
        have : σ * b ≤ 1 / 10 ^ 6 * b := mul_le_mul_of_nonneg_right σ2 b0
        linarith
      refine le_trans ?_ (low c4 c3 s1)
      -- the size of `U`
      have v1 : ε ^ 2 * U ≤ 17 * (k * Λ ^ 2 * σ) * b := by
        have h1 := mul_le_mul_of_nonneg_left u1 (sq_nonneg ε)
        have h2 : k * (2 * ε ^ 2 * Pn) ≤ k * (Λ ^ 2 * (16 * (σ * b))) :=
          mul_le_mul_of_nonneg_left (h.n2.trans (mul_le_mul_of_nonneg_left c1 (sq_nonneg _))) (by linarith)
        have h4 : σ ≤ k * Λ ^ 2 * σ := le_mul_of_one_le_left σ0.le (by linarith)
        have h3 : 2 * ε ^ 2 * b ≤ (k * Λ ^ 2 * σ) * b := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ε]) b0
        linarith
      have v2 : L * U ≤ 9 * (σ * b) * U := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg Sn, sq_nonneg b]) U0
      have v3 : ε ^ 2 * (9 * (σ * b) * U) ≤ ε ^ 2 * b ^ 2 := by
        have h1 : 9 * (σ * b) * (ε ^ 2 * U) ≤ 9 * (σ * b) * (17 * (k * Λ ^ 2 * σ) * b) :=
          mul_le_mul_of_nonneg_left v1 (by linarith)
        have h2 : 153 * (k * Λ ^ 2 * σ ^ 2) * b ^ 2 ≤ ε ^ 2 * b ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ε]) (sq_nonneg b)
        linarith
      exact v2.trans (le_of_mul_le_mul_left v3 (by positivity))

theorem far_small (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (n0 : 0 < ν)
    (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) (hl : |qd * l| ≤ ε ^ 2) {S Q : ℝ} (S0 : 0 ≤ S) (hS : S ^ 2 = Sd ^ 2 + Sn ^ 2)
    (hQ : Q * (S + 2) = S ^ 2) (σ1 : 480 * ε ^ 2 ≤ S ^ 2) (c : S ≤ 1) :
    ll k κ b qd qn hd hn Sd Sn ν l ≤ 30 * Q * (k * Pn + b) := by
  obtain ⟨ν1, ν2, ν3⟩ := nu_facts n0 n1 h.Sd0
  have b0 := h.b0; have b1 := h.b1; have p := h.pn0; have d0 := h.Sd0; have k3 := h.hk
  have u0 := h.low k0 k1 n0 n1
  have Q0 : 0 ≤ Q := by
    by_contra h1
    have := mul_neg_of_neg_of_pos (not_le.mp h1) (by linarith : 0 < S + 2)
    nlinarith [sq_nonneg S]
  have Z0 : 0 ≤ k * Pn + b := by positivity
  have sd : Sd ≤ S := (le_abs_self _).trans (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg Sn]) S0)
  have q1 : |qd + qn| ≤ S := abs_le_of_sq_le_sq (h.q_le.trans hS.ge) S0
  have t6 : 12 * b ^ 2 * (Sd * ν) ≤ 6 * b ^ 2 := by
    have := mul_le_mul_of_nonneg_left ν2 (sq_nonneg b)
    linarith
  have t7 : ν * |(qd + qn) * qd| ≤ S * (Sd * ν) := by
    rw [abs_mul]
    have h1 : |qd + qn| * |qd| ≤ S * Sd := mul_le_mul q1 h.qd_le (abs_nonneg _) S0
    have := mul_le_mul_of_nonneg_left h1 n0.le
    linarith
  have T := terms h k0 k1 n0 n1 hl
  have t1 : qn ^ 2 ≤ Sn ^ 2 * b := h.cn
  have bp : 0 ≤ Q * (k * Pn) := by positivity
  have hQ3 : S ^ 2 ≤ 3 * Q := by nlinarith
  have t2 : |qd * qn| ≤ Sn ^ 2 + Sd ^ 2 * b := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h4 : (qd * qn) ^ 2 ≤ Sd ^ 2 * (Sn ^ 2 * b) := by
      rw [mul_pow]
      refine mul_le_mul (h.cd.trans ?_) h.cn (sq_nonneg _) (sq_nonneg _)
      nlinarith [mul_nonneg (sq_nonneg Sd) b0]
    nlinarith [sq_nonneg (Sn ^ 2 - Sd ^ 2 * b), mul_nonneg (sq_nonneg Sn) (mul_nonneg (sq_nonneg Sd) b0)]
  have t4 : 2 * b * (Sd * (1 - ν)) ≤ 4 * b * S ^ 2 := by
    have h1 : 1 - ν ≤ 2 * Sd := by nlinarith
    have h2 : Sd * (1 - ν) ≤ Sd * (2 * Sd) := mul_le_mul_of_nonneg_left h1 d0
    have h3 : Sd * (2 * Sd) ≤ 2 * S ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left (h2.trans h3) b0
    linarith
  have t8 : 3 * b * ν * |(qd + qn) * qd| ≤ 3 * b * S ^ 2 := by
    have h1 : S * (Sd * ν) ≤ S * S := mul_le_mul_of_nonneg_left (by nlinarith) S0
    have := mul_le_mul_of_nonneg_left (t7.trans h1) b0
    nlinarith
  have t9 : 3 * ε ^ 2 * b ≤ S ^ 2 * b := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) b0
  have t10 : (Sd ^ 2 + Sn ^ 2) * b = S ^ 2 * b := by rw [hS]
  have t11 : S ^ 2 * b ≤ 3 * Q * b := mul_le_mul_of_nonneg_right hQ3 b0
  have t12 : 27 * Q * b ≤ 30 * Q * (k * Pn + b) := by linarith [mul_nonneg Q0 b0]
  linarith

theorem far_large (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (n0 : 0 < ν)
    (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) (hl : |qd * l| ≤ ε ^ 2) {S Q : ℝ} (S0 : 0 ≤ S) (hS : S ^ 2 = Sd ^ 2 + Sn ^ 2)
    (hQ : Q * (S + 2) = S ^ 2) (σ1 : 480 * ε ^ 2 ≤ S ^ 2) (c : 1 ≤ S) :
    ll k κ b qd qn hd hn Sd Sn ν l ≤ 30 * Q * (k * Pn + b) := by
  obtain ⟨ν1, ν2, ν3⟩ := nu_facts n0 n1 h.Sd0
  have b0 := h.b0; have b1 := h.b1; have p := h.pn0; have d0 := h.Sd0; have k3 := h.hk
  have u0 := h.low k0 k1 n0 n1
  have Q0 : 0 ≤ Q := by
    by_contra h1
    have := mul_neg_of_neg_of_pos (not_le.mp h1) (by linarith : 0 < S + 2)
    nlinarith [sq_nonneg S]
  have Z0 : 0 ≤ k * Pn + b := by positivity
  have sd : Sd ≤ S := (le_abs_self _).trans (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg Sn]) S0)
  have q1 : |qd + qn| ≤ S := abs_le_of_sq_le_sq (h.q_le.trans hS.ge) S0
  have t6 : 12 * b ^ 2 * (Sd * ν) ≤ 6 * b ^ 2 := by
    have := mul_le_mul_of_nonneg_left ν2 (sq_nonneg b)
    linarith
  have t7 : ν * |(qd + qn) * qd| ≤ S * (Sd * ν) := by
    rw [abs_mul]
    have h1 : |qd + qn| * |qd| ≤ S * Sd := mul_le_mul q1 h.qd_le (abs_nonneg _) S0
    have := mul_le_mul_of_nonneg_left h1 n0.le
    linarith
  have T := terms h k0 k1 n0 n1 hl
  have t1 : qn ^ 2 ≤ Sn ^ 2 * b := h.cn
  have bp : 0 ≤ Q * (k * Pn) := by positivity
  have hQ3 : S ≤ 3 * Q := by nlinarith
  have z1 : S * (k * Pn + b) ≤ 3 * Q * (k * Pn + b) := mul_le_mul_of_nonneg_right hQ3 Z0
  have t2 : |qd * qn| ≤ S * (k * Pn + b) := by
    rw [abs_mul]
    refine mul_le_mul (h.qd_le.trans sd) (h.qn_le.trans ?_) (abs_nonneg _) S0
    nlinarith
  have t4 : 2 * b * (Sd * (1 - ν)) ≤ 2 * (S * b) := by
    have h2 : Sd * (1 - ν) ≤ S * 1 := mul_le_mul sd (by linarith) (by linarith) S0
    have := mul_le_mul_of_nonneg_left h2 b0
    linarith
  have t8 : 3 * b * ν * |(qd + qn) * qd| ≤ 3 / 2 * (S * b) := by
    have h1 : S * (Sd * ν) ≤ S * (1 / 2) := mul_le_mul_of_nonneg_left ν2 S0
    have := mul_le_mul_of_nonneg_left (t7.trans h1) b0
    linarith
  have t9 : 3 * ε ^ 2 * b ≤ S * b := by
    obtain ⟨-, e2, -⟩ := h.eps
    have e0 := h.ε0
    exact mul_le_mul_of_nonneg_right (by nlinarith) b0
  have t10 : S * b ≤ S * (k * Pn + b) := mul_le_mul_of_nonneg_left (by nlinarith) S0
  have t11 : Sn ^ 2 * b ≤ Sn ^ 2 := by nlinarith [sq_nonneg Sn]
  linarith [mul_nonneg Q0 b0]

/-- **Region away from the minimum.** -/
theorem regII (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (n0 : 0 < ν)
    (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) (hl : |qd * l| ≤ ε ^ 2) {S Q : ℝ} (S0 : 0 ≤ S) (hS : S ^ 2 = Sd ^ 2 + Sn ^ 2)
    (hQ : Q * (S + 2) = S ^ 2) (σ1 : 480 * ε ^ 2 ≤ S ^ 2) :
    ll k κ b qd qn hd hn Sd Sn ν l ≤ 120 * Q * uu k κ b qd qn Pn ν := by
  have u0 := h.low k0 k1 n0 n1
  have Q0 : 0 ≤ Q := by
    by_contra h1
    have := mul_neg_of_neg_of_pos (not_le.mp h1) (by linarith : 0 < S + 2)
    nlinarith [sq_nonneg S]
  have qz : 30 * Q * (k * Pn + b) ≤ 120 * Q * uu k κ b qd qn Pn ν := by
    have := mul_le_mul_of_nonneg_left u0 (by linarith : 0 ≤ 120 * Q)
    linarith
  rcases le_total S 1 with c | c
  · exact (far_small h k0 k1 n0 n1 hl S0 hS hQ σ1 c).trans qz
  · exact (far_large h k0 k1 n0 n1 hl S0 hS hQ σ1 c).trans qz

/-- The size of the noise on `U`. -/
theorem noise_uu (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (n0 : 0 < ν)
    (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) :
    gq (Sd ^ 2) qd (1 - b) (-(κ * b * ν)) (qn - 2 * b + 3 * κ * b * (qd * ν)) (-(κ * b * ν))
          (qn - 2 * b + 3 * κ * b * (qd * ν)) ≤ (30 * uu k κ b qd qn Pn ν) ^ 2 := by
  obtain ⟨ν1, ν2, -⟩ := nu_facts n0 n1 h.Sd0
  have b0 := h.b0; have b1 := h.b1; have p := h.pn0; have d0 := h.Sd0; have k3 := h.hk
  have u0 := h.low k0 k1 n0 n1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = k * Pn + b := ⟨_, rfl⟩
  have kp : 0 ≤ k * Pn := by positivity
  have pk : 3 * Pn ≤ k * Pn := mul_le_mul_of_nonneg_right k3 p
  have q1 := abs_le.mp (h.corr k0 k1 n0 n1)
  have q2 := abs_le.mp h.qn_le
  have g := gq_le (sq_nonneg Sd) (sub_nonneg.mpr b1) h.cd (-(κ * b * ν)) (qn - 2 * b + 3 * κ * b * (qd * ν))
  have a1 : (-(κ * b * ν)) ^ 2 * Sd ^ 2 ≤ Z ^ 2 := by
    have h1 : κ * b * (Sd * ν) ≤ Z := by
      have h2 : κ * b ≤ 1 * b := mul_le_mul_of_nonneg_right k1 b0
      have h3 : κ * b * (Sd * ν) ≤ b * (1 / 2) := mul_le_mul (by linarith) ν2 (by positivity) b0
      rw [hZ]; linarith
    calc (-(κ * b * ν)) ^ 2 * Sd ^ 2 = (κ * b * (Sd * ν)) ^ 2 := by ring
      _ ≤ Z ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have a2 : (qn - 2 * b + 3 * κ * b * (qd * ν)) ^ 2 ≤ (4 * Z) ^ 2 := by
    refine sq_le_sq' ?_ ?_
    · have := mul_le_mul_of_nonneg_left q1.1 b0
      rw [hZ]; nlinarith
    · have := mul_le_mul_of_nonneg_left q1.2 b0
      rw [hZ]; nlinarith
  have a3 : (qn - 2 * b + 3 * κ * b * (qd * ν)) ^ 2 * (1 - b) ≤ (4 * Z) ^ 2 := by
    nlinarith [sq_nonneg (qn - 2 * b + 3 * κ * b * (qd * ν))]
  have a4 : Z ^ 2 ≤ (4 * uu k κ b qd qn Pn ν) ^ 2 :=
    pow_le_pow_left₀ (by rw [hZ]; positivity) (by rw [hZ]; linarith) 2
  nlinarith

end RTS.RankStrongNull
