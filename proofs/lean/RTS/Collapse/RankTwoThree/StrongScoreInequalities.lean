import RTS.Collapse.RankTwoThree.SecondOrderCalculus

/-!
# The real inequalities for noise of rank `k ≥ 3` and an unbounded data score (paper: `res:collapse-three`)

All quantities are in units of `γ`. At a point, `Sd = c |s_data| / γ`, `Sn = c |s_null| / γ`, `qd = c u·s_data / γ`, `qn = c u·s_null / γ`,
`hd` and `hn` are `c / γ²` times the quadratic forms of the derivatives of the scores in the direction `u`, `Pd` and `Pn` are `c` times the
potentials minus their minima, `b = |P_{V^⊥} u|²`, `ε = √(c M) / γ` and `Λ = M / m`.

* `uu`, `ll`: the function `U = k P_n - q_n + b (1 - κ q_d ν)` and `𝓛 U / γ`.
* `low`, `up`: `(k P_n + b) / 4 ≤ U ≤ 2 (k P_n + b)`.
* `regI`: near the minimum the generator on `log U` is negative. `regII`: elsewhere `𝓛 U ≤ 120 γ Q U`, `Q = S² / (S + 2)`.
-/

namespace RTS.RankStrongReal

/-- The relations between the quantities at a point, in units of `γ`. -/
structure Pt (k Λ ε b qd qn hd hn Sd Sn Pd Pn : ℝ) : Prop where
  hk : 3 ≤ k
  hΛ : 1 ≤ Λ
  ε0 : 0 < ε
  small : 10 ^ 5 * (k * Λ ^ 2) ^ 2 * ε ≤ 1
  b0 : 0 ≤ b
  b1 : b ≤ 1
  Sd0 : 0 ≤ Sd
  Sn0 : 0 ≤ Sn
  cd : qd ^ 2 ≤ Sd ^ 2 * (1 - b)
  cn : qn ^ 2 ≤ Sn ^ 2 * b
  hd' : |hd| ≤ ε ^ 2 * (1 - b)
  hn' : |hn| ≤ ε ^ 2 * b
  d1 : Sd ^ 2 ≤ 2 * Λ * ε ^ 2 * Pd
  d2 : 2 * ε ^ 2 * Pd ≤ Λ ^ 2 * Sd ^ 2
  n1 : Sn ^ 2 ≤ 2 * Λ * ε ^ 2 * Pn
  n2 : 2 * ε ^ 2 * Pn ≤ Λ ^ 2 * Sn ^ 2

/-- The quadratic form of the noise: `(A₁, B₁)` and `(A₂, B₂)` are the coefficients of `P_V s` and `P_V u`. -/
def gq (S2 qd a A₁ B₁ A₂ B₂ : ℝ) : ℝ := A₁ * A₂ * S2 + (A₁ * B₂ + A₂ * B₁) * qd + B₁ * B₂ * a

/-- `U = k P_n - q_n + b (1 - κ q_d ν)`. -/
def uu (k κ b qd qn Pn ν : ℝ) : ℝ := k * Pn - qn + b * (1 - κ * (qd * ν))

/-- `𝓛 U / γ`, where `l` is `u·∇ν / γ`. -/
def ll (k κ b qd qn hd hn Sd Sn ν l : ℝ) : ℝ :=
  -Sn ^ 2 + qn ^ 2 + qd * qn - hn - 2 * b * qd * (1 - ν) - 2 * b * (k - 3) - 6 * b ^ 2 + 12 * κ * ν * b ^ 2 * qd -
    κ * ν * (b * (Sd ^ 2 + hd - 3 * (qd + qn) * qd) + 2 * qn * qd) - κ * b * (qd * l)

theorem gq_nonneg {S2 qd a : ℝ} (hS : 0 ≤ S2) (ha : 0 ≤ a) (h : qd ^ 2 ≤ S2 * a) (A B : ℝ) : 0 ≤ gq S2 qd a A B A B := by
  rw [gq]
  rcases eq_or_lt_of_le hS with h0 | h0
  · have h1 : qd = 0 := by rw [← h0, zero_mul] at h; exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h (sq_nonneg _))
    rw [← h0, h1]; nlinarith [mul_nonneg (sq_nonneg B) ha]
  · have h1 : 0 ≤ S2 * (A * A * S2 + (A * B + A * B) * qd + B * B * a) := by
      nlinarith [sq_nonneg (A * S2 + B * qd), mul_nonneg (sq_nonneg B) (sub_nonneg.mpr h)]
    exact nonneg_of_mul_nonneg_right h1 h0

/-- Cauchy–Schwarz for the quadratic form. -/
theorem gq_cs {S2 qd a : ℝ} (h : qd ^ 2 ≤ S2 * a) (A B A' B' : ℝ) :
    gq S2 qd a A B A' B' ^ 2 ≤ gq S2 qd a A B A B * gq S2 qd a A' B' A' B' := by
  have e : gq S2 qd a A B A B * gq S2 qd a A' B' A' B' - gq S2 qd a A B A' B' ^ 2 =
      (S2 * a - qd ^ 2) * (A * B' - A' * B) ^ 2 := by rw [gq, gq, gq]; ring
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (A * B' - A' * B))]

/-- `(A, B)² ≤ 2 A² S² + 2 B² a`. -/
theorem gq_le {S2 qd a : ℝ} (hS : 0 ≤ S2) (ha : 0 ≤ a) (h : qd ^ 2 ≤ S2 * a) (A B : ℝ) :
    gq S2 qd a A B A B ≤ 2 * (A ^ 2 * S2) + 2 * (B ^ 2 * a) := by
  have := gq_nonneg hS ha h A (-B)
  rw [gq] at this ⊢; nlinarith

section
variable {k Λ ε b qd qn hd hn Sd Sn Pd Pn : ℝ}

theorem Pt.y3 (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) : 3 ≤ k * Λ ^ 2 := by
  have := one_le_pow₀ (n := 2) h.hΛ
  nlinarith [h.hk]

/-- Bounds that follow from the smallness of `ε`. -/
theorem Pt.eps (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) :
    3 * 10 ^ 5 * (k * Λ ^ 2) * ε ≤ 1 ∧ 9 * 10 ^ 5 * ε ≤ 1 ∧ 3 * 10 ^ 5 * (k * Λ) * ε ≤ 1 := by
  have y := h.y3
  have e0 := h.ε0
  have h1 : 3 * (k * Λ ^ 2) ≤ (k * Λ ^ 2) ^ 2 := by nlinarith
  have h2 : 3 * 10 ^ 5 * (k * Λ ^ 2) * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 e0.le
    linarith [h.small]
  refine ⟨h2, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right y e0.le
    linarith
  · have h3 : k * Λ ≤ k * Λ ^ 2 := by nlinarith [h.hk, h.hΛ, mul_nonneg (by linarith [h.hk] : (0:ℝ) ≤ k) (by linarith [h.hΛ] : (0:ℝ) ≤ Λ)]
    have := mul_le_mul_of_nonneg_right h3 e0.le
    linarith

theorem Pt.pn0 (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) : 0 ≤ Pn := by
  have h1 : 0 ≤ 2 * Λ * ε ^ 2 * Pn := (sq_nonneg _).trans h.n1
  have h2 : 0 < 2 * Λ * ε ^ 2 := by have := h.hΛ; have := h.ε0; positivity
  exact nonneg_of_mul_nonneg_right h1 h2

theorem Pt.pd0 (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) : 0 ≤ Pd := by
  have h1 : 0 ≤ 2 * Λ * ε ^ 2 * Pd := (sq_nonneg _).trans h.d1
  have h2 : 0 < 2 * Λ * ε ^ 2 := by have := h.hΛ; have := h.ε0; positivity
  exact nonneg_of_mul_nonneg_right h1 h2

theorem Pt.sn (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) : Sn ^ 2 ≤ Pn / 4 := by
  obtain ⟨e1, e2, e3⟩ := h.eps
  have k0 := h.hk; have L := h.hΛ; have e0 := h.ε0
  have h1 : Λ * ε ≤ 1 := by
    have : Λ * ε ≤ (k * Λ) * ε := by
      have : Λ ≤ k * Λ := by nlinarith
      exact mul_le_mul_of_nonneg_right this e0.le
    nlinarith [mul_pos (by linarith : (0:ℝ) < k) (by linarith : (0:ℝ) < Λ)]
  have h2 : 2 * Λ * ε ^ 2 ≤ 1 / 4 := by nlinarith
  have := mul_le_mul_of_nonneg_right h2 h.pn0
  linarith [h.n1]

theorem Pt.qn_le (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) : |qn| ≤ (Pn + b) / 4 := by
  have h1 := h.sn; have h2 := h.cn; have b0 := h.b0; have p := h.pn0
  refine abs_le_of_sq_le_sq (h2.trans ?_) (by linarith)
  have := mul_le_mul_of_nonneg_right h1 b0
  nlinarith [sq_nonneg (Pn - b)]

theorem Pt.qd_le (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) : |qd| ≤ Sd := by
  refine abs_le_of_sq_le_sq (h.cd.trans ?_) h.Sd0
  nlinarith [mul_nonneg (sq_nonneg Sd) h.b0]

theorem Pt.qn_le' (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) : |qn| ≤ Sn := by
  refine abs_le_of_sq_le_sq (h.cn.trans ?_) h.Sn0
  nlinarith [mul_nonneg (sq_nonneg Sn) (sub_nonneg.mpr h.b1)]

/-- `|q| ≤ S`. -/
theorem Pt.q_le (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) : (qd + qn) ^ 2 ≤ Sd ^ 2 + Sn ^ 2 := by
  have h1 := h.cd; have h2 := h.cn; have b0 := h.b0; have b1 := h.b1
  have h3 : |qd * qn| ≤ (Sd ^ 2 * b + Sn ^ 2 * (1 - b)) / 2 := by
    refine abs_le_of_sq_le_sq ?_ (by nlinarith [mul_nonneg (sq_nonneg Sd) b0, mul_nonneg (sq_nonneg Sn) (sub_nonneg.mpr b1)])
    have h4 : (qd * qn) ^ 2 ≤ (Sd ^ 2 * (1 - b)) * (Sn ^ 2 * b) := by
      rw [mul_pow]; exact mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr b1))
    nlinarith [sq_nonneg (Sd ^ 2 * b - Sn ^ 2 * (1 - b))]
  nlinarith [(abs_le.mp h3).2]

variable {κ ν l : ℝ}

theorem nu_facts (n0 : 0 < ν) (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) (S0 : 0 ≤ Sd) :
    ν ≤ 1 ∧ Sd * ν ≤ 1 / 2 ∧ 1 - ν ≤ 4 * Sd ^ 2 * ν ^ 2 := by
  have h1 : ν ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg ν) (sq_nonneg Sd)]
  refine ⟨h1, ?_, by nlinarith⟩
  have : (Sd * ν) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [sq_nonneg ν]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq this (by norm_num))

theorem Pt.corr (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (n0 : 0 < ν)
    (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) : |κ * (qd * ν)| ≤ 1 / 2 := by
  obtain ⟨-, h2, -⟩ := nu_facts n0 n1 h.Sd0
  rw [abs_mul, abs_mul, abs_of_nonneg k0, abs_of_pos n0]
  have h3 : |qd| * ν ≤ 1 / 2 := (mul_le_mul_of_nonneg_right h.qd_le n0.le).trans h2
  nlinarith [mul_nonneg (abs_nonneg qd) n0.le]

/-- Bounds of `U`. -/
theorem Pt.low (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (n0 : 0 < ν)
    (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) : (k * Pn + b) / 4 ≤ uu k κ b qd qn Pn ν := by
  have h1 := abs_le.mp (h.corr k0 k1 n0 n1)
  have h2 := abs_le.mp h.qn_le
  have p := h.pn0
  rw [uu]
  nlinarith [mul_nonneg h.b0 (by linarith [h1.2] : 0 ≤ 1 / 2 - κ * (qd * ν)), mul_nonneg p (by linarith [h.hk] : 0 ≤ k - 3)]

theorem Pt.up (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (n0 : 0 < ν)
    (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) : uu k κ b qd qn Pn ν ≤ 2 * (k * Pn + b) := by
  have h1 := abs_le.mp (h.corr k0 k1 n0 n1)
  have h2 := abs_le.mp h.qn_le
  have p := h.pn0
  rw [uu]
  nlinarith [mul_nonneg h.b0 (by linarith [h1.1] : 0 ≤ 1 / 2 + κ * (qd * ν)), mul_nonneg p (by linarith [h.hk] : 0 ≤ k - 3)]

end

end RTS.RankStrongReal
