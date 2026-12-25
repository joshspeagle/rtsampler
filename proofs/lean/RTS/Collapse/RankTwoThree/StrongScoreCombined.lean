import RTS.Collapse.RankTwoThree.StrongScoreNullPart
import RTS.Collapse.RankTwoThree.StrongScoreWeight
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The combined inequality for noise of rank `k ≥ 3` and an unbounded data score (paper: `res:collapse-three`)

With `β = ε² / 360`, `θ = 1/48`, `V = U + δ` and `e = η e^{θΨ}`, `star` bounds the generator on `V^β (1 + e)`: it is at most
`γ V^{β-1} (1 + e) (δ - (β ρ / 2) U)`. `weight`: the size of `e` in the two regions.
-/

namespace RTS.RankStrongStar

open RankStrongReal RankStrongNull RankStrongWeight

section scalar
variable {U δ ε k₁ e β ρ L G lp X S Q : ℝ}

/-- The combination near the minimum. -/
theorem starI (U0 : 0 ≤ U) (δ0 : 0 < δ) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (hk : 2 ≤ k₁) (e0 : 0 < e) (hβ : β = ε ^ 2 / 360)
    (G0 : 0 ≤ G) (hL : L + ρ * U ≤ 4 * U) (hG : (L + ρ * U) * U ≤ G / 2) (hp : k₁ * lp ≤ 2 * ε ^ 2 - Q / 20)
    (hX : k₁ * X ≤ 90 * (S + 1) * U) (S1 : S ≤ 1) (ρ0 : 0 ≤ ρ) (Q0 : 0 ≤ Q)
    (he : Q < 60 * ε ^ 2 → e * ε ^ 2 ≤ 8 * k₁ * β * ρ) :
    β * (1 + e) * (L - (1 - β) * G / (U + δ)) + (U + δ) * (e / 48) * lp + 2 * β * (e / 48) * X ≤
      (1 + e) * (-(β * ρ / 2) * U + δ) := by
  have k0 : 0 < k₁ := by linarith
  have V0 : 0 < U + δ := by linarith
  have e2 : 0 < ε ^ 2 := by positivity
  have e3 : ε ^ 2 ≤ 1 := by nlinarith
  have β0 : 0 < β := by rw [hβ]; positivity
  have β1 : β ≤ 1 / 360 := by rw [hβ]; linarith
  have a1 : L - (1 - β) * G / (U + δ) ≤ -(ρ * U) + 4 * δ := by
    have h1 : (L + ρ * U) * δ ≤ 4 * U * δ := mul_le_mul_of_nonneg_right hL δ0.le
    have h2 : G / 2 ≤ (1 - β) * G := by nlinarith
    have h3 : (L + ρ * U - 4 * δ) * (U + δ) ≤ (1 - β) * G := by nlinarith [sq_nonneg δ]
    have h4 : L + ρ * U - 4 * δ ≤ (1 - β) * G / (U + δ) := by rw [le_div_iff₀ V0]; exact h3
    linarith
  have a2 : k₁ * ((U + δ) * e * lp) ≤ e * (U * (2 * ε ^ 2 - Q / 20)) + e * (δ * (2 * ε ^ 2 - Q / 20)) := by
    have := mul_le_mul_of_nonneg_left hp (mul_nonneg V0.le e0.le)
    linarith
  have a3 : k₁ * (2 * β * e * X) ≤ e * (ε ^ 2 * U) := by
    have h1 := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 2 * β * e)
    have h2 : 180 * β * (S + 1) * U ≤ ε ^ 2 * U := by
      refine mul_le_mul_of_nonneg_right ?_ U0
      have : 180 * β * (S + 1) ≤ 180 * β * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [hβ] at this ⊢; linarith
    have := mul_le_mul_of_nonneg_left h2 e0.le
    linarith
  have a4 : e * (U * (3 * ε ^ 2 - Q / 20)) ≤ 24 * (k₁ * β * ρ) * U := by
    rcases lt_or_ge Q (60 * ε ^ 2) with c | c
    · have h1 := he c
      have h2 : U * (3 * ε ^ 2 - Q / 20) ≤ U * (3 * ε ^ 2) := mul_le_mul_of_nonneg_left (by linarith) U0
      have h3 := mul_le_mul_of_nonneg_left h2 e0.le
      have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 3 * U)
      linarith
    · have h2 : U * (3 * ε ^ 2 - Q / 20) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos U0 (by linarith)
      have h3 : 0 ≤ 24 * (k₁ * β * ρ) * U := by positivity
      have h4 := mul_nonpos_of_nonneg_of_nonpos e0.le h2
      linarith
  have a5 : k₁ * (β * (1 + e) * (L - (1 - β) * G / (U + δ))) ≤ k₁ * (β * (1 + e) * (-(ρ * U) + 4 * δ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 (by positivity)) k0.le
  have b1 : k₁ * (1 + e) * δ * β ≤ k₁ * (1 + e) * δ * (1 / 360) := mul_le_mul_of_nonneg_left β1 (by positivity)
  have b2 : 0 ≤ e * (δ * Q) := by positivity
  have b3 : e * δ * ε ^ 2 ≤ e * δ * 1 := mul_le_mul_of_nonneg_left e3 (by positivity)
  have b4 : e * δ * 2 ≤ e * δ * k₁ := mul_le_mul_of_nonneg_left hk (by positivity)
  have b5 : 0 ≤ k₁ * β * ρ * U * e := by positivity
  have b6 : 0 ≤ k₁ * δ := by positivity
  have b7 : 0 ≤ k₁ * (e * δ) := by positivity
  refine le_of_mul_le_mul_left ?_ k0
  linarith

/-- The combination away from the minimum. -/
theorem starII (U0 : 0 ≤ U) (δ0 : 0 < δ) (ε0 : 0 < ε) (ε1 : 480 * ε ^ 2 ≤ 1) (hk : 2 ≤ k₁) (e0 : 0 < e)
    (hβ : β = ε ^ 2 / 360) (G0 : 0 ≤ G) (S0 : 0 ≤ S) (hQ : Q * (S + 2) = S ^ 2) (hS : 480 * ε ^ 2 ≤ S ^ 2)
    (hL : L ≤ 120 * Q * U) (hp : k₁ * lp ≤ 2 * ε ^ 2 - Q / 20) (hX : k₁ * X ≤ 90 * (S + 1) * U) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ ε ^ 2)
    (he : 420864 * k₁ * β ≤ e) (hb : 420864 * k₁ * β ≤ 1) :
    β * (1 + e) * (L - (1 - β) * G / (U + δ)) + (U + δ) * (e / 48) * lp + 2 * β * (e / 48) * X ≤
      (1 + e) * (-(β * ρ / 2) * U + δ) := by
  have k0 : 0 < k₁ := by linarith
  have V0 : 0 < U + δ := by linarith
  have e2 : 0 < ε ^ 2 := by positivity
  have β0 : 0 < β := by rw [hβ]; positivity
  have β1 : β ≤ 1 := by rw [hβ]; linarith
  -- `2 ε² ≤ Q / 80` and `180 β (S + 1) ≤ Q / 160`
  have Q1 : 160 * ε ^ 2 ≤ Q ∧ ε ^ 2 * (S + 1) ≤ Q / 80 := by
    rcases le_total S 1 with c | c
    · have h1 : S ^ 2 ≤ 3 * Q := by
        have Q0 : 0 ≤ Q := by
          by_contra h
          have := mul_neg_of_neg_of_pos (not_le.mp h) (by linarith : 0 < S + 2)
          linarith [sq_nonneg S]
        nlinarith
      constructor
      · linarith
      · have := mul_le_mul_of_nonneg_left (by linarith : S + 1 ≤ 2) e2.le
        linarith
    · have h1 : S ≤ 3 * Q := by nlinarith
      constructor
      · linarith
      · have := mul_le_mul_of_nonneg_left (by linarith : S + 1 ≤ 2 * S) e2.le
        have h2 : ε ^ 2 * S ≤ 1 / 480 * S := mul_le_mul_of_nonneg_right (by linarith) S0
        linarith
  obtain ⟨Q1, Q2⟩ := Q1
  have Q0 : 0 ≤ Q := by linarith
  have a1 : β * (1 + e) * (L - (1 - β) * G / (U + δ)) ≤ β * (1 + e) * (120 * Q * U) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ (1 - β) * G / (U + δ) := div_nonneg (mul_nonneg (by linarith) G0) V0.le
    linarith
  have a2 : k₁ * ((U + δ) * e * lp) ≤ e * (U * (-(3 / 80) * Q)) := by
    have h1 := mul_le_mul_of_nonneg_left (hp.trans (by linarith : 2 * ε ^ 2 - Q / 20 ≤ -(3 / 80) * Q)) (mul_nonneg V0.le e0.le)
    have h2 : 0 ≤ δ * e * Q := by positivity
    linarith
  have a3 : k₁ * (2 * β * e * X) ≤ e * (U * (Q / 160)) := by
    have h1 := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 2 * β * e)
    have h2 : 180 * β * (S + 1) * U ≤ Q / 160 * U := mul_le_mul_of_nonneg_right (by rw [hβ]; linarith) U0
    have := mul_le_mul_of_nonneg_left h2 e0.le
    linarith
  have QU : 0 ≤ Q * U := mul_nonneg Q0 U0
  have a4 : β * (1 + e) * ρ * U ≤ β * (1 + e) * (Q * U) := by
    have h1 : ρ * U ≤ Q * U := mul_le_mul_of_nonneg_right (by linarith) U0
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β * (1 + e))
    linarith
  have a5 : 420864 * k₁ * β * (Q * U) ≤ e * (Q * U) := mul_le_mul_of_nonneg_right he QU
  have a6 : 420864 * k₁ * β * (e * (Q * U)) ≤ 1 * (e * (Q * U)) := mul_le_mul_of_nonneg_right hb (mul_nonneg e0.le QU)
  have a7 := mul_le_mul_of_nonneg_left a1 k0.le
  have a8 := mul_le_mul_of_nonneg_left a4 k0.le
  have a9 : 0 ≤ k₁ * (1 + e) * δ := by positivity
  have a10 : 0 ≤ k₁ * β * (Q * U) := by positivity
  have a11 : 0 ≤ k₁ * β * (e * (Q * U)) := by positivity
  refine le_of_mul_le_mul_left ?_ k0
  linarith

end scalar

/-- The factor `η` of the exponential weight. -/
noncomputable def eta (k Λ ε : ℝ) : ℝ := ε ^ 2 / 360 * (k - 1) / (k * Λ ^ 2) * Real.exp (-(90 * Λ ^ 2 + 1) / 48)

/-- The weight function `Ψ`. -/
noncomputable def psi (k b q N P : ℝ) : ℝ := P - (q - N / 2 * q ^ 2) / (k - 1) + b / (2 * (k - 1))

section weight
variable {k Λ ε b qd qn hd hn Sd Sn Pd Pn N S Q σ : ℝ}

theorem psi_near (hk : 3 ≤ k) (b0 : 0 ≤ b) (b1 : b ≤ 1) {q P : ℝ} (hN : |N * q| ≤ 2 / 3) (hq : |q| ≤ S) :
    P - 2 / 3 * S ≤ psi k b q N P ∧ psi k b q N P ≤ P + 2 / 3 * S + 1 / 4 := by
  have k1 : 0 < k - 1 := by linarith
  have h1 : |q - N / 2 * q ^ 2| ≤ 4 / 3 * S := by
    have e : q - N / 2 * q ^ 2 = (1 - N * q / 2) * q := by ring
    rw [e, abs_mul]
    refine mul_le_mul ?_ hq (abs_nonneg _) (by norm_num)
    have := abs_le.mp hN
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have S0 : 0 ≤ S := (abs_nonneg q).trans hq
  have h2 : |(q - N / 2 * q ^ 2) / (k - 1)| ≤ 2 / 3 * S := by
    rw [abs_div, abs_of_pos k1, div_le_iff₀ k1]
    nlinarith
  have h3 : 0 ≤ b / (2 * (k - 1)) := by positivity
  have h4 : b / (2 * (k - 1)) ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h5 := abs_le.mp h2
  rw [psi]
  exact ⟨by linarith, by linarith⟩

/-- `e` is small where `Q < 60 ε²` near the minimum. -/
theorem weightI (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (S0 : 0 ≤ S) (hS : S ^ 2 = Sd ^ 2 + Sn ^ 2) (hQ : Q * (S + 2) = S ^ 2)
    (hN : |N * (qd + qn)| ≤ 2 / 3) (S1 : S ≤ 1) (c : Q < 60 * ε ^ 2) {ρ : ℝ} (hρ : ρ * (8 * (k * Λ ^ 2)) = ε ^ 2) :
    eta k Λ ε * Real.exp (psi k b (qd + qn) N (Pd + Pn) / 48) * ε ^ 2 ≤ 8 * (k - 1) * (ε ^ 2 / 360) * ρ := by
  have q1 : |qd + qn| ≤ S := abs_le_of_sq_le_sq (h.q_le.trans hS.ge) S0
  have y := h.y3
  have e2 : 0 < ε ^ 2 := by have := h.ε0; positivity
  have h1 := (psi_near (P := Pd + Pn) h.hk h.b0 h.b1 hN q1).2
  have h2 : S ^ 2 ≤ 180 * ε ^ 2 := by
    have : Q * (S + 2) ≤ 60 * ε ^ 2 * (S + 2) := mul_le_mul_of_nonneg_right c.le (by linarith)
    have : 60 * ε ^ 2 * (S + 2) ≤ 60 * ε ^ 2 * 3 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h3 : Pd + Pn ≤ 90 * Λ ^ 2 := by
    have h4 := h.d2
    have h5 := h.n2
    have h6 : Λ ^ 2 * S ^ 2 ≤ Λ ^ 2 * (180 * ε ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 2 * ε ^ 2)
    rw [hS] at h6; linarith
  have h7 : Real.exp (-(90 * Λ ^ 2 + 1) / 48) * Real.exp (psi k b (qd + qn) N (Pd + Pn) / 48) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have k1 : 0 ≤ k - 1 := by linarith [h.hk]
  have h8 : eta k Λ ε * Real.exp (psi k b (qd + qn) N (Pd + Pn) / 48) ≤ ε ^ 2 / 360 * (k - 1) / (k * Λ ^ 2) := by
    rw [eta, mul_assoc]
    exact mul_le_of_le_one_right (by positivity) h7
  calc _ ≤ ε ^ 2 / 360 * (k - 1) / (k * Λ ^ 2) * ε ^ 2 := mul_le_mul_of_nonneg_right h8 e2.le
    _ = 8 * (k - 1) * (ε ^ 2 / 360) * ρ := by
        have : k * Λ ^ 2 ≠ 0 := by linarith
        rw [div_mul_eq_mul_div, div_eq_iff this]
        linear_combination (-(ε ^ 2 / 360 * (k - 1))) * hρ

theorem exp_big {y : ℝ} (hy : 3 ≤ y) : 420864 * y ≤ Real.exp (15 * y) := by
  have h1 : Real.exp (15 * y) = Real.exp y ^ 15 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  have h3 : (4:ℝ) ^ 14 ≤ (y + 1) ^ 14 := pow_le_pow_left₀ (by norm_num) (by linarith) 14
  have h4 : (y + 1) ^ 15 ≤ Real.exp y ^ 15 := pow_le_pow_left₀ (by linarith) h2 15
  have h5 : (4:ℝ) ^ 14 * (y + 1) ≤ (y + 1) ^ 14 * (y + 1) := mul_le_mul_of_nonneg_right h3 (by linarith)
  rw [h1]
  refine le_trans ?_ h4
  have h6 : (y + 1) ^ 15 = (y + 1) ^ 14 * (y + 1) := by ring
  rw [h6]
  refine le_trans ?_ h5
  norm_num; linarith

/-- `e` is large away from the minimum. -/
theorem weightII (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (S0 : 0 ≤ S) (hS : S ^ 2 = Sd ^ 2 + Sn ^ 2)
    (hN : |N * (qd + qn)| ≤ 2 / 3) (hσ : σ * (32 * (k * Λ)) = ε) (c : σ ≤ S ^ 2) :
    420864 * (k - 1) * (ε ^ 2 / 360) ≤ eta k Λ ε * Real.exp (psi k b (qd + qn) N (Pd + Pn) / 48) := by
  have q1 : |qd + qn| ≤ S := abs_le_of_sq_le_sq (h.q_le.trans hS.ge) S0
  have y := h.y3
  have ε0 := h.ε0
  have L := h.hΛ
  have k3 := h.hk
  obtain ⟨e1, e2', e3⟩ := h.eps
  have h1 := (psi_near (P := Pd + Pn) h.hk h.b0 h.b1 hN q1).1
  have L0 : 0 < 2 * Λ * ε ^ 2 := by positivity
  have h2 : S ^ 2 ≤ 2 * Λ * ε ^ 2 * (Pd + Pn) := by rw [hS]; linarith [h.d1, h.n1]
  -- `S² ≥ 4 Λ ε² · 781 k Λ²`
  have h3 : 4 * Λ * ε ^ 2 * (781 * (k * Λ ^ 2)) ≤ S ^ 2 := by
    refine le_trans ?_ c
    have h4 : 0 < 32 * (k * Λ) := by positivity
    refine le_of_mul_le_mul_right ?_ h4
    rw [hσ]
    have h5 : 4 * Λ * ε ^ 2 * (781 * (k * Λ ^ 2)) * (32 * (k * Λ)) = 99968 * (k * Λ ^ 2) ^ 2 * ε * ε := by ring
    rw [h5]
    have h6 : 99968 * (k * Λ ^ 2) ^ 2 * ε ≤ 1 := by
      have : 0 ≤ (k * Λ ^ 2) ^ 2 * ε := by positivity
      linarith [h.small]
    nlinarith
  have h4 : 1562 * (k * Λ ^ 2) ≤ Pd + Pn := by
    refine le_of_mul_le_mul_left ?_ L0
    linarith
  have h5 : 2 / 3 * S ≤ (Pd + Pn) / 4 + 1 / 9 := by
    have h6 : 2 * Λ * ε ^ 2 ≤ 1 / 4 := by
      have : Λ * ε ≤ 1 := by nlinarith
      nlinarith
    have h7 : 2 * Λ * ε ^ 2 * (Pd + Pn) ≤ 1 / 4 * (Pd + Pn) := mul_le_mul_of_nonneg_right h6 (by linarith)
    nlinarith [sq_nonneg (S - 1 / 3)]
  have Λ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ L
  have h6 : 3 * Λ ^ 2 ≤ k * Λ ^ 2 := mul_le_mul_of_nonneg_right k3 (by linarith)
  have h7 : 15 * (k * Λ ^ 2) ≤ -(90 * Λ ^ 2 + 1) / 48 + psi k b (qd + qn) N (Pd + Pn) / 48 := by linarith
  have h8 : 420864 * (k * Λ ^ 2) ≤ Real.exp (-(90 * Λ ^ 2 + 1) / 48) * Real.exp (psi k b (qd + qn) N (Pd + Pn) / 48) := by
    rw [← Real.exp_add]
    exact (exp_big y).trans (Real.exp_le_exp.mpr h7)
  have k1 : 0 ≤ k - 1 := by linarith
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ ε ^ 2 / 360 * (k - 1) / (k * Λ ^ 2))
  rw [eta]
  refine le_trans (le_of_eq ?_) (h9.trans (le_of_eq (by ring)))
  have : k * Λ ^ 2 ≠ 0 := by linarith
  field_simp

end weight

end RTS.RankStrongStar
