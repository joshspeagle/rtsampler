import RTS.Collapse.RankTwoThree.StrongScoreCombined

/-!
# The inequality for the test function (paper: `res:collapse-three`, unbounded data scores)

`main`: the sum `Y` that the generator produces on the test function is at most `(1 + e) (δ - (β ρ / 2) U)` at every point.
-/

namespace RTS.RankStrongMain

open RankStrongReal RankStrongNull RankStrongWeight RankStrongStar

variable {k Λ ε b qd qn hd hn Sd Sn Pd Pn κ ν l N R S l' e δ : ℝ}

theorem psi_scaled (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (S0 : 0 ≤ S) (hS : S ^ 2 = Sd ^ 2 + Sn ^ 2) (R0 : 0 ≤ R)
    (hR : R ^ 2 = 1 + S ^ 2) (hN : N * (1 + R) = 2 / 3) {Q : ℝ} (hQ : Q * (S + 2) = S ^ 2)
    (hl' : |(qd + qn) ^ 2 * l'| ≤ ε ^ 2 / 3) :
    (k - 1) * (lw k b qd qn hd hn Sd S N l' / (k - 1) + 1 / 48 *
        gq (Sd ^ 2) qd (1 - b) (-(1 - N * (qd + qn)) / (k - 1)) (((1 - N * (qd + qn)) * (qd + qn) - b) / (k - 1))
          (-(1 - N * (qd + qn)) / (k - 1)) (((1 - N * (qd + qn)) * (qd + qn) - b) / (k - 1))) ≤ 2 * ε ^ 2 - Q / 20 := by
  have k3 := h.hk
  have K1 : 2 ≤ k - 1 := by linarith
  have Kn : k - 1 ≠ 0 := by linarith
  have G3 := gq_nonneg (sq_nonneg Sd) (sub_nonneg.mpr h.b1) h.cd (-(1 - N * (qd + qn))) ((1 - N * (qd + qn)) * (qd + qn) - b)
  have p := psi_le h S0 hS R0 hR hN hQ hl'
  refine le_trans ?_ p
  have e1 : gq (Sd ^ 2) qd (1 - b) (-(1 - N * (qd + qn)) / (k - 1)) (((1 - N * (qd + qn)) * (qd + qn) - b) / (k - 1))
        (-(1 - N * (qd + qn)) / (k - 1)) (((1 - N * (qd + qn)) * (qd + qn) - b) / (k - 1)) =
      gq (Sd ^ 2) qd (1 - b) (-(1 - N * (qd + qn))) ((1 - N * (qd + qn)) * (qd + qn) - b) (-(1 - N * (qd + qn)))
        ((1 - N * (qd + qn)) * (qd + qn) - b) / (k - 1) ^ 2 := by rw [gq, gq]; field_simp
  rw [e1]
  generalize gq (Sd ^ 2) qd (1 - b) (-(1 - N * (qd + qn))) ((1 - N * (qd + qn)) * (qd + qn) - b) (-(1 - N * (qd + qn)))
        ((1 - N * (qd + qn)) * (qd + qn) - b) = G at G3 ⊢
  generalize lw k b qd qn hd hn Sd S N l' = W
  have e2 : (k - 1) * (W / (k - 1) + 1 / 48 * (G / (k - 1) ^ 2)) = W + 1 / 48 * (G / (k - 1)) := by field_simp
  rw [e2]
  have : G / (k - 1) ≤ G / 2 := div_le_div_of_nonneg_left G3 (by norm_num) K1
  linarith

theorem cross_scaled (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (n0 : 0 < ν)
    (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) (S0 : 0 ≤ S) (hS : S ^ 2 = Sd ^ 2 + Sn ^ 2) (N0 : 0 < N) (N1 : N * (S + 1) ≤ 2 / 3)
    (U0 : 0 ≤ uu k κ b qd qn Pn ν) :
    (k - 1) * gq (Sd ^ 2) qd (1 - b) (-(κ * b * ν)) (qn - 2 * b + 3 * κ * b * (qd * ν))
          (-(1 - N * (qd + qn)) / (k - 1)) (((1 - N * (qd + qn)) * (qd + qn) - b) / (k - 1)) ≤
      90 * (S + 1) * uu k κ b qd qn Pn ν := by
  have Kn : k - 1 ≠ 0 := by linarith [h.hk]
  have x := cross h S0 hS N0 N1 U0 (noise_uu h k0 k1 n0 n1)
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans x)
  rw [gq, gq]; field_simp

theorem main (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (n0 : 0 < ν)
    (n1 : ν ^ 2 * (1 + 4 * Sd ^ 2) = 1) (hl : |qd * l| ≤ ε ^ 2) (S0 : 0 ≤ S) (hS : S ^ 2 = Sd ^ 2 + Sn ^ 2) (R0 : 0 ≤ R)
    (hR : R ^ 2 = 1 + S ^ 2) (hN : N * (1 + R) = 2 / 3) (hl' : |(qd + qn) ^ 2 * l'| ≤ ε ^ 2 / 3) (δ0 : 0 < δ)
    (he : e = eta k Λ ε * Real.exp (1 / 48 * psi k b (qd + qn) N (Pd + Pn))) :
    ε ^ 2 / 360 * (1 + e) * (ll k κ b qd qn hd hn Sd Sn ν l - (1 - ε ^ 2 / 360) *
        gq (Sd ^ 2) qd (1 - b) (-(κ * b * ν)) (qn - 2 * b + 3 * κ * b * (qd * ν)) (-(κ * b * ν))
          (qn - 2 * b + 3 * κ * b * (qd * ν)) / (uu k κ b qd qn Pn ν + δ)) +
      (uu k κ b qd qn Pn ν + δ) * (e / 48) * (lw k b qd qn hd hn Sd S N l' / (k - 1) + 1 / 48 *
        gq (Sd ^ 2) qd (1 - b) (-(1 - N * (qd + qn)) / (k - 1)) (((1 - N * (qd + qn)) * (qd + qn) - b) / (k - 1))
          (-(1 - N * (qd + qn)) / (k - 1)) (((1 - N * (qd + qn)) * (qd + qn) - b) / (k - 1))) +
      2 * (ε ^ 2 / 360) * (e / 48) * gq (Sd ^ 2) qd (1 - b) (-(κ * b * ν)) (qn - 2 * b + 3 * κ * b * (qd * ν))
          (-(1 - N * (qd + qn)) / (k - 1)) (((1 - N * (qd + qn)) * (qd + qn) - b) / (k - 1)) ≤
      (1 + e) * (-(ε ^ 2 / 360 * (ε ^ 2 / (8 * (k * Λ ^ 2))) / 2) * uu k κ b qd qn Pn ν + δ) := by
  have k3 := h.hk; have y := h.y3; have ε0 := h.ε0; have L := h.hΛ; have b1 := h.b1
  obtain ⟨e1, e2, e3⟩ := h.eps
  have K1 : 2 ≤ k - 1 := by linarith
  have Kn : k - 1 ≠ 0 := by linarith
  have ε1 : ε ≤ 1 / 10 ^ 5 := by linarith
  have ε2 : 480 * ε ^ 2 ≤ 1 := by nlinarith
  have U0 : 0 ≤ uu k κ b qd qn Pn ν := le_trans (by have := h.pn0; have := h.b0; positivity) (h.low k0 k1 n0 n1)
  have ub : b ≤ 4 * uu k κ b qd qn Pn ν := by
    have := h.low k0 k1 n0 n1
    have : 0 ≤ k * Pn := mul_nonneg (by linarith) h.pn0
    linarith
  obtain ⟨N0, N3, N1, N2⟩ := n_facts S0 R0 hR hN
  obtain ⟨D0, G1, T1, G2⟩ := noise_psi h S0 hS N0 N1
  have G0 := gq_nonneg (sq_nonneg Sd) (sub_nonneg.mpr b1) h.cd (-(κ * b * ν)) (qn - 2 * b + 3 * κ * b * (qd * ν))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = S ^ 2 / (S + 2) := ⟨_, rfl⟩
  have hQ' : Q * (S + 2) = S ^ 2 := by rw [hQ]; field_simp
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ε ^ 2 / (8 * (k * Λ ^ 2)) := ⟨_, rfl⟩
  have hρ' : ρ * (8 * (k * Λ ^ 2)) = ε ^ 2 := by rw [hρ]; exact div_mul_cancel₀ _ (by linarith)
  have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have ρ1 : ρ ≤ ε ^ 2 := by nlinarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ε / (32 * (k * Λ)) := ⟨_, rfl⟩
  have hσ' : σ * (32 * (k * Λ)) = ε := by rw [hσ]; exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨σ0, σ1, σ2, -⟩ := sigma h hσ'
  have ex : Real.exp (1 / 48 * psi k b (qd + qn) N (Pd + Pn)) = Real.exp (psi k b (qd + qn) N (Pd + Pn) / 48) := by
    congr 1; ring
  rw [ex] at he
  have e0 : 0 < e := by
    rw [he, eta]
    have : 0 < k - 1 := by linarith
    positivity
  have p := psi_scaled h S0 hS R0 hR hN hQ' hl'
  have x := cross_scaled h k0 k1 n0 n1 S0 hS N0 N1 U0
  have r1 : S ^ 2 ≤ σ → _ := fun c => regI h k0 k1 n0 n1 hl hσ' (hS ▸ c) hρ'
  have r2 : σ ≤ S ^ 2 → _ := fun c => regII h k0 k1 n0 n1 hl S0 hS hQ' (σ1.trans c)
  have w1 : S ≤ 1 → Q < 60 * ε ^ 2 → _ := fun S1 q => weightI h S0 hS hQ' T1 S1 q hρ'
  have w2 : σ ≤ S ^ 2 → _ := fun c => weightII h S0 hS T1 hσ' c
  rw [← he] at w1 w2
  rw [← hρ]
  have hb : 420864 * (k - 1) * (ε ^ 2 / 360) ≤ 1 := by
    have h1 : k * ε ≤ k * Λ ^ 2 * ε := by
      have : k ≤ k * Λ ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ L)
      exact mul_le_mul_of_nonneg_right this ε0.le
    have h2 : (k - 1) * ε * ε ≤ 1 / (3 * 10 ^ 5) * ε := mul_le_mul_of_nonneg_right (by linarith) ε0.le
    linarith
  clear he hl' hl T1 G1 G2 D0 hN hR N0 N1 N2 N3 ex hρ hσ hρ' hσ' hQ
  generalize gq (Sd ^ 2) qd (1 - b) (-(κ * b * ν)) (qn - 2 * b + 3 * κ * b * (qd * ν)) (-(κ * b * ν))
          (qn - 2 * b + 3 * κ * b * (qd * ν)) = GU at *
  generalize gq (Sd ^ 2) qd (1 - b) (-(κ * b * ν)) (qn - 2 * b + 3 * κ * b * (qd * ν))
          (-(1 - N * (qd + qn)) / (k - 1)) (((1 - N * (qd + qn)) * (qd + qn) - b) / (k - 1)) = X at *
  generalize lw k b qd qn hd hn Sd S N l' / (k - 1) + 1 / 48 *
        gq (Sd ^ 2) qd (1 - b) (-(1 - N * (qd + qn)) / (k - 1)) (((1 - N * (qd + qn)) * (qd + qn) - b) / (k - 1))
          (-(1 - N * (qd + qn)) / (k - 1)) (((1 - N * (qd + qn)) * (qd + qn) - b) / (k - 1)) = lp at *
  generalize ll k κ b qd qn hd hn Sd Sn ν l = LL at *
  generalize uu k κ b qd qn Pn ν = U at *
  rcases le_total (S ^ 2) σ with c | c
  · obtain ⟨r1, r3⟩ := r1 c
    have S1 : S ≤ 1 := by
      have : S ^ 2 ≤ 1 ^ 2 := by linarith
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq this zero_le_one)
    exact starI U0 δ0 ε0 (by linarith) K1 e0 rfl G0 (r1.trans ub) r3 p x S1 ρ0 Q0 fun q => by
      have := w1 S1 q
      linarith
  · exact starII U0 δ0 ε0 ε2 K1 e0 rfl G0 S0 hQ' (σ1.trans c) (r2 c) p x ρ0 ρ1 (w2 c) hb

end RTS.RankStrongMain
