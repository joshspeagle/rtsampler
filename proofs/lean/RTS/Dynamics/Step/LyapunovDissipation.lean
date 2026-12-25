import Mathlib

/-!
# Dissipation of the Lyapunov function (paper: `lem:apx-flow`)
-/

namespace RTS

/-- The three-region bound in the proof of `lem:apx-flow`. -/
theorem region_bound {R Q : ℝ} (hm : 0 < R - Q ^ 2) :
    1 / 12 * min 1 ((R - 1) ^ 2 + Q ^ 2) ≤
      5 * (Q ^ 2 / (R - Q ^ 2)) + ((R - Q ^ 2 - 1) * ((R - 1) / (R + 1)) -
        (R - Q ^ 2) * ((R - 1) / (R + 1)) ^ 2 / 4) := by
  obtain ⟨m, hmdef⟩ : ∃ m, m = R - Q ^ 2 := ⟨_, rfl⟩
  rw [← hmdef] at hm ⊢
  have hQ := sq_nonneg Q
  have hR : 0 < R := by linarith
  have hR1 : 0 < R + 1 := by linarith
  have hw : 0 ≤ Q ^ 2 / m := by positivity
  obtain ⟨g, hg⟩ : ∃ g, g = (R - 1) / (R + 1) := ⟨_, rfl⟩
  have hgR : g * (R + 1) = R - 1 := by rw [hg]; field_simp
  rw [← hg]
  have hg1 : g < 1 := by rw [hg, div_lt_one hR1]; linarith
  have min1 := min_le_left (1:ℝ) ((R - 1) ^ 2 + Q ^ 2)
  have min2 := min_le_right (1:ℝ) ((R - 1) ^ 2 + Q ^ 2)
  rcases le_or_gt R 1 with h1 | h1
  · -- `R ≤ 1`
    have hg0 : g ≤ 0 := by rw [hg]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hR1.le
    have hw1 : Q ^ 2 ≤ Q ^ 2 / m := by
      rw [le_div_iff₀ hm]; nlinarith
    have hgl : -1 < g := by rw [hg, lt_div_iff₀ hR1]; linarith
    have a1 : (R - 1) * g ≤ (m - 1) * g := by nlinarith
    have a2 : m * g ^ 2 ≤ R * g ^ 2 := by nlinarith [sq_nonneg g]
    have a3 : (R - 1) * g = g ^ 2 * (R + 1) := by rw [← hgR]; ring
    have a4 : (R - 1) ^ 2 ≤ 4 * g ^ 2 := by
      rw [← hgR]; nlinarith [sq_nonneg g, mul_nonneg (sq_nonneg g) hR.le]
    nlinarith [sq_nonneg g, mul_nonneg (sq_nonneg g) hR.le]
  · have hg0 : 0 < g := by rw [hg]; exact div_pos (by linarith) hR1
    rcases le_or_gt (Q ^ 2) ((R - 1) / 2) with h2 | h2
    · -- `R > 1`, `Q² ≤ (R - 1)/2`
      have b1 : (R - 1) / 2 * g ≤ (m - 1) * g := by nlinarith
      have b2 : m * g ^ 2 ≤ (R - 1) * g := by
        have : m * g ≤ R - 1 := by rw [← hgR]; nlinarith
        nlinarith
      have b3 : (R - 1) / 4 * g ≤ (m - 1) * g - m * g ^ 2 / 4 := by linarith
      rcases le_or_gt R 2 with h3 | h3
      · have b4 : (R - 1) ^ 2 / 12 ≤ (R - 1) / 4 * g := by
          have : (R - 1) / 3 ≤ g := by rw [hg, le_div_iff₀ hR1]; nlinarith
          nlinarith
        have b5 : Q ^ 2 / 2 ≤ Q ^ 2 / m := by
          gcongr; linarith
        linarith
      · have b4 : 1 / 12 ≤ (R - 1) / 4 * g := by
          have : 1 / 3 ≤ g := by rw [hg, le_div_iff₀ hR1]; linarith
          nlinarith
        linarith
    · -- `R > 1`, `Q² > (R - 1)/2`
      have c0 : (R - 1) ^ 2 < 4 * (Q ^ 2) ^ 2 := by nlinarith
      have hgQ : g ≤ Q ^ 2 := by
        rw [hg, div_le_iff₀ hR1]; nlinarith
      have c1 : -(5 / 4) * (Q ^ 2 / m) ≤ (m - 1) * g - m * g ^ 2 / 4 := by
        rcases le_or_gt (4 / 3) m with h3 | h3
        · have : 0 ≤ (m - 1) * g - m * g ^ 2 / 4 := by
            have : 0 ≤ (m - 1) - m * g / 4 := by nlinarith
            nlinarith
          linarith
        · have e : Q ^ 2 / m * m = Q ^ 2 := by field_simp
          have : -(5 / 4) * Q ^ 2 ≤ ((m - 1) * g - m * g ^ 2 / 4) * m := by
            have h5 : ((m - 1) * g - m * g ^ 2 / 4) ≥ -(g * (1 - 3 / 4 * m)) := by nlinarith
            have h6 : m * (1 - 3 / 4 * m) ≤ 1 / 3 := by nlinarith [sq_nonneg (m - 2 / 3)]
            have h7 : g * (m * (1 - 3 / 4 * m)) ≤ g * (1 / 3) := by gcongr
            nlinarith
          refine le_of_mul_le_mul_right ?_ hm
          calc _ = -(5 / 4) * Q ^ 2 := by rw [mul_assoc, e]
            _ ≤ _ := this
      have c2 : 1 / 6 * min 1 ((R - 1) ^ 2 + Q ^ 2) ≤ Q ^ 2 / m := by
        rcases le_or_gt (m / 3) (Q ^ 2) with h3 | h3
        · have : 1 / 3 ≤ Q ^ 2 / m := by rw [le_div_iff₀ hm]; linarith
          linarith
        · have m1 : m < 3 / 2 := by linarith
          have : 1 / 6 * ((R - 1) ^ 2 + Q ^ 2) ≤ Q ^ 2 / m := by
            rw [le_div_iff₀ hm]
            have q1 : Q ^ 2 < 1 / 2 := by linarith
            have : (R - 1) ^ 2 + Q ^ 2 ≤ 3 * Q ^ 2 := by nlinarith
            nlinarith
          linarith
      have hmin : 0 ≤ min 1 ((R - 1) ^ 2 + Q ^ 2) := le_min zero_le_one (by positivity)
      linarith

/-- `lem:apx-flow`: with `m = R - Q²`, `g(R) = (R-1)/(R+1)` and
`Φ' = (1 - m - γ Q) g(R) + 2 Q² g'(R)`, where `g'(R) = 2/(R+1)²`. -/
theorem lyapunov_dissipation {R Q γ γd ε : ℝ} (hm : 0 < R - Q ^ 2) (hε : 0 < ε)
    (h1 : ε ≤ γd / 8) (h2 : ε * (4 * γ ^ 2) ≤ γd) :
    ε / 12 * min 1 ((R - 1) ^ 2 + Q ^ 2) ≤
      γd * (Q ^ 2 / (R - Q ^ 2)) - ε * ((1 - (R - Q ^ 2) - γ * Q) * ((R - 1) / (R + 1)) +
        2 * Q ^ 2 * (2 / (R + 1) ^ 2)) := by
  have hreg := region_bound hm
  have hQ := sq_nonneg Q
  have hR1 : 0 < R + 1 := by linarith
  obtain ⟨g, hg⟩ : ∃ g, g = (R - 1) / (R + 1) := ⟨_, rfl⟩
  rw [← hg] at hreg ⊢
  obtain ⟨m, hmdef⟩ : ∃ m, m = R - Q ^ 2 := ⟨_, rfl⟩
  rw [← hmdef] at hreg hm ⊢
  obtain ⟨w, hw⟩ : ∃ w, w = Q ^ 2 / m := ⟨_, rfl⟩
  have hwm : w * m = Q ^ 2 := by rw [hw]; field_simp
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  rw [← hw] at hreg ⊢
  have d1 : 2 * Q ^ 2 * (2 / (R + 1) ^ 2) ≤ w := by
    rw [← hwm]
    have : 4 * m ≤ (R + 1) ^ 2 := by nlinarith [sq_nonneg (R - 1)]
    rw [show 2 * (w * m) * (2 / (R + 1) ^ 2) = w * (4 * m) / (R + 1) ^ 2 by ring,
      div_le_iff₀ (by positivity)]
    gcongr
  -- Young's inequality for the cross term
  have d2 : -(ε * γ * (Q * g)) ≤ γd * w / 4 + ε * m * g ^ 2 / 4 := by
    have y1 : 0 ≤ ε * (2 * γ * Q + m * g) ^ 2 := by positivity
    have y2 : ε * (4 * γ ^ 2) * Q ^ 2 ≤ γd * Q ^ 2 := by gcongr
    have y3 : 0 ≤ (γd * w / 4 + ε * m * g ^ 2 / 4 + ε * γ * (Q * g)) * (4 * m) := by
      have : (γd * w / 4 + ε * m * g ^ 2 / 4 + ε * γ * (Q * g)) * (4 * m) =
          γd * (w * m) + ε * (m * g) ^ 2 + 4 * ε * γ * Q * (m * g) := by ring
      rw [this, hwm]
      nlinarith
    have := nonneg_of_mul_nonneg_left y3 (by positivity : 0 < 4 * m)
    linarith
  have d3 : 6 * ε * w ≤ 3 / 4 * γd * w := by nlinarith
  have d4 := mul_le_mul_of_nonneg_left hreg hε.le
  have d5 := mul_le_mul_of_nonneg_left d1 hε.le
  nlinarith

end RTS
