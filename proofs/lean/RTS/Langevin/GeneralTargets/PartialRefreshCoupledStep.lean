import RTS.Langevin.GeneralTargets.PartialRefreshVelocity
import RTS.Langevin.GeneralTargets.PartialRefreshMean
/-!
# One step with a partial refresh (paper: `thm:langevin-general`)

The ray tracer makes the kick with the friction `c₁² γ` and the normal vector `ζ`, then a half drift, and then the partial refresh with the
friction `c₂² γ` and the normal vector `ξ`. The reference chain makes one step with the friction `γ` and the normal vector `c₁ ζ + c₂ ξ`, where
`c₁² + c₂² = 1`. `one_step` is the inequality `GelOne.one_step` for these two chains, with the constant `c2 Λ = 10¹⁶ Λ⁶`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelPrOne
open Sampler AnisoKick GelKick GelNoise GelVel GelStep GelOne NoisyStep GelPrKick GelPrMean
open ConstFrictionMoments (HI)

/-- The constant of one step. -/
noncomputable def c2 (Λ : ℝ) : ℝ := 10 ^ 16 * Λ ^ 6

section num
variable {D γ h Λ e Xd V W Q d2 P T z : ℝ}

theorem alp_sq (d0 : 0 < D) (g0 : 0 ≤ γ) (h0 : 0 ≤ h) : alp D γ h ^ 2 * D ≤ 1 ∧ alp D γ h ^ 2 * D ≤ 2 * (γ * h) := by
  have a : exp (-(2 * γ * h)) ≤ 1 := by rw [exp_le_one_iff]; have : 0 ≤ 2 * γ * h := by positivity
                                        linarith
  have e : alp D γ h ^ 2 * D = 1 - exp (-(2 * γ * h)) := by
    rw [alp, div_pow, sq_sqrt (by linarith), sq_sqrt d0.le, div_mul_cancel₀ _ d0.ne']
  rw [e]
  exact ⟨by linarith [exp_pos (-(2 * γ * h))], by linarith [add_one_le_exp (-(2 * γ * h))]⟩

/-- The mean over `ξ`, in numbers. -/
theorem num_in (hD : 0 < D) (L1 : 1 ≤ Λ) (h0 : 0 < h) (h1 : h ≤ 1) (he : e = 1 / D + h ^ 2) (P0 : 0 ≤ P) (T0 : 0 ≤ T) (z0 : 0 ≤ z)
    (W0 : 0 ≤ W) (d0 : 0 ≤ d2) (hQ : Q ≤ 2 * W + 2 * (Λ ^ 2 * h ^ 2)) (hW : W ≤ (1 + 16 * (Λ ^ 2 * h)) * d2 + 15 * (Λ ^ 4 * h ^ 3 * (T + P + z)) + 15 * (Λ ^ 2 * h / D ^ 2)) (D1 : 1 ≤ D) :
    (1 + h) * Xd + 3 * h * (V + Q) + 54 * (Λ ^ 2 * h ^ 3 * (P + T + z)) + 0 + (Λ * h ^ 3 + 54 * (Λ ^ 2 * h ^ 3)) * 4 +
        (1 + h) * ((1 + h) * W + 3 * 10 ^ 10 * (Λ ^ 4 * h * e)) ≤
      (1 + h) * Xd + 3 * h * V + (1 + 169 * (Λ ^ 2 * h)) * d2 + 10 ^ 11 * (Λ ^ 4 * h * e * (1 + P + T + z)) := by
  have L0 : 0 ≤ Λ := by linarith
  have l1 : Λ ≤ Λ ^ 4 := by simpa using pow_le_pow_right₀ L1 (by norm_num : 1 ≤ 4)
  have l2 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ L1 (by norm_num)
  have l0 : 1 ≤ Λ ^ 2 := one_le_pow₀ L1
  have i0 : 0 ≤ 1 / D := by positivity
  have e0 : 0 ≤ e := by rw [he]; positivity
  have e1 : h ^ 2 ≤ e := by rw [he]; linarith
  obtain ⟨B, hB⟩ : ∃ B, B = Λ ^ 4 * h * e := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have b1 : Λ ^ 4 * h ^ 3 ≤ B := by
    rw [hB]; calc _ = Λ ^ 4 * h * h ^ 2 := by ring
      _ ≤ _ := by gcongr
  have b2 : Λ ^ 2 * h ^ 3 ≤ B := (by gcongr : Λ ^ 2 * h ^ 3 ≤ Λ ^ 4 * h ^ 3).trans b1
  have b3 : Λ * h ^ 3 ≤ B := (by gcongr : Λ * h ^ 3 ≤ Λ ^ 4 * h ^ 3).trans b1
  have b4 : Λ ^ 2 * h / D ^ 2 ≤ B := by
    have : 1 / D ^ 2 ≤ e := by
      have : 1 / D ^ 2 ≤ 1 / D := by apply one_div_le_one_div_of_le hD; nlinarith
      rw [he]; nlinarith [sq_nonneg h]
    calc _ = Λ ^ 2 * h * (1 / D ^ 2) := by ring
      _ ≤ _ := by rw [hB]; gcongr
  have N0 : 0 ≤ T + P + z := by positivity
  have n1 := mul_le_mul_of_nonneg_right b1 N0
  have n2 := mul_le_mul_of_nonneg_right b2 N0
  have W1 : (1 + 9 * h) * W ≤ (1 + 169 * (Λ ^ 2 * h)) * d2 + 150 * (B * (T + P + z)) + 150 * B := by
    have a := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 1 + 9 * h)
    have b : (1 + 9 * h) * (1 + 16 * (Λ ^ 2 * h)) ≤ 1 + 169 * (Λ ^ 2 * h) := by
      have : h ≤ Λ ^ 2 * h := le_mul_of_one_le_left h0.le l0
      have : h * (Λ ^ 2 * h) ≤ 1 * (Λ ^ 2 * h) := by gcongr
      nlinarith
    have c := mul_le_mul_of_nonneg_right b d0
    have k : 1 + 9 * h ≤ 10 := by linarith
    have m1 : (1 + 9 * h) * (Λ ^ 4 * h ^ 3 * (T + P + z)) ≤ 10 * (B * (T + P + z)) := mul_le_mul k n1 (by positivity) (by norm_num)
    have m2 : (1 + 9 * h) * (Λ ^ 2 * h / D ^ 2) ≤ 10 * B := mul_le_mul k b4 (by positivity) (by norm_num)
    calc _ ≤ _ := a
      _ = (1 + 9 * h) * (1 + 16 * (Λ ^ 2 * h)) * d2 + 15 * ((1 + 9 * h) * (Λ ^ 4 * h ^ 3 * (T + P + z))) +
          15 * ((1 + 9 * h) * (Λ ^ 2 * h / D ^ 2)) := by ring
      _ ≤ _ := by linarith
  have q1 : 3 * h * Q ≤ 6 * h * W + 6 * (Λ ^ 2 * h ^ 3) := by nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 3 * h)]
  have hh : h ^ 2 * W ≤ h * W := by nlinarith [mul_nonneg h0.le W0]
  have hB2 : h * B ≤ B := mul_le_of_le_one_left B0 h1
  rw [← hB]
  have x1 : 3 * h * (V + Q) = 3 * h * V + 3 * h * Q := by ring
  have x2 : (1 + h) * ((1 + h) * W + 3 * 10 ^ 10 * B) = W + 2 * (h * W) + h ^ 2 * W + 3 * 10 ^ 10 * B + 3 * 10 ^ 10 * (h * B) := by ring
  have x3 : (1 + 9 * h) * W = W + 9 * (h * W) := by ring
  have x4 : B * (1 + P + T + z) = B + B * (T + P + z) := by ring
  have x5 : 0 ≤ B * (T + P + z) := by positivity
  have x6 : Λ ^ 2 * h ^ 3 * (P + T + z) = Λ ^ 2 * h ^ 3 * (T + P + z) := by ring
  rw [x3] at W1
  rw [x1, x2, x4, x6]
  linarith

/-- The mean over `ζ`, in numbers. -/
theorem num_out {S8 s q pT b N : ℝ} (L1 : 1 ≤ Λ) (h0 : 0 < h) (h1 : h ≤ 1) (he : h ^ 2 ≤ e) (P0 : 0 ≤ P) (T0 : 0 ≤ T) (S0 : 0 ≤ S8) (X0 : 0 ≤ Xd)
    (V0 : 0 ≤ V) (s0 : 0 ≤ s) (pT0 : 0 ≤ pT) (b0 : 0 ≤ b) (hs : s ≤ 2 * Λ ^ 2 * Xd + Λ ^ 2 * h ^ 2 / 2) (hq : q ≤ 3 * (s + V * N + pT))
    (hN : V * N ≤ 4 * Λ * V + (2 + 2 * P) * b) :
    (1 + h) * Xd + 3 * h * V + (1 + 169 * (Λ ^ 2 * h)) * ((1 + 16 * (h * Λ ^ 2)) * V + 15 * (h * s) + 60 * (h * q) +
        3 * 10 ^ 13 * (Λ ^ 4 * h * (e * (1 + S8 + P + T)))) + 10 ^ 11 * (Λ ^ 4 * h * e * (1 + P + T + 4)) ≤
      (1 + c2 Λ * h) * (Xd + V) + c2 Λ * h * (pT + (1 + P) * b + e * (1 + S8 + P + T)) := by
  have L0 : 0 ≤ Λ := by linarith
  have e0 : 0 ≤ e := (sq_nonneg h).trans he
  have p : ∀ k : ℕ, k ≤ 6 → Λ ^ k * h ≤ Λ ^ 6 * h := fun k hk => by have := pow_le_pow_right₀ L1 hk; gcongr
  obtain ⟨L, hL⟩ : ∃ L, L = Λ ^ 6 * h := ⟨_, rfl⟩
  have L00 : 0 ≤ L := by rw [hL]; positivity
  have k0 : h ≤ L := by simpa [hL] using p 0 (by norm_num)
  have k2 : Λ ^ 2 * h ≤ L := by rw [hL]; exact p 2 (by norm_num)
  have k3 : Λ ^ 3 * h ≤ L := by rw [hL]; exact p 3 (by norm_num)
  have k4 : Λ ^ 4 * h ≤ L := by rw [hL]; exact p 4 (by norm_num)
  have l2 : 1 ≤ Λ ^ 2 := one_le_pow₀ L1
  have K : 1 + 169 * (Λ ^ 2 * h) ≤ 170 * Λ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Λ ^ 2)]
  have Kn : 0 ≤ 1 + 169 * (Λ ^ 2 * h) := by positivity
  -- the scores
  have q1 : q ≤ 3 * s + 12 * Λ * V + 6 * ((1 + P) * b) + 3 * pT := by nlinarith
  have R : 15 * (h * s) + 60 * (h * q) ≤ 195 * (h * (2 * Λ ^ 2 * Xd + Λ ^ 2 * h ^ 2 / 2)) + 720 * (Λ * h * V) + 360 * (h * ((1 + P) * b)) + 180 * (h * pT) := by
    have a := mul_le_mul_of_nonneg_left q1 h0.le
    have c := mul_le_mul_of_nonneg_left hs h0.le
    nlinarith
  have R0 : 0 ≤ 195 * (h * (2 * Λ ^ 2 * Xd + Λ ^ 2 * h ^ 2 / 2)) + 720 * (Λ * h * V) + 360 * (h * ((1 + P) * b)) + 180 * (h * pT) := by positivity
  have R2 := (mul_le_mul_of_nonneg_left R Kn).trans (mul_le_mul_of_nonneg_right K R0)
  have A1 : (1 + 169 * (Λ ^ 2 * h)) * ((1 + 16 * (h * Λ ^ 2)) * V) ≤ (1 + 2889 * (Λ ^ 4 * h)) * V := by
    have : Λ ^ 2 * h ≤ Λ ^ 4 * h := by have := pow_le_pow_right₀ L1 (by norm_num : 2 ≤ 4); gcongr
    have h2 : Λ ^ 4 * h * h ≤ Λ ^ 4 * h * 1 := by gcongr
    have : (1 + 169 * (Λ ^ 2 * h)) * (1 + 16 * (h * Λ ^ 2)) ≤ 1 + 2889 * (Λ ^ 4 * h) := by nlinarith
    calc _ = (1 + 169 * (Λ ^ 2 * h)) * (1 + 16 * (h * Λ ^ 2)) * V := by ring
      _ ≤ _ := by gcongr
  have E0 : 0 ≤ e * (1 + S8 + P + T) := by positivity
  have A2 : (1 + 169 * (Λ ^ 2 * h)) * (3 * 10 ^ 13 * (Λ ^ 4 * h * (e * (1 + S8 + P + T)))) ≤ 51 * 10 ^ 14 * (L * (e * (1 + S8 + P + T))) := by
    refine (mul_le_mul_of_nonneg_right K (by positivity)).trans (le_of_eq ?_)
    rw [hL]; ring
  have A3 : Λ ^ 4 * h * e * (1 + P + T + 4) ≤ 5 * (L * (e * (1 + S8 + P + T))) := by
    calc _ ≤ L * e * (5 * (1 + S8 + P + T)) := by gcongr; linarith
      _ = _ := by ring
  have m1 : 0 ≤ L * Xd := by positivity
  have m2 : 0 ≤ L * V := by positivity
  have m3 : 0 ≤ L * ((1 + P) * b) := by positivity
  have m4 : 0 ≤ L * pT := by positivity
  have m5 : 0 ≤ L * (e * (1 + S8 + P + T)) := by positivity
  have t1 : Λ ^ 4 * h * Xd ≤ L * Xd := by gcongr
  have t2 : Λ ^ 4 * h * h ^ 2 ≤ L * (e * (1 + S8 + P + T)) := by
    have : h ^ 2 ≤ e * (1 + S8 + P + T) := he.trans (le_mul_of_one_le_right e0 (by linarith))
    gcongr
  have t3 : Λ ^ 3 * h * V ≤ L * V := by gcongr
  have t4 : Λ ^ 2 * h * ((1 + P) * b) ≤ L * ((1 + P) * b) := by gcongr
  have t5 : Λ ^ 2 * h * pT ≤ L * pT := by gcongr
  have t6 : Λ ^ 4 * h * V ≤ L * V := by gcongr
  have t7 : h * Xd ≤ L * Xd := by gcongr
  have t8 : h * V ≤ L * V := by gcongr
  have c : c2 Λ * h = 10 ^ 16 * L := by rw [c2, hL]; ring
  rw [c]
  calc _ = (1 + h) * Xd + 3 * h * V + (1 + 169 * (Λ ^ 2 * h)) * ((1 + 16 * (h * Λ ^ 2)) * V) + (1 + 169 * (Λ ^ 2 * h)) * (15 * (h * s) + 60 * (h * q)) +
        (1 + 169 * (Λ ^ 2 * h)) * (3 * 10 ^ 13 * (Λ ^ 4 * h * (e * (1 + S8 + P + T)))) + 10 ^ 11 * (Λ ^ 4 * h * e * (1 + P + T + 4)) := by ring
    _ ≤ (1 + h) * Xd + 3 * h * V + (1 + 2889 * (Λ ^ 4 * h)) * V + 170 * Λ ^ 2 * (195 * (h * (2 * Λ ^ 2 * Xd + Λ ^ 2 * h ^ 2 / 2)) + 720 * (Λ * h * V) +
          360 * (h * ((1 + P) * b)) + 180 * (h * pT)) + 51 * 10 ^ 14 * (L * (e * (1 + S8 + P + T))) + 10 ^ 11 * (5 * (L * (e * (1 + S8 + P + T)))) := by gcongr
    _ = Xd + V + h * Xd + 3 * (h * V) + 2889 * (Λ ^ 4 * h * V) + 66300 * (Λ ^ 4 * h * Xd) + 16575 * (Λ ^ 4 * h * h ^ 2) + 122400 * (Λ ^ 3 * h * V) +
          61200 * (Λ ^ 2 * h * ((1 + P) * b)) + 30600 * (Λ ^ 2 * h * pT) + (51 * 10 ^ 14 + 5 * 10 ^ 11) * (L * (e * (1 + S8 + P + T))) := by ring
    _ ≤ Xd + V + 10 ^ 16 * (L * Xd) + 10 ^ 16 * (L * V) + 10 ^ 16 * (L * pT) + 10 ^ 16 * (L * ((1 + P) * b)) +
          10 ^ 16 * (L * (e * (1 + S8 + P + T))) := by linarith
    _ = _ := by ring

end num

end RTS.GelPrOne
