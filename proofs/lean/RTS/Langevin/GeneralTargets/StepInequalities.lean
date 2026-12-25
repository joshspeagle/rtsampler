import RTS.Langevin.GeneralTargets.StepVelocity
/-!
# The sizes of the terms of one step (paper: `thm:langevin-general`)

This module contains inequalities between real numbers for `GelOne`. Here `h` is the step, `D` the dimension, `e = 1/D + h²`, and `Λ ≥ 1` is
a bound for the Lipschitz constant of the score, for the friction and for the constant of the reference step. `A`, `√P2`, `√T2` stand for the
sizes of the score of the ray tracer, of the velocity and of the score of the reference chain, all divided by `√D`. `num_J` bounds the mean
square of the part with mean zero, `num_G` the mean of the squared difference of the velocities, and `num_V` the mean of the squared distance.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelStep
open Sampler AnisoKick GelKick GelNoise GelVel
open ConstFrictionMoments (HI)

section num

theorem four_three {a b c : ℝ} : (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 := sq_three a b c
  have h2 := sq_three (a ^ 2) (b ^ 2) (c ^ 2)
  have h3 : ((a + b + c) ^ 2) ^ 2 ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith

/-- The bound for the squared remainder of one step, as a function of `z = |ζ|²/D`. -/
noncomputable def Y2 (Λ A P2 T2 z : ℝ) : ℝ := 54 * 6404 ^ 2 * Λ ^ 4 * (1 + A ^ 8 + z ^ 4) + 6 * Λ ^ 2 * (P2 + T2 + z)

theorem Y2_le {Λ A P Q z : ℝ} (z0 : 0 ≤ z) :
    (6404 * Λ ^ 2 * (1 + A ^ 2 + z) ^ 2 + Λ * (P + Q + √z)) ^ 2 ≤ Y2 Λ A (P ^ 2) (Q ^ 2) z := by
  have h1 := add_sq_le (a := 6404 * Λ ^ 2 * (1 + A ^ 2 + z) ^ 2) (b := Λ * (P + Q + √z))
  have h2 := four_three (a := 1) (b := A ^ 2) (c := z)
  have h3 := sq_three P Q (√z)
  rw [sq_sqrt z0] at h3
  have h4 : (6404 * Λ ^ 2 * (1 + A ^ 2 + z) ^ 2) ^ 2 ≤ 6404 ^ 2 * Λ ^ 4 * (27 * (1 ^ 4 + (A ^ 2) ^ 4 + z ^ 4)) := by
    calc _ = 6404 ^ 2 * Λ ^ 4 * (1 + A ^ 2 + z) ^ 4 := by ring
      _ ≤ _ := by gcongr
  have h5 : (Λ * (P + Q + √z)) ^ 2 ≤ Λ ^ 2 * (3 * (P ^ 2 + Q ^ 2 + z)) := by rw [mul_pow]; gcongr
  rw [Y2]
  calc _ ≤ 2 * (6404 ^ 2 * Λ ^ 4 * (27 * (1 ^ 4 + (A ^ 2) ^ 4 + z ^ 4)) + Λ ^ 2 * (3 * (P ^ 2 + Q ^ 2 + z))) := h1.trans (by linarith)
    _ = _ := by ring

/-- The mean square of the part with mean zero is of the order `h (1/D + h²)`. -/
theorem num_J {D h Λ A A2 m₁ β2 : ℝ} (hD : 2 ≤ D) (L1 : 1 ≤ Λ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (A0 : 0 ≤ A2) (a2 : A2 ≤ 4 * h ^ 2 * A ^ 2)
    (m : m₁ ≤ 16 * (Λ * h / D ^ 2) + 4 * (Λ ^ 3 * h ^ 3)) (b0 : 0 ≤ β2) (b : β2 * D ≤ 8 * Λ * h) :
    8 * m₁ + 2 * β2 + 64 * A2 * (β2 * D) + 384 * (β2 * D) ^ 3 + 7 * (β2 ^ 2 * D) ≤
      200000 * Λ ^ 3 * h * ((1 / D + h ^ 2) * (1 + A ^ 2)) := by
  have d0 : 0 < D := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / D := ⟨_, rfl⟩
  obtain ⟨b₂, hb⟩ : ∃ b₂, b₂ = β2 * D := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one d0]; linarith
  have b1 : 0 ≤ b₂ := by rw [hb]; positivity
  have e1 : β2 = b₂ * t := by rw [hb, ht]; field_simp
  have e2 : β2 ^ 2 * D = b₂ ^ 2 * t := by rw [hb, ht]; field_simp
  have e3 : Λ * h / D ^ 2 = Λ * h * t ^ 2 := by rw [ht]; field_simp
  rw [e2, ← hb, ← ht, e1]
  rw [e3] at m
  rw [← hb] at b
  have L0 : 0 ≤ Λ := by linarith
  have L2 : Λ ≤ Λ ^ 3 := by nlinarith [sq_nonneg Λ, mul_nonneg L0 L0]
  have L3 : Λ ^ 2 ≤ Λ ^ 3 := by nlinarith [sq_nonneg Λ]
  have j1 : 16 * (Λ * h * t ^ 2) ≤ 16 * (Λ ^ 3 * h * t) := by
    have : t ^ 2 ≤ t := by nlinarith
    gcongr
  have j2 : b₂ * t ≤ 8 * (Λ ^ 3 * h * t) := by
    calc _ ≤ 8 * Λ * h * t := by gcongr
      _ = 8 * (Λ * h * t) := by ring
      _ ≤ _ := by gcongr
  have j3 : A2 * b₂ ≤ 32 * (Λ ^ 3 * h * (h ^ 2 * A ^ 2)) := by
    calc _ ≤ 4 * h ^ 2 * A ^ 2 * (8 * Λ * h) := by gcongr
      _ = 32 * (Λ * h * (h ^ 2 * A ^ 2)) := by ring
      _ ≤ _ := by gcongr
  have j4 : b₂ ^ 3 ≤ 512 * (Λ ^ 3 * h * h ^ 2) := by
    calc _ ≤ (8 * Λ * h) ^ 3 := by gcongr
      _ = _ := by ring
  have j5 : b₂ ^ 2 * t ≤ 64 * (Λ ^ 3 * h * t) := by
    calc _ ≤ (8 * Λ * h) ^ 2 * t := by gcongr
      _ = 64 * (Λ ^ 2 * (h * h) * t) := by ring
      _ ≤ 64 * (Λ ^ 3 * (h * 1) * t) := by gcongr
      _ = _ := by ring
  have q0 : 0 ≤ Λ ^ 3 * h := by positivity
  have q1 : 0 ≤ Λ ^ 3 * h * t := by positivity
  have q2 : 0 ≤ Λ ^ 3 * h * h ^ 2 := by positivity
  have q3 : 0 ≤ Λ ^ 3 * h * (h ^ 2 * A ^ 2) := by positivity
  have q4 : 0 ≤ Λ ^ 3 * h * (t * A ^ 2) := by positivity
  have e : 200000 * Λ ^ 3 * h * ((t + h ^ 2) * (1 + A ^ 2)) = 200000 * (Λ ^ 3 * h * t) + 200000 * (Λ ^ 3 * h * h ^ 2) +
      200000 * (Λ ^ 3 * h * (h ^ 2 * A ^ 2)) + 200000 * (Λ ^ 3 * h * (t * A ^ 2)) := by ring
  have e4 : Λ ^ 3 * h ^ 3 = Λ ^ 3 * h * h ^ 2 := by ring
  rw [e4] at m
  rw [e]
  linarith

/-- The constant of one step. -/
noncomputable def c1 (Λ : ℝ) : ℝ := 10 ^ 14 * Λ ^ 4

/-- The mean of the squared difference of the velocities. -/
theorem num_G {h Λ e A P2 T2 J w s q dV : ℝ} (L1 : 1 ≤ Λ) (h0 : 0 ≤ h) (he : h ^ 2 ≤ e) (P0 : 0 ≤ P2) (T0 : 0 ≤ T2) (V0 : 0 ≤ dV)
    (hJ : J ≤ 200000 * Λ ^ 3 * h * (e * (1 + A ^ 2))) (hw : w ≤ 8 * Λ ^ 2 * (e * (1 + A ^ 2))) :
    (1 + h) * dV + 2 * 0 + 2 * (4 * J) + 15 * h * (s + w + 4 * q + Λ ^ 2 * dV + h ^ 2 * (54 * 6404 ^ 2 * Λ ^ 4 * (1 + A ^ 8 + 768) +
      6 * Λ ^ 2 * (P2 + T2 + 4))) ≤ (1 + 16 * (h * Λ ^ 2)) * dV + 15 * (h * s) + 60 * (h * q) +
        3 * 10 ^ 13 * (Λ ^ 4 * h * (e * (1 + A ^ 8 + P2 + T2))) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + A ^ 8 + P2 + T2 := ⟨_, rfl⟩
  have e0 : 0 ≤ e := (sq_nonneg h).trans he
  have A8 : 0 ≤ A ^ 8 := by positivity
  have N1 : 1 ≤ N := by rw [hN]; linarith
  have A2N : 1 + A ^ 2 ≤ 2 * N := by
    have : A ^ 2 ≤ 1 + A ^ 8 := by nlinarith [sq_nonneg (A ^ 2 - 1), sq_nonneg (A ^ 4 - 1), sq_nonneg (A ^ 2)]
    rw [hN]; linarith
  have L0 : 0 ≤ Λ := by linarith
  have l2 : 1 ≤ Λ ^ 2 := one_le_pow₀ L1
  have l34 : Λ ^ 3 ≤ Λ ^ 4 := pow_le_pow_right₀ L1 (by norm_num)
  have l24 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ L1 (by norm_num)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Λ ^ 4 * h * (e * N) := ⟨_, rfl⟩
  have a1 : J ≤ 400000 * Q := by
    calc J ≤ 200000 * Λ ^ 4 * h * (e * (2 * N)) := hJ.trans (by gcongr)
      _ = _ := by rw [hQ]; ring
  have a2 : h * w ≤ 16 * Q := by
    calc h * w ≤ h * (8 * Λ ^ 4 * (e * (2 * N))) := by
          have := hw.trans (by gcongr : 8 * Λ ^ 2 * (e * (1 + A ^ 2)) ≤ 8 * Λ ^ 4 * (e * (2 * N)))
          gcongr
      _ = _ := by rw [hQ]; ring
  have a3 : h * (h ^ 2 * (54 * 6404 ^ 2 * Λ ^ 4 * (1 + A ^ 8 + 768) + 6 * Λ ^ 2 * (P2 + T2 + 4))) ≤ (54 * 6404 ^ 2 * 769 + 24) * Q := by
    have b1 : 1 + A ^ 8 + 768 ≤ 769 * N := by rw [hN]; linarith
    have b2 : P2 + T2 + 4 ≤ 4 * N := by rw [hN]; linarith
    calc _ ≤ h * (e * (54 * 6404 ^ 2 * Λ ^ 4 * (769 * N) + 6 * Λ ^ 4 * (4 * N))) := by gcongr
      _ = _ := by rw [hQ]; ring
  have a4 : h * dV ≤ h * Λ ^ 2 * dV := by
    have : h * 1 * dV ≤ h * Λ ^ 2 * dV := by gcongr
    linarith
  rw [← hN, ← hQ]
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have ex : 15 * h * (s + w + 4 * q + Λ ^ 2 * dV + h ^ 2 * (54 * 6404 ^ 2 * Λ ^ 4 * (1 + A ^ 8 + 768) + 6 * Λ ^ 2 * (P2 + T2 + 4))) =
      15 * (h * s) + 15 * (h * w) + 60 * (h * q) + 15 * (h * Λ ^ 2 * dV) +
        15 * (h * (h ^ 2 * (54 * 6404 ^ 2 * Λ ^ 4 * (1 + A ^ 8 + 768) + 6 * Λ ^ 2 * (P2 + T2 + 4)))) := by ring
  rw [ex]
  nlinarith

/-- The mean of the squared distance after one step. -/
theorem num_V {h Λ e r tl P2 T2 N G s q dX dV : ℝ} (L1 : 1 ≤ Λ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (he : h ^ 2 ≤ e) (P0 : 0 ≤ P2) (T0 : 0 ≤ T2)
    (V0 : 0 ≤ dV) (X0 : 0 ≤ dX) (s0 : 0 ≤ s) (q0 : 0 ≤ q) (l0 : 0 ≤ tl) (hN : 1 + P2 + T2 ≤ N)
    (hG : G ≤ (1 + 16 * (h * Λ ^ 2)) * dV + 15 * (h * s) + 60 * (h * q) + 3 * 10 ^ 13 * (Λ ^ 4 * h * (e * N)))
    (hs : s ≤ 2 * Λ ^ 2 * dX + Λ ^ 2 * h ^ 2 / 2) (hq : q ≤ 3 * (s + dV * T2 + r ^ 2)) (hT : dV * T2 ≤ 4 * Λ * dV + (2 + 2 * P2) * tl) :
    (1 + h) * dX + 3 / 2 * h * dV + (1 + 3 / 2 * h) * G + 18 * Λ ^ 2 * h ^ 3 * (P2 + T2 + 4) ≤
      (1 + c1 Λ * h) * (dX + dV) + c1 Λ * h * (r ^ 2 + (1 + P2) * tl + e * N) := by
  have e0 : 0 ≤ e := (sq_nonneg h).trans he
  have N1 : 1 ≤ N := by linarith
  have L0 : 0 ≤ Λ := by linarith
  have l2 : 1 ≤ Λ ^ 2 := one_le_pow₀ L1
  have l12 : Λ ≤ Λ ^ 2 := by nlinarith
  have l24 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ L1 (by norm_num)
  have l4 : 1 ≤ Λ ^ 4 := one_le_pow₀ L1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Λ ^ 4 * h * (e * N) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = Λ ^ 4 * h := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; positivity
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  rw [← hQ] at hG
  -- the terms with `h ^ 2`
  have G1 : (1 + 3 / 2 * h) * G ≤ (1 + 42 * (h * Λ ^ 2)) * dV + 38 * (h * s) + 150 * (h * q) + 75 * 10 ^ 12 * Q := by
    have k1 : (1 + 3 / 2 * h) * (1 + 16 * (h * Λ ^ 2)) ≤ 1 + 42 * (h * Λ ^ 2) := by
      have : h * (h * Λ ^ 2) ≤ 1 * (h * Λ ^ 2) := by gcongr
      nlinarith
    have k2 : 1 + 3 / 2 * h ≤ 5 / 2 := by linarith
    have hs0 : 0 ≤ h * s := by positivity
    have hq0 : 0 ≤ h * q := by positivity
    calc (1 + 3 / 2 * h) * G ≤ (1 + 3 / 2 * h) * ((1 + 16 * (h * Λ ^ 2)) * dV + 15 * (h * s) + 60 * (h * q) + 3 * 10 ^ 13 * Q) := by gcongr
      _ = ((1 + 3 / 2 * h) * (1 + 16 * (h * Λ ^ 2))) * dV + (1 + 3 / 2 * h) * (15 * (h * s) + 60 * (h * q) + 3 * 10 ^ 13 * Q) := by ring
      _ ≤ (1 + 42 * (h * Λ ^ 2)) * dV + 5 / 2 * (15 * (h * s) + 60 * (h * q) + 3 * 10 ^ 13 * Q) := by gcongr
      _ ≤ _ := by linarith
  have k3 : 18 * Λ ^ 2 * h ^ 3 * (P2 + T2 + 4) ≤ 72 * Q := by
    have : P2 + T2 + 4 ≤ 4 * N := by linarith
    calc _ = 18 * Λ ^ 2 * h * (h ^ 2 * (P2 + T2 + 4)) := by ring
      _ ≤ 18 * Λ ^ 4 * h * (e * (4 * N)) := by gcongr
      _ = _ := by rw [hQ]; ring
  have k4 : h * q ≤ 3 * (h * s) + 3 * (h * (dV * T2)) + 3 * (h * r ^ 2) := by nlinarith
  have k5 : h * (dV * T2) ≤ 4 * (h * Λ ^ 2 * dV) + 2 * (h * ((1 + P2) * tl)) := by
    have : h * (dV * T2) ≤ h * (4 * Λ ^ 2 * dV + (2 + 2 * P2) * tl) := by
      have := hT.trans (by gcongr : 4 * Λ * dV + (2 + 2 * P2) * tl ≤ 4 * Λ ^ 2 * dV + (2 + 2 * P2) * tl)
      gcongr
    linarith
  have k6 : h * s ≤ 2 * (h * Λ ^ 2 * dX) + Q := by
    have a : Λ ^ 2 * h ^ 2 / 2 ≤ Λ ^ 4 * (e * N) := by
      have : Λ ^ 2 * h ^ 2 ≤ Λ ^ 4 * (e * N) := by
        have : h ^ 2 ≤ e * N := by nlinarith
        gcongr
      have : 0 ≤ Λ ^ 4 * (e * N) := by positivity
      linarith
    calc h * s ≤ h * (2 * Λ ^ 2 * dX + Λ ^ 4 * (e * N)) := by
          have := hs.trans (add_le_add_right a (2 * Λ ^ 2 * dX))
          gcongr
      _ = _ := by rw [hQ]; ring
  have m1 : h * Λ ^ 2 * dX ≤ g * dX := by rw [hg]; calc _ ≤ h * Λ ^ 4 * dX := by gcongr
                                              _ = _ := by ring
  have m2 : h * Λ ^ 2 * dV ≤ g * dV := by rw [hg]; calc _ ≤ h * Λ ^ 4 * dV := by gcongr
                                              _ = _ := by ring
  have hg1 : h ≤ g := by rw [hg]; nlinarith
  have m3 : h * r ^ 2 ≤ g * r ^ 2 := by gcongr
  have m4 : h * ((1 + P2) * tl) ≤ g * ((1 + P2) * tl) := by gcongr
  have m5 : h * dX ≤ g * dX := by gcongr
  have m6 : h * dV ≤ g * dV := by gcongr
  have n1 : 0 ≤ g * r ^ 2 := by positivity
  have n2 : 0 ≤ g * ((1 + P2) * tl) := by positivity
  have n3 : 0 ≤ g * dX := by positivity
  have n4 : 0 ≤ g * dV := by positivity
  have ex : (1 + c1 Λ * h) * (dX + dV) + c1 Λ * h * (r ^ 2 + (1 + P2) * tl + e * N) = dX + dV + 10 ^ 14 * (g * dX) + 10 ^ 14 * (g * dV) +
      10 ^ 14 * (g * r ^ 2) + 10 ^ 14 * (g * ((1 + P2) * tl)) + 10 ^ 14 * Q := by rw [c1, hg, hQ]; ring
  rw [ex]
  nlinarith

end num

end RTS.GelStep
