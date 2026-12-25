import RTS.Langevin.GeneralTargets.NormalVectorMeans
/-!
# The velocity in one step (paper: `thm:langevin-general`)

All velocities are divided by `√D`, so the ray tracer has a unit vector `u`. It makes the kick with the rapidity vector `(κ h) S + β ζ`, where
`κ = D/(D-1)`, `S` is the score at the midpoint divided by `√D`, and `β = bet D γ h`. The reference chain moves its velocity `p` to
`p + h T - γ h p + α ζ` with the same normal vector `ζ`, up to an error of order `h²`. Here `T` is its score divided by `√D`, and
`α = alp D γ h`. The difference `u - p` changes by `fluc + rest`. The part `fluc` has mean zero and a mean square of order `h (1/D + h²)`.
The part `rest` contains the difference of the scores, the friction, the term `h (u·S) u` of the constraint, and terms of order `h/D` and `h²`.
`GelOne.vel_mean` collects these bounds.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelVel
open Sampler AnisoKick GelKick GelNoise
open ConstFrictionMoments (HI)

/-- The factor of the normal vector in the rapidity vector of the kick. -/
noncomputable def bet (D γ h : ℝ) : ℝ := D / (D - 1) * √(2 * γ * h) / √D

/-- The factor of the normal vector in the reference chain, divided by `√D`. -/
noncomputable def alp (D γ h : ℝ) : ℝ := √(1 - exp (-(2 * γ * h))) / √D

section num
variable {D γ h Λ : ℝ}

theorem kap (hD : 2 ≤ D) : 1 ≤ D / (D - 1) ∧ D / (D - 1) ≤ 2 ∧ D / (D - 1) - 1 ≤ 2 / D := by
  have d1 : 0 < D - 1 := by linarith
  have d0 : 0 < D := by linarith
  refine ⟨by rw [le_div_iff₀ d1]; linarith, by rw [div_le_iff₀ d1]; linarith, ?_⟩
  have e : D / (D - 1) - 1 = 1 / (D - 1) := by field_simp; ring
  rw [e, div_le_div_iff₀ d1 d0]; linarith

theorem exp_two {t : ℝ} (t0 : 0 ≤ t) : exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h := quadratic_le_exp_of_nonneg t0
  have p : 0 < 1 - t + t ^ 2 / 2 := by nlinarith [sq_nonneg (t - 1)]
  have q : 0 < exp (-t) := exp_pos _
  have k : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have m : 1 ≤ (1 - t + t ^ 2 / 2) * exp t := by nlinarith [mul_le_mul_of_nonneg_left h p.le, sq_nonneg (t ^ 2)]
  have := mul_le_mul_of_nonneg_left m q.le
  nlinarith

/-- `√t` against `√(1 - e^{-t})`. -/
theorem root_diff {t : ℝ} (t0 : 0 ≤ t) : (√t - √(1 - exp (-t))) ^ 2 ≤ t ^ 3 / 4 := by
  rcases t0.eq_or_lt with rfl | tp
  · simp
  obtain ⟨x, hx⟩ : ∃ x, x = √t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = √(1 - exp (-t)) := ⟨_, rfl⟩
  have e1 : exp (-t) ≤ 1 := by rw [exp_le_one_iff]; linarith
  have x2 : x ^ 2 = t := by rw [hx, sq_sqrt t0]
  have y2 : y ^ 2 = 1 - exp (-t) := by rw [hy, sq_sqrt (by linarith)]
  have x0 : 0 < x := by rw [hx]; exact sqrt_pos.mpr tp
  have y0 : 0 ≤ y := by rw [hy]; exact sqrt_nonneg _
  have yx : y ≤ x := by rw [hx, hy]; exact sqrt_le_sqrt (by linarith [add_one_le_exp (-t)])
  have b := exp_two t0
  have k : (x - y) * x ≤ t ^ 2 / 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr yx) y0]
  have k0 : 0 ≤ (x - y) * x := mul_nonneg (sub_nonneg.mpr yx) x0.le
  have k2 : ((x - y) * x) ^ 2 ≤ (t ^ 2 / 2) ^ 2 := pow_le_pow_left₀ k0 k 2
  rw [mul_pow, x2] at k2
  rw [← hx, ← hy]
  have : (x - y) ^ 2 * t ≤ t ^ 3 / 4 * t := by nlinarith
  exact le_of_mul_le_mul_right this tp

theorem bet_sq (hD : 2 ≤ D) (g0 : 0 ≤ γ) (h0 : 0 ≤ h) : bet D γ h ^ 2 * D = (D / (D - 1)) ^ 2 * (2 * γ * h) := by
  have d0 : 0 < D := by linarith
  rw [bet, div_pow, mul_pow, sq_sqrt (by positivity : 0 ≤ 2 * γ * h), sq_sqrt d0.le]
  field_simp

/-- The friction coefficient of the kick. -/
theorem bet_half (hD : 2 ≤ D) (g0 : 0 ≤ γ) (h0 : 0 ≤ h) : bet D γ h ^ 2 * ((D - 1) / 2) = D / (D - 1) * (γ * h) := by
  have d0 : 0 < D := by linarith
  have d1 : D - 1 ≠ 0 := by linarith
  have e := bet_sq hD g0 h0
  have : bet D γ h ^ 2 = (D / (D - 1)) ^ 2 * (2 * γ * h) / D := by rw [← e]; field_simp
  rw [this]; field_simp

theorem bet_le (hD : 2 ≤ D) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (h0 : 0 ≤ h) : bet D γ h ^ 2 * D ≤ 8 * Λ * h := by
  obtain ⟨k1, k2, -⟩ := kap hD
  rw [bet_sq hD g0 h0]
  have : (D / (D - 1)) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by linarith) k2 2
  calc _ ≤ 2 ^ 2 * (2 * Λ * h) := by gcongr
    _ = _ := by ring

/-- The two noise factors agree up to `O(√h/D + h^{3/2})`. -/
theorem bet_alp (hD : 2 ≤ D) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (h0 : 0 ≤ h) :
    (bet D γ h - alp D γ h) ^ 2 * D ≤ 16 * (Λ * h / D ^ 2) + 4 * (Λ ^ 3 * h ^ 3) := by
  have d0 : 0 < D := by linarith
  obtain ⟨k1, k2, k3⟩ := kap hD
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * γ * h := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have tL : t ≤ 2 * (Λ * h) := by rw [ht]; nlinarith
  have s : √t ^ 2 = t := sq_sqrt t0
  have e : (bet D γ h - alp D γ h) ^ 2 * D = ((D / (D - 1) - 1) * √t + (√t - √(1 - exp (-t)))) ^ 2 := by
    rw [bet, alp, ← ht, ← sub_div, div_pow, sq_sqrt d0.le, div_mul_cancel₀ _ d0.ne']; ring
  have r := root_diff t0
  have q : (D / (D - 1) - 1) ^ 2 ≤ (2 / D) ^ 2 := pow_le_pow_left₀ (by linarith) k3 2
  have m1 : ((D / (D - 1) - 1) * √t) ^ 2 ≤ 4 / D ^ 2 * (2 * (Λ * h)) := by
    rw [mul_pow, s]
    calc _ ≤ (2 / D) ^ 2 * (2 * (Λ * h)) := by gcongr
      _ = _ := by ring
  have m2 : t ^ 3 ≤ (2 * (Λ * h)) ^ 3 := pow_le_pow_left₀ t0 tL 3
  rw [e]
  have a := add_sq_le (a := (D / (D - 1) - 1) * √t) (b := √t - √(1 - exp (-t)))
  calc _ ≤ 2 * (4 / D ^ 2 * (2 * (Λ * h)) + (2 * (Λ * h)) ^ 3 / 4) := a.trans (by linarith)
    _ = _ := by ring

/-- The remainder of the kick for a score part of length `a` and a noise part of length `b`. -/
theorem rest_num {A z a b : ℝ} (L1 : 1 ≤ Λ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (A0 : 0 ≤ A) (z0 : 0 ≤ z) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (ha : a ≤ 2 * h * A) (hb : b ^ 2 ≤ 8 * Λ * h * z) :
    a ^ 2 + 8 * (a * (a + b) ^ 2) + 24 * (a + b) ^ 4 ≤ 6404 * Λ ^ 2 * h ^ 2 * (1 + A ^ 2 + z) ^ 2 := by
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + A ^ 2 + z := ⟨_, rfl⟩
  have W1 : 1 ≤ W := by rw [hW]; nlinarith [sq_nonneg A]
  have L0 : 0 ≤ Λ := by linarith
  have a2 : a ^ 2 ≤ 4 * h ^ 2 * A ^ 2 := by
    calc a ^ 2 ≤ (2 * h * A) ^ 2 := pow_le_pow_left₀ a0 ha 2
      _ = _ := by ring
  have hh : h ^ 2 ≤ Λ * h := by nlinarith
  have P : (a + b) ^ 2 ≤ 16 * Λ * h * W := by
    have a3 : 4 * h ^ 2 * A ^ 2 ≤ 4 * (Λ * h) * A ^ 2 := by gcongr
    have : 0 ≤ Λ * h := by positivity
    rw [hW]
    nlinarith [add_sq_le (a := a) (b := b), mul_nonneg this (sq_nonneg A), mul_nonneg this z0]
  have P4 : (a + b) ^ 4 ≤ 256 * Λ ^ 2 * h ^ 2 * W ^ 2 := by
    calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
      _ ≤ (16 * Λ * h * W) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) P 2
      _ = _ := by ring
  have AW : A ≤ W := by rw [hW]; nlinarith [sq_nonneg (A - 1)]
  have A2 : A ^ 2 ≤ W := by rw [hW]; linarith
  have aP : a * (a + b) ^ 2 ≤ 32 * Λ * h ^ 2 * W ^ 2 := by
    calc a * (a + b) ^ 2 ≤ (2 * h * W) * (16 * Λ * h * W) := by
          have : a ≤ 2 * h * W := ha.trans (by gcongr)
          gcongr
      _ = _ := by ring
  have W2 : W ≤ W ^ 2 := by nlinarith
  have L2 : Λ ≤ Λ ^ 2 := by nlinarith
  have L3 : 1 ≤ Λ ^ 2 := by nlinarith
  have q : 0 ≤ h ^ 2 * W ^ 2 := by positivity
  have r1 : a ^ 2 ≤ 4 * (Λ ^ 2 * (h ^ 2 * W ^ 2)) := by
    calc a ^ 2 ≤ 4 * h ^ 2 * W ^ 2 := a2.trans (by gcongr)
      _ = 4 * (1 * (h ^ 2 * W ^ 2)) := by ring
      _ ≤ _ := by gcongr
  have r2 : a * (a + b) ^ 2 ≤ 32 * (Λ ^ 2 * (h ^ 2 * W ^ 2)) := by
    calc _ ≤ 32 * (Λ * (h ^ 2 * W ^ 2)) := aP.trans (le_of_eq (by ring))
      _ ≤ _ := by gcongr
  have r3 : (a + b) ^ 4 ≤ 256 * (Λ ^ 2 * (h ^ 2 * W ^ 2)) := P4.trans (le_of_eq (by ring))
  rw [← hW]
  calc _ ≤ 4 * (Λ ^ 2 * (h ^ 2 * W ^ 2)) + 8 * (32 * (Λ ^ 2 * (h ^ 2 * W ^ 2))) + 24 * (256 * (Λ ^ 2 * (h ^ 2 * W ^ 2))) := by linarith
    _ = _ := by ring

theorem sq_three (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem sq_five (a b c d e : ℝ) : (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e), sq_nonneg (b - c), sq_nonneg (b - d),
    sq_nonneg (b - e), sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]

end num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

theorem norm_four (a b c d : E) : ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := norm_add₄_le
  have k := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖),
    sq_nonneg (‖c‖ - ‖d‖)]

/-- A square of a difference that changes by a part `m` and a small part `R`. -/
theorem young {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (w m R : E) :
    ‖w + m + R‖ ^ 2 ≤ (1 + h) * ‖w‖ ^ 2 + 2 * ⟪w, m⟫ + 2 * ‖m‖ ^ 2 + 3 / h * ‖R‖ ^ 2 := by
  have e : ‖w + m + R‖ ^ 2 = ‖w‖ ^ 2 + 2 * ⟪w, m⟫ + 2 * ⟪w, R⟫ + ‖m + R‖ ^ 2 := by
    rw [add_assoc, norm_add_sq_real, inner_add_right]; ring
  have a : ‖m + R‖ ^ 2 ≤ 2 * ‖m‖ ^ 2 + 2 * ‖R‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le m R) 2
    nlinarith [sq_nonneg (‖m‖ - ‖R‖)]
  have b := (le_abs_self _).trans (abs_real_inner_le_norm w R)
  have c : 2 * (‖w‖ * ‖R‖) ≤ h * ‖w‖ ^ 2 + 1 / h * ‖R‖ ^ 2 := by
    have := sq_nonneg (h * ‖w‖ - ‖R‖)
    have k : h * ‖w‖ ^ 2 + 1 / h * ‖R‖ ^ 2 - 2 * (‖w‖ * ‖R‖) = (h * ‖w‖ - ‖R‖) ^ 2 / h := by field_simp; ring
    have := div_nonneg this h0.le
    linarith
  have d : 2 * ‖R‖ ^ 2 ≤ 2 / h * ‖R‖ ^ 2 := by
    have : 2 ≤ 2 / h := by rw [le_div_iff₀ h0]; linarith
    gcongr
  have f : 3 / h * ‖R‖ ^ 2 = 1 / h * ‖R‖ ^ 2 + 2 / h * ‖R‖ ^ 2 := by ring
  linarith

/-- The part of the change that has mean zero. -/
noncomputable def fluc (a : E) (β α : ℝ) (u ζ : E) : E :=
  ((β - α) • ζ - (β * ⟪ζ, u⟫) • u) + β • crs u a ζ + β ^ 3 • cub u ζ + β ^ 2 • qc u ζ

/-- **The change of the difference of the velocities.** Here `r` is the remainder of the kick and `ρ` the one of the reference step. -/
theorem change {D γ h β α : ℝ} (e : β ^ 2 * ((D - 1) / 2) = D / (D - 1) * (γ * h)) (hd : D = dd) (u p S T ζ k p' : E) :
    k - p' = (u - p) + fluc ((D / (D - 1) * h) • S) β α u ζ +
      (h • (S - T) + (((D / (D - 1) - 1) * h) • S - ((D / (D - 1) - 1) * (γ * h)) • u) - (D / (D - 1) * h * ⟪u, S⟫) • u -
        (γ * h) • (u - p) + ((k - (u + proj u ((D / (D - 1) * h) • S) + proj u (β • ζ) + qua u (β • ζ) +
          crs u ((D / (D - 1) * h) • S) (β • ζ) + cub u (β • ζ))) - (p' - (p + h • T - (γ * h) • p + α • ζ)))) := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = D / (D - 1) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (κ * h) • S := ⟨_, rfl⟩
  rw [← hκ, ← ha]
  rw [← hκ] at e
  have q1 : proj u (β • ζ) = β • ζ - (β * ⟪ζ, u⟫) • u := by rw [proj, real_inner_smul_right, real_inner_comm]
  have q2 : crs u a (β • ζ) = β • crs u a ζ := by simp only [crs, real_inner_smul_right]; module
  have nb : ‖β • ζ‖ ^ 2 = β ^ 2 * ‖ζ‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have q3 : cub u (β • ζ) = β ^ 3 • cub u ζ := by simp only [cub, real_inner_smul_right, nb]; module
  have q4 : qua u (β • ζ) = β ^ 2 • qua u ζ := by simp only [qua, real_inner_smul_right, nb]; module
  have q5 : proj u a = (κ * h) • S - (κ * h * ⟪u, S⟫) • u := by rw [proj, ha, real_inner_smul_right]
  have e2 : (β ^ 2 * ((D - 1) / 2)) • u = (κ * (γ * h)) • u := by rw [e]
  rw [fluc, qc, ← hd, q1, q2, q3, q4, q5]
  generalize crs u a ζ = C
  generalize cub u ζ = B
  generalize qua u ζ = Q
  linear_combination (norm := module) (-1 : ℝ) • e2

theorem fluc_le {D β α : ℝ} (D0 : 0 < D) (a : E) (u : Dir E) (ζ : E) :
    ‖fluc a β α (u : E) ζ‖ ^ 2 ≤ 4 * (2 * ((β - α) ^ 2 * D) * (‖ζ‖ ^ 2 / D) + 2 * β ^ 2 * ⟪ζ, (u : E)⟫ ^ 2 +
      16 * ‖a‖ ^ 2 * (β ^ 2 * D) * (‖ζ‖ ^ 2 / D) + 4 * (β ^ 2 * D) ^ 3 * (‖ζ‖ ^ 2 / D) ^ 3 + β ^ 4 * hq (u : E) ζ) := by
  have hu := norm_dir u
  have ns : ∀ (c : ℝ) (x : E), ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := fun c x => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have t1 : ‖(β - α) • ζ - (β * ⟪ζ, (u : E)⟫) • (u : E)‖ ^ 2 ≤ 2 * (β - α) ^ 2 * ‖ζ‖ ^ 2 + 2 * β ^ 2 * ⟪ζ, (u : E)⟫ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ((β - α) • ζ) ((β * ⟪ζ, (u : E)⟫) • (u : E))) 2
    have k1 := ns (β - α) ζ
    have k2 := ns (β * ⟪ζ, (u : E)⟫) (u : E)
    rw [hu] at k2
    nlinarith [sq_nonneg (‖(β - α) • ζ‖ - ‖(β * ⟪ζ, (u : E)⟫) • (u : E)‖)]
  have t2 : ‖β • crs (u : E) a ζ‖ ^ 2 ≤ 16 * ‖a‖ ^ 2 * β ^ 2 * ‖ζ‖ ^ 2 := by
    rw [ns]
    have := pow_le_pow_left₀ (norm_nonneg _) (crs_le hu a ζ) 2
    calc _ ≤ β ^ 2 * (4 * (‖a‖ * ‖ζ‖)) ^ 2 := by gcongr
      _ = _ := by ring
  have t3 : ‖β ^ 3 • cub (u : E) ζ‖ ^ 2 ≤ 4 * (β ^ 2) ^ 3 * (‖ζ‖ ^ 2) ^ 3 := by
    rw [ns]
    have := pow_le_pow_left₀ (norm_nonneg _) (cub_le hu ζ) 2
    calc _ ≤ (β ^ 3) ^ 2 * (2 * ‖ζ‖ ^ 3) ^ 2 := by gcongr
      _ = _ := by ring
  have t4 : ‖β ^ 2 • qc (u : E) ζ‖ ^ 2 ≤ β ^ 4 * hq (u : E) ζ := by
    rw [ns]
    calc _ ≤ (β ^ 2) ^ 2 * hq (u : E) ζ := by gcongr; exact qc_le u ζ
      _ = _ := by ring
  have s1 : ((β - α) ^ 2 * D) * (‖ζ‖ ^ 2 / D) = (β - α) ^ 2 * ‖ζ‖ ^ 2 := by field_simp
  have s2 : (β ^ 2 * D) * (‖ζ‖ ^ 2 / D) = β ^ 2 * ‖ζ‖ ^ 2 := by field_simp
  have s3 : (β ^ 2 * D) ^ 3 * (‖ζ‖ ^ 2 / D) ^ 3 = (β ^ 2) ^ 3 * (‖ζ‖ ^ 2) ^ 3 := by rw [← mul_pow, s2, mul_pow]
  refine (norm_four _ _ _ _).trans ?_
  nlinarith

end RTS.GelVel
