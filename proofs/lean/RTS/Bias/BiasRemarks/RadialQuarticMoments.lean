import Mathlib

/-!
# Moments of the radial quartic target (paper: Section 2.4, after `thm:omega-L`)

`M` is the mean of a polynomial in `ρ = |x|²/D` under the density proportional to `exp(-|x|²/2 - |x|⁴/(4D))`. Integration by parts gives
`M[(1 - ρ - ρ²) h] = -(2/D) M[ρ h']` for every polynomial `h` (field `ibp`). With `a² + a = 1` this makes the moments of `ρ - a` small:
`M (ρ - a)² ≤ 2/D` and `M (ρ - a)⁴ ≤ 24/D²`. The potential is `L = D (ρ/2 + ρ²/4)` up to a constant. With `J = M[ρ (1+ρ)²]`, the mean square of the
first derivative of `L` along the flow, and `T`, the polynomial whose mean is the mean square of the second derivative,
`ratio_bound` states `J² ≤ Var L · M T ≤ (1 + 826/D) J²`.
-/

open Polynomial

namespace RTS.TextCleanRadialPoly

/-- Integration by parts, positivity and normalisation of the mean of polynomials in `ρ`. -/
structure Fun (D : ℝ) (M : ℝ[X] →ₗ[ℝ] ℝ) : Prop where
  two : 2 ≤ D
  one : M 1 = 1
  pos : ∀ p : ℝ[X], (∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t) → 0 ≤ M p
  ibp : ∀ h : ℝ[X], M ((1 - X - X ^ 2) * h) = -(2 / D) * M (X * derivative h)

variable {D : ℝ} {M : ℝ[X] →ₗ[ℝ] ℝ}

namespace Fun

theorem mono (F : Fun D M) {p q : ℝ[X]} (h : ∀ t : ℝ, 0 ≤ t → p.eval t ≤ q.eval t) : M p ≤ M q := by
  have := F.pos (q - p) fun t ht => by rw [eval_sub]; exact sub_nonneg.mpr (h t ht)
  rw [map_sub] at this; linarith

omit D in
theorem congr {p q : ℝ[X]} (h : ∀ t : ℝ, p.eval t = q.eval t) : M p = M q := by rw [Polynomial.funext h]

theorem smul (c : ℝ) (p : ℝ[X]) : M (C c * p) = c * M p := by rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- The recursion of the moments. -/
theorem recur (F : Fun D M) (k : ℕ) : M (X ^ (k + 1)) + M (X ^ (k + 2)) = (1 + 2 * k / D) * M (X ^ k) := by
  have h := F.ibp (X ^ k)
  have e1 : (1 - X - X ^ 2) * X ^ k = X ^ k - (X ^ (k + 1) + X ^ (k + 2) : ℝ[X]) := by ring
  have e2 : (X * derivative (X ^ k) : ℝ[X]) = C (k : ℝ) * X ^ k := by
    rw [derivative_X_pow]
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel]; ring
  rw [e1, e2, map_sub, map_add, smul] at h
  have : (1 + 2 * (k : ℝ) / D) * M (X ^ k) = M (X ^ k) + 2 / D * (k * M (X ^ k)) := by ring
  rw [this]; linarith

theorem nn (F : Fun D M) (k : ℕ) : 0 ≤ M (X ^ k) := F.pos _ fun t ht => by rw [eval_pow, eval_X]; positivity

theorem step (F : Fun D M) (k : ℕ) : M (X ^ (k + 2)) ≤ (1 + k) * M (X ^ k) := by
  have h := F.recur k
  have h1 := F.nn (k + 1)
  have h0 := F.nn k
  have hD := F.two
  have : 2 * (k : ℝ) / D ≤ k := by rw [div_le_iff₀ (by linarith)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith

/-- The first six moments. -/
theorem moments (F : Fun D M) : M X ≤ 1 ∧ M (X ^ 2) ≤ 1 ∧ M X + M (X ^ 2) = 1 ∧ M (X ^ 3) ≤ 2 ∧ M (X ^ 4) ≤ 3 ∧ M (X ^ 5) ≤ 8 ∧ M (X ^ 6) ≤ 15 := by
  have r0 := F.recur 0
  have h1 := F.nn 1
  have h2 := F.nn 2
  have s1 := F.step 1
  have s2 := F.step 2
  have s3 := F.step 3
  have s4 := F.step 4
  have o := F.one
  norm_num at r0 s1 s2 s3 s4 h1
  rw [o] at r0
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Fun

variable {a : ℝ}

/-- `M (ρ - a)² (ρ + a + 1) = (2/D) M ρ`. -/
theorem q2 (F : Fun D M) (ha : a ^ 2 + a = 1) : M ((X - C a) ^ 2 * (X + C (a + 1))) ≤ 2 / D := by
  have h := F.ibp (X - C a)
  have hD := F.two
  have e1 : M ((1 - X - X ^ 2) * (X - C a)) = -M ((X - C a) ^ 2 * (X + C (a + 1))) := by
    rw [← map_neg]; refine Fun.congr fun t => ?_
    simp only [eval_mul, eval_sub, eval_one, eval_X, eval_pow, eval_C, eval_neg, eval_add]
    linear_combination (-(t - a)) * ha
  have e2 : (X * derivative (X - C a) : ℝ[X]) = X := by simp
  rw [e1, e2] at h
  have m1 := F.moments.1
  have : 2 / D * M X ≤ 2 / D * 1 := by gcongr
  linarith

/-- The same with a factor `ρ`. -/
theorem q2X (F : Fun D M) (a0 : 0 < a) (ha : a ^ 2 + a = 1) : M ((X - C a) ^ 2 * (X + C (a + 1)) * X) ≤ 4 / D := by
  have h := F.ibp ((X - C a) * X)
  have hD := F.two
  have e1 : M ((1 - X - X ^ 2) * ((X - C a) * X)) = -M ((X - C a) ^ 2 * (X + C (a + 1)) * X) := by
    rw [← map_neg]; refine Fun.congr fun t => ?_
    simp only [eval_mul, eval_sub, eval_one, eval_X, eval_pow, eval_C, eval_neg, eval_add]
    linear_combination (-((t - a) * t)) * ha
  have e2 : M (X * derivative ((X - C a) * X)) ≤ M (C 2 * X ^ 2) := by
    refine F.mono fun t ht => ?_
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_mul, eval_sub, eval_one, eval_X, eval_pow, eval_C, eval_add,
      eval_zero]
    nlinarith [mul_nonneg ht a0.le]
  rw [Fun.smul] at e2
  rw [e1] at h
  have m2 := F.moments.2.1
  have : 2 / D * M (X * derivative ((X - C a) * X)) ≤ 2 / D * 2 := by gcongr; linarith
  have e3 : 2 / D * 2 = 4 / D := by ring
  linarith

/-- `M (ρ - a)⁴ (ρ + a + 1) ≤ 24/D²`. -/
theorem q4 (F : Fun D M) (a0 : 0 < a) (ha : a ^ 2 + a = 1) : M ((X - C a) ^ 4 * (X + C (a + 1))) ≤ 24 / D ^ 2 := by
  have h := F.ibp ((X - C a) ^ 3)
  have hD := F.two
  have e1 : M ((1 - X - X ^ 2) * (X - C a) ^ 3) = -M ((X - C a) ^ 4 * (X + C (a + 1))) := by
    rw [← map_neg]; refine Fun.congr fun t => ?_
    simp only [eval_mul, eval_sub, eval_one, eval_X, eval_pow, eval_C, eval_neg, eval_add]
    linear_combination (-(t - a) ^ 3) * ha
  have e2 : M (X * derivative ((X - C a) ^ 3)) ≤ M (C 3 * ((X - C a) ^ 2 * (X + C (a + 1)) * X)) := by
    refine F.mono fun t ht => ?_
    simp only [derivative_pow, derivative_sub, derivative_X, derivative_C, eval_mul, eval_sub, eval_one, eval_X, eval_pow, eval_C, eval_add,
      eval_zero]
    norm_num
    have : 0 ≤ (t - a) ^ 2 * t * (t + a) := by positivity
    nlinarith
  rw [Fun.smul] at e2
  rw [e1] at h
  have m2 := q2X F a0 ha
  have : 2 / D * M (X * derivative ((X - C a) ^ 3)) ≤ 2 / D * (3 * (4 / D)) := by gcongr; linarith
  have e3 : 2 / D * (3 * (4 / D)) = 24 / D ^ 2 := by field_simp; ring
  linarith

/-- The same with a factor `ρ`. -/
theorem q4X (F : Fun D M) (a0 : 0 < a) (ha : a ^ 2 + a = 1) : M ((X - C a) ^ 4 * (X + C (a + 1)) * X) ≤ 32 / D ^ 2 := by
  have h := F.ibp ((X - C a) ^ 3 * X)
  have hD := F.two
  have e1 : M ((1 - X - X ^ 2) * ((X - C a) ^ 3 * X)) = -M ((X - C a) ^ 4 * (X + C (a + 1)) * X) := by
    rw [← map_neg]; refine Fun.congr fun t => ?_
    simp only [eval_mul, eval_sub, eval_one, eval_X, eval_pow, eval_C, eval_neg, eval_add]
    linear_combination (-((t - a) ^ 3 * t)) * ha
  have e2 : M (X * derivative ((X - C a) ^ 3 * X)) ≤ M (C 4 * ((X - C a) ^ 2 * (X + C (a + 1)) * X)) := by
    refine F.mono fun t ht => ?_
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, eval_mul, eval_sub, eval_one, eval_X, eval_pow, eval_C,
      eval_add, eval_zero]
    norm_num
    have h1 : 0 ≤ (t - a) ^ 2 * t * (a * 5 + 4) := by positivity
    nlinarith
  rw [Fun.smul] at e2
  rw [e1] at h
  have m2 := q2X F a0 ha
  have : 2 / D * M (X * derivative ((X - C a) ^ 3 * X)) ≤ 2 / D * (4 * (4 / D)) := by gcongr; linarith
  have e3 : 2 / D * (4 * (4 / D)) = 32 / D ^ 2 := by field_simp; ring
  linarith

/-! ### The polynomials of the flow -/

/-- The potential up to a constant, `D (ρ/2 + ρ²/4)`. -/
noncomputable def Lp (D : ℝ) : ℝ[X] := C (D / 4) * (C 2 * X + X ^ 2)

/-- The mean over the direction of the second derivative of `L` along the flow. -/
noncomputable def Gp (D : ℝ) : ℝ[X] := (1 + X) * (1 - X - X ^ 2) + C (2 / D) * X

/-- The coefficient of `(x·u)²` in the second derivative. -/
noncomputable def Bp (D : ℝ) : ℝ[X] := C (2 / D) + C (1 / (D - 1)) * (1 + X) ^ 2

/-- The mean over the direction of the square of the second derivative. -/
noncomputable def Tp (D : ℝ) : ℝ[X] := Gp D ^ 2 + C (2 * (D - 1) / (D + 2)) * (Bp D ^ 2 * X ^ 2)

/-- The mean over the direction of the square of the first derivative. -/
noncomputable def Jp : ℝ[X] := (1 + X) ^ 2 * X

theorem J_ge (F : Fun D M) : 1 ≤ M Jp := by
  have h : M (X + X ^ 2) ≤ M Jp := F.mono fun t ht => by
    simp only [Jp, eval_mul, eval_add, eval_one, eval_X, eval_pow]; nlinarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht]
  rw [map_add, F.moments.2.2.1] at h; exact h

theorem G_mean (F : Fun D M) : M (Gp D) = 0 := by
  have h := F.ibp (1 + X)
  have e : (X * derivative (1 + X) : ℝ[X]) = X := by simp
  rw [e] at h
  rw [Gp, map_add, Fun.smul, mul_comm (1 + X)]; rw [h]; ring

/-- `E[(d²L/dt²) (L - c)] = -E (dL/dt)²` for every constant `c`. -/
theorem mean_GL (F : Fun D M) (c : ℝ) : M (Gp D * (Lp D - C c)) = -M Jp := by
  have hD := F.two
  have h := F.ibp ((1 + X) * (Lp D - C c))
  have e1 : (1 - X - X ^ 2) * ((1 + X) * (Lp D - C c)) = Gp D * (Lp D - C c) - C (2 / D) * (X * (Lp D - C c)) := by rw [Gp]; ring
  have e2 : M (X * derivative ((1 + X) * (Lp D - C c))) = M (X * (Lp D - C c)) + D / 2 * M Jp := by
    rw [← Fun.smul, ← map_add]
    refine Fun.congr fun t => ?_
    simp only [Lp, Jp, derivative_mul, derivative_add, derivative_sub, derivative_one, derivative_X, derivative_C, derivative_X_pow, eval_mul, eval_sub,
      eval_one, eval_X, eval_pow, eval_C, eval_add, eval_zero]
    norm_num; ring
  rw [e1, map_sub, Fun.smul, e2] at h
  have : 2 / D * (D / 2 * M Jp) = M Jp := by field_simp
  linarith

/-- `Var L ≤ E (L - L(a))² ≤ 7 D/8`. -/
theorem V_le (F : Fun D M) (a0 : 0 < a) (ha : a ^ 2 + a = 1) :
    M ((Lp D - C (D / 4 * (2 * a + a ^ 2))) ^ 2) ≤ 7 / 8 * D := by
  have hD := F.two
  have a1 : a < 1 := by nlinarith
  have h : M ((Lp D - C (D / 4 * (2 * a + a ^ 2))) ^ 2) ≤
      M (C (D ^ 2 / 16) * ((X - C a) ^ 2 * (X + C (a + 1)) * X + C 5 * ((X - C a) ^ 2 * (X + C (a + 1))))) := by
    refine F.mono fun t ht => ?_
    simp only [Lp, eval_mul, eval_sub, eval_X, eval_pow, eval_C, eval_add]
    have e : (D / 4 * (2 * t + t ^ 2) - D / 4 * (2 * a + a ^ 2)) ^ 2 = D ^ 2 / 16 * ((t - a) ^ 2 * (t + a + 2) ^ 2) := by ring
    rw [e]
    have h2 : (t + a + 2) ^ 2 ≤ (t + (a + 1)) * (t + 5) := by nlinarith
    have h3 : (t - a) ^ 2 * (t + a + 2) ^ 2 ≤ (t - a) ^ 2 * ((t + (a + 1)) * (t + 5)) := by gcongr
    calc _ ≤ D ^ 2 / 16 * ((t - a) ^ 2 * ((t + (a + 1)) * (t + 5))) := by gcongr
      _ = _ := by ring
  rw [Fun.smul, map_add, Fun.smul] at h
  have h1 := q2X F a0 ha
  have h2 := q2 F ha
  calc _ ≤ D ^ 2 / 16 * (4 / D + 5 * (2 / D)) := h.trans (by gcongr)
    _ = _ := by field_simp; ring

/-- The part of `G` that is not linear in `L`. -/
theorem N_le (F : Fun D M) (a0 : 0 < a) (ha : a ^ 2 + a = 1) :
    M ((Gp D + C (2 * (2 * a + 1) / D) * (Lp D - C (D / 4 * (2 * a + a ^ 2)))) ^ 2) ≤ 216 / D ^ 2 := by
  have hD := F.two
  have D0 : 0 < D := by linarith
  have a1 : a ≤ 3 / 4 := by nlinarith
  have h : M ((Gp D + C (2 * (2 * a + 1) / D) * (Lp D - C (D / 4 * (2 * a + a ^ 2)))) ^ 2) ≤
      M (C 2 * ((X - C a) ^ 4 * (X + C (a + 1)) * X + C 3 * ((X - C a) ^ 4 * (X + C (a + 1)))) + C (8 / D ^ 2) * X ^ 2) := by
    refine F.mono fun t ht => ?_
    simp only [Gp, Lp, eval_mul, eval_sub, eval_X, eval_pow, eval_C, eval_add, eval_one]
    have e : (1 + t) * (1 - t - t ^ 2) + 2 / D * t + 2 * (2 * a + 1) / D * (D / 4 * (2 * t + t ^ 2) - D / 4 * (2 * a + a ^ 2)) =
        -((t - a) ^ 2 * (t + a + 3 / 2)) + 2 * t / D := by
      field_simp
      linear_combination (-(8 * D * (1 + t))) * ha
    rw [e]
    have h1 : (-((t - a) ^ 2 * (t + a + 3 / 2)) + 2 * t / D) ^ 2 ≤ 2 * ((t - a) ^ 4 * (t + a + 3 / 2) ^ 2) + 8 / D ^ 2 * t ^ 2 := by
      have : 8 / D ^ 2 * t ^ 2 = 2 * (2 * t / D) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg ((t - a) ^ 2 * (t + a + 3 / 2) + 2 * t / D)]
    have h2 : (t + a + 3 / 2) ^ 2 ≤ (t + (a + 1)) * (t + 3) := by nlinarith
    have h3 : (t - a) ^ 4 * (t + a + 3 / 2) ^ 2 ≤ (t - a) ^ 4 * ((t + (a + 1)) * (t + 3)) := by gcongr
    nlinarith
  rw [map_add, Fun.smul, map_add, Fun.smul, Fun.smul] at h
  have h1 := q4X F a0 ha
  have h2 := q4 F a0 ha
  have h3 := F.moments.2.1
  calc _ ≤ 2 * (32 / D ^ 2 + 3 * (24 / D ^ 2)) + 8 / D ^ 2 * 1 := h.trans (by gcongr)
    _ = _ := by ring

/-- The variance of the second derivative over the direction. -/
theorem U_le (F : Fun D M) : M (C (2 * (D - 1) / (D + 2)) * (Bp D ^ 2 * X ^ 2)) ≤ 728 / D ^ 2 := by
  have hD := F.two
  have D0 : 0 < D := by linarith
  have h : M (C (2 * (D - 1) / (D + 2)) * (Bp D ^ 2 * X ^ 2)) ≤
      M (C (8 / D ^ 2) * (C 4 * X ^ 2 + C 8 * X ^ 3 + C 8 * X ^ 4 + C 4 * X ^ 5 + X ^ 6)) := by
    refine F.mono fun t ht => ?_
    simp only [Bp, eval_mul, eval_X, eval_pow, eval_C, eval_add, eval_one]
    have c1 : 2 * (D - 1) / (D + 2) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have c2 : 1 / (D - 1) ≤ 2 / D := by rw [div_le_div_iff₀ (by linarith) D0]; linarith
    have c3 : 0 ≤ 1 / (D - 1) := one_div_nonneg.mpr (by linarith)
    have b1 : 2 / D + 1 / (D - 1) * (1 + t) ^ 2 ≤ 2 / D * (1 + (1 + t) ^ 2) := by
      have : 1 / (D - 1) * (1 + t) ^ 2 ≤ 2 / D * (1 + t) ^ 2 := by gcongr
      linarith
    have b0 : 0 ≤ 2 / D + 1 / (D - 1) * (1 + t) ^ 2 := by positivity
    have c0 : 0 ≤ 2 * (D - 1) / (D + 2) := div_nonneg (by linarith) (by linarith)
    calc _ ≤ 2 * ((2 / D * (1 + (1 + t) ^ 2)) ^ 2 * t ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have e : M (C (8 / D ^ 2) * (C 4 * X ^ 2 + C 8 * X ^ 3 + C 8 * X ^ 4 + C 4 * X ^ 5 + X ^ 6)) =
      8 / D ^ 2 * (4 * M (X ^ 2) + 8 * M (X ^ 3) + 8 * M (X ^ 4) + 4 * M (X ^ 5) + M (X ^ 6)) := by simp only [Fun.smul, map_add]
  rw [e] at h
  obtain ⟨-, m2, -, m3, m4, m5, m6⟩ := F.moments
  calc _ ≤ 8 / D ^ 2 * (4 * 1 + 8 * 2 + 8 * 3 + 4 * 8 + 15) := h.trans (by gcongr)
    _ = _ := by ring

/-- **The anharmonicity ratio of the radial quartic is `1 + O(1/D)`**, in terms of the moments. `Lp - M Lp` is the centered potential. -/
theorem ratio_bound (F : Fun D M) :
    0 < M ((Lp D - C (M (Lp D))) ^ 2) ∧ M Jp ^ 2 ≤ M ((Lp D - C (M (Lp D))) ^ 2) * M (Tp D) ∧
      M ((Lp D - C (M (Lp D))) ^ 2) * M (Tp D) ≤ (1 + 826 / D) * M Jp ^ 2 := by
  have hD := F.two
  have D0 : 0 < D := by linarith
  obtain ⟨a, a0, ha⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 + a = 1 := by
    refine ⟨(√5 - 1) / 2, ?_, ?_⟩
    · have : 1 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    · have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num); nlinarith
  have J1 := J_ge F
  set J := M Jp
  set c := M (Lp D) with hc
  set V := M ((Lp D - C c) ^ 2) with hV
  have hU := U_le F
  have hU0 : 0 ≤ M (C (2 * (D - 1) / (D + 2)) * (Bp D ^ 2 * X ^ 2)) := F.pos _ fun t ht => by
    simp only [eval_mul, eval_X, eval_pow, eval_C]
    have c0 : 0 ≤ 2 * (D - 1) / (D + 2) := div_nonneg (by linarith) (by linarith)
    positivity
  have hT : M (Tp D) = M (Gp D ^ 2) + M (C (2 * (D - 1) / (D + 2)) * (Bp D ^ 2 * X ^ 2)) := by rw [Tp, map_add]
  -- the quadratic form of `G` and `L - c`
  have quad : ∀ (b t : ℝ), M ((Gp D + C t * (Lp D - C b)) ^ 2) = M (Gp D ^ 2) - 2 * t * J + t ^ 2 * M ((Lp D - C b) ^ 2) := by
    intro b t
    have e : (Gp D + C t * (Lp D - C b)) ^ 2 = Gp D ^ 2 + (C (2 * t) * (Gp D * (Lp D - C b)) + C (t ^ 2) * (Lp D - C b) ^ 2) := by
      simp only [C_mul, C_pow]
      have : (C (2 : ℝ) : ℝ[X]) = 2 := rfl
      rw [this]; ring
    rw [e, map_add, map_add, Fun.smul, Fun.smul, mean_GL F]; ring
  have sq0 : ∀ p : ℝ[X], 0 ≤ M (p ^ 2) := fun p => F.pos _ fun t _ => by rw [eval_pow]; positivity
  have V0 : 0 ≤ V := sq0 _
  have low : J ^ 2 ≤ V * M (Gp D ^ 2) := by
    have h : ∀ t : ℝ, 0 ≤ V * (t * t) + (-(2 * J)) * t + M (Gp D ^ 2) := fun t => by
      have := sq0 (Gp D + C t * (Lp D - C c)); rw [quad] at this; nlinarith
    have := discrim_le_zero h
    unfold discrim at this; nlinarith
  have Vpos : 0 < V := by
    rcases V0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at low; nlinarith
  -- the variance is at most the mean square about `L(a)`
  set b := D / 4 * (2 * a + a ^ 2)
  set V1 := M ((Lp D - C b) ^ 2) with hV1
  have VV : V ≤ V1 := by
    have e : (Lp D - C b) ^ 2 = (Lp D - C c) ^ 2 + (C (2 * (c - b)) * (Lp D - C c) + C ((c - b) ^ 2) * 1) := by
      simp only [C_mul, C_pow, C_sub]
      have : (C (2 : ℝ) : ℝ[X]) = 2 := rfl
      rw [this]; ring
    have z : M (Lp D - C c) = 0 := by
      have : (C c : ℝ[X]) = C c * 1 := (mul_one _).symm
      rw [map_sub, this, Fun.smul, F.one, mul_one, ← hc, sub_self]
    rw [hV1, e, map_add, map_add, Fun.smul, Fun.smul, z, F.one]
    nlinarith [sq_nonneg (c - b)]
  have hV1le := V_le F a0 ha
  have hN := N_le F a0 ha
  rw [quad] at hN
  set κ := 2 * (2 * a + 1) / D
  have up : V1 * M (Gp D ^ 2) ≤ J ^ 2 + V1 * (216 / D ^ 2) := by
    have h1 : M (Gp D ^ 2) ≤ 216 / D ^ 2 + 2 * κ * J - κ ^ 2 * V1 := by linarith
    have V10 : 0 ≤ V1 := sq0 _
    have h2 := mul_le_mul_of_nonneg_left h1 V10
    nlinarith [sq_nonneg (J - κ * V1)]
  refine ⟨Vpos, ?_, ?_⟩
  · rw [hT]; nlinarith
  · have hT0 : 0 ≤ M (Tp D) := by rw [hT]; linarith [sq0 (Gp D)]
    have V10 : 0 ≤ V1 := sq0 _
    have h1 : V * M (Tp D) ≤ V1 * M (Tp D) := by gcongr
    have h2 : V1 * M (Tp D) ≤ J ^ 2 + V1 * (944 / D ^ 2) := by
      rw [hT, mul_add]
      have : V1 * M (C (2 * (D - 1) / (D + 2)) * (Bp D ^ 2 * X ^ 2)) ≤ V1 * (728 / D ^ 2) := by gcongr
      have e : V1 * (944 / D ^ 2) = V1 * (216 / D ^ 2) + V1 * (728 / D ^ 2) := by ring
      linarith
    have h3 : V1 * (944 / D ^ 2) ≤ 7 / 8 * D * (944 / D ^ 2) := by gcongr
    have h4 : 7 / 8 * D * (944 / D ^ 2) = 826 / D := by field_simp; ring
    have h5 : 826 / D ≤ 826 / D * J ^ 2 := by
      have J2 : 1 ≤ J ^ 2 := by nlinarith
      calc 826 / D = 826 / D * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr
    linarith

end RTS.TextCleanRadialPoly
