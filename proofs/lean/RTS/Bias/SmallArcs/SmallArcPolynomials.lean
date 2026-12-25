import RTS.Bias.SmallArcs.SmallArcMoments

/-!
# The polynomial identities behind the series of the clean bias (paper: `res:clean-series`)

`A0`, `B0`, `C0` are the coefficients of the approximate solution of the Poisson equation, with `φ^DKD` added to the
first. `A1`, …, `C2` are their derivatives along the flow (`stepA0`, …). The averages over the refreshed direction of
the terms of order `S²`, `S⁴` and `S⁶` vanish (`order2`, `order4`, `order6`).
-/

open Real Set MeasureTheory Measure Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.CleanSeriesPoly

open Sampler FlowMap RadialChain CleanSeriesPath CleanSeriesLip CleanSeriesGap CleanSeriesTaylor CleanSeriesMoments

/-! ### The polynomials and their derivatives -/

noncomputable def A0 (c e : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(-c*e/24, 2, 0), (c/12, 1, 0), (-c/12, 0, 2), (-1/24, 0, 0)]

noncomputable def A1 (c e : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(c^2/6 - c*e/6, 1, 1), (-c^2/6, 0, 3)]

noncomputable def A2 (c e : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(-c^3/6 + c^2*e/6, 2, 0), (2*c^3/3 - c^2*e/6, 1, 2), (c^2/6 - c*e/6, 1, 0), (-c^3/2, 0, 4), (-c^2/6 - c*e/3, 0, 2)]

noncomputable def A3 (c e : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(-4*c^4/3 + c^3*e/3, 2, 1), (10*c^4/3 - c^3*e/3, 1, 3), (c^3 + c^2*e, 1, 1), (-2*c^4, 0, 5), (-c^3 - c^2*e, 0, 3),
  (-c*e, 0, 1)]

noncomputable def A4 (c e : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(4*c^5/3 - c^4*e/3, 3, 0), (-34*c^5/3 + 4*c^4*e/3, 2, 2), (-7*c^4/3 - 2*c^3*e/3, 2, 0), (20*c^5 - c^4*e, 1, 4),
  (26*c^4/3 + 13*c^3*e/3, 1, 2), (c^3 + 2*c^2*e, 1, 0), (-10*c^5, 0, 6), (-19*c^4/3 - 11*c^3*e/3, 0, 4), (-c^3 -
  2*c^2*e, 0, 2), (-c*e, 0, 0)]

noncomputable def A5 (c e : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(68*c^6/3 - 8*c^5*e/3, 3, 1), (-308*c^6/3 + 20*c^5*e/3, 2, 3), (-32*c^5 - 8*c^4*e, 2, 1), (140*c^6 - 4*c^5*e, 1, 5),
  (232*c^5/3 + 74*c^4*e/3, 1, 3), (10*c^4 + 10*c^3*e, 1, 1), (-60*c^6, 0, 7), (-136*c^5/3 - 50*c^4*e/3, 0, 5), (-10*c^4
  - 10*c^3*e, 0, 3)]

noncomputable def A6 (c e : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(-68*c^7/3 + 8*c^6*e/3, 4, 0), (992*c^7/3 - 68*c^6*e/3, 3, 2), (164*c^6/3 + 16*c^5*e/3, 3, 0), (-1008*c^7 + 40*c^6*e,
  2, 4), (-436*c^6 - 78*c^5*e, 2, 2), (-42*c^5 - 18*c^4*e, 2, 0), (1120*c^7 - 20*c^6*e, 1, 6), (748*c^6 + 164*c^5*e, 1,
  4), (144*c^5 + 82*c^4*e, 1, 2), (10*c^4 + 10*c^3*e, 1, 0), (-420*c^7, 0, 8), (-1100*c^6/3 - 274*c^5*e/3, 0, 6),
  (-102*c^5 - 64*c^4*e, 0, 4), (-10*c^4 - 10*c^3*e, 0, 2)]

noncomputable def B0 (c a1 a2 a3 : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(a3, 3, 0), (a2, 2, 0), (a1, 1, 0)]

noncomputable def B1 (c a1 a2 a3 : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(6*a3, 2, 1), (4*a2, 1, 1), (2*a1, 0, 1)]

noncomputable def B2 (c a1 a2 a3 : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(-6*a3*c, 3, 0), (6*a3*c, 2, 2), (-4*a2*c + 6*a3, 2, 0), (4*a2*c + 24*a3, 1, 2), (-2*a1*c + 4*a2, 1, 0), (2*a1*c +
  8*a2, 0, 2), (2*a1, 0, 0)]

noncomputable def B3 (c a1 a2 a3 : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(-12*a3*c^2, 3, 1), (12*a3*c^2, 2, 3), (-8*a2*c^2 - 72*a3*c, 2, 1), (8*a2*c^2 + 72*a3*c, 1, 3), (-4*a1*c^2 - 24*a2*c
  + 72*a3, 1, 1), (4*a1*c^2 + 24*a2*c + 48*a3, 0, 3), (24*a2, 0, 1)]

noncomputable def B4 (c a1 a2 a3 : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(12*a3*c^3, 4, 0), (-48*a3*c^3, 3, 2), (8*a2*c^3 + 60*a3*c^2, 3, 0), (36*a3*c^3, 2, 4), (-32*a2*c^3 - 324*a3*c^2, 2,
  2), (4*a1*c^3 + 16*a2*c^2 - 144*a3*c, 2, 0), (24*a2*c^3 + 264*a3*c^2, 1, 4), (-16*a1*c^3 - 104*a2*c^2 - 144*a3*c, 1,
  2), (-4*a1*c^2 - 48*a2*c + 72*a3, 1, 0), (12*a1*c^3 + 88*a2*c^2 + 288*a3*c, 0, 4), (4*a1*c^2 + 48*a2*c + 288*a3, 0,
  2), (24*a2, 0, 0)]

noncomputable def C0 (c b1 b2 b3 b4 : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(b4, 4, 0), (b3, 3, 0), (b2, 2, 0), (b1, 1, 0)]

noncomputable def C1 (c b1 b2 b3 b4 : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(8*b4, 3, 1), (6*b3, 2, 1), (4*b2, 1, 1), (2*b1, 0, 1)]

noncomputable def C2 (c b1 b2 b3 b4 : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(-8*b4*c, 4, 0), (8*b4*c, 3, 2), (-6*b3*c + 8*b4, 3, 0), (6*b3*c + 48*b4, 2, 2), (-4*b2*c + 6*b3, 2, 0), (4*b2*c +
  24*b3, 1, 2), (-2*b1*c + 4*b2, 1, 0), (2*b1*c + 8*b2, 0, 2), (2*b1, 0, 0)]

/-- Lists with the same polynomial have derivatives with the same polynomial. -/
theorem lieL_congr {c : ℝ} {l l' : List (ℝ × ℕ × ℕ)} (h : ∀ R q, evL l R q = evL l' R q) (R q : ℝ) :
    evL (lieL c l) R q = evL (lieL c l') R q := by
  have hq : HasDerivAt (fun t : ℝ => q + (1 - c * (R - q ^ 2)) * t) (1 - c * (R - q ^ 2)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 - c * (R - q ^ 2))).const_add q
  have hR : HasDerivAt (fun t : ℝ => R + 2 * q * t) (2 * q) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * q)).const_add R
  have key : ∀ l, HasDerivAt (fun t : ℝ => evL l (R + 2 * q * t) (q + (1 - c * (R - q ^ 2)) * t))
      (evL (lieL c l) R q) 0 := fun l => by
    have := evL_deriv (c := c) (t := 0) (R := fun t : ℝ => R + 2 * q * t) (q := fun t : ℝ => q + (1 - c * (R - q ^ 2)) * t)
      (hR.congr_deriv (by simp)) (hq.congr_deriv (by simp)) l
    simpa using this
  refine (key l).unique ?_
  simp only [h]
  exact key l'

/-- One derivative, by expansion. -/
local macro "lie_step" d1:ident d2:ident : tactic => `(tactic| (
  intro R q
  simp only [$d1:ident, $d2:ident, lieL, evL, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_zero,
    mul_zero, zero_mul, neg_zero, zero_add, add_zero]
  ring))

section steps

variable (c e a1 a2 a3 b1 b2 b3 b4 : ℝ)

theorem stepA0 : ∀ R q, evL (lieL c (A0 c e)) R q = evL (A1 c e) R q := by lie_step A0 A1

theorem stepA1 : ∀ R q, evL (lieL c (A1 c e)) R q = evL (A2 c e) R q := by lie_step A1 A2

theorem stepA2 : ∀ R q, evL (lieL c (A2 c e)) R q = evL (A3 c e) R q := by lie_step A2 A3

theorem stepA3 : ∀ R q, evL (lieL c (A3 c e)) R q = evL (A4 c e) R q := by lie_step A3 A4

theorem stepA4 : ∀ R q, evL (lieL c (A4 c e)) R q = evL (A5 c e) R q := by lie_step A4 A5

theorem stepA5 : ∀ R q, evL (lieL c (A5 c e)) R q = evL (A6 c e) R q := by lie_step A5 A6

theorem stepB0 : ∀ R q, evL (lieL c (B0 c a1 a2 a3)) R q = evL (B1 c a1 a2 a3) R q := by lie_step B0 B1

theorem stepB1 : ∀ R q, evL (lieL c (B1 c a1 a2 a3)) R q = evL (B2 c a1 a2 a3) R q := by lie_step B1 B2

theorem stepB2 : ∀ R q, evL (lieL c (B2 c a1 a2 a3)) R q = evL (B3 c a1 a2 a3) R q := by lie_step B2 B3

theorem stepB3 : ∀ R q, evL (lieL c (B3 c a1 a2 a3)) R q = evL (B4 c a1 a2 a3) R q := by lie_step B3 B4

theorem stepC0 : ∀ R q, evL (lieL c (C0 c b1 b2 b3 b4)) R q = evL (C1 c b1 b2 b3 b4) R q := by lie_step C0 C1

theorem stepC1 : ∀ R q, evL (lieL c (C1 c b1 b2 b3 b4)) R q = evL (C2 c b1 b2 b3 b4) R q := by lie_step C1 C2

theorem iterA1 (R q : ℝ) : evL (lieL c (A0 c e)) R q = evL (A1 c e) R q :=
  stepA0 c e R q

theorem iterA2 (R q : ℝ) : evL (lieL c (lieL c (A0 c e))) R q = evL (A2 c e) R q :=
  (lieL_congr (iterA1 c e) R q).trans (stepA1 c e R q)

theorem iterA3 (R q : ℝ) : evL (lieL c (lieL c (lieL c (A0 c e)))) R q = evL (A3 c e) R q :=
  (lieL_congr (iterA2 c e) R q).trans (stepA2 c e R q)

theorem iterA4 (R q : ℝ) : evL (lieL c (lieL c (lieL c (lieL c (A0 c e))))) R q = evL (A4 c e) R q :=
  (lieL_congr (iterA3 c e) R q).trans (stepA3 c e R q)

theorem iterA5 (R q : ℝ) : evL (lieL c (lieL c (lieL c (lieL c (lieL c (A0 c e)))))) R q = evL (A5 c e) R q :=
  (lieL_congr (iterA4 c e) R q).trans (stepA4 c e R q)

theorem iterA6 (R q : ℝ) : evL (lieL c (lieL c (lieL c (lieL c (lieL c (lieL c (A0 c e))))))) R q = evL (A6 c e) R q :=
  (lieL_congr (iterA5 c e) R q).trans (stepA5 c e R q)

theorem iterB1 (R q : ℝ) : evL (lieL c (B0 c a1 a2 a3)) R q = evL (B1 c a1 a2 a3) R q :=
  stepB0 c a1 a2 a3 R q

theorem iterB2 (R q : ℝ) : evL (lieL c (lieL c (B0 c a1 a2 a3))) R q = evL (B2 c a1 a2 a3) R q :=
  (lieL_congr (iterB1 c a1 a2 a3) R q).trans (stepB1 c a1 a2 a3 R q)

theorem iterB3 (R q : ℝ) : evL (lieL c (lieL c (lieL c (B0 c a1 a2 a3)))) R q = evL (B3 c a1 a2 a3) R q :=
  (lieL_congr (iterB2 c a1 a2 a3) R q).trans (stepB2 c a1 a2 a3 R q)

theorem iterB4 (R q : ℝ) : evL (lieL c (lieL c (lieL c (lieL c (B0 c a1 a2 a3))))) R q = evL (B4 c a1 a2 a3) R q :=
  (lieL_congr (iterB3 c a1 a2 a3) R q).trans (stepB3 c a1 a2 a3 R q)

theorem iterC1 (R q : ℝ) : evL (lieL c (C0 c b1 b2 b3 b4)) R q = evL (C1 c b1 b2 b3 b4) R q :=
  stepC0 c b1 b2 b3 b4 R q

theorem iterC2 (R q : ℝ) : evL (lieL c (lieL c (C0 c b1 b2 b3 b4))) R q = evL (C2 c b1 b2 b3 b4) R q :=
  (lieL_congr (iterC1 c b1 b2 b3 b4) R q).trans (stepC1 c b1 b2 b3 b4 R q)

end steps

/-! ### The coefficients in terms of `D` -/

/-- `c = 1/(D-1)`. -/
noncomputable def cD (D : ℝ) : ℝ := 1 / (D - 1)
noncomputable def eD (D : ℝ) : ℝ := 1 / (D + 2)
/-- The coefficients of `R`, `R²`, `R³` in the term of order `S²` of the solution. -/
noncomputable def p1 (D : ℝ) : ℝ := 1 / (24 * (D - 1) * (D + 2))
noncomputable def p2 (D : ℝ) : ℝ := -(2 * D + 1) / (48 * (D - 1) ^ 2 * (D + 2) ^ 2)
noncomputable def p3 (D : ℝ) : ℝ := D * (D + 1) / (72 * (D - 1) ^ 3 * (D + 2) ^ 2 * (D + 4))
/-- The coefficients of `R`, …, `R⁴` in the term of order `S⁴` of the solution. -/
noncomputable def q1 (D : ℝ) : ℝ := (2 * D + 1) / (48 * (D - 1) ^ 2 * (D + 2) ^ 2)
noncomputable def q2 (D : ℝ) : ℝ := -(5 * D ^ 2 + 4 * D + 1) / (96 * (D - 1) ^ 3 * (D + 2) ^ 3)
noncomputable def q3 (D : ℝ) : ℝ := (20 * D ^ 3 + 25 * D ^ 2 + 19 * D + 8) / (720 * (D - 1) ^ 4 * (D + 2) ^ 3 * (D + 4))
noncomputable def q4 (D : ℝ) : ℝ := -(D * (D + 1) * (D ^ 2 + D + 2)) / (192 * (D - 1) ^ 5 * (D + 2) ^ 3 * (D + 4) * (D + 6))
/-- The even moments of the refreshed cosine. -/
noncomputable def d1 (D : ℝ) : ℝ := 1 / D
noncomputable def d2 (D : ℝ) : ℝ := 3 / (D * (D + 2))
noncomputable def d3 (D : ℝ) : ℝ := 15 / (D * (D + 2) * (D + 4))
noncomputable def d4 (D : ℝ) : ℝ := 105 / (D * (D + 2) * (D + 4) * (D + 6))

/-- One coefficient identity. -/
local macro "coef" : tactic => `(tactic| (
  simp only [cD, eD, p1, p2, p3, q1, q2, q3, q4, d1, d2, d3, d4]
  field_simp
  ring))

section coefs

variable {D : ℝ} (hD : 2 ≤ D)

include hD

theorem coef2_2 : 2*(cD D)^3*(d1 D)/3 - (cD D)^3*(d2 D)/2 - (cD D)^3/6 - (cD D)^2*(eD D)*(d1 D)/6 + (cD D)^2*(eD D)/6 = 0 := by
  have h0 : D ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D + 2 ≠ 0 := by linarith
  have h4 : D + 4 ≠ 0 := by linarith
  have h6 : D + 6 ≠ 0 := by linarith
  coef

theorem coef2_1 : -(cD D)^2*(d1 D)/6 + (cD D)^2/6 - (cD D)*(eD D)*(d1 D)/3 - (cD D)*(eD D)/6 = 0 := by
  have h0 : D ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D + 2 ≠ 0 := by linarith
  have h4 : D + 4 ≠ 0 := by linarith
  have h6 : D + 6 ≠ 0 := by linarith
  coef

theorem coef4_3 : 3*(p3 D)*(cD D)*(d1 D) - 3*(p3 D)*(cD D) - 17*(cD D)^5*(d1 D)/36 + 5*(cD D)^5*(d2 D)/6 -
    5*(cD D)^5*(d3 D)/12 + (cD D)^5/18 + (cD D)^4*(eD D)*(d1 D)/18 - (cD D)^4*(eD D)*(d2 D)/24 -
    (cD D)^4*(eD D)/72 = 0 := by
  have h0 : D ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D + 2 ≠ 0 := by linarith
  have h4 : D + 4 ≠ 0 := by linarith
  have h6 : D + 6 ≠ 0 := by linarith
  coef

theorem coef4_2 : 2*(p2 D)*(cD D)*(d1 D) - 2*(p2 D)*(cD D) + 12*(p3 D)*(d1 D) + 3*(p3 D) + 13*(cD D)^4*(d1 D)/36 -
    19*(cD D)^4*(d2 D)/72 - 7*(cD D)^4/72 + 13*(cD D)^3*(eD D)*(d1 D)/72 - 11*(cD D)^3*(eD D)*(d2 D)/72
    - (cD D)^3*(eD D)/36 = 0 := by
  have h0 : D ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D + 2 ≠ 0 := by linarith
  have h4 : D + 4 ≠ 0 := by linarith
  have h6 : D + 6 ≠ 0 := by linarith
  coef

theorem coef4_1 : (p1 D)*(cD D)*(d1 D) - (p1 D)*(cD D) + 4*(p2 D)*(d1 D) + 2*(p2 D) - (cD D)^3*(d1 D)/24 + (cD D)^3/24
    - (cD D)^2*(eD D)*(d1 D)/12 + (cD D)^2*(eD D)/12 = 0 := by
  have h0 : D ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D + 2 ≠ 0 := by linarith
  have h4 : D + 4 ≠ 0 := by linarith
  have h6 : D + 6 ≠ 0 := by linarith
  coef

theorem coef4_0 : (p1 D) - (cD D)*(eD D)/24 = 0 := by
  have h0 : D ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D + 2 ≠ 0 := by linarith
  have h4 : D + 4 ≠ 0 := by linarith
  have h6 : D + 6 ≠ 0 := by linarith
  coef

theorem coef6_4 : -2*(p3 D)*(cD D)^3*(d1 D) + 3*(p3 D)*(cD D)^3*(d2 D)/2 + (p3 D)*(cD D)^3/2 + 4*(q4 D)*(cD D)*(d1 D)
    - 4*(q4 D)*(cD D) + 62*(cD D)^7*(d1 D)/135 - 7*(cD D)^7*(d2 D)/5 + 14*(cD D)^7*(d3 D)/9 -
    7*(cD D)^7*(d4 D)/12 - 17*(cD D)^7/540 - 17*(cD D)^6*(eD D)*(d1 D)/540 + (cD D)^6*(eD D)*(d2 D)/18 -
    (cD D)^6*(eD D)*(d3 D)/36 + (cD D)^6*(eD D)/270 = 0 := by
  have h0 : D ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D + 2 ≠ 0 := by linarith
  have h4 : D + 4 ≠ 0 := by linarith
  have h6 : D + 6 ≠ 0 := by linarith
  coef

theorem coef6_3 : -4*(p2 D)*(cD D)^3*(d1 D)/3 + (p2 D)*(cD D)^3*(d2 D) + (p2 D)*(cD D)^3/3 -
    27*(p3 D)*(cD D)^2*(d1 D)/2 + 11*(p3 D)*(cD D)^2*(d2 D) + 5*(p3 D)*(cD D)^2/2 +
    3*(q3 D)*(cD D)*(d1 D) - 3*(q3 D)*(cD D) + 24*(q4 D)*(d1 D) + 4*(q4 D) - 109*(cD D)^6*(d1 D)/180 +
    187*(cD D)^6*(d2 D)/180 - 55*(cD D)^6*(d3 D)/108 + 41*(cD D)^6/540 - 13*(cD D)^5*(eD D)*(d1 D)/120 +
    41*(cD D)^5*(eD D)*(d2 D)/180 - 137*(cD D)^5*(eD D)*(d3 D)/1080 + (cD D)^5*(eD D)/135 = 0 := by
  have h0 : D ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D + 2 ≠ 0 := by linarith
  have h4 : D + 4 ≠ 0 := by linarith
  have h6 : D + 6 ≠ 0 := by linarith
  coef

theorem coef6_2 : -2*(p1 D)*(cD D)^3*(d1 D)/3 + (p1 D)*(cD D)^3*(d2 D)/2 + (p1 D)*(cD D)^3/6 -
    13*(p2 D)*(cD D)^2*(d1 D)/3 + 11*(p2 D)*(cD D)^2*(d2 D)/3 + 2*(p2 D)*(cD D)^2/3 -
    6*(p3 D)*(cD D)*(d1 D) + 12*(p3 D)*(cD D)*(d2 D) - 6*(p3 D)*(cD D) + 2*(q2 D)*(cD D)*(d1 D) -
    2*(q2 D)*(cD D) + 12*(q3 D)*(d1 D) + 3*(q3 D) + (cD D)^5*(d1 D)/5 - 17*(cD D)^5*(d2 D)/120 -
    7*(cD D)^5/120 + 41*(cD D)^4*(eD D)*(d1 D)/360 - 4*(cD D)^4*(eD D)*(d2 D)/45 - (cD D)^4*(eD D)/40 = 0 := by
  have h0 : D ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D + 2 ≠ 0 := by linarith
  have h4 : D + 4 ≠ 0 := by linarith
  have h6 : D + 6 ≠ 0 := by linarith
  coef

theorem coef6_1 : (p1 D)*(cD D)^2*(d1 D)/6 - (p1 D)*(cD D)^2/6 + 2*(p2 D)*(cD D)*(d1 D) - 2*(p2 D)*(cD D) +
    12*(p3 D)*(d1 D) + 3*(p3 D) + (q1 D)*(cD D)*(d1 D) - (q1 D)*(cD D) + 4*(q2 D)*(d1 D) + 2*(q2 D) -
    (cD D)^4*(d1 D)/72 + (cD D)^4/72 - (cD D)^3*(eD D)*(d1 D)/72 + (cD D)^3*(eD D)/72 = 0 := by
  have h0 : D ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D + 2 ≠ 0 := by linarith
  have h4 : D + 4 ≠ 0 := by linarith
  have h6 : D + 6 ≠ 0 := by linarith
  coef

theorem coef6_0 : (p2 D) + (q1 D) = 0 := by
  have h0 : D ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D + 2 ≠ 0 := by linarith
  have h4 : D + 4 ≠ 0 := by linarith
  have h6 : D + 6 ≠ 0 := by linarith
  coef

end coefs

/-! ### Averages over the direction -/

section averages

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E]

theorem ev_slice (l : List (ℝ × ℕ × ℕ)) (x : E) : Continuous fun u : Dir E => ev l (x, u) :=
  (ev_cont l).comp (continuous_const.prodMk continuous_id)

/-- The average of a polynomial over the direction is the sum over its monomials. -/
theorem av_ev (l : List (ℝ × ℕ × ℕ)) (x : E) : ∫ u : Dir E, ev l (x, u) ∂unif E =
    (l.map fun m => m.1 * (‖x‖ ^ 2) ^ m.2.1 * ∫ u : Dir E, ⟪x, (u : E)⟫ ^ m.2.2 ∂unif E).sum := by
  induction l with
  | nil => simp [ev, evL]
  | cons m l ih =>
    have e : ∀ u : Dir E, ev (m :: l) (x, u) = m.1 * (‖x‖ ^ 2) ^ m.2.1 * ⟪x, (u : E)⟫ ^ m.2.2 + ev l (x, u) :=
        fun u => evL_cons _ _ _ _
    have i1 : Integrable (fun u : Dir E => m.1 * (‖x‖ ^ 2) ^ m.2.1 * ⟪x, (u : E)⟫ ^ m.2.2) (unif E) :=
      SphereMoments.integrable_dir (by fun_prop)
    simp only [e]
    rw [integral_add i1 (SphereMoments.integrable_dir (ev_slice l x)), ih, List.map_cons, List.sum_cons, integral_const_mul]

/-- The moments of the refreshed cosine up to order eight. -/
theorem dirM_vals (hD : 2 ≤ Module.finrank ℝ E) : dirM E 1 = d1 (Module.finrank ℝ E) ∧ dirM E 2 = d2 (Module.finrank ℝ E) ∧
    dirM E 3 = d3 (Module.finrank ℝ E) ∧ dirM E 4 = d4 (Module.finrank ℝ E) := by
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have hc : cD (Module.finrank ℝ E) * ((Module.finrank ℝ E : ℝ) - 1) = 1 := one_div_mul_cancel (by linarith)
  have h1 := dirM_one hD
  have h2 := dirM_succ hc hD 1
  have h3 := dirM_succ hc hD 2
  have h4 := dirM_succ hc hD 3
  rw [h1] at h2
  norm_num at h2 h3 h4
  have e2 : dirM E 2 = d2 (Module.finrank ℝ E) := by
    rw [d2]; field_simp at h2 ⊢; linarith
  have e3 : dirM E 3 = d3 (Module.finrank ℝ E) := by
    rw [e2, d2] at h3
    rw [d3]; field_simp at h3 ⊢; linarith
  refine ⟨h1, e2, e3, ?_⟩
  rw [e3, d3] at h4
  rw [d4]; field_simp at h4 ⊢; linarith

theorem dir_vals (hD : 2 ≤ Module.finrank ℝ E) (x : E) : ∫ u : Dir E, ⟪x, (u : E)⟫ ^ 0 ∂unif E = 1 ∧
    ∫ u : Dir E, ⟪x, (u : E)⟫ ^ 2 ∂unif E = d1 (Module.finrank ℝ E) * ‖x‖ ^ 2 ∧
    ∫ u : Dir E, ⟪x, (u : E)⟫ ^ 4 ∂unif E = d2 (Module.finrank ℝ E) * (‖x‖ ^ 2) ^ 2 ∧
    ∫ u : Dir E, ⟪x, (u : E)⟫ ^ 6 ∂unif E = d3 (Module.finrank ℝ E) * (‖x‖ ^ 2) ^ 3 ∧
    ∫ u : Dir E, ⟪x, (u : E)⟫ ^ 8 ∂unif E = d4 (Module.finrank ℝ E) * (‖x‖ ^ 2) ^ 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := dirM_vals hD
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · have := dir_even hD x 1; rw [h1, pow_one] at this; exact this
  · have := dir_even hD x 2; rw [h2] at this; exact this
  · have := dir_even hD x 3; rw [h3] at this; exact this
  · have := dir_even hD x 4; rw [h4] at this; exact this

variable (E) in
/-- The derivatives along the flow with `c = 1/(D-1)`. -/
noncomputable def der (k : ℕ) (l : List (ℝ × ℕ × ℕ)) : List (ℝ × ℕ × ℕ) := (lieL (cD (Module.finrank ℝ E)))^[k] l

variable (E) in
/-- The polynomials `a₀ + φ^DKD`, `a₂`, `a₄` for the dimension of `E`. -/
noncomputable def La : List (ℝ × ℕ × ℕ) := A0 (cD (Module.finrank ℝ E)) (eD (Module.finrank ℝ E))
variable (E) in
noncomputable def Lb : List (ℝ × ℕ × ℕ) :=
  B0 (cD (Module.finrank ℝ E)) (p1 (Module.finrank ℝ E)) (p2 (Module.finrank ℝ E)) (p3 (Module.finrank ℝ E))
variable (E) in
noncomputable def Lc : List (ℝ × ℕ × ℕ) := C0 (cD (Module.finrank ℝ E)) (q1 (Module.finrank ℝ E)) (q2 (Module.finrank ℝ E))
  (q3 (Module.finrank ℝ E)) (q4 (Module.finrank ℝ E))

/-- The term of order `S²` vanishes. -/
theorem order2 (hD : 2 ≤ Module.finrank ℝ E) (x : E) : ∫ u : Dir E, ev (der E 2 (La E)) (x, u) ∂unif E = 0 := by
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have e : ∀ u : Dir E, ev (der E 2 (La E)) (x, u) = ev (A2 (cD (Module.finrank ℝ E)) (eD (Module.finrank ℝ E))) (x, u) :=
    fun u => iterA2 _ _ _ _
  simp only [e]
  rw [av_ev]
  obtain ⟨v0, v2, v4, v6, v8⟩ := dir_vals hD x
  simp only [A2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, v0, v2, v4]
  linear_combination (‖x‖ ^ 2) ^ 2 * coef2_2 D2 + ‖x‖ ^ 2 * coef2_1 D2

/-- The term of order `S⁴` vanishes. -/
theorem order4 (hD : 2 ≤ Module.finrank ℝ E) (x : E) : 1 / 24 * ∫ u : Dir E, ev (der E 4 (La E)) (x, u) ∂unif E +
    1 / 2 * ∫ u : Dir E, ev (der E 2 (Lb E)) (x, u) ∂unif E = 0 := by
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have e1 : ∀ u : Dir E, ev (der E 4 (La E)) (x, u) = ev (A4 (cD (Module.finrank ℝ E)) (eD (Module.finrank ℝ E))) (x, u) :=
    fun u => iterA4 _ _ _ _
  have e2 : ∀ u : Dir E, ev (der E 2 (Lb E)) (x, u) =
      ev (B2 (cD (Module.finrank ℝ E)) (p1 (Module.finrank ℝ E)) (p2 (Module.finrank ℝ E)) (p3 (Module.finrank ℝ E))) (x, u) :=
    fun u => iterB2 _ _ _ _ _ _
  simp only [e1, e2]
  rw [av_ev, av_ev]
  obtain ⟨v0, v2, v4, v6, v8⟩ := dir_vals hD x
  simp only [A4, B2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, v0, v2, v4, v6]
  linear_combination (‖x‖ ^ 2) ^ 3 * coef4_3 D2 + (‖x‖ ^ 2) ^ 2 * coef4_2 D2 + ‖x‖ ^ 2 * coef4_1 D2 + coef4_0 D2

/-- The term of order `S⁶` vanishes. -/
theorem order6 (hD : 2 ≤ Module.finrank ℝ E) (x : E) : 1 / 720 * ∫ u : Dir E, ev (der E 6 (La E)) (x, u) ∂unif E +
    1 / 24 * ∫ u : Dir E, ev (der E 4 (Lb E)) (x, u) ∂unif E + 1 / 2 * ∫ u : Dir E, ev (der E 2 (Lc E)) (x, u) ∂unif E = 0 := by
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have e1 : ∀ u : Dir E, ev (der E 6 (La E)) (x, u) = ev (A6 (cD (Module.finrank ℝ E)) (eD (Module.finrank ℝ E))) (x, u) :=
    fun u => iterA6 _ _ _ _
  have e2 : ∀ u : Dir E, ev (der E 4 (Lb E)) (x, u) =
      ev (B4 (cD (Module.finrank ℝ E)) (p1 (Module.finrank ℝ E)) (p2 (Module.finrank ℝ E)) (p3 (Module.finrank ℝ E))) (x, u) :=
    fun u => iterB4 _ _ _ _ _ _
  have e3 : ∀ u : Dir E, ev (der E 2 (Lc E)) (x, u) = ev (C2 (cD (Module.finrank ℝ E)) (q1 (Module.finrank ℝ E))
      (q2 (Module.finrank ℝ E)) (q3 (Module.finrank ℝ E)) (q4 (Module.finrank ℝ E))) (x, u) :=
    fun u => iterC2 _ _ _ _ _ _ _
  simp only [e1, e2, e3]
  rw [av_ev, av_ev, av_ev]
  obtain ⟨v0, v2, v4, v6, v8⟩ := dir_vals hD x
  simp only [A6, B4, C2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, v0, v2, v4, v6, v8]
  linear_combination (‖x‖ ^ 2) ^ 4 * coef6_4 D2 + (‖x‖ ^ 2) ^ 3 * coef6_3 D2 + (‖x‖ ^ 2) ^ 2 * coef6_2 D2 +
    ‖x‖ ^ 2 * coef6_1 D2 + coef6_0 D2

/-- Odd derivatives of a polynomial that is even in `q` average to zero. -/
theorem odd_zero {l : List (ℝ × ℕ × ℕ)} (h : ∀ z : Phase E, ev l (Sampler.flip z) = ev l z) (k : ℕ) (x : E) :
    ∫ u : Dir E, ev (der E (2 * k + 1) l) (x, u) ∂unif E = 0 := by
  refine dir_odd fun u => ?_
  have := parity_iter (cD (Module.finrank ℝ E)) h (2 * k + 1) (x, u)
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul] at this
  exact this

theorem even_abc (z : Phase E) : ev (La E) (Sampler.flip z) = ev (La E) z ∧ ev (Lb E) (Sampler.flip z) = ev (Lb E) z ∧
    ev (Lc E) (Sampler.flip z) = ev (Lc E) z := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ev, evL, La, Lb, Lc, A0, B0, C0, Sampler.flip]

end averages

end RTS.CleanSeriesPoly
