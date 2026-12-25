import Mathlib

/-!
# Radial targets and Bouguer's invariant
(paper: `prop:radial-targets`, `prop:reduction`(i))
-/

open Real
open scoped RealInnerProductSpace

namespace RTS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A solution of the flow `eq:flow` for the radial potential `L x = g (|x|²)`, whose score is
`-2 g'(|x|²) x`, with bending constant `c`. -/
structure RadialRay (c : ℝ) (g g' : ℝ → ℝ) (x u : ℝ → E) : Prop where
  dg : ∀ r, HasDerivAt g (g' r) r
  dx : ∀ t, HasDerivAt x (u t) t
  du : ∀ t, HasDerivAt u (-(2 * c * g' (‖x t‖ ^ 2)) • (x t - ⟪x t, u t⟫ • u t)) t
  unit : ∀ t, ‖u t‖ = 1

variable {c : ℝ} {g g' : ℝ → ℝ} {x u : ℝ → E}

/-- `R' = 2 q`. -/
theorem RadialRay.hasDerivAt_R (h : RadialRay c g g' x u) (t : ℝ) :
    HasDerivAt (fun t => ‖x t‖ ^ 2) (2 * ⟪x t, u t⟫) t := (h.dx t).norm_sq

/-- `q' = 1 - 2 c g'(R) (R - q²)`. -/
theorem RadialRay.hasDerivAt_q (h : RadialRay c g g' x u) (t : ℝ) :
    HasDerivAt (fun t => ⟪x t, u t⟫)
      (1 - 2 * c * g' (‖x t‖ ^ 2) * (‖x t‖ ^ 2 - ⟪x t, u t⟫ ^ 2)) t := by
  refine ((h.dx t).inner ℝ (h.du t)).congr_deriv ?_
  have huu : ⟪u t, u t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.unit]; norm_num
  simp only [inner_smul_right, inner_sub_right, huu, real_inner_self_eq_norm_sq]
  ring

/-- `m' = 4 c g'(R) q m`. -/
theorem RadialRay.hasDerivAt_m (h : RadialRay c g g' x u) (t : ℝ) :
    HasDerivAt (fun t => ‖x t‖ ^ 2 - ⟪x t, u t⟫ ^ 2)
      (4 * c * g' (‖x t‖ ^ 2) * ⟪x t, u t⟫ * (‖x t‖ ^ 2 - ⟪x t, u t⟫ ^ 2)) t := by
  refine ((h.hasDerivAt_R t).sub ((h.hasDerivAt_q t).pow 2)).congr_deriv ?_
  norm_num
  ring

/-- `prop:radial-targets`: `m e^{-2 c L}` is constant along every ray. The Gaussian is
`g r = r / 2`, which gives Bouguer's invariant `m e^{-c R}` of `prop:reduction`(i). -/
theorem RadialRay.bouguer_const (h : RadialRay c g g' x u) (s t : ℝ) :
    (‖x s‖ ^ 2 - ⟪x s, u s⟫ ^ 2) * exp (-(2 * c * g (‖x s‖ ^ 2))) =
      (‖x t‖ ^ 2 - ⟪x t, u t⟫ ^ 2) * exp (-(2 * c * g (‖x t‖ ^ 2))) := by
  have hd : ∀ t, HasDerivAt (fun t => (‖x t‖ ^ 2 - ⟪x t, u t⟫ ^ 2) *
      exp (-(2 * c * g (‖x t‖ ^ 2)))) 0 t := fun t => by
    have hL : HasDerivAt (fun t => -(2 * c * g (‖x t‖ ^ 2)))
        (-(2 * c * (g' (‖x t‖ ^ 2) * (2 * ⟪x t, u t⟫)))) t :=
      (((h.dg _).comp t (h.hasDerivAt_R t)).const_mul (2 * c)).neg
    refine ((h.hasDerivAt_m t).mul hL.exp).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t

/-- `prop:reduction`(i): `0 ≤ I_B ≤ (D-1)/e`, where `c = 1/(D-1)`. -/
theorem bouguer_bound (hc : 0 < c) {R q : ℝ} (hq : q ^ 2 ≤ R) :
    0 ≤ (R - q ^ 2) * exp (-(c * R)) ∧ (R - q ^ 2) * exp (-(c * R)) ≤ 1 / (c * exp 1) := by
  refine ⟨mul_nonneg (by linarith) (exp_pos _).le, ?_⟩
  have h1 : c * (R - q ^ 2) ≤ exp (c * (R - q ^ 2) - 1) := by
    have := add_one_le_exp (c * (R - q ^ 2) - 1); linarith
  have h2 : exp (c * (R - q ^ 2) - 1) ≤ exp (c * R - 1) :=
    exp_le_exp.mpr (by nlinarith [sq_nonneg q])
  rw [le_div_iff₀ (by positivity)]
  calc (R - q ^ 2) * exp (-(c * R)) * (c * exp 1)
      = c * (R - q ^ 2) * (exp (-(c * R)) * exp 1) := by ring
    _ ≤ exp (c * R - 1) * (exp (-(c * R)) * exp 1) := by gcongr; exact h1.trans h2
    _ = 1 := by rw [← exp_add, ← exp_add]; simp

/-- `prop:reduction`(i): the maximum is attained only at the circular orbit `(D-1, 0)`. -/
theorem bouguer_eq_iff (hc : 0 < c) {R q : ℝ} (hq : q ^ 2 ≤ R) :
    (R - q ^ 2) * exp (-(c * R)) = 1 / (c * exp 1) ↔ R = 1 / c ∧ q = 0 := by
  constructor
  · intro h
    have key : c * (R - q ^ 2) = exp (c * R - 1) := by
      have h' : (R - q ^ 2) * exp (-(c * R)) * (c * exp 1) = 1 := by
        rw [h]; field_simp
      have e : exp (c * R - 1) * (exp (-(c * R)) * exp 1) = 1 := by
        rw [← exp_add, ← exp_add]; simp
      have p : 0 < exp (-(c * R)) * exp 1 := by positivity
      exact mul_right_cancel₀ p.ne' (by linarith)
    have hm : c * (R - q ^ 2) = 1 := by
      by_contra hne
      have h1 := add_one_lt_exp (sub_ne_zero.mpr hne)
      have h2 : exp (c * (R - q ^ 2) - 1) ≤ exp (c * R - 1) :=
        exp_le_exp.mpr (by nlinarith [sq_nonneg q])
      linarith
    have hR : c * R - 1 = 0 := by rw [hm] at key; exact (exp_eq_one_iff _).mp key.symm
    have hq0 : c * q ^ 2 = 0 := by nlinarith
    refine ⟨by field_simp; linarith, ?_⟩
    simpa [hc.ne'] using hq0
  · rintro ⟨rfl, rfl⟩
    have : c * (1 / c) = 1 := by field_simp
    rw [this, exp_neg]; field_simp; ring

end RTS
