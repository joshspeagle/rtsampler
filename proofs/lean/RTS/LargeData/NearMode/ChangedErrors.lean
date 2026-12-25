import Mathlib

/-!
# Changed errors: the value at the closest point of a ball

This file belongs to the second online appendix of the paper on the thermostat, to the part after the
proposition on targets that are close to a normal target (`prop:f-near`).

The error of every data group at a point `y` is replaced by its value at the point of the closed ball of radius `R` around the mode that is
closest to `y`. The map to the closest point does not increase distances (`near_lip`). So the changed errors satisfy on the whole
space every condition that the original errors satisfy in the ball, with the same constants (`ErrorsOn.changed`).
-/

open Finset Metric
open scoped RealInnerProductSpace

namespace RTS.NearMode

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  {w : ι → ℝ} {ξ : ι → E → E} {m : E} {R n₀ ℓ ρ : ℝ} {B : Set E}

/-- The point of the closed ball of radius `R` around `m` that is closest to `y`. -/
noncomputable def near (m : E) (R : ℝ) (y : E) : E := m + (R / max R ‖y - m‖) • (y - m)

theorem near_mem (R0 : 0 < R) (y : E) : ‖near m R y - m‖ ≤ R := by
  have p : 0 < max R ‖y - m‖ := lt_max_of_lt_left R0
  rw [near, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ p]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) R0.le

theorem near_eq (R0 : 0 < R) {y : E} (h : ‖y - m‖ ≤ R) : near m R y = y := by
  rw [near, max_eq_left h, div_self R0.ne', one_smul, add_sub_cancel]

/-- The angle at the closest point is not acute. -/
theorem near_angle (R0 : 0 < R) (y : E) {z : E} (hz : ‖z - m‖ ≤ R) : ⟪y - near m R y, z - near m R y⟫ ≤ 0 := by
  rcases le_total ‖y - m‖ R with h | h
  · rw [near_eq R0 h, sub_self, inner_zero_left]
  · have p : 0 < ‖y - m‖ := R0.trans_le h
    have c1 : R / ‖y - m‖ ≤ 1 := (div_le_one p).2 h
    have cn : R / ‖y - m‖ * ‖y - m‖ = R := div_mul_cancel₀ _ p.ne'
    have e : near m R y = m + (R / ‖y - m‖) • (y - m) := by rw [near, max_eq_right h]
    have e1 : y - near m R y = (1 - R / ‖y - m‖) • (y - m) := by rw [e]; module
    have e2 : z - near m R y = (z - m) - (R / ‖y - m‖) • (y - m) := by rw [e]; module
    have i : ⟪y - m, z - m⟫ ≤ ‖y - m‖ * R := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hz p.le)
    have k : R / ‖y - m‖ * ‖y - m‖ ^ 2 = ‖y - m‖ * R := by rw [sq, ← mul_assoc, cn, mul_comm]
    rw [e1, e2, real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, k]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 c1) (by linarith)

/-- No point of the ball is closer to `y`. -/
theorem near_dist (R0 : 0 < R) (y : E) {z : E} (hz : ‖z - m‖ ≤ R) : ‖y - near m R y‖ ≤ ‖y - z‖ := by
  have a := near_angle R0 y hz
  have e : ‖y - z‖ ^ 2 = ‖y - near m R y‖ ^ 2 - 2 * ⟪y - near m R y, z - near m R y⟫ + ‖z - near m R y‖ ^ 2 := by
    rw [show y - z = (y - near m R y) - (z - near m R y) by abel, norm_sub_sq_real]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  linarith [sq_nonneg ‖z - near m R y‖]

/-- The closest points are not farther apart than the points. -/
theorem near_lip (R0 : 0 < R) (x y : E) : ‖near m R x - near m R y‖ ≤ ‖x - y‖ := by
  have a := near_angle R0 x (near_mem (m := m) R0 y)
  have b := near_angle R0 y (near_mem (m := m) R0 x)
  have e : ⟪x - y, near m R x - near m R y⟫ = ‖near m R x - near m R y‖ ^ 2 - ⟪x - near m R x, near m R y - near m R x⟫ -
      ⟪y - near m R y, near m R x - near m R y⟫ := by
    have e1 : x - y = (near m R x - near m R y) + (x - near m R x) - (y - near m R y) := by abel
    rw [e1, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq,
      show near m R y - near m R x = -(near m R x - near m R y) by abel, inner_neg_right]
    ring
  have i := real_inner_le_norm (x - y) (near m R x - near m R y)
  rcases (norm_nonneg (near m R x - near m R y)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h
    linarith [sq ‖near m R x - near m R y‖]

theorem continuous_near (R0 : 0 < R) : Continuous (near m R) :=
  (LipschitzWith.mk_one fun x y => by simpa only [dist_eq_norm] using near_lip R0 x y).continuous

/-- **The conditions on the errors at the points of a set `B`.** The group `i` is drawn with the probability `w i`. The errors have at most the
size `n₀`, their mean square change is at most `ℓ ^ 2` times the squared distance, and their mean square distance to
the errors at the mode is at most `ρ ^ 2`. -/
structure ErrorsOn (B : Set E) (w : ι → ℝ) (ξ : ι → E → E) (m : E) (n₀ ℓ ρ : ℝ) : Prop where
  size : ∀ i, ∀ y ∈ B, ‖ξ i y‖ ≤ n₀
  lip : ∀ x ∈ B, ∀ y ∈ B, ∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2 ≤ ℓ ^ 2 * ‖x - y‖ ^ 2
  mode : ∀ y ∈ B, ∑ i, w i * ‖ξ i y - ξ i m‖ ^ 2 ≤ ρ ^ 2

omit [InnerProductSpace ℝ E] in
theorem ErrorsOn.mono {B' : Set E} (h : B' ⊆ B) (X : ErrorsOn B w ξ m n₀ ℓ ρ) : ErrorsOn B' w ξ m n₀ ℓ ρ :=
  ⟨fun i y hy => X.size i y (h hy), fun x hx y hy => X.lip x (h hx) y (h hy), fun y hy => X.mode y (h hy)⟩

/-- **Changed errors.** They satisfy the conditions on the whole space with the same constants, and they are continuous. -/
theorem ErrorsOn.changed (R0 : 0 < R) (X : ErrorsOn (closedBall m R) w ξ m n₀ ℓ ρ) :
    ErrorsOn Set.univ w (fun i y => ξ i (near m R y)) m n₀ ℓ ρ := by
  have mem : ∀ y, near m R y ∈ closedBall m R := fun y => mem_closedBall_iff_norm.2 (near_mem R0 y)
  have mm : near m R m = m := near_eq R0 (by simpa using R0.le)
  refine ⟨fun i y _ => X.size i _ (mem y), fun x _ y _ => (X.lip _ (mem x) _ (mem y)).trans ?_, fun y _ => ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (near_lip R0 x y) 2) (sq_nonneg _)
  · simpa only [mm] using X.mode _ (mem y)

theorem continuous_changed (R0 : 0 < R) {f : E → E} (cf : ContinuousOn f (closedBall m R)) : Continuous fun y => f (near m R y) :=
  cf.comp_continuous (continuous_near R0) fun y => mem_closedBall_iff_norm.2 (near_mem R0 y)

end RTS.NearMode
