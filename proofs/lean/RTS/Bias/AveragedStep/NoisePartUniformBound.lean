import RTS.Bias.AveragedStep.NoisyKickOnDensities
/-!
# The noise part of a turn for all functions with bounded derivatives

Paper on constant speed, Online Appendix 1, `lem:s-averages`, last claim. For a function `f` on the space let `N[f]` (`AvgNoise.nz`) be the change of the
mean of `f(K_w(u)) Z_w(u)^{-(D-1)}` when the vector `w = W` is replaced by `w = W + t ζ` with a standard normal vector `ζ`.

If `f` has two continuous derivatives and `B` bounds `|f|`, `|∇f|` and `|∇²f|` on the unit ball, then `|N[f]| ≤ C B t²` for `|W| ≤ R` and `t ≤ T`. The
constant `C` depends only on `R`, `T` and the space (`noise_part`), so the bound is uniform over every family of functions with common bounds.

The proof compares `f` with its linear part at the point `U₀ = K_W(u)`. The remainder is at most `B |U - U₀|²` on the ball and vanishes at `U₀` (`taylor`), and
the noise parts of `1`, `p·U` and `|U - U₀|²` are of the order `t²` (`three`).
-/
open Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ContDiff

namespace RTS.NoisePartUniformBound
open Sampler AvgKick AvgExpand AvgRay AvgMean AvgNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Taylor's formula of first order on the unit ball with the remainder `B |y - x|²`. -/
theorem taylor {f : E → ℝ} (hf : ContDiff ℝ 2 f) {B : ℝ} (hB : ∀ x, ‖x‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) {x y : E}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : |f y - f x - fderiv ℝ f x (y - x)| ≤ B * ‖y - x‖ ^ 2 := by
  have c : Convex ℝ (Metric.closedBall (0 : E) 1) := convex_closedBall 0 1
  have mx : x ∈ Metric.closedBall (0 : E) 1 := by simpa using hx
  have my : y ∈ Metric.closedBall (0 : E) 1 := by simpa using hy
  have sg : segment ℝ x y ⊆ Metric.closedBall (0 : E) 1 := c.segment_subset mx my
  have d1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have d2 : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := 1) one_add_one_eq_two.le).differentiable one_ne_zero
  have B0 : 0 ≤ B := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)) (hB x hx)
  have lip : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ B * ‖y - x‖ := fun z hz =>
    (c.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ f) (fun w _ => d2 w) (fun w hw => hB w (by simpa using hw)) mx (sg hz)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) B0)
  have k := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le' (fun z _ => (d1 z).hasFDerivAt.hasFDerivWithinAt) lip
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [Real.norm_eq_abs] at k
  exact k.trans (le_of_eq (by ring))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The noise parts of a constant, of the linear functions and of the squared distance from a point of the unit ball. -/
theorem three (R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (u : Dir E) (W : E) (t : ℝ), ‖W‖ ≤ R → 0 ≤ t → t ≤ T →
    |nz t W u fun _ => 1| ≤ C * t ^ 2 ∧ (∀ p : E, |nz t W u fun U => ⟪p, U⟫| ≤ C * ‖p‖ * t ^ 2) ∧
      ∀ p : E, ‖p‖ ≤ 1 → |nz t W u fun U => ‖U - p‖ ^ 2| ≤ C * t ^ 2 := by
  obtain ⟨C₁, c1, H₁⟩ := nz_small (E := E) (P := E) (F := fun _ => (1 : ℝ)) contDiff_const 1 R T
  obtain ⟨C₂, c2, H₂⟩ := nz_small (E := E) (P := E) (F := fun p : E × E => ⟪p.1, p.2⟫) (contDiff_fst.inner ℝ contDiff_snd) 1 R T
  obtain ⟨C₃, c3, H₃⟩ := nz_small (E := E) (P := E) (F := fun p : E × E => ‖p.2 - p.1‖ ^ 2) ((contDiff_snd.sub contDiff_fst).norm_sq ℝ) 1 R T
  refine ⟨C₁ + C₂ + C₃, by positivity, fun u W t hW t0 tT => ⟨?_, fun p => ?_, fun p hp => ?_⟩⟩
  · exact (H₁ 0 (by simp) u W t hW t0 tT).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t))
  · rcases eq_or_ne p 0 with rfl | hp
    · simp [nz, AvgNoise.mk]
    have n0 : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have e : (fun U : E => ⟪p, U⟫) = fun U => ‖p‖ * ⟪‖p‖⁻¹ • p, U⟫ := by
      funext U; rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ n0.ne', one_mul]
    have k := H₂ (‖p‖⁻¹ • p) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']) u W t hW t0 tT
    rw [e, nz_smul, abs_mul, abs_of_pos n0]
    refine (mul_le_mul_of_nonneg_left k n0.le).trans ?_
    have : 0 ≤ (C₁ + C₃) * (‖p‖ * t ^ 2) := by positivity
    linarith
  · exact (H₃ p hp u W t hW t0 tT).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t))

/-- **`lem:s-averages`, last claim.** The noise part of a function with two continuous derivatives is at most `C B t²`, where `B` bounds the function and its
first two derivatives on the unit ball, and `C` depends only on the bounds `R` for the mean vector and `T` for the noise level, and on the space. -/
theorem noise_part (R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (f : E → ℝ) (B : ℝ), ContDiff ℝ 2 f →
    (∀ x, ‖x‖ ≤ 1 → |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) →
      ∀ (u : Dir E) (W : E) (t : ℝ), ‖W‖ ≤ R → 0 ≤ t → t ≤ T → |nz t W u f| ≤ C * B * t ^ 2 := by
  obtain ⟨C, C0, H⟩ := three (E := E) R T
  refine ⟨4 * C, by positivity, fun f B hf hB u W t hW t0 tT => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H u W t hW t0 tT
  obtain ⟨v, hv⟩ : ∃ v : Dir E, v = KK W u := ⟨_, rfl⟩
  have nv : ‖(v : E)‖ = 1 := norm_dir v
  obtain ⟨b0, b1, -⟩ := hB v nv.le
  have B0 : 0 ≤ B := (abs_nonneg _).trans b0
  obtain ⟨p, hp⟩ : ∃ p : E, p = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f v) := ⟨_, rfl⟩
  have ep : ∀ U, fderiv ℝ f v U = ⟪p, U⟫ := fun U => by rw [hp, InnerProductSpace.toDual_symm_apply]
  have np : ‖p‖ ≤ B := by rw [hp, LinearIsometryEquiv.norm_map]; exact b1
  obtain ⟨r, hr⟩ : ∃ r : E → ℝ, r = fun U => f U - f v - ⟪p, U - v⟫ := ⟨_, rfl⟩
  have cf : Continuous f := hf.continuous
  have cr : Continuous r := by rw [hr]; fun_prop
  have cl : Continuous fun U : E => ⟪p, U⟫ := by fun_prop
  have e : f = fun U => (f v - ⟪p, v⟫) * 1 + ⟪p, U⟫ + r U := by funext U; rw [hr]; simp only [inner_sub_right]; ring
  have q : ∀ U : Dir E, |r U| ≤ B * ‖(U : E) - v‖ ^ 2 := fun U => by
    rw [hr]; simp only [← ep]
    exact taylor hf (fun x hx => (hB x hx).2.2) nv.le (norm_dir U).le
  have h4 : |nz t W u r| ≤ B * (C * t ^ 2) := by
    have a : nz t W u r = AvgNoise.mk t W u r := by rw [nz, ← hv, hr]; simp
    have b : nz t W u (fun U => ‖U - v‖ ^ 2) = AvgNoise.mk t W u fun U => ‖U - v‖ ^ 2 := by rw [nz, ← hv]; simp
    have c : |AvgNoise.mk t W u r| ≤ AvgNoise.mk t W u fun U => B * ‖U - v‖ ^ 2 := by
      rw [AvgNoise.mk, AvgNoise.mk]
      refine abs_integral_le_integral_abs.trans (integral_mono (integrable_mk t W u cr).abs
        (integrable_mk t W u (f := fun U => B * ‖U - v‖ ^ 2) (by fun_prop)) fun ζ => ?_)
      simp only []
      rw [abs_mul, abs_of_pos (jac_pos _ _)]
      exact mul_le_mul_of_nonneg_right (q _) (jac_pos _ _).le
    rw [a]
    refine c.trans ?_
    rw [mk_smul, ← b]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h3 v nv.le)) B0
  have l1 : |f v - ⟪p, v⟫| ≤ 2 * B := by
    have k := abs_real_inner_le_norm p (v : E)
    rw [nv, mul_one] at k
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; linarith
  have s : nz t W u f = (f v - ⟪p, v⟫) * nz t W u (fun _ => 1) + nz t W u (fun U => ⟪p, U⟫) + nz t W u r := by
    conv_lhs => rw [e]
    rw [nz_add t W u (f := fun U => (f v - ⟪p, v⟫) * 1 + ⟪p, U⟫) (by fun_prop) cr,
      nz_add t W u (f := fun _ => (f v - ⟪p, v⟫) * 1) (by fun_prop) cl, nz_smul]
  have k1 : |(f v - ⟪p, v⟫) * nz t W u (fun _ => 1)| ≤ 2 * B * (C * t ^ 2) := by
    rw [abs_mul]; exact mul_le_mul l1 h1 (abs_nonneg _) (by positivity)
  have k2 : |nz t W u fun U => ⟪p, U⟫| ≤ C * B * t ^ 2 :=
    (h2 p).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left np C0) (sq_nonneg t))
  rw [s]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  linarith

/-- The hypotheses hold for example for every linear function `U ↦ a·U` with `|a| ≤ 1` and the bound `B = 1`. -/
example (a : E) (ha : ‖a‖ ≤ 1) : ∃ C, 0 ≤ C ∧ ∀ (u : Dir E) (W : E) (t : ℝ), ‖W‖ ≤ 1 → 0 ≤ t → t ≤ 1 → |nz t W u fun U => ⟪a, U⟫| ≤ C * 1 * t ^ 2 := by
  obtain ⟨C, C0, H⟩ := noise_part (E := E) 1 1
  have d : fderiv ℝ (fun U : E => ⟪a, U⟫) = fun _ => innerSL ℝ a := funext fun x => (innerSL ℝ a).fderiv
  refine ⟨C, C0, H (fun U => ⟪a, U⟫) 1 (contDiff_const.inner ℝ contDiff_id) fun x hx => ⟨?_, ?_, ?_⟩⟩
  · exact (abs_real_inner_le_norm a x).trans (by nlinarith [norm_nonneg a, norm_nonneg x])
  · rw [d]; simpa using ha
  · rw [d, fderiv_const_apply]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp

end RTS.NoisePartUniformBound
