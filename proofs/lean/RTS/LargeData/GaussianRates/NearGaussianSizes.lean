import RTS.LargeData.GaussianRates.DampingForcing

/-!
# Sizes of the state in a stationary law (paper: `prop:near-gauss`)

If the second moments are at most `t² Gs`, then the velocity, the midpoint and its image under `H` have the sizes below. `Λ` bounds the curvature.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrSize

open ChainStep NoiseLimit DampCov DampLimit GsrForm GsrStat GsrDef GsrCorr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*} [Fintype B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {m : E} {h c σ q α l Λ t : ℝ}

section forms

variable (D : Dat p K A H J V h c σ q α l)
include D

theorem V2 (q2 : q ≤ 2) (x : E) : ⟪x, V x⟫ ≤ 2 * ‖x‖ ^ 2 := by
  have a := D.st.V_le x
  have b := (sq_nonneg _).trans (D.st.V_ge x)
  nlinarith

/-- The curvature bound for the inverse. -/
theorem J_ge (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (u : E) : ‖u‖ ^ 2 ≤ Λ * ⟪u, J u⟫ := by
  -- `|u|² = u·H (J u)`, and the form of `H` satisfies the Cauchy-Schwarz inequality
  have q0 : ∀ r : ℝ, 0 ≤ ⟪H u, u⟫ * (r * r) + 2 * ‖u‖ ^ 2 * r + ⟪u, J u⟫ := fun r => by
    have := (mul_nonneg D.m0.le (sq_nonneg _)).trans (D.hm (J u + r • u))
    rw [map_add, _root_.map_smul, D.st.HJ, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, D.st.sH u (J u), D.st.HJ, real_inner_self_eq_norm_sq] at this
    simp only [RCLike.conj_to_real] at this
    linarith
  have d := discrim_le_zero q0
  rw [discrim] at d
  have u0 := D.U0 u
  have k := mul_le_mul_of_nonneg_right (hΛ u) u0
  rcases (sq_nonneg ‖u‖).eq_or_lt with e | e
  · rw [← e]
    have h0 : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
    have : u = 0 := norm_eq_zero.mp h0
    rw [this]; simp
  · have : ‖u‖ ^ 2 * ‖u‖ ^ 2 ≤ (Λ * ⟪u, J u⟫) * ‖u‖ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this e

/-- The step of a linear function with the mean damping. -/
theorem T_mean (z : E × E) : Gs J V (T H h c A z) ≤ Gs J V z ∧ ⟪(T H h c A z).1, J (T H h c A z).1⟫ ≤ Gs J V z := by
  have e := D.st.exact z
  have a := D.A1 (ee h c z)
  have b := mul_nonneg (sq_nonneg σ) ((sq_nonneg _).trans (D.st.V_ge z.2))
  have k : Gs J V (T H h c A z) ≤ Gs J V z := by linarith
  refine ⟨k, le_trans ?_ k⟩
  have := (sq_nonneg _).trans (D.st.V_ge (T H h c A z).2)
  simp only [Gs]; linarith

end forms

section sizes

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure (E × E)} [IsProbabilityMeasure μ]
variable (D : Dat p K A H J V h c σ q α l) (q2 : q ≤ 2) (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (f2 : Fin2 m μ)
  (hk : ∀ z, ∫ w, lin m z w ^ 2 ∂μ ≤ t ^ 2 * Gs J V z)

include D q2 hk in
omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
/-- The velocity in one direction. -/
theorem vel1 (u : E) : ∫ w, ⟪u, w.2⟫ ^ 2 ∂μ ≤ 2 * t ^ 2 * ‖u‖ ^ 2 := by
  have a := hk (0, u)
  have e : ∀ w : E × E, lin m (0, u) w = ⟪u, w.2⟫ := fun w => by simp [lin]
  simp only [e] at a
  refine a.trans ?_
  have := mul_le_mul_of_nonneg_left (V2 D q2 u) (sq_nonneg t)
  simp only [Gs, inner_zero_left, zero_add]; linarith

include D q2 hk in
omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
/-- The midpoint in one direction. -/
theorem pos1 (u : E) : ∫ w, ⟪u, mid h w - m⟫ ^ 2 ∂μ ≤ 1.08 * t ^ 2 * ⟪u, J u⟫ := by
  have a := hk (u, (h / 2) • u)
  simp only [← lin_mid] at a
  refine a.trans ?_
  have b := V2 D q2 u
  have d := D.u_le u
  have e : ⟪(h / 2) • u, V ((h / 2) • u)⟫ = h ^ 2 / 4 * ⟪u, V u⟫ := by
    rw [_root_.map_smul, inner_smul_left, inner_smul_right]; simp; ring
  have k : Gs J V (u, (h / 2) • u) ≤ 1.08 * ⟪u, J u⟫ := by
    simp only [Gs, e]
    have := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ h ^ 2 / 4)
    linarith
  have := mul_le_mul_of_nonneg_left k (sq_nonneg t)
  linarith

include D q2 f2 hk in
/-- The size of the velocity. -/
theorem vel : ∫ w, ‖w.2‖ ^ 2 ∂μ ≤ (1.42 * (t * √(Module.finrank ℝ E))) ^ 2 := by
  have l : ∀ u : E, MemLp (fun w : E × E => ⟪u, w.2⟫) 2 μ := fun u => by
    have := f2.2 (0, u)
    have e : (fun w : E × E => ⟪u, w.2⟫) = lin m (0, u) := by funext w; simp [lin]
    rw [e]; exact this
  rw [(nrm (by fun_prop) l).2]
  refine (sum_le_sum fun i _ => vel1 D q2 hk (stdOrthonormalBasis ℝ E i)).trans ?_
  simp only [OrthonormalBasis.norm_eq_one, one_pow, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have : (0 : ℝ) ≤ t ^ 2 * Module.finrank ℝ E := by positivity
  nlinarith

include D q2 hΛ f2 hk in
/-- The size of the linear score at the midpoint. -/
theorem pos (Λ0 : 0 ≤ Λ) : ∫ w, ‖H (mid h w - m)‖ ^ 2 ∂μ ≤ (1.04 * (t * √Λ * √(Module.finrank ℝ E))) ^ 2 := by
  have mm : Measurable (mid h : E × E → E) := mid_meas
  have l : ∀ u : E, MemLp (fun w : E × E => ⟪u, H (mid h w - m)⟫) 2 μ := fun u => by
    have : (fun w : E × E => ⟪u, H (mid h w - m)⟫) = fun w => ⟪H u, mid h w - m⟫ := by funext w; rw [D.st.sH]
    rw [this]; simp only [lin_mid]; exact f2.2 _
  rw [(nrm (by fun_prop) l).2]
  have k : ∀ i, ∫ w, ⟪stdOrthonormalBasis ℝ E i, H (mid h w - m)⟫ ^ 2 ∂μ ≤ 1.08 * t ^ 2 * Λ := fun i => by
    simp only [← D.st.sH]
    refine (pos1 D q2 hk _).trans ?_
    have : ⟪H (stdOrthonormalBasis ℝ E i), J (H (stdOrthonormalBasis ℝ E i))⟫ ≤ Λ := by
      rw [D.st.JH]; have := hΛ (stdOrthonormalBasis ℝ E i); simpa using this
    gcongr
  refine (sum_le_sum fun i _ => k i).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt Λ0, Real.sq_sqrt (Nat.cast_nonneg _)]
  have : (0 : ℝ) ≤ t ^ 2 * Λ * Module.finrank ℝ E := by positivity
  nlinarith

end sizes

end RTS.GsrSize
