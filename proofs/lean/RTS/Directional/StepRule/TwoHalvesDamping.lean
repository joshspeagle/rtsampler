import RTS.Directional.StepRule.ThermostatFactors
import RTS.Directional.MiniBatchBias.MiniBatchTorusSpace

/-!
# A damping from two halves of the batch (paper: `alg:directional`, `thm:step-rule`)

`C₁` and `C₂` are the cut covariance estimates of two halves of a batch. The damping is `1 - X_b / 2` with `X_b = (C₁ + C₂) / 2 +
(C₁ - C₂)² / 16`. The second term is an unbiased estimate of a quarter of the variance of the first, so it cancels the leading
error of a covariance that is estimated from the same batch, for every law of the scores.
-/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.CutSharp

open DampCov DampLimit NoiseLimit CutRule

section algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B : Type*} [Fintype B] {p : B → ℝ} {C₁ C₂ : B → E →L[ℝ] E} {A : E →L[ℝ] E} {ω ζ : ℝ}

/-- The matrix of the damping `1 - X / 2` from two estimates. -/
noncomputable def Xm (P Q : E →L[ℝ] E) : E →L[ℝ] E := (1 / 2 : ℝ) • (P + Q) + (1 / 16 : ℝ) • ((P - Q).comp (P - Q))

theorem Xm_apply (P Q : E →L[ℝ] E) (e : E) : Xm P Q e = (1 / 2 : ℝ) • (P e + Q e) + (1 / 16 : ℝ) •
    (P (P e - Q e) - Q (P e - Q e)) := rfl

/-- Two estimates with the same mean `A` and eigenvalues in `[0, ω]`, uncorrelated in the sense of `un`. Independent estimates
satisfy it. -/
structure Pair (p : B → ℝ) (C₁ C₂ : B → E →L[ℝ] E) (A : E →L[ℝ] E) (ω : ℝ) : Prop where
  p0 : ∀ b, 0 ≤ p b
  p1 : ∑ b, p b = 1
  m1 : ∀ e, ∑ b, p b • C₁ b e = A e
  m2 : ∀ e, ∑ b, p b • C₂ b e = A e
  s1 : ∀ b x y, ⟪C₁ b x, y⟫ = ⟪x, C₁ b y⟫
  s2 : ∀ b x y, ⟪C₂ b x, y⟫ = ⟪x, C₂ b y⟫
  n1 : ∀ b x, 0 ≤ ⟪C₁ b x, x⟫
  n2 : ∀ b x, 0 ≤ ⟪C₂ b x, x⟫
  l1 : ∀ b x, ⟪C₁ b x, x⟫ ≤ ω * ‖x‖ ^ 2
  l2 : ∀ b x, ⟪C₂ b x, x⟫ ≤ ω * ‖x‖ ^ 2
  ω0 : 0 < ω
  un : ∀ e, ∑ b, p b * ⟪C₁ b e - A e, C₂ b e - A e⟫ = 0

/-- The variance of the average of the two estimates. -/
noncomputable def U (p : B → ℝ) (C₁ C₂ : B → E →L[ℝ] E) (A : E →L[ℝ] E) (e : E) : ℝ :=
  ∑ b, p b * ‖(1 / 2 : ℝ) • (C₁ b e + C₂ b e) - A e‖ ^ 2

namespace Pair

variable (S : Pair p C₁ C₂ A ω)
include S

theorem U_nonneg (e : E) : 0 ≤ U p C₁ C₂ A e := sum_nonneg fun b _ => mul_nonneg (S.p0 b) (sq_nonneg _)

theorem split (e : E) : U p C₁ C₂ A e = 1 / 4 * (∑ b, p b * ‖C₁ b e - A e‖ ^ 2 + ∑ b, p b * ‖C₂ b e - A e‖ ^ 2) := by
  have k : ∀ b, p b * ‖(1 / 2 : ℝ) • (C₁ b e + C₂ b e) - A e‖ ^ 2 = 1 / 4 * (p b * ‖C₁ b e - A e‖ ^ 2 +
      p b * ‖C₂ b e - A e‖ ^ 2) +
      1 / 2 * (p b * ⟪C₁ b e - A e, C₂ b e - A e⟫) := fun b => by
    have : (1 / 2 : ℝ) • (C₁ b e + C₂ b e) - A e = (1 / 2 : ℝ) • ((C₁ b e - A e) + (C₂ b e - A e)) := by module
    rw [this, norm_smul, mul_pow, norm_add_sq_real, norm_eq_abs, sq_abs]; ring
  simp only [U, k, sum_add_distrib, ← mul_sum]
  rw [S.un e]; ring

/-- The mean square of the difference is four times the variance of the average. -/
theorem diff (e : E) : ∑ b, p b * ‖C₁ b e - C₂ b e‖ ^ 2 = 4 * U p C₁ C₂ A e := by
  have k : ∀ b, p b * ‖C₁ b e - C₂ b e‖ ^ 2 = (p b * ‖C₁ b e - A e‖ ^ 2 + p b * ‖C₂ b e - A e‖ ^ 2) -
      2 * (p b * ⟪C₁ b e - A e, C₂ b e - A e⟫) := fun b => by
    have : C₁ b e - C₂ b e = (C₁ b e - A e) - (C₂ b e - A e) := by abel
    rw [this, norm_sub_sq_real]; ring
  simp only [k, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [S.un e, S.split]; ring

theorem A_form (e : E) : ⟪A e, e⟫ = ∑ b, p b * ⟪C₁ b e, e⟫ := by
  rw [← S.m1, sum_inner]; exact sum_congr rfl fun b _ => by rw [real_inner_smul_left]

theorem A_nonneg (e : E) : 0 ≤ ⟪A e, e⟫ := by
  rw [S.A_form]; exact sum_nonneg fun b _ => mul_nonneg (S.p0 b) (S.n1 b e)

/-- The variance is at most `ω / 2` times the mean. -/
theorem U_le (e : E) : U p C₁ C₂ A e ≤ ω / 2 * ⟪A e, e⟫ := by
  have a := spread_of_max S.p0 S.p1 S.ω0 S.m1 S.s1 S.n1 S.l1 e
  have b := spread_of_max S.p0 S.p1 S.ω0 S.m2 S.s2 S.n2 S.l2 e
  rw [S.split]; linarith

/-- The largest eigenvalue of the difference is at most `ω`. -/
theorem gap (b : B) (x : E) : ‖C₁ b x - C₂ b x‖ ^ 2 ≤ ω ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D, D = C₁ b - C₂ b := ⟨_, rfl⟩
  have De : ∀ x, D x = C₁ b x - C₂ b x := fun x => by rw [hD]; rfl
  have sD : ∀ x y, ⟪D x, y⟫ = ⟪x, D y⟫ := fun x y => by rw [De, De, inner_sub_left, inner_sub_right, S.s1, S.s2]
  have f1 : ∀ x, ⟪D x, x⟫ ≤ ω * ‖x‖ ^ 2 := fun x => by rw [De, inner_sub_left]; linarith [S.l1 b x, S.n2 b x]
  have f2 : ∀ x, -(ω * ‖x‖ ^ 2) ≤ ⟪D x, x⟫ := fun x => by rw [De, inner_sub_left]; linarith [S.l2 b x, S.n1 b x]
  rw [← De]
  -- polarization
  by_cases h0 : D x = 0
  · rw [h0, norm_zero, zero_pow two_ne_zero]; positivity
  by_cases hx : x = 0
  · rw [hx, map_zero] at h0; exact absurd rfl h0
  have n1 := norm_pos_iff.mpr h0
  have n2 := norm_pos_iff.mpr hx
  obtain ⟨y, hy⟩ : ∃ y, y = (‖x‖ / ‖D x‖) • D x := ⟨_, rfl⟩
  have ny : ‖y‖ = ‖x‖ := by rw [hy, norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ n1.ne']
  have i : ⟪D x, y⟫ = ‖x‖ * ‖D x‖ := by rw [hy, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have e4 : 4 * ⟪D x, y⟫ = ⟪D (x + y), x + y⟫ - ⟪D (x - y), x - y⟫ := by
    have : ⟪D y, x⟫ = ⟪D x, y⟫ := by rw [sD, real_inner_comm]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, this]; ring
  have a := f1 (x + y)
  have b := f2 (x - y)
  have pl : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 * ‖x‖ ^ 2 := by rw [norm_add_sq_real, norm_sub_sq_real, ny]; ring
  have k : ‖x‖ * ‖D x‖ ≤ ω * ‖x‖ ^ 2 := by
    have : 4 * (‖x‖ * ‖D x‖) ≤ ω * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by rw [← i, e4]; linarith
    rw [pl] at this; linarith
  have k2 : ‖D x‖ ≤ ω * ‖x‖ := by
    refine le_of_mul_le_mul_left ?_ n2
    calc _ ≤ _ := k
      _ = _ := by ring
  calc _ ≤ (ω * ‖x‖) ^ 2 := by gcongr
    _ = _ := by ring

/-- The mean of the damping matrix. -/
theorem mean (e : E) : ⟪∑ b, p b • Xm (C₁ b) (C₂ b) e, e⟫ = ⟪A e, e⟫ + 1 / 4 * U p C₁ C₂ A e := by
  have k : ∀ b, ⟪p b • Xm (C₁ b) (C₂ b) e, e⟫ = 1 / 2 * (p b * ⟪C₁ b e, e⟫) + 1 / 2 * (p b * ⟪C₂ b e, e⟫) +
      1 / 16 * (p b * ‖C₁ b e - C₂ b e‖ ^ 2) := fun b => by
    have : ⟪C₁ b (C₁ b e - C₂ b e) - C₂ b (C₁ b e - C₂ b e), e⟫ = ‖C₁ b e - C₂ b e‖ ^ 2 := by
      rw [inner_sub_left, S.s1, S.s2, ← inner_sub_right, real_inner_self_eq_norm_sq]
    rw [real_inner_smul_left, Xm_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left, this]; ring
  have a2 : ⟪A e, e⟫ = ∑ b, p b * ⟪C₂ b e, e⟫ := by
    rw [← S.m2, sum_inner]; exact sum_congr rfl fun b _ => by rw [real_inner_smul_left]
  rw [sum_inner]
  simp only [k, sum_add_distrib, ← mul_sum]
  rw [← S.A_form, ← a2, S.diff]; ring

theorem sym (b : B) (x y : E) : ⟪Xm (C₁ b) (C₂ b) x, y⟫ = ⟪x, Xm (C₁ b) (C₂ b) y⟫ := by
  have a : ∀ u : E, ⟪C₁ b u - C₂ b u, y⟫ = ⟪u, C₁ b y - C₂ b y⟫ := fun u => by rw [inner_sub_left, inner_sub_right, S.s1, S.s2]
  have c : ∀ u : E, ⟪x, C₁ b u - C₂ b u⟫ = ⟪C₁ b x - C₂ b x, u⟫ := fun u => by rw [inner_sub_left, inner_sub_right, S.s1, S.s2]
  rw [Xm_apply, Xm_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right,
    inner_add_left, inner_add_right, S.s1, S.s2, a, c]

/-- **The mean square error of the damping matrix** lies between `(1 ∓ ω/8)²` times the variance of the average. -/
theorem error (ω8 : ω ≤ 8) (e : E) :
    (1 - ω / 8) ^ 2 * U p C₁ C₂ A e ≤ ∑ b, p b * ‖Xm (C₁ b) (C₂ b) e - ∑ b, p b • Xm (C₁ b) (C₂ b) e‖ ^ 2 ∧
    ∑ b, p b * ‖Xm (C₁ b) (C₂ b) e - ∑ b, p b • Xm (C₁ b) (C₂ b) e‖ ^ 2 ≤ (1 + ω / 8) ^ 2 * U p C₁ C₂ A e := by
  obtain ⟨α, hα⟩ : ∃ α, α = ω / 8 := ⟨_, rfl⟩
  have α0 : 0 < α := by rw [hα]; linarith [S.ω0]
  have α1 : α ≤ 1 := by rw [hα]; linarith
  let Y : B → E := fun b => (1 / 16 : ℝ) • (C₁ b (C₁ b e - C₂ b e) - C₂ b (C₁ b e - C₂ b e))
  let M : B → E := fun b => (1 / 2 : ℝ) • (C₁ b e + C₂ b e) - A e
  have mean' : ∑ b, p b • Xm (C₁ b) (C₂ b) e = A e + ∑ b, p b • Y b := by
    have : ∀ b, p b • Xm (C₁ b) (C₂ b) e = (1 / 2 : ℝ) • (p b • C₁ b e) + (1 / 2 : ℝ) • (p b • C₂ b e) + p b • Y b := fun b => by
      rw [Xm_apply]; module
    simp only [this, sum_add_distrib, ← smul_sum]
    rw [S.m1, S.m2]; congr 1; module
  obtain ⟨y, hy⟩ : ∃ y, y = ∑ b, p b • Y b := ⟨_, rfl⟩
  have dec : ∀ b, Xm (C₁ b) (C₂ b) e - ∑ b, p b • Xm (C₁ b) (C₂ b) e = M b + (Y b - y) := fun b => by
    rw [mean', Xm_apply, ← hy]; simp only [M, Y]; abel
  have hM : ∑ b, p b * ‖M b‖ ^ 2 = U p C₁ C₂ A e := rfl
  have hY : ∑ b, p b * ‖Y b - y‖ ^ 2 ≤ α ^ 2 * U p C₁ C₂ A e := by
    have v : ∑ b, p b * ‖Y b - y‖ ^ 2 = ∑ b, p b * ‖Y b‖ ^ 2 - ‖y‖ ^ 2 := by
      have k : ∀ b, p b * ‖Y b - y‖ ^ 2 = p b * ‖Y b‖ ^ 2 - 2 * ⟪p b • Y b, y⟫ + p b * ‖y‖ ^ 2 := fun b => by
        rw [norm_sub_sq_real, real_inner_smul_left (Y b) y (p b)]; ring
      simp only [k, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
      rw [← sum_inner, ← hy, real_inner_self_eq_norm_sq, S.p1]; ring
    have b1 : ∀ b, p b * ‖Y b‖ ^ 2 ≤ α ^ 2 / 4 * (p b * ‖C₁ b e - C₂ b e‖ ^ 2) := fun b => by
      have g := S.gap b (C₁ b e - C₂ b e)
      have n : ‖Y b‖ ^ 2 = 1 / 256 * ‖C₁ b (C₁ b e - C₂ b e) - C₂ b (C₁ b e - C₂ b e)‖ ^ 2 := by
        simp only [Y]; rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]; norm_num
      rw [n]
      have := mul_le_mul_of_nonneg_left g (S.p0 b)
      have w : ω = 8 * α := by rw [hα]; ring
      rw [w] at this
      linarith
    have := sum_le_sum fun b (_ : b ∈ univ) => b1 b
    rw [← mul_sum, S.diff] at this
    rw [v]; linarith [sq_nonneg ‖y‖]
  have U0 := S.U_nonneg e
  simp only [dec, ← hα]
  constructor
  · have k : ∀ b, (1 - α) * (p b * ‖M b‖ ^ 2) - (1 / α - 1) * (p b * ‖Y b - y‖ ^ 2) ≤ p b * ‖M b + (Y b - y)‖ ^ 2 := fun b => by
      have h1 : 0 ≤ ‖α • M b + (Y b - y)‖ ^ 2 := sq_nonneg _
      have h2 : ‖α • M b + (Y b - y)‖ ^ 2 = α ^ 2 * ‖M b‖ ^ 2 + 2 * α * ⟪M b, Y b - y⟫ + ‖Y b - y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, mul_pow, real_inner_smul_left, norm_eq_abs, sq_abs]; ring
      have h3 : 0 ≤ α * ‖M b‖ ^ 2 + 2 * ⟪M b, Y b - y⟫ + 1 / α * ‖Y b - y‖ ^ 2 := by
        have : α * ‖M b‖ ^ 2 + 2 * ⟪M b, Y b - y⟫ + 1 / α * ‖Y b - y‖ ^ 2 =
            1 / α * (α ^ 2 * ‖M b‖ ^ 2 + 2 * α * ⟪M b, Y b - y⟫ + ‖Y b - y‖ ^ 2) := by field_simp
        rw [this, ← h2]; positivity
      have h4 : (1 - α) * ‖M b‖ ^ 2 - (1 / α - 1) * ‖Y b - y‖ ^ 2 ≤ ‖M b + (Y b - y)‖ ^ 2 := by rw [norm_add_sq_real]; linarith
      have := mul_le_mul_of_nonneg_left h4 (S.p0 b)
      linarith
    have := sum_le_sum fun b (_ : b ∈ univ) => k b
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hM] at this
    have c0 : 0 ≤ 1 / α - 1 := by rw [sub_nonneg, le_div_iff₀ α0]; linarith
    have c1 := mul_le_mul_of_nonneg_left hY c0
    have c2 : (1 / α - 1) * (α ^ 2 * U p C₁ C₂ A e) = (α - α ^ 2) * U p C₁ C₂ A e := by field_simp
    rw [c2] at c1
    linarith
  · have k : ∀ b, p b * ‖M b + (Y b - y)‖ ^ 2 ≤ (1 + α) * (p b * ‖M b‖ ^ 2) + (1 + 1 / α) * (p b * ‖Y b - y‖ ^ 2) := fun b => by
      have h2 : ‖α • M b - (Y b - y)‖ ^ 2 = α ^ 2 * ‖M b‖ ^ 2 - 2 * α * ⟪M b, Y b - y⟫ + ‖Y b - y‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, mul_pow, real_inner_smul_left, norm_eq_abs, sq_abs]; ring
      have h3 : 0 ≤ α * ‖M b‖ ^ 2 - 2 * ⟪M b, Y b - y⟫ + 1 / α * ‖Y b - y‖ ^ 2 := by
        have : α * ‖M b‖ ^ 2 - 2 * ⟪M b, Y b - y⟫ + 1 / α * ‖Y b - y‖ ^ 2 =
            1 / α * (α ^ 2 * ‖M b‖ ^ 2 - 2 * α * ⟪M b, Y b - y⟫ + ‖Y b - y‖ ^ 2) := by field_simp
        rw [this, ← h2]; positivity
      have h4 : ‖M b + (Y b - y)‖ ^ 2 ≤ (1 + α) * ‖M b‖ ^ 2 + (1 + 1 / α) * ‖Y b - y‖ ^ 2 := by rw [norm_add_sq_real]; linarith
      have := mul_le_mul_of_nonneg_left h4 (S.p0 b)
      linarith
    have := sum_le_sum fun b (_ : b ∈ univ) => k b
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hM] at this
    have c1 := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 1 + 1 / α)
    have c2 : (1 + 1 / α) * (α ^ 2 * U p C₁ C₂ A e) = (α + α ^ 2) * U p C₁ C₂ A e := by field_simp; ring
    rw [c2] at c1
    linarith

end Pair

end algebra

/-! ### Second moments between a lower and an upper solution -/

section moments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*} [Fintype B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {h c s q γ : ℝ}

/-- **The fixed point.** `N` is the fresh noise of a step, `F` an upper and `L` a lower solution. -/
theorem fixed (S : Step p K A H J V h c s q) (hχ : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)) (γ0 : 0 < γ)
    (γ1 : γ < 1)
    (hγ : ∀ z, Op p K H h c (Op p K H h c (Gs J V)) z ≤ γ ^ 4 * Gs J V z) {N F L : E × E → ℝ} (N0 : ∀ z, 0 ≤ N z)
        (F0 : ∀ z, 0 ≤ F z)
    (hF : ∀ z, Op p K H h c F z + N z ≤ F z) {D : ℝ} (D0 : 0 ≤ D) (L1 : ∀ z, L z ≤ D * Gs J V z)
    (hL : ∀ z, L z ≤ Op p K H h c L z + N z) :
    ∃ Γ : E × E → ℝ, (∀ z, Γ z = Op p K H h c Γ z + N z) ∧ ∀ z, L z ≤ Γ z ∧ Γ z ≤ F z := by
  let W : (E × E → ℝ) → E × E → ℝ := fun F z => Op p K H h c F z + N z
  let f : ℕ → E × E → ℝ := fun k => W^[k] fun _ => 0
  have fs : ∀ k z, f (k + 1) z = Op p K H h c (f k) z + N z := fun k z => by simp only [f, Function.iterate_succ_apply']; rfl
  have mono : ∀ k z, f k z ≤ f (k + 1) z := fun k => by
    induction k with
    | zero => intro z; rw [fs]; simp only [f, Function.iterate_zero, id, Op, mul_zero, sum_const_zero, zero_add]; exact N0 z
    | succ k ih => intro z; rw [fs k, fs (k + 1)]; exact add_le_add (S.Op_mono ih z) le_rfl
  have ub : ∀ k z, f k z ≤ F z := fun k => by
    induction k with
    | zero => exact F0
    | succ k ih => intro z; rw [fs]; exact (add_le_add (S.Op_mono ih z) le_rfl).trans (hF z)
  let Γ : E × E → ℝ := fun z => ⨆ k, f k z
  have lim : ∀ z, Tendsto (fun k => f k z) atTop (𝓝 (Γ z)) := fun z =>
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => mono k z) ⟨_, by rintro _ ⟨k, rfl⟩; exact ub k z⟩
  let f' : ℕ → E × E → ℝ := fun k => W^[k] L
  have fs' : ∀ k z, f' (k + 1) z = Op p K H h c (f' k) z + N z := fun k z => by simp only [f', Function.iterate_succ_apply']; rfl
  have lb : ∀ k z, L z ≤ f' k z := fun k => by
    induction k with
    | zero => intro z; exact le_rfl
    | succ k ih => intro z; rw [fs']; exact (hL z).trans (add_le_add (S.Op_mono ih z) le_rfl)
  obtain ⟨C, C0, hC⟩ := decay S hχ (κ := γ ^ 4) (δ := γ) (R := 0) (D := D) hγ γ0 le_rfl D0 γ1.le
    (Or.inl (pow_lt_pow_right_of_lt_one₀ γ0 γ1 (by norm_num))) (F := fun k z => f' k z - f k z)
    (fun z => by simpa [f, f'] using L1 z) fun k z => by rw [fs, fs', Op_sub]; linarith
  refine ⟨Γ, fun z => ?_, fun z => ⟨?_, le_of_tendsto' (lim z) fun k => ub k z⟩⟩
  · refine tendsto_nhds_unique ((lim z).comp (tendsto_add_atTop_nat 1)) ?_
    have : Tendsto (fun k => Op p K H h c (f k) z + N z) atTop (𝓝 (Op p K H h c Γ z + N z)) :=
      (tendsto_finsetSum _ fun b _ => (lim _).const_mul _).add_const _
    exact this.congr fun k => (fs k z).symm
  · have t : Tendsto (fun k => f k z + C * γ ^ k * Gs J V z) atTop (𝓝 (Γ z + C * 0 * Gs J V z)) :=
      (lim z).add (((tendsto_pow_atTop_nhds_zero_of_lt_one γ0.le γ1).const_mul C).mul_const _)
    rw [mul_zero, zero_mul, add_zero] at t
    exact ge_of_tendsto' t fun k => by linarith [lb k z, hC k z]

/-- **Convergence to the fixed point.** `u` are the second moments and `l` the means of the chain. -/
theorem converge (S : Step p K A H J V h c s q) (hχ : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)) (γ0 : 0 < γ)
    (γ1 : γ < 1)
    (hγ : ∀ z, Op p K H h c (Op p K H h c (Gs J V)) z ≤ γ ^ 4 * Gs J V z) {N Γ : E × E → ℝ}
    (hΓ : ∀ z, Γ z = Op p K H h c Γ z + N z) {a : ℝ} (a0 : 0 ≤ a) (Γ0 : ∀ z, |Γ z| ≤ a * Gs J V z) {u l : ℕ → E × E → ℝ}
        {r : B → E × E → ℝ}
    {D : ℝ} (D0 : 0 ≤ D) (hr : ∀ z, ∑ b, p b * r b z ^ 2 ≤ a * Gs J V z) (u0 : ∀ z, |u 0 z| ≤ D * Gs J V z) (l0 : ∀ z, l 0 z ^ 2 ≤
        D * Gs J V z)
    (hl : ∀ k z, l (k + 1) z = ∑ b, p b * l k (T H h c (K b) z))
    (hu : ∀ k z, u (k + 1) z = Op p K H h c (u k) z + N z + 2 * ∑ b, p b * (l k (T H h c (K b) z) * r b z)) :
    ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z, |u k z - Γ z| ≤ C * γ ^ k * Gs J V z := by
  have G0 := S.Gs_nonneg
  obtain ⟨M, M0, hM⟩ := decay S hχ (κ := γ ^ 4) (δ := γ ^ 2) (R := 0) (D := D) hγ (by positivity) le_rfl D0
      (pow_le_one₀ γ0.le γ1.le)
    (Or.inr ⟨by rw [← pow_mul], rfl⟩) (F := fun k z => l k z ^ 2) l0 fun k z => by
      rw [hl, zero_mul, zero_mul, add_zero]
      have cs' := sum_mul_sq_le_sq_mul_sq univ (fun b => √(p b)) (fun b => √(p b) * l k (T H h c (K b) z))
      have e1 : ∑ b, √(p b) * (√(p b) * l k (T H h c (K b) z)) = ∑ b, p b * l k (T H h c (K b) z) :=
        sum_congr rfl fun b _ => by rw [← mul_assoc, mul_self_sqrt (S.p0 b)]
      have e2 : ∑ b, √(p b) ^ 2 = 1 := by rw [← S.p1]; exact sum_congr rfl fun b _ => sq_sqrt (S.p0 b)
      have e3 : ∑ b, (√(p b) * l k (T H h c (K b) z)) ^ 2 = Op p K H h c (fun z => l k z ^ 2) z :=
        sum_congr rfl fun b _ => by rw [mul_pow, sq_sqrt (S.p0 b)]
      rw [e1, e2, e3, one_mul] at cs'; exact cs'
  have pert : ∀ k z, |2 * ∑ b, p b * (l k (T H h c (K b) z) * r b z)| ≤ (M + a) * γ ^ k * Gs J V z := fun k z => by
    have gk : 0 < γ ^ k := by positivity
    have x : |2 * ∑ b, p b * (l k (T H h c (K b) z) * r b z)| ≤
        (γ ^ k)⁻¹ * Op p K H h c (fun z => l k z ^ 2) z + γ ^ k * ∑ b, p b * r b z ^ 2 := by
      rw [Op, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
      obtain ⟨x, hx⟩ : ∃ x, x = l k (T H h c (K b) z) := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = r b z := ⟨_, rfl⟩
      rw [← hx, ← hy]
      have t : |2 * (x * y)| ≤ (γ ^ k)⁻¹ * x ^ 2 + γ ^ k * y ^ 2 := by
        have e : (γ ^ k)⁻¹ * x ^ 2 + γ ^ k * y ^ 2 - 2 * (x * y) = (γ ^ k)⁻¹ * (x - γ ^ k * y) ^ 2 := by field_simp; ring
        have e' : (γ ^ k)⁻¹ * x ^ 2 + γ ^ k * y ^ 2 + 2 * (x * y) = (γ ^ k)⁻¹ * (x + γ ^ k * y) ^ 2 := by field_simp; ring
        have i1 : 0 ≤ (γ ^ k)⁻¹ * (x - γ ^ k * y) ^ 2 := by positivity
        have i2 : 0 ≤ (γ ^ k)⁻¹ * (x + γ ^ k * y) ^ 2 := by positivity
        rw [abs_le]; constructor <;> linarith
      rw [show 2 * (p b * (x * y)) = p b * (2 * (x * y)) by ring, abs_mul, abs_of_nonneg (S.p0 b)]
      calc _ ≤ p b * ((γ ^ k)⁻¹ * x ^ 2 + γ ^ k * y ^ 2) := mul_le_mul_of_nonneg_left t (S.p0 b)
        _ = _ := by ring
    have y : Op p K H h c (fun z => l k z ^ 2) z ≤ M * (γ ^ 2) ^ k * Gs J V z := by
      have := S.Op_mono (hM k) z
      rw [Op_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left (Op_le S hχ z) (by positivity))
    calc _ ≤ (γ ^ k)⁻¹ * (M * (γ ^ 2) ^ k * Gs J V z) + γ ^ k * (a * Gs J V z) := x.trans (add_le_add
          (mul_le_mul_of_nonneg_left y (by positivity)) (mul_le_mul_of_nonneg_left (hr z) gk.le))
      _ = _ := by rw [← pow_mul, mul_comm 2 k, pow_mul]; field_simp
  obtain ⟨C, C0, hC⟩ := decay S hχ (κ := γ ^ 4) (δ := γ) (R := M + a) (D := D + a) hγ γ0 (by linarith) (by linarith) γ1.le
    (Or.inl (pow_lt_pow_right_of_lt_one₀ γ0 γ1 (by norm_num))) (F := fun k z => |u k z - Γ z|)
    (fun z => by
      have := abs_sub (u 0 z) (Γ z)
      have := u0 z
      have := Γ0 z
      linarith) fun k z => by
        have e : u (k + 1) z - Γ z = Op p K H h c (fun z => u k z - Γ z) z + 2 * ∑ b, p b * (l k (T H h c (K b) z) * r b z) := by
          rw [Op_sub, hu, hΓ z]
          have := hΓ z
          linarith
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add ?_ (pert k z))
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun b _ => ?_))
        rw [abs_mul, abs_of_nonneg (S.p0 b)]
  exact ⟨C, γ, C0, γ0, γ1, hC⟩

end moments

/-! ### Noise that the damping misses -/

section chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B : Type*} [Fintype B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {n : B → E} {m : E} {h c s q : ℝ}

theorem norm_mean_le (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (x : B → E) : ‖∑ b, p b • x b‖ ^ 2 ≤ ∑ b, p b * ‖x b‖ ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y = ∑ b, p b • x b := ⟨_, rfl⟩
  have k : ∀ b, 2 * ⟪p b • x b, y⟫ - p b * ‖y‖ ^ 2 ≤ p b * ‖x b‖ ^ 2 := fun b => by
    have := mul_nonneg (p0 b) (sq_nonneg ‖x b - y‖)
    rw [norm_sub_sq_real] at this
    rw [real_inner_smul_left]; linarith
  have := sum_le_sum fun b (_ : b ∈ univ) => k b
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, p1, ← sum_inner, ← hy, real_inner_self_eq_norm_sq] at this
  rw [← hy]; linarith

/-- **Two successive velocities control the direction of the kick.** -/
theorem kick_le (S : Step p K A H J V h c s q) (c0 : 0 ≤ c) (z : E × E) :
    4 * (1 - q / 4) ^ 2 * ‖ee h c z‖ ^ 2 ≤ (1 + c) * (Op p K H h c (fun z => ‖z.2‖ ^ 2) z + c * ‖z.2‖ ^ 2) := by
  obtain ⟨e, he⟩ : ∃ e, e = ee h c z := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = e - (1 / 4 : ℝ) • ((2 : ℝ) • (e - A e) + h ^ 2 • H e) := ⟨_, rfl⟩
  have r : 0 < 1 - q / 4 := by linarith [S.q4]
  have a1 : (1 - q / 4) * ‖e‖ ≤ ‖P‖ := by
    have i : ⟪P, e⟫ = ‖e‖ ^ 2 - 1 / 4 * (2 * ⟪e - A e, e⟫ + h ^ 2 * ⟪H e, e⟫) := by
      rw [hP, inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
    have k := S.Qq e
    have u := real_inner_le_norm P e
    rcases (norm_nonneg e).eq_or_lt with z0 | z0
    · rw [← z0, mul_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ z0
      calc _ = (1 - q / 4) * ‖e‖ ^ 2 := by ring
        _ ≤ ⟪P, e⟫ := by rw [i]; linarith
        _ ≤ _ := u
  have a2 : ∑ b, p b • ((T H h c (K b) z).2 + c • z.2) = (2 : ℝ) • P := by
    have k : ∀ b, p b • ((T H h c (K b) z).2 + c • z.2) = p b • (e - (h ^ 2 / 2) • H e) + p b • K b e := fun b => by
      have : (T H h c (K b) z).2 + c • z.2 = e - (h ^ 2 / 2) • H e + K b e := by
        simp only [T, ← he]
        have : e = (h / 2) • z.1 + c • z.2 := he
        rw [show (h / 2) • z.1 = e - c • z.2 by rw [this]; abel]; abel
      rw [this, smul_add]
    simp only [k, sum_add_distrib, ← sum_smul, S.p1, one_smul, S.mean]
    rw [hP]; module
  have a3 := norm_mean_le S.p0 S.p1 fun b => (T H h c (K b) z).2 + c • z.2
  rw [a2, norm_smul, mul_pow, norm_eq_abs, sq_abs] at a3
  have a4 : ∀ b, p b * ‖(T H h c (K b) z).2 + c • z.2‖ ^ 2 ≤ (1 + c) * (p b * ‖(T H h c (K b) z).2‖ ^ 2 +
      p b * (c * ‖z.2‖ ^ 2)) := fun b => by
    have := mul_nonneg (S.p0 b) (mul_nonneg c0 (sq_nonneg ‖(T H h c (K b) z).2 - z.2‖))
    rw [norm_sub_sq_real] at this
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs]
    linarith
  have a5 := sum_le_sum fun b (_ : b ∈ univ) => a4 b
  rw [← mul_sum, sum_add_distrib, ← sum_mul, S.p1, one_mul] at a5
  rw [← he]
  calc _ = 2 ^ 2 * ((1 - q / 4) * ‖e‖) ^ 2 := by ring
    _ ≤ 2 ^ 2 * ‖P‖ ^ 2 := by gcongr
    _ ≤ _ := a3.trans a5

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Second moments when the damping misses some of the noise.** The damping compensates the kick noise up to `L` in every
direction. The refresh removes the rest, so `L` enters the variance only through `L (1 + c) / (4 (1 - c) (1 - q/4)²)`. -/
theorem lost_moments (S : Step p K A H J V h c s q) (s0 : 0 < s) (c0 : 0 ≤ c) (hn : ∑ b, p b • n b = 0)
    (hχ : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)) {a a' L : ℝ} (a1 : 1 ≤ a) (L0 : 0 ≤ L)
    (up : ∀ e, ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 ≤ a * (2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)) + L * ‖e‖ ^ 2)
    (hL : L * (1 + c) ≤ 4 * (1 - q / 4) ^ 2 * (1 - c) * (a - 1)) (a0' : 0 ≤ a') (a1' : a' ≤ 1 - q / 4)
    (lo : ∀ e, a' * (2 * ⟪e - A e, e⟫ - chi p K A e) ≤ ∑ b, p b * (h * ⟪e, n b⟫) ^ 2) :
    ∃ Γ : E × E → ℝ, (∀ z, a' * Gs J V z ≤ Γ z ∧ Γ z ≤ a * Gs J V z) ∧ ∀ X : Measure (E × E), Fin2 m X →
      ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z, |∫ w, lin m z w ^ 2 ∂law p K H n m h c s X k - Γ z| ≤ C * γ ^ k * Gs J V z := by
  have ν0 : ∀ e : E, 0 ≤ ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 := fun e => sum_nonneg fun b _ => mul_nonneg (S.p0 b) (sq_nonneg _)
  obtain ⟨γ, γ0, γ1, hγ⟩ := two_steps S s0 hχ
  have G0 := S.Gs_nonneg
  have r : 0 < 1 - q / 4 := by linarith [S.q4]
  have c1 : 0 < 1 + c := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = L * (1 + c) / (4 * (1 - q / 4) ^ 2) := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have κe : κ * (4 * (1 - q / 4) ^ 2) = L * (1 + c) := by rw [hκ]; exact div_mul_cancel₀ _ (by positivity)
  have κ1 : κ * (1 + c) ≤ (a - 1) * s ^ 2 := by
    have p4 : 0 < 4 * (1 - q / 4) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ p4
    have s2 : s ^ 2 = (1 - c) * (1 + c) := by linarith [S.cs1]
    calc _ = κ * (4 * (1 - q / 4) ^ 2) * (1 + c) := by ring
      _ = L * (1 + c) * (1 + c) := by rw [κe]
      _ ≤ 4 * (1 - q / 4) ^ 2 * (1 - c) * (a - 1) * (1 + c) := mul_le_mul_of_nonneg_right hL c1.le
      _ = _ := by rw [s2]; ring
  have κ2 : κ ≤ a := by
    have s1 : s ^ 2 ≤ 1 := by linarith [S.cs1, sq_nonneg c]
    have := mul_le_mul_of_nonneg_left s1 (by linarith : 0 ≤ a - 1)
    linarith [mul_nonneg κ0 c0]
  have ge2 : ∀ z : E × E, ‖z.2‖ ^ 2 ≤ Gs J V z := fun z => by
    have a := G0 (z.1, 0)
    have b := S.V_ge z.2
    simp only [Gs, inner_zero_left, add_zero] at a ⊢
    linarith
  have kick : ∀ z, L * ‖ee h c z‖ ^ 2 ≤ κ * (Op p K H h c (fun z => ‖z.2‖ ^ 2) z + c * ‖z.2‖ ^ 2) := fun z => by
    have k := mul_le_mul_of_nonneg_left (kick_le S c0 z) κ0
    refine le_of_mul_le_mul_right ?_ c1
    calc _ = L * (1 + c) * ‖ee h c z‖ ^ 2 := by ring
      _ = κ * (4 * (1 - q / 4) ^ 2 * ‖ee h c z‖ ^ 2) := by rw [← κe]; ring
      _ ≤ _ := k
      _ = _ := by ring
  let F : E × E → ℝ := fun z => a * Gs J V z - κ * ‖z.2‖ ^ 2
  have F0 : ∀ z, 0 ≤ F z := fun z => by
    have := mul_le_mul κ2 (ge2 z) (sq_nonneg _) (by linarith : 0 ≤ a)
    simp only [F]; linarith
  have FG : ∀ z, F z ≤ a * Gs J V z := fun z => by
    have : 0 ≤ κ * ‖z.2‖ ^ 2 := by positivity
    simp only [F]; linarith
  have hF : ∀ z, Op p K H h c F z + Nz (fun e => ∑ b, p b * (h * ⟪e, n b⟫) ^ 2) h c s z ≤ F z := fun z => by
    have e1 : Op p K H h c F z = a * Op p K H h c (Gs J V) z - κ * Op p K H h c (fun z => ‖z.2‖ ^ 2) z := by
      rw [← Op_mul, ← Op_mul, ← Op_sub]
    have k1 := mul_le_mul_of_nonneg_left (S.above z) (by linarith : 0 ≤ a)
    have k2 := up (ee h c z)
    have k3 := kick z
    have k4 := mul_le_mul_of_nonneg_left (S.V_ge z.2) (mul_nonneg (by linarith : 0 ≤ a) (sq_nonneg s))
    have k5 := mul_le_mul_of_nonneg_right κ1 (sq_nonneg ‖z.2‖)
    simp only [Nz]
    rw [e1]; simp only [F]
    linarith
  have N0 : ∀ z, 0 ≤ Nz (fun e => ∑ b, p b * (h * ⟪e, n b⟫) ^ 2) h c s z := fun z => add_nonneg (ν0 _) (by positivity)
  obtain ⟨Γ, hΓ, hb⟩ := fixed S hχ γ0 γ1 hγ N0 F0 hF a0' (L := fun z => a' * Gs J V z) (fun z => le_rfl)
    fun z => sub S a0' a1' lo (fun z => le_rfl) z
  refine ⟨Γ, fun z => ⟨(hb z).1, (hb z).2.trans (FG z)⟩, fun X hX => ?_⟩
  obtain ⟨D, D0, hD⟩ := quad_bound S (second_cont hX) fun t z => by
    simp only [lin_smul, mul_pow]; exact integral_const_mul _ _
  have ls : ∀ k, law p K H n m h c s X (k + 1) = nxt p K H n m h c s (law p K H n m h c s X k) :=
      fun k => Function.iterate_succ_apply' _ _ _
  have f2 : ∀ k, Fin2 m (law p K H n m h c s X k) := fun k => by
    induction k with
    | zero => exact hX
    | succ k ih => rw [ls]; exact (moments S hn ih).1
  refine converge S hχ γ0 γ1 hγ hΓ (a := a) (by linarith) (fun z => ?_) (u := fun k z => ∫ w, lin m z w ^ 2 ∂law p K H n
      m h c s X k)
    (l := fun k z => ∫ w, lin m z w ∂law p K H n m h c s X k) (r := fun b z => h * ⟪ee h c z, n b⟫) D0 (fun z => ?_) hD
    (fun z => (mean_sq_le hX z).trans ((le_abs_self _).trans (hD z))) (fun k z => ?_) fun k z => ?_
  · rw [abs_of_nonneg ((mul_nonneg a0' (G0 z)).trans (hb z).1)]; exact (hb z).2.trans (FG z)
  · have k1 := hF z
    have k2 := S.Op_mono F0 z
    have k3 := FG z
    simp only [Op, mul_zero, sum_const_zero] at k2
    simp only [Nz] at k1
    have : 0 ≤ s ^ 2 * ‖z.2‖ ^ 2 := by positivity
    have k4 : 0 ≤ Op p K H h c F z := k2
    linarith
  · simp only [ls]; exact (moments S hn (f2 k)).2.1 z
  · simp only [ls]; exact (moments S hn (f2 k)).2.2 z

/-! ### The limit for the damping from two halves -/

variable {C₁ C₂ : B → E →L[ℝ] E} {C : E →L[ℝ] E} {ω ζ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The mean of the damping matrix. -/
noncomputable def XM (p : B → ℝ) (C₁ C₂ : B → E →L[ℝ] E) : E →L[ℝ] E := ∑ b, p b • Xm (C₁ b) (C₂ b)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem XM_apply (e : E) : XM p C₁ C₂ e = ∑ b, p b • Xm (C₁ b) (C₂ b) e := by simp [XM, sum_apply]

/-- The damping from two halves. -/
noncomputable def Ks (C₁ C₂ : B → E →L[ℝ] E) (b : B) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Xm (C₁ b) (C₂ b)

/-- The factor in the upper bound. -/
noncomputable def Gu (ω q : ℝ) : ℝ := (1 + ω / 8) ^ 2 / (1 - q / 4) - 1

/-- The factor in the lower bound. -/
noncomputable def Gl (ω : ℝ) : ℝ := 1 - (1 - ω / 8) ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem form (S : Pair p C₁ C₂ C ω) (e : E) : ⟪XM p C₁ C₂ e, e⟫ = ⟪C e, e⟫ + 1 / 4 * U p C₁ C₂ C e := by rw [XM_apply, S.mean]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem chi_eq (e : E) : 4 * chi p (Ks C₁ C₂) (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • XM p C₁ C₂) e =
    ∑ b, p b * ‖Xm (C₁ b) (C₂ b) e - ∑ b, p b • Xm (C₁ b) (C₂ b) e‖ ^ 2 := by
  rw [chi, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have : Ks C₁ C₂ b e - (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • XM p C₁ C₂) e =
      (-(1 / 2) : ℝ) • (Xm (C₁ b) (C₂ b) e - ∑ b, p b • Xm (C₁ b) (C₂ b) e) := by
    rw [← XM_apply]
    change e - (1 / 2 : ℝ) • Xm (C₁ b) (C₂ b) e - (e - (1 / 2 : ℝ) • XM p C₁ C₂ e) = _
    module
  rw [this, norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **What the damping compensates**, from above and from below. -/
theorem balance (S : Pair p C₁ C₂ C ω) (ω8 : ω ≤ 8) (q4 : q < 4) (q0 : 0 < q) (ζ0 : 0 ≤ ζ) (var : ∀ e, U p C₁ C₂ C e ≤
    ζ * ⟪C e, e⟫) (e : E) :
    (1 - ζ / 4 * Gu ω q) * ⟪C e, e⟫ ≤ 2 * ⟪e - (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • XM p C₁ C₂) e, e⟫ -
        chi p (Ks C₁ C₂) (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • XM p C₁ C₂) e / (1 - q / 4) ∧
    2 * ⟪e - (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • XM p C₁ C₂) e, e⟫ -
        chi p (Ks C₁ C₂) (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • XM p C₁ C₂) e ≤ (1 + ζ / 4 * Gl ω) * ⟪C e, e⟫ := by
  obtain ⟨k1, k2⟩ := S.error ω8 e
  rw [← chi_eq] at k1 k2
  have u0 := S.U_nonneg e
  have u1 := var e
  have r : 0 < 1 - q / 4 := by linarith
  have gu : 0 ≤ Gu ω q := by
    have : 1 ≤ (1 + ω / 8) ^ 2 / (1 - q / 4) := by
      rw [one_le_div r]; nlinarith [S.ω0]
    unfold Gu; linarith
  have gl : 0 ≤ Gl ω := by unfold Gl; nlinarith [S.ω0]
  rw [NoiseLimit.dA, form S]
  constructor
  · have k3 : chi p (Ks C₁ C₂) (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • XM p C₁ C₂) e / (1 - q / 4) ≤ 1 / 4 * (Gu ω q + 1) * U
      p C₁ C₂ C e := by
      rw [div_le_iff₀ r]
      have : 1 / 4 * (Gu ω q + 1) * U p C₁ C₂ C e * (1 - q / 4) = 1 / 4 * ((1 + ω / 8) ^ 2 * U p C₁ C₂ C e) := by
        unfold Gu; field_simp; ring
      rw [this]; linarith
    have := mul_le_mul_of_nonneg_left u1 gu
    linarith
  · have := mul_le_mul_of_nonneg_left u1 gl
    unfold Gl at this ⊢
    linarith

/-- **The noise limit of the damping from two halves.** `C` is the mean of the cut estimates. The damping misses at most the
factor `t` and the amount `L` of the noise. -/
theorem split_limit (S : Pair p C₁ C₂ C ω) (ω8 : ω ≤ 8) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (h0 : 0 < h)
    (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) (c0 : 0 ≤ c) (hn : ∑ b, p b • n b = 0) (ζ0 : 0 ≤ ζ) (var : ∀ e, U p C₁ C₂ C e ≤
        ζ * ⟪C e, e⟫)
    (q0 : 0 < q) (q4 : q < 4) (Qq : ∀ x, (1 + ζ / 4) * ⟪C x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) {a t L : ℝ}
    (hi : ∀ e, ⟪C e, e⟫ ≤ ∑ b, p b * (h * ⟪e, n b⟫) ^ 2) (lo : ∀ e, ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 ≤ t * ⟪C e, e⟫ + L * ‖e‖ ^ 2)
    (a1 : 1 ≤ a) (t0 : 0 < t) (L0 : 0 ≤ L) (ha : t ≤ a * (1 - ζ / 4 * Gu ω q)) (hL : L * (1 + c) ≤ 4 * (1 - q / 4) ^ 2 *
        (1 - c) * (a - 1)) :
    ∃ J : E →L[ℝ] E, (∀ x, H (J x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ u, min (1 - q / 4) (1 + ζ / 4 * Gl ω)⁻¹ * ⟪u, J u⟫ ≤ Γ (u, 0) ∧ Γ (u, 0) ≤ a * ⟪u, J u⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C' γ, 0 ≤ C' ∧ 0 < γ ∧ γ < 1 ∧ ∀ k u,
        |∫ w, ⟪u, w.1 - m⟫ ^ 2 ∂law p (Ks C₁ C₂) H n m h c s X k - Γ (u, 0)| ≤ C' * γ ^ k * ⟪u, J u⟫ := by
  have C0 := S.A_nonneg
  have r : 0 < 1 - q / 4 := by linarith
  have pos : 0 < 1 - ζ / 4 * Gu ω q := by
    by_contra k
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a) (not_lt.mp k)
    linarith
  have gl : 0 ≤ Gl ω := by unfold Gl; nlinarith [S.ω0]
  have dl : 0 < 1 + ζ / 4 * Gl ω := by positivity
  obtain ⟨J, V, T⟩ := mk (p := p) (Zb := fun b => Xm (C₁ b) (C₂ b)) (Z := XM p C₁ C₂) (H := H) (h := h) (c := c) (s := s) (q := q)
    S.p0 S.p1 sH posH h0 cs1 (fun e => (XM_apply e).symm) S.sym (fun e => by rw [form S]; linarith [C0 e, S.U_nonneg e]) q0
    (fun x => by rw [form S]; linarith [var x, Qq x]) q4
  have bal := balance S ω8 q4 q0 ζ0 var
  obtain ⟨Γ, h1, h2⟩ := lost_moments (m := m) (n := n) (K := Ks C₁ C₂) (a := a)
      (a' := min (1 - q / 4) (1 + ζ / 4 * Gl ω)⁻¹) (L := L)
    T s0 c0 hn (fun e => le_trans (mul_nonneg pos.le (C0 e)) (bal e).1) a1 L0 (fun e => by
      have k1 := mul_le_mul_of_nonneg_left (bal e).1 (by linarith : 0 ≤ a)
      have k2 := mul_le_mul_of_nonneg_right ha (C0 e)
      have k3 := lo e
      linarith) hL (le_min r.le (inv_pos.mpr dl).le) (min_le_left _ _) fun e => by
      have k0 : 0 ≤ min (1 - q / 4) (1 + ζ / 4 * Gl ω)⁻¹ := le_min r.le (inv_pos.mpr dl).le
      have k1 := mul_le_mul_of_nonneg_left (bal e).2 k0
      have k2 := mul_le_mul_of_nonneg_right (min_le_right (1 - q / 4) (1 + ζ / 4 * Gl ω)⁻¹) (mul_nonneg dl.le (C0 e))
      have k3 : (1 + ζ / 4 * Gl ω)⁻¹ * ((1 + ζ / 4 * Gl ω) * ⟪C e, e⟫) = ⟪C e, e⟫ :=
          by rw [← mul_assoc, inv_mul_cancel₀ dl.ne', one_mul]
      rw [k3] at k2
      exact k1.trans (k2.trans (hi e))
  have g : ∀ u : E, Gs J V (u, 0) = ⟪u, J u⟫ := fun u => by simp [Gs]
  refine ⟨J, T.HJ, Γ, fun u => by rw [← g]; exact h1 (u, 0), fun X hX => ?_⟩
  obtain ⟨C', γ, c1, c2, c3, hC⟩ := h2 X hX
  refine ⟨C', γ, c1, c2, c3, fun k u => ?_⟩
  have := hC k (u, 0)
  rw [g] at this
  simpa only [lin, inner_zero_left, add_zero] using this

end chain

/-! ### Two independent halves -/

section halves

open AlgoTwo BatchVar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {R : Ω → E →L[ℝ] E} {v : Ω → E} {ω h : ℝ}

/-- An estimate with its eigenvalues cut at `ω`. -/
noncomputable def cutm (ω : ℝ) (R : E →L[ℝ] E) : E →L[ℝ] E := diag (eb R) fun i => min (ev R i) ω

theorem cutm_le_self {R : E →L[ℝ] E} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (e : E) : ⟪cutm ω R e, e⟫ ≤ ⟪R e, e⟫ := by
  rw [← spec sR e]; exact diag_mono _ (fun i => min_le_left _ _) e

/-- What the cut removes is at most the excess of the largest eigenvalue. -/
theorem excess {R : E →L[ℝ] E} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) {l : ℝ} (l0 : 0 ≤ l) (hl : ∀ x, ⟪R x, x⟫ ≤
    (ω + l) * ‖x‖ ^ 2) (e : E) :
    ⟪R e, e⟫ ≤ ⟪cutm ω R e, e⟫ + l * ‖e‖ ^ 2 := by
  have k : ∀ i, ev R i ≤ min (ev R i) ω + l := fun i => by
    have := hl (eb R i)
    rw [← ev_form sR, (eb R).orthonormal.1 i, one_pow, mul_one] at this
    rcases le_total (ev R i) ω with a | a
    · rw [min_eq_left a]; linarith
    · rw [min_eq_right a]; exact this
  rw [← spec sR e]
  refine (diag_mono _ k e).trans (le_of_eq ?_)
  rw [cutm, diag_form, diag_form, ← (eb R).sum_sq_inner_right e, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The sum of what the cut removes. -/
noncomputable def rem (ω : ℝ) (R : E →L[ℝ] E) : ℝ := ∑ i, (ev R i - min (ev R i) ω)

theorem rem_nonneg (R : E →L[ℝ] E) : 0 ≤ rem ω R := sum_nonneg fun i _ => sub_nonneg.mpr (min_le_left _ _)

/-- The largest eigenvalue exceeds the cut by at most the sum of what the cut removes. -/
theorem rem_le {R : E →L[ℝ] E} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (x : E) : ⟪R x, x⟫ ≤ (ω + rem ω R) * ‖x‖ ^ 2 := by
  rw [← spec sR x]
  refine diag_le _ (fun i => ?_) x
  have := single_le_sum (f := fun i => ev R i - min (ev R i) ω) (fun i _ => sub_nonneg.mpr (min_le_left _ _)) (mem_univ i)
  have k := min_le_right (ev R i) ω
  unfold rem; linarith

/-- One half of a batch: `R` is an estimate of the covariance of the kick noise of the whole batch and `v` the error of the half
mean. -/
structure Half (μ : Ω → ℝ) (R : Ω → E →L[ℝ] E) (v : Ω → E) (h : ℝ) : Prop where
  p0 : ∀ a, 0 ≤ μ a
  p1 : ∑ a, μ a = 1
  sym : ∀ a x y, ⟪R a x, y⟫ = ⟪x, R a y⟫
  nn : ∀ a x, 0 ≤ ⟪R a x, x⟫
  hv : ∑ a, μ a • v a = 0
  unb : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ = 1 / 2 * ∑ a, μ a * (h * ⟪e, v a⟫) ^ 2

/-- The law of two independent halves. -/
def pp (μ : Ω → ℝ) (b : Ω × Ω) : ℝ := μ b.1 * μ b.2

/-- The error of the mean of the whole batch. -/
noncomputable def nv (v : Ω → E) (b : Ω × Ω) : E := (1 / 2 : ℝ) • (v b.1 + v b.2)

/-- The mean of the cut estimate. -/
noncomputable def Cm (μ : Ω → ℝ) (R : Ω → E →L[ℝ] E) (ω : ℝ) : E →L[ℝ] E := ∑ a, μ a • cutm ω (R a)

theorem Cm_apply (e : E) : Cm μ R ω e = ∑ a, μ a • cutm ω (R a) e := by simp [Cm, sum_apply]

namespace Half

variable (T : Half μ R v h)
include T

theorem pair (ω0 : 0 < ω) : Pair (pp μ) (fun b => cutm ω (R b.1)) (fun b => cutm ω (R b.2)) (Cm μ R ω) ω := by
  have ev0 : ∀ a i, 0 ≤ min (ev (R a) i) ω := fun a i => le_min (ev_nonneg (T.sym a) (T.nn a) i) ω0.le
  have m0 : ∀ e : E, ∑ a, μ a • (cutm ω (R a) e - Cm μ R ω e) = 0 := fun e => by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, T.p1, one_smul]; rw [← Cm_apply, sub_self]
  exact
    { p0 := fun b => mul_nonneg (T.p0 _) (T.p0 _)
      p1 := by
        simp only [pp, Fintype.sum_prod_type, ← mul_sum, T.p1, mul_one]
      m1 := fun e => by
        simp only [pp, Fintype.sum_prod_type, mul_smul, ← smul_sum, ← sum_smul, T.p1, one_smul]
        rw [Cm_apply]
      m2 := fun e => by
        simp only [pp, Fintype.sum_prod_type, mul_smul, ← smul_sum]
        rw [← sum_smul, T.p1, one_smul, Cm_apply]
      s1 := fun b => diag_sym _ _
      s2 := fun b => diag_sym _ _
      n1 := fun b x => by rw [cutm, diag_form]; exact sum_nonneg fun i _ => mul_nonneg (ev0 _ i) (sq_nonneg _)
      n2 := fun b x => by rw [cutm, diag_form]; exact sum_nonneg fun i _ => mul_nonneg (ev0 _ i) (sq_nonneg _)
      l1 := fun b => diag_le _ fun i => min_le_right _ _
      l2 := fun b => diag_le _ fun i => min_le_right _ _
      ω0 := ω0
      un := fun e => by
        have : ∑ b : Ω × Ω, pp μ b * ⟪cutm ω (R b.1) e - Cm μ R ω e, cutm ω (R b.2) e - Cm μ R ω e⟫ =
            ⟪∑ a, μ a • (cutm ω (R a) e - Cm μ R ω e), ∑ a, μ a • (cutm ω (R a) e - Cm μ R ω e)⟫ := by
          rw [Fintype.sum_prod_type, sum_inner]
          refine sum_congr rfl fun a _ => ?_
          rw [inner_sum]
          exact sum_congr rfl fun a' _ => by rw [real_inner_smul_left, real_inner_smul_right, pp]; ring
        rw [this, m0, inner_zero_left] }

theorem noise_mean : ∑ b, pp μ b • nv v b = 0 := by
  have : ∀ b : Ω × Ω, pp μ b • nv v b = (1 / 2 : ℝ) • (μ b.2 • (μ b.1 • v b.1)) + (1 / 2 : ℝ) •
      (μ b.1 • (μ b.2 • v b.2)) := fun b => by
    simp only [pp, nv, smul_smul, smul_add]
    congr 1 <;> (congr 1; ring)
  simp only [this, sum_add_distrib, ← smul_sum, Fintype.sum_prod_type]
  simp only [← smul_sum, T.hv, smul_zero, sum_const_zero, add_zero]
  rw [sum_comm]
  simp only [← smul_sum, T.hv, smul_zero, sum_const_zero]

theorem noise_cov (e : E) : ∑ b, pp μ b * (h * ⟪e, nv v b⟫) ^ 2 = ∑ a, μ a * ⟪R a e, e⟫ := by
  have z : ∑ a, μ a * (h * ⟪e, v a⟫) = 0 := by
    have : ∑ a, μ a * (h * ⟪e, v a⟫) = h * ⟪e, ∑ a, μ a • v a⟫ := by
      rw [inner_sum, mul_sum]; exact sum_congr rfl fun b _ => by rw [real_inner_smul_right]; ring
    rw [this, T.hv, inner_zero_right, mul_zero]
  have k : ∀ a a', pp μ (a, a') * (h * ⟪e, nv v (a, a')⟫) ^ 2 = 1 / 4 * (μ a * (h * ⟪e, v a⟫) ^ 2) * μ a' +
      1 / 4 * μ a * (μ a' * (h * ⟪e, v a'⟫) ^ 2) + 1 / 2 * (μ a * (h * ⟪e, v a⟫)) * (μ a' * (h * ⟪e, v a'⟫)) := fun a a' => by
    simp only [pp, nv, real_inner_smul_right, inner_add_right]; ring
  rw [Fintype.sum_prod_type, T.unb]
  simp only [k, sum_add_distrib, ← mul_sum, T.p1, z, mul_zero, sum_const_zero, add_zero, mul_one]
  rw [← sum_mul, ← mul_sum, T.p1]; ring

/-- The cut can only lower the compensated noise. -/
theorem below (e : E) : ⟪Cm μ R ω e, e⟫ ≤ ∑ a, μ a * ⟪R a e, e⟫ := by
  rw [Cm_apply, sum_inner]
  exact sum_le_sum fun a _ => by rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left (cutm_le_self (T.sym a) e) (T.p0 a)

omit T in
theorem top (p0 : ∀ a, 0 ≤ μ a) (p1 : ∑ a, μ a = 1) (e : E) : ⟪Cm μ R ω e, e⟫ ≤ ω * ‖e‖ ^ 2 := by
  rw [Cm_apply, sum_inner]
  have k : ∀ a, ⟪μ a • cutm ω (R a) e, e⟫ ≤ μ a * (ω * ‖e‖ ^ 2) := fun a => by
    rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left (diag_le _ (fun i => min_le_right _ _) e) (p0 a)
  refine (sum_le_sum fun a _ => k a).trans (le_of_eq ?_)
  rw [← sum_mul, p1, one_mul]

/-- The noise that the cut removes is at most the mean excess of the largest eigenvalue. -/
theorem missed {l : Ω → ℝ} (l0 : ∀ a, 0 ≤ l a) (hl : ∀ a x, ⟪R a x, x⟫ ≤ (ω + l a) * ‖x‖ ^ 2) (e : E) :
    ∑ a, μ a * ⟪R a e, e⟫ ≤ 1 * ⟪Cm μ R ω e, e⟫ + (∑ a, μ a * l a) * ‖e‖ ^ 2 := by
  rw [one_mul, Cm_apply, sum_inner, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [real_inner_smul_left]
  have := mul_le_mul_of_nonneg_left (excess (T.sym a) (l0 a) (hl a) e) (T.p0 a)
  linarith

/-- With second moments of the estimate, the cut removes at most a fixed share. -/
theorem share (ω0 : 0 < ω) {σ : ℝ} (sq : ∀ e, ∑ a, μ a * ‖R a e‖ ^ 2 ≤ σ * ∑ a, μ a * ⟪R a e, e⟫) (σ1 : σ < 4 * ω) (e : E) :
    ∑ a, μ a * ⟪R a e, e⟫ ≤ (1 - σ / (4 * ω))⁻¹ * ⟪Cm μ R ω e, e⟫ + 0 * ‖e‖ ^ 2 := by
  have r : 0 < 1 - σ / (4 * ω) := by rw [sub_pos, div_lt_one (by linarith)]; exact σ1
  have k : ∀ a, μ a * ⟪R a e, e⟫ - μ a * ‖R a e‖ ^ 2 / (4 * ω) ≤ μ a * ⟪cutm ω (R a) e, e⟫ := fun a => by
    have := lost (eb (R a)) ω0 (z := ev (R a)) (x := fun i => min (ev (R a) i) ω) (fun i => le_rfl) e
    rw [spec (T.sym a)] at this
    have := mul_le_mul_of_nonneg_left this (T.p0 a)
    calc _ = μ a * (⟪R a e, e⟫ - ‖R a e‖ ^ 2 / (4 * ω)) := by ring
      _ ≤ _ := this
  have := sum_le_sum fun a (_ : a ∈ univ) => k a
  rw [sum_sub_distrib, ← sum_div] at this
  have k2 : (∑ a, μ a * ‖R a e‖ ^ 2) / (4 * ω) ≤ σ / (4 * ω) * ∑ a, μ a * ⟪R a e, e⟫ := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (sq e) (by linarith)
  have k3 : ⟪Cm μ R ω e, e⟫ = ∑ a, μ a * ⟪cutm ω (R a) e, e⟫ := by
    rw [Cm_apply, sum_inner]; exact sum_congr rfl fun a _ => by rw [real_inner_smul_left]
  rw [zero_mul, add_zero, ← div_eq_inv_mul, le_div_iff₀ r, k3]
  linarith

end Half

variable [MeasurableSpace E] [BorelSpace E] {H : E →L[ℝ] E} {m : E} {c s z g a t L : ℝ}

/-- The law of `(x, v)` after `k` steps with the damping from two halves. -/
noncomputable def chain2 (μ : Ω → ℝ) (R : Ω → E →L[ℝ] E) (v : Ω → E) (ω : ℝ) (H : E →L[ℝ] E) (m : E) (h c s : ℝ)
    (X : Measure (E × E)) (k : ℕ) :
    Measure (E × E) := law (pp μ) (Ks (fun b => cutm ω (R b.1)) fun b => cutm ω (R b.2)) H (nv v) m h c s X k

/-- **The limit for two independent halves with the cut `ω`.** The mean of the cut estimate has eigenvalues at most `z`, and `h²
H` has eigenvalues at most `g`. -/
theorem halves_limit (T : Half μ R v h) (ω0 : 0 < ω) (ω8 : ω ≤ 8) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 →
    0 < ⟪H x, x⟫)
    (h0 : 0 < h) (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) (c0 : 0 ≤ c) (hz : ∀ e, ⟪Cm μ R ω e, e⟫ ≤ z * ‖e‖ ^ 2)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (q0 : 0 < (1 + ω / 8) * z + g) (q4 : (1 + ω / 8) * z + g < 4)
    (lo : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ t * ⟪Cm μ R ω e, e⟫ + L * ‖e‖ ^ 2) (a1 : 1 ≤ a) (t0 : 0 < t) (L0 : 0 ≤ L)
    (ha : t ≤ a * (1 - ω / 8 * Gu ω ((1 + ω / 8) * z + g))) (hL : L * (1 + c) ≤ 4 * (1 - ((1 + ω / 8) * z + g) / 4) ^ 2 *
        (1 - c) * (a - 1)) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, min (1 - ((1 + ω / 8) * z + g) / 4) (1 + ω / 8 * Gl ω)⁻¹ * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤ a * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂chain2 μ R v ω H m h c s X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ := by
  have e4 : ω / 2 / 4 = ω / 8 := by ring
  have := split_limit (m := m) (n := nv v) (ζ := ω / 2) (a := a) (t := t) (L := L) (T.pair ω0) ω8 sH posH h0 cs1 s0 c0
      T.noise_mean (by linarith)
    (T.pair ω0).U_le q0 q4 (fun x => by
      rw [e4]
      have k1 := mul_le_mul_of_nonneg_left (hz x) (by linarith : 0 ≤ 1 + ω / 8)
      have k2 := hH x
      linarith) (fun e => by rw [T.noise_cov]; exact T.below e) (fun e => by rw [T.noise_cov]; exact lo e) a1 t0 L0
          (by rw [e4]; exact ha) hL
  rw [e4] at this
  exact this

/-- The bounds with general numbers. `l a` is the amount by which the largest eigenvalue of a half estimate exceeds the cut. `a₀`
and `k₀` are any numbers that satisfy `e1` and `e2`. The refresh is the one of the algorithm, `c = exp (-γ h)`. -/
theorem half_gen (T : Half μ R v h) (ω0 : 0 < ω) (ω8 : ω ≤ 8) {γ a₀ k₀ : ℝ} (q0 : 0 < (1 + ω / 8) * z + g)
    (q4 : (1 + ω / 8) * z + g < 4)
    (a1 : 1 ≤ a₀) (k0 : 0 ≤ k₀) (e1 : 1 ≤ a₀ * (1 - ω / 8 * Gu ω ((1 + ω / 8) * z + g)))
        (e2 : 1 ≤ 4 * (1 - ((1 + ω / 8) * z + g) / 4) ^ 2 * k₀)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (hz : ∀ e, ⟪Cm μ R ω e, e⟫ ≤ z * ‖e‖ ^ 2)
    {l : Ω → ℝ} (l0 : ∀ a, 0 ≤ l a) (hl : ∀ a x, ⟪R a x, x⟫ ≤ (ω + l a) * ‖x‖ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, min (1 - ((1 + ω / 8) * z + g) / 4) (1 + ω / 8 * Gl ω)⁻¹ * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤
        max a₀ (1 + k₀ * (∑ a, μ a * l a) * ((1 + exp (-γ * h)) / (1 - exp (-γ * h)))) * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂chain2 μ R v ω H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k - Γ (y, 0)| ≤
            C * ρ ^ k * ⟪y, I y⟫ := by
  obtain ⟨r1, r2⟩ := refresh hγ h0
  obtain ⟨c, hc⟩ : ∃ c, c = exp (-γ * h) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact exp_pos _
  have c1 : c < 1 := by rw [hc, exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ a, μ a * l a := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; exact sum_nonneg fun β _ => mul_nonneg (T.p0 β) (l0 β)
  obtain ⟨a, ha⟩ : ∃ a, a = max a₀ (1 + k₀ * L * ((1 + c) / (1 - c))) := ⟨_, rfl⟩
  have a2 : a₀ ≤ a := by rw [ha]; exact le_max_left _ _
  have a3 : k₀ * L * (1 + c) ≤ (1 - c) * (a - 1) := by
    have p : 0 < 1 - c := by linarith
    have : 1 + k₀ * L * ((1 + c) / (1 - c)) ≤ a := by rw [ha]; exact le_max_right _ _
    calc _ = (1 - c) * (k₀ * L * ((1 + c) / (1 - c))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) p.le
  have p1 : 0 < 1 - ω / 8 * Gu ω ((1 + ω / 8) * z + g) := by
    by_contra k
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a₀) (not_lt.mp k)
    linarith
  rw [← hc] at r1 ⊢
  rw [← hL, ← ha]
  refine halves_limit (m := m) (c := c) (a := a) (t := 1) (L := L) (z := z) (g := g) T ω0 ω8
    sH posH h0 r1 r2 c0.le hz hH q0 q4 (fun e => by rw [hL]; exact T.missed l0 hl e) (a1.trans a2) one_pos L0
    (e1.trans (mul_le_mul_of_nonneg_right a2 p1.le)) ?_
  have k1 : 0 ≤ L * (1 + c) := by positivity
  have k2 := mul_le_mul_of_nonneg_right e2 k1
  have k3 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 4 * (1 - ((1 + ω / 8) * z + g) / 4) ^ 2)
  linarith

theorem inv_form {I : E →L[ℝ] E} (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h1 : ∀ x, H (I x) = x) (y : E) : 0 ≤ ⟪y, I y⟫ := by
  by_cases k : I y = 0
  · rw [k, inner_zero_right]
  · have := posH _ k; rw [h1] at this; exact this.le

/-- **The bounds with the cut `3/2`**, when the kick noise has eigenvalues at most `0.4` and `h² H` at most `0.16`. -/
theorem half_num (T : Half μ R v h) {γ : ℝ} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ 0.4 * ‖e‖ ^ 2)
    {l : Ω → ℝ} (l0 : ∀ a, 0 ≤ l a) (hl : ∀ a x, ⟪R a x, x⟫ ≤ (3 / 2 + l a) * ‖x‖ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.841 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤
        max 1.146 (1 + 0.354 * (∑ a, μ a * l a) * ((1 + exp (-γ * h)) / (1 - exp (-γ * h)))) * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂chain2 μ R v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k - Γ (y, 0)| ≤
            C * ρ ^ k * ⟪y, I y⟫ := by
  obtain ⟨I, h1, Γ, h2, h3⟩ := half_gen (m := m) (ω := 3 / 2) (z := 0.4) (g := 0.16) (a₀ := 1.146) (k₀ := 0.354) T (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold Gu; norm_num) (by norm_num) sH posH h0 hγ hH
    (fun e => (T.below e).trans (hz e)) l0 hl
  refine ⟨I, h1, Γ, fun y => ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (inv_form posH h1 y)) (h2 y).1, (h2 y).2⟩, h3⟩
  refine le_min (by norm_num) ?_
  unfold Gl; norm_num

/-- **The damping is stable for every noise.** Without any condition on the size of the noise, the cut alone gives these bounds.
-/
theorem half_free (T : Half μ R v h) {γ : ℝ} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) {l : Ω → ℝ} (l0 : ∀ a, 0 ≤ l a) (hl : ∀ a x, ⟪R a x, x⟫ ≤
        (3 / 2 + l a) * ‖x‖ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.514 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤
        max 1.485 (1 + 0.944 * (∑ a, μ a * l a) * ((1 + exp (-γ * h)) / (1 - exp (-γ * h)))) * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂chain2 μ R v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k - Γ (y, 0)| ≤
            C * ρ ^ k * ⟪y, I y⟫ := by
  obtain ⟨I, h1, Γ, h2, h3⟩ := half_gen (m := m) (ω := 3 / 2) (z := 3 / 2) (g := 0.16) (a₀ := 1.485) (k₀ := 0.944) T (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold Gu; norm_num) (by norm_num) sH posH h0 hγ hH
    (Half.top T.p0 T.p1) l0 hl
  refine ⟨I, h1, Γ, fun y => ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (inv_form posH h1 y)) (h2 y).1, (h2 y).2⟩, h3⟩
  refine le_min (by norm_num) ?_
  unfold Gl; norm_num

/-- **Stability up to `h² λ_max(H) = 1.3`.** Without any condition on the noise the second moments converge to a finite limit. -/
theorem half_stable (T : Half μ R v h) {γ : ℝ} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (hγ : 0 < γ) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 1.3 * ‖x‖ ^ 2) {l : Ω → ℝ} (l0 : ∀ a, 0 ≤ l a)
    (hl : ∀ a x, ⟪R a x, x⟫ ≤ (3 / 2 + l a) * ‖x‖ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.229 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤
        max 27.6 (1 + 4.74 * (∑ a, μ a * l a) * ((1 + exp (-γ * h)) / (1 - exp (-γ * h)))) * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂chain2 μ R v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k - Γ (y, 0)| ≤
            C * ρ ^ k * ⟪y, I y⟫ := by
  obtain ⟨I, h1, Γ, h2, h3⟩ := half_gen (m := m) (ω := 3 / 2) (z := 3 / 2) (g := 1.3) (a₀ := 27.6) (k₀ := 4.74) T (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold Gu; norm_num) (by norm_num) sH posH h0 hγ hH
    (Half.top T.p0 T.p1) l0 hl
  refine ⟨I, h1, Γ, fun y => ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (inv_form posH h1 y)) (h2 y).1, (h2 y).2⟩, h3⟩
  refine le_min (by norm_num) ?_
  unfold Gl; norm_num

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The step `h ≤ 0.4 r^(-1/2)` after ten steps of power iteration satisfies `h² Λ ≤ 1.3` when `α ≥ 10⁻¹⁹`. Here `r` is the
Rayleigh quotient of `lem:power`, `Λ` the largest eigenvalue and `α` the squared component of the start. -/
theorem start_stable {α Λ r h : ℝ} (hα : (10 : ℝ)⁻¹ ^ 19 ≤ α) (hr : 0 < r) (hh : h ^ 2 * r ≤ 0.16)
    (hp : α * Λ ^ 21 ≤ r ^ 21) : h ^ 2 * Λ ≤ 1.3 := by
  by_contra hc
  rw [not_le] at hc
  have h1 : (1.3 : ℝ) ^ 21 ≤ (h ^ 2 * Λ) ^ 21 := pow_le_pow_left₀ (by norm_num) hc.le 21
  have h2 : (h ^ 2 * r) ^ 21 ≤ 0.16 ^ 21 := pow_le_pow_left₀ (by positivity) hh 21
  have h3 : α * (h ^ 2 * Λ) ^ 21 ≤ (h ^ 2 * r) ^ 21 := by
    calc _ = (h ^ 2) ^ 21 * (α * Λ ^ 21) := by ring
      _ ≤ (h ^ 2) ^ 21 * r ^ 21 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have h4 : (10 : ℝ)⁻¹ ^ 19 * 1.3 ^ 21 ≤ α * (h ^ 2 * Λ) ^ 21 := mul_le_mul hα h1 (by norm_num) ((by positivity :
      (0 : ℝ) ≤ 10⁻¹ ^ 19).trans hα)
  have h5 := (h4.trans h3).trans h2
  norm_num at h5

end halves

/-! ### The algorithm with two halves -/

section algorithm

open AlgoTwo BatchVar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J]

/-- The estimate from the scores `g` of one half, for the kick noise of the whole batch. -/
noncomputable def hest (h : ℝ) (g : J → E) : E →L[ℝ] E := (1 / 2 : ℝ) • est h g

/-- The damped velocity from the scores of the two halves. -/
noncomputable def damp2 (h ω : ℝ) (g₁ g₂ : J → E) (v : E) : E :=
  let p := cutm ω (hest h g₁) v
  let r := cutm ω (hest h g₂) v
  v - (1 / 4 : ℝ) • (p + r) - (1 / 32 : ℝ) • (cutm ω (hest h g₁) (p - r) - cutm ω (hest h g₂) (p - r))

/-- **One step of the algorithm** from `(x, v)`: `G₁ y j` and `G₂ y j` are the scores of the two halves at `y`, and `ζ` is the
refresh noise. -/
noncomputable def algo2 (h γ ω : ℝ) (G₁ G₂ : E → J → E) (x v ζ : E) : E × E :=
  let y := x + (h / 2) • v
  let v₁ := damp2 h ω (G₁ y) (G₂ y) v + (h / 2) • (avg (G₁ y) + avg (G₂ y))
  (y + (h / 2) • v₁, exp (-γ * h) • v₁ + √(1 - exp (-2 * γ * h)) • ζ)

variable {ι : Type*} [Fintype ι] [DecidableEq J] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ ω : ℝ}

/-- The estimate from the half `β` as a function of the draws. -/
noncomputable def Rb (ξ : ι → E) (h : ℝ) (β : J → ι) : E →L[ℝ] E := (1 / 2 : ℝ) • Zh ξ h β

/-- **One step of the algorithm on a Gaussian target is a step of the chain** with the damping `Ks` from two halves. -/
theorem algo2_eq (hN : 2 ≤ Fintype.card J) (β : (J → ι) × (J → ι)) (x v ζ : E) :
    algo2 h γ ω (fun y j => -H (y - m) + ξ (β.1 j)) (fun y j => -H (y - m) + ξ (β.2 j)) x v ζ =
      stp H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) (Ks (fun b : (J → ι) × (J → ι) => cutm ω (Rb ξ h b.1))
          (fun b => cutm ω (Rb ξ h b.2)) β)
        (nv (av ξ) β) ((x, v), ζ) := by
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = x + (h / 2) • v := ⟨_, rfl⟩
  have k : damp2 h ω (fun j => -H (y - m) + ξ (β.1 j)) (fun j => -H (y - m) + ξ (β.2 j)) v +
      (h / 2) • (avg (fun j => -H (y - m) + ξ (β.1 j)) + avg (fun j => -H (y - m) + ξ (β.2 j))) =
      Ks (fun b : (J → ι) × (J → ι) => cutm ω (Rb ξ h b.1)) (fun b => cutm ω (Rb ξ h b.2)) β v +
          h • (-H (y - m) + nv (av ξ) β) := by
    have e1 : ∀ u, Ks (fun b : (J → ι) × (J → ι) => cutm ω (Rb ξ h b.1)) (fun b => cutm ω (Rb ξ h b.2)) β u =
        u - (1 / 2 : ℝ) • Xm (cutm ω (Rb ξ h β.1)) (cutm ω (Rb ξ h β.2)) u := fun u => rfl
    rw [e1, Xm_apply]
    simp only [damp2, hest, est_batch hN, avg_batch, Rb, nv]
    module
  simp only [algo2, stp, ← hy, k]

section
variable (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0)
include w0 w1 hξ

omit [FiniteDimensional ℝ E] in
/-- A half of `B / 2` independent draws. -/
theorem half_batch (hN : 2 ≤ Fintype.card J) : Half (pr w) (fun β : J → ι => Rb ξ h β) (av ξ) h where
  p0 := pr_nonneg w0
  p1 := pr_sum w1
  sym := fun β x y => by
    change ⟪(1 / 2 : ℝ) • Zh ξ h β x, y⟫ = ⟪x, (1 / 2 : ℝ) • Zh ξ h β y⟫
    rw [real_inner_smul_left, real_inner_smul_right, Zh_sym]
  nn := fun β x => by
    change 0 ≤ ⟪(1 / 2 : ℝ) • Zh ξ h β x, x⟫
    rw [real_inner_smul_left, ← est_batch hN 0 β]
    exact mul_nonneg (by norm_num) (est_nonneg _ _ _)
  hv := av_mean w1 hξ
  unb := fun e => by
    rw [← cov w1 hξ (by omega) h e, ← mean w1 hξ hN h e, sum_inner, mul_sum]
    refine sum_congr rfl fun β _ => ?_
    change _ * ⟪(1 / 2 : ℝ) • Zh ξ h β e, e⟫ = _
    rw [real_inner_smul_left, real_inner_smul_left]; ring

variable [MeasurableSpace E] [BorelSpace E]

/-- The law of the algorithm with batches of independent draws. -/
noncomputable def law2 (J : Type*) [Fintype J] [DecidableEq J] (w : ι → ℝ) (ξ : ι → E) (ω : ℝ) (H : E →L[ℝ] E) (m : E) (h γ : ℝ)
    (X : Measure (E × E)) (k : ℕ) : Measure (E × E) :=
  chain2 (pr w) (fun β : J → ι => Rb ξ h β) (av ξ) ω H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k

/-- The covariance of the kick noise. -/
theorem half_cov (hN : 2 ≤ Fintype.card J) (e : E) :
    ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ = ⟪(h ^ 2 / (2 * Fintype.card J) : ℝ) • Cv w ξ e, e⟫ := by
  rw [(half_batch (h := h) w0 w1 hξ hN).unb, ← cov w1 hξ (by omega) h e, real_inner_smul_left, real_inner_smul_left]
  have : (Fintype.card J : ℝ) ≠ 0 := by have : 0 < Fintype.card J := by omega
                                        exact_mod_cast this.ne'
  field_simp

/-- **The bounds for the algorithm** with the cut `3/2`, when the kick noise has eigenvalues at most `0.4` and `h² H` at most
`0.16`. `l β` is the amount by which the largest eigenvalue of a half estimate exceeds the cut. -/
theorem algo2_limit (hN : 2 ≤ Fintype.card J) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ⟪(h ^ 2 / (2 * Fintype.card J) : ℝ) • Cv w ξ e, e⟫ ≤ 0.4 * ‖e‖ ^ 2)
    {l : (J → ι) → ℝ} (l0 : ∀ β, 0 ≤ l β) (hl : ∀ β x, ⟪Rb ξ h β x, x⟫ ≤ (3 / 2 + l β) * ‖x‖ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.841 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤
        max 1.146 (1 + 0.354 * (∑ β : J → ι, pr w β * l β) * ((1 + exp (-γ * h)) / (1 - exp (-γ * h)))) * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law2 J w ξ (3 / 2) H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ :=
  half_num (half_batch w0 w1 hξ hN) sH posH h0 hγ hH (fun e => by rw [half_cov w0 w1 hξ hN]; exact hz e) l0 hl

/-- **The algorithm is stable for every noise.** -/
theorem algo2_free (hN : 2 ≤ Fintype.card J) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) {l : (J → ι) → ℝ} (l0 : ∀ β, 0 ≤ l β) (hl : ∀ β x, ⟪Rb ξ h β x, x⟫ ≤
        (3 / 2 + l β) * ‖x‖ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.514 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤
        max 1.485 (1 + 0.944 * (∑ β : J → ι, pr w β * l β) * ((1 + exp (-γ * h)) / (1 - exp (-γ * h)))) * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law2 J w ξ (3 / 2) H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ :=
  half_free (half_batch w0 w1 hξ hN) sH posH h0 hγ hH l0 hl

end

end algorithm

/-! ### Cost of linear averages -/

section cost

open NoiseCost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B]
variable {p : B → ℝ} {H : E →L[ℝ] E} {n : B → E} {m : E} {h q : ℝ}

/-- **Cost of linear averages for a symmetric damping `1 - X_b / 2`.** `r` compares the spread of the damping with the noise. -/
theorem cost_gen {Zb : B → E →L[ℝ] E} {Z : E →L[ℝ] E} {a r : ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (hZ : ∀ e, ∑ b, p b • Zb b e = Z e) (sZ : ∀ b x y, ⟪Zb b x, y⟫ = ⟪x, Zb b y⟫) (Z0 : ∀ e, 0 ≤ ⟪Z e, e⟫)
    (hn : ∑ b, p b • n b = 0) (q0 : 0 < q) (Qq : ∀ x, ⟪Z x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) (q4 : q < 4) (a1 : 1 ≤ a)
        (r0 : 0 ≤ r)
    (up : ∀ e, ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 + a * (chi p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b)
      (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Z) e / (1 - q / 4)) ≤
          a * (2 * ⟪e - (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Z) e, e⟫))
    (sm : ∀ e, chi p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Z) e /
        (1 - q / 4) ≤
      r * ∑ b, p b * (h * ⟪e, n b⟫) ^ 2) :
    ∃ J : E →L[ℝ] E, (∀ x, H (J x) = x) ∧ ∀ X : Measure (E × E), Fin2 m X → (∀ z, ∫ w, lin m z w ∂X = 0) →
      (∀ z, ∫ w, lin m z w ^ 2 ∂X ≤ ⟪z.1, J z.1⟫ + ‖z.2‖ ^ 2) → ∀ w, ∃ C, ∀ k : ℕ,
        k * ∑ b, p b * ⟪J w, n b⟫ ^ 2 - C * (√k + 1) ≤
          ∫ x, ⟪w, x.2⟫ ^ 2 ∂NoiseCost.law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) H n m h
              (X.prod (Measure.dirac 0)) k ∧
        ∫ x, ⟪w, x.2⟫ ^ 2 ∂NoiseCost.law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) H n m h
            (X.prod (Measure.dirac 0)) k ≤
          (1 + a * r) * (k * ∑ b, p b * ⟪J w, n b⟫ ^ 2) + C * (√k + 1) := by
  have N0 : ∀ e, 0 ≤ ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 := fun e => sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)
  obtain ⟨J, V, S⟩ := mk (s := 0) (c := 1) p0 p1 sH posH h0 (by norm_num) hZ sZ Z0 q0 Qq q4
  refine ⟨J, S.HJ, fun X hX hm hs w => ?_⟩
  have r3 : 0 < 1 - q / 4 := by linarith
  have G0 := S.Gs_nonneg
  -- the start
  have i0 : Inv J V m a (X.prod (Measure.dirac (0 : E))) := by
    have := hX.1
    have mm : Measurable fun x : E × E => (x, (0 : E)) := by fun_prop
    have ef : ∀ z w x, fn m z w (x, (0 : E)) = lin m z x := fun z w x => by simp [fn]
    rw [Measure.prod_dirac]
    refine ⟨(Measure.isProbabilityMeasure_map_iff mm.aemeasurable).mpr inferInstance, fun z w => ?_, fun z w => ?_, fun z => ?_⟩
    · rw [memLp_map_measure_iff (fn_meas z w).aestronglyMeasurable mm.aemeasurable]
      exact (hX.2 z).ae_eq (Eventually.of_forall fun x => (ef z w x).symm)
    · rw [integral_map mm.aemeasurable (fn_meas z w).aestronglyMeasurable]; simp only [ef]; exact hm z
    · rw [integral_map mm.aemeasurable ((fn_meas z 0).pow_const 2).aestronglyMeasurable]; simp only [ef]
      have v := S.V_ge z.2
      have : ⟪z.1, J z.1⟫ + ‖z.2‖ ^ 2 ≤ Gs J V z := by unfold Gs; linarith
      have := hs z
      nlinarith [G0 z]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = NoiseCost.law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) H n m h
      (X.prod (Measure.dirac 0)) := ⟨_, rfl⟩
  have μs : ∀ k, μ (k + 1) = NoiseCost.nxt p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) H n m h
      (μ k) := fun k => by
    rw [hμ]; exact Function.iterate_succ_apply' _ _ _
  have iv : ∀ k, Inv J V m a (μ k) := fun k => by
    induction k with
    | zero => rw [hμ]; exact i0
    | succ k ih => rw [μs]; exact inv_step S hn a1 up ih
  -- the martingale
  obtain ⟨z0, hz0⟩ : ∃ z0 : E × E, z0 = ((1 / (2 * h)) • Z (J w), J w - (1 / 4 : ℝ) • Z (J w)) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = J w := ⟨_, rfl⟩
  let M : ℕ → ℝ := fun k => ∫ x, fn m z0 (h • w) x ^ 2 ∂μ k
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 := ⟨_, rfl⟩
  have F0 : 0 ≤ F := by rw [hF]; exact N0 e
  have inc : ∀ k, F ≤ M (k + 1) - M k ∧ M (k + 1) - M k ≤ (1 + a * r) * F := fun k => by
    have I := iv k
    have := I.pr
    let g : B → (E × E) × E → ℝ := fun b x => fn m (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) 0 x + h * ⟪e, n b⟫
    have hg : ∀ b, MemLp (g b) 2 (μ k) := fun b => (shift I _ _ _).1
    have hf := I.sq z0 (h • w)
    have st : ∀ b x, fn m z0 (h • w) (NoiseCost.stp H m h (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) (n b) x) = fn m z0
        (h • w) x + g b x :=
      fun b x => by rw [hz0, mart_step S sZ b w x, ← he]
    have s1 : M (k + 1) = ∑ b, p b * ∫ x, (fn m z0 (h • w) x + g b x) ^ 2 ∂μ k := by
      change ∫ x, fn m z0 (h • w) x ^ 2 ∂μ (k + 1) = _
      rw [μs, (int_nxt (n := n) (m := m) p0 ((fn_meas (m := m) z0 (h • w)).pow_const 2) (X := μ k) fun b => by
        simp only [st]; exact (hf.add (hg b)).integrable_sq).2]
      simp only [st]
    have fg : ∀ b, Integrable (fun x => fn m z0 (h • w) x * g b x) (μ k) := fun b => hf.integrable_mul (hg b)
    have s2 : ∀ b, ∫ x, (fn m z0 (h • w) x + g b x) ^ 2 ∂μ k = M k + ∫ x, g b x ^ 2 ∂μ k + 2 * ∫ x, fn m z0 (h • w) x * g b x ∂μ
        k := fun b => by
      have e : ∀ x, (fn m z0 (h • w) x + g b x) ^ 2 = (fn m z0 (h • w) x ^ 2 + g b x ^ 2) + 2 * (fn m z0 (h • w) x * g b x) :=
          fun x => by ring
      have k1 : Integrable (fun x => fn m z0 (h • w) x ^ 2 + g b x ^ 2) (μ k) := hf.integrable_sq.add (hg b).integrable_sq
      simp only [e]
      rw [integral_add k1 ((fg b).const_mul _), integral_add hf.integrable_sq (hg b).integrable_sq, integral_const_mul]
    have g0 : ∀ x, ∑ b, p b * g b x = 0 := fun x => by
      have a2 : ∑ b, p b * fn m (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) 0 x = 0 := by
        have : ∀ b, p b * fn m (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) 0 x = (-(1 / 2) : ℝ) * ⟪p b • Zb b e - p b • Z e,
            x.1.2⟫ := fun b => by
          simp only [fn, lin, inner_zero_left, zero_add, add_zero, inner_smul_left, inner_sub_left, RCLike.conj_to_real]; ring
        simp only [this]
        rw [← mul_sum, ← sum_inner, sum_sub_distrib, hZ, ← sum_smul, p1, one_smul, sub_self, inner_zero_left, mul_zero]
      simp only [g, mul_add, sum_add_distrib]
      rw [a2, sum_n hn, add_zero]
    have s3 : ∑ b, p b * ∫ x, fn m z0 (h • w) x * g b x ∂μ k = 0 := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun b _ => (fg b).const_mul _]
      have : ∀ x, ∑ b, p b * (fn m z0 (h • w) x * g b x) = 0 := fun x => by
        have : ∑ b, p b * (fn m z0 (h • w) x * g b x) = fn m z0 (h • w) x * ∑ b, p b * g b x := by
          rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
        rw [this, g0, mul_zero]
      simp only [this, integral_zero]
    have s4 : ∀ b, ∫ x, g b x ^ 2 ∂μ k = ∫ x, fn m (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) 0 x ^ 2 ∂μ k +
        (h * ⟪e, n b⟫) ^ 2 := fun b =>
      (shift I _ _ _).2.2
    have s5 : M (k + 1) - M k = ∑ b, p b * ∫ x, fn m (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) 0 x ^ 2 ∂μ k + F := by
      rw [s1, hF]
      simp only [s2, s4, mul_add, sum_add_distrib]
      rw [← sum_mul, p1]
      have : ∑ b, p b * (2 * ∫ x, fn m z0 (h • w) x * g b x ∂μ k) = 2 * ∑ b, p b * ∫ x, fn m z0 (h • w) x * g b x ∂μ k := by
        rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
      rw [this, s3]; ring
    rw [s5]
    constructor
    · have : 0 ≤ ∑ b, p b * ∫ x, fn m (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) 0 x ^ 2 ∂μ k :=
        sum_nonneg fun b _ => mul_nonneg (p0 b) (integral_nonneg fun x => sq_nonneg _)
      linarith
    · have : ∑ b, p b * ∫ x, fn m (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) 0 x ^ 2 ∂μ k ≤
          a * ∑ b, p b * ‖(-(1 / 2) : ℝ) • (Zb b e - Z e)‖ ^ 2 / (1 - q / 4) := by
        rw [mul_sum]
        refine sum_le_sum fun b _ => ?_
        have b1 := I.bd (0, (-(1 / 2) : ℝ) • (Zb b e - Z e))
        have b2 : Gs J V (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) ≤ ‖(-(1 / 2) : ℝ) • (Zb b e - Z e)‖ ^ 2 / (1 - q / 4) := by
          rw [le_div_iff₀ r3, mul_comm, Gs]
          simp only [inner_zero_left, zero_add]; exact S.V_le _
        calc _ ≤ p b * (a * (‖(-(1 / 2) : ℝ) • (Zb b e - Z e)‖ ^ 2 / (1 - q / 4))) :=
              mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_left b2 (by linarith))) (p0 b)
          _ = _ := by ring
      have e2 : ∑ b, p b * ‖(-(1 / 2) : ℝ) • (Zb b e - Z e)‖ ^ 2 / (1 - q / 4) =
          chi p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Z) e /
              (1 - q / 4) := by
        rw [chi, sum_div]
        refine sum_congr rfl fun b _ => ?_
        have : (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) e - (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Z) e =
            (-(1 / 2) : ℝ) • (Zb b e - Z e) := by
          change e - (1 / 2 : ℝ) • Zb b e - (e - (1 / 2 : ℝ) • Z e) = _
          module
        rw [this]
      have k := mul_le_mul_of_nonneg_left (sm e) (by linarith : 0 ≤ a)
      rw [← hF, ← e2] at k
      linarith
  -- the bounds on the martingale
  obtain ⟨c, hc⟩ : ∃ c, c = a * Gs J V z0 := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; exact mul_nonneg (by linarith) (G0 _)
  have M0 : 0 ≤ M 0 ∧ M 0 ≤ c := by
    refine ⟨integral_nonneg fun x => sq_nonneg _, ?_⟩
    have mm : Measurable fun x : E × E => (x, (0 : E)) := by fun_prop
    have ef : ∀ z w x, fn m z w (x, (0 : E)) = lin m z x := fun z w x => by simp [fn]
    have : M 0 = ∫ x, fn m z0 0 x ^ 2 ∂μ 0 := by
      have := hX.1
      change ∫ x, fn m z0 (h • w) x ^ 2 ∂μ 0 = _
      rw [hμ]
      change ∫ x, fn m z0 (h • w) x ^ 2 ∂(X.prod (Measure.dirac 0)) = ∫ x, fn m z0 0 x ^ 2 ∂(X.prod (Measure.dirac 0))
      rw [Measure.prod_dirac, integral_map mm.aemeasurable ((fn_meas _ _).pow_const 2).aestronglyMeasurable,
        integral_map mm.aemeasurable ((fn_meas _ _).pow_const 2).aestronglyMeasurable]
      simp only [ef]
    rw [this, hc]; exact (iv 0).bd z0
  have Mk : ∀ k : ℕ, k * F ≤ M k ∧ M k ≤ (1 + a * r) * (k * F) + c := fun k => by
    induction k with
    | zero => simpa using M0
    | succ k ih => push_cast; constructor <;> linarith [(inc k).1, (inc k).2]
  have FF : F = h ^ 2 * ∑ b, p b * ⟪e, n b⟫ ^ 2 := by
    rw [hF, mul_sum]; exact sum_congr rfl fun b _ => by ring
  have h2 : 0 < h ^ 2 := pow_pos h0 2
  have aZ : 0 ≤ (1 + a * r) * F := mul_nonneg (by positivity) F0
  refine ⟨(4 * c + 2 * (√((1 + a * r) * F) * √c)) / h ^ 2, fun k => ?_⟩
  have I := iv k
  have key : |h ^ 2 * ∫ x, ⟪w, x.2⟫ ^ 2 ∂μ k - M k| ≤ c + 2 * (√(M k) * √c) := by
    have l := l2 (I.sq z0 (h • w)) (I.sq (-z0) 0)
    have e1 : ∀ x, fn m z0 (h • w) x + fn m (-z0) 0 x = h * ⟪w, x.2⟫ := fun x => by
      simp only [fn, lin, Prod.fst_neg, Prod.snd_neg, inner_neg_left, inner_zero_left, inner_smul_left, RCLike.conj_to_real]; ring
    have gn : Gs J V (-z0) = Gs J V z0 := by simp only [Gs, Prod.fst_neg, Prod.snd_neg, map_neg, inner_neg_neg]
    have b := I.bd (-z0)
    rw [gn, ← hc] at b
    simp only [e1, mul_pow, integral_const_mul] at l
    refine l.trans (add_le_add b ?_)
    have := mul_le_mul_of_nonneg_left (sqrt_le_sqrt b) (sqrt_nonneg (M k))
    linarith
  have sM : √(M k) ≤ √((1 + a * r) * F) * √k + √c := by
    rw [← sqrt_mul aZ]
    refine (sqrt_le_sqrt (Mk k).2).trans ?_
    rw [show (1 + a * r) * (k * F) = (1 + a * r) * F * k by ring]
    have y0 : 0 ≤ (1 + a * r) * F * k := by positivity
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_sqrt y0, sq_sqrt c0, mul_nonneg (sqrt_nonneg ((1 + a * r) * F * k)) (sqrt_nonneg c)]
  have cc : √c * √c = c := mul_self_sqrt c0
  have key2 : c + 2 * (√(M k) * √c) + c ≤ (4 * c + 2 * (√((1 + a * r) * F) * √c)) * (√k + 1) := by
    have x1 := mul_le_mul_of_nonneg_right sM (sqrt_nonneg c)
    have x2 : 0 ≤ c * √k := by positivity
    have x3 : 0 ≤ √((1 + a * r) * F) * √c := by positivity
    calc _ ≤ c + 2 * ((√((1 + a * r) * F) * √k + √c) * √c) + c := by linarith
      _ = 2 * c + 2 * (√((1 + a * r) * F) * √c) * √k + 2 * (√c * √c) := by ring
      _ ≤ _ := by rw [cc]; linarith
  rw [← hμ, ← he, abs_le] at *
  obtain ⟨m1, m2⟩ := Mk k
  rw [div_mul_eq_mul_div]
  constructor
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h2]
    rw [FF] at m1
    linarith [key.1]
  · rw [← sub_le_iff_le_add', le_div_iff₀ h2]
    rw [FF] at m2
    linarith [key.2]

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {R : Ω → E →L[ℝ] E} {v : Ω → E} {ω z g a t : ℝ}

/-- **Cost of a linear average with two independent halves**: at most `1 + a (ω/8) (1 + Gu)` times the noise bound. -/
theorem halves_cost (T : Half μ R v h) (ω0 : 0 < ω) (ω8 : ω ≤ 8) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 →
    0 < ⟪H x, x⟫)
    (h0 : 0 < h) (hz : ∀ e, ⟪Cm μ R ω e, e⟫ ≤ z * ‖e‖ ^ 2) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
        (q0 : 0 < (1 + ω / 8) * z + g)
    (q4 : (1 + ω / 8) * z + g < 4) (lo : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ t * ⟪Cm μ R ω e, e⟫) (a1 : 1 ≤ a)
    (ha : t ≤ a * (1 - ω / 8 * Gu ω ((1 + ω / 8) * z + g))) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ X : Measure (E × E), Fin2 m X → (∀ y, ∫ x, lin m y x ∂X = 0) →
      (∀ y, ∫ x, lin m y x ^ 2 ∂X ≤ ⟪y.1, I y.1⟫ + ‖y.2‖ ^ 2) → ∀ y, ∃ C, ∀ k : ℕ,
        k * ∑ b, pp μ b * ⟪I y, nv v b⟫ ^ 2 - C * (√k + 1) ≤
          ∫ x, ⟪y, x.2⟫ ^ 2 ∂NoiseCost.law (pp μ) (Ks (fun b => cutm ω (R b.1)) fun b => cutm ω (R b.2)) H (nv v) m h
              (X.prod (Measure.dirac 0)) k ∧
        ∫ x, ⟪y, x.2⟫ ^ 2 ∂NoiseCost.law (pp μ) (Ks (fun b => cutm ω (R b.1)) fun b => cutm ω (R b.2)) H (nv v) m h
            (X.prod (Measure.dirac 0)) k ≤
          (1 + a * (ω / 8 * (Gu ω ((1 + ω / 8) * z + g) + 1))) * (k * ∑ b, pp μ b * ⟪I y, nv v b⟫ ^ 2) + C * (√k + 1) := by
  have S := T.pair ω0
  have C0 := S.A_nonneg
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + ω / 8) * z + g := ⟨_, rfl⟩
  rw [← hq] at q0 q4 ha ⊢
  have r : 0 < 1 - q / 4 := by linarith
  have e4 : ω / 2 / 4 = ω / 8 := by ring
  have bal := balance S ω8 q4 q0 (by linarith : 0 ≤ ω / 2) S.U_le
  rw [e4] at bal
  have gu : 0 < Gu ω q + 1 := by unfold Gu; rw [sub_add_cancel]; positivity
  refine cost_gen (m := m) (n := nv v) (Zb := fun b : Ω × Ω => Xm (cutm ω (R b.1)) (cutm ω (R b.2)))
    (Z := XM (pp μ) (fun b => cutm ω (R b.1)) fun b => cutm ω (R b.2)) (q := q) S.p0 S.p1 sH posH h0
        (fun e => (XM_apply e).symm) S.sym
    (fun e => by rw [form S]; linarith [C0 e, S.U_nonneg e]) T.noise_mean q0 (fun x => by
      rw [form S]
      have k0 := S.U_le x
      have k1 := mul_le_mul_of_nonneg_left (hz x) (by linarith : 0 ≤ 1 + ω / 8)
      have k2 := hH x
      rw [hq]; linarith) q4 a1 (by positivity) (fun e => ?_) fun e => ?_
  · have k1 := mul_le_mul_of_nonneg_left (bal e).1 (by linarith : 0 ≤ a)
    have k2 := mul_le_mul_of_nonneg_right ha (C0 e)
    have k3 := lo e
    rw [T.noise_cov]
    unfold Ks at k1
    linarith
  · have k1 := (S.error ω8 e).2
    rw [← chi_eq] at k1
    have k2 := mul_le_mul_of_nonneg_left (S.U_le e) (sq_nonneg (1 + ω / 8))
    have k3 := mul_le_mul_of_nonneg_left (T.below (ω := ω) e) (by positivity : 0 ≤ (1 + ω / 8) ^ 2 * (ω / 8))
    rw [T.noise_cov, div_le_iff₀ r]
    have k4 : ω / 8 * (Gu ω q + 1) * (∑ a, μ a * ⟪R a e, e⟫) * (1 - q / 4) = (1 + ω / 8) ^ 2 * (ω / 8) * ∑ a,
        μ a * ⟪R a e, e⟫ := by
      unfold Gu; field_simp; ring
    rw [k4]
    unfold Ks at k1
    linarith

/-- **Cost of a linear average with the cut `3/2`** and the step rule: at most `1 + 0.361 t` times the noise bound. -/
theorem half_cost (T : Half μ R v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ 0.4 * ‖e‖ ^ 2) (t1 : 1 ≤ t)
    (lo : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ t * ⟪Cm μ R (3 / 2) e, e⟫) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ X : Measure (E × E), Fin2 m X → (∀ y, ∫ x, lin m y x ∂X = 0) →
      (∀ y, ∫ x, lin m y x ^ 2 ∂X ≤ ⟪y.1, I y.1⟫ + ‖y.2‖ ^ 2) → ∀ y, ∃ C, ∀ k : ℕ,
        k * ∑ b, pp μ b * ⟪I y, nv v b⟫ ^ 2 - C * (√k + 1) ≤ ∫ x, ⟪y, x.2⟫ ^ 2 ∂NoiseCost.law (pp μ)
          (Ks (fun b => cutm (3 / 2) (R b.1)) fun b => cutm (3 / 2) (R b.2)) H (nv v) m h (X.prod (Measure.dirac 0)) k ∧
        ∫ x, ⟪y, x.2⟫ ^ 2 ∂NoiseCost.law (pp μ)
          (Ks (fun b => cutm (3 / 2) (R b.1)) fun b => cutm (3 / 2) (R b.2)) H (nv v) m h (X.prod (Measure.dirac 0)) k ≤
          (1 + 0.361 * t) * (k * ∑ b, pp μ b * ⟪I y, nv v b⟫ ^ 2) + C * (√k + 1) := by
  obtain ⟨I, h1, h2⟩ := halves_cost (m := m) (a := 1.146 * t) (t := t) (z := 0.4) (g := 0.16) T (by norm_num)
      (by norm_num) sH posH h0
    (fun e => (T.below e).trans (hz e)) hH (by norm_num) (by norm_num) lo (by linarith) (by
      have : (1 : ℝ) ≤ 1.146 * (1 - 3 / 2 / 8 * Gu (3 / 2) ((1 + 3 / 2 / 8) * 0.4 + 0.16)) := by unfold Gu; norm_num
      calc t = 1 * t := (one_mul t).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
        _ = _ := by ring)
  refine ⟨I, h1, fun X hX hm hs y => ?_⟩
  obtain ⟨C, hC⟩ := h2 X hX hm hs y
  refine ⟨C, fun k => ⟨(hC k).1, (hC k).2.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ ?_) le_rfl)⟩⟩
  · have : (3 : ℝ) / 2 / 8 * (Gu (3 / 2) ((1 + 3 / 2 / 8) * 0.4 + 0.16) + 1) ≤ 0.3145 := by unfold Gu; norm_num
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1.146 * t)
    linarith
  · exact mul_nonneg (Nat.cast_nonneg k) (sum_nonneg fun b _ => mul_nonneg (mul_nonneg (T.p0 _) (T.p0 _)) (sq_nonneg _))

end cost

/-! ### Cost for the algorithm -/

section costalg

open AlgoTwo BatchVar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E}
    {h t κ z : ℝ}

/-- **Cost of a linear average for the algorithm without refresh**: at most `1 + 0.361 t` times the noise bound. -/
theorem algo2_cost (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ⟪(h ^ 2 / (2 * Fintype.card J) : ℝ) • Cv w ξ e, e⟫ ≤ 0.4 * ‖e‖ ^ 2)
        (t1 : 1 ≤ t)
    (lo : ∀ e, ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ ≤ t * ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ X : Measure (E × E), Fin2 m X → (∀ y, ∫ x, lin m y x ∂X = 0) →
      (∀ y, ∫ x, lin m y x ^ 2 ∂X ≤ ⟪y.1, I y.1⟫ + ‖y.2‖ ^ 2) → ∀ y, ∃ C, ∀ k : ℕ,
        k * ∑ b : (J → ι) × (J → ι), pp (pr w) b * ⟪I y, nv (av ξ) b⟫ ^ 2 - C * (√k + 1) ≤ ∫ x,
            ⟪y, x.2⟫ ^ 2 ∂NoiseCost.law (pp (pr w))
          (Ks (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) fun b => cutm (3 / 2) (Rb ξ h b.2)) H (nv (av ξ)) m h
              (X.prod (Measure.dirac 0)) k ∧
        ∫ x, ⟪y, x.2⟫ ^ 2 ∂NoiseCost.law (pp (pr w))
          (Ks (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) fun b => cutm (3 / 2) (Rb ξ h b.2)) H (nv (av ξ)) m h
              (X.prod (Measure.dirac 0)) k ≤
          (1 + 0.361 * t) * (k * ∑ b : (J → ι) × (J → ι), pp (pr w) b * ⟪I y, nv (av ξ) b⟫ ^ 2) + C * (√k + 1) :=
  half_cost (half_batch w0 w1 hξ hN) sH posH h0 hH (fun e => by rw [half_cov w0 w1 hξ hN]; exact hz e) t1 lo

/-- **The step rule bounds the share of the noise that the cut `ω` removes.** The largest eigenvalue of a half estimate averages
at most `z`, and `κ` bounds the fourth moments. -/
theorem half_share (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) {ω : ℝ}
    (ω0 : 0 < ω)
    (κ0 : 0 ≤ κ) (z0 : 0 < z) (l : (J → ι) → ℝ) (l0 : ∀ β, 0 ≤ l β) (hl : ∀ β x, ⟪Rb ξ h β x, x⟫ ≤ l β * ‖x‖ ^ 2)
    (hz : ∑ β : J → ι, pr w β * l β ≤ z) (hκ : ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫)
    (hs : z + StepRule.zeta J κ z < 4 * ω) (e : E) :
    ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ ≤ (1 - (z + StepRule.zeta J κ z) / (4 * ω))⁻¹ *
        ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) ω e, e⟫ +
      0 * ‖e‖ ^ 2 := by
  have T := half_batch (h := h) w0 w1 hξ hN
  have re : ∀ (β : J → ι) x, Zh ξ h β x = (2 : ℝ) • Rb ξ h β x := fun β x => by
    change _ = (2 : ℝ) • ((1 / 2 : ℝ) • Zh ξ h β x); rw [smul_smul]; norm_num
  obtain ⟨r1, r2⟩ := rule (J := J) (h := h) (z := 2 * z) w0 w1 hξ hN κ0 (by linarith) (fun β => 2 * l β)
      (fun β => by linarith [l0 β])
    (fun β x => by rw [re, real_inner_smul_left]; linarith [hl β x]) (by
      have : ∑ β : J → ι, pr w β * (2 * l β) = 2 * ∑ β : J → ι, pr w β * l β := by
        rw [mul_sum]; exact sum_congr rfl fun β _ => by ring
      rw [this]; linarith) hκ
  have Z0 : ∀ e, 0 ≤ ⟪((h ^ 2 / Fintype.card J : ℝ) • Cv w ξ) e, e⟫ := fun e => by
    change 0 ≤ ⟪(h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e, e⟫
    rw [cov w1 hξ (by omega)]; exact sum_nonneg fun b _ => mul_nonneg (pr_nonneg w0 b) (sq_nonneg _)
  have sq := StepRule.mean_sq (K := fun β : J → ι => Zh ξ h β) (Z := (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ)
      (pr_nonneg w0) (pr_sum w1)
    (mean w1 hξ hN h) (Zh_sym h) Z0 (by linarith : 0 < 2 * z) r1 r2
  refine T.share ω0 (σ := z + StepRule.zeta J κ z) (fun e => ?_) hs e
  have k1 := sq e
  have k2 : ∑ β : J → ι, pr w β * ‖Zh ξ h β e‖ ^ 2 = 4 * ∑ β : J → ι, pr w β * ‖Rb ξ h β e‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [re, norm_smul, mul_pow]; norm_num; ring
  have k3 : ⟪((h ^ 2 / Fintype.card J : ℝ) • Cv w ξ) e, e⟫ = 2 * ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ := by
    change ⟪(h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e, e⟫ = _
    rw [T.unb, ← cov w1 hξ (by omega) h e]; ring
  rw [k2, k3] at k1
  have k4 : (κ * (1 - 1 / (Fintype.card J : ℝ)) + 1 / (Fintype.card J - 1)) * (2 * z) = 2 * StepRule.zeta J κ z :=
      by unfold StepRule.zeta; ring
  rw [k4] at k1
  linarith

end costalg

/-! ### The condition of the bias theorem -/

section bias

open AlgoTwo BatchVar MinibatchTheorem MinibatchInstances
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A smooth function that is bounded together with all its derivatives. -/
def BD (f : E → F) : Prop := ContDiff ℝ ∞ f ∧ ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C

namespace BD

theorem const (c : F) : BD fun _ : E => c := by
  refine ⟨contDiff_const, fun k => ⟨‖c‖, fun x => ?_⟩⟩
  rcases k with _ | k
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_succ_const]; simp

theorem clm {f : E → F} (hf : BD f) (L : F →L[ℝ] G) : BD fun x => L (f x) := by
  refine ⟨L.contDiff.comp hf.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  refine ⟨‖L‖ * C, fun x => (L.norm_iteratedFDeriv_comp_left hf.1.contDiffAt (by exact_mod_cast le_top)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

theorem smul {f : E → F} (hf : BD f) (c : ℝ) : BD fun x => c • f x := hf.clm (c • ContinuousLinearMap.id ℝ F)

theorem sum {α : Type*} {s : Finset α} {f : α → E → F} (hf : ∀ i ∈ s, BD (f i)) : BD fun x => ∑ i ∈ s, f i x := by
  classical
  refine ⟨ContDiff.sum fun i hi => (hf i hi).1, fun k => ?_⟩
  choose! C hC using fun i (hi : i ∈ s) => (hf i hi).2 k
  refine ⟨∑ i ∈ s, C i, fun x => ?_⟩
  rw [iteratedFDeriv_sum fun i hi => (hf i hi).1.of_le (by exact_mod_cast le_top), Finset.sum_apply]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => hC i hi x)

theorem bil {f : E → F} {g : E → F'} (hf : BD f) (hg : BD g) (Q : F →L[ℝ] F' →L[ℝ] G) : BD fun x => Q (f x) (g x) := by
  refine ⟨(Q.contDiff.comp hf.1).clm_apply hg.1, fun k => ?_⟩
  choose C hC using hf.2
  choose D hD using hg.2
  refine ⟨‖Q‖ * ∑ i ∈ range (k + 1), (k.choose i : ℝ) * C i * D (k - i), fun x => ?_⟩
  refine (Q.norm_iteratedFDeriv_le_of_bilinear hf.1 hg.1 x (by exact_mod_cast le_top)).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
  have c0 := (norm_nonneg _).trans (hC i x)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hC i x) (by positivity)) (hD _ x) (norm_nonneg _) (by positivity)

theorem add {f g : E → F} (hf : BD f) (hg : BD g) : BD fun x => f x + g x := by
  have := BD.sum (s := univ) (f := fun i : Fin 2 => if i = 0 then f else g) fun i _ => by
    change BD (if i = 0 then f else g)
    split_ifs
    · exact hf
    · exact hg
  simpa [Fin.sum_univ_two] using this

theorem sub {f g : E → F} (hf : BD f) (hg : BD g) : BD fun x => f x - g x := by
  have := hf.add (hg.smul (-1))
  simpa [sub_eq_add_neg] using this

theorem bound {f : E → F} (hf : BD f) : ∃ C, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.2 0
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun x => ?_⟩
  have := hC x; rwa [norm_iteratedFDeriv_zero] at this

theorem lip {f : E → F} (hf : BD f) : ∃ C, 0 ≤ C ∧ ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := hf.2 1
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun x y => ?_⟩
  refine (convex_univ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => (hf.1.differentiable (by simp)).differentiableAt) (fun z _ => ?_) (Set.mem_univ y) (Set.mem_univ x)
  have := hC z
  rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this

end BD

/-- A bound that holds for each of finitely many functions. -/
theorem unif {α : Type*} [Fintype α] {P : α → ℝ → Prop} (mono : ∀ a c c', c ≤ c' → P a c → P a c') (h : ∀ a, ∃ c, 0 ≤ c ∧ P a c) :
    ∃ c, 0 ≤ c ∧ ∀ a, P a c := by
  choose c c0 hc using h
  exact ⟨∑ a, c a, sum_nonneg fun a _ => c0 a, fun a => mono a _ _ (single_le_sum (fun i _ => c0 i) (mem_univ a)) (hc a)⟩

end bias

/-! ### The bias theorem with a Lipschitz damping -/

section repair

open StepLyap ChainLyap ChainStep StepSplitting SplitStep KineticRefresh StepExpansion StepBias ChainDecay ChainBounds
  ChainPoisson ChainGenerator Schedules StationaryLaw TargetLaw BiasFormula MinibatchBias DerivNorm MinibatchTheorem
      MinibatchInstances
open Measure
open scoped ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {β : Type*} [Fintype β] [MeasurableSpace β] {Γ : Set E} {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β}
  {Kh : ℝ → β → E → E →L[ℝ] E} {M : ℕ → ℝ} {h₀ R γ : ℝ}

/-- In `MinibatchTheorem.Batch` the Lipschitz condition is also asked for negative steps, and this forces `R = 0`. -/
theorem batch_R [Nontrivial E] [Nonempty β] (B : Batch Γ n Sh ν Kh M h₀ R) : R = 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨b⟩ := ‹Nonempty β›
  have a := (norm_nonneg _).trans (B.lipK (-1) b x 0)
  have c : 0 < ‖x - 0‖ := by rw [sub_zero]; exact norm_pos_iff.mpr hx
  have := B.R0
  nlinarith

/-- So the estimate `Sh` cannot depend on the state there. -/
theorem batch_const [Nontrivial E] [Nonempty β] (B : Batch Γ n Sh ν Kh M h₀ R) (b : β) (x y : E) : Sh b x = Sh b y := by
  have r := batch_R B
  have a := fun x => B.damp h₀ B.h0 le_rfl b x
  have l := B.lipK h₀ b x y
  simp only [r, zero_mul, norm_le_zero_iff, sub_eq_zero] at a l
  rw [a x, a y, sub_right_inj] at l
  have h2 : h₀ ^ 2 / 2 ≠ 0 := by have := B.h0; positivity
  exact smul_right_injective _ h2 l

/-- **The conditions on the batch**, as in the paper. The conditions on the damping concern the steps `0 < h ≤ h₀`. -/
structure BatchP (Γ : Set E) (n : β → E → E) (Sh : β → E → E →L[ℝ] E) (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (M : ℕ → ℝ)
    (h₀ R : ℝ) : Prop where
  h0 : 0 < h₀
  R0 : 0 ≤ R
  sn : ∀ b, ContDiff ℝ ∞ (n b)
  sS : ∀ b, ContDiff ℝ ∞ (Sh b)
  dn : ∀ b k x, ‖iteratedFDeriv ℝ k (n b) x‖ ≤ M k
  dS : ∀ b k x, ‖iteratedFDeriv ℝ k (Sh b) x‖ ≤ M k
  pn : ∀ b, ∀ g ∈ Γ, ∀ x, n b (x + g) = n b x
  pS : ∀ b, ∀ g ∈ Γ, ∀ x, Sh b (x + g) = Sh b x
  pK : ∀ h, 0 < h → h ≤ h₀ → ∀ b, ∀ g ∈ Γ, ∀ x, Kh h b (x + g) = Kh h b x
  mean : ∀ x, ∑ b, ν.real {b} • n b x = 0
  cov : ∀ x w, ∑ b, ν.real {b} • Sh b x w = ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x
  damp : ∀ h, 0 < h → h ≤ h₀ → ∀ b x, ‖Kh h b x - (1 - (h ^ 2 / 2) • Sh b x)‖ ≤ R * h ^ 4
  lipK : ∀ h, 0 < h → h ≤ h₀ → ∀ b x y, ‖Kh h b x - Kh h b y‖ ≤ R * h * ‖x - y‖

open Classical in
/-- The damping at small steps, and `1` at all others. -/
noncomputable def small (h₀ : ℝ) (Kh : ℝ → β → E → E →L[ℝ] E) (h : ℝ) (b : β) (x : E) : E →L[ℝ] E := if 0 < h ∧
    h ≤ h₀ then Kh h b x else 1

omit [Fintype β] [MeasurableSpace β] in
theorem small_eq {h : ℝ} (h0 : 0 < h) (h1 : h ≤ h₀) : small h₀ Kh h = Kh h := by
  funext b x; simp only [small, if_pos (And.intro h0 h1)]

theorem small_pK (B : BatchP Γ n Sh ν Kh M h₀ R) (h : ℝ) (b : β) : ∀ g ∈ Γ, ∀ x, small h₀ Kh h b (x + g) = small h₀ Kh h b x :=
    fun g hg x => by
  by_cases k : 0 < h ∧ h ≤ h₀
  · rw [small_eq k.1 k.2]; exact B.pK h k.1 k.2 b g hg x
  · simp only [small, if_neg k]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass β] {r : E → E}
  {m : Measure E} {U : E → ℝ} {s g : E → E} {W : E → ℝ} {S : ℕ → ℝ} {a κ K L C : ℝ} [IsProbabilityMeasure ν]

omit [MeasurableSingletonClass β] in
theorem noiseP (T : Space Γ r m U s g W S γ a κ K L C) (B : BatchP Γ n Sh ν Kh M h₀ R) :
    ∃ R' l, Noise (Vq a W) Γ s n Sh ν (small h₀ Kh) (min h₀ 1) R' ∧ Lip s n (small h₀ Kh) (min h₀ 1) R' l ∧
      ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖ := by
  have V0 := Vq_nonneg T.conf
  have C0 := T.conf.C0
  have R0 := B.R0
  have S1 : 0 ≤ S 1 := (norm_nonneg _).trans (T.force.bound 1 le_rfl 0)
  have b1 : ∀ b x, ‖n b x‖ ≤ |M 0| := fun b x => by
    have := B.dn b 0 x; rw [norm_iteratedFDeriv_zero] at this; exact this.trans (le_abs_self _)
  have b2 : ∀ b x, ‖Sh b x‖ ≤ |M 0| := fun b x => by
    have := B.dS b 0 x; rw [norm_iteratedFDeriv_zero] at this; exact this.trans (le_abs_self _)
  have M0 := abs_nonneg (M 0)
  have M1 := abs_nonneg (M 1)
  have cn : ∀ {G : Type _} [NormedAddCommGroup G] {f : E → G}, (∀ x, ‖f x‖ ≤ |M 0|) →
      Slow (Vq a W) fun z : E × E => ‖f z.1‖ := fun {G _ f} hf =>
    (Slow.const V0 |M 0|).mono fun z => by rw [abs_norm, abs_abs]; exact hf _
  refine ⟨C + R + |M 0|, S 1 + |M 1|, ⟨by positivity, scs T, fun b => ?_, fun b => ?_, T.ps, B.pn, B.pS, fun z => ?_,
    fun b x => ?_, fun b x => ?_, B.mean, B.cov, fun h h0 h1 b x => ?_, fun h b => ?_⟩, ⟨by positivity, fun b x y => ?_,
    fun h h0 h1 b x y => ?_⟩, fun x y => ?_⟩
  · exact SC_pos V0 (B.sn b) (cn (b1 b)) fun i _ => B.dn b i
  · exact SC_pos V0 (B.sS b) (cn (b2 b)) fun i _ => B.dS b i
  · refine (T.conf.bs z).trans ?_
    have := V0 z
    gcongr; linarith
  · linarith [b1 b x]
  · linarith [b2 b x]
  · rw [small_eq h0 (h1.trans (min_le_left _ _))]
    refine (B.damp h h0 (h1.trans (min_le_left _ _)) b x).trans ?_
    gcongr; linarith
  · by_cases k : 0 < h ∧ h ≤ h₀
    · rw [small_eq k.1 k.2]
      have : LipschitzWith (Real.toNNReal (R * h)) (Kh h b) := LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg R0 k.1.le)]
        exact B.lipK h k.1 k.2 b x y
      exact this.continuous
    · have : small h₀ Kh h b = fun _ => 1 := by funext x; simp only [small, if_neg k]
      rw [this]; exact continuous_const
  · have e : (s x + n b x) - (s y + n b y) = (s x - s y) + (n b x - n b y) := by abel
    rw [e, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (lip_of T.force.smooth (T.force.bound 1 le_rfl) x y) ?_)
    exact lip_of (B.sn b) (fun x => (B.dn b 1 x).trans (le_abs_self _)) x y
  · rw [small_eq h0 (h1.trans (min_le_left _ _))]
    refine (B.lipK h h0 (h1.trans (min_le_left _ _)) b x y).trans ?_
    gcongr; linarith
  · refine (lip_of T.force.smooth (T.force.bound 1 le_rfl) x y).trans ?_
    gcongr; linarith


/-- The bias of the chain with the damping `small h₀ Kh`. -/
theorem minibatchS (T : Space Γ r m U s g W S γ a κ K L C) (B : BatchP Γ n Sh ν Kh M h₀ R) :
    ∃ h₁, 0 < h₁ ∧
      (∀ h, 0 < h → h ≤ h₁ → (∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Stat Γ (Pk s n ν (small h₀ Kh) γ h) μ) ∧
        ∀ μ μ' : Measure (E × E), IsProbabilityMeasure μ → IsProbabilityMeasure μ' → Stat Γ (Pk s n ν (small h₀ Kh) γ h) μ →
          Stat Γ (Pk s n ν (small h₀ Kh) γ h) μ' → ∀ f : E × E → ℝ≥0∞, Measurable f → InvE Γ f →
            ∫⁻ z, f z ∂μ = ∫⁻ z, f z ∂μ') ∧
      ∀ f : E → ℝ, Test (Vq a W) Γ (fun z : E × E => f z.1) → ∃ φ, Test (Vq a W) Γ φ ∧
        (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂m.tilted fun x => -U x) ∧
        ∃ D, 0 ≤ D ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
          Stat Γ (Pk s n ν (small h₀ Kh) γ h) μ → Integrable (fun z => f z.1) μ ∧
          |∫ z, f z.1 ∂μ - (∫ x, f x ∂(m.tilted fun x => -U x) +
            h ^ 2 * (-∫ z, T0 s γ φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E) -
              ∫ z, noiseTerm s n Sh ν φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E)))| ≤ D * h ^ 3 := by
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨R', l, N, Li, hl⟩ := noiseP T B
  have hh : 0 < min h₀ 1 := lt_min B.h0 one_pos
  obtain ⟨h₁, θ, A, h10, h11, θ0, A0, F⟩ := law T.conf N hh (min_le_right _ _) Li hl (small_pK B) T.pV T.recur T.red
  obtain ⟨θ', θ'0, iV⟩ := T.iV
  have P : Prd (Vq a W) Γ s (m.tilted fun x => -U x) :=
    prd (quad_of_sys Y) T.base T.smooth T.grad T.pU T.iU (scs T) θ'0 iV
  have pp := P.prob
  have mV := (Vq_cont T.conf).measurable
  refine ⟨h₁, h10, fun h h0 h1 => ⟨(F h h0 h1).1, (F h h0 h1).2.1⟩, fun f hf => ?_⟩
  obtain ⟨φ, t, e, D, D0, hD⟩ := minibatch_bias Y P N (min_le_right _ _) θ0 A0 hf
  have mf : Measurable f := by
    have := hf.1.1.continuous.measurable.comp (measurable_prodMk_right (y := (0 : E)))
    exact this
  have ef : ∫ z : E × E, f z.1 ∂(m.tilted fun x => -U x).prod (stdGaussian E) = ∫ x, f x ∂m.tilted fun x => -U x := by
    rw [integral_fun_fst (μ := m.tilted fun x => -U x) (ν := stdGaussian E) f]; simp
  rw [ef] at e hD
  refine ⟨φ, t, e, D, D0, fun h h0 h1 μ hμ sμ => ?_⟩
  obtain ⟨bμ, μ', hμ', sμ', bμ', eq⟩ := (F h h0 h1).2.2 μ hμ sμ
  have i1 : Integrable (fun z : E × E => f z.1) μ := slow_int (mf.comp measurable_fst) mV hf.1.slow' θ0
    ENNReal.ofReal_ne_top bμ
  have i2 : Integrable (fun z : E × E => f z.1) μ' := slow_int (mf.comp measurable_fst) mV hf.1.slow' θ0
    ENNReal.ofReal_ne_top bμ'
  have pf : ∀ g ∈ Γ, ∀ x, f (x + g) = f x := fun g hg x => by simpa using hf.2 g hg (x, 0)
  have : ∫ z, f z.1 ∂μ = ∫ z, f z.1 ∂μ' := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part i1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part i2]
    rw [eq (fun x => ENNReal.ofReal (f x)) (by fun_prop) fun g hg x => by simp only [pf g hg x],
      eq (fun x => ENNReal.ofReal (-f x)) (by fun_prop) fun g hg x => by simp only [pf g hg x]]
  refine ⟨i1, ?_⟩
  rw [this]
  exact hD h h0 (h1.trans h11) μ' hμ' sμ' bμ'

omit [IsProbabilityMeasure ν] in
/-- The bias statement concerns small steps only. -/
theorem bias_small {N : E × E → ℝ} {pr : Measure E} (h0 : 0 < h₀) (F : Bias N Γ pr s n Sh ν (small h₀ Kh) γ) : Bias N Γ pr s n Sh
    ν Kh γ := by
  obtain ⟨h₁, h10, F1, F2⟩ := F
  have e : ∀ h, 0 < h → h ≤ min h₁ h₀ → Pk s n ν (small h₀ Kh) γ h = Pk s n ν Kh γ h := fun h k1 k2 => by
    have : kF s n (small h₀ Kh) h = kF s n Kh h := by unfold kF; rw [small_eq k1 (k2.trans (min_le_right _ _))]
    unfold Pk kK; rw [this]
  refine ⟨min h₁ h₀, lt_min h10 h0, fun h k1 k2 => ?_, fun f hf => ?_⟩
  · have := F1 h k1 (k2.trans (min_le_left _ _))
    rwa [e h k1 k2] at this
  · obtain ⟨φ, t, q, D, D0, hD⟩ := F2 f hf
    refine ⟨φ, t, q, D, D0, fun h k1 k2 => ?_⟩
    have := hD h k1 (k2.trans (min_le_left _ _))
    rwa [e h k1 k2] at this

theorem good_bias {N : E × E → ℝ} (G : Good N Γ r m U s γ) (B : BatchP Γ n Sh ν Kh M h₀ R) :
    Bias N Γ (m.tilted fun x => -U x) s n Sh ν Kh γ := by
  obtain ⟨g, W, S, a, κ, K, L, C, c, T, hc, h1, h2⟩ := G
  refine bias_small B.h0 ?_
  obtain ⟨h₁, h10, e, F⟩ := minibatchS T B
  refine ⟨h₁, h10, e, fun f hf => ?_⟩
  obtain ⟨φ, t, q⟩ := F f (test_swap hc h2 hf)
  exact ⟨φ, test_swap hc h1 t, q⟩

/-- **The mini-batch bias on the whole space**, for a damping that depends on the state. -/
theorem minibatch_space (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    (hs : Force s S) {α ζ : ℝ} (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (B : BatchP ({0} : Set E) n Sh ν Kh M h₀ R) :
    Bias (fun z : E × E => ‖z‖ ^ 2) {0} (volume.tilted fun x => -U x) s n Sh ν Kh γ := by
  obtain ⟨c, G⟩ := good_space hγ hU gr hs α0 inw
  have := good_bias G B
  rwa [tilt_const] at this

/-- **The mini-batch bias on a torus**, for a damping that depends on the state. -/
theorem minibatch_torus {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (hs : ContDiff ℝ ∞ s)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (pU : ∀ g ∈ lat b, ∀ x, U (x + g) = U x) (B : BatchP (lat b) n Sh ν Kh M h₀ R) :
    Bias (fun z : E × E => ‖z.2‖ ^ 2) (lat b) ((volume.restrict (ZSpan.fundamentalDomain b)).tilted fun x => -U x) s n
        Sh ν Kh γ :=
  good_bias (good_torus b hγ hU hs gr pU) B

end repair

/-! ### The algorithm satisfies the conditions of the bias theorem -/

section algobias

open AlgoTwo BatchVar MinibatchTheorem MinibatchInstances ChainStep StepExpansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {κ : ℝ}

/-- The cut does nothing if no eigenvalue exceeds it. -/
theorem cutm_eq {R : E →L[ℝ] E} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (hR : ∀ x, ⟪R x, x⟫ ≤ κ * ‖x‖ ^ 2) : cutm κ R = R := by
  have k : (fun i => min (ev R i) κ) = ev R := funext fun i => min_eq_left (by
    have := hR (eb R i)
    rwa [← ev_form sR, (eb R).orthonormal.1 i, one_pow, mul_one] at this)
  ext e
  rw [cutm, k]; exact spec sR e

/-- The damping of the algorithm at the state `x`: `S a x` is the estimate from the half `a` for the step size one. -/
noncomputable def Kx (κ : ℝ) (S : Ω → E → E →L[ℝ] E) (h : ℝ) (b : Ω × Ω) (x : E) : E →L[ℝ] E :=
  Ks (fun b : Ω × Ω => cutm κ (h ^ 2 • S b.1 x)) (fun b => cutm κ (h ^ 2 • S b.2 x)) b

/-- **The damping from two halves satisfies the conditions on the batch** for every bounded smooth noise. -/
theorem batch_ok {Γ : Set E} {S : Ω → E → E →L[ℝ] E} {v : Ω → E → E} (T : ∀ x, Half μ (fun a => S a x) (fun a => v a x) 1)
    (κ0 : 0 < κ)
    (bv : ∀ a, BD (v a)) (bS : ∀ a, BD (S a)) (pv : ∀ a, ∀ g ∈ Γ, ∀ x, v a (x + g) = v a x) (pS : ∀ a, ∀ g ∈ Γ, ∀ x,
        S a (x + g) = S a x)
    [MeasurableSpace Ω] {ν : Measure (Ω × Ω)} (hν : ∀ b, ν.real {b} = pp μ b) :
    ∃ M h₀ R, BatchP Γ (fun b x => nv (fun a => v a x) b) (fun (b : Ω × Ω) x => (1 / 2 : ℝ) • (S b.1 x + S b.2 x)) ν (Kx κ S)
        M h₀ R := by
  -- uniform constants
  obtain ⟨A, A0, hA⟩ : ∃ A, 0 ≤ A ∧ ∀ a x, ‖S a x‖ ≤ A :=
    unif (P := fun a c => ∀ x, ‖S a x‖ ≤ c) (fun a c c' hc h x => (h x).trans hc) fun a => (bS a).bound
  let D : Ω × Ω → E → E →L[ℝ] E := fun b x => (S b.1 x - S b.2 x).comp (S b.1 x - S b.2 x)
  have bD : ∀ b, BD (D b) := fun b => ((bS b.1).sub (bS b.2)).bil ((bS b.1).sub (bS b.2)) (ContinuousLinearMap.compL ℝ E E E)
  let N : Ω × Ω → E → E := fun b x => nv (fun a => v a x) b
  let Sg : Ω × Ω → E → E →L[ℝ] E := fun b x => (1 / 2 : ℝ) • (S b.1 x + S b.2 x)
  have bN : ∀ b, BD (N b) := fun b => ((bv b.1).add (bv b.2)).smul _
  have bSg : ∀ b, BD (Sg b) := fun b => ((bS b.1).add (bS b.2)).smul _
  obtain ⟨R1, R10, hR1⟩ : ∃ A, 0 ≤ A ∧ ∀ b x, ‖D b x‖ ≤ A :=
    unif (P := fun b c => ∀ x, ‖D b x‖ ≤ c) (fun a c c' hc h x => (h x).trans hc) fun a => (bD a).bound
  obtain ⟨R2, R20, hR2⟩ : ∃ A, 0 ≤ A ∧ ∀ b x y, ‖D b x - D b y‖ ≤ A * ‖x - y‖ :=
    unif (P := fun b c => ∀ x y, ‖D b x - D b y‖ ≤ c * ‖x - y‖) (fun a c c' hc h x y => (h x y).trans (by gcongr))
        fun a => (bD a).lip
  obtain ⟨R3, R30, hR3⟩ : ∃ A, 0 ≤ A ∧ ∀ b x y, ‖Sg b x - Sg b y‖ ≤ A * ‖x - y‖ :=
    unif (P := fun b c => ∀ x y, ‖Sg b x - Sg b y‖ ≤ c * ‖x - y‖) (fun a c c' hc h x y => (h x y).trans (by gcongr))
        fun a => (bSg a).lip
  have der : ∀ k : ℕ, ∃ C, 0 ≤ C ∧ ∀ b : Ω × Ω, (∀ x, ‖iteratedFDeriv ℝ k (N b) x‖ ≤ C) ∧ ∀ x, ‖iteratedFDeriv ℝ k (Sg b) x‖ ≤
      C := fun k =>
    unif (P := fun (b : Ω × Ω) C => (∀ x, ‖iteratedFDeriv ℝ k (N b) x‖ ≤ C) ∧ ∀ x, ‖iteratedFDeriv ℝ k (Sg b) x‖ ≤ C)
      (fun a c c' hc h => ⟨fun x => (h.1 x).trans hc, fun x => (h.2 x).trans hc⟩) fun b => by
        obtain ⟨c1, h1⟩ := (bN b).2 k
        obtain ⟨c2, h2⟩ := (bSg b).2 k
        exact ⟨max c1 c2, ((norm_nonneg _).trans (h1 0)).trans (le_max_left _ _), fun x => (h1 x).trans (le_max_left _ _),
          fun x => (h2 x).trans (le_max_right _ _)⟩
  choose M M0 hM using der
  obtain ⟨h₀, h00, h01, h02⟩ : ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ h₀ * A ≤ κ := by
    refine ⟨min 1 (κ / (A + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    calc _ ≤ κ / (A + 1) * (A + 1) := mul_le_mul (min_le_right _ _) (by linarith) A0 (by positivity)
      _ = κ := by field_simp
  -- the damping at small steps
  have key : ∀ h, 0 < h → h ≤ h₀ → ∀ (b : Ω × Ω) x, Kx κ S h b x = 1 - (h ^ 2 / 2) • Sg b x - (h ^ 4 / 32) • D b x :=
      fun h h0 h1 b x => by
    have c : ∀ a, cutm κ (h ^ 2 • S a x) = h ^ 2 • S a x := fun a => by
      refine cutm_eq (fun y z => ?_) fun y => ?_
      · change ⟪h ^ 2 • S a x y, z⟫ = ⟪y, h ^ 2 • S a x z⟫
        rw [real_inner_smul_left, real_inner_smul_right, (T x).sym a]
      · change ⟪h ^ 2 • S a x y, y⟫ ≤ _
        rw [real_inner_smul_left]
        have k1 : ⟪S a x y, y⟫ ≤ A * ‖y‖ ^ 2 := by
          calc _ ≤ ‖S a x y‖ * ‖y‖ := real_inner_le_norm _ _
            _ ≤ A * ‖y‖ * ‖y‖ := by gcongr; exact (S a x).le_of_opNorm_le (hA a x) y
            _ = _ := by ring
        have k2 : h ^ 2 * A ≤ κ := by
          have : h ^ 2 ≤ h₀ := by nlinarith
          exact (mul_le_mul_of_nonneg_right this A0).trans h02
        calc _ ≤ h ^ 2 * (A * ‖y‖ ^ 2) := by gcongr
          _ = h ^ 2 * A * ‖y‖ ^ 2 := by ring
          _ ≤ _ := by gcongr
    ext e
    simp only [Kx, Ks, c]
    change e - (1 / 2 : ℝ) • Xm (h ^ 2 • S b.1 x) (h ^ 2 • S b.2 x) e = e - (h ^ 2 / 2) •
        ((1 / 2 : ℝ) • (S b.1 x e + S b.2 x e)) -
      (h ^ 4 / 32) • (S b.1 x (S b.1 x e - S b.2 x e) - S b.2 x (S b.1 x e - S b.2 x e))
    rw [Xm_apply]
    change e - (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (h ^ 2 • S b.1 x e + h ^ 2 • S b.2 x e) + (1 / 16 : ℝ) •
      (h ^ 2 • S b.1 x (h ^ 2 • S b.1 x e - h ^ 2 • S b.2 x e) - h ^ 2 • S b.2 x (h ^ 2 • S b.1 x e - h ^ 2 • S b.2 x e))) = _
    simp only [map_sub, _root_.map_smul]
    module
  refine ⟨M, h₀, R1 + R2 + R3, h00,
      by positivity, fun b => (bN b).1, fun b => (bSg b).1, fun b k x => (hM k b).1 x, fun b k x => (hM k b).2 x,
    fun b g hg x => ?_, fun b g hg x => ?_, fun h h0 h1 b g hg x => ?_, fun x => ?_, fun x w => ?_, fun h h0 h1 b x => ?_,
        fun h h0 h1 b x y => ?_⟩
  · simp only [nv, pv _ g hg]
  · simp only [pS _ g hg]
  · simp only [Kx, Ks, pS _ g hg]
  · simp only [hν]; exact (T x).noise_mean
  · -- the covariance, from the quadratic form
    let P : E →L[ℝ] E := ∑ b, pp μ b • Sg b x
    let Q : E →L[ℝ] E := ∑ b, pp μ b • (innerSL ℝ (N b x)).smulRight (N b x)
    have Pe : ∀ e, P e = ∑ b, pp μ b • Sg b x e := fun e => by simp [P, sum_apply]
    have Qe : ∀ e, Q e = ∑ b, pp μ b • ⟪N b x, e⟫ • N b x := fun e => by simp [Q, sum_apply]
    have sSg : ∀ b y z, ⟪Sg b x y, z⟫ = ⟪y, Sg b x z⟫ := fun b y z => by
      change ⟪(1 / 2 : ℝ) • (S b.1 x y + S b.2 x y), z⟫ = ⟪y, (1 / 2 : ℝ) • (S b.1 x z + S b.2 x z)⟫
      rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, (T x).sym, (T x).sym]
    have sy : ((P - Q : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := fun y z => by
      change ⟪P y - Q y, z⟫ = ⟪y, P z - Q z⟫
      rw [inner_sub_left, inner_sub_right, Pe, Pe, Qe, Qe]
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, sSg]
      congr 1
      exact sum_congr rfl fun b _ => by rw [real_inner_comm y]; ring
    have half : ∀ e, ∑ b, pp μ b * ⟪Sg b x e, e⟫ = ∑ a, μ a * ⟪S a x e, e⟫ := fun e => by
      have k : ∀ a a', pp μ (a, a') * ⟪Sg (a, a') x e, e⟫ = 1 / 2 * (μ a * ⟪S a x e, e⟫) * μ a' + 1 / 2 * μ a *
          (μ a' * ⟪S a' x e, e⟫) := fun a a' => by
        change μ a * μ a' * ⟪(1 / 2 : ℝ) • (S a x e + S a' x e), e⟫ = _
        rw [real_inner_smul_left, inner_add_left]; ring
      rw [Fintype.sum_prod_type]
      simp only [k, sum_add_distrib, ← mul_sum, (T x).p1, mul_one]
      rw [← sum_mul, ← mul_sum, (T x).p1]; ring
    have z0 : (P - Q : E →L[ℝ] E) = 0 := by
      have := (sy.inner_map_self_eq_zero).mp fun e => by
        change ⟪P e - Q e, e⟫ = 0
        rw [inner_sub_left, Pe, Qe, sum_inner, sum_inner]
        simp only [real_inner_smul_left]
        rw [half, ← (T x).noise_cov, sub_eq_zero]
        exact sum_congr rfl fun b _ => by rw [one_mul, real_inner_comm e]; ring
      ext e; exact DFunLike.congr_fun this e
    have := DFunLike.congr_fun z0 w
    change P w - Q w = 0 at this
    simp only [hν]
    rw [Pe, Qe, sub_eq_zero] at this
    exact this
  · rw [key h h0 h1]
    have : (1 : E →L[ℝ] E) - (h ^ 2 / 2) • Sg b x - (h ^ 4 / 32) • D b x - (1 - (h ^ 2 / 2) • Sg b x) = (-(h ^ 4 / 32) : ℝ) • D b
        x := by module
    change ‖(1 : E →L[ℝ] E) - (h ^ 2 / 2) • Sg b x - (h ^ 4 / 32) • D b x - (1 - (h ^ 2 / 2) • Sg b x)‖ ≤ _
    rw [this, norm_smul, norm_neg, norm_eq_abs, abs_of_nonneg (by positivity)]
    have k1 := hR1 b x
    have h4 : 0 ≤ h ^ 4 := by positivity
    calc _ ≤ h ^ 4 / 32 * R1 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg h4 R10, mul_nonneg h4 R20, mul_nonneg h4 R30]
  · rw [key h h0 h1, key h h0 h1]
    have : (1 : E →L[ℝ] E) - (h ^ 2 / 2) • Sg b x - (h ^ 4 / 32) • D b x - (1 - (h ^ 2 / 2) • Sg b y - (h ^ 4 / 32) • D b y) =
        (-(h ^ 2 / 2) : ℝ) • (Sg b x - Sg b y) + (-(h ^ 4 / 32) : ℝ) • (D b x - D b y) := by module
    rw [this]
    have n0 := norm_nonneg (x - y)
    have k1 := hR3 b x y
    have k2 := hR2 b x y
    have a1 : h ^ 2 / 2 ≤ h := by nlinarith [h1.trans h01]
    have a2 : h ^ 4 / 32 ≤ h := by
      have : h ^ 3 ≤ 1 := pow_le_one₀ h0.le (h1.trans h01)
      nlinarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_neg, norm_neg, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg
        (by positivity)]
    calc _ ≤ h * (R3 * ‖x - y‖) + h * (R2 * ‖x - y‖) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg h0.le R10) n0]

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E}

omit [FiniteDimensional ℝ E] [DecidableEq J] [Fintype ι] in
theorem bd_av (hξ : ∀ i, BD (ξ i)) (β : J → ι) : BD fun x => av (fun i => ξ i x) β :=
  (BD.sum fun j _ => hξ (β j)).smul _

omit [FiniteDimensional ℝ E] [DecidableEq J] [Fintype ι] in
theorem bd_Rb (hξ : ∀ i, BD (ξ i)) (β : J → ι) : BD fun x => Rb (fun i => ξ i x) 1 β := by
  have d : ∀ j, BD fun x => ξ (β j) x - av (fun i => ξ i x) β := fun j => (hξ _).sub (bd_av hξ β)
  have q : ∀ j, BD fun x => (innerSL ℝ (ξ (β j) x - av (fun i => ξ i x) β)).smulRight (ξ (β j) x - av (fun i => ξ i x)
      β) := fun j =>
    ((d j).clm (innerSL ℝ)).bil (d j) (StrongDual.smulRightL ℝ E E)
  exact ((BD.sum fun j _ => q j).smul _).smul _

omit [FiniteDimensional ℝ E] [DecidableEq J] [Fintype ι] in
theorem Rb_scale (ζ : ι → E) (h : ℝ) (β : J → ι) : h ^ 2 • Rb ζ 1 β = Rb ζ h β := by
  unfold Rb Zh; rw [smul_smul, smul_smul, smul_smul]; congr 1; ring

/-- **One step of the algorithm is one step of the chain in the bias theorem**, for every score `s` and every state-dependent
noise. -/
theorem algo2_step [Nonempty J] (hN : 2 ≤ Fintype.card J) (s : E → E) (h γ : ℝ) (β : (J → ι) × (J → ι)) (x v ζ : E) :
    algo2 h γ κ (fun y j => s y + ξ (β.1 j) y) (fun y j => s y + ξ (β.2 j) y) x v ζ =
      KineticRefresh.mv (GG s (fun b x => nv (av fun i => ξ i x) b) (Kx κ fun a x => Rb (fun i => ξ i x) 1 a) h β (x, v))
          (RefreshExpansion.ca γ h) (RefreshExpansion.cs γ h) ζ := by
  obtain ⟨y, hy⟩ : ∃ y, y = x + (h / 2) • v := ⟨_, rfl⟩
  have k : damp2 h κ (fun j => s y + ξ (β.1 j) y) (fun j => s y + ξ (β.2 j) y) v +
      (h / 2) • (avg (fun j => s y + ξ (β.1 j) y) + avg (fun j => s y + ξ (β.2 j) y)) =
      Kx κ (fun a x => Rb (fun i => ξ i x) 1 a) h β y v + h • (s y + nv (av fun i => ξ i y) β) := by
    have e1 : ∀ u, Kx κ (fun a x => Rb (fun i => ξ i x) 1 a) h β y u =
        u - (1 / 2 : ℝ) • Xm (cutm κ (Rb (fun i => ξ i y) h β.1)) (cutm κ (Rb (fun i => ξ i y) h β.2)) u := fun u => by
      simp only [Kx, Ks, Rb_scale]; rfl
    rw [e1, Xm_apply]
    have a1 := fun b : J → ι => est_batch (ξ := fun i => ξ i y) (h := h) hN (s y) b
    have a2 := fun b : J → ι => avg_batch (ξ := fun i => ξ i y) (s y) b
    simp only [damp2, hest, a1, a2, Rb, nv]
    module
  simp only [algo2, ← hy, k]
  rw [hy]; rfl

end algobias

section final

open AlgoTwo BatchVar MinibatchTheorem MinibatchInstances ChainStep StepExpansion ChainBounds
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E}

/-- **Bias of the algorithm on the whole space.** `ξ i x` is the error of the `i`-th score at `x`, and `κ` is the cut. The
algorithm has one stationary law for every small step, and its bias is `h² b_f + O(h³)`. -/
theorem algo2_bias {U : E → ℝ} {s : E → E} {S : ℕ → ℝ} {γ α ζ κ : ℝ} (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    (hs : Force s S) (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w i • ξ i x = 0)
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))}
        [IsProbabilityMeasure ν]
    (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    Bias (fun z : E × E => ‖z‖ ^ 2) {0} (volume.tilted fun x => -U x) s (fun b x => nv (av fun i => ξ i x) b)
      (fun (b : (J → ι) × (J → ι)) x => (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) ν
      (Kx κ fun a x => Rb (fun i => ξ i x) 1 a) γ := by
  obtain ⟨M, h₀, R, B⟩ := batch_ok (Γ := ({0} : Set E)) (S := fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a)
      (v := fun a x => av (fun i => ξ i x) a)
    (fun x => half_batch (h := 1) w0 w1 (m0 x) hN) κ0 (fun a => bd_av hξ a) (fun a => bd_Rb hξ a)
    (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
        (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hν
  exact CutSharp.minibatch_space hγ hU gr hs α0 inw B

/-- **Bias of the algorithm on a torus.** The potential and the errors of the scores are periodic with respect to a lattice. -/
theorem algo2_bias_torus {κ' : Type*} [Fintype κ'] (b : Module.Basis κ' ℝ E) {U : E → ℝ} {s : E → E} {γ κ : ℝ} (hγ : 0 < γ)
    (hU : ContDiff ℝ ∞ U) (hs : ContDiff ℝ ∞ s) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    (pU : ∀ g ∈ TargetLaw.lat b, ∀ x, U (x + g) = U x) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w i • ξ i x = 0)
    (pξ : ∀ i, ∀ g ∈ TargetLaw.lat b, ∀ x, ξ i (x + g) = ξ i x)
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))}
    [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    Bias (fun z : E × E => ‖z.2‖ ^ 2) (TargetLaw.lat b) ((volume.restrict (ZSpan.fundamentalDomain b)).tilted fun x => -U x) s
      (fun b x => nv (av fun i => ξ i x) b)
      (fun (b : (J → ι) × (J → ι)) x => (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) ν
      (Kx κ fun a x => Rb (fun i => ξ i x) 1 a) γ := by
  obtain ⟨M, h₀, R, B⟩ := batch_ok (Γ := TargetLaw.lat b) (S := fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a)
      (v := fun a x => av (fun i => ξ i x) a)
    (fun x => half_batch (h := 1) w0 w1 (m0 x) hN) κ0 (fun a => bd_av hξ a) (fun a => bd_Rb hξ a)
    (fun a g hg x => by simp only [pξ _ g hg]) (fun a g hg x => by simp only [pξ _ g hg]) hν
  exact CutSharp.minibatch_torus b hγ hU hs gr pU B

/-- The law of the batch exists. -/
theorem law_batch {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {μ : Ω → ℝ} (p0 : ∀ a, 0 ≤ μ a)
    (p1 : ∑ a, μ a = 1) :
    ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧ ∀ a, ν.real {a} = μ a := by
  classical
  let ν : Measure Ω := ∑ a, ENNReal.ofReal (μ a) • Measure.dirac a
  have h : ∀ a, ν {a} = ENNReal.ofReal (μ a) := fun a => by
    simp only [ν, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    rw [sum_eq_single a (fun b _ hb => by simp [hb]) fun k => absurd (mem_univ a) k]; simp
  refine ⟨ν, ⟨?_⟩, fun a => ?_⟩
  · simp only [ν, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => p0 a, p1, ENNReal.ofReal_one]
  · rw [Measure.real, h, ENNReal.toReal_ofReal (p0 a)]

end final

/-! ### The step rule of the algorithm -/

section steprule

open AlgoTwo BatchVar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The largest eigenvalue of a symmetric matrix. -/
noncomputable def lmax (R : E →L[ℝ] E) : ℝ := ⨆ i, ev R i

theorem lmax_le {R : E →L[ℝ] E} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (x : E) : ⟪R x, x⟫ ≤ lmax R * ‖x‖ ^ 2 := by
  rw [← spec sR x]
  exact diag_le _ (fun i => le_ciSup (f := ev R) (Set.finite_range _).bddAbove i) x

theorem lmax_nonneg {R : E →L[ℝ] E} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (nR : ∀ x, 0 ≤ ⟪R x, x⟫) : 0 ≤ lmax R :=
  Real.iSup_nonneg fun i => ev_nonneg sR nR i

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {R : Ω → E →L[ℝ] E} {v : Ω → E} {h z ζ : ℝ}

omit [FiniteDimensional ℝ E] [Fintype Ω] in
/-- The mean of the two half estimates. The step rule uses its largest eigenvalue. -/
noncomputable def pool (R : Ω → E →L[ℝ] E) (b : Ω × Ω) : E →L[ℝ] E := (1 / 2 : ℝ) • (R b.1 + R b.2)

omit [FiniteDimensional ℝ E] [Fintype Ω] in
theorem pool_form (R : Ω → E →L[ℝ] E) (b : Ω × Ω) (x y : E) : ⟪pool R b x, y⟫ = 1 / 2 * (⟪R b.1 x, y⟫ + ⟪R b.2 x, y⟫) := by
  change ⟪(1 / 2 : ℝ) • (R b.1 x + R b.2 x), y⟫ = _
  rw [real_inner_smul_left, inner_add_left]

namespace Half
variable (T : Half μ R v h)
include T

omit [FiniteDimensional ℝ E] in
theorem pool_sym (b : Ω × Ω) (x y : E) : ⟪pool R b x, y⟫ = ⟪x, pool R b y⟫ := by
  have c : ⟪x, pool R b y⟫ = ⟪pool R b y, x⟫ := real_inner_comm _ _
  rw [c, pool_form, pool_form, T.sym, T.sym, real_inner_comm (R b.1 y), real_inner_comm (R b.2 y)]

theorem pool_top (b : Ω × Ω) (x : E) : ⟪pool R b x, x⟫ ≤ lmax (pool R b) * ‖x‖ ^ 2 := lmax_le (T.pool_sym b) x

theorem pool_nonneg (b : Ω × Ω) : 0 ≤ lmax (pool R b) :=
  lmax_nonneg (T.pool_sym b) fun x => by rw [pool_form]; linarith [T.nn b.1 x, T.nn b.2 x]

omit [FiniteDimensional ℝ E] in
/-- The mean of the two half estimates has the mean of one. -/
theorem pool_mean (e : E) : ∑ b, pp μ b * ⟪pool R b e, e⟫ = ∑ a, μ a * ⟪R a e, e⟫ := by
  have k : ∀ b : Ω × Ω, pp μ b * ⟪pool R b e, e⟫ = 1 / 2 * (μ b.2 * (μ b.1 * ⟪R b.1 e, e⟫)) + 1 / 2 *
      (μ b.1 * (μ b.2 * ⟪R b.2 e, e⟫)) :=
    fun b => by rw [pool_form, pp]; ring
  simp only [k, sum_add_distrib, ← mul_sum, Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [← mul_sum, ← sum_mul, T.p1, one_mul]; ring

/-- The step rule bounds the kick noise. -/
theorem rule_mean (hr : ∑ b, pp μ b * lmax (pool R b) ≤ z) (e : E) : ∑ a, μ a * ⟪R a e, e⟫ ≤ z * ‖e‖ ^ 2 := by
  rw [← T.pool_mean]
  refine le_trans (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (T.pool_top b e) (mul_nonneg (T.p0 b.1) (T.p0 b.2))) ?_
  simp only [← mul_assoc, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)

/-- The step rule bounds the mean of the largest eigenvalue of one half. -/
theorem rule_half (hr : ∑ b, pp μ b * lmax (pool R b) ≤ z) :
    ∃ l : Ω → ℝ, (∀ a, 0 ≤ l a) ∧ (∀ a x, ⟪R a x, x⟫ ≤ l a * ‖x‖ ^ 2) ∧ ∑ a, μ a * l a ≤ 2 * z := by
  refine ⟨fun a => 2 * ∑ a', μ a' * lmax (pool R (a, a')), fun a => ?_, fun a x => ?_, ?_⟩
  · exact mul_nonneg (by norm_num) (sum_nonneg fun a' _ => mul_nonneg (T.p0 a') (T.pool_nonneg _))
  · have k : ∀ a', μ a' * ⟪R a x, x⟫ ≤ μ a' * (2 * lmax (pool R (a, a')) * ‖x‖ ^ 2) := fun a' => by
      refine mul_le_mul_of_nonneg_left ?_ (T.p0 a')
      have p := T.pool_top (a, a') x
      rw [pool_form] at p
      linarith [T.nn a' x]
    have s := sum_le_sum fun a' (_ : a' ∈ univ) => k a'
    rw [← sum_mul, T.p1, one_mul] at s
    refine s.trans (le_of_eq ?_)
    change _ = 2 * (∑ a', μ a' * lmax (pool R (a, a'))) * ‖x‖ ^ 2
    rw [mul_sum, sum_mul]; exact sum_congr rfl fun a' _ => by ring
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2))
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_left_comm, mul_sum]
    exact congrArg _ (sum_congr rfl fun a' _ => by rw [pp]; ring)

/-- The share of the noise that the cut leaves, from the size `z` of the kick noise and the spread `ζ` of a half estimate. -/
theorem share_spread {ω : ℝ} (ω0 : 0 < ω) (z0 : 0 < z) (hz : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ z * ‖e‖ ^ 2) {Z : E →L[ℝ] E}
    (hZ : ∀ e, ∑ a, μ a • R a e = Z e) (sp : ∀ e, ∑ a, μ a * ‖R a e - Z e‖ ^ 2 ≤ ζ * ⟪Z e, e⟫) (hs : z + ζ < 4 * ω) (e : E) :
    ∑ a, μ a * ⟪R a e, e⟫ ≤ (1 - (z + ζ) / (4 * ω))⁻¹ * ⟪Cm μ R ω e, e⟫ + 0 * ‖e‖ ^ 2 := by
  have f : ∀ e, ⟪Z e, e⟫ = ∑ a, μ a * ⟪R a e, e⟫ := fun e => by
    rw [← hZ, sum_inner]; exact sum_congr rfl fun a _ => by rw [real_inner_smul_left]
  refine T.share ω0 (fun e => ?_) hs e
  rw [← f]
  exact StepRule.mean_sq T.p0 T.p1 hZ T.sym (fun e => by rw [f]; exact sum_nonneg fun a _ => mul_nonneg (T.p0 a) (T.nn a e)) z0
    (fun e => by rw [f]; exact hz e) sp e

end Half

variable [MeasurableSpace E] [BorelSpace E] {H : E →L[ℝ] E} {m : E}

/-- **The bounds with the cut `3/2`** in terms of the share `t` of the noise that the cut leaves. -/
theorem half_rel (T : Half μ R v h) {γ t : ℝ} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ 0.4 * ‖e‖ ^ 2) (t1 : 1 ≤ t)
    (lo : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ t * ⟪Cm μ R (3 / 2) e, e⟫ + 0 * ‖e‖ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.841 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤ 1.146 * t * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂chain2 μ R v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k - Γ (y, 0)| ≤
            C * ρ ^ k * ⟪y, I y⟫ := by
  have e1 : exp (-2 * γ * h) < 1 := exp_lt_one_iff.mpr (by nlinarith [mul_pos hγ h0])
  have e2 : exp (-γ * h) ^ 2 = exp (-2 * γ * h) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨I, h1, Γ, h2, h3⟩ := halves_limit (m := m) (ω := 3 / 2) (z := 0.4) (g := 0.16) (a := 1.146 * t) (t := t) (L := 0)
    (c := exp (-γ * h)) (s := √(1 - exp (-2 * γ * h))) T (by norm_num) (by norm_num) sH posH h0
        (by rw [sq_sqrt (by linarith), e2]; ring)
    (sqrt_pos.mpr (by linarith)) (exp_pos _).le (fun e => (T.below e).trans (hz e)) hH (by norm_num) (by norm_num) lo
        (by linarith)
    (by linarith) le_rfl (by
      have : 1 ≤ 1.146 * (1 - 3 / 2 / 8 * Gu (3 / 2) ((1 + 3 / 2 / 8) * 0.4 + 0.16)) := by unfold Gu; norm_num
      nlinarith) (by
      rw [zero_mul]
      have : exp (-γ * h) < 1 := exp_lt_one_iff.mpr (by nlinarith [mul_pos hγ h0])
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  refine ⟨I, h1, Γ, fun y => ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (inv_form posH h1 y)) (h2 y).1, (h2 y).2⟩, h3⟩
  refine le_min (by norm_num) ?_
  unfold Gl; norm_num

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {κ γ : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The share of the noise that the cut leaves under the step rule**, for independent draws with fourth moments bounded by `κ`.
-/
theorem rule_share (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) {ω : ℝ}
    (ω0 : 0 < ω)
    (κ0 : 0 ≤ κ) (z0 : 0 < z) (hr : ∑ b : (J → ι) × (J → ι), pp (pr w) b * lmax (pool (fun β : J → ι => Rb ξ h β) b) ≤ z)
    (hκ : ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫) (hs : z + StepRule.zeta J κ (2 * z) <
        4 * ω) (e : E) :
    ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ ≤
      (1 - (z + StepRule.zeta J κ (2 * z)) / (4 * ω))⁻¹ * ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) ω e, e⟫ + 0 * ‖e‖ ^ 2 := by
  have T := half_batch (h := h) w0 w1 hξ hN
  obtain ⟨l, l0, hl, lz⟩ := T.rule_half hr
  have re : ∀ (β : J → ι) x, Zh ξ h β x = (2 : ℝ) • Rb ξ h β x := fun β x => by
    change _ = (2 : ℝ) • ((1 / 2 : ℝ) • Zh ξ h β x); rw [smul_smul]; norm_num
  obtain ⟨-, r2⟩ := rule (J := J) (h := h) (z := 2 * (2 * z)) w0 w1 hξ hN κ0 (by linarith) (fun β => 2 * l β)
      (fun β => by linarith [l0 β])
    (fun β x => by rw [re, real_inner_smul_left]; linarith [hl β x]) (by
      have : ∑ β : J → ι, pr w β * (2 * l β) = 2 * ∑ β : J → ι, pr w β * l β := by
        rw [mul_sum]; exact sum_congr rfl fun β _ => by ring
      rw [this]; linarith) hκ
  let Z : E →L[ℝ] E := (1 / 2 : ℝ) • ((h ^ 2 / Fintype.card J : ℝ) • Cv w ξ)
  have Ze : ∀ e, Z e = (1 / 2 : ℝ) • ((h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e) := fun e => rfl
  refine T.share_spread ω0 z0 (T.rule_mean hr) (Z := Z) (fun e => ?_) (fun e => ?_) hs e
  · rw [Ze, ← mean (J := J) w1 hξ hN h e, smul_sum]
    refine sum_congr rfl fun β _ => ?_
    change pr w β • ((1 / 2 : ℝ) • Zh ξ h β e) = _
    rw [smul_comm]
  · have k : ∀ β : J → ι, ‖Rb ξ h β e - Z e‖ ^ 2 = 1 / 4 * ‖Zh ξ h β e - (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ
      e‖ ^ 2 := fun β => by
      rw [Ze]
      change ‖(1 / 2 : ℝ) • Zh ξ h β e - _‖ ^ 2 = _
      rw [← smul_sub, norm_smul, mul_pow]; norm_num
    simp only [k, mul_left_comm _ (1 / 4 : ℝ), ← mul_sum]
    rw [Ze, real_inner_smul_left]
    have := r2 e
    unfold StepRule.zeta
    linarith

/-- **The step rule and the cut together.** The step size is set as in the algorithm: `h² H` is at most `0.16`, and the largest
eigenvalue of the mean of the two half estimates averages at most `0.4`. The number `κ` bounds the fourth moments of the scores.
-/
theorem algo2_rule (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2)
    (hr : ∑ b : (J → ι) × (J → ι), pp (pr w) b * lmax (pool (fun β : J → ι => Rb ξ h β) b) ≤ 0.4) (κ0 : 0 ≤ κ)
    (hκ : ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫) (hs : 0.4 + StepRule.zeta J κ 0.8 < 6) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.841 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤ 1.146 * (1 - (0.4 + StepRule.zeta J κ 0.8) / 6)⁻¹ * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law2 J w ξ (3 / 2) H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ := by
  have T := half_batch (h := h) w0 w1 hξ hN
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have ζ0 : 0 ≤ StepRule.zeta J κ 0.8 := by
    unfold StepRule.zeta
    have a : 0 ≤ 1 - 1 / (Fintype.card J : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have b : 0 ≤ 1 / ((Fintype.card J : ℝ) - 1) := by apply div_nonneg <;> linarith
    positivity
  have sh := rule_share (J := J) (h := h) (ω := 3 / 2) w0 w1 hξ hN (by norm_num) κ0 (by norm_num : (0 : ℝ) < 0.4) hr hκ
    (by norm_num at hs ⊢; linarith)
  have e : (2 * 0.4 : ℝ) = 0.8 := by norm_num
  have e' : (4 * (3 / 2) : ℝ) = 6 := by norm_num
  rw [e, e'] at sh
  exact half_rel T sH posH h0 hγ hH (T.rule_mean hr) ((one_le_inv₀ (by linarith)).mpr (by linarith)) sh

/-- **The numbers of the step rule** for scores with `κ ≤ 1` and halves of at least eight draws: the upper factor is at most
`1.44`. -/
theorem rule_num (hN : 8 ≤ Fintype.card J) (κ1 : κ ≤ 1) :
    0.4 + StepRule.zeta J κ 0.8 < 6 ∧ 1.146 * (1 - (0.4 + StepRule.zeta J κ 0.8) / 6)⁻¹ ≤ 1.44 := by
  have N8 : (8 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have a : StepRule.zeta J κ 0.8 ≤ 0.8144 := by
    unfold StepRule.zeta
    obtain ⟨N, hN'⟩ : ∃ N : ℝ, N = Fintype.card J := ⟨_, rfl⟩
    rw [← hN'] at N8 ⊢
    have p : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have q : κ * (1 - 1 / N) ≤ 1 * (1 - 1 / N) := mul_le_mul_of_nonneg_right κ1 p
    have r : 1 / (N - 1) - 1 / N ≤ 1 / 56 := by
      rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
    linarith
  refine ⟨by linarith, ?_⟩
  have b : 0.7976 ≤ 1 - (0.4 + StepRule.zeta J κ 0.8) / 6 := by linarith
  have c := inv_anti₀ (by norm_num) b
  calc _ ≤ 1.146 * (0.7976 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left c (by norm_num)
    _ ≤ 1.44 := by norm_num

/-- **Cost under the step rule** for the algorithm without refresh. -/
theorem algo2_rule_cost (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤
        0.16 * ‖x‖ ^ 2)
    (hr : ∑ b : (J → ι) × (J → ι), pp (pr w) b * lmax (pool (fun β : J → ι => Rb ξ h β) b) ≤ 0.4) (κ0 : 0 ≤ κ)
    (hκ : ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫) (hs : 0.4 + StepRule.zeta J κ 0.8 < 6) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ X : Measure (E × E), Fin2 m X → (∀ y, ∫ x, lin m y x ∂X = 0) →
      (∀ y, ∫ x, lin m y x ^ 2 ∂X ≤ ⟪y.1, I y.1⟫ + ‖y.2‖ ^ 2) → ∀ y, ∃ C, ∀ k : ℕ,
        k * ∑ b : (J → ι) × (J → ι), pp (pr w) b * ⟪I y, nv (av ξ) b⟫ ^ 2 - C * (√k + 1) ≤ ∫ x,
            ⟪y, x.2⟫ ^ 2 ∂NoiseCost.law (pp (pr w))
          (Ks (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) fun b => cutm (3 / 2) (Rb ξ h b.2)) H (nv (av ξ)) m h
          (X.prod (Measure.dirac 0)) k ∧
        ∫ x, ⟪y, x.2⟫ ^ 2 ∂NoiseCost.law (pp (pr w))
          (Ks (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) fun b => cutm (3 / 2) (Rb ξ h b.2)) H (nv (av ξ)) m h
          (X.prod (Measure.dirac 0)) k ≤ (1 + 0.361 * (1 - (0.4 + StepRule.zeta J κ 0.8) / 6)⁻¹) *
          (k * ∑ b : (J → ι) × (J → ι), pp (pr w) b * ⟪I y, nv (av ξ) b⟫ ^ 2) + C * (√k + 1) := by
  have T := half_batch (h := h) w0 w1 hξ hN
  have ζ0 := StepRule.zeta_nonneg hN κ0 (by norm_num : (0 : ℝ) < 0.8)
  have sh := rule_share (J := J) (h := h) (ω := 3 / 2) w0 w1 hξ hN (by norm_num) κ0 (by norm_num : (0 : ℝ) < 0.4) hr hκ
    (by norm_num at hs ⊢; linarith)
  have e : (2 * 0.4 : ℝ) = 0.8 := by norm_num
  have e' : (4 * (3 / 2) : ℝ) = 6 := by norm_num
  rw [e, e'] at sh
  exact half_cost T sH posH h0 hH (T.rule_mean hr) ((one_le_inv₀ (by linarith)).mpr (by linarith)) fun e =>
    (sh e).trans (le_of_eq (by rw [zero_mul, add_zero]))

end steprule

end RTS.CutSharp
