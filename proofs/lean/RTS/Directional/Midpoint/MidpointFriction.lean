import Mathlib

/-!
# Midpoint friction for noisy kicks

The kick solves `(1 + Z/4) v' = (1 - Z/4) v + h g`, with `Z = h² Cov g`. This is the scheme of
Matthews and Weare (2018). `P = (1 + Z/4)⁻¹` and `d = 2 P - 1`.

* `noise_balance`: the kick is a half kick, a partial refresh `d w + (1 - d²)^{1/2} ξ` and a half
  kick, at the level of the mean and the covariance. For Gaussian noise the laws agree.
* `telescope`: the kicks sum to boundary terms, so the noise in the scores fixes the error of the
  time average of a linear function.
* `prekick_velocity`, `prekick_cross`, `prekick_position`: the step that damps by `1 - Z/2` before the
  kick keeps the covariance `diag(H⁻¹, (1 - Q/4)⁻¹)` with `Q = Z + h² H`, for any mean-zero noise.
-/

open Matrix Finset

namespace RTS.Midpoint

section matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The damping factor. -/
noncomputable def damp (Z : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 + (4⁻¹ : ℝ) • Z)⁻¹ * (1 - (4⁻¹ : ℝ) • Z)

theorem isUnit_det {Z : Matrix n n ℝ} (hZ : Z.PosSemidef) : IsUnit (1 + (4⁻¹ : ℝ) • Z).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.PosDef.one.add_posSemidef (hZ.smul (by norm_num))).isUnit

/-- Mean: `(d + 1)/2 = (1 + Z/4)⁻¹`, so the score enters as two half kicks around the damping. -/
theorem damp_add_one {Z : Matrix n n ℝ} (hZ : Z.PosSemidef) :
    damp Z + 1 = (2 : ℝ) • (1 + (4⁻¹ : ℝ) • Z)⁻¹ := by
  have h := nonsing_inv_mul _ (isUnit_det hZ)
  calc damp Z + 1 = (1 + (4⁻¹ : ℝ) • Z)⁻¹ * (1 - (4⁻¹ : ℝ) • Z) +
        (1 + (4⁻¹ : ℝ) • Z)⁻¹ * (1 + (4⁻¹ : ℝ) • Z) := by rw [h]; rfl
    _ = (1 + (4⁻¹ : ℝ) • Z)⁻¹ * ((2 : ℝ) • 1) := by
        rw [← mul_add]; congr 1; module
    _ = _ := by rw [mul_smul_comm, mul_one]

/-- Covariance: the noise that enters is exactly the noise that the damping needs. -/
theorem noise_balance {Z : Matrix n n ℝ} (hZ : Z.PosSemidef) :
    damp Z * damp Z + (1 + (4⁻¹ : ℝ) • Z)⁻¹ * Z * (1 + (4⁻¹ : ℝ) • Z)⁻¹ = 1 := by
  set A := 1 + (4⁻¹ : ℝ) • Z with hA
  have hu := isUnit_det hZ
  have h1 : A⁻¹ * A = 1 := nonsing_inv_mul _ hu
  have h2 : A * A⁻¹ = 1 := mul_nonsing_inv _ hu
  have hd : damp Z = (2 : ℝ) • A⁻¹ - 1 := eq_sub_of_add_eq (damp_add_one hZ)
  have hz : Z = (4 : ℝ) • A - (4 : ℝ) • 1 := by rw [hA]; module
  have h3 : A⁻¹ * Z * A⁻¹ = (4 : ℝ) • A⁻¹ - (4 : ℝ) • (A⁻¹ * A⁻¹) := by
    rw [hz, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h1, one_mul, mul_smul_comm, mul_one,
      smul_mul_assoc]
  rw [h3, hd, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  module

/-- New velocity covariance. In the variables `(x, v)`, `v' = (1 - Q/2) v - h H x + h n`, so the terms are
`(1 - Q/2) V (1 - Q/2)`, `h² H H⁻¹ H = h² H` and `Z`, and the last two add to `Q`. -/
theorem prekick_velocity {Q V : Matrix n n ℝ} (hV : V * (1 - (4⁻¹ : ℝ) • Q) = 1)
    (hc : V * Q = Q * V) :
    (1 - (2⁻¹ : ℝ) • Q) * V * (1 - (2⁻¹ : ℝ) • Q) + Q = V := by
  have h1 : V = 1 + (4⁻¹ : ℝ) • (V * Q) := by
    have := hV
    rw [mul_sub, mul_one, mul_smul_comm] at this
    exact eq_add_of_sub_eq this
  have h2 : V * Q * Q = (4 : ℝ) • (V * Q) - (4 : ℝ) • Q := by
    have h3 : V * Q = Q + (4⁻¹ : ℝ) • (V * Q * Q) := by
      conv_lhs => rw [h1]
      rw [add_mul, one_mul, smul_mul_assoc]
    have h4 : (4⁻¹ : ℝ) • (V * Q * Q) = V * Q - Q := by rw [eq_sub_iff_add_eq, add_comm]; exact h3.symm
    calc V * Q * Q = (4 : ℝ) • ((4⁻¹ : ℝ) • (V * Q * Q)) := by rw [smul_smul]; norm_num
      _ = _ := by rw [h4, smul_sub]
  have h5 : (1 - (2⁻¹ : ℝ) • Q) * V = V - (2⁻¹ : ℝ) • (V * Q) := by
    rw [sub_mul, one_mul, smul_mul_assoc, ← hc]
  rw [h5, sub_mul, mul_sub, mul_one, mul_smul_comm, smul_mul_assoc, mul_sub, mul_one, mul_smul_comm, h2]
  module

/-- New cross covariance of position and velocity. -/
theorem prekick_cross {Q V : Matrix n n ℝ} (hV : V * (1 - (4⁻¹ : ℝ) • Q) = 1) (h : ℝ) :
    -(h • (1 : Matrix n n ℝ)) + (h / 2) • (V * (1 - (2⁻¹ : ℝ) • Q)) + (h / 2) • V = 0 := by
  have h1 : V * (1 - (2⁻¹ : ℝ) • Q) = (2 : ℝ) • (V * (1 - (4⁻¹ : ℝ) • Q)) - V := by
    simp only [mul_sub, mul_one, mul_smul_comm]; module
  rw [h1, hV]; module

/-- Change of the position covariance under `x' = x + (h/2)(v + v')`. The terms are `Cov v`, `Cov v'`,
the two terms from `(x, v')` and the two terms from `(v, v')`. -/
theorem prekick_position {Q V : Matrix n n ℝ} (hV : V * (1 - (4⁻¹ : ℝ) • Q) = 1)
    (hc : V * Q = Q * V) (h : ℝ) :
    (h ^ 2 / 4) • V + (h ^ 2 / 4) • V + (2 * (h / 2 * -h)) • (1 : Matrix n n ℝ) +
      (h ^ 2 / 4) • (V * (1 - (2⁻¹ : ℝ) • Q) + (1 - (2⁻¹ : ℝ) • Q) * V) = 0 := by
  have h0 : (1 - (2⁻¹ : ℝ) • Q) * V = V * (1 - (2⁻¹ : ℝ) • Q) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hc]
  have h1 : V * (1 - (2⁻¹ : ℝ) • Q) = (2 : ℝ) • (V * (1 - (4⁻¹ : ℝ) • Q)) - V := by
    simp only [mul_sub, mul_one, mul_smul_comm]; module
  rw [h0, h1, hV]; module

end matrix

section sum
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The scores seen by the chain sum to boundary terms, for every step size and every `Z`. -/
theorem telescope (Z : E →ₗ[ℝ] E) {h : ℝ} (hh : h ≠ 0) {x v g : ℕ → E}
    (hv : ∀ k, v (k + 1) + (4⁻¹ : ℝ) • Z (v (k + 1)) = v k - (4⁻¹ : ℝ) • Z (v k) + h • g k)
    (hx : ∀ k, x (k + 1) = x k + (h / 2) • (v k + v (k + 1))) (n : ℕ) :
    h • ∑ k ∈ range n, g k = v n - v 0 + (2 * h)⁻¹ • Z (x n - x 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x (n + 1) - x 0 = (x n - x 0) + (h / 2) • (v n + v (n + 1)) := by rw [hx]; module
    have g' : h • g n = v (n + 1) + (4⁻¹ : ℝ) • Z (v (n + 1)) - (v n - (4⁻¹ : ℝ) • Z (v n)) := by
      rw [hv]; module
    have c : (2 * h)⁻¹ * (h / 2) = 4⁻¹ := by field_simp; norm_num
    rw [sum_range_succ, smul_add, ih, g', e, map_add, map_smul, map_add, smul_add, smul_smul, c]
    module

/-- Gaussian target with precision `H` and mode `m`: the error of the time average of the midpoints
is the averaged score noise, up to boundary terms. -/
theorem average_error (Z H : E →ₗ[ℝ] E) {h : ℝ} (hh : h ≠ 0) {x v y e : ℕ → E} (m : E)
    (hv : ∀ k, v (k + 1) + (4⁻¹ : ℝ) • Z (v (k + 1)) =
      v k - (4⁻¹ : ℝ) • Z (v k) + h • (e k - H (y k - m)))
    (hx : ∀ k, x (k + 1) = x k + (h / 2) • (v k + v (k + 1))) (n : ℕ) :
    h • H (∑ k ∈ range n, (y k - m)) =
      h • ∑ k ∈ range n, e k - (v n - v 0 + (2 * h)⁻¹ • Z (x n - x 0)) := by
  have hs : ∑ k ∈ range n, (e k - H (y k - m)) =
      ∑ k ∈ range n, e k - H (∑ k ∈ range n, (y k - m)) := by
    rw [map_sum, ← sum_sub_distrib]
  rw [← telescope Z hh hv hx n, hs]
  module

end sum

/-- One direction with precision `w²`: the integrated autocorrelation time of `x` is
`Z / (h² w²)`, the variance of the score noise in units of the target, at every step size.
`p = (1 + Z/4)⁻¹`, `d = 2 p - 1`, and `r` solves `(1 - M) r = (1, 0)` for the one-step matrix `M`. -/
theorem tau_linear {h w Z p r s : ℝ} (hh : h ≠ 0) (hw : w ≠ 0) (hZ : 0 ≤ Z)
    (hp : p = (1 + Z / 4)⁻¹)
    (h1 : r = 1 + (1 - h ^ 2 * p * w ^ 2 / 2) * r +
      (h / 2 * (1 - h ^ 2 * p * w ^ 2 / 2) + h * (2 * p - 1) / 2) * s)
    (h2 : s = -(h * p * w ^ 2) * r + (2 * p - 1 - h ^ 2 * p * w ^ 2 / 2) * s) :
    2 * r - 1 = Z / (h ^ 2 * w ^ 2) := by
  have hz : (1 + Z / 4) ≠ 0 := by positivity
  have p0 : p ≠ 0 := by rw [hp]; exact inv_ne_zero hz
  have hZp : Z * p = 4 * (1 - p) := by rw [hp]; field_simp; ring
  have key : h ^ 2 * p * w ^ 2 * r = 2 * (1 - p) + h ^ 2 * p * w ^ 2 / 2 := by
    linear_combination (2 - 2 * p + h ^ 2 * p * w ^ 2 / 2) * h1 +
      (h / 2 * (1 - h ^ 2 * p * w ^ 2 / 2) + h * (2 * p - 1) / 2) * h2
  rw [eq_div_iff (by positivity)]
  apply mul_right_cancel₀ p0
  linear_combination 2 * key - hZp

end RTS.Midpoint
