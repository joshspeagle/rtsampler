import RTS.Directional.NoiseLimit.NoiseLimitRule

/-!
# A damping with a cut (paper: `thm:step-rule`)

The damping is `1 - X_b / 2`, where `X_b` is any symmetric matrix computed from the batch with `0 ≤ X_b ≤ ω`. `cut_limit` gives the
limit of the second moments. `lost` bounds the noise that a cut at `κ` misses. `factor` checks the factors of the algorithm.
-/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.CutRule

open DampCov DampLimit NoiseLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B : Type*} [Fintype B]
variable {p : B → ℝ} {H : E →L[ℝ] E} {n : B → E} {m : E} {h c s q : ℝ}

/-- **Damping with a general matrix `X_b`.** `t` and `t'` compare the mean `X` with the covariance of the kick noise. -/
theorem cut_limit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Xb : B → E →L[ℝ] E} {X : E →L[ℝ] E} {ζ t t' : ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s)
    (hX : ∀ e, ∑ b, p b • Xb b e = X e) (sX : ∀ b x y, ⟪Xb b x, y⟫ = ⟪x, Xb b y⟫) (hn : ∑ b, p b • n b = 0)
    (X0 : ∀ e, 0 ≤ ⟪X e, e⟫) (t1 : 1 ≤ t) (t1' : 1 ≤ t')
    (lo : ∀ e, ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 ≤ t * ⟪X e, e⟫) (hi : ∀ e, ⟪X e, e⟫ ≤ t' * ∑ b, p b * (h * ⟪e, n b⟫) ^ 2)
    (q0 : 0 < q) (Qq : ∀ x, ⟪X x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) (ζ0 : 0 ≤ ζ) (hq : q + ζ < 4)
    (sp : ∀ e, ∑ b, p b * ‖Xb b e - X e‖ ^ 2 ≤ ζ * ⟪X e, e⟫) :
    ∃ J : E →L[ℝ] E, (∀ x, H (J x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ u, (1 - q / 4) / t' * ⟪u, J u⟫ ≤ Γ (u, 0) ∧ Γ (u, 0) ≤ t * (1 - ζ / (4 - q))⁻¹ * ⟪u, J u⟫) ∧
      ∀ L : Measure (E × E), Fin2 m L → ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k u,
        |∫ w, ⟪u, w.1 - m⟫ ^ 2 ∂law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Xb b) H n m h c s L k - Γ (u, 0)| ≤
          C * γ ^ k * ⟪u, J u⟫ := by
  have q4 : q < 4 := by linarith
  obtain ⟨J, V, S⟩ := mk (s := s) (c := c) p0 p1 sH posH h0 cs1 hX sX X0 q0 Qq q4
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • X
  have dA : ∀ e, 2 * ⟪e - A e, e⟫ = ⟪X e, e⟫ := dA X
  have r : 0 < 4 - q := by linarith
  have r1 : 0 < 1 - ζ / (4 - q) := by rw [sub_pos, div_lt_one r]; linarith
  have r2 : 1 - ζ / (4 - q) ≤ 1 := by have : 0 ≤ ζ / (4 - q) := by positivity
                                      linarith
  have r3 : 0 < 1 - q / 4 := by linarith
  have tp : 0 < t' := by linarith
  have ch : ∀ e, chi p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Xb b) A e ≤ ζ / 4 * ⟪X e, e⟫ := fun e => by
    have : chi p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Xb b) A e = 1 / 4 * ∑ b, p b * ‖Xb b e - X e‖ ^ 2 := by
      rw [chi, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      have : (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Xb b) e - A e = (-(1 / 2) : ℝ) • (Xb b e - X e) := by
        change e - (1 / 2 : ℝ) • Xb b e - (e - (1 / 2 : ℝ) • X e) = _
        module
      rw [this, norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
    rw [this]; linarith [sp e]
  obtain ⟨a, ha⟩ : ∃ a, a = t * (1 - ζ / (4 - q))⁻¹ := ⟨_, rfl⟩
  have ar : a * (1 - ζ / (4 - q)) = t := by rw [ha, mul_assoc, inv_mul_cancel₀ r1.ne', mul_one]
  have a1 : 1 ≤ a := by rw [ha]; exact one_le_mul_of_one_le_of_one_le t1 ((one_le_inv₀ r1).mpr r2)
  obtain ⟨Γ, h1, h2⟩ := second_moments (m := m) (n := n) S s0 hn (a := a) (a' := (1 - q / 4) / t') a1
    (fun e => by
      rw [dA]
      have k : chi p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Xb b) A e / (1 - q / 4) ≤ ζ / (4 - q) * ⟪X e, e⟫ := by
        rw [div_le_iff₀ r3]
        refine (ch e).trans (le_of_eq ?_)
        field_simp
      have k2 := mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ a)
      calc _ ≤ t * ⟪X e, e⟫ + a * (ζ / (4 - q) * ⟪X e, e⟫) := add_le_add (lo e) k2
        _ = _ := by rw [← ar]; ring)
    (by positivity) (div_le_self r3.le t1') fun e => by
      rw [dA, div_mul_eq_mul_div, div_le_iff₀ tp]
      have k1 := S.chi_nonneg e
      have k2 := X0 e
      have k3 := hi e
      nlinarith [mul_nonneg r3.le k1, mul_nonneg q0.le k2]
  have g : ∀ u : E, Gs J V (u, 0) = ⟪u, J u⟫ := fun u => by simp [Gs]
  refine ⟨J, S.HJ, Γ, fun u => by rw [← g, ← ha]; exact h1 (u, 0), fun L hL => ?_⟩
  obtain ⟨C, γ, C0, γ0, γ1, hC⟩ := h2 L hL
  refine ⟨C, γ, C0, γ0, γ1, fun k u => ?_⟩
  have := hC k (u, 0)
  rw [g] at this
  simpa only [lin, inner_zero_left, add_zero] using this

/-! ### Matrices with a common eigenbasis -/

variable {ι : Type*} [Fintype ι]

/-- The matrix with eigenvalues `z i` in the orthonormal basis `u`. -/
noncomputable def diag (u : OrthonormalBasis ι ℝ E) (z : ι → ℝ) : E →L[ℝ] E := ∑ i, z i • (innerSL ℝ (u i)).smulRight (u i)

theorem diag_apply (u : OrthonormalBasis ι ℝ E) (z : ι → ℝ) (x : E) : diag u z x = ∑ i, (z i * ⟪u i, x⟫) • u i := by
  simp [diag, smul_smul]

theorem diag_sym (u : OrthonormalBasis ι ℝ E) (z : ι → ℝ) (x y : E) : ⟪diag u z x, y⟫ = ⟪x, diag u z y⟫ := by
  rw [diag_apply, diag_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, real_inner_comm x (u i)]; simp; ring

theorem diag_form (u : OrthonormalBasis ι ℝ E) (z : ι → ℝ) (x : E) : ⟪diag u z x, x⟫ = ∑ i, z i * ⟪u i, x⟫ ^ 2 := by
  rw [diag_apply, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_left]; simp; ring

theorem diag_norm (u : OrthonormalBasis ι ℝ E) (z : ι → ℝ) (x : E) : ‖diag u z x‖ ^ 2 = ∑ i, z i ^ 2 * ⟪u i, x⟫ ^ 2 := by
  have : ∀ i, ⟪u i, diag u z x⟫ = z i * ⟪u i, x⟫ := fun i => by
    classical
    rw [diag_apply, inner_sum]
    simp only [inner_smul_right, OrthonormalBasis.inner_eq_ite, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [← u.sum_sq_inner_right (diag u z x)]
  exact sum_congr rfl fun i _ => by rw [this]; ring

theorem diag_mono (u : OrthonormalBasis ι ℝ E) {z z' : ι → ℝ} (hz : ∀ i, z i ≤ z' i) (x : E) : ⟪diag u z x, x⟫ ≤ ⟪diag u z' x, x⟫ := by
  rw [diag_form, diag_form]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz i) (sq_nonneg _)

theorem diag_le (u : OrthonormalBasis ι ℝ E) {z : ι → ℝ} {ω : ℝ} (hz : ∀ i, z i ≤ ω) (x : E) : ⟪diag u z x, x⟫ ≤ ω * ‖x‖ ^ 2 := by
  rw [diag_form, ← u.sum_sq_inner_right x, mul_sum]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz i) (sq_nonneg _)

/-- What a cut at `κ` removes is at most a quarter of the square divided by `κ`. -/
theorem lost (u : OrthonormalBasis ι ℝ E) {z x : ι → ℝ} {κ : ℝ} (κ0 : 0 < κ) (hx : ∀ i, min (z i) κ ≤ x i) (e : E) :
    ⟪diag u z e, e⟫ - ‖diag u z e‖ ^ 2 / (4 * κ) ≤ ⟪diag u x e, e⟫ := by
  rw [diag_form, diag_form, diag_norm, sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have : z i - z i ^ 2 / (4 * κ) ≤ min (z i) κ := by
    refine le_min (by have : 0 ≤ z i ^ 2 / (4 * κ) := by positivity
                      linarith) ?_
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (z i - 2 * κ)]
  calc _ = (z i - z i ^ 2 / (4 * κ)) * ⟪u i, e⟫ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (this.trans (hx i)) (sq_nonneg _)

/-- **The factors of the algorithm.** `z` is an eigenvalue after the cut at `3/4`, `τ` the sum of the cut eigenvalues over `m`, and
`f` the factor of the damping. Then `2 (1 - f)` is between `z` and `min 1 (19 z / 12)`. -/
theorem factor {z τ g : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 3 / 4) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 3 / 4) (g1 : 1 ≤ g) (hτ : z * (1 - g) ≤ τ) :
    1 / 4 ≤ 1 - z + (z ^ 2 - z * τ) / (4 * g) ∧ z ≤ 2 * (1 - √(1 - z + (z ^ 2 - z * τ) / (4 * g))) ∧
    2 * (1 - √(1 - z + (z ^ 2 - z * τ) / (4 * g))) ≤ 1 ∧ 2 * (1 - √(1 - z + (z ^ 2 - z * τ) / (4 * g))) ≤ 19 / 12 * z := by
  have g0 : 0 < 4 * g := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = (z ^ 2 - z * τ) / (4 * g) := ⟨_, rfl⟩
  have e : y * (4 * g) = z ^ 2 - z * τ := by rw [hy, div_mul_cancel₀ _ g0.ne']
  rw [← hy]
  have zt : z * τ ≤ z * (3 / 4) := mul_le_mul_of_nonneg_left τ1 z0
  have y1 : -(z * (3 / 4 - z)) / 4 ≤ y := by
    rw [hy, div_le_div_iff₀ (by norm_num) g0]
    have := mul_nonneg z0 (by linarith : 0 ≤ 3 / 4 - z)
    nlinarith [mul_nonneg this (by linarith : 0 ≤ g - 1)]
  have y2 : y ≤ z ^ 2 / 4 := by
    rw [hy, div_le_div_iff₀ g0 (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hτ z0]
  have a : 1 / 4 ≤ 1 - z + y := by nlinarith
  obtain ⟨f, hf⟩ : ∃ f, f = √(1 - z + y) := ⟨_, rfl⟩
  have f0 : 0 ≤ f := by rw [hf]; exact sqrt_nonneg _
  have f2 : f ^ 2 = 1 - z + y := by rw [hf]; exact sq_sqrt (by linarith)
  have f1 : 1 / 2 ≤ f := by by_contra k; nlinarith [not_le.mp k]
  rw [← hf]
  refine ⟨a, ?_, by linarith, ?_⟩
  · by_contra k
    have : 1 - z / 2 < f := by linarith [not_le.mp k]
    nlinarith
  · by_contra k
    have k := not_le.mp k
    have : f < 1 - 19 / 24 * z := by linarith
    nlinarith

end RTS.CutRule
