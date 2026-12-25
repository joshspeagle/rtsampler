import RTS.Directional.MiniBatchStep.MiniBatchEnergyOneStep

/-!
# One step of the mini-batch chain with score noise that grows with the state (paper: `thm:minibatch`)

The energy at the midpoint `y` is `2 U y + ‖v‖² + 2 ⟪b y, v⟫` with a cross term whose coefficient decreases
for `‖y‖² ≥ 1/h`. One kick and one refresh lower it, up to `C h`, by a multiple of
`h ‖v‖² + h² ‖s y‖² + h ‖y‖² / (1 + h ‖y‖²)`, as long as the noise adds less than the force and the cross term remove.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.GrowDrift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The velocity after the kick. -/
def vk (h : ℝ) (v e s n : E) : E := v - e + h • (s + n)
/-- The velocity after the refresh. -/
def vr (h c σ : ℝ) (v e s n ξ : E) : E := c • vk h v e s n + σ • ξ

/-- The change of the kinetic energy and of the cross term. -/
theorem identity (h c σ : ℝ) (cs : c ^ 2 + σ ^ 2 = 1) (v e s n ξ b b' : E) :
    ‖vr h c σ v e s n ξ‖ ^ 2 - h * ⟪s, vk h v e s n + vr h c σ v e s n ξ⟫ - ‖v‖ ^ 2 +
        2 * ⟪b', vr h c σ v e s n ξ⟫ - 2 * ⟪b, v⟫ =
      (‖v - e + h • n‖ ^ 2 - ‖v‖ ^ 2) - h ^ 2 * ‖s‖ ^ 2 - σ ^ 2 * ‖vk h v e s n‖ ^ 2 +
        h * (1 - c) * ⟪s, vk h v e s n⟫ + 2 * ⟪b' - b, vr h c σ v e s n ξ⟫ + 2 * c * h * ⟪b, s⟫ +
        2 * c * h * ⟪b, n⟫ - 2 * (1 - c) * ⟪b, v⟫ - 2 * c * ⟪b, e⟫ +
        ⟪ξ, (2 * c * σ) • vk h v e s n - (h * σ) • s + (2 * σ) • b⟫ + σ ^ 2 * ‖ξ‖ ^ 2 := by
  obtain ⟨g, hg⟩ : ∃ g, g = vk h v e s n := ⟨_, rfl⟩
  have e1 : v - e + h • n = g - h • s := by rw [hg, vk]; module
  have e2 : c * ⟪b, g⟫ = c * ⟪b, v⟫ - c * ⟪b, e⟫ + c * h * ⟪b, s⟫ + c * h * ⟪b, n⟫ := by
    rw [hg, vk, inner_add_right, inner_sub_right, real_inner_smul_right, inner_add_right]; ring
  rw [vr, ← hg, e1]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm g s, real_inner_comm ξ g, real_inner_comm ξ s, real_inner_comm ξ b, real_inner_comm ξ b']
  linear_combination ⟪g, g⟫ * cs + 2 * e2

/-- The size of the Gaussian part. -/
def be (h c σ : ℝ) (v e s n b : E) : E := (2 * c * σ) • vk h v e s n - (h * σ) • s + (2 * σ) • b

section scalar

theorem s1 {δ : ℝ} (δ0 : 0 < δ) (h e n : ℝ) : 2 * h * (e * n) ≤ δ * e ^ 2 + 1 / δ * (h ^ 2 * n ^ 2) := by
  have k : δ * e ^ 2 + 1 / δ * (h ^ 2 * n ^ 2) - 2 * h * (e * n) = 1 / δ * (δ * e - h * n) ^ 2 := by field_simp; ring
  have : 0 ≤ 1 / δ * (δ * e - h * n) ^ 2 := by positivity
  linarith

theorem s3 (h k q g : ℝ) : h * k * (q * g) ≤ 1 / 8 * (h ^ 2 * q ^ 2) + 2 * k ^ 2 * g ^ 2 := by
  nlinarith [sq_nonneg (h * q - 4 * (k * g))]

theorem s7 {h γ₁ : ℝ} (h0 : 0 < h) (g0 : 0 < γ₁) (γ₂ b v : ℝ) :
    2 * (γ₂ * h) * (b * v) ≤ γ₁ / 48 * (h * v ^ 2) + 48 * γ₂ ^ 2 / γ₁ * (h * b ^ 2) := by
  have k : γ₁ / 48 * (h * v ^ 2) + 48 * γ₂ ^ 2 / γ₁ * (h * b ^ 2) - 2 * (γ₂ * h) * (b * v) =
      h * (48 / γ₁) * (γ₁ / 48 * v - γ₂ * b) ^ 2 := by field_simp; ring
  have : 0 ≤ h * (48 / γ₁) * (γ₁ / 48 * v - γ₂ * b) ^ 2 := by positivity
  linarith

theorem s8 {I K t : ℝ} (I0 : 0 ≤ I) (K0 : 0 ≤ K) (ht : t ^ 2 ≤ K * I) : 2 * t ≤ 1 / 2 * I + 2 * K := by
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (1 / 2 * I - 2 * K)]

theorem s6 {c h α A ζ i : ℝ} (h0 : 0 < h) (c0 : 1 / 2 ≤ c) (c1 : c ≤ 1) (α0 : 0 ≤ α) (A0 : 0 ≤ A) (z0 : 0 ≤ ζ)
    (hi : i ≤ -α * A + ζ) : 2 * c * h * i ≤ -α * (h * A) + 2 * ζ * h := by
  have a : 2 * c * h * i ≤ 2 * c * h * (-α * A + ζ) := by gcongr
  have k1 : 0 ≤ (2 * c - 1) * (α * (h * A)) := mul_nonneg (by linarith) (by positivity)
  have k2 : 0 ≤ (1 - c) * (h * ζ) := mul_nonneg (by linarith) (by positivity)
  linarith

end scalar

section det
variable {h c σ γ₁ γ₂ Λ Lb ε α ζ A δ δ₁ κ : ℝ} {v e s n ξ b b' : E}

theorem damp_le (k1 : ‖e‖ ^ 2 ≤ (1 - δ) * ⟪v, e⟫) (δ1 : δ < 1) : ‖e‖ ≤ (1 - δ) * ‖v‖ := by
  have i := real_inner_le_norm v e
  have d : 0 < 1 - δ := by linarith
  rcases (norm_nonneg e).eq_or_lt with h | h
  · rw [← h]; positivity
  · refine le_of_mul_le_mul_right ?_ h
    have := mul_le_mul_of_nonneg_left i d.le
    nlinarith

theorem form_nonneg (k1 : ‖e‖ ^ 2 ≤ (1 - δ) * ⟪v, e⟫) (δ1 : δ < 1) : 0 ≤ ⟪v, e⟫ :=
  nonneg_of_mul_nonneg_right ((sq_nonneg _).trans k1) (by linarith)

theorem vk_up (h0 : 0 < h) (k1 : ‖e‖ ^ 2 ≤ (1 - δ) * ⟪v, e⟫) (δ0 : 0 < δ) (δ1 : δ < 1) :
    ‖vk h v e s n‖ ^ 2 ≤ 3 * (‖v‖ ^ 2 + h ^ 2 * ‖s‖ ^ 2 + h ^ 2 * ‖n‖ ^ 2) := by
  have a : ‖v - e‖ ≤ ‖v‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg v)
    have i0 := form_nonneg k1 δ1
    rw [norm_sub_sq_real]; nlinarith [mul_nonneg δ0.le i0]
  have b : ‖vk h v e s n‖ ≤ ‖v‖ + h * ‖s‖ + h * ‖n‖ := by
    have e1 : vk h v e s n = (v - e) + h • s + h • n := by rw [vk]; module
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a ?_)) ?_) <;>
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
  calc _ ≤ (‖v‖ + h * ‖s‖ + h * ‖n‖) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (‖v‖ - h * ‖s‖), sq_nonneg (‖v‖ - h * ‖n‖), sq_nonneg (h * ‖s‖ - h * ‖n‖)]

theorem vk_lo (h0 : 0 < h) (k1 : ‖e‖ ^ 2 ≤ (1 - δ) * ⟪v, e⟫) (δ0 : 0 < δ) (δ1 : δ < 1) :
    δ ^ 2 * ‖v‖ ^ 2 ≤ 3 * (‖vk h v e s n‖ ^ 2 + h ^ 2 * ‖s‖ ^ 2 + h ^ 2 * ‖n‖ ^ 2) := by
  have a := damp_le k1 δ1
  have b : ‖v‖ ≤ ‖vk h v e s n‖ + ‖e‖ + h * ‖s‖ + h * ‖n‖ := by
    have e1 : v = vk h v e s n + e - h • s - h • n := by rw [vk]; module
    conv_lhs => rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) ?_)) ?_) <;>
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
  have c : δ * ‖v‖ ≤ ‖vk h v e s n‖ + h * ‖s‖ + h * ‖n‖ := by linarith
  calc _ = (δ * ‖v‖) ^ 2 := by ring
    _ ≤ (‖vk h v e s n‖ + h * ‖s‖ + h * ‖n‖) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (‖vk h v e s n‖ - h * ‖s‖), sq_nonneg (‖vk h v e s n‖ - h * ‖n‖),
        sq_nonneg (h * ‖s‖ - h * ‖n‖)]

set_option maxHeartbeats 1000000 in
/-- **The change of the energy in one step**, before the averages over the refresh and the batch. -/
theorem det (h0 : 0 < h) (c0 : 1 / 2 ≤ c) (c1 : c ≤ 1) (σ0 : 0 ≤ σ) (cs : c ^ 2 + σ ^ 2 = 1) (g0 : 0 < γ₁)
    (δ0 : 0 < δ) (δ1 : δ < 1)
    (g1 : γ₁ * h ≤ 4 * δ ^ 2 * σ ^ 2) (g2 : σ ^ 2 ≤ γ₂ * h) (Λ0 : 0 ≤ Λ) (L0 : 0 ≤ Lb) (A0 : 0 ≤ A) (z0 : 0 ≤ ζ) (α0 : 0 ≤ α)
    (κ0 : 0 ≤ κ) (a1 : 6 * γ₂ ^ 2 * h + 12 * Λ * h + 12 * Lb ≤ γ₁ / 48)
    (a2 : γ₂ * h + 6 * γ₂ ^ 2 * h ^ 2 + 12 * Λ * h ^ 2 + 12 * Lb * h ≤ 3 / 8)
    (a3 : 48 * γ₂ ^ 2 / γ₁ * ε + 2 * δ₁ ≤ α / 2) (a4 : 4 * Λ * h ^ 2 + 4 * Lb * h ≤ 1) {Ud : ℝ}
    (k1 : ‖e‖ ^ 2 ≤ (1 - δ) * ⟪v, e⟫) (k2 : ‖e‖ ^ 2 ≤ κ * ⟪v, e⟫) (k3 : κ * ‖b‖ ^ 2 ≤ δ₁ * h * A)
    (hU : Ud ≤ -⟪s, (h / 2) • (vk h v e s n + vr h c σ v e s n ξ)⟫ +
      Λ * ‖(h / 2) • (vk h v e s n + vr h c σ v e s n ξ)‖ ^ 2)
    (hb : ‖b' - b‖ ≤ Lb * ‖(h / 2) • (vk h v e s n + vr h c σ v e s n ξ)‖)
    (b1 : ‖b‖ ^ 2 ≤ ε * A) (b2 : ⟪b, s⟫ ≤ -α * A + ζ) :
    2 * Ud + ‖vr h c σ v e s n ξ‖ ^ 2 + 2 * ⟪b', vr h c σ v e s n ξ⟫ - ‖v‖ ^ 2 - 2 * ⟪b, v⟫ ≤
      2 * h * ⟪v + c • b, n⟫ + (2 + 1 / δ) * (h ^ 2 * ‖n‖ ^ 2) - γ₁ / 24 * (h * ‖v‖ ^ 2) - 1 / 2 * (h ^ 2 * ‖s‖ ^ 2) -
        α / 2 * (h * A) + 2 * ζ * h + ⟪ξ, be h c σ v e s n b⟫ + 2 * γ₂ * h * ‖ξ‖ ^ 2 := by
  have I := identity h c σ cs v e s n ξ b b'
  have up := vk_up (s := s) (n := n) h0 k1 δ0 δ1
  have lo := vk_lo (s := s) (n := n) h0 k1 δ0 δ1
  change _ = _ + ⟪ξ, be h c σ v e s n b⟫ + _ at I
  obtain ⟨β, hβ⟩ : ∃ β, β = ⟪ξ, be h c σ v e s n b⟫ := ⟨_, rfl⟩
  rw [← hβ] at I ⊢
  obtain ⟨g, hg⟩ : ∃ g, g = vk h v e s n := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = vr h c σ v e s n ξ := ⟨_, rfl⟩
  have wg : w = c • g + σ • ξ := by rw [hw, hg]; rfl
  rw [← hg, ← hw] at I hU hb
  rw [← hg] at up lo
  rw [← hw]
  have c0' : 0 ≤ c := by linarith
  have nw : ‖w‖ ≤ ‖g‖ + σ * ‖ξ‖ := by
    rw [wg]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg c0']; exact mul_le_of_le_one_left (norm_nonneg _) c1
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg σ0]
  have sx : 0 ≤ σ * ‖ξ‖ := by positivity
  have nd : ‖(h / 2) • (g + w)‖ ≤ h * (‖g‖ + σ * ‖ξ‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have := (norm_add_le g w).trans (add_le_add_right nw _)
    nlinarith
  have sq2 : (‖g‖ + σ * ‖ξ‖) ^ 2 ≤ 2 * (‖g‖ ^ 2 + σ ^ 2 * ‖ξ‖ ^ 2) := by nlinarith [sq_nonneg (‖g‖ - σ * ‖ξ‖)]
  -- the potential
  have t4 : 2 * (Λ * ‖(h / 2) • (g + w)‖ ^ 2) ≤ 4 * Λ * h ^ 2 * (‖g‖ ^ 2 + σ ^ 2 * ‖ξ‖ ^ 2) := by
    calc _ ≤ 2 * (Λ * (h * (‖g‖ + σ * ‖ξ‖)) ^ 2) := by gcongr
      _ = 2 * Λ * h ^ 2 * (‖g‖ + σ * ‖ξ‖) ^ 2 := by ring
      _ ≤ 2 * Λ * h ^ 2 * (2 * (‖g‖ ^ 2 + σ ^ 2 * ‖ξ‖ ^ 2)) := by gcongr
      _ = _ := by ring
  have eU : ⟪s, (h / 2) • (g + w)⟫ = h / 2 * ⟪s, g + w⟫ := real_inner_smul_right _ _ _
  rw [eU] at hU
  -- the change of the cross term
  have t5 : 2 * ⟪b' - b, w⟫ ≤ 4 * Lb * h * (‖g‖ ^ 2 + σ ^ 2 * ‖ξ‖ ^ 2) := by
    calc _ ≤ 2 * (‖b' - b‖ * ‖w‖) := by gcongr; exact real_inner_le_norm _ _
      _ ≤ 2 * (Lb * (h * (‖g‖ + σ * ‖ξ‖)) * (‖g‖ + σ * ‖ξ‖)) := by gcongr; exact hb.trans (by gcongr)
      _ = 2 * Lb * h * (‖g‖ + σ * ‖ξ‖) ^ 2 := by ring
      _ ≤ 2 * Lb * h * (2 * (‖g‖ ^ 2 + σ ^ 2 * ‖ξ‖ ^ 2)) := by gcongr
      _ = _ := by ring
  -- the kinetic energy
  have i0 : 0 ≤ ⟪v, e⟫ := form_nonneg k1 δ1
  have t1 : ‖v - e + h • n‖ ^ 2 - ‖v‖ ^ 2 ≤ -⟪v, e⟫ + 2 * h * ⟪v, n⟫ + (1 + 1 / δ) * (h ^ 2 * ‖n‖ ^ 2) := by
    have x : ‖v - e + h • n‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, e⟫ + ‖e‖ ^ 2 + 2 * h * ⟪v, n⟫ - 2 * h * ⟪e, n⟫ + h ^ 2 * ‖n‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, inner_sub_left, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]; ring
    have y : -(2 * h * ⟪e, n⟫) ≤ δ * ‖e‖ ^ 2 + 1 / δ * (h ^ 2 * ‖n‖ ^ 2) := by
      have q : -⟪e, n⟫ ≤ ‖e‖ * ‖n‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      calc -(2 * h * ⟪e, n⟫) = 2 * h * -⟪e, n⟫ := by ring
        _ ≤ 2 * h * (‖e‖ * ‖n‖) := by gcongr
        _ ≤ _ := s1 δ0 _ _ _
    have z : (1 + δ) * ‖e‖ ^ 2 ≤ ⟪v, e⟫ := by
      calc _ ≤ (1 + δ) * ((1 - δ) * ⟪v, e⟫) := by gcongr
        _ = ⟪v, e⟫ - δ ^ 2 * ⟪v, e⟫ := by ring
        _ ≤ _ := by linarith [mul_nonneg (sq_nonneg δ) i0]
    rw [x]; linarith
  have c2 : 0 ≤ 1 - c := by linarith
  have c3 : 1 - c ≤ γ₂ * h := by nlinarith
  have γh : 0 ≤ γ₂ * h := c2.trans c3
  have t3 : h * (1 - c) * ⟪s, g⟫ ≤ 1 / 8 * (h ^ 2 * ‖s‖ ^ 2) + 2 * (γ₂ * h) ^ 2 * ‖g‖ ^ 2 := by
    calc h * (1 - c) * ⟪s, g⟫ ≤ h * (1 - c) * (‖s‖ * ‖g‖) := by gcongr; exact real_inner_le_norm _ _
      _ ≤ 1 / 8 * (h ^ 2 * ‖s‖ ^ 2) + 2 * (1 - c) ^ 2 * ‖g‖ ^ 2 := s3 _ _ _ _
      _ ≤ _ := by gcongr
  have t7 : -(2 * (1 - c) * ⟪b, v⟫) ≤ γ₁ / 48 * (h * ‖v‖ ^ 2) + 48 * γ₂ ^ 2 / γ₁ * (h * ‖b‖ ^ 2) := by
    have q : -⟪b, v⟫ ≤ ‖b‖ * ‖v‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    calc -(2 * (1 - c) * ⟪b, v⟫) = 2 * (1 - c) * -⟪b, v⟫ := by ring
      _ ≤ 2 * (1 - c) * (‖b‖ * ‖v‖) := by gcongr
      _ ≤ 2 * (γ₂ * h) * (‖b‖ * ‖v‖) := by gcongr
      _ ≤ _ := s7 h0 g0 _ _ _
  have t8 : -(2 * c * ⟪b, e⟫) ≤ 1 / 2 * ⟪v, e⟫ + 2 * (κ * ‖b‖ ^ 2) := by
    have q : -⟪b, e⟫ ≤ ‖b‖ * ‖e‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have r : 2 * (‖b‖ * ‖e‖) ≤ 1 / 2 * ⟪v, e⟫ + 2 * (κ * ‖b‖ ^ 2) := by
      refine s8 i0 (by positivity) ?_
      have := mul_le_mul_of_nonneg_left k2 (sq_nonneg ‖b‖)
      rw [mul_pow]; linarith
    calc -(2 * c * ⟪b, e⟫) = 2 * c * -⟪b, e⟫ := by ring
      _ ≤ 2 * c * (‖b‖ * ‖e‖) := by gcongr
      _ ≤ 2 * 1 * (‖b‖ * ‖e‖) := by gcongr
      _ ≤ _ := by linarith
  have t6 : 2 * c * h * ⟪b, s⟫ ≤ -α * (h * A) + 2 * ζ * h := s6 h0 c0 c1 α0 A0 z0 b2
  have en : ⟪v + c • b, n⟫ = ⟪v, n⟫ + c * ⟪b, n⟫ := by rw [inner_add_left, real_inner_smul_left]
  rw [en]
  -- collect
  obtain ⟨P, hP⟩ : ∃ P, P = h * ‖v‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = h ^ 2 * ‖s‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = h ^ 2 * ‖n‖ ^ 2 := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have hA : 0 ≤ h * A := by positivity
  have r2 : -(σ ^ 2 * ‖g‖ ^ 2) ≤ -(γ₁ / 12 * P) + γ₂ * h * (S + M) := by
    have x1 : σ ^ 2 * (δ ^ 2 * ‖v‖ ^ 2) ≤ σ ^ 2 * (3 * (‖g‖ ^ 2 + h ^ 2 * ‖s‖ ^ 2 + h ^ 2 * ‖n‖ ^ 2)) := by gcongr
    have x2 : γ₁ * h * ‖v‖ ^ 2 ≤ 4 * δ ^ 2 * σ ^ 2 * ‖v‖ ^ 2 := by gcongr
    have x3 : σ ^ 2 * (S + M) ≤ γ₂ * h * (S + M) := by gcongr
    rw [← hS, ← hM] at x1
    rw [hP]; linarith
  have r3 : (2 * (γ₂ * h) ^ 2 + 4 * Λ * h ^ 2 + 4 * Lb * h) * ‖g‖ ^ 2 ≤
      (6 * γ₂ ^ 2 * h + 12 * Λ * h + 12 * Lb) * P +
        (6 * γ₂ ^ 2 * h ^ 2 + 12 * Λ * h ^ 2 + 12 * Lb * h) * (S + M) := by
    calc _ ≤ (2 * (γ₂ * h) ^ 2 + 4 * Λ * h ^ 2 + 4 * Lb * h) * (3 * (‖v‖ ^ 2 + h ^ 2 * ‖s‖ ^ 2 + h ^ 2 * ‖n‖ ^ 2)) := by
          gcongr
      _ = _ := by rw [hP, hS, hM]; ring
  have r4 := mul_le_mul_of_nonneg_right a1 P0
  have r5 := mul_le_mul_of_nonneg_right a2 (add_nonneg S0 M0)
  have r6 : σ ^ 2 * ‖ξ‖ ^ 2 * (1 + (4 * Λ * h ^ 2 + 4 * Lb * h)) ≤ 2 * γ₂ * h * ‖ξ‖ ^ 2 := by
    calc _ ≤ γ₂ * h * ‖ξ‖ ^ 2 * (1 + 1) := by gcongr
      _ = _ := by ring
  have r7 : 48 * γ₂ ^ 2 / γ₁ * (h * ‖b‖ ^ 2) + 2 * (κ * ‖b‖ ^ 2) ≤ α / 2 * (h * A) := by
    have x1 : 48 * γ₂ ^ 2 / γ₁ * (h * ‖b‖ ^ 2) ≤ 48 * γ₂ ^ 2 / γ₁ * (h * (ε * A)) := by gcongr
    have x2 := mul_le_mul_of_nonneg_right a3 hA
    linarith
  rw [← hS] at t3 I ⊢
  rw [← hM] at t1 ⊢
  rw [← hP] at t7 ⊢
  linarith

end det

end RTS.GrowDrift
