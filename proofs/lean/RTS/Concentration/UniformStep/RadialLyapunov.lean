import RTS.Concentration.UniformStep.KickTurnLargeRadius

/-!
# The Lyapunov function at large radius: geometry and real inequalities (`lem:unif-far`, used for `thm:uniform`)

`LL = |Y| + C₂ ((t + 1/2)₊)²`, where `Y` is the position in the middle of the drift and `t` the cosine between `Y` and the
direction. -/

open Real
open scoped RealInnerProductSpace

namespace RTS.DstarRadial

open Sampler NoisyStep DstarTurn

/-! ### `ph t = ((t + 1/2)₊)²` -/

noncomputable def ph (t : ℝ) : ℝ := max (t + 1 / 2) 0 ^ 2

theorem ph_nonneg (t : ℝ) : 0 ≤ ph t := sq_nonneg _

theorem ph_mono {a b : ℝ} (h : a ≤ b) : ph a ≤ ph b :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2

theorem ph_of_nonneg {t : ℝ} (h : -(1 / 2) ≤ t) : ph t = (t + 1 / 2) ^ 2 := by rw [ph, max_eq_left (by linarith)]

theorem ph_zero {t : ℝ} (h : t ≤ -(1 / 2)) : ph t = 0 := by rw [ph, max_eq_right (by linarith)]; norm_num

theorem ph_le {t : ℝ} (h : t ≤ 1) : ph t ≤ 9 / 4 := by
  refine (ph_mono h).trans (le_of_eq ?_)
  rw [ph_of_nonneg (by norm_num)]; norm_num

theorem ph_expand (a b : ℝ) : |ph b - ph a - 2 * max (a + 1 / 2) 0 * (b - a)| ≤ (b - a) ^ 2 := by
  unfold ph
  rcases le_total 0 (a + 1 / 2) with h1 | h1 <;> rcases le_total 0 (b + 1 / 2) with h2 | h2
  · rw [max_eq_left h1, max_eq_left h2, abs_le]; constructor <;> nlinarith [sq_nonneg (b - a)]
  · rw [max_eq_left h1, max_eq_right h2, abs_le]; constructor <;> nlinarith [sq_nonneg (b + 1 / 2),
        mul_nonneg h1 (neg_nonneg.mpr h2)]
  · rw [max_eq_right h1, max_eq_left h2, abs_le]; constructor <;> nlinarith [sq_nonneg (a + 1 / 2),
        mul_nonneg h2 (neg_nonneg.mpr h1), sq_nonneg (b + 1 / 2)]
  · rw [max_eq_right h1, max_eq_right h2]; simp; positivity

theorem ph_slope {a : ℝ} (h : a ≤ 1) : 0 ≤ 2 * max (a + 1 / 2) 0 ∧ 2 * max (a + 1 / 2) 0 ≤ 3 := by
  refine ⟨by positivity, ?_⟩
  have : max (a + 1 / 2) 0 ≤ 3 / 2 := max_le (by linarith) (by norm_num)
  linarith

theorem ph_lip {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) : |ph b - ph a| ≤ 3 * |b - a| := by
  unfold ph
  rw [show max (b + 1 / 2) 0 ^ 2 - max (a + 1 / 2) 0 ^ 2 =
    (max (b + 1 / 2) 0 + max (a + 1 / 2) 0) * (max (b + 1 / 2) 0 - max (a + 1 / 2) 0) by ring, abs_mul]
  have h1 := (ph_slope ha).2
  have h2 := (ph_slope hb).2
  have h3 : |max (b + 1 / 2) 0 - max (a + 1 / 2) 0| ≤ |b - a| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_); congr 1; ring
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul (by linarith) h3 (abs_nonneg _) (by norm_num)

/-! ### One step of the radius and of the cosine -/

section geom
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def LL (C₂ : ℝ) (Y : E) (u : Dir E) : ℝ := ‖Y‖ + C₂ * ph (⟪Y, (u : E)⟫ / ‖Y‖)

theorem geom {Y : E} {e₁ e₂ : Dir E} {h : ℝ} (hY : 4 ≤ ‖Y‖) (h0 : 0 < h) (h1 : h ≤ 1) :
    ‖Y + (h / 2) • (e₁ : E) + (h / 2) • (e₂ : E)‖ ≤
      ‖Y‖ + h / 2 * (⟪‖Y‖⁻¹ • Y, (e₁ : E)⟫ + ⟪‖Y‖⁻¹ • Y, (e₂ : E)⟫) + h / ‖Y‖ ∧
    |⟪Y + (h / 2) • (e₁ : E) + (h / 2) • (e₂ : E), (e₂ : E)⟫ / ‖Y + (h / 2) • (e₁ : E) + (h / 2) • (e₂ : E)‖ -
      ⟪‖Y‖⁻¹ • Y, (e₂ : E)⟫| ≤ 2 * h / ‖Y‖ := by
  have n1 := unit_dir e₁
  have n2 := unit_dir e₂
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖Y‖ := ⟨_, rfl⟩
  rw [← hρ] at hY ⊢
  have ρ0 : 0 < ρ := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = (h / 2) • ((e₁ : E) + (e₂ : E)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Y + (h / 2) • (e₁ : E) + (h / 2) • (e₂ : E) := ⟨_, rfl⟩
  have yv : y = Y + v := by rw [hy, hv]; module
  rw [← hy]
  have nv : ‖v‖ ≤ h := by
    rw [hv, norm_smul, Real.norm_of_nonneg (by positivity)]
    have := norm_add_le (e₁ : E) (e₂ : E)
    rw [n1, n2] at this; nlinarith
  have bn : ∀ e : Dir E, |⟪ρ⁻¹ • Y, (e : E)⟫| ≤ 1 := fun e => by
    refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [unit_dir, mul_one, norm_smul, norm_inv, Real.norm_of_nonneg ρ0.le, ← hρ, inv_mul_cancel₀ ρ0.ne']
  have b1 := abs_le.mp (bn e₁)
  have b2 := abs_le.mp (bn e₂)
  have iv : ⟪Y, v⟫ = ρ * (h / 2 * (⟪ρ⁻¹ • Y, (e₁ : E)⟫ + ⟪ρ⁻¹ • Y, (e₂ : E)⟫)) := by
    rw [hv, inner_smul_right, inner_add_right, real_inner_smul_left, real_inner_smul_left]; field_simp
  have ylow : ρ - h ≤ ‖y‖ := by
    have := norm_sub_norm_le Y (-v)
    rw [sub_neg_eq_add, norm_neg, ← yv, ← hρ] at this; linarith
  have y0 : 0 < ‖y‖ := by linarith
  constructor
  · obtain ⟨A, hA⟩ : ∃ A, A = h / 2 * (⟪ρ⁻¹ • Y, (e₁ : E)⟫ + ⟪ρ⁻¹ • Y, (e₂ : E)⟫) := ⟨_, rfl⟩
    rw [← hA] at iv ⊢
    have A1 : -h ≤ A := by rw [hA]; nlinarith
    have hq : 0 ≤ h / ρ := by positivity
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [yv, norm_add_sq_real, iv, ← hρ]
    have h3 : ‖v‖ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (norm_nonneg _) nv 2
    have h4 : ρ * (h / ρ) = h := by field_simp
    nlinarith [sq_nonneg (A + h / ρ)]
  · have key : ‖‖y‖⁻¹ • y - ρ⁻¹ • Y‖ ≤ 2 * h / ρ := by
      have e : ‖y‖⁻¹ • y - ρ⁻¹ • Y = (‖y‖⁻¹ - ρ⁻¹) • y + ρ⁻¹ • v := by rw [yv]; module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg ρ0.le]
      have h5 : ‖‖y‖⁻¹ - ρ⁻¹‖ * ‖y‖ ≤ h / ρ := by
        have e2 : (‖y‖⁻¹ - ρ⁻¹) * ‖y‖ = (ρ - ‖y‖) / ρ := by field_simp
        rw [← Real.norm_of_nonneg y0.le, ← norm_mul, Real.norm_of_nonneg y0.le, e2, norm_div, Real.norm_of_nonneg ρ0.le]
        gcongr
        have := abs_norm_sub_norm_le Y y
        rw [← hρ, yv, sub_add_cancel_left, norm_neg] at this
        rw [Real.norm_eq_abs, yv]; exact this.trans nv
      have h6 : ρ⁻¹ * ‖v‖ ≤ h / ρ := by rw [inv_mul_eq_div]; gcongr
      have : 2 * h / ρ = h / ρ + h / ρ := by ring
      linarith
    have e3 : ⟪y, (e₂ : E)⟫ / ‖y‖ - ⟪ρ⁻¹ • Y, (e₂ : E)⟫ = ⟪‖y‖⁻¹ • y - ρ⁻¹ • Y, (e₂ : E)⟫ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, div_eq_inv_mul]
    rw [e3]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [n2, mul_one]; exact key

theorem cos_le (Y : E) (u : Dir E) : |⟪Y, (u : E)⟫ / ‖Y‖| ≤ 1 := by
  rw [abs_div, abs_norm]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  have := abs_real_inner_le_norm Y (u : E)
  rwa [unit_dir, mul_one] at this

theorem LL_step {C₂ : ℝ} (hC : 0 ≤ C₂) {Y : E} {e₁ e₂ : Dir E} {h : ℝ} (hY : 4 ≤ ‖Y‖) (h0 : 0 < h) (h1 : h ≤ 1) :
    LL C₂ (Y + (h / 2) • (e₁ : E) + (h / 2) • (e₂ : E)) e₂ ≤
      ‖Y‖ + h / 2 * (⟪‖Y‖⁻¹ • Y, (e₁ : E)⟫ + ⟪‖Y‖⁻¹ • Y, (e₂ : E)⟫) + C₂ * ph ⟪‖Y‖⁻¹ • Y, (e₂ : E)⟫ +
        (6 * C₂ + 1) * (h / ‖Y‖) := by
  obtain ⟨g1, g2⟩ := geom (e₁ := e₁) (e₂ := e₂) hY h0 h1
  have c1 := cos_le (Y + (h / 2) • (e₁ : E) + (h / 2) • (e₂ : E)) e₂
  have c2 : ⟪‖Y‖⁻¹ • Y, (e₂ : E)⟫ ≤ 1 := by
    have := cos_le Y e₂
    rw [real_inner_smul_left, ← div_eq_inv_mul]; exact (le_abs_self _).trans this
  have h3 := (le_abs_self _).trans (ph_lip c2 ((le_abs_self _).trans c1))
  have h4 : ph (⟪Y + (h / 2) • (e₁ : E) + (h / 2) • (e₂ : E), (e₂ : E)⟫ / ‖Y + (h / 2) • (e₁ : E) + (h / 2) • (e₂ : E)‖) ≤
      ph ⟪‖Y‖⁻¹ • Y, (e₂ : E)⟫ + 6 * (h / ‖Y‖) := by
    have : 2 * h / ‖Y‖ = 2 * (h / ‖Y‖) := by ring
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hC
  unfold LL; linarith

end geom

/-! ### The increment without noise -/

/-- The increment of `LL` when the cosine after the kick is `τ` and the refresh multiplies it by `ρ₀`. -/
noncomputable def Bf (h ρ₀ C₂ t q τ : ℝ) : ℝ := h / 2 * (1 + ρ₀) * τ + C₂ * (ph (ρ₀ * τ) - ph t) + q

section Bf
variable {h ρ₀ C₂ t q τ x γn m : ℝ}

theorem Bf_up (h0 : 0 < h) (r0 : 0 < ρ₀) (r1 : ρ₀ ≤ 1) (hC : 0 ≤ C₂) (hq : q ≤ h / 16) (t1 : 1 / 2 ≤ t) (τ1 : τ ≤ 1)
    (hm : 0 ≤ m) (m1 : m ≤ 1 / 4) (hτ : τ ≤ t - m) (hCm : 2 * h ≤ C₂ * m) : Bf h ρ₀ C₂ t q τ ≤ -(h / 8) := by
  have a1 : ρ₀ * τ ≤ t - m := by
    rcases le_total 0 τ with h | h
    · have : ρ₀ * τ ≤ 1 * τ := by gcongr
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos r0.le h; linarith
  have a2 : ph (ρ₀ * τ) - ph t ≤ -m := by
    have h2 := ph_mono a1
    rw [ph_of_nonneg (by linarith : -(1 / 2) ≤ t - m)] at h2
    rw [ph_of_nonneg (by linarith : -(1 / 2) ≤ t)]
    nlinarith [mul_nonneg hm (by linarith : 0 ≤ t - 1 / 2), mul_nonneg hm (by linarith : 0 ≤ 1 / 4 - m)]
  have a3 : h / 2 * (1 + ρ₀) * τ ≤ h := by
    have : (1 + ρ₀) * τ ≤ 2 := by nlinarith
    nlinarith
  have a4 := mul_le_mul_of_nonneg_left a2 hC
  unfold Bf; linarith

theorem Bf_mid (h0 : 0 < h) (r1 : ρ₀ ≤ 1) (hr : 1 - x ≤ ρ₀) (hx : x ≤ 1 / 2) (hC : 0 ≤ C₂) (hq : q ≤ h / 16)
    (t2 : t ≤ 1 / 2) (τ0 : -1 ≤ τ) (τ1 : τ ≤ 1) (hm : 0 ≤ m) (m1 : m ≤ 1 / 9) (hxm : x ≤ m / 2)
    (hτ : τ ≤ t - m) (hCm : 6 * h ≤ C₂ * m) : Bf h ρ₀ C₂ t q τ ≤ -(h / 8) := by
  have a0 : (1 - ρ₀) * (-τ) ≤ (1 - ρ₀) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have a1 : ρ₀ * τ ≤ t - m / 2 := by linarith
  have h2 := ph_mono a1
  rcases le_or_gt (-(1 / 4)) t with ht | ht
  · have a2 : ph (ρ₀ * τ) - ph t ≤ -(m / 8) := by
      rw [ph_of_nonneg (by linarith : -(1 / 2) ≤ t - m / 2)] at h2
      rw [ph_of_nonneg (by linarith : -(1 / 2) ≤ t)]
      nlinarith [mul_nonneg hm (by linarith : 0 ≤ t + 1 / 4), mul_nonneg hm (by linarith : 0 ≤ 1 / 9 - m)]
    have a3 : h / 2 * (1 + ρ₀) * τ ≤ h / 2 := by
      have : (1 + ρ₀) * τ ≤ 1 := by
        rcases le_total 0 τ with h | h
        · have : (1 + ρ₀) * τ ≤ 2 * τ := by gcongr; linarith
          linarith
        · have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 + ρ₀) h; linarith
      nlinarith
    have a4 := mul_le_mul_of_nonneg_left a2 hC
    unfold Bf; linarith
  · have a2 : ph (ρ₀ * τ) - ph t ≤ 0 := by have := ph_mono (by linarith : t - m / 2 ≤ t); linarith
    have a3 : (1 + ρ₀) * τ ≤ -(3 / 8) := by nlinarith
    have a4 := mul_nonpos_of_nonneg_of_nonpos hC a2
    have a5 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ h / 2)
    unfold Bf; linarith

theorem Bf_down (h0 : 0 < h) (hr : 1 - x ≤ ρ₀) (hx : x ≤ 1 / 2) (x0 : 0 ≤ x) (hC : 0 ≤ C₂) (hq : q ≤ h / 16)
    (hτ : τ ≤ -(1 / 2)) (hCx : C₂ * x ^ 2 ≤ h / 4) : Bf h ρ₀ C₂ t q τ ≤ -(h / 8) := by
  have a1 : ρ₀ * τ ≤ -(1 / 2) + x / 2 := by nlinarith
  have a2 : ph (ρ₀ * τ) ≤ x ^ 2 / 4 := by
    refine (ph_mono a1).trans (le_of_eq ?_)
    rw [ph_of_nonneg (by linarith)]; ring
  have a3 : (1 + ρ₀) * τ ≤ -(3 / 4) := by nlinarith
  have a4 := mul_le_mul_of_nonneg_left (by linarith [ph_nonneg t] : ph (ρ₀ * τ) - ph t ≤ x ^ 2 / 4) hC
  have a5 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ h / 2)
  unfold Bf; linarith

theorem Bf_le (h0 : 0 < h) (r0 : 0 < ρ₀) (r1 : ρ₀ ≤ 1) (hC : 0 ≤ C₂) (hq : q ≤ h / 16) (τ1 : τ ≤ 1) :
    Bf h ρ₀ C₂ t q τ ≤ 2 * h + 9 / 4 * C₂ := by
  have a1 : ρ₀ * τ ≤ 1 := by nlinarith
  have a2 : ph (ρ₀ * τ) - ph t ≤ 9 / 4 := by linarith [ph_le a1, ph_nonneg t]
  have a3 : (1 + ρ₀) * τ ≤ 2 := by nlinarith
  have a4 := mul_le_mul_of_nonneg_left a2 hC
  have a5 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ h / 2)
  unfold Bf; linarith

/-- The increment after a large kick when the direction points away from the origin. -/
theorem Bf_big {n g N : ℝ} (h0 : 0 < h) (r0 : 0 < ρ₀) (r1 : ρ₀ ≤ 1) (hC : 0 ≤ C₂) (hq : q ≤ h / 16) (t1 : 1 / 2 ≤ t)
    (t2 : t ≤ 1) (τ1 : τ ≤ 1) (hn : 0 ≤ n) (hn1 : n ≤ 1 / 1024) (hg : 0 ≤ g) (gN : g ≤ N) (nN : n ≤ N)
    (hτ : τ ≤ t - n / 16 + 5000 * g) :
    Bf h ρ₀ C₂ t q τ ≤ 2 * h - C₂ / 8 * n + 15000 * C₂ * g + C₂ * (6 * 10 ^ 7) * N ^ 2 := by
  have a1 : ρ₀ * τ ≤ t - n / 16 + 5000 * g := by
    rcases le_total 0 τ with h | h
    · have : ρ₀ * τ ≤ 1 * τ := by gcongr
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos r0.le h; linarith
  have a2 : ph (ρ₀ * τ) - ph t ≤ -(n / 8) + 15000 * g + 6 * 10 ^ 7 * N ^ 2 := by
    have h2 := ph_mono a1
    rw [ph_of_nonneg (by linarith : -(1 / 2) ≤ t - n / 16 + 5000 * g)] at h2
    rw [ph_of_nonneg (by linarith : -(1 / 2) ≤ t)]
    have g2 : g ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hg gN 2
    have n2 : n ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hn nN 2
    have e : (t - n / 16 + 5000 * g + 1 / 2) ^ 2 - (t + 1 / 2) ^ 2 =
        (2 * t + 1) * (-(n / 16)) + (2 * t + 1) * (5000 * g) + (-(n / 16) + 5000 * g) ^ 2 := by ring
    have k1 : (2 * t + 1) * (-(n / 16)) ≤ -(n / 8) := by nlinarith
    have k2 : (2 * t + 1) * (5000 * g) ≤ 15000 * g := by nlinarith
    have k3 : (-(n / 16) + 5000 * g) ^ 2 ≤ 6 * 10 ^ 7 * N ^ 2 := by nlinarith [sq_nonneg (n / 16 + 5000 * g)]
    linarith
  have a3 : (1 + ρ₀) * τ ≤ 2 := by nlinarith
  have a4 := mul_le_mul_of_nonneg_left a2 hC
  have a5 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ h / 2)
  unfold Bf; linarith

end Bf

/-! ### The exponential weight -/

theorem cosh_tangent (a b : ℝ) : cosh a + (b - a) * sinh a ≤ cosh b := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = b - a := ⟨_, rfl⟩
  have e : cosh b = cosh a * cosh δ + sinh a * sinh δ := by rw [← cosh_add, hδ]; congr 1; ring
  have c0 := cosh_pos a
  have k1 : sinh a ≤ cosh a := (sinh_lt_cosh a).le
  have k2 : -cosh a ≤ sinh a := by have := exp_pos a; rw [← cosh_add_sinh] at this; linarith
  have d1 : 1 - δ ≤ cosh δ - sinh δ := by rw [cosh_sub_sinh]; linarith [add_one_le_exp (-δ)]
  have d2 : 1 + δ ≤ cosh δ + sinh δ := by rw [cosh_add_sinh]; linarith [add_one_le_exp δ]
  have key : |sinh a * (sinh δ - δ)| ≤ cosh a * (cosh δ - 1) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨k2, k1⟩) (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) c0.le
  rw [e, ← hδ]; linarith [(abs_le.mp key).1]

theorem cosh_add_le {p B : ℝ} (hB : 0 ≤ B) : cosh (p + B) ≤ exp B * cosh p := by
  rw [cosh_eq, cosh_eq, neg_add, exp_add, exp_add]
  have h1 : exp (-B) ≤ exp B := exp_le_exp.mpr (by linarith)
  have := mul_le_mul_of_nonneg_left h1 (exp_pos (-p)).le
  linarith

/-- Second-order bound for `cosh (y₊)` under an increment that is bounded above. -/
theorem cosh_step {y x X B : ℝ} (h1 : x ≤ X) (h2 : x ≤ B) (hB : 0 ≤ B) :
    cosh (max (y + x) 0) ≤ cosh (max y 0) + sinh (max y 0) * X + 2 * exp B * cosh (max y 0) * X ^ 2 := by
  obtain ⟨z, hz⟩ : ∃ z, z = min X B := ⟨_, rfl⟩
  have z1 : x ≤ z := by rw [hz]; exact le_min h1 h2
  have z2 : z ≤ B := by rw [hz]; exact min_le_right _ _
  have z3 : z ≤ X := by rw [hz]; exact min_le_left _ _
  have z4 : z ^ 2 ≤ X ^ 2 := by
    rcases min_choice X B with h | h
    · rw [hz, h]
    · rw [hz, h]; rw [h] at hz; exact pow_le_pow_left₀ hB (hz ▸ z3) 2
  obtain ⟨p, hp⟩ : ∃ p, p = max y 0 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = max (y + z) 0 := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by rw [hp]; exact le_max_right _ _
  have p0' : 0 ≤ p' := by rw [hp']; exact le_max_right _ _
  have c0 := cosh_pos p
  have s0 : 0 ≤ sinh p := sinh_nonneg_iff.mpr p0
  have eB : 1 ≤ exp B := one_le_exp hB
  have mono : cosh (max (y + x) 0) ≤ cosh p' := by
    rw [hp']; exact cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]; exact max_le_max (by linarith) le_rfl)
  have dz : |p' - p| ≤ |z| := by
    rw [hp, hp']; refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_); congr 1; ring
  have dz2 : (p' - p) ^ 2 ≤ z ^ 2 := by rw [← sq_abs, ← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg _) dz 2
  have pB : p' ≤ p + B := by
    rw [hp, hp']; refine max_le ?_ (add_nonneg (le_max_right _ _) hB); linarith [le_max_left y 0]
  have cm : ∀ r, 0 ≤ r → r ≤ p + B → cosh r ≤ exp B * cosh p := fun r r0 hr =>
    (cosh_le_cosh.mpr (by rw [abs_of_nonneg r0, abs_of_nonneg (by linarith)]; exact hr)).trans (cosh_add_le hB)
  have t1 : (p' - p) * (sinh p' - sinh p) ≤ z ^ 2 * (exp B * cosh p) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right dz2 (by positivity))
    rcases le_total p p' with h | h
    · have := mul_le_mul_of_nonneg_left ((sinh_sub_le p0 h).trans (mul_le_mul_of_nonneg_left (cm p' p0' pB) (sub_nonneg.mpr h)))
        (sub_nonneg.mpr h)
      linarith
    · have := mul_le_mul_of_nonneg_left ((sinh_sub_le p0' h).trans (mul_le_mul_of_nonneg_left (cm p p0 (by linarith))
        (sub_nonneg.mpr h))) (sub_nonneg.mpr h)
      linarith
  have t2 : (p' - p) * sinh p ≤ z * sinh p + z ^ 2 * cosh p := by
    have q0 : 0 ≤ z ^ 2 * cosh p := by positivity
    rcases le_total y 0 with h | h
    · have : p = 0 := by rw [hp, max_eq_right h]
      rw [this, sinh_zero]; simp; positivity
    · have py : p = y := by rw [hp, max_eq_left h]
      rcases le_total 0 (y + z) with h' | h'
      · have : p' - p = z := by rw [hp', max_eq_left h', py]; ring
        rw [this]; linarith
      · have e : p' = 0 := by rw [hp', max_eq_right h']
        have hs : sinh p ≤ p * cosh p := by have := sinh_sub_le le_rfl p0; simpa using this
        have h3 : (-y - z) * sinh p ≤ -z * (-z * cosh p) := by
          refine mul_le_mul (by linarith) (hs.trans ?_) s0 (by linarith)
          exact mul_le_mul_of_nonneg_right (by linarith) c0.le
        rw [e, zero_sub, py] at *; linarith
  have t3 := cosh_tangent p' p
  have t4 : z * sinh p ≤ X * sinh p := mul_le_mul_of_nonneg_right z3 s0
  have t5 : z ^ 2 * cosh p ≤ z ^ 2 * (exp B * cosh p) := by gcongr; exact le_mul_of_one_le_left c0.le eB
  have t6 : z ^ 2 * (exp B * cosh p) ≤ X ^ 2 * (exp B * cosh p) := by gcongr
  rw [← hp]; linarith

end RTS.DstarRadial
