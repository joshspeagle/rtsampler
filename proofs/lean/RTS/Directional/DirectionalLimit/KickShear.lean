import RTS.Dynamics.Step.RayTracer

/-!
# The shear of a kick (paper: `thm:aniso`)

A kick map sends a field-times-arc vector `w` and a direction `u` to a new direction. It has shear `λ`
when it agrees with `u + P_u w - ½ |P_u w|² u - λ (u·w) P_u w` up to `C |w|³`. The exact hyperbolic kick
has shear `½`, the normalization of `u + P_u w` has shear `0`, and the normalization of `u + w` has
shear `1`.
-/

open Real Set Metric MeasureTheory
open scoped RealInnerProductSpace

namespace RTS.AnisoKick

open Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The tangent part `P_u w`. -/
noncomputable def proj (u w : E) : E := w - ⟪u, w⟫ • u

/-- The quadratic part `Q_λ(u; w)` of a kick. -/
noncomputable def quad (lam : ℝ) (u w : E) : E :=
  -(‖proj u w‖ ^ 2 / 2) • u - (lam * ⟪u, w⟫) • proj u w

/-- A kick map of shear `λ`. -/
def IsShear (lam : ℝ) (κ : E → Dir E → Dir E) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ w u, ‖(κ w u : E) - u - proj (u : E) w - quad lam (u : E) w‖ ≤ C * ‖w‖ ^ 3

section basic
variable {u : E}

theorem inner_proj (hu : ‖u‖ = 1) (w : E) : ⟪u, proj u w⟫ = 0 := by
  have : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  rw [proj, inner_sub_right, real_inner_smul_right, this]; ring

theorem norm_proj_sq (hu : ‖u‖ = 1) (w : E) : ‖proj u w‖ ^ 2 = ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2 := by
  have h := inner_proj hu w
  have e : ⟪proj u w, proj u w⟫ = ⟪w, w⟫ - ⟪u, w⟫ ^ 2 := by
    conv_lhs => rw [proj, inner_sub_left, real_inner_smul_left]
    rw [show w - ⟪u, w⟫ • u = proj u w from rfl, h, proj, inner_sub_right, real_inner_smul_right,
      real_inner_comm u w]
    ring
  rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e

theorem norm_proj_le (hu : ‖u‖ = 1) (w : E) : ‖proj u w‖ ≤ ‖w‖ := by
  have := norm_proj_sq hu w
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by nlinarith [sq_nonneg ⟪u, w⟫])

theorem abs_inner_le (hu : ‖u‖ = 1) (w : E) : |⟪u, w⟫| ≤ ‖w‖ := by
  simpa [hu] using abs_real_inner_le_norm u w

theorem norm_quad_le (lam : ℝ) (hu : ‖u‖ = 1) (w : E) : ‖quad lam u w‖ ≤ (1 / 2 + |lam|) * ‖w‖ ^ 2 := by
  have h1 := norm_proj_le hu w
  have h2 := abs_inner_le hu w
  calc ‖quad lam u w‖ ≤ ‖-(‖proj u w‖ ^ 2 / 2) • u‖ + ‖(lam * ⟪u, w⟫) • proj u w‖ := norm_sub_le _ _
    _ = ‖proj u w‖ ^ 2 / 2 + |lam| * |⟪u, w⟫| * ‖proj u w‖ := by
        rw [norm_smul, norm_smul, hu, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul,
          abs_of_nonneg (by positivity), mul_one]
    _ ≤ ‖w‖ ^ 2 / 2 + |lam| * ‖w‖ * ‖w‖ := by gcongr
    _ = _ := by ring

theorem proj_smul (a : ℝ) (u w : E) : proj u (a • w) = a • proj u w := by
  rw [proj, proj, real_inner_smul_right]; module

theorem proj_add (u w w' : E) : proj u (w + w') = proj u w + proj u w' := by
  rw [proj, proj, proj, inner_add_right]; module

theorem quad_smul (lam a : ℝ) (u w : E) : quad lam u (a • w) = a ^ 2 • quad lam u w := by
  rw [quad, quad, proj_smul, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  module

end basic

/-! ### The exact kick -/

/-- A mean value estimate with a power gained, for vector functions. -/
theorem gainV {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f p f' p' : ℝ → F} {t C : ℝ} (k : ℕ)
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hf : ∀ u, HasDerivAt f (f' u) u) (hp : ∀ u, HasDerivAt p (p' u) u)
    (h0 : f 0 = p 0) (hd : ∀ u ∈ Set.Icc 0 t, ‖f' u - p' u‖ ≤ C * u ^ k) :
    ‖f t - p t‖ ≤ C * t ^ (k + 1) := by
  have := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => f u - p u)
    (fun u _ => ((hf u).sub (hp u)).hasDerivWithinAt) (C := C * t ^ k) (fun u hu =>
      (hd u hu).trans (by have := hu.1; have := hu.2; gcongr))
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  simp only [h0, sub_self, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht] at this
  exact this.trans (le_of_eq (by ring))

theorem kick_taylor {e u : E} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖kick δ e u - (u + δ • (e - ⟪u, e⟫ • u) + (δ ^ 2 / 2) • ((2 * ⟪u, e⟫ ^ 2 - 1) • u - ⟪u, e⟫ • e))‖ ≤
      6 * δ ^ 3 := by
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪u, e⟫ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → E, g = fun t => kick t e u := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun t => ⟪g t, e⟫ := ⟨_, rfl⟩
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have g0 : g 0 = u := by rw [hg]; simp
  have b0 : b 0 = a := by rw [hb, ha]; simp only [g0]
  have ng : ∀ t, ‖g t‖ = 1 := fun t => by rw [hg]; exact norm_kick t he hu
  have b1 : ∀ t, |b t| ≤ 1 := fun t => by
    rw [hb]; simpa [ng t, he] using abs_real_inner_le_norm (g t) e
  have d0 : ∀ t, HasDerivAt g (e - b t • g t) t := fun t => by
    have := hasDerivAt_kick (e := e) (u := u) 1 t he hu
    simp only [mul_one, one_smul] at this
    rw [hb, hg]; exact this
  have db : ∀ t, HasDerivAt b (1 - b t ^ 2) t := fun t => by
    have := (d0 t).inner ℝ (hasDerivAt_const t e)
    rw [hb]
    refine this.congr_deriv ?_
    rw [inner_zero_right, zero_add, inner_sub_left, real_inner_smul_left, hee, hb]; ring
  -- the second derivative
  obtain ⟨g2, hg2⟩ : ∃ g2 : ℝ → E, g2 = fun t => (2 * b t ^ 2 - 1) • g t - b t • e := ⟨_, rfl⟩
  have d1 : ∀ t, HasDerivAt (fun t => e - b t • g t) (g2 t) t := fun t => by
    have := ((db t).smul (d0 t)).const_sub e
    refine this.congr_deriv ?_
    rw [hg2]; module
  have d2 : ∀ t, HasDerivAt g2 ((4 * b t * (1 - b t ^ 2)) • g t + (2 * b t ^ 2 - 1) • (e - b t • g t) -
      (1 - b t ^ 2) • e) t := fun t => by
    have h1 : HasDerivAt (fun t => 2 * b t ^ 2 - 1) (4 * b t * (1 - b t ^ 2)) t := by
      have := (((db t).pow 2).const_mul 2).sub_const 1
      refine this.congr_deriv ?_
      push_cast; ring
    have := (h1.smul (d0 t)).sub ((db t).smul_const e)
    rw [hg2]
    refine this.congr_deriv ?_
    module
  have n1 : ∀ t, ‖e - b t • g t‖ ≤ 1 := fun t => by
    have h1 := norm_proj_le (ng t) e
    rw [he] at h1
    have : proj (g t) e = e - b t • g t := by rw [proj, hb]
    rwa [this] at h1
  have sq1 : ∀ t, b t ^ 2 ≤ 1 := fun t => by
    have := b1 t; rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
  have n2 : ∀ t, ‖(4 * b t * (1 - b t ^ 2)) • g t + (2 * b t ^ 2 - 1) • (e - b t • g t) -
      (1 - b t ^ 2) • e‖ ≤ 6 := fun t => by
    have s0 := sq_nonneg (b t)
    have s1 := sq1 t
    have k1 : |1 - b t ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have k2 : |2 * b t ^ 2 - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ ‖(4 * b t * (1 - b t ^ 2)) • g t‖ + ‖(2 * b t ^ 2 - 1) • (e - b t • g t)‖ +
          ‖(1 - b t ^ 2) • e‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ = 4 * |b t| * |1 - b t ^ 2| + |2 * b t ^ 2 - 1| * ‖e - b t • g t‖ + |1 - b t ^ 2| := by
          rw [norm_smul, norm_smul, norm_smul, ng, he]
          simp only [Real.norm_eq_abs, abs_mul, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ 4 * 1 * 1 + 1 * 1 + 1 := by
          have := b1 t
          have := n1 t
          gcongr
      _ = 6 := by norm_num
  have lin : ∀ (v : E) (t : ℝ), HasDerivAt (fun t : ℝ => t • v) v t := fun v t => by
    simpa using (hasDerivAt_id t).smul_const v
  have hsq : ∀ (v : E) (t : ℝ), HasDerivAt (fun t : ℝ => (t ^ 2 / 2) • v) (t • v) t := fun v t => by
    have q : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_id t).pow 2).div_const 2
    exact q.smul_const v
  have s2 : ∀ t, 0 ≤ t → ‖g2 t - g2 0‖ ≤ 6 * t ^ 1 := fun t ht =>
    gainV (p := fun _ => g2 0) (p' := fun _ => 0) 0 ht (by norm_num) d2 (fun u => hasDerivAt_const u _) rfl
      fun u _ => by simpa using n2 u
  have s1 : ∀ t, 0 ≤ t → ‖(e - b t • g t) - (e - b 0 • g 0 + t • g2 0)‖ ≤ 6 * t ^ 2 := fun t ht =>
    gainV (f := fun t => e - b t • g t) (p := fun t => e - b 0 • g 0 + t • g2 0) (p' := fun _ => g2 0) 1 ht
      (by norm_num) d1 (fun u => (lin (g2 0) u).const_add _) (by simp) fun u hu => s2 u hu.1
  have s0 := gainV (f := g) (p := fun t => g 0 + t • (e - b 0 • g 0) + (t ^ 2 / 2) • g2 0)
    (p' := fun t => e - b 0 • g 0 + t • g2 0) 2 hδ (by norm_num : (0 : ℝ) ≤ 6) d0
    (fun u => ((lin (e - b 0 • g 0) u).const_add _).add (hsq (g2 0) u)) (by simp) fun u hu => s1 u hu.1
  have e2 : g2 0 = (2 * a ^ 2 - 1) • u - a • e := by rw [hg2]; simp only [b0, g0]
  simp only [e2, b0, g0] at s0
  rw [← ha]
  rw [hg] at s0
  exact s0

/-- The exact hyperbolic kick has shear `½`. -/
theorem shear_KK : IsShear (1 / 2) (KK (E := E)) := by
  refine ⟨6, by norm_num, fun w u => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp [KK_zero, proj, quad]
  have hu := norm_dir u
  obtain ⟨he, hs⟩ := polar hw
  have h := kick_taylor he hu (norm_nonneg w)
  set e := ‖w‖⁻¹ • w with e_def
  have h1 : ⟪(u : E), w⟫ = ‖w‖ * ⟪(u : E), e⟫ := by
    conv_lhs => rw [← hs]
    rw [real_inner_smul_right]
  have h2 : proj (u : E) w = ‖w‖ • (e - ⟪(u : E), e⟫ • (u : E)) := by
    rw [proj, h1, smul_sub, hs, smul_smul]
  have h3 : ‖proj (u : E) w‖ ^ 2 = ‖w‖ ^ 2 * (1 - ⟪(u : E), e⟫ ^ 2) := by
    rw [norm_proj_sq hu, h1]; ring
  have h4 : (KK w u : E) = kick ‖w‖ e u := rfl
  refine le_trans (le_of_eq ?_) h
  rw [h4, quad, h3, h1, h2]
  congr 1
  module

/-! ### Two normalizations -/

theorem norm_add_proj {u : E} (hu : ‖u‖ = 1) (w : E) : ‖u + proj u w‖ ^ 2 = 1 + ‖proj u w‖ ^ 2 := by
  rw [norm_add_sq_real, inner_proj hu, hu]; ring

theorem norm_add_proj_pos {u : E} (hu : ‖u‖ = 1) (w : E) : 1 ≤ ‖u + proj u w‖ := by
  have := norm_add_proj hu w
  by_contra h
  have h1 : ‖u + proj u w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) (not_le.mp h) two_ne_zero
  nlinarith [sq_nonneg ‖proj u w‖]

/-- The normalization of `u + P_u w`. -/
noncomputable def tanKick (w : E) (u : Dir E) : Dir E :=
  ⟨‖(u : E) + proj (u : E) w‖⁻¹ • ((u : E) + proj (u : E) w), by
    have := norm_add_proj_pos (norm_dir u) w
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]⟩

/-- The normalization of a tangent step of length `t = |p|`. -/
theorem tan_expansion {u p : E} (hu : ‖u‖ = 1) (hp : ⟪u, p⟫ = 0) :
    ‖‖u + p‖⁻¹ • (u + p) - u - p + (‖p‖ ^ 2 / 2) • u‖ ≤ 2 * ‖p‖ ^ 3 := by
  obtain ⟨R, hR⟩ : ∃ R, R = ‖u + p‖ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ‖p‖ := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht ▸ norm_nonneg _
  have R0 : 0 ≤ R := hR ▸ norm_nonneg _
  have h : R ^ 2 = 1 + t ^ 2 := by rw [hR, ht, norm_add_sq_real, hp, hu]; ring
  have R1 : 1 ≤ R := by nlinarith [sq_nonneg t]
  have e1 : (R - 1) * (R + 1) = t ^ 2 := by linear_combination h
  have b1 : R - 1 ≤ t ^ 2 / 2 := by nlinarith
  have b2 : R - 1 ≤ t := by nlinarith
  have k1 : |R⁻¹ - 1| ≤ t ^ 2 / 2 := by
    have : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ R1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have : 1 - R⁻¹ = (R - 1) * R⁻¹ := by field_simp
    rw [this]
    calc (R - 1) * R⁻¹ ≤ (R - 1) * 1 := by gcongr
      _ ≤ _ := by linarith
  have k2 : |R⁻¹ - 1 + t ^ 2 / 2| ≤ t ^ 3 := by
    have e : R⁻¹ - 1 + t ^ 2 / 2 = (R - 1) ^ 2 * ((R + 2) / (2 * R)) := by
      rw [← e1]; field_simp; ring
    have e2 : (R + 2) / (2 * R) ≤ 3 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have e3 : 0 ≤ (R + 2) / (2 * R) := by positivity
    rw [e, abs_of_nonneg (by positivity)]
    calc (R - 1) ^ 2 * ((R + 2) / (2 * R)) ≤ (R - 1) ^ 2 * (3 / 2) := by gcongr
      _ = (R - 1) * (R - 1) * (3 / 2) := by ring
      _ ≤ t * (t ^ 2 / 2) * (3 / 2) := by
          have : 0 ≤ R - 1 := by linarith
          gcongr
      _ ≤ t ^ 3 := by nlinarith [pow_nonneg t0 3]
  have e : R⁻¹ • (u + p) - u - p + (t ^ 2 / 2) • u = (R⁻¹ - 1 + t ^ 2 / 2) • u + (R⁻¹ - 1) • p := by
    module
  rw [← hR, ← ht, e]
  calc _ ≤ |R⁻¹ - 1 + t ^ 2 / 2| * ‖u‖ + |R⁻¹ - 1| * ‖p‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ t ^ 3 * 1 + t ^ 2 / 2 * t := by rw [hu, ← ht]; gcongr
    _ ≤ _ := by nlinarith [pow_nonneg t0 3]

/-- The normalization of `u + P_u w` has shear `0`. -/
theorem shear_tan : IsShear 0 (tanKick (E := E)) := by
  refine ⟨2, by norm_num, fun w u => ?_⟩
  have hu := norm_dir u
  have h := tan_expansion hu (inner_proj hu w)
  have e : ((tanKick w u : Dir E) : E) - u - proj (u : E) w - quad 0 (u : E) w =
      ‖(u : E) + proj (u : E) w‖⁻¹ • ((u : E) + proj (u : E) w) - u - proj (u : E) w +
        (‖proj (u : E) w‖ ^ 2 / 2) • (u : E) := by
    simp only [tanKick, quad]; module
  rw [e]
  refine h.trans ?_
  have := norm_proj_le hu w
  gcongr

/-- The normalization of `u + w`, with the value `u` when `u + w = 0`. -/
noncomputable def euKick (w : E) (u : Dir E) : Dir E :=
  open Classical in
  if h : (u : E) + w = 0 then u else
    ⟨‖(u : E) + w‖⁻¹ • ((u : E) + w), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem euKick_of_ne {w : E} {u : Dir E} (h : (u : E) + w ≠ 0) :
    (euKick w u : E) = ‖(u : E) + w‖⁻¹ • ((u : E) + w) := by simp [euKick, h]

/-- The normalization of `u + w` has shear `1`. -/
theorem shear_eu : IsShear 1 (euKick (E := E)) := by
  refine ⟨40, by norm_num, fun w u => ?_⟩
  have hu := norm_dir u
  have n1 := norm_proj_le hu w
  have a1 := abs_inner_le hu w
  have w0 := norm_nonneg w
  rcases le_total (1 / 2) ‖w‖ with hw | hw
  · -- far from zero
    have q := norm_quad_le 1 hu w
    rw [abs_one] at q
    have r := norm_dir (euKick w u)
    have c1 : 1 ≤ 8 * ‖w‖ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hw 3
      linarith
    have c2 : ‖w‖ ≤ 4 * ‖w‖ ^ 3 := by nlinarith [mul_nonneg w0 (sub_nonneg.mpr hw), mul_nonneg w0 w0]
    have c3 : ‖w‖ ^ 2 ≤ 2 * ‖w‖ ^ 3 := by nlinarith [mul_nonneg w0 w0]
    calc _ ≤ ‖(euKick w u : E)‖ + ‖(u : E)‖ + ‖proj (u : E) w‖ + ‖quad 1 (u : E) w‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _))
      _ ≤ 1 + 1 + ‖w‖ + (1 / 2 + 1) * ‖w‖ ^ 2 := by rw [r, hu]; gcongr
      _ ≤ _ := by linarith
  · -- near zero: a tangent step of length `|P_u w| / (1 + u·w)`
    obtain ⟨a, ha⟩ : ∃ a, a = ⟪(u : E), w⟫ := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = proj (u : E) w := ⟨_, rfl⟩
    rw [← ha] at a1
    rw [← hp] at n1
    have ab := abs_le.mp a1
    have pa : 1 / 2 ≤ 1 + a := by linarith [ab.1]
    have pa' : 0 < 1 + a := by linarith
    have ew : (u : E) + w = (1 + a) • ((u : E) + (1 + a)⁻¹ • p) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ pa'.ne', one_smul, hp, proj, ← ha]; module
    have op : ⟪(u : E), (1 + a)⁻¹ • p⟫ = 0 := by rw [real_inner_smul_right, hp, inner_proj hu, mul_zero]
    have nz : (u : E) + (1 + a)⁻¹ • p ≠ 0 := fun h => by
      have h2 : ‖(u : E) + (1 + a)⁻¹ • p‖ ^ 2 = 1 + ‖(1 + a)⁻¹ • p‖ ^ 2 := by
        rw [norm_add_sq_real, op, hu]; ring
      rw [h, norm_zero] at h2
      nlinarith [sq_nonneg ‖(1 + a)⁻¹ • p‖]
    have nw : (u : E) + w ≠ 0 := by rw [ew]; exact smul_ne_zero pa'.ne' nz
    have ek : (euKick w u : E) = ‖(u : E) + (1 + a)⁻¹ • p‖⁻¹ • ((u : E) + (1 + a)⁻¹ • p) := by
      rw [euKick_of_ne nw, ew, norm_smul, Real.norm_of_nonneg pa'.le, mul_inv, smul_smul]
      congr 1; field_simp
    have h := tan_expansion hu op
    rw [← ek] at h
    have i1 : (1 + a)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ pa' (by norm_num)]; linarith
    have i0 : 0 ≤ (1 + a)⁻¹ := by positivity
    have np : ‖(1 + a)⁻¹ • p‖ = (1 + a)⁻¹ * ‖p‖ := by rw [norm_smul, Real.norm_of_nonneg i0]
    have e : (euKick w u : E) - u - proj (u : E) w - quad 1 (u : E) w =
        ((euKick w u : E) - u - (1 + a)⁻¹ • p + (‖(1 + a)⁻¹ • p‖ ^ 2 / 2) • (u : E)) +
          (a ^ 2 * (1 + a)⁻¹) • p + (‖p‖ ^ 2 / 2 * (1 - (1 + a)⁻¹ ^ 2)) • (u : E) := by
      rw [np, quad, ← hp, ← ha]
      have : a ^ 2 * (1 + a)⁻¹ = (1 + a)⁻¹ - 1 + a := by field_simp; ring
      rw [this]; module
    have b3 : |1 - (1 + a)⁻¹ ^ 2| ≤ 10 * ‖w‖ := by
      have : 1 - (1 + a)⁻¹ ^ 2 = a * ((2 + a) * (1 + a)⁻¹ ^ 2) := by field_simp; ring
      rw [this, abs_mul]
      have h1 : |(2 + a) * (1 + a)⁻¹ ^ 2| ≤ 10 := by
        rw [abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
        calc (2 + a) * (1 + a)⁻¹ ^ 2 ≤ (5 / 2) * 2 ^ 2 := by gcongr; linarith [ab.2]
          _ = 10 := by norm_num
      calc _ ≤ ‖w‖ * 10 := by gcongr
        _ = _ := by ring
    have a2 : a ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs a]; gcongr
    rw [e]
    calc _ ≤ 2 * ((1 + a)⁻¹ * ‖p‖) ^ 3 + a ^ 2 * (1 + a)⁻¹ * ‖p‖ +
          ‖p‖ ^ 2 / 2 * |1 - (1 + a)⁻¹ ^ 2| * ‖(u : E)‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          · refine (norm_add_le _ _).trans ?_
            gcongr
            · rw [← np]; exact h
            · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 2 * (2 * ‖w‖) ^ 3 + ‖w‖ ^ 2 * 2 * ‖w‖ + ‖w‖ ^ 2 / 2 * (10 * ‖w‖) * 1 := by rw [hu]; gcongr
      _ ≤ _ := by nlinarith [pow_nonneg w0 3]

/-! ### Consequences -/

theorem IsShear.near {lam : ℝ} {κ : E → Dir E → Dir E} (h : IsShear lam κ) :
    ∃ L, 0 ≤ L ∧ ∀ w u, ‖(κ w u : E) - u‖ ≤ L * ‖w‖ := by
  obtain ⟨C, C0, hC⟩ := h
  refine ⟨C + 2 + |lam|, by positivity, fun w u => ?_⟩
  have hu := norm_dir u
  have w0 := norm_nonneg w
  rcases le_total 1 ‖w‖ with hw | hw
  · calc _ ≤ ‖(κ w u : E)‖ + ‖(u : E)‖ := norm_sub_le _ _
      _ = 2 * 1 := by rw [norm_dir, hu]; norm_num
      _ ≤ (C + 2 + |lam|) * ‖w‖ := by
          have := abs_nonneg lam
          gcongr; linarith
  · have h1 := hC w u
    have h2 := norm_proj_le hu w
    have h3 := norm_quad_le lam hu w
    have e : (κ w u : E) - u = ((κ w u : E) - u - proj (u : E) w - quad lam (u : E) w) +
        proj (u : E) w + quad lam (u : E) w := by abel
    rw [e]
    have k2 : ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith
    have k3 : ‖w‖ ^ 3 ≤ ‖w‖ := by nlinarith [mul_nonneg w0 w0]
    calc _ ≤ C * ‖w‖ ^ 3 + ‖w‖ + (1 / 2 + |lam|) * ‖w‖ ^ 2 :=
          (norm_add_le _ _).trans (by gcongr; exact (norm_add_le _ _).trans (by gcongr))
      _ ≤ C * ‖w‖ + ‖w‖ + (1 / 2 + |lam|) * ‖w‖ := by gcongr
      _ ≤ _ := by nlinarith [abs_nonneg lam]

theorem quad_sub_le (lam : ℝ) {u : E} (hu : ‖u‖ = 1) (w w' : E) :
    ‖quad lam u w - quad lam u w'‖ ≤ (1 / 2 + |lam|) * ‖w - w'‖ * (‖w‖ + ‖w'‖) := by
  have e1 : ‖proj u w‖ ^ 2 - ‖proj u w'‖ ^ 2 = ⟪proj u (w - w'), proj u w + proj u w'⟫ := by
    have : proj u (w - w') = proj u w - proj u w' := by
      rw [sub_eq_add_neg, proj_add, ← neg_one_smul ℝ w', proj_smul]; module
    rw [this, inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm (proj u w) (proj u w')]
    ring
  have e2 : quad lam u w - quad lam u w' = -((‖proj u w‖ ^ 2 - ‖proj u w'‖ ^ 2) / 2) • u -
      (lam * ⟪u, w - w'⟫) • proj u w - (lam * ⟪u, w'⟫) • proj u (w - w') := by
    have : proj u (w - w') = proj u w - proj u w' := by
      rw [sub_eq_add_neg, proj_add, ← neg_one_smul ℝ w', proj_smul]; module
    rw [this, quad, quad, inner_sub_right]; module
  have n1 := norm_proj_le hu w
  have n2 := norm_proj_le hu w'
  have n3 := norm_proj_le hu (w - w')
  have a1 := abs_inner_le hu (w - w')
  have a2 := abs_inner_le hu w'
  have k1 : |‖proj u w‖ ^ 2 - ‖proj u w'‖ ^ 2| ≤ ‖w - w'‖ * (‖w‖ + ‖w'‖) := by
    rw [e1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    gcongr
    exact (norm_add_le _ _).trans (by gcongr)
  rw [e2]
  calc _ ≤ |‖proj u w‖ ^ 2 - ‖proj u w'‖ ^ 2| / 2 * ‖u‖ + |lam| * |⟪u, w - w'⟫| * ‖proj u w‖ +
        |lam| * |⟪u, w'⟫| * ‖proj u (w - w')‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        · refine (norm_sub_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_div, abs_two, abs_mul]
        · rw [norm_smul, Real.norm_eq_abs, abs_mul]
    _ ≤ ‖w - w'‖ * (‖w‖ + ‖w'‖) / 2 * 1 + |lam| * ‖w - w'‖ * ‖w‖ + |lam| * ‖w'‖ * ‖w - w'‖ := by
        rw [hu]; gcongr
    _ = _ := by ring

section meas
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem measurable_tan : Measurable fun p : E × Dir E => tanKick p.1 p.2 := by
  refine Measurable.subtype_mk ?_
  unfold proj; fun_prop

theorem measurable_eu : Measurable fun p : E × Dir E => euKick p.1 p.2 := by
  classical
  have hs : MeasurableSet {p : E × Dir E | (p.2 : E) + p.1 = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have h1 : Measurable fun p : E × Dir E => ((euKick p.1 p.2 : Dir E) : E) := by
    have : (fun p : E × Dir E => ((euKick p.1 p.2 : Dir E) : E)) =
        fun p => if (p.2 : E) + p.1 = 0 then (p.2 : E) else ‖(p.2 : E) + p.1‖⁻¹ • ((p.2 : E) + p.1) := by
      funext p
      by_cases h : (p.2 : E) + p.1 = 0 <;> simp [euKick, h]
    rw [this]
    exact Measurable.ite hs (by fun_prop) (by fun_prop)
  exact h1.subtype_mk (h := fun p => (euKick p.1 p.2).2)

end meas

end RTS.AnisoKick
