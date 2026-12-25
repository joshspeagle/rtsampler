import RTS.Directional.DirectionalLimit.KickShear
/-!
# The kick to third order (paper: `thm:langevin-general`)

`kick_four` is the Taylor expansion of the kick to third order in the rapidity, with a remainder of fourth order that holds for every rapidity.
For the rapidity vector `w` the terms are `proj u w`, `qua u w` and `cub u w` (`KK_four`). In the ray tracer `w = a + b` with the score part `a`
and the noise part `b`. `split` collects the terms: everything that contains `b` an odd number of times and `a` at most once is written out,
and the rest is of the order `|a|² + |a| |b|² + |b|⁴`.
-/
open Real Set Metric
open scoped RealInnerProductSpace

namespace RTS.GelKick
open Sampler AnisoKick

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The kick to third order in the rapidity.** -/
theorem kick_four {e u : E} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖kick δ e u - (u + δ • (e - ⟪u, e⟫ • u) + (δ ^ 2 / 2) • ((2 * ⟪u, e⟫ ^ 2 - 1) • u - ⟪u, e⟫ • e) +
      (δ ^ 3 / 6) • ((5 * ⟪u, e⟫ - 6 * ⟪u, e⟫ ^ 3) • u + (3 * ⟪u, e⟫ ^ 2 - 2) • e))‖ ≤ 24 * δ ^ 4 := by
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪u, e⟫ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → E, g = fun t => kick t e u := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun t => ⟪g t, e⟫ := ⟨_, rfl⟩
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have g0 : g 0 = u := by rw [hg]; simp
  have b0 : b 0 = a := by rw [hb, ha]; simp only [g0]
  have ng : ∀ t, ‖g t‖ = 1 := fun t => by rw [hg]; exact norm_kick t he hu
  have b1 : ∀ t, |b t| ≤ 1 := fun t => by rw [hb]; simpa [ng t, he] using abs_real_inner_le_norm (g t) e
  have d0 : ∀ t, HasDerivAt g (e - b t • g t) t := fun t => by
    have := hasDerivAt_kick (e := e) (u := u) 1 t he hu
    simp only [mul_one, one_smul] at this
    rw [hb, hg]; exact this
  have db : ∀ t, HasDerivAt b (1 - b t ^ 2) t := fun t => by
    have := (d0 t).inner ℝ (hasDerivAt_const t e)
    rw [hb]
    refine this.congr_deriv ?_
    rw [inner_zero_right, zero_add, inner_sub_left, real_inner_smul_left, hee, hb]; ring
  -- the second and the third derivative
  obtain ⟨g2, hg2⟩ : ∃ g2 : ℝ → E, g2 = fun t => (2 * b t ^ 2 - 1) • g t - b t • e := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g3 : ℝ → E, g3 = fun t => (5 * b t - 6 * b t ^ 3) • g t + (3 * b t ^ 2 - 2) • e := ⟨_, rfl⟩
  have d1 : ∀ t, HasDerivAt (fun t => e - b t • g t) (g2 t) t := fun t => by
    refine (((db t).smul (d0 t)).const_sub e).congr_deriv ?_
    rw [hg2]; module
  have d2 : ∀ t, HasDerivAt g2 (g3 t) t := fun t => by
    have h1 : HasDerivAt (fun t => 2 * b t ^ 2 - 1) (4 * b t * (1 - b t ^ 2)) t := by
      refine ((((db t).pow 2).const_mul 2).sub_const 1).congr_deriv ?_
      push_cast; ring
    have := (h1.smul (d0 t)).sub ((db t).smul_const e)
    rw [hg2]
    refine this.congr_deriv ?_
    rw [hg3]; module
  have d3 : ∀ t, HasDerivAt g3 (((5 - 18 * b t ^ 2) * (1 - b t ^ 2)) • g t + (5 * b t - 6 * b t ^ 3) • (e - b t • g t) +
      (6 * b t * (1 - b t ^ 2)) • e) t := fun t => by
    have h1 : HasDerivAt (fun t => 5 * b t - 6 * b t ^ 3) ((5 - 18 * b t ^ 2) * (1 - b t ^ 2)) t := by
      refine (((db t).const_mul 5).sub (((db t).pow 3).const_mul 6)).congr_deriv ?_
      push_cast; ring
    have h2 : HasDerivAt (fun t => 3 * b t ^ 2 - 2) (6 * b t * (1 - b t ^ 2)) t := by
      refine ((((db t).pow 2).const_mul 3).sub_const 2).congr_deriv ?_
      push_cast; ring
    have := (h1.smul (d0 t)).add (h2.smul_const e)
    rw [hg3]
    refine this.congr_deriv ?_
    module
  have n1 : ∀ t, ‖e - b t • g t‖ ≤ 1 := fun t => by
    have h1 := norm_proj_le (ng t) e
    rw [he] at h1
    have : proj (g t) e = e - b t • g t := by rw [proj, hb]
    rwa [this] at h1
  have n3 : ∀ t, ‖((5 - 18 * b t ^ 2) * (1 - b t ^ 2)) • g t + (5 * b t - 6 * b t ^ 3) • (e - b t • g t) +
      (6 * b t * (1 - b t ^ 2)) • e‖ ≤ 24 := fun t => by
    have s1 : b t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (b1 t)
    have s0 := sq_nonneg (b t)
    have k0 : |1 - b t ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have k1 : |5 - 18 * b t ^ 2| ≤ 13 := by rw [abs_le]; constructor <;> linarith
    have k2 : |5 - 6 * b t ^ 2| ≤ 5 := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ ‖((5 - 18 * b t ^ 2) * (1 - b t ^ 2)) • g t‖ + ‖(5 * b t - 6 * b t ^ 3) • (e - b t • g t)‖ +
          ‖(6 * b t * (1 - b t ^ 2)) • e‖ := norm_add₃_le
      _ = |5 - 18 * b t ^ 2| * |1 - b t ^ 2| + |b t| * |5 - 6 * b t ^ 2| * ‖e - b t • g t‖ + 6 * |b t| * |1 - b t ^ 2| := by
          rw [norm_smul, norm_smul, norm_smul, ng, he, show 5 * b t - 6 * b t ^ 3 = b t * (5 - 6 * b t ^ 2) by ring]
          simp only [Real.norm_eq_abs, abs_mul, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      _ ≤ 13 * 1 + 1 * 5 * 1 + 6 * 1 * 1 := by
          have := b1 t
          have := n1 t
          gcongr
      _ = 24 := by norm_num
  have lin : ∀ (v : E) (t : ℝ), HasDerivAt (fun t : ℝ => t • v) v t := fun v t => by
    simpa using (hasDerivAt_id t).smul_const v
  have hsq : ∀ (v : E) (t : ℝ), HasDerivAt (fun t : ℝ => (t ^ 2 / 2) • v) (t • v) t := fun v t => by
    have q : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by simpa using ((hasDerivAt_id t).pow 2).div_const 2
    exact q.smul_const v
  have hcu : ∀ (v : E) (t : ℝ), HasDerivAt (fun t : ℝ => (t ^ 3 / 6) • v) ((t ^ 2 / 2) • v) t := fun v t => by
    have q : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (t ^ 2 / 2) t := by
      refine (((hasDerivAt_id t).pow 3).div_const 6).congr_deriv ?_
      simp; ring
    exact q.smul_const v
  have s3 : ∀ t, 0 ≤ t → ‖g3 t - g3 0‖ ≤ 24 * t ^ 1 := fun t ht =>
    gainV (p := fun _ => g3 0) (p' := fun _ => 0) 0 ht (by norm_num) d3 (fun u => hasDerivAt_const u _) rfl
      fun u _ => by simpa using n3 u
  have s2 : ∀ t, 0 ≤ t → ‖g2 t - (g2 0 + t • g3 0)‖ ≤ 24 * t ^ 2 := fun t ht =>
    gainV (f := g2) (p := fun t => g2 0 + t • g3 0) (p' := fun _ => g3 0) 1 ht (by norm_num) d2
      (fun u => (lin (g3 0) u).const_add _) (by simp) fun u hu => s3 u hu.1
  have s1 : ∀ t, 0 ≤ t → ‖(e - b t • g t) - (e - b 0 • g 0 + t • g2 0 + (t ^ 2 / 2) • g3 0)‖ ≤ 24 * t ^ 3 := fun t ht =>
    gainV (f := fun t => e - b t • g t) (p := fun t => e - b 0 • g 0 + t • g2 0 + (t ^ 2 / 2) • g3 0)
      (p' := fun t => g2 0 + t • g3 0) 2 ht (by norm_num) d1
      (fun u => ((lin (g2 0) u).const_add _).add (hsq (g3 0) u)) (by simp) fun u hu => s2 u hu.1
  have s0 := gainV (f := g) (p := fun t => g 0 + t • (e - b 0 • g 0) + (t ^ 2 / 2) • g2 0 + (t ^ 3 / 6) • g3 0)
    (p' := fun t => e - b 0 • g 0 + t • g2 0 + (t ^ 2 / 2) • g3 0) 3 hδ (by norm_num : (0 : ℝ) ≤ 24) d0
    (fun u => (((lin (e - b 0 • g 0) u).const_add _).add (hsq (g2 0) u)).add (hcu (g3 0) u)) (by simp) fun u hu => s1 u hu.1
  have e2 : g2 0 = (2 * a ^ 2 - 1) • u - a • e := by rw [hg2]; simp only [b0, g0]
  have e3 : g3 0 = (5 * a - 6 * a ^ 3) • u + (3 * a ^ 2 - 2) • e := by rw [hg3]; simp only [b0, g0]
  simp only [e2, e3, b0, g0] at s0
  rw [← ha]
  rw [hg] at s0
  exact s0

/-- The part of the kick that is quadratic in the rapidity vector. -/
noncomputable def qua (u w : E) : E := (⟪u, w⟫ ^ 2 - ‖w‖ ^ 2 / 2) • u - (⟪u, w⟫ / 2) • w

/-- The part of the kick that is cubic in the rapidity vector. -/
noncomputable def cub (u w : E) : E := (5 / 6 * ⟪u, w⟫ * ‖w‖ ^ 2 - ⟪u, w⟫ ^ 3) • u + (⟪u, w⟫ ^ 2 / 2 - ‖w‖ ^ 2 / 3) • w

/-- The bilinear part of `qua (a + b)`. -/
noncomputable def crs (u a b : E) : E := (2 * ⟪u, a⟫ * ⟪u, b⟫ - ⟪a, b⟫) • u - (⟪u, a⟫ / 2) • b - (⟪u, b⟫ / 2) • a

/-- **The kick to third order in the rapidity vector.** -/
theorem KK_four (w : E) (u : Dir E) : ‖(KK w u : E) - (u + proj (u : E) w + qua (u : E) w + cub (u : E) w)‖ ≤ 24 * ‖w‖ ^ 4 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [KK_zero, proj, qua, cub]
  have hu := norm_dir u
  obtain ⟨he, hs⟩ := polar hw
  have h := kick_four he hu (norm_nonneg w)
  set e := ‖w‖⁻¹ • w with e_def
  have h1 : ⟪(u : E), w⟫ = ‖w‖ * ⟪(u : E), e⟫ := by
    conv_lhs => rw [← hs]
    rw [real_inner_smul_right]
  have h4 : (KK w u : E) = kick ‖w‖ e u := rfl
  refine le_trans (le_of_eq ?_) h
  have t1 : proj (u : E) w = ‖w‖ • (e - ⟪(u : E), e⟫ • (u : E)) := by rw [proj, h1, smul_sub, hs, smul_smul]
  have t2 : qua (u : E) w = (‖w‖ ^ 2 / 2) • ((2 * ⟪(u : E), e⟫ ^ 2 - 1) • (u : E) - ⟪(u : E), e⟫ • e) := by
    have : qua (u : E) w = (⟪(u : E), w⟫ ^ 2 - ‖w‖ ^ 2 / 2) • (u : E) - (⟪(u : E), w⟫ / 2) • (‖w‖ • e) := by rw [hs, qua]
    rw [this, h1]; module
  have t3 : cub (u : E) w = (‖w‖ ^ 3 / 6) • ((5 * ⟪(u : E), e⟫ - 6 * ⟪(u : E), e⟫ ^ 3) • (u : E) + (3 * ⟪(u : E), e⟫ ^ 2 - 2) • e) := by
    have : cub (u : E) w = (5 / 6 * ⟪(u : E), w⟫ * ‖w‖ ^ 2 - ⟪(u : E), w⟫ ^ 3) • (u : E) +
        (⟪(u : E), w⟫ ^ 2 / 2 - ‖w‖ ^ 2 / 3) • (‖w‖ • e) := by rw [hs, cub]
    rw [this, h1]; module
  rw [h4, t1, t2, t3]

section bounds
variable {u : E}

theorem inner_le (hu : ‖u‖ = 1) (w : E) : |⟪u, w⟫| ≤ ‖w‖ := abs_inner_le hu w

theorem sq_le (hu : ‖u‖ = 1) (w : E) : ⟪u, w⟫ ^ 2 ≤ ‖w‖ ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (inner_le hu w) 2

theorem qua_le (hu : ‖u‖ = 1) (w : E) : ‖qua u w‖ ≤ ‖w‖ ^ 2 := by
  have h1 := inner_le hu w
  have h2 := sq_le hu w
  have h3 : |⟪u, w⟫ ^ 2 - ‖w‖ ^ 2 / 2| ≤ ‖w‖ ^ 2 / 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg ⟪u, w⟫]
  calc ‖qua u w‖ ≤ ‖(⟪u, w⟫ ^ 2 - ‖w‖ ^ 2 / 2) • u‖ + ‖(⟪u, w⟫ / 2) • w‖ := norm_sub_le _ _
    _ = |⟪u, w⟫ ^ 2 - ‖w‖ ^ 2 / 2| + |⟪u, w⟫| / 2 * ‖w‖ := by
        rw [norm_smul, norm_smul, hu, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_two, mul_one]
    _ ≤ ‖w‖ ^ 2 / 2 + ‖w‖ / 2 * ‖w‖ := by gcongr
    _ = ‖w‖ ^ 2 := by ring

theorem cub_le (hu : ‖u‖ = 1) (w : E) : ‖cub u w‖ ≤ 2 * ‖w‖ ^ 3 := by
  have h1 := inner_le hu w
  have h2 := sq_le hu w
  have s0 := sq_nonneg ⟪u, w⟫
  have w0 := norm_nonneg w
  have h3 : |5 / 6 * ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2| ≤ ‖w‖ ^ 2 := by rw [abs_le]; constructor <;> nlinarith
  have h4 : |⟪u, w⟫ ^ 2 / 2 - ‖w‖ ^ 2 / 3| ≤ ‖w‖ ^ 2 := by rw [abs_le]; constructor <;> nlinarith
  calc ‖cub u w‖ ≤ ‖(5 / 6 * ⟪u, w⟫ * ‖w‖ ^ 2 - ⟪u, w⟫ ^ 3) • u‖ + ‖(⟪u, w⟫ ^ 2 / 2 - ‖w‖ ^ 2 / 3) • w‖ := norm_add_le _ _
    _ = |⟪u, w⟫| * |5 / 6 * ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2| + |⟪u, w⟫ ^ 2 / 2 - ‖w‖ ^ 2 / 3| * ‖w‖ := by
        rw [norm_smul, norm_smul, hu, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, ← abs_mul]
        congr 2; ring
    _ ≤ ‖w‖ * ‖w‖ ^ 2 + ‖w‖ ^ 2 * ‖w‖ := by gcongr
    _ = 2 * ‖w‖ ^ 3 := by ring

theorem crs_le (hu : ‖u‖ = 1) (a b : E) : ‖crs u a b‖ ≤ 4 * (‖a‖ * ‖b‖) := by
  have h1 := inner_le hu a
  have h2 := inner_le hu b
  have h3 := abs_real_inner_le_norm a b
  have k : |2 * ⟪u, a⟫ * ⟪u, b⟫ - ⟪a, b⟫| ≤ 3 * (‖a‖ * ‖b‖) := by
    calc _ ≤ |2 * ⟪u, a⟫ * ⟪u, b⟫| + |⟪a, b⟫| := abs_sub _ _
      _ = 2 * |⟪u, a⟫| * |⟪u, b⟫| + |⟪a, b⟫| := by rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ := by gcongr
      _ = _ := by ring
  calc ‖crs u a b‖ ≤ ‖(2 * ⟪u, a⟫ * ⟪u, b⟫ - ⟪a, b⟫) • u‖ + ‖(⟪u, a⟫ / 2) • b‖ + ‖(⟪u, b⟫ / 2) • a‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ = |2 * ⟪u, a⟫ * ⟪u, b⟫ - ⟪a, b⟫| + |⟪u, a⟫| / 2 * ‖b‖ + |⟪u, b⟫| / 2 * ‖a‖ := by
        simp only [norm_smul, hu, Real.norm_eq_abs, abs_div, abs_two, mul_one]
    _ ≤ 3 * (‖a‖ * ‖b‖) + ‖a‖ / 2 * ‖b‖ + ‖b‖ / 2 * ‖a‖ := by gcongr
    _ = _ := by ring

theorem qua_add (u a b : E) : qua u (a + b) = qua u a + qua u b + crs u a b := by
  simp only [qua, crs, inner_add_right, norm_add_sq_real]; module

/-- The cubic part changes by `O(|a| (|a| + |b|)²)` if `a` is added. -/
theorem cub_sub (hu : ‖u‖ = 1) (a b : E) : ‖cub u (a + b) - cub u b‖ ≤ 8 * (‖a‖ * (‖a‖ + ‖b‖) ^ 2) := by
  obtain ⟨x, hx⟩ : ∃ x, x = a + b := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ‖a‖ + ‖b‖ := ⟨_, rfl⟩
  have a0 := norm_nonneg a
  have b0 := norm_nonneg b
  have x0 := norm_nonneg x
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have xr : ‖x‖ ≤ r := by rw [hx, hr]; exact norm_add_le _ _
  have br : ‖b‖ ≤ r := by rw [hr]; linarith
  have xb : x - b = a := by rw [hx]; abel
  have i1 := inner_le hu x
  have i2 := inner_le hu b
  have i3 : |⟪u, x⟫ - ⟪u, b⟫| ≤ ‖a‖ := by rw [← inner_sub_right, xb]; exact inner_le hu a
  have i4 : |‖x‖ - ‖b‖| ≤ ‖a‖ := by have := abs_norm_sub_norm_le x b; rwa [xb] at this
  have i5 : |‖x‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * ‖a‖ * r := by
    rw [show ‖x‖ ^ 2 - ‖b‖ ^ 2 = (‖x‖ - ‖b‖) * (‖x‖ + ‖b‖) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖b‖)]
    calc _ ≤ ‖a‖ * (r + r) := by gcongr
      _ = _ := by ring
  have i6 : |⟪u, x⟫ ^ 2 - ⟪u, b⟫ ^ 2| ≤ 2 * ‖a‖ * r := by
    rw [show ⟪u, x⟫ ^ 2 - ⟪u, b⟫ ^ 2 = (⟪u, x⟫ - ⟪u, b⟫) * (⟪u, x⟫ + ⟪u, b⟫) by ring, abs_mul]
    calc _ ≤ ‖a‖ * (|⟪u, x⟫| + |⟪u, b⟫|) := by gcongr; exact abs_add_le _ _
      _ ≤ ‖a‖ * (r + r) := by gcongr <;> linarith
      _ = _ := by ring
  have x2 : ‖x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ x0 xr 2
  have q1 : |⟪u, x⟫ * ‖x‖ ^ 2 - ⟪u, b⟫ * ‖b‖ ^ 2| ≤ 3 * ‖a‖ * r ^ 2 := by
    rw [show ⟪u, x⟫ * ‖x‖ ^ 2 - ⟪u, b⟫ * ‖b‖ ^ 2 = (⟪u, x⟫ - ⟪u, b⟫) * ‖x‖ ^ 2 + ⟪u, b⟫ * (‖x‖ ^ 2 - ‖b‖ ^ 2) by ring]
    calc _ ≤ |⟪u, x⟫ - ⟪u, b⟫| * ‖x‖ ^ 2 + |⟪u, b⟫| * |‖x‖ ^ 2 - ‖b‖ ^ 2| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
      _ ≤ ‖a‖ * r ^ 2 + r * (2 * ‖a‖ * r) := by gcongr; linarith
      _ = _ := by ring
  have q2 : |⟪u, x⟫ ^ 3 - ⟪u, b⟫ ^ 3| ≤ 3 * ‖a‖ * r ^ 2 := by
    rw [show ⟪u, x⟫ ^ 3 - ⟪u, b⟫ ^ 3 = (⟪u, x⟫ - ⟪u, b⟫) * ⟪u, x⟫ ^ 2 + ⟪u, b⟫ * (⟪u, x⟫ ^ 2 - ⟪u, b⟫ ^ 2) by ring]
    calc _ ≤ |⟪u, x⟫ - ⟪u, b⟫| * ⟪u, x⟫ ^ 2 + |⟪u, b⟫| * |⟪u, x⟫ ^ 2 - ⟪u, b⟫ ^ 2| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ⟪u, x⟫)]
      _ ≤ ‖a‖ * r ^ 2 + r * (2 * ‖a‖ * r) := by
          have := (sq_le hu x).trans x2
          gcongr; linarith
      _ = _ := by ring
  have q3 : |⟪u, x⟫ ^ 2 / 2 - ‖x‖ ^ 2 / 3| ≤ r ^ 2 / 2 := by
    have := sq_le hu x
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ⟪u, x⟫, sq_nonneg ‖x‖]
  have q4 : |(⟪u, x⟫ ^ 2 - ⟪u, b⟫ ^ 2) / 2 - (‖x‖ ^ 2 - ‖b‖ ^ 2) / 3| ≤ 5 / 3 * ‖a‖ * r := by
    have := abs_le.mp i5
    have := abs_le.mp i6
    rw [abs_le]; constructor <;> linarith [this.1, this.2, (abs_le.mp i5).1, (abs_le.mp i5).2]
  have e : cub u x - cub u b = (5 / 6 * (⟪u, x⟫ * ‖x‖ ^ 2 - ⟪u, b⟫ * ‖b‖ ^ 2) - (⟪u, x⟫ ^ 3 - ⟪u, b⟫ ^ 3)) • u +
      (⟪u, x⟫ ^ 2 / 2 - ‖x‖ ^ 2 / 3) • a + ((⟪u, x⟫ ^ 2 - ⟪u, b⟫ ^ 2) / 2 - (‖x‖ ^ 2 - ‖b‖ ^ 2) / 3) • b := by
    rw [← xb, cub, cub]; module
  rw [← hx, ← hr, e]
  calc _ ≤ ‖(5 / 6 * (⟪u, x⟫ * ‖x‖ ^ 2 - ⟪u, b⟫ * ‖b‖ ^ 2) - (⟪u, x⟫ ^ 3 - ⟪u, b⟫ ^ 3)) • u‖ +
        ‖(⟪u, x⟫ ^ 2 / 2 - ‖x‖ ^ 2 / 3) • a‖ + ‖((⟪u, x⟫ ^ 2 - ⟪u, b⟫ ^ 2) / 2 - (‖x‖ ^ 2 - ‖b‖ ^ 2) / 3) • b‖ := norm_add₃_le
    _ = |5 / 6 * (⟪u, x⟫ * ‖x‖ ^ 2 - ⟪u, b⟫ * ‖b‖ ^ 2) - (⟪u, x⟫ ^ 3 - ⟪u, b⟫ ^ 3)| +
        |⟪u, x⟫ ^ 2 / 2 - ‖x‖ ^ 2 / 3| * ‖a‖ + |(⟪u, x⟫ ^ 2 - ⟪u, b⟫ ^ 2) / 2 - (‖x‖ ^ 2 - ‖b‖ ^ 2) / 3| * ‖b‖ := by
        simp only [norm_smul, hu, Real.norm_eq_abs, mul_one]
    _ ≤ (5 / 6 * (3 * ‖a‖ * r ^ 2) + 3 * ‖a‖ * r ^ 2) + r ^ 2 / 2 * ‖a‖ + 5 / 3 * ‖a‖ * r * r := by
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6)]
        gcongr
    _ ≤ 8 * (‖a‖ * r ^ 2) := by nlinarith [mul_nonneg a0 (sq_nonneg r)]

end bounds

/-- **The kick with a score part `a` and a noise part `b`.** -/
theorem split (a b : E) (u : Dir E) :
    ‖(KK (a + b) u : E) - (u + proj (u : E) a + proj (u : E) b + qua (u : E) b + crs (u : E) a b + cub (u : E) b)‖ ≤
      ‖a‖ ^ 2 + 8 * (‖a‖ * (‖a‖ + ‖b‖) ^ 2) + 24 * (‖a‖ + ‖b‖) ^ 4 := by
  have hu := norm_dir u
  have h1 := KK_four (a + b) u
  have h2 := cub_sub hu a b
  have h3 := qua_le hu a
  have e : (KK (a + b) u : E) - (u + proj (u : E) a + proj (u : E) b + qua (u : E) b + crs (u : E) a b + cub (u : E) b) =
      qua (u : E) a + (cub (u : E) (a + b) - cub (u : E) b) +
        ((KK (a + b) u : E) - (u + proj (u : E) (a + b) + qua (u : E) (a + b) + cub (u : E) (a + b))) := by
    rw [qua_add, proj_add]; abel
  rw [e]
  refine norm_add₃_le.trans ?_
  have h4 : ‖a + b‖ ^ 4 ≤ (‖a‖ + ‖b‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4
  linarith

end RTS.GelKick
