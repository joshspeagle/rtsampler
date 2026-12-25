import RTS.Bias.SmallArcs.SmallArcRaysBounded

/-!
# Two Gaussian rays with the same initial angle, away from the origin (paper: `res:clean-series`, resolvent bound)

In the coordinates `r = |x|` and `β = artanh (x·u / |x|)` a Gaussian ray solves `r' = tanh β`, `β' = 1/r - c r`. The
force decreases in `r`, so two rays that start with the same angle at radii `r ≤ r'` approach each other for a short
arc (`secant_osc`). Hence the end radius is a 1-Lipschitz function of the start radius for starts of radius at least
one and arcs up to `1/5` (`radius_lip`).
-/

open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace RTS.CleanSeriesRadial

open Sampler FlowMap RadialChain CleanSeriesPath

theorem tanh_diff (a b : ℝ) : |tanh a - tanh b| ≤ |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := tanh) (f' := fun x => (cosh x ^ 2)⁻¹) (C := 1) (s := univ)
    (fun x _ => (RadialLaw.hasDerivAt_tanh x).hasDerivWithinAt) (fun x _ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh x))) convex_univ (mem_univ b) (mem_univ a)
  simpa using this

theorem tanh_mono : Monotone tanh :=
  monotone_of_deriv_nonneg (fun x => (RadialLaw.hasDerivAt_tanh x).differentiableAt) fun x => by
    rw [(RadialLaw.hasDerivAt_tanh x).deriv]; positivity

/-- Two solutions of `r' = tanh β`, `β' = force`, with equal `β` at the start and a force that decreases in `r`. -/
theorem secant_osc {S G : ℝ} (S0 : 0 ≤ S) (G0 : 0 ≤ G) (hG : G * S ^ 2 ≤ 1 / 4) {r r' β β' f f' : ℝ → ℝ}
    (hr : ∀ t ∈ Icc 0 S, HasDerivAt r (tanh (β t)) t) (hr' : ∀ t ∈ Icc 0 S, HasDerivAt r' (tanh (β' t)) t)
    (hβ : ∀ t ∈ Icc 0 S, HasDerivAt β (f t) t) (hβ' : ∀ t ∈ Icc 0 S, HasDerivAt β' (f' t) t)
    (hf : ∀ t ∈ Icc 0 S, |f' t - f t| ≤ G * |r' t - r t|) (hs : ∀ t ∈ Icc 0 S, 0 ≤ r' t - r t → f' t ≤ f t)
    (h0 : β 0 = β' 0) (h1 : r 0 ≤ r' 0) : 0 ≤ r' S - r S ∧ r' S - r S ≤ r' 0 - r 0 := by
  set d : ℝ → ℝ := fun t => r' t - r t with hd
  set b : ℝ → ℝ := fun t => β' t - β t with hb
  have dd : ∀ t ∈ Icc 0 S, HasDerivAt d (tanh (β' t) - tanh (β t)) t := fun t ht => (hr' t ht).sub (hr t ht)
  have db : ∀ t ∈ Icc 0 S, HasDerivAt b (f' t - f t) t := fun t ht => (hβ' t ht).sub (hβ t ht)
  have cd : ContinuousOn d (Icc 0 S) := fun t ht => (dd t ht).continuousAt.continuousWithinAt
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr S0) cd.abs
  obtain ⟨A, hA⟩ : ∃ A, A = |d τ| := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact abs_nonneg _
  have bA : ∀ t ∈ Icc 0 S, |d t| ≤ A := fun t ht => by rw [hA]; exact hmax ht
  have b0 : b 0 = 0 := by simp [hb, h0]
  have sub : ∀ {t}, t ∈ Icc 0 S → ∀ s ∈ Icc 0 t, s ∈ Icc 0 S := fun ht s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have bb : ∀ t ∈ Icc 0 S, |b t| ≤ G * A * S := fun t ht => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := b) (C := G * A) (s := Icc 0 t)
      (fun s hs => (db s (sub ht s hs)).hasDerivWithinAt)
      (fun s hs => (hf s (sub ht s hs)).trans (mul_le_mul_of_nonneg_left (bA s (sub ht s hs)) G0))
      (convex_Icc _ _) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    simp only [b0, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
    exact this.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have bd : ∀ t ∈ Icc 0 S, |d t - d 0| ≤ A / 4 := fun t ht => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := d) (C := G * A * S) (s := Icc 0 t)
      (fun s hs => (dd s (sub ht s hs)).hasDerivWithinAt)
      (fun s hs => (tanh_diff _ _).trans (bb s (sub ht s hs)))
      (convex_Icc _ _) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
    refine this.trans ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans ?_)
    nlinarith
  have d0 : 0 ≤ d 0 := sub_nonneg.mpr h1
  have A1 : A ≤ 4 / 3 * d 0 := by
    have h2 := bd τ hτ
    have h3 : A ≤ d 0 + A / 4 := by
      rw [hA]
      calc |d τ| = |(d τ - d 0) + d 0| := by rw [sub_add_cancel]
        _ ≤ |d τ - d 0| + |d 0| := abs_add_le _ _
        _ ≤ _ := by rw [abs_of_nonneg d0, ← hA]; linarith
    linarith
  have dpos : ∀ t ∈ Icc 0 S, 0 ≤ d t := fun t ht => by linarith [(abs_le.mp (bd t ht)).1]
  have bneg := le_of_deriv_nonneg (S := S) (f := fun t => -b t) (fun t ht => (db t ht).fun_neg)
    fun t ht => by linarith [hs t ht (dpos t ht)]
  have dle := le_of_deriv_nonneg (S := S) (f := fun t => -d t) (fun t ht => (dd t ht).fun_neg) fun t ht => by
    have h2 := bneg t ht
    simp only [b0, neg_zero] at h2
    have : β' t ≤ β t := by simp only [hb] at h2; linarith
    linarith [tanh_mono this]
  exact ⟨dpos S ⟨S0, le_rfl⟩, by have := dle S ⟨S0, le_rfl⟩; linarith⟩

/-- The polar form of the reduced equations. -/
theorem polar_ode {c : ℝ} {R q : ℝ → ℝ} {t : ℝ} (hR : HasDerivAt R (2 * q t) t) (hq : HasDerivAt q (1 - c * (R t - q t ^ 2)) t)
    (hm : 0 < R t - q t ^ 2) :
    HasDerivAt (fun t => √(R t)) (tanh (arsinh (q t / √(R t - q t ^ 2)))) t ∧
      HasDerivAt (fun t => arsinh (q t / √(R t - q t ^ 2))) (1 / √(R t) - c * √(R t)) t := by
  have R0 : 0 < R t := by nlinarith [sq_nonneg (q t)]
  obtain ⟨y, hy⟩ : ∃ y, y = √(R t - q t ^ 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √(R t) := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; exact Real.sqrt_pos.mpr hm
  have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr R0
  have y2 : y ^ 2 = R t - q t ^ 2 := by rw [hy]; exact Real.sq_sqrt hm.le
  have r2 : r ^ 2 = R t := by rw [hr]; exact Real.sq_sqrt R0.le
  have root : √(1 + (q t / y) ^ 2) = r / y := by
    rw [show 1 + (q t / y) ^ 2 = (r / y) ^ 2 by field_simp; linarith]
    exact Real.sqrt_sq (by positivity)
  constructor
  · refine (hR.sqrt R0.ne').congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, Real.cosh_arsinh, ← hy, root, ← hr]
    field_simp
  · have dy : HasDerivAt (fun t => √(R t - q t ^ 2)) (c * q t * y) t := by
      refine ((hR.fun_sub (hq.fun_pow 2)).sqrt hm.ne').congr_deriv ?_
      rw [← hy, ← y2]; field_simp; norm_num; ring
    have dp : HasDerivAt (fun t => q t / √(R t - q t ^ 2)) ((1 - c * r ^ 2) / y) t := by
      refine (hq.fun_div dy (by rw [← hy]; exact y0.ne')).congr_deriv ?_
      rw [← hy, ← y2, div_eq_div_iff (by positivity) y0.ne']
      have : q t ^ 2 = r ^ 2 - y ^ 2 := by linarith
      linear_combination (-c * y ^ 2) * this
    refine dp.arsinh.congr_deriv ?_
    rw [← hy, root, ← hr, smul_eq_mul]
    field_simp

theorem force_diff {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {r r' : ℝ} (hr : 1 / 2 ≤ r) (hr' : 1 / 2 ≤ r') :
    |(1 / r' - c * r') - (1 / r - c * r)| ≤ 5 * |r' - r| ∧ (0 ≤ r' - r → 1 / r' - c * r' ≤ 1 / r - c * r) := by
  have r0 : 0 < r := by linarith
  have r0' : 0 < r' := by linarith
  have e : (1 / r' - c * r') - (1 / r - c * r) = -((1 / (r * r') + c) * (r' - r)) := by field_simp; ring
  have p : 0 < r * r' := mul_pos r0 r0'
  have k0 : 0 ≤ 1 / (r * r') + c := by positivity
  have k1 : 1 / (r * r') + c ≤ 5 := by
    have : 1 / (r * r') ≤ 4 := by rw [div_le_iff₀ p]; nlinarith
    linarith
  constructor
  · rw [e, abs_neg, abs_mul, abs_of_nonneg k0]
    exact mul_le_mul_of_nonneg_right k1 (abs_nonneg _)
  · intro h
    have := mul_nonneg k0 h
    linarith

section rays

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The end radius is a 1-Lipschitz function of the start radius** at a fixed initial direction, for starts of
radius at least one. -/
theorem radius_lip {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {S : ℝ} (S0 : 0 ≤ S) (S1 : S ≤ 1 / 5) {e : E} (he : ‖e‖ = 1) {r h : ℝ}
    (hr : 1 ≤ r) (h0 : 0 ≤ h) {u : Dir E} (hu : ⟪(u : E), e⟫ ^ 2 < 1) :
    |‖pt c S ((r + h) • e) u‖ - ‖pt c S (r • e) u‖| ≤ h := by
  -- the polar coordinates of one ray
  have one : ∀ ρ : ℝ, 1 ≤ ρ → ∃ β : ℝ → ℝ, β 0 = arsinh (⟪(u : E), e⟫ / √(1 - ⟪(u : E), e⟫ ^ 2)) ∧ ∀ t ∈ Icc 0 S,
      1 / 2 ≤ ‖pt c t (ρ • e) u‖ ∧ HasDerivAt (fun t => ‖pt c t (ρ • e) u‖) (tanh (β t)) t ∧
        HasDerivAt β (1 / ‖pt c t (ρ • e) u‖ - c * ‖pt c t (ρ • e) u‖) t := fun ρ hρ => by
    have ry := radialRay (isRay_flow (pull_lip (E := E) c) (ρ • e, u))
    have z0 : flow (pull c) 0 (ρ • e, u) = (ρ • e, u) := flow_zero (pull_lip c) _
    set R : ℝ → ℝ := fun t => ‖(flow (pull c) t (ρ • e, u)).1‖ ^ 2 with hR
    set q : ℝ → ℝ := fun t => ⟪(flow (pull c) t (ρ • e, u)).1, ((flow (pull c) t (ρ • e, u)).2 : E)⟫ with hq
    have dR : ∀ t, HasDerivAt R (2 * q t) t := ry.hasDerivAt_R
    have dq : ∀ t, HasDerivAt q (1 - c * (R t - q t ^ 2)) t :=
        fun t => (ry.hasDerivAt_q t).congr_deriv (by simp only [hR, hq]; ring)
    have mem : ∀ t, q t ^ 2 ≤ R t := fun t => red_mem (flow (pull c) t (ρ • e, u))
    have R0 : R 0 = ρ ^ 2 := by simp only [hR, z0]; rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    have q0 : q 0 = ρ * ⟪(u : E), e⟫ := by simp only [hq, z0]; rw [real_inner_smul_left, real_inner_comm]
    have m0 : 0 < R 0 - q 0 ^ 2 := by
      rw [R0, q0, show ρ ^ 2 - (ρ * ⟪(u : E), e⟫) ^ 2 = ρ ^ 2 * (1 - ⟪(u : E), e⟫ ^ 2) by ring]
      exact mul_pos (by positivity) (by linarith)
    have mt : ∀ t, 0 < R t - q t ^ 2 := fun t => by rw [m_const dR dq mem t]; exact mul_pos m0 (exp_pos _)
    have sR : ∀ t, √(R t) = ‖pt c t (ρ • e) u‖ := fun t => Real.sqrt_sq (norm_nonneg _)
    refine ⟨fun t => arsinh (q t / √(R t - q t ^ 2)), ?_, fun t ht => ⟨?_, ?_, ?_⟩⟩
    · have ρ0 : 0 < ρ := by linarith
      simp only [R0, q0]
      rw [show ρ ^ 2 - (ρ * ⟪(u : E), e⟫) ^ 2 = ρ ^ 2 * (1 - ⟪(u : E), e⟫ ^ 2) by ring, Real.sqrt_mul (sq_nonneg ρ),
        Real.sqrt_sq ρ0.le, mul_div_mul_left _ _ ρ0.ne']
    · have h1 := disp_flow (pull_lip c) t (ρ • e, u)
      rw [abs_of_nonneg ht.1] at h1
      have h2 := norm_sub_norm_le (ρ • e) (flow (pull c) t (ρ • e, u)).1
      rw [norm_sub_rev, norm_smul, he, mul_one, Real.norm_of_nonneg (show 0 ≤ ρ by linarith)] at h2
      have : ‖pt c t (ρ • e) u‖ = ‖(flow (pull c) t (ρ • e, u)).1‖ := rfl
      have h1' : ‖(flow (pull c) t (ρ • e, u)).1 - ρ • e‖ ≤ t := h1
      linarith [ht.2]
    · have := (polar_ode (dR t) (dq t) (mt t)).1
      simpa only [sR] using this
    · have := (polar_ode (dR t) (dq t) (mt t)).2
      simpa only [sR] using this
  obtain ⟨β, β0, hβ⟩ := one r hr
  obtain ⟨β', β0', hβ'⟩ := one (r + h) (by linarith)
  have start : ∀ ρ : ℝ, 0 ≤ ρ → ‖pt c 0 (ρ • e) u‖ = ρ := fun ρ hρ => by
    have : pt c 0 (ρ • e) u = ρ • e := by rw [pt, flow_zero (pull_lip c)]
    rw [this, norm_smul, he, mul_one, Real.norm_of_nonneg hρ]
  have key := secant_osc (G := 5) S0 (by norm_num) (by nlinarith) (fun t ht => (hβ t ht).2.1) (fun t ht => (hβ' t ht).2.1)
    (fun t ht => (hβ t ht).2.2) (fun t ht => (hβ' t ht).2.2)
    (fun t ht => (force_diff c0 c1 (hβ t ht).1 (hβ' t ht).1).1) (fun t ht => (force_diff c0 c1 (hβ t ht).1 (hβ' t ht).1).2)
    (β0.trans β0'.symm) (by rw [start r (by linarith), start (r + h) (by linarith)]; linarith)
  rw [start r (by linarith), start (r + h) (by linarith)] at key
  rw [abs_of_nonneg key.1]
  linarith [key.2]

end rays

end RTS.CleanSeriesRadial
