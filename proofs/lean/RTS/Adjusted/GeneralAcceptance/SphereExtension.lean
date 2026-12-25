import RTS.Adjusted.GeneralAcceptance.FrobeniusNorm

/-!
# Extension of a function from the unit sphere to the whole space (paper: `thm:acceptance`)

A function `f` that is `C¹` near the points of the unit sphere is replaced by `ext k f x = k(|x|) f(x/|x|)`, with a function `k` of the radius
that is zero near zero. The extension is `C¹` on the whole space (`ext_contDiff`), with compact support if `k` has compact support
(`ext_support`). At a point `x ≠ 0` with the radius `ρ = |x|` and the direction `u = x/|x|` its derivative is
`k'(ρ) ⟪u, z⟫ f(u) + (k(ρ)/ρ) Df(u)[z - ⟪u, z⟫ u]` (`ext_fderiv`). It uses the derivatives of `f` along the sphere only.

`cut n ρ = φ(log ρ / (n + 1)) ρ` is the family of radial functions that is used here, with a smooth function `φ` that is one on `[-1, 1]` and
zero outside of `(-2, 2)`. It equals `ρ` on a neighbourhood of every `ρ > 0` for large `n`, and its derivative is at most `1 + S / (n + 1)`.
-/

open Real Metric Filter Topology Set
open scoped RealInnerProductSpace

namespace RTS.AccSphere

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The function `k(|x|) f(x/|x|)`. -/
noncomputable def ext (k : ℝ → ℝ) (f : E → F) (x : E) : F := k ‖x‖ • f (‖x‖⁻¹ • x)

variable {k : ℝ → ℝ} {f : E → F}

omit [InnerProductSpace ℝ E] in
/-- The direction `x/|x|` is a unit vector. -/
theorem unit_dir [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- The extension at the point with the radius `ρ ≥ 0` in the direction `u`. -/
theorem ext_polar (k0 : k 0 = 0) (f : E → F) {u : E} (hu : ‖u‖ = 1) {ρ : ℝ} (h : 0 ≤ ρ) : ext k f (ρ • u) = k ρ • f u := by
  rcases h.eq_or_lt with rfl | h
  · simp [ext, k0]
  · rw [ext, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos h, smul_smul, inv_mul_cancel₀ h.ne', one_smul]

/-- If `k 1 = 1`, the extension equals `f` on the unit sphere. -/
theorem ext_unit (k1 : k 1 = 1) (f : E → F) {u : E} (hu : ‖u‖ = 1) : ext k f u = f u := by simp [ext, hu, k1]

/-- The norm has the derivative `z ↦ ⟪x/|x|, z⟫` at `x ≠ 0`. -/
theorem hasFDerivAt_norm {x : E} (hx : x ≠ 0) : HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have n0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 n0)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  ext z; simp; field_simp

/-- **The derivative of the extension** at a point `x ≠ 0`. -/
theorem ext_hasFDerivAt {x : E} (hx : x ≠ 0) {k' : ℝ} (hk : HasDerivAt k k' ‖x‖) (hf : DifferentiableAt ℝ f (‖x‖⁻¹ • x)) :
    HasFDerivAt (ext k f) ((k' • ‖x‖⁻¹ • innerSL ℝ x).smulRight (f (‖x‖⁻¹ • x)) +
      (k ‖x‖ * ‖x‖⁻¹) • (fderiv ℝ f (‖x‖⁻¹ • x)).comp (AccFro.tan (‖x‖⁻¹ • x))) x := by
  have n0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h1 := hasFDerivAt_norm hx
  have h2 : HasFDerivAt (fun y : E => ‖y‖⁻¹ • y) (‖x‖⁻¹ • ContinuousLinearMap.id ℝ E +
      ((-(‖x‖ ^ 2)⁻¹) • ‖x‖⁻¹ • innerSL ℝ x).smulRight x) x := ((hasDerivAt_inv n0).comp_hasFDerivAt x h1).smul (hasFDerivAt_id x)
  have h3 := (hk.comp_hasFDerivAt x h1).smul (HasFDerivAt.comp (g := f) (f := fun y : E => ‖y‖⁻¹ • y) x hf.hasFDerivAt h2)
  refine h3.congr_fderiv ?_
  ext z
  simp only [AccFro.tan_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, map_add, map_sub,
    map_smul, ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_left, Function.comp, smul_eq_mul]
  module

/-- The derivative of the extension in the direction `z`, with the radius `|x|` and the direction `u = x/|x|`. -/
theorem ext_fderiv {x : E} (hx : x ≠ 0) (hk : DifferentiableAt ℝ k ‖x‖) (hf : DifferentiableAt ℝ f (‖x‖⁻¹ • x)) (z : E) :
    fderiv ℝ (ext k f) x z = (deriv k ‖x‖ * ⟪‖x‖⁻¹ • x, z⟫) • f (‖x‖⁻¹ • x) +
      (k ‖x‖ / ‖x‖) • fderiv ℝ f (‖x‖⁻¹ • x) (z - ⟪‖x‖⁻¹ • x, z⟫ • ‖x‖⁻¹ • x) := by
  rw [(ext_hasFDerivAt hx hk.hasDerivAt hf).fderiv]
  simp [AccFro.tan_apply, real_inner_smul_left, div_eq_mul_inv]

/-- On the unit sphere, and along the sphere, the extension has the derivative of `f`. -/
theorem ext_fderiv_unit (k1 : k 1 = 1) (hk : DifferentiableAt ℝ k 1) {u : E} (hu : ‖u‖ = 1) (hf : DifferentiableAt ℝ f u) {z : E}
    (hz : ⟪u, z⟫ = 0) : fderiv ℝ (ext k f) u z = fderiv ℝ f u z := by
  have u0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have h := ext_fderiv (k := k) (f := f) u0 (by rwa [hu]) (by simpa [hu] using hf) z
  simpa [hu, k1, hz] using h

/-- If `k` is zero near zero, the extension is zero near the origin. -/
theorem ext_zero (k0 : ∀ᶠ ρ in 𝓝 0, k ρ = 0) (f : E → F) : ∀ᶠ x in 𝓝 (0 : E), ext k f x = 0 := by
  have t : Tendsto (fun x : E => ‖x‖) (𝓝 0) (𝓝 0) := by simpa using (continuous_norm (E := E)).tendsto 0
  filter_upwards [t.eventually k0] with x hx
  rw [ext, hx, zero_smul]

/-- **The extension is `C¹` on the whole space.** -/
theorem ext_contDiff (hk : ContDiff ℝ 1 k) (k0 : ∀ᶠ ρ in 𝓝 0, k ρ = 0) (hf : ∀ u : E, ‖u‖ = 1 → ContDiffAt ℝ 1 f u) : ContDiff ℝ 1 (ext k f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst hx
    exact contDiffAt_const.congr_of_eventuallyEq (ext_zero k0 f)
  · have cn : ContDiffAt ℝ 1 (fun y : E => ‖y‖) x := contDiffAt_norm ℝ hx
    exact (hk.contDiffAt.comp x cn).smul (ContDiffAt.comp (g := f) (f := fun y : E => ‖y‖⁻¹ • y) x (hf _ (unit_dir hx)) ((cn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id))

/-- If `k` has compact support, the extension has compact support. -/
theorem ext_support [FiniteDimensional ℝ E] (sk : HasCompactSupport k) (f : E → F) : HasCompactSupport (ext k f) := by
  obtain ⟨R, hR⟩ := sk.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) fun x hx => ?_
  have h : ‖x‖ ∈ Function.support k := fun h => hx (by simp [ext, h])
  have := hR (subset_tsupport k h)
  simpa using this

/-! ### The radial functions -/

/-- A smooth function on `ℝ` that is one on `[-1, 1]` and zero outside of `(-2, 2)`. -/
noncomputable def bump : ℝ → ℝ := (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ))

/-- The function `φ(log ρ / (n + 1)) ρ` of the radius `ρ`. -/
noncomputable def cut (n : ℕ) (ρ : ℝ) : ℝ := bump (log ρ / (n + 1)) * ρ

/-- `bump` is one on `[-1, 1]`. -/
theorem bump_one {t : ℝ} (h : |t| ≤ 1) : bump t = 1 := ContDiffBump.one_of_mem_closedBall _ (by simpa using h)

/-- `bump` is zero outside of `(-2, 2)`. -/
theorem bump_zero {t : ℝ} (h : 2 ≤ |t|) : bump t = 0 := ContDiffBump.zero_of_le_dist _ (by simpa using h)

/-- `bump` has values in `[0, 1]`. -/
theorem bump_mem (t : ℝ) : 0 ≤ bump t ∧ bump t ≤ 1 := ⟨ContDiffBump.nonneg _, ContDiffBump.le_one _⟩

/-- `bump` is a `C¹` function. -/
theorem bump_contDiff : ContDiff ℝ 1 bump := ContDiffBump.contDiff _

/-- `bump` has compact support. -/
theorem bump_support : HasCompactSupport bump := ContDiffBump.hasCompactSupport _

attribute [local irreducible] bump

/-- At the radius one, `cut n` equals one. So the extension with `cut n` keeps the values on the unit sphere. -/
theorem cut_one (n : ℕ) : cut n 1 = 1 := by simp [cut, bump_one]

/-- `cut n ρ` lies between zero and `ρ`. -/
theorem cut_le (n : ℕ) {ρ : ℝ} (h : 0 ≤ ρ) : 0 ≤ cut n ρ ∧ cut n ρ ≤ ρ :=
  ⟨mul_nonneg (bump_mem _).1 h, mul_le_of_le_one_left h (bump_mem _).2⟩

/-- `cut n` is zero near zero. -/
theorem cut_zero (n : ℕ) : ∀ᶠ ρ in 𝓝 (0 : ℝ), cut n ρ = 0 := by
  have n0 : (0 : ℝ) < n + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (exp_pos (-(2 * (n + 1 : ℝ))))] with ρ hρ
  by_cases h : ρ = 0
  · simp [cut, h]
  · rw [mem_ball_zero_iff, Real.norm_eq_abs] at hρ
    have l : log |ρ| < -(2 * (n + 1)) := (log_lt_iff_lt_exp (abs_pos.mpr h)).mpr hρ
    rw [log_abs] at l
    rw [cut, bump_zero, zero_mul]
    rw [abs_div, abs_of_pos n0, le_div_iff₀ n0]
    linarith [neg_le_abs (log ρ)]

/-- `cut n` has compact support. -/
theorem cut_support (n : ℕ) : HasCompactSupport (cut n) := by
  have n0 : (0 : ℝ) < n + 1 := by positivity
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (exp (2 * (n + 1)))) fun ρ hρ => ?_
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  by_contra h
  push Not at h
  refine hρ ?_
  have p : 0 < |ρ| := (exp_pos _).trans h
  have l : 2 * ((n : ℝ) + 1) < log |ρ| := (lt_log_iff_exp_lt p).mpr h
  rw [log_abs] at l
  rw [cut, bump_zero, zero_mul]
  rw [abs_div, abs_of_pos n0, le_div_iff₀ n0]
  linarith [le_abs_self (log ρ)]

/-- The derivative of `φ(log ρ / c) ρ` is `φ'(log ρ / c) / c + φ(log ρ / c)`. -/
theorem cut_aux {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c ρ : ℝ} (c0 : c ≠ 0) (h : ρ ≠ 0) :
    HasDerivAt (fun y => φ (log y / c) * y) (deriv φ (log ρ / c) / c + φ (log ρ / c)) ρ := by
  have h1 : HasDerivAt (fun y => φ (log y / c)) (deriv φ (log ρ / c) * (ρ⁻¹ / c)) ρ :=
    HasDerivAt.comp (h₂ := φ) (h := fun y => log y / c) ρ (hφ _).hasDerivAt ((hasDerivAt_log h).div_const c)
  refine (h1.mul (hasDerivAt_id ρ)).congr_deriv ?_
  simp only [id]; field_simp

/-- The derivative of `cut n` at `ρ ≠ 0`. -/
theorem cut_hasDerivAt (n : ℕ) {ρ : ℝ} (h : ρ ≠ 0) :
    HasDerivAt (cut n) (deriv bump (log ρ / (n + 1)) / (n + 1) + bump (log ρ / (n + 1))) ρ :=
  cut_aux (bump_contDiff.differentiable (by norm_num)) (by positivity) h

/-- `cut n` is a `C¹` function. -/
theorem cut_contDiff (n : ℕ) : ContDiff ℝ 1 (cut n) := by
  refine contDiff_iff_contDiffAt.mpr fun ρ => ?_
  by_cases h : ρ = 0
  · subst h; exact contDiffAt_const.congr_of_eventuallyEq (cut_zero n)
  · exact (bump_contDiff.contDiffAt.comp ρ ((contDiffAt_log.mpr h).div_const _)).mul contDiffAt_id

/-- The derivative of the radial functions is at most `1 + S / (n + 1)`. -/
theorem cut_deriv : ∃ S : ℝ, 0 ≤ S ∧ ∀ (n : ℕ) {ρ : ℝ}, 0 < ρ → |deriv (cut n) ρ| ≤ 1 + S / (n + 1) := by
  have c : Continuous (deriv bump) := bump_contDiff.continuous_deriv le_rfl
  obtain ⟨S, hS⟩ := bump_support.deriv.exists_bound_of_continuous c
  refine ⟨S, (norm_nonneg _).trans (hS 0), fun n ρ h => ?_⟩
  have n0 : (0 : ℝ) < n + 1 := by positivity
  rw [(cut_hasDerivAt n h.ne').deriv]
  have a := hS (log ρ / (n + 1))
  rw [Real.norm_eq_abs] at a
  calc _ ≤ |deriv bump (log ρ / (n + 1)) / (n + 1)| + |bump (log ρ / (n + 1))| := abs_add_le _ _
    _ ≤ S / (n + 1) + 1 := by
      rw [abs_div, abs_of_pos n0, abs_of_nonneg (bump_mem _).1]
      have := (bump_mem (log ρ / (n + 1))).2
      gcongr
    _ = _ := add_comm _ _

/-- For large `n` the radial function equals the radius. -/
theorem cut_eq (ρ : ℝ) : ∀ᶠ n : ℕ in atTop, cut n ρ = ρ := by
  obtain ⟨N, hN⟩ := exists_nat_ge |log ρ|
  filter_upwards [eventually_ge_atTop N] with n hn
  have n0 : (0 : ℝ) < n + 1 := by positivity
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [cut, bump_one, one_mul]
  rw [abs_div, abs_of_pos n0, div_le_one n0]; linarith

end RTS.AccSphere
