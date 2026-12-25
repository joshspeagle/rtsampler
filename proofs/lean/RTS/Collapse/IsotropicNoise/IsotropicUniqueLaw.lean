import RTS.Collapse.IsotropicNoise.IsotropicGenerator
import RTS.Dynamics.Step.NoisyStep

/-!
# Uniqueness of the invariant law for isotropic noise (paper: `prop:collapse`(iii))

Let the noise covariance be `a(x) I` with `a(x) > 0`. If `g ∈ C²` is a nonnegative density with respect to
`e^{-β L} dx ⊗ Unif` and `∫ 𝓛 f · g dρ = 0` for all smooth `f` with compact support, then `g` is constant. The
noise dissipates `∫ ψ(g) dρ` for a convex `ψ`, so all tangent derivatives of `g` in the direction `u` vanish, and
the transport part of the generator then removes the dependence on `x`. No decay of `g` is needed.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoUnique

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Functions without tangent derivative -/

/-- A function that vanishes on the unit sphere has no tangent derivative there. -/
theorem tang_zero {F : E → ℝ} {u : E} (hu : ‖u‖ = 1) (hF : DifferentiableAt ℝ F u) (h : ∀ v, ‖v‖ = 1 → F v = 0)
    (a : E) : tang a F u = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [tang]
  obtain ⟨n1, n2⟩ := polar ha
  have h1 := hasDerivAt_kick ‖a‖ 0 n1 hu
  have e0 : kick (0 * ‖a‖) (‖a‖⁻¹ • a) u = u := by simp [kick, Z]
  rw [e0, n2] at h1
  have h2 := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 e0.symm
  have h3 : (F ∘ fun t => kick (t * ‖a‖) (‖a‖⁻¹ • a) u) = fun _ => 0 := by
    funext t; exact h _ (norm_kick _ n1 hu)
  rw [h3] at h2
  exact h2.unique (hasDerivAt_const _ _)

/-- A function whose tangent derivatives vanish on the unit sphere is constant there. -/
theorem sphere_const [FiniteDimensional ℝ E] (hD : 2 ≤ Module.finrank ℝ E) {G : E → ℝ} (hG : Differentiable ℝ G)
    (h : ∀ u, ‖u‖ = 1 → ∀ a, tang a G u = 0) (u v : Dir E) : G u = G v := by
  obtain ⟨n, n1, n2, n3⟩ := NoisyStep.exists_normal hD (v : E) u
  have hu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir]; norm_num
  have hn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, n1]; norm_num
  have n2' : ⟪n, (u : E)⟫ = 0 := by rw [real_inner_comm]; exact n2
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → E, γ = fun t => cos t • (u : E) + sin t • n := ⟨_, rfl⟩
  have d : ∀ t, HasDerivAt γ (-sin t • (u : E) + cos t • n) t := fun t => by
    rw [hγ]; exact ((hasDerivAt_cos t).smul_const _).add ((hasDerivAt_sin t).smul_const _)
  have nγ : ∀ t, ‖γ t‖ = 1 := fun t => by
    have : ‖γ t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hγ]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hu, hn, n2, n2']
      nlinarith [sin_sq_add_cos_sq t]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have oγ : ∀ t, ⟪γ t, -sin t • (u : E) + cos t • n⟫ = 0 := fun t => by
    rw [hγ]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hu, hn, n2, n2']
    ring
  have dG : ∀ t, HasDerivAt (G ∘ γ) 0 t := fun t => by
    have h1 := (hG (γ t)).hasFDerivAt.comp_hasDerivAt t (d t)
    have h2 := h (γ t) (nγ t) (-sin t • (u : E) + cos t • n)
    rw [tang, oγ, zero_smul, sub_zero] at h2
    rwa [h2] at h1
  have c := is_const_of_deriv_eq_zero (fun t => (dG t).differentiableAt) (fun t => (dG t).deriv) 0
    (arccos ⟪(v : E), (u : E)⟫)
  have b := abs_real_inner_le_norm (v : E) (u : E)
  rw [norm_dir, norm_dir, one_mul, abs_le] at b
  have e0 : γ 0 = u := by rw [hγ]; simp
  have e1 : γ (arccos ⟪(v : E), (u : E)⟫) = v := by
    rw [hγ]
    beta_reduce
    rw [cos_arccos b.1 b.2, sin_arccos]
    rw [norm_dir, one_pow] at n3
    exact n3.symm
  simpa [e0, e1] using c

/-! ### The convex function `ψ(r) = √(1 + r²) - 1` -/

/-- The convex function of the dissipation argument. -/
noncomputable def psi (r : ℝ) : ℝ := √(1 + r ^ 2) - 1

/-- Its derivative. -/
noncomputable def psi1 (r : ℝ) : ℝ := r / √(1 + r ^ 2)

/-- Its second derivative. -/
noncomputable def psi2 (r : ℝ) : ℝ := 1 / (√(1 + r ^ 2) * (1 + r ^ 2))

theorem pos1 (r : ℝ) : 0 < 1 + r ^ 2 := by positivity

theorem hasDerivAt_psi (r : ℝ) : HasDerivAt psi (psi1 r) r := by
  have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  have h2 := (h1.sqrt (pos1 r).ne').sub_const 1
  refine h2.congr_deriv ?_
  rw [psi1]
  have := Real.sqrt_pos.mpr (pos1 r)
  field_simp

theorem hasDerivAt_psi1 (r : ℝ) : HasDerivAt psi1 (psi2 r) r := by
  have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  have h2 := (hasDerivAt_id r).div (h1.sqrt (pos1 r).ne') (Real.sqrt_pos.mpr (pos1 r)).ne'
  refine h2.congr_deriv ?_
  rw [psi2]
  have h3 := Real.sqrt_pos.mpr (pos1 r)
  have h4 := Real.sq_sqrt (pos1 r).le
  simp only [id]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  rw [h4]; ring

theorem contDiff_psi : ContDiff ℝ 1 psi := by
  unfold psi
  exact ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun r => (pos1 r).ne').sub contDiff_const

theorem contDiff_psi1 : ContDiff ℝ 1 psi1 := by
  unfold psi1
  exact contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun r => (pos1 r).ne')
    fun r => (Real.sqrt_pos.mpr (pos1 r)).ne'

theorem continuous_psi2 : Continuous psi2 := by
  have h : Continuous fun r : ℝ => √(1 + r ^ 2) * (1 + r ^ 2) := by fun_prop
  exact continuous_const.div h fun r => (mul_pos (Real.sqrt_pos.mpr (pos1 r)) (pos1 r)).ne'

theorem psi2_pos (r : ℝ) : 0 < psi2 r := by
  have := Real.sqrt_pos.mpr (pos1 r)
  unfold psi2; positivity

theorem abs_psi_le (r : ℝ) : |psi r| ≤ |r| := by
  have h1 : 1 ≤ √(1 + r ^ 2) := by rw [Real.one_le_sqrt]; nlinarith [sq_nonneg r]
  have h2 : √(1 + r ^ 2) ≤ 1 + |r| := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs r, abs_nonneg r]
  rw [psi, abs_of_nonneg (by linarith)]; linarith

end RTS.AnisoUnique
