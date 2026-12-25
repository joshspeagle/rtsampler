import RTS.Collapse.RankTwoThree.StrongScoreGenerator
import RTS.Collapse.RankTwoThree.RankTwoInequalities
import RTS.Collapse.RankTwoThree.CollapseRankThree

/-!
# The test function for noise of rank two (paper: `res:collapse-two`)

The null factor is Gaussian, `s_null(x₀ + y) = - m y`. With `ω² = c m`, `η = ω² |y|²`, `w = e^{-η/2}`, `b = |P_{V^⊥} u|²`,
`R = 1 + δ - w² (1 - b)` and `H = w² b - (1 - w²)` the test function is
`F = - log R - γ w u·y / R - γ w u·y H / (2 R²) - ½ log (δ + w² (b η - ω² (u·y)²))`. `tf2_gen` is the exact value of the generator.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RankTwoTest

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried RankJet RankFrame RankThree RankCollapse RankStrongReal RankStrongFrame RankTwoReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}

/-! ### Reciprocals and logarithms -/

section rules
variable {c τ r : ℝ} {s : E → E} {z : Phase E} {S2 q a : ℝ} {f : E × E → ℝ} {R v B : ℝ}

theorem K_inv (F : Fr V c τ r s z S2 q a) (h : K V c τ r s z f R v 0 B) (R0 : 0 < R) :
    K V c τ r s z (fun w => (f w)⁻¹) R⁻¹ (-(v / R ^ 2) + 2 * (B ^ 2 * a) / R ^ 3) 0 (-(B / R ^ 2)) := by
  have d1 : ∀ᶠ t in 𝓝 R, HasDerivAt (fun t : ℝ => t⁻¹) (-(t ^ 2)⁻¹) t := by
    filter_upwards [lt_mem_nhds R0] with t ht
    exact hasDerivAt_inv ht.ne'
  have d2 : HasDerivAt (fun t : ℝ => -(t ^ 2)⁻¹) (2 / R ^ 3) R := by
    refine ((hasDerivAt_pow 2 R).fun_inv (pow_ne_zero 2 R0.ne')).fun_neg.congr_deriv ?_
    push_cast; field_simp
  refine (h.comp F (φ := fun t => t⁻¹) (φ' := fun t => -(t ^ 2)⁻¹) (d := 2 / R ^ 3) (contDiffAt_inv ℝ R0.ne') d1 d2).of_eq
    rfl ?_ (by ring) (by ring)
  rw [gq]; ring

theorem K_log (F : Fr V c τ r s z S2 q a) (h : K V c τ r s z f R v 0 B) (R0 : 0 < R) :
    K V c τ r s z (fun w => Real.log (f w)) (Real.log R) (v / R - B ^ 2 * a / R ^ 2) 0 (B / R) := by
  have d1 : ∀ᶠ t in 𝓝 R, HasDerivAt Real.log ((fun t : ℝ => t⁻¹) t) t := by
    filter_upwards [lt_mem_nhds R0] with t ht using Real.hasDerivAt_log ht.ne'
  refine (h.comp F (Real.contDiffAt_log.mpr R0.ne') d1 (hasDerivAt_inv R0.ne')).of_eq rfl ?_ (by ring) (by ring)
  rw [gq]; ring

end rules

/-! ### The test function -/

/-- `ω² |x_null - x₀|²`. -/
noncomputable def et (μ : ℝ) (x₀ : Vᗮ) (x : E) : ℝ := μ * ‖disp x₀ x‖ ^ 2

theorem contDiff_et {n : WithTop ℕ∞} (μ : ℝ) (x₀ : Vᗮ) : ContDiff ℝ n (et μ x₀) :=
  contDiff_const.mul ((contDiff_disp x₀).norm_sq ℝ)

theorem inner_disp (x₀ : Vᗮ) (x v : E) : ⟪disp x₀ x, Vᗮ.starProjection v⟫ = ⟪v, disp x₀ x⟫ := by
  rw [← symm_proj, Vᗮ.starProjection_eq_self_iff.mpr (disp_mem x₀ x), real_inner_comm]

theorem fderiv_et (μ : ℝ) (x₀ : Vᗮ) (x v : E) : fderiv ℝ (et μ x₀) x v = 2 * μ * ⟪v, disp x₀ x⟫ := by
  have h1 : HasFDerivAt (disp x₀) (fderiv ℝ (disp x₀) x) x :=
    (((contDiff_disp (n := 1) x₀).differentiable one_ne_zero) x).hasFDerivAt
  have h2 : HasFDerivAt (et μ x₀) _ x := h1.norm_sq.const_mul μ
  rw [h2.fderiv]
  change μ * (2 • ⟪disp x₀ x, fderiv ℝ (disp x₀) x v⟫) = _
  rw [fderiv_disp, inner_disp, two_nsmul]; ring

/-- The null potential. -/
noncomputable def gpot (m : ℝ) (x₀ x : Vᗮ) : ℝ := m / 2 * ‖x - x₀‖ ^ 2

/-- The null score. -/
noncomputable def gsc (m : ℝ) (x₀ x : Vᗮ) : Vᗮ := -(m • (x - x₀))

theorem contDiff_gpot {n : WithTop ℕ∞} (m : ℝ) (x₀ : Vᗮ) : ContDiff ℝ n (gpot m x₀) :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)

theorem gpot_grad (m : ℝ) (x₀ x v : Vᗮ) : fderiv ℝ (gpot m x₀) x v = -⟪gsc m x₀ x, v⟫ := by
  have h2 : HasFDerivAt (gpot m x₀) _ x := ((hasFDerivAt_id x).sub_const x₀).norm_sq.const_mul (m / 2)
  rw [h2.fderiv, gsc, inner_neg_left, neg_neg, real_inner_smul_left]
  change m / 2 * (2 • ⟪x - x₀, v⟫) = _
  rw [two_nsmul]; ring

theorem wt_gpot (c m : ℝ) (x₀ : Vᗮ) (x : E) : wt V (c / 2) (gpot m x₀) x = exp (-(et (c * m) x₀ x / 2)) := by
  have e1 : ‖Vᗮ.orthogonalProjectionOnto x - x₀‖ = ‖disp x₀ x‖ := by rw [disp_eq]; rfl
  rw [wt, gpot, e1, et]; congr 1; ring

/-- `δ + w² (b η - ω² (v·y)²)`. -/
noncomputable def la (c m δ : ℝ) (x₀ : Vᗮ) (z : E × E) : ℝ :=
  δ + (wt V (c / 2) (gpot m x₀) z.1 * wt V (c / 2) (gpot m x₀) z.1) *
    (qd Vᗮ z.2 * et (c * m) x₀ z.1 + (-(c * m)) * (⟪z.2, disp x₀ z.1⟫ * ⟪z.2, disp x₀ z.1⟫))

/-- `γ w v·y / R`. -/
noncomputable def cg (c m γ δ : ℝ) (x₀ : Vᗮ) (z : E × E) : ℝ :=
  (γ * (wt V (c / 2) (gpot m x₀) z.1 * ⟪z.2, disp x₀ z.1⟫)) * (dd V c δ (gpot m x₀) z)⁻¹

/-- `H / R`. -/
noncomputable def ch (c m δ : ℝ) (x₀ : Vᗮ) (z : E × E) : ℝ :=
  (-1 + (wt V (c / 2) (gpot m x₀) z.1 * wt V (c / 2) (gpot m x₀) z.1) * (1 + qd Vᗮ z.2)) * (dd V c δ (gpot m x₀) z)⁻¹

/-- The test function. -/
noncomputable def tf2 (c m γ δ : ℝ) (x₀ : Vᗮ) (z : E × E) : ℝ :=
  (-1) * (Real.log (dd V c δ (gpot m x₀) z) + cg c m γ δ x₀ z + 1 / 2 * (cg c m γ δ x₀ z * ch c m δ x₀ z) +
    1 / 2 * Real.log (la c m δ x₀ z))

/-- **The exact value of the generator on the test function.** -/
theorem tf2_gen {c τ r m δ : ℝ} (hγ : 0 < rate c τ r) (hk : Module.finrank ℝ V = 2) (sd : V → V) (x₀ : Vᗮ) (z : Phase E)
    {w b η ζ p ε ξ R Λ : ℝ} (hw : w = wt V (c / 2) (gpot m x₀) z.1) (hb : b = qd Vᗮ (z.2 : E)) (hη : η = et (c * m) x₀ z.1)
    (hζ : ζ = ⟪(z.2 : E), disp x₀ z.1⟫) (hp : p = c / rate c τ r * ⟪(z.2 : E), (sd (V.orthogonalProjectionOnto z.1) : E)⟫)
    (hξ : ξ ^ 2 = c * m * ζ ^ 2) (hε : ε * ξ = rate c τ r * ζ) (hR : R = 1 + δ - w ^ 2 * (1 - b)) (R0 : 0 < R)
    (hΛ : Λ = w ^ 2 * (b * η - ξ ^ 2)) (L0 : 0 < δ + Λ) :
    gen (1 / 2) c τ (score V sd (gsc m x₀)) (fun _ => r • V.starProjection) (tf2 c m (rate c τ r) δ x₀) (up z) =
      rate c τ r * gp p ε b (w ^ 2 * b / R) (w * (b - η) / R) ((w ^ 2 * b - (1 - w ^ 2)) / R) (w * ξ / R) w (Λ / (δ + Λ)) := by
  obtain ⟨γ, hγ'⟩ : ∃ γ, γ = rate c τ r := ⟨_, rfl⟩
  have γ0 : 0 < γ := by rw [hγ']; exact hγ
  obtain ⟨a, ha⟩ : ∃ a, a = qd V (z.2 : E) := ⟨_, rfl⟩
  have hab : a = 1 - b := by
    have h1 := one_sub_qd (V := V) (norm_dir z.2)
    rw [← qd_eq] at h1
    rw [ha, hb]; linarith
  have k2 : (Module.finrank ℝ V : ℝ) = 2 := by rw [hk]; norm_num
  obtain ⟨S2, hS2⟩ : ∃ S2, S2 = (c / rate c τ r) ^ 2 * ⟪V.starProjection (score V sd (gsc m x₀) z.1), score V sd (gsc m x₀) z.1⟫ :=
    ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q', q' = c / rate c τ r * ⟪V.starProjection (z.2 : E), score V sd (gsc m x₀) z.1⟫ := ⟨_, rfl⟩
  have F : Fr V c τ r (score V sd (gsc m x₀)) z S2 q' a := ⟨hγ, hS2.symm, hq'.symm, ha.symm⟩
  have sn : ∀ v : E, ⟪v, (gsc m x₀ (Vᗮ.orthogonalProjectionOnto z.1) : E)⟫ = -(m * ⟪v, disp x₀ z.1⟫) := fun v => by
    rw [gsc, Submodule.coe_neg, Submodule.coe_smul, inner_neg_right, real_inner_smul_right]; rfl
  have Y : c * m * ‖disp x₀ z.1‖ ^ 2 = η := by rw [hη, et]
  have hq : c / rate c τ r * ⟪(z.2 : E), score V sd (gsc m x₀) z.1⟫ = p - c * m / γ * ζ := by
    rw [inner_score, sn, hp, ← hζ, hγ']; ring
  have hqn : c / rate c τ r * ⟪Vᗮ.starProjection (z.2 : E), score V sd (gsc m x₀) z.1⟫ = -(c * m / γ * ζ) := by
    rw [perp_score, sn, ← hζ, hγ']; ring
  -- the building blocks
  have cw : ContDiff ℝ 2 (wt V (c / 2) (gpot m x₀)) := contDiff_wt (c / 2) (contDiff_gpot m x₀)
  have kw : K V c τ r (score V sd (gsc m x₀)) z (fun z => wt V (c / 2) (gpot m x₀) z.1) w (-(c * m / γ * ζ * w)) 0 0 := by
    refine (K.pos hγ cw).of_eq hw.symm ?_ rfl rfl
    rw [fderiv_wt (c / 2) (contDiff_gpot m x₀) (gpot_grad m x₀), real_inner_comm, sn, ← hw, ← hζ, ← hγ']; ring
  have kb : K V c τ r (score V sd (gsc m x₀)) z (fun z => qd Vᗮ z.2) b
      (-2 * (c * m / γ * ζ) - 2 * (p - c * m / γ * ζ + (2 - 3 * a)) * b) 0 (-(2 * b)) := by
    refine (K.wn hγ hq hqn hb.symm).of_eq rfl ?_ rfl rfl
    rw [k2, ← ha]; ring
  have kz : K V c τ r (score V sd (gsc m x₀)) z (fun z => ⟪z.2, disp x₀ z.1⟫) ζ
      ((b - η) / γ - (p - c * m / γ * ζ + (2 - 2 * a)) * ζ) 0 (-ζ) := by
    refine ⟨hζ.symm, (J.perp (contDiff_disp x₀) (disp_mem x₀)).of_eq ?_ (by ring) (by rw [hζ])⟩
    have e1 : c * ⟪(z.2 : E), score V sd (gsc m x₀) z.1⟫ = γ * (p - c * m / γ * ζ) := by
      rw [← hq, hγ']; field_simp
    have e2 : c * ⟪score V sd (gsc m x₀) z.1, disp x₀ z.1⟫ = -η := by
      rw [sd_perp _ _ _ (disp_mem x₀ z.1), real_inner_comm, sn, real_inner_self_eq_norm_sq, ← Y]; ring
    have e3 : ⟪(z.2 : E), Vᗮ.starProjection (z.2 : E)⟫ = b := by rw [hb, qd]
    rw [fderiv_disp, e1, e2, e3, k2, ← ha, ← hζ, ← hγ']; field_simp; ring
  have ke : K V c τ r (score V sd (gsc m x₀)) z (fun z => et (c * m) x₀ z.1) η (2 * (c * m) * ζ / γ) 0 0 := by
    refine (K.pos hγ (contDiff_et (c * m) x₀)).of_eq hη.symm ?_ rfl rfl
    rw [fderiv_et, ← hζ, ← hγ']
  -- the combinations
  have kR : K V c τ r (score V sd (gsc m x₀)) z (dd V c δ (gpot m x₀)) R (-2 * (p + 2 - 3 * a) * (w ^ 2 * b)) 0 (-(2 * (w ^ 2 * b))) := by
    refine ((K.const (1 + δ)).add (K.smul (-1) ((kw.mul F kw).mul F ((K.const 1).add (K.smul (-1) kb))))).of_eq ?_ ?_ ?_ ?_
    · rw [hR]; ring
    · simp only [gq]; rw [hab]; field_simp; ring
    · ring
    · ring
  have kG : K V c τ r (score V sd (gsc m x₀)) z (fun z => rate c τ r * (wt V (c / 2) (gpot m x₀) z.1 * ⟪z.2, disp x₀ z.1⟫)) (γ * (w * ζ))
      (w * (b - η) - (p + 2 - 2 * a) * (γ * (w * ζ))) 0 (-(γ * (w * ζ))) := by
    refine (K.smul (rate c τ r) (kw.mul F kz)).of_eq (by rw [← hγ']) ?_ (by ring) (by rw [← hγ']; ring)
    simp only [gq]; rw [← hγ']; field_simp; ring
  have kH : K V c τ r (score V sd (gsc m x₀)) z (fun z => -1 + (wt V (c / 2) (gpot m x₀) z.1 * wt V (c / 2) (gpot m x₀) z.1) * (1 + qd Vᗮ z.2))
      (w ^ 2 * b - (1 - w ^ 2)) (-4 * (c * m / γ * ζ) * w ^ 2 - 2 * (p + 2 - 3 * a) * (w ^ 2 * b)) 0 (-(2 * (w ^ 2 * b))) := by
    refine ((K.const (-1)).add ((kw.mul F kw).mul F ((K.const 1).add kb))).of_eq (by ring) ?_ (by ring) (by ring)
    simp only [gq]; ring
  have kL : K V c τ r (score V sd (gsc m x₀)) z (la c m δ x₀) (δ + Λ) (-2 * (p + 2 - 3 * a) * Λ) 0 (-(2 * Λ)) := by
    refine ((K.const δ).add ((kw.mul F kw).mul F ((kb.mul F ke).add (K.smul (-(c * m)) (kz.mul F kz))))).of_eq ?_ ?_ (by ring) ?_
    · rw [hΛ, hξ]; ring
    · simp only [gq]; rw [hΛ, hξ]; field_simp; ring
    · rw [hΛ, hξ]; ring
  have kI := K_inv F kR R0
  obtain ⟨α, hα⟩ : ∃ α, α = w ^ 2 * b / R := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = w * (b - η) / R := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = γ * (w * ζ) / R := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = (w ^ 2 * b - (1 - w ^ 2)) / R := ⟨_, rfl⟩
  have kg : K V c τ r (score V sd (gsc m x₀)) z (cg c m (rate c τ r) δ x₀) g (T + g * x1 p a α) 0 (g * (2 * α - 1)) := by
    refine (kG.mul F kI).of_eq (by rw [hg]; rfl) ?_ (by ring) ?_
    · simp only [gq, x1]; rw [hT, hg, hα]; field_simp; ring
    · rw [hg, hα]; field_simp; ring
  have kh : K V c τ r (score V sd (gsc m x₀)) z (ch c m δ x₀) h (-4 * (c * m / γ * ζ) * w ^ 2 / R + x2 p a α * (h - 1)) 0
      (2 * α * (h - 1)) := by
    refine (kH.mul F kI).of_eq (by rw [hh]; rfl) ?_ (by ring) ?_
    · simp only [gq, x2]; rw [hh, hα]; field_simp; ring
    · rw [hh, hα]; field_simp; ring
  have k := K.smul (-1) ((((K_log F kR R0).add kg).add (K.smul (1 / 2) (kg.mul F kh))).add (K.smul (1 / 2) (K_log F kL L0)))
  have g1 := k.gen
  have g2 : gen (1 / 2) c τ (score V sd (gsc m x₀)) (fun _ => r • V.starProjection) (tf2 c m (rate c τ r) δ x₀) (up z) = _ := g1
  rw [g2]
  congr 1
  -- the two ways to write the cross term
  have c1 : ε * (w * ξ / R) = g := by
    rw [hg, show ε * (w * ξ / R) = w * (ε * ξ) / R by ring, hε, ← hγ']; ring
  have c2 : g * (-4 * (c * m / γ * ζ) * w ^ 2 / R) = -(4 * w * (w * ξ / R) ^ 2) := by
    rw [show -(4 * w * (w * ξ / R) ^ 2) = -(4 * w * w ^ 2 * ξ ^ 2 / R ^ 2) by ring, hξ, hg]; field_simp
  have c3 : -2 * (p + 2 - 3 * a) * (w ^ 2 * b) / R - (-(2 * (w ^ 2 * b))) ^ 2 * a / R ^ 2 = -(2 * α * (p + 2 - 3 * a + 2 * a * α)) := by
    rw [hα]; field_simp; ring
  have c4 : -2 * (p + 2 - 3 * a) * Λ / (δ + Λ) - (-(2 * Λ)) ^ 2 * a / (δ + Λ) ^ 2 =
      -(2 * (Λ / (δ + Λ)) * (p + 2 - 3 * a + 2 * a * (Λ / (δ + Λ)))) := by field_simp; ring
  rw [c3, c4, ← hα, ← hT, ← hh, gp, c1, ← hab]
  simp only [gq]
  linear_combination (-(1 / 2)) * c2

end RTS.RankTwoTest
