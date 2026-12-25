import RTS.Collapse.LowRankNoise.TransverseModes

/-!
# Collapse of the stationary laws onto `𝓜` (paper: `res:collapse`)

The noise has covariance `r² P_V`, `k = dim V`, and the target is `π_data ⊗ π_null`. `mode_X2`, `mode_XU`, `mode_U2`
give the exact action of the generator on the second moments of a transverse mode. `gen_weight` is the exact identity
`𝓛 (e^{-2 c L_null} |P_V u|²) = 2 e^{-2 c L_null} |P_{V^⊥} u|² (c u·s_data + γ_𝓜 (k - (2 + 2 λ) |P_V u|²))`.
`collapse`: if `c sup |s_data| < γ_𝓜 (k - 2 - 2 λ)`, every probability law that the generator annihilates is carried
by `𝓜`. `collapse_limit`: so is every weak limit of stationary laws of the chain as the step size tends to zero.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoTransverse

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}

/-- The rate of the noise on `𝓜`. -/
noncomputable def rate (c τ r : ℝ) : ℝ := (c * τ) ^ 2 / 2 * r ^ 2

theorem gen_prod (lam c τ r : ℝ) (s : E → E) {η G : E → ℝ} (hη : ContDiff ℝ 2 η) (hG : ContDiff ℝ 2 G) (z : Phase E) :
    gen lam c τ s (fun _ => r • V.starProjection) (fun z => η z.1 * G z.2) (up z) =
      fderiv ℝ η z.1 (z.2 : E) * G (z.2 : E) +
        η z.1 * vg lam c ((c * τ) ^ 2 / 2) (s z.1) (r ^ 2 • V.starProjection) G (z.2 : E) := by
  rw [gen_eq, cov_proj, genC_prod _ _ _ _ _ hη hG]; rfl

theorem contDiff_mode (x₀ e : E) : ContDiff ℝ 2 fun x : E => ⟪x - x₀, e⟫ :=
  (contDiff_id.sub contDiff_const).inner ℝ contDiff_const

theorem fderiv_mode (x₀ e x u : E) : fderiv ℝ (fun x : E => ⟪x - x₀, e⟫) x u = ⟪u, e⟫ := by
  have h : HasFDerivAt (fun x : E => ⟪x - x₀, e⟫) (innerSL ℝ e) x := by
    have : (fun x : E => ⟪x - x₀, e⟫) = fun x => innerSL ℝ e x - ⟪x₀, e⟫ := funext fun x => by
      rw [inner_sub_left, real_inner_comm]; rfl
    rw [this]; exact (innerSL ℝ e).hasFDerivAt.sub_const _
  rw [h.fderiv]; exact real_inner_comm _ _

theorem contDiff_dir (e : E) : ContDiff ℝ 2 fun u : E => ⟪u, e⟫ := contDiff_id.inner ℝ contDiff_const

/-- `res:collapse`: `𝓛 (X²) = 2 X U`. -/
theorem mode_X2 (lam c τ r : ℝ) (s : E → E) (x₀ e : E) (z : Phase E) :
    gen lam c τ s (fun _ => r • V.starProjection) (fun z => ⟪z.1 - x₀, e⟫ ^ 2) (up z) =
      2 * ⟪z.1 - x₀, e⟫ * ⟪(z.2 : E), e⟫ := by
  have h := gen_prod (V := V) lam c τ r s (η := fun x => ⟪x - x₀, e⟫ ^ 2) (G := fun _ => 1)
    ((contDiff_mode x₀ e).pow 2) contDiff_const z
  simp only [mul_one, vg_one, mul_zero, add_zero] at h
  rw [h]
  have d : HasFDerivAt (fun x : E => ⟪x - x₀, e⟫) (fderiv ℝ (fun x : E => ⟪x - x₀, e⟫) z.1) z.1 :=
    (((contDiff_mode x₀ e).differentiable two_ne_zero) z.1).hasFDerivAt
  rw [(d.pow 2).fderiv]
  change (2 • ⟪z.1 - x₀, e⟫ ^ 1) * fderiv ℝ (fun x : E => ⟪x - x₀, e⟫) z.1 (z.2 : E) = _
  rw [fderiv_mode, pow_one, nsmul_eq_mul]; push_cast; ring

/-- `res:collapse`: `𝓛 (X U) = U² + X (c (s_e - (u·s) U) - γ_𝓜 (k - (1 + 2 λ) |P_V u|²) U)`. -/
theorem mode_XU (lam c τ r : ℝ) (s : E → E) (x₀ : E) {e : E} (he : e ∈ Vᗮ) (z : Phase E) :
    gen lam c τ s (fun _ => r • V.starProjection) (fun z => ⟪z.1 - x₀, e⟫ * ⟪z.2, e⟫) (up z) =
      ⟪(z.2 : E), e⟫ ^ 2 + ⟪z.1 - x₀, e⟫ * (c * (⟪s z.1, e⟫ - ⟪(z.2 : E), s z.1⟫ * ⟪(z.2 : E), e⟫) -
        rate c τ r * (Module.finrank ℝ V - (1 + 2 * lam) * qd V (z.2 : E)) * ⟪(z.2 : E), e⟫) := by
  rw [gen_prod (V := V) lam c τ r s (contDiff_mode x₀ e) (contDiff_dir e) z, vg_U _ _ _ _ _ _ he,
    fderiv_mode, rate]
  ring

/-- `res:collapse`: `𝓛 (U²) = 2 c (s_e - (u·s) U) U - 2 γ_𝓜 (k - (2 + 2 λ) |P_V u|²) U²`. -/
theorem mode_U2 (lam c τ r : ℝ) (s : E → E) {e : E} (he : e ∈ Vᗮ) (z : Phase E) :
    gen lam c τ s (fun _ => r • V.starProjection) (fun z => ⟪z.2, e⟫ ^ 2) (up z) =
      2 * c * (⟪s z.1, e⟫ - ⟪(z.2 : E), s z.1⟫ * ⟪(z.2 : E), e⟫) * ⟪(z.2 : E), e⟫ -
        2 * rate c τ r * (Module.finrank ℝ V - (2 + 2 * lam) * qd V (z.2 : E)) * ⟪(z.2 : E), e⟫ ^ 2 := by
  have h := gen_prod (V := V) lam c τ r s (η := fun _ => 1) contDiff_const ((contDiff_dir e).pow 2) z
  simp only [one_mul] at h
  rw [h, vg_U2 _ _ _ _ _ _ he, (hasFDerivAt_const (1 : ℝ) z.1).fderiv, rate]
  simp

/-! ### The weight -/

theorem vg_congr (lam c γ : ℝ) (S : E) (C : E →L[ℝ] E) {G G' : E → ℝ} {u : E} (h : G =ᶠ[𝓝 u] G') :
    vg lam c γ S C G u = vg lam c γ S C G' u := by
  rw [vg, vg, h.fderiv_eq, h.fderiv.fderiv_eq]

theorem qd_eq (u : E) : qd V u = ‖V.starProjection u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, symm_proj, idem_proj, qd]

theorem qd_nonneg (u : E) : 0 ≤ qd V u := by rw [qd_eq]; positivity

theorem one_sub_qd {u : E} (hu : ‖u‖ = 1) : 1 - qd V u = ‖Vᗮ.starProjection u‖ ^ 2 := by
  have h := V.norm_sq_eq_add_norm_sq_starProjection u
  rw [hu] at h
  rw [qd_eq]; linarith

theorem contDiff_qd {n : WithTop ℕ∞} : ContDiff ℝ n (qd V) := contDiff_id.inner ℝ V.starProjection.contDiff

/-- The generator on `η(x) |P_V u|²`, in the form that the cutoffs need. -/
theorem gen_weight (lam c τ r : ℝ) (sd : V → V) (sn : Vᗮ → Vᗮ) {η G : E → ℝ} (hη : ContDiff ℝ 2 η)
    (hG : ContDiff ℝ 2 G) (z : Phase E) (hz : G =ᶠ[𝓝 (z.2 : E)] qd V) :
    gen lam c τ (score V sd sn) (fun _ => r • V.starProjection) (fun z => η z.1 * G z.2) (up z) =
      (fderiv ℝ η z.1 (z.2 : E) - 2 * c * ⟪(sn (Vᗮ.orthogonalProjectionOnto z.1) : E), (z.2 : E)⟫ * η z.1) *
        qd V (z.2 : E) + 2 * η z.1 * (1 - qd V (z.2 : E)) *
        (c * ⟪(sd (V.orthogonalProjectionOnto z.1) : E), (z.2 : E)⟫ +
          rate c τ r * (Module.finrank ℝ V - (2 + 2 * lam) * qd V (z.2 : E))) := by
  have a1 : ⟪score V sd sn z.1, V.starProjection (z.2 : E)⟫ =
      ⟪(sd (V.orthogonalProjectionOnto z.1) : E), (z.2 : E)⟫ := by
    rw [score, inner_add_left, ← symm_proj, ← symm_proj, V.starProjection_eq_self_iff.mpr (sd _).2,
      V.starProjection_apply_eq_zero_iff.mpr (sn _).2, inner_zero_left, add_zero]
  have a2 : ⟪(z.2 : E), score V sd sn z.1⟫ = ⟪(sd (V.orthogonalProjectionOnto z.1) : E), (z.2 : E)⟫ +
      ⟪(sn (Vᗮ.orthogonalProjectionOnto z.1) : E), (z.2 : E)⟫ := by
    rw [score, inner_add_right, real_inner_comm _ (z.2 : E), real_inner_comm _ (z.2 : E)]
  rw [gen_prod (V := V) lam c τ r _ hη hG z, vg_congr _ _ _ _ _ hz, hz.eq_of_nhds, vg_qd, a1, a2, rate]
  ring

/-- The weight `e^{-2 c L_null(x_null)}`. -/
noncomputable def wt (V : Submodule ℝ E) (c : ℝ) (Ln : Vᗮ → ℝ) (x : E) : ℝ :=
  exp (-(2 * c * Ln (Vᗮ.orthogonalProjectionOnto x)))

theorem contDiff_wt {n : WithTop ℕ∞} (c : ℝ) {Ln : Vᗮ → ℝ} (hn : ContDiff ℝ n Ln) : ContDiff ℝ n (wt V c Ln) :=
  contDiff_exp.comp (contDiff_const.mul (hn.comp Vᗮ.orthogonalProjectionOnto.contDiff)).neg

theorem fderiv_wt (c : ℝ) {Ln : Vᗮ → ℝ} (hn : ContDiff ℝ 1 Ln) {sn : Vᗮ → Vᗮ}
    (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) (x u : E) :
    fderiv ℝ (wt V c Ln) x u = 2 * c * ⟪(sn (Vᗮ.orthogonalProjectionOnto x) : E), u⟫ * wt V c Ln x := by
  have h1 := ((hn.differentiable one_ne_zero) (Vᗮ.orthogonalProjectionOnto x)).hasFDerivAt.comp x
    (Vᗮ.orthogonalProjectionOnto).hasFDerivAt
  have h2 : fderiv ℝ (wt V c Ln) x = _ := ((h1.const_mul (2 * c)).neg.exp).fderiv
  rw [h2]
  change exp (-(2 * c * Ln (Vᗮ.orthogonalProjectionOnto x))) *
    -((2 * c) * fderiv ℝ Ln (Vᗮ.orthogonalProjectionOnto x) (Vᗮ.orthogonalProjectionOnto u)) = _
  rw [gn, wt, ← Vᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left (sn _) u]
  ring

/-- `res:collapse`: `𝓛 (e^{-2 c L_null} |P_V u|²) = 2 e^{-2 c L_null} |P_{V^⊥} u|² (c u·s_data +
γ_𝓜 (k - (2 + 2 λ) |P_V u|²))`. -/
theorem gen_wt (lam c τ r : ℝ) (sd : V → V) {Ln : Vᗮ → ℝ} (hn : ContDiff ℝ 2 Ln) {sn : Vᗮ → Vᗮ}
    (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) (z : Phase E) :
    gen lam c τ (score V sd sn) (fun _ => r • V.starProjection) (fun z => wt V c Ln z.1 * qd V z.2) (up z) =
      2 * wt V c Ln z.1 * ‖Vᗮ.starProjection (z.2 : E)‖ ^ 2 *
        (c * ⟪(sd (V.orthogonalProjectionOnto z.1) : E), (z.2 : E)⟫ +
          rate c τ r * (Module.finrank ℝ V - (2 + 2 * lam) * qd V (z.2 : E))) := by
  rw [gen_weight lam c τ r sd sn (contDiff_wt c hn) contDiff_qd z (Filter.EventuallyEq.refl _ _),
    fderiv_wt c (hn.of_le one_le_two) gn, one_sub_qd (norm_dir z.2)]
  ring

end RTS.AnisoTransverse
