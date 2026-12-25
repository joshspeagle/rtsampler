import RTS.Collapse.LimitProcess.ExactDirectionalScheme
import RTS.Collapse.IsotropicNoise.ManifoldUniqueness

/-!
# Which laws the limit semigroup keeps (paper: `thm:aniso`(iv), `prop:directional`(ii))

`P_t` is the limit semigroup of the averaged DKD chain (`AnisoProcess.P`), `ρ = e^{-c (D-1) L} dx ⊗ Unif` a finite measure.

* `keeps`: `ρ` is invariant under every `P_t` if the covariance is a multiple of the identity at every position or `D = 2 λ`.
* `keeps_iff`: for `D ≠ 2 λ` and positive noise this happens only then.
* `keeps_dir`: with the friction of the directional thermostat `ρ` is invariant for every noise matrix.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal ContDiff

set_option linter.unusedSectionVars false

namespace RTS.AnisoLimitLaw

open Sampler FlowMap FlowInvariance AnisoKick AnisoGenerator AnisoCompare AnisoScheme AnisoChains AnisoSemigroup AnisoKernel AnisoPlain
  AnisoMetro AnisoBalance AnisoInvariance AnisoDirectional AnisoProcess

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

theorem lfst : LocallyLipschitz fun p : E × E => p.1 := LipschitzWith.prod_fst.locallyLipschitz

theorem sqrt_small : Tendsto (fun h : ℝ => √|h|) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Continuous fun h : ℝ => √|h| := by fun_prop
  have h2 := h1.tendsto 0
  simp only [abs_zero, Real.sqrt_zero] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- Every regular scheme with the coefficients of the balanced step has a limit semigroup that keeps `ρ`. -/
theorem preserve [Nontrivial E] {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {ζ : Ω → E}
    {Φ : ℝ → Phase E → Ω → Phase E} {G : E × E → E →L[ℝ] E × E} {B : E × E → E × E} {η : ℝ → ℝ} (H : Reg ν ζ Φ G B η)
    {L : E → ℝ} {s : E → E} (hs : Score L s) {K : E → E →L[ℝ] E} (hK : LocallyLipschitz K) (c τ : ℝ)
    (hG : ∀ z : Phase E, G (up z) = drG c τ (fun p => K p.1) (up z))
    (hB : ∀ z : Phase E, B (up z) = drB (((cod E : ℝ) + 1) / 2) c τ (fun p => s p.1) (fun p => K p.1) (up z))
    [IsFiniteMeasure (rho fun x => c * cod E * L x)] (t : ℝ≥0) : (H.ker t).Invariant (rho fun x => c * cod E * L x) := by
  have H' : Reg (nu E) Prod.fst (bal s K c τ) G B fun h => √|h| :=
    ⟨congr_coef (bal_scheme hs.lip hK c τ) (fun z => (hG z).symm) fun z => (hB z).symm, H.lG, H.lB, sqrt_small⟩
  exact invariant_of_scheme H H' _ (fun h _ _ φ B₀ hφ =>
    (stationary_bal hs hK.continuous c τ h).op (measurable_bal hs.lip hK.continuous c τ h) hφ) t

/-- The drift depends on the shear only through `P_u C u`. -/
theorem drB_shear (lam lam' c τ : ℝ) (s : E → E) (K : E → E →L[ℝ] E) (z : Phase E)
    (h : (lam - lam') • proj (z.2 : E) (cov (K z.1) z.2) = 0) :
    drB lam c τ (fun p => s p.1) (fun p => K p.1) (up z) = drB lam' c τ (fun p => s p.1) (fun p => K p.1) (up z) := by
  have e1 := AnisoForm.sum_quad lam (K z.1) (norm_dir z.2)
  have e2 := AnisoForm.sum_quad lam' (K z.1) (norm_dir z.2)
  have e3 : lam • proj (z.2 : E) (cov (K z.1) z.2) = lam' • proj (z.2 : E) (cov (K z.1) z.2) := by
    rw [← sub_eq_zero, ← sub_smul]; exact h
  have e4 : ∑ j, quad lam (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j)) = ∑ j, quad lam' (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j)) := by
    rw [e1, e2, e3]
  change ((z.2 : E), c • proj (z.2 : E) (s z.1) + (c * τ) ^ 2 • ∑ j, quad lam (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j))) =
    ((z.2 : E), c • proj (z.2 : E) (s z.1) + (c * τ) ^ 2 • ∑ j, quad lam' (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j)))
  rw [e4]

/-- The friction of the directional thermostat turns shear `1/2` into shear `D/2`. -/
theorem drB_dir (c τ : ℝ) (s : E → E) (K : E → E →L[ℝ] E) (z : Phase E) :
    drB (1 / 2) c τ (dscore s K c τ) (fun p => K p.1) (up z) =
      drB (((cod E : ℝ) + 1) / 2) c τ (fun p => s p.1) (fun p => K p.1) (up z) := by
  have e1 := AnisoForm.sum_quad (1 / 2) (K z.1) (norm_dir z.2)
  have e2 := AnisoForm.sum_quad (((cod E : ℝ) + 1) / 2) (K z.1) (norm_dir z.2)
  change ((z.2 : E), c • proj (z.2 : E) (s z.1 - ((cod E : ℝ) / 2 * (c * τ ^ 2)) • cov (K z.1) z.2) +
      (c * τ) ^ 2 • ∑ j, quad (1 / 2) (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j))) =
    ((z.2 : E), c • proj (z.2 : E) (s z.1) + (c * τ) ^ 2 • ∑ j, quad (((cod E : ℝ) + 1) / 2) (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j)))
  rw [e1, e2, sub_eq_add_neg, proj_add, ← neg_smul, proj_smul]
  congr 1
  module

section main

variable [Nontrivial E] {lam : ℝ} {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2) (hκ : IsShear lam κ)
  (c τ : ℝ) {L : E → ℝ} {s : E → E} (hs : Score L s) {K : E → E →L[ℝ] E} (hK : LocallyLipschitz K)

theorem finrank_cod : (Module.finrank ℝ E : ℝ) = cod E + 1 := by
  have h : 0 < Module.finrank ℝ E := Module.finrank_pos
  have h2 : cod E + 1 = Module.finrank ℝ E := by unfold cod; omega
  rw [← h2]; push_cast; ring

/-- **The limit semigroup keeps `ρ` if the covariance is a multiple of the identity everywhere, or if `D = 2 λ`.** -/
theorem keeps [IsFiniteMeasure (rho fun x => c * cod E * L x)]
    (h : (Module.finrank ℝ E : ℝ) = 2 * lam ∨ ∀ x, ∃ a : ℝ, cov (K x) = a • ContinuousLinearMap.id ℝ E) (t : ℝ≥0) :
    (P mκ hκ c τ (hs.lip.comp lfst) (hK.comp lfst) t).Invariant (rho fun x => c * cod E * L x) := by
  refine preserve (plain_reg mκ hκ c τ (hs.lip.comp lfst) (hK.comp lfst)) hs hK c τ (fun z => rfl) (fun z => ?_) t
  refine drB_shear _ _ c τ s K z ?_
  rcases h with h | h
  · rw [finrank_cod] at h
    have e : lam - ((cod E : ℝ) + 1) / 2 = 0 := by linarith
    rw [e, zero_smul]
  · obtain ⟨a, ha⟩ := h z.1
    have e : proj (z.2 : E) (cov (K z.1) z.2) = 0 := by
      rw [ha]
      change proj (z.2 : E) (a • (z.2 : E)) = 0
      rw [proj_smul, proj, real_inner_self_eq_norm_sq, norm_dir]; simp
    rw [e, smul_zero]

theorem score_fderiv (hs : Score L s) (x w : E) : fderiv ℝ L x w = -⟪s x, w⟫ := by
  rw [(hs.grad x).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply, inner_neg_left]

theorem score_diff (hs : Score L s) : ContDiff ℝ 1 L := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hs.grad x).hasFDerivAt.differentiableAt, ?_⟩
  have e : fderiv ℝ L = fun x => InnerProductSpace.toDual ℝ E (-(s x)) := funext fun x => (hs.grad x).hasFDerivAt.fderiv
  rw [e]
  exact (InnerProductSpace.toDual ℝ E).continuous.comp hs.lip.continuous.neg

/-- **`thm:aniso`(iv).** For `D ≠ 2 λ` and positive noise `ρ` is invariant under the limit semigroup if and only if the covariance
is a multiple of the identity at every position. -/
theorem keeps_iff [IsFiniteMeasure (rho fun x => c * cod E * L x)] (hc : c * τ ≠ 0) (hlam : (Module.finrank ℝ E : ℝ) ≠ 2 * lam) :
    (∀ t, (P mκ hκ c τ (hs.lip.comp lfst) (hK.comp lfst) t).Invariant (rho fun x => c * cod E * L x)) ↔
      ∀ x, ∃ a : ℝ, cov (K x) = a • ContinuousLinearMap.id ℝ E := by
  refine ⟨fun h => ?_, fun h => keeps mκ hκ c τ hs hK (.inr h)⟩
  refine (invariant_iff (β := c * cod E) hc hlam (score_diff hs) (score_fderiv hs) hK.continuous rfl).mp fun f hf cf => ?_
  exact annihilated mκ hκ c τ (hs.lip.comp lfst) (hK.comp lfst) _ h (hf.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))) cf

theorem ll_cov (hK : LocallyLipschitz K) : LocallyLipschitz fun p : E × E => cov (K p.1) p.2 := by
  have h1 : LocallyLipschitz fun p : E × E => ContinuousLinearMap.adjoint (K p.1) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).lipschitz.locallyLipschitz.comp (hK.comp lfst)
  have h2 : ContDiff ℝ 1 fun q : (E →L[ℝ] E) × ((E →L[ℝ] E) × E) => q.1 (q.2.1 q.2.2) :=
    contDiff_fst.clm_apply ((contDiff_fst.comp contDiff_snd).clm_apply (contDiff_snd.comp contDiff_snd))
  exact h2.locallyLipschitz.comp ((hK.comp lfst).prodMk (h1.prodMk LipschitzWith.prod_snd.locallyLipschitz))

theorem ll_dscore (hs : Score L s) (hK : LocallyLipschitz K) (c τ : ℝ) : LocallyLipschitz (dscore s K c τ) := by
  have h2 : ContDiff ℝ 1 fun q : E × E => q.1 - (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2 * (c * τ ^ 2)) • q.2 :=
    contDiff_fst.sub (contDiff_const.smul contDiff_snd)
  exact h2.locallyLipschitz.comp ((hs.lip.comp lfst).prodMk (ll_cov hK))

/-- **`prop:directional`(ii).** The limit semigroup of the directional thermostat (`AnisoDirectional.dstep`) keeps `ρ` for every
covariance, whatever its rank and its dependence on the position. -/
theorem keeps_dir [IsFiniteMeasure (rho fun x => c * cod E * L x)] (t : ℝ≥0) :
    (P measurable_KK shear_KK c τ (ll_dscore hs hK c τ) (hK.comp lfst) t).Invariant (rho fun x => c * cod E * L x) :=
  preserve (plain_reg measurable_KK shear_KK c τ (ll_dscore hs hK c τ) (hK.comp lfst)) hs hK c τ (fun _ => rfl) (drB_dir c τ s K) t

end main

/-! ### The hypotheses can hold -/

section gauss

variable [Nontrivial E]

theorem score_gauss : Score (fun x : E => ‖x‖ ^ 2 / 2) fun x => -x := by
  refine ⟨LipschitzWith.id.neg.locallyLipschitz, fun x => ?_⟩
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  have e1 : (fun x : E => ‖x‖ ^ 2 / 2) = fun x => 1 / 2 * ‖x‖ ^ 2 := by funext x; ring
  rw [e1]
  refine h.congr_fderiv ?_
  ext w
  simp

theorem fin_gauss {c : ℝ} (hc : 0 < c) (hD : 2 ≤ Module.finrank ℝ E) : IsFiniteMeasure (rho fun x : E => c * cod E * (‖x‖ ^ 2 / 2)) := by
  have h1 : (0 : ℝ) < cod E := by unfold cod; exact_mod_cast (by omega : 0 < Module.finrank ℝ E - 1)
  exact ⟨lt_top_iff_ne_top.mpr (AnisoRestrict.gauss_fin (mul_pos hc h1))⟩

/-- A Gaussian target with a constant noise matrix `K`: for the exact kick in dimension `D ≥ 2` with positive noise the limit
semigroup keeps `ρ` if and only if `K Kᵀ` is a multiple of the identity. -/
theorem gauss_iff {c τ : ℝ} (hc : 0 < c) (hτ : τ ≠ 0) (hD : 2 ≤ Module.finrank ℝ E) (K₀ : E →L[ℝ] E) :
    (∀ t, (P measurable_KK shear_KK c τ ((score_gauss (E := E)).lip.comp lfst) ((LocallyLipschitz.const K₀).comp lfst) t).Invariant
      (rho fun x : E => c * cod E * (‖x‖ ^ 2 / 2))) ↔ ∃ a : ℝ, cov K₀ = a • ContinuousLinearMap.id ℝ E := by
  have := fin_gauss (E := E) hc hD
  have h2 : (Module.finrank ℝ E : ℝ) ≠ 2 * (1 / 2) := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
    linarith
  refine (keeps_iff measurable_KK shear_KK c τ score_gauss (LocallyLipschitz.const K₀) (mul_ne_zero hc.ne' hτ) h2).trans ?_
  exact ⟨fun h => h 0, fun h _ => h⟩

end gauss

end RTS.AnisoLimitLaw
