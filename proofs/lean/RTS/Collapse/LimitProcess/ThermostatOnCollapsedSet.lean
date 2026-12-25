import RTS.Collapse.LimitProcess.LimitInvariantLaws
import RTS.Collapse.LowRankNoise.CollapsedLaw

/-!
# The collapsed set under the directional thermostat (`prop:directional`, `prop:collapse`)

`prop:directional`(ii) says that `π ⊗ Unif` is invariant for the limit of the directional thermostat. Here the noise matrix is `r P_V`
and the target is a product over `V` and its complement, as in `prop:collapse`.

* `dir_man_invariant`: the set `𝓜` of `prop:collapse` is invariant for the chain with the friction as well, for every step size.
* `ker_emb`: on `𝓜` the limit semigroup with the friction is the limit semigroup of the ray tracer on `V` with noise matrix `r I`. The
  friction has no effect there.
* `keeps_collapsed`: the law on `𝓜` of `prop:collapse`(iii) is invariant for the limit with the friction.
* `gauss_two`: for a standard Gaussian target and `k ≥ 2` both laws are invariant for the same limit.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal ContDiff

set_option linter.unusedSectionVars false

namespace RTS.RevUFriction

open Sampler FlowMap FlowInvariance AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoCollapse AnisoCompare AnisoScheme
  AnisoChains AnisoSemigroup AnisoKernel AnisoPlain AnisoMetro AnisoDirectional AnisoProcess AnisoLimitLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}

/-! ### One step -/

/-- The score `s_data(x) - a u` on `V`. -/
noncomputable def fsc (sd : V → V) (a : ℝ) (z : V × V) : V := sd z.1 - a • z.2

/-- The size of the friction of `E` on `𝓜`. -/
noncomputable def fr (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r c τ : ℝ) : ℝ :=
  ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2 * (c * τ ^ 2) * r ^ 2

theorem dscore_emb {sd : V → V} {sn : Vᗮ → Vᗮ} {x₀ : Vᗮ} (h0 : sn x₀ = 0) (r c τ : ℝ) (y v : V) :
    dscore (score V sd sn) (fun _ => r • V.starProjection) c τ ((x₀ : E) + (y : E), (v : E)) =
      ((fsc sd (fr E r c τ) (y, v) : V) : E) := by
  have e1 : score V sd sn ((x₀ : E) + (y : E)) = (sd y : E) := by
    rw [score, proj_data, proj_null, h0]; simp
  have e2 : cov (r • V.starProjection) (v : E) = r ^ 2 • (v : E) := by
    rw [AnisoModes.cov_proj]
    change r ^ 2 • V.starProjection (v : E) = _
    rw [V.starProjection_eq_self_iff.mpr v.2]
  simp only [dscore, fsc, fr, e1, e2]
  push_cast
  rw [smul_smul]

/-- One step of the directional thermostat from a point of `𝓜`. -/
theorem dstep_emb {sd : V → V} {sn : Vᗮ → Vᗮ} {x₀ : Vᗮ} (h0 : sn x₀ = 0) (r c τ h : ℝ) (z : Phase V) (ζ : E) :
    stepG KK (dscore (score V sd sn) (fun _ => r • V.starProjection) c τ) (fun _ => r • V.starProjection) c τ h (emb V x₀ z) ζ =
      emb V x₀ (stepG KK (fsc sd (fr E r c τ)) (fun _ => r • ContinuousLinearMap.id ℝ V) c τ h z
        (V.orthogonalProjectionOnto ζ)) := by
  obtain ⟨y, hy⟩ : ∃ y : V, y = z.1 + (h / 2) • (z.2 : V) := ⟨_, rfl⟩
  have e1 : (emb V x₀ z).1 + (h / 2) • ((emb V x₀ z).2 : E) = (x₀ : E) + (y : E) := by
    rw [hy]
    change (x₀ : E) + ((z.1 : V) : E) + (h / 2) • (((z.2 : V)) : E) = _
    push_cast; rw [add_assoc]
  have e2 : dscore (score V sd sn) (fun _ => r • V.starProjection) c τ ((x₀ : E) + (y : E), ((emb V x₀ z).2 : E)) =
      ((fsc sd (fr E r c τ) (y, (z.2 : V)) : V) : E) := dscore_emb h0 r c τ y (z.2 : V)
  have e3 : ∀ w : V, kv (w : E) (r • V.starProjection) c τ h ζ =
      ((kv w (r • ContinuousLinearMap.id ℝ V) c τ h (V.orthogonalProjectionOnto ζ) : V) : E) := fun w => rfl
  have e4 : ∀ w : V, KK (w : E) (emb V x₀ z).2 = incl V (KK w z.2) := fun w => KK_incl V w z.2
  simp only [stepG, stepF, e1, e2, e3, e4, ← hy]
  refine Prod.ext ?_ rfl
  change (x₀ : E) + (y : E) + (h / 2) • (((KK _ z.2 : Dir V) : V) : E) = (x₀ : E) + _
  push_cast
  rw [add_assoc]

/-- **`𝓜` is invariant for the directional thermostat**, for every step size and every value of the noise. The null position does not
move. -/
theorem dir_man_invariant {sn : Vᗮ → Vᗮ} (sd : V → V) (r c τ h : ℝ) {z : Phase E} (hz : z ∈ man V sn) (ζ : E) :
    dstep (score V sd sn) (fun _ => r • V.starProjection) c τ h z ζ ∈ man V sn ∧
      Vᗮ.orthogonalProjectionOnto (dstep (score V sd sn) (fun _ => r • V.starProjection) c τ h z ζ).1 =
        Vᗮ.orthogonalProjectionOnto z.1 := by
  obtain ⟨x₀, h0, w, rfl⟩ := mem_man.mp hz
  rw [dstep_eq, dstep_emb h0]
  refine ⟨mem_man.mpr ⟨x₀, h0, _, rfl⟩, ?_⟩
  exact (proj_null x₀ _).trans (proj_null x₀ _).symm

/-! ### The limit -/

variable [MeasurableSpace E] [BorelSpace E]

theorem continuous_emb (x₀ : Vᗮ) : Continuous (emb V (x₀ : E)) := (AnisoCollapsed.closed_emb x₀).continuous

theorem op_emb {sd : V → V} {sn : Vᗮ → Vᗮ} {x₀ : Vᗮ} (hs : Continuous sd) (h0 : sn x₀ = 0) (r c τ h : ℝ) {φ : Phase E → ℝ}
    (mφ : Measurable φ) (z : Phase V) :
    Op (stdGaussian E) (stepG KK (dscore (score V sd sn) (fun _ => r • V.starProjection) c τ) (fun _ => r • V.starProjection)
        c τ h) φ (emb V x₀ z) =
      Op (stdGaussian V) (stepG KK (fsc sd (fr E r c τ)) (fun _ => r • ContinuousLinearMap.id ℝ V) c τ h) (φ ∘ emb V x₀) z := by
  have cS : Continuous (fsc sd (fr E r c τ)) := by unfold fsc; fun_prop
  have m1 : Measurable fun ζ : V => stepG KK (fsc sd (fr E r c τ)) (fun _ => r • ContinuousLinearMap.id ℝ V) c τ h z ζ :=
    (measurable_stepG measurable_KK cS continuous_const c τ h).comp (measurable_const.prodMk measurable_id)
  have m2 : Measurable fun ζ : V =>
      (φ ∘ emb V x₀) (stepG KK (fsc sd (fr E r c τ)) (fun _ => r • ContinuousLinearMap.id ℝ V) c τ h z ζ) :=
    (mφ.comp (continuous_emb x₀).measurable).comp m1
  rw [Op, Op, ← gauss_proj, integral_map V.orthogonalProjectionOnto.continuous.aemeasurable m2.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  beta_reduce
  rw [dstep_emb h0]; rfl

theorem continuous_sc {sd : V → V} {sn : Vᗮ → Vᗮ} (hs : Continuous sd) (hn : Continuous sn) : Continuous (score V sd sn) := by
  unfold score; fun_prop

theorem iter_emb {sd : V → V} {sn : Vᗮ → Vᗮ} {x₀ : Vᗮ} (hs : Continuous sd) (hn : Continuous sn) (h0 : sn x₀ = 0) (r c τ h : ℝ)
    {φ : Phase E → ℝ} {B₀ : ℝ} (hφ : Bd φ B₀) (n : ℕ) (z : Phase V) :
    (Op (stdGaussian E) (stepG KK (dscore (score V sd sn) (fun _ => r • V.starProjection) c τ) (fun _ => r • V.starProjection)
        c τ h))^[n] φ (emb V x₀ z) =
      (Op (stdGaussian V) (stepG KK (fsc sd (fr E r c τ)) (fun _ => r • ContinuousLinearMap.id ℝ V) c τ h))^[n]
        (φ ∘ emb V x₀) z := by
  have mE := measurable_stepG (E := E) measurable_KK (continuous_dscore (continuous_sc hs hn)
    (continuous_const (y := r • V.starProjection)) c τ) (continuous_const (y := r • V.starProjection)) c τ h
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', op_emb hs h0 r c τ h (hφ.iter mE n).meas]
    congr 1
    exact funext ih

/-- Test functions on `𝓜`. -/
theorem cls_emb {φ : Phase E → ℝ} {B₀ : ℝ} (hφ : Cls φ B₀) (x₀ : Vᗮ) : Cls (φ ∘ emb V (x₀ : E)) B₀ := by
  refine ⟨fun z => hφ.bd _, fun R => ?_⟩
  obtain ⟨L, L0, hL⟩ := hφ.lip (‖(x₀ : E)‖ + R)
  refine ⟨L, L0, fun z z' hz hz' => ?_⟩
  have b : ∀ w : Phase V, ‖w.1‖ ≤ R → ‖(emb V (x₀ : E) w).1‖ ≤ ‖(x₀ : E)‖ + R := fun w hw =>
    (norm_add_le (x₀ : E) ((w.1 : V) : E)).trans (add_le_add le_rfl hw)
  have e : ‖AnisoScheme.em (emb V (x₀ : E) z) - AnisoScheme.em (emb V (x₀ : E) z')‖ = ‖AnisoScheme.em z - AnisoScheme.em z'‖ := by
    have a1 : AnisoScheme.em (emb V (x₀ : E) z) - AnisoScheme.em (emb V (x₀ : E) z') =
        J (((z.1 - z'.1 : V) : E), (((z.2 : V) - (z'.2 : V) : V) : E)) := by
      rw [AnisoScheme.em, AnisoScheme.em, ← map_sub]
      congr 1
      refine Prod.ext ?_ ?_
      · change (x₀ : E) + ((z.1 : V) : E) - ((x₀ : E) + ((z'.1 : V) : E)) = _
        push_cast; abel
      · change (((z.2 : V)) : E) - (((z'.2 : V)) : E) = _
        push_cast; rfl
    have a2 : AnisoScheme.em z - AnisoScheme.em z' = J (z.1 - z'.1, (z.2 : V) - (z'.2 : V)) := by
      rw [AnisoScheme.em, AnisoScheme.em, ← map_sub]; rfl
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), a1, a2, nJ, nJ]; rfl
  have h1 := hL _ _ (b z hz) (b z' hz')
  rwa [e] at h1

theorem ll_fsc {sd : V → V} (hs : LocallyLipschitz sd) (a : ℝ) : LocallyLipschitz (fsc sd a) := by
  have h2 : ContDiff ℝ 1 fun q : V × V => q.1 - a • q.2 := contDiff_fst.sub (contDiff_snd.const_smul a)
  exact h2.locallyLipschitz.comp ((hs.comp lfst).prodMk LipschitzWith.prod_snd.locallyLipschitz)

/-- The friction along `u` does not enter the coefficients of the limit. -/
theorem reg_fr {sd : V → V} (hs : LocallyLipschitz sd) (a r c τ : ℝ) :
    Reg (stdGaussian V) id (stepG KK (fsc sd a) (fun _ => r • ContinuousLinearMap.id ℝ V) c τ)
      (drG c τ fun _ => r • ContinuousLinearMap.id ℝ V)
      (drB (1 / 2) c τ (sd ∘ fun p => p.1) fun _ => r • ContinuousLinearMap.id ℝ V) fun h => |h| := by
  have hK : LocallyLipschitz fun _ : V × V => r • ContinuousLinearMap.id ℝ V := LocallyLipschitz.const _
  have H := plain_reg measurable_KK shear_KK c τ (ll_fsc hs a) hK
  have H0 := plain_reg measurable_KK shear_KK c τ (hs.comp lfst) hK
  refine ⟨congr_coef H.sch (fun _ => rfl) fun z => ?_, H.lG, H0.lB, H.small⟩
  have e : proj (z.2 : V) (sd z.1 - a • (z.2 : V)) = proj (z.2 : V) (sd z.1) := by
    simp only [proj, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_dir]
    module
  change ((z.2 : V), c • proj (z.2 : V) (sd z.1 - a • (z.2 : V)) + _) = ((z.2 : V), c • proj (z.2 : V) (sd z.1) + _)
  rw [e]

theorem ll_sc {sd : V → V} {sn : Vᗮ → Vᗮ} (hs : LocallyLipschitz sd) (hn : LocallyLipschitz sn) :
    LocallyLipschitz (score V sd sn) := by
  have h1 : LocallyLipschitz fun x : E => (sd (V.orthogonalProjectionOnto x) : E) :=
    V.subtypeL.lipschitzWith.locallyLipschitz.comp (hs.comp V.orthogonalProjectionOnto.lipschitzWith.locallyLipschitz)
  have h2 : LocallyLipschitz fun x : E => (sn (Vᗮ.orthogonalProjectionOnto x) : E) :=
    Vᗮ.subtypeL.lipschitzWith.locallyLipschitz.comp (hn.comp Vᗮ.orthogonalProjectionOnto.lipschitzWith.locallyLipschitz)
  have h3 : ContDiff ℝ 1 fun q : E × E => q.1 + q.2 := contDiff_fst.add contDiff_snd
  exact h3.locallyLipschitz.comp (h1.prodMk h2)

theorem ll_dsc {sd : V → V} {sn : Vᗮ → Vᗮ} (hs : LocallyLipschitz sd) (hn : LocallyLipschitz sn) (r c τ : ℝ) :
    LocallyLipschitz (dscore (score V sd sn) (fun _ => r • V.starProjection) c τ) := by
  have h2 : ContDiff ℝ 1 fun q : E × E =>
      q.1 - (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2 * (c * τ ^ 2)) • cov (r • V.starProjection) q.2 :=
    contDiff_fst.sub (((cov (r • V.starProjection)).contDiff.comp contDiff_snd).const_smul _)
  exact h2.locallyLipschitz.comp (((ll_sc hs hn).comp lfst).prodMk LipschitzWith.prod_snd.locallyLipschitz)

/-- The product target has the score `score V sd sn`. -/
theorem score_prod {Ld : V → ℝ} {sd : V → V} (hd : Score Ld sd) {Ln : Vᗮ → ℝ} {sn : Vᗮ → Vᗮ} (hn : Score Ln sn) :
    Score (fun x : E => Ld (V.orthogonalProjectionOnto x) + Ln (Vᗮ.orthogonalProjectionOnto x)) (score V sd sn) := by
  refine ⟨ll_sc hd.lip hn.lip, fun x => ?_⟩
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (hd.grad (V.orthogonalProjectionOnto x)).hasFDerivAt.comp x V.orthogonalProjectionOnto.hasFDerivAt
  have h2 := (hn.grad (Vᗮ.orthogonalProjectionOnto x)).hasFDerivAt.comp x Vᗮ.orthogonalProjectionOnto.hasFDerivAt
  refine (h1.add h2).congr_fderiv ?_
  ext w
  change ⟪-(sd _), V.orthogonalProjectionOnto w⟫ + ⟪-(sn _), Vᗮ.orthogonalProjectionOnto w⟫ = ⟪-(score V sd sn x), w⟫
  rw [inner_neg_left, inner_neg_left, inner_neg_left, score, inner_add_left, neg_add]
  congr 2
  · exact V.inner_orthogonalProjectionOnto_eq_of_mem_left (sd _) w
  · exact Vᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left (sn _) w

section limit
variable {Ld : V → ℝ} {sd : V → V} (hd : Score Ld sd) {Ln : Vᗮ → ℝ} {sn : Vᗮ → Vᗮ} (hn : Score Ln sn) (r c τ : ℝ)

/-- The limit semigroup of the directional thermostat for the product target and the noise matrix `r P_V`. -/
noncomputable def Pdir (t : ℝ≥0) : Kernel (Phase E) (Phase E) :=
  P measurable_KK shear_KK c τ (ll_dsc hd.lip hn.lip r c τ)
    ((LocallyLipschitz.const (r • V.starProjection)).comp lfst) t

instance (t : ℝ≥0) : IsMarkovKernel (Pdir hd hn r c τ t) := by unfold Pdir; infer_instance

/-- The limit semigroup of the ray tracer on `V` with noise matrix `r I`, without friction. -/
noncomputable def Pdata (t : ℝ≥0) : Kernel (Phase V) (Phase V) :=
  P measurable_KK shear_KK c τ (hd.lip.comp lfst) ((LocallyLipschitz.const (r • ContinuousLinearMap.id ℝ V)).comp lfst) t

instance (t : ℝ≥0) : IsMarkovKernel (Pdata hd r c τ t) := by unfold Pdata; infer_instance

/-- **On `𝓜` the limit with the friction is the limit of the ray tracer on `V` with noise matrix `r I`.** -/
theorem ker_emb {x₀ : Vᗮ} (h0 : sn x₀ = 0) (t : ℝ≥0) (z : Phase V) :
    Pdir hd hn r c τ t (emb V x₀ z) = (Pdata hd r c τ t z).map (emb V x₀) := by
  have HE := plain_reg measurable_KK shear_KK c τ (ll_dsc hd.lip hn.lip r c τ)
    ((LocallyLipschitz.const (r • V.starProjection)).comp lfst)
  have HV := plain_reg measurable_KK shear_KK c τ (hd.lip.comp lfst)
    ((LocallyLipschitz.const (r • ContinuousLinearMap.id ℝ V)).comp lfst)
  have HF := reg_fr hd.lip (fr E r c τ) r c τ
  have me := (continuous_emb (V := V) x₀).measurable
  refine ext_cls fun φ B₀ hφ => ?_
  rw [integral_map me.aemeasurable hφ.cont.aestronglyMeasurable]
  have h1 := (HE.spec t.coe_nonneg (emb V x₀ z)).2 φ B₀ hφ
  have h2 := (HF.spec t.coe_nonneg z).2 (φ ∘ emb V x₀) B₀ (cls_emb hφ x₀)
  have e : HF.ker t z = HV.ker t z := by rw [ker_eq HF HV]
  have h3 : ∫ x, (φ ∘ emb V x₀) x ∂HF.ker t z = ∫ x, φ (emb V x₀ x) ∂HV.ker t z := by rw [e]; rfl
  refine tendsto_nhds_unique h1 ((h2.congr fun k => ?_).trans_eq (congrArg 𝓝 h3))
  exact (iter_emb hd.lip.continuous hn.lip.continuous h0 r c τ (hk k) hφ.toBd (nk t k) z).symm

/-- **The law on `𝓜` of `prop:collapse`(iii) is invariant for the limit of the directional thermostat.** -/
theorem keeps_collapsed [Nontrivial V] [IsFiniteMeasure (rho fun x : V => c * cod V * Ld x)] {x₀ : Vᗮ} (h0 : sn x₀ = 0) (t : ℝ≥0) :
    (Pdir hd hn r c τ t).Invariant ((rho fun x : V => c * cod V * Ld x).map (emb V (x₀ : E))) := by
  have k : (Pdata hd r c τ t).Invariant (rho fun x : V => c * cod V * Ld x) :=
    keeps measurable_KK shear_KK c τ hd (LocallyLipschitz.const (r • ContinuousLinearMap.id ℝ V))
      (.inr fun _ => ⟨r ^ 2, AnisoIso.cov_smul_id r⟩) t
  have me := (continuous_emb (V := V) x₀).measurable
  refine (invariant_iff_cls _).mpr fun φ B₀ hφ => ?_
  have HE := plain_reg measurable_KK shear_KK c τ (ll_dsc hd.lip hn.lip r c τ)
    ((LocallyLipschitz.const (r • V.starProjection)).comp lfst)
  have c1 : Continuous fun z => ∫ x, φ x ∂Pdir hd hn r c τ t z := (semi_cls HE t.coe_nonneg hφ).cont
  rw [integral_map me.aemeasurable c1.aestronglyMeasurable, integral_map me.aemeasurable hφ.cont.aestronglyMeasurable]
  have h1 := (invariant_iff_cls _).mp k (φ ∘ emb V x₀) B₀ (cls_emb hφ x₀)
  refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) h1
  beta_reduce
  rw [ker_emb hd hn r c τ h0 t z, integral_map me.aemeasurable hφ.cont.aestronglyMeasurable]; rfl

/-- `prop:directional`(ii) for the same semigroup: `π ⊗ Unif` is invariant. -/
theorem keeps_target [Nontrivial E]
    [IsFiniteMeasure (rho fun x : E => c * cod E * (Ld (V.orthogonalProjectionOnto x) + Ln (Vᗮ.orthogonalProjectionOnto x)))]
    (t : ℝ≥0) : (Pdir hd hn r c τ t).Invariant
      (rho fun x : E => c * cod E * (Ld (V.orthogonalProjectionOnto x) + Ln (Vᗮ.orthogonalProjectionOnto x))) :=
  keeps_dir c τ (score_prod hd hn) (LocallyLipschitz.const (r • V.starProjection)) t

end limit

/-! ### The hypotheses can hold -/

/-- A standard Gaussian target (`c = 1 / (D - 1)` gives covariance `I`) and noise `r P_V` with `k ≥ 2`. The law on
`{x_null = 0, u_null = 0}` whose data part has covariance `(D - 1) / (k - 1)` is invariant for the limit of the directional thermostat. -/
theorem gauss_collapsed {c : ℝ} (hc : 0 < c) (r τ : ℝ) [Nontrivial V] [Nontrivial Vᗮ] (hk : 2 ≤ Module.finrank ℝ V) (t : ℝ≥0) :
    (Pdir (score_gauss (E := V)) (score_gauss (E := Vᗮ)) r c τ t).Invariant
      ((rho fun x : V => c * cod V * (‖x‖ ^ 2 / 2)).map (emb V ((0 : Vᗮ) : E))) := by
  have := fin_gauss (E := V) hc hk
  exact keeps_collapsed _ _ r c τ neg_zero t

theorem inv_smul {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {μ : Measure X} (h : κ.Invariant μ) (a : ℝ≥0∞) :
    κ.Invariant (a • μ) := by
  have e : (a • μ).bind κ = a • μ.bind κ := by
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable, lintegral_smul_measure, _root_.smul_apply, Measure.bind_apply hs κ.aemeasurable]
  exact e.trans (congrArg (a • ·) h.def)

/-- A uniform direction does not lie in a proper subspace. -/
theorem unif_not_in [Nontrivial E] [Nontrivial Vᗮ] : ¬ ∀ᵐ u : Dir E ∂unif E, (u : E) ∈ V := by
  intro h
  obtain ⟨e, he⟩ := exists_ne (0 : Vᗮ)
  have h1 := ibp_one (e : E) (g := fun _ => (1 : ℝ)) contDiff_const
  have h2 : ∫ u : Dir E, ⟪(u : E), (e : E)⟫ * tang (e : E) (fun _ => (1 : ℝ)) u ∂unif E = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun u => ?_)
    simp [tang]
  have h3 : ∫ u : Dir E, (Module.finrank ℝ E * ⟪(u : E), (e : E)⟫ ^ 2 - ‖(e : E)‖ ^ 2) * (1 : ℝ) ∂unif E = -‖(e : E)‖ ^ 2 := by
    have h4 : ∫ u : Dir E, (Module.finrank ℝ E * ⟪(u : E), (e : E)⟫ ^ 2 - ‖(e : E)‖ ^ 2) * (1 : ℝ) ∂unif E =
        ∫ _ : Dir E, -‖(e : E)‖ ^ 2 ∂unif E := by
      refine integral_congr_ae ?_
      filter_upwards [h] with u hu
      rw [Submodule.inner_right_of_mem_orthogonal hu e.2]; ring
    rw [h4, integral_const, probReal_univ, one_smul]
  have h5 : ‖(e : E)‖ = 0 := by
    have : ‖(e : E)‖ ^ 2 = 0 := by rw [h2, h3] at h1; linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  exact he (Subtype.ext (norm_eq_zero.mp h5))

/-- **The limit of the directional thermostat has more than one invariant law.** The target is a standard Gaussian (`c = 1 / (D - 1)`
gives covariance `I`), the noise matrix is `r P_V`, and `2 ≤ k < D`. The first law is `π ⊗ Unif`, as in `prop:directional`(ii). The second
one is the law of `prop:collapse`(iii). It is carried by `{x_null = 0, u_null = 0}` and its data part has covariance `(D - 1) / (k - 1)`. -/
theorem gauss_two {c : ℝ} (hc : 0 < c) (r τ : ℝ) [Nontrivial V] [Nontrivial Vᗮ] (hk : 2 ≤ Module.finrank ℝ V) :
    IsProbabilityMeasure (AnisoIso.prob fun x : E => c * cod E * (‖x‖ ^ 2 / 2)) ∧
    IsProbabilityMeasure ((AnisoIso.prob fun x : V => c * cod V * (‖x‖ ^ 2 / 2)).map (emb V ((0 : Vᗮ) : E))) ∧
    (∀ t, (Pdir (score_gauss (E := V)) (score_gauss (E := Vᗮ)) r c τ t).Invariant
      (AnisoIso.prob fun x : E => c * cod E * (‖x‖ ^ 2 / 2))) ∧
    (∀ t, (Pdir (score_gauss (E := V)) (score_gauss (E := Vᗮ)) r c τ t).Invariant
      ((AnisoIso.prob fun x : V => c * cod V * (‖x‖ ^ 2 / 2)).map (emb V ((0 : Vᗮ) : E)))) ∧
    (∀ᵐ z ∂(AnisoIso.prob fun x : V => c * cod V * (‖x‖ ^ 2 / 2)).map (emb V ((0 : Vᗮ) : E)),
      (z.2 : E) ∈ V ∧ Vᗮ.orthogonalProjectionOnto z.1 = 0) ∧
    ¬ ∀ᵐ z ∂AnisoIso.prob fun x : E => c * cod E * (‖x‖ ^ 2 / 2), (z.2 : E) ∈ V := by
  have nE : Nontrivial E := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    exact ⟨a, b, fun h => hab (Subtype.ext h)⟩
  have dE : 2 ≤ Module.finrank ℝ E := hk.trans (Submodule.finrank_le V)
  have fV := fin_gauss (E := V) hc hk
  have fE := fin_gauss (E := E) hc dE
  have cV : Continuous fun x : V => c * cod V * (‖x‖ ^ 2 / 2) := by fun_prop
  have cE : Continuous fun x : E => c * cod E * (‖x‖ ^ 2 / 2) := by fun_prop
  have pV := AnisoCollapsed.prob_prob cV (measure_ne_top _ _)
  have pE := AnisoCollapsed.prob_prob cE (measure_ne_top _ _)
  have me := (AnisoCollapsed.closed_emb (V := V) (0 : Vᗮ)).measurableEmbedding
  refine ⟨pE, (Measure.isProbabilityMeasure_map_iff me.measurable.aemeasurable).mpr pV, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · have e : (fun x : E => c * cod E * (‖V.orthogonalProjectionOnto x‖ ^ 2 / 2 + ‖Vᗮ.orthogonalProjectionOnto x‖ ^ 2 / 2)) =
        fun x : E => c * cod E * (‖x‖ ^ 2 / 2) := by
      funext x
      rw [← add_div, ← Submodule.norm_sq_eq_add_norm_sq_projection x V]
    have f' : IsFiniteMeasure (rho fun x : E =>
        c * cod E * (‖V.orthogonalProjectionOnto x‖ ^ 2 / 2 + ‖Vᗮ.orthogonalProjectionOnto x‖ ^ 2 / 2)) := by rw [e]; exact fE
    have h := keeps_target (score_gauss (E := V)) (score_gauss (E := Vᗮ)) r c τ t
    rw [e] at h
    exact inv_smul h _
  · have h := inv_smul (gauss_collapsed (V := V) hc r τ hk t) ((rho fun x : V => c * cod V * (‖x‖ ^ 2 / 2)) Set.univ)⁻¹
    rw [← Measure.map_smul] at h
    · exact h
    · exact me.measurable.aemeasurable
  · refine me.ae_map_iff.mpr (.of_forall fun w => ⟨(w.2 : V).2, ?_⟩)
    exact proj_null (0 : Vᗮ) w.1
  · intro h
    have a0 : ((rho fun x : E => c * cod E * (‖x‖ ^ 2 / 2)) Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
    have h1 : ∀ᵐ z ∂rho fun x : E => c * cod E * (‖x‖ ^ 2 / 2), (z.2 : E) ∈ V := by
      rw [ae_iff] at h ⊢
      rw [AnisoIso.prob, _root_.smul_apply, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left a0
    rw [rho] at h1
    have h2 := Measure.ae_ae_of_ae_prod h1
    have nz : (volume : Measure E).withDensity (fun x => ENNReal.ofReal (exp (-(c * cod E * (‖x‖ ^ 2 / 2))))) ≠ 0 := fun h0 =>
      AnisoRestrict.rho_ne_zero cE (by rw [rho, h0, Measure.zero_prod]; rfl)
    have := ae_neBot.mpr nz
    obtain ⟨x, hx⟩ := h2.exists
    exact unif_not_in hx

end RTS.RevUFriction
