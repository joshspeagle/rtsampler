import RTS.Collapse.LimitProcess.SemigroupGenerator

/-!
# The noisy chain and its limit semigroup (paper: `thm:aniso`, `prop:directional`)

* `plain_reg`: the averaged DKD step with locally Lipschitz score and noise matrix is a regular scheme.
* `P`: the limit semigroup of the chain.
* `plain_gen`: `(F_h f - f) / h → 𝓛 f` in the form used by the semigroup, and `cls_up`, `ll_genG`: `f` and `𝓛 f` are test functions.
* `forward`: `P_t f - f = ∫₀ᵗ P_r 𝓛 f dr` for `f ∈ C³` with compact support.
* `annihilated`: invariant finite measures of the semigroup satisfy `∫ 𝓛 f dρ = 0`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

set_option linter.unusedSectionVars false

namespace RTS.AnisoProcess

open Sampler AnisoKick AnisoGenerator AnisoCompare AnisoScheme AnisoChains AnisoSemigroup AnisoKernel AnisoPlain AnisoGenEq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

theorem abs_small : Tendsto (fun h : ℝ => |h|) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [abs_zero] at h1

/-- The step with a kick of shear `lam` is a regular scheme. -/
theorem plain_reg {lam : ℝ} {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2) (hκ : IsShear lam κ)
    (c τ : ℝ) {S : E × E → E} {K : E × E → E →L[ℝ] E} (hS : LocallyLipschitz S) (hK : LocallyLipschitz K) :
    Reg (stdGaussian E) id (stepG κ S K c τ) (drG c τ K) (drB lam c τ S K) fun h => |h| :=
  ⟨plain mκ hκ c τ hS hK, lip_drG c τ hK, lip_drB lam c τ hS hK, abs_small⟩

/-- Bounded locally Lipschitz functions give test functions. -/
theorem cls_of {g : E × E → ℝ} (hg : LocallyLipschitz g) {C : ℝ} (hC : ∀ z : Phase E, |g (up z)| ≤ C) : Cls (fun z : Phase E => g (up z)) C := by
  refine ⟨hC, fun R => ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (E × E), Q = Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) 1 := ⟨_, rfl⟩
  have cQ : IsCompact Q := hQ ▸ (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨L, hL⟩ := (hg.locallyLipschitzOn (s := Q)).exists_lipschitzOnWith_of_compact cQ
  have mem : ∀ z : Phase E, ‖z.1‖ ≤ R → up z ∈ Q := fun z hz => by
    rw [hQ]
    exact ⟨mem_closedBall_zero_iff.mpr hz, mem_closedBall_zero_iff.mpr (norm_dir z.2).le⟩
  refine ⟨L, L.2, fun z z' hz hz' => ?_⟩
  have h1 := hL.dist_le_mul (up z) (mem z hz) (up z') (mem z' hz')
  rw [Real.dist_eq] at h1
  have h2 : dist (up z) (up z') ≤ ‖em z - em z'‖ := dist_le_em z z'
  exact h1.trans (mul_le_mul_of_nonneg_left h2 L.2)

/-- Locally Lipschitz functions of compact support give test functions. -/
theorem cls_up {g : E × E → ℝ} (hg : LocallyLipschitz g) (cg : HasCompactSupport g) :
    ∃ C, Cls (fun z : Phase E => g (up z)) C := by
  obtain ⟨C, hC⟩ := cg.exists_bound_of_continuous hg.continuous
  exact ⟨C, cls_of hg fun z => hC _⟩

section ll
variable {X F : Type*} [PseudoEMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ll_fderiv {f : F → ℝ} (hf : ContDiff ℝ 3 f) :
    LocallyLipschitz (fderiv ℝ f) ∧ LocallyLipschitz (fderiv ℝ (fderiv ℝ f)) := by
  have f1 : ContDiff ℝ 2 (fderiv ℝ f) := (c2_of_c3 hf).2
  have f2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := f1.fderiv_right one_add_one_eq_two.le
  exact ⟨(f1.of_le one_le_two).locallyLipschitz, f2.locallyLipschitz⟩

theorem ll_app {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {D : X → F →L[ℝ] G} {v : X → F} (hD : LocallyLipschitz D)
    (hv : LocallyLipschitz v) : LocallyLipschitz fun x => D x (v x) := by
  have h1 : ContDiff ℝ 1 fun q : (F →L[ℝ] G) × F => q.1 q.2 := contDiff_fst.clm_apply contDiff_snd
  exact h1.locallyLipschitz.comp (hD.prodMk hv)

theorem ll_app2 {Q : X → F →L[ℝ] F →L[ℝ] ℝ} {v : X → F} (hQ : LocallyLipschitz Q) (hv : LocallyLipschitz v) :
    LocallyLipschitz fun x => Q x (v x) (v x) := ll_app (ll_app hQ hv) hv

theorem ll_add {g g' : X → ℝ} (h : LocallyLipschitz g) (h' : LocallyLipschitz g') : LocallyLipschitz fun x => g x + g' x := by
  have h1 : ContDiff ℝ 1 fun q : ℝ × ℝ => q.1 + q.2 := contDiff_fst.add contDiff_snd
  exact h1.locallyLipschitz.comp (h.prodMk h')

theorem ll_sum {ι : Type*} (s : Finset ι) {g : ι → X → ℝ} (h : ∀ i, LocallyLipschitz (g i)) :
    LocallyLipschitz fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LocallyLipschitz.const (0 : ℝ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ll_add (h i) ih

theorem ll_mul (a : ℝ) {g : X → ℝ} (h : LocallyLipschitz g) : LocallyLipschitz fun x => a * g x := by
  have h1 : ContDiff ℝ 1 fun q : ℝ => a * q := contDiff_const.mul contDiff_id
  exact h1.locallyLipschitz.comp h

end ll

/-- `𝓛 f` is locally Lipschitz for `f ∈ C³`. -/
theorem ll_genG (lam c τ : ℝ) {S : E × E → E} {K : E × E → E →L[ℝ] E} (hS : LocallyLipschitz S) (hK : LocallyLipschitz K)
    {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) : LocallyLipschitz (genG lam c τ S K f) := by
  obtain ⟨l1, l2⟩ := ll_fderiv hf
  have v1 : ∀ j, LocallyLipschitz fun z : E × E => ((0 : E), proj z.2 (K z (stdOrthonormalBasis ℝ E j))) := fun j => by
    have h1 : ContDiff ℝ 1 fun q : E × (E →L[ℝ] E) => ((0 : E), proj q.1 (q.2 (stdOrthonormalBasis ℝ E j))) :=
      contDiff_const.prodMk (cd_proj contDiff_fst (contDiff_snd.clm_apply contDiff_const))
    exact h1.locallyLipschitz.comp (LipschitzWith.prod_snd.locallyLipschitz.prodMk hK)
  exact ll_add (ll_app l1 (lip_drB lam c τ hS hK)) (ll_mul ((c * τ) ^ 2 / 2) (ll_sum _ fun j => ll_app2 l2 (v1 j)))

/-- The uniform limit of `(F_h f - f) / h`. -/
theorem plain_gen {lam : ℝ} {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2) (hκ : IsShear lam κ)
    (c τ : ℝ) {S : E × E → E} {K : E × E → E →L[ℝ] E} (hS : Continuous S) (hK : Continuous K)
    {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) (cf : HasCompactSupport f) :
    IsGen (stdGaussian E) (stepG κ S K c τ) (fun z => f (up z)) fun z => genG lam c τ S K f (up z) := by
  intro ε ε0
  have h1 := Metric.tendstoUniformly_iff.mp (generator_limitG mκ hκ hS hK c τ hf cf) ε ε0
  filter_upwards [h1, self_mem_nhdsWithin] with h hh h0 z
  have h0 : 0 < h := h0
  have h2 := (hh z).le
  rw [dist_comm, Real.dist_eq] at h2
  have e : avgG κ S K c τ h f z - f (up z) - h * genG lam c τ S K f (up z) =
      h * ((avgG κ S K c τ h f z - f (up z)) / h - genG lam c τ S K f (up z)) := by field_simp
  change |avgG κ S K c τ h f z - f (up z) - h * genG lam c τ S K f (up z)| ≤ ε * h
  rw [e, abs_mul, abs_of_pos h0, mul_comm ε]
  gcongr

section main
variable {lam : ℝ} {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2) (hκ : IsShear lam κ)
  (c τ : ℝ) {S : E × E → E} {K : E × E → E →L[ℝ] E} (hS : LocallyLipschitz S) (hK : LocallyLipschitz K)

/-- **The limit semigroup of the noisy chain.** -/
noncomputable def P (t : ℝ≥0) : Kernel (Phase E) (Phase E) := (plain_reg mκ hκ c τ hS hK).ker t

instance (t : ℝ≥0) : IsMarkovKernel (P mκ hκ c τ hS hK t) := by unfold P; infer_instance

/-- **Kolmogorov's forward equation** `P_t f - f = ∫₀ᵗ P_r 𝓛 f dr` for `f ∈ C³` with compact support. -/
theorem forward {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) (cf : HasCompactSupport f) (t : ℝ≥0) (z : Phase E) :
    ∫ x, f (up x) ∂P mκ hκ c τ hS hK t z - f (up z) =
      ∫ r in (0 : ℝ)..t, ∫ x, genG lam c τ S K f (up x) ∂P mκ hκ c τ hS hK r.toNNReal z := by
  obtain ⟨B₁, h1⟩ := cls_up (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).locallyLipschitz cf
  obtain ⟨B₂, h2⟩ := cls_up (ll_genG lam c τ hS hK hf) (AnisoStationary.compact_genG lam c τ S K cf)
  have h3 := gen_eq (plain_reg mκ hκ c τ hS hK) h1 h2 (plain_gen mκ hκ c τ hS.continuous hK.continuous hf cf) t.coe_nonneg z
  refine h3.symm.trans (intervalIntegral.integral_congr fun r hr => ?_)
  rw [Set.uIcc_of_le t.coe_nonneg] at hr
  have e : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr.1
  change _ = ∫ x, genG lam c τ S K f (up x) ∂semi (stdGaussian E) (stepG κ S K c τ) (r.toNNReal : ℝ≥0) z
  rw [e]

/-- **Invariant finite measures of the semigroup are annihilated by the generator.** -/
theorem annihilated (ρ : Measure (Phase E)) [IsFiniteMeasure ρ] (inv : ∀ t, (P mκ hκ c τ hS hK t).Invariant ρ)
    {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) (cf : HasCompactSupport f) : ∫ z, genG lam c τ S K f (up z) ∂ρ = 0 := by
  obtain ⟨B₁, h1⟩ := cls_up (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).locallyLipschitz cf
  obtain ⟨B₂, h2⟩ := cls_up (ll_genG lam c τ hS hK hf) (AnisoStationary.compact_genG lam c τ S K cf)
  exact invariant_gen (plain_reg mκ hκ c τ hS hK) h1 h2 (plain_gen mκ hκ c τ hS.continuous hK.continuous hf cf) ρ inv

end main

end RTS.AnisoProcess
