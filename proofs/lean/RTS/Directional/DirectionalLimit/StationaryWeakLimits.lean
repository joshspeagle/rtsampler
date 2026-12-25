import RTS.Directional.DirectionalLimit.NoisyGenerator

/-!
# Weak limits of the stationary laws (paper: `thm:aniso`)

If `μ_h` is a stationary law of the chain of step size `h`, then every weak limit `ν` of `μ_h` as `h → 0`
satisfies `∫ 𝓛 f dν = 0` for every `f ∈ C³` with compact support. The score and the noise matrix may depend
on the position and on the direction, which covers the directional thermostat.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoStationary

open Sampler AnisoKick AnisoGenerator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem continuous_genG (lam c τ : ℝ) {S : E × E → E} {K : E × E → E →L[ℝ] E} (hs : Continuous S)
    (hK : Continuous K) {f : E × E → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (genG lam c τ S K f) := by
  have c1 : Continuous (fderiv ℝ f) := (c1_of_c2 hf).continuous
  have c2 : Continuous (fderiv ℝ (fderiv ℝ f)) := (c1_of_c2 hf).continuous_fderiv one_ne_zero
  have k : ∀ j, Continuous fun z : E × E => K z (stdOrthonormalBasis ℝ E j) := fun j =>
    hK.clm_apply continuous_const
  have p : ∀ j, Continuous fun z : E × E => proj z.2 (K z (stdOrthonormalBasis ℝ E j)) := fun j => by
    have := k j
    unfold proj; fun_prop
  have q : ∀ j, Continuous fun z : E × E => quad lam z.2 (K z (stdOrthonormalBasis ℝ E j)) := fun j => by
    have := k j
    have := p j
    unfold quad; fun_prop
  have ps : Continuous fun z : E × E => proj z.2 (S z) := by unfold proj; fun_prop
  have q2 : Continuous fun z : E × E => ∑ j, quad lam z.2 (K z (stdOrthonormalBasis ℝ E j)) :=
    continuous_finsetSum _ fun j _ => q j
  have h3 : ∀ j, Continuous fun z : E × E => fderiv ℝ (fderiv ℝ f) z
      (0, proj z.2 (K z (stdOrthonormalBasis ℝ E j))) (0, proj z.2 (K z (stdOrthonormalBasis ℝ E j))) := fun j =>
    (c2.clm_apply (continuous_const.prodMk (p j))).clm_apply (continuous_const.prodMk (p j))
  have h4 : Continuous fun z : E × E => ∑ j, fderiv ℝ (fderiv ℝ f) z
      (0, proj z.2 (K z (stdOrthonormalBasis ℝ E j))) (0, proj z.2 (K z (stdOrthonormalBasis ℝ E j))) :=
    continuous_finsetSum _ fun j _ => h3 j
  have h5 : Continuous fun z : E × E => fderiv ℝ f z (z.2, c • proj z.2 (S z) +
      (c * τ) ^ 2 • ∑ j, quad lam z.2 (K z (stdOrthonormalBasis ℝ E j))) :=
    c1.clm_apply (continuous_snd.prodMk ((ps.const_smul c).add (q2.const_smul _)))
  exact h5.add (continuous_const.mul h4)

theorem continuous_gen (lam c τ : ℝ) {s : E → E} {K : E → E →L[ℝ] E} (hs : Continuous s) (hK : Continuous K)
    {f : E × E → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (gen lam c τ s K f) :=
  continuous_genG lam c τ (hs.comp continuous_fst) (hK.comp continuous_fst) hf

theorem compact_genG (lam c τ : ℝ) (S : E × E → E) (K : E × E → E →L[ℝ] E) {f : E × E → ℝ}
    (cf : HasCompactSupport f) : HasCompactSupport (genG lam c τ S K f) :=
  HasCompactSupport.intro cf.isCompact fun _ hz => genG_zero lam c τ S K hz

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_stepG {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2)
    {S : E × E → E} {K : E × E → E →L[ℝ] E} (hs : Continuous S) (hK : Continuous K) (c τ h : ℝ) :
    Measurable fun p : Phase E × E => stepG κ S K c τ h p.1 p.2 := by
  have cy : Continuous fun p : Phase E × E => (p.1.1 + (h / 2) • (p.1.2 : E), (p.1.2 : E)) := by fun_prop
  have cy1 : Continuous fun p : Phase E × E => p.1.1 + (h / 2) • (p.1.2 : E) := by fun_prop
  have cw : Continuous fun p : Phase E × E =>
      kv (S (p.1.1 + (h / 2) • (p.1.2 : E), (p.1.2 : E))) (K (p.1.1 + (h / 2) • (p.1.2 : E), (p.1.2 : E)))
        c τ h p.2 := by
    have := (hK.comp cy).clm_apply (continuous_snd (X := Phase E) (Y := E))
    unfold kv
    exact ((hs.comp cy).const_smul _).add (this.const_smul _)
  have h1 : Measurable fun p : Phase E × E =>
      κ (kv (S (p.1.1 + (h / 2) • (p.1.2 : E), (p.1.2 : E))) (K (p.1.1 + (h / 2) • (p.1.2 : E), (p.1.2 : E)))
        c τ h p.2) p.1.2 :=
    mκ.comp (cw.measurable.prodMk (by fun_prop))
  unfold stepG stepF
  exact (cy1.measurable.add (h1.subtype_val.const_smul (h / 2))).prodMk h1

/-- `μ` is a stationary law of the chain `z ↦ Ψ z ζ` driven by independent standard Gaussian vectors `ζ`:
`Ψ z ζ` has law `μ` when `z` has law `μ`. -/
def Stat (Ψ : Phase E → E → Phase E) (μ : Measure (Phase E)) : Prop :=
  (μ.prod (stdGaussian E)).map (fun p : Phase E × E => Ψ p.1 p.2) = μ

theorem integral_avg {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2)
    {S : E × E → E} {K : E × E → E →L[ℝ] E} (hs : Continuous S) (hK : Continuous K) {c τ h : ℝ}
    {μ : Measure (Phase E)} [IsProbabilityMeasure μ] (st : Stat (stepG κ S K c τ h) μ) {f : E × E → ℝ}
    (hf : Continuous f) (cf : HasCompactSupport f) : Integrable (fun z => avgG κ S K c τ h f z) μ ∧
      ∫ z, avgG κ S K c τ h f z ∂μ = ∫ z, f (up z) ∂μ := by
  have ms := measurable_stepG mκ hs hK c τ h
  have mf : Measurable fun z : Phase E => f (up z) := (hf.comp continuous_up).measurable
  obtain ⟨C, hC⟩ := cf.exists_bound_of_continuous hf
  have i : Integrable (fun p : Phase E × E => f (up (stepG κ S K c τ h p.1 p.2))) (μ.prod (stdGaussian E)) :=
    (integrable_const C).mono' (mf.comp ms).aestronglyMeasurable (.of_forall fun p => hC _)
  refine ⟨i.integral_prod_left, ?_⟩
  have e : ∫ z, f (up z) ∂μ = ∫ p, f (up (stepG κ S K c τ h p.1 p.2)) ∂(μ.prod (stdGaussian E)) := by
    conv_lhs => rw [← st]
    exact integral_map ms.aemeasurable mf.aestronglyMeasurable
  rw [e, integral_prod _ i]
  rfl

/-- Every weak limit, as the step size tends to zero, of stationary laws of the noisy chain is annihilated by
the generator. The score and the noise matrix may depend on the phase point. -/
theorem weak_limitG {lam : ℝ} {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2)
    (hκ : IsShear lam κ) {S : E × E → E} {K : E × E → E →L[ℝ] E} (hs : Continuous S) (hK : Continuous K) (c τ : ℝ)
    {ι : Type*} {l : Filter ι} [NeBot l] {h : ι → ℝ} (h0 : ∀ᶠ i in l, 0 < h i) (hl : Tendsto h l (𝓝 0))
    {μ : ι → ProbabilityMeasure (Phase E)} {ν : ProbabilityMeasure (Phase E)}
    (st : ∀ᶠ i in l, Stat (stepG κ S K c τ (h i)) (μ i : Measure (Phase E))) (lim : Tendsto μ l (𝓝 ν))
    {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) (cf : HasCompactSupport f) :
    ∫ z, genG lam c τ S K f (up z) ∂(ν : Measure (Phase E)) = 0 := by
  have cg : Continuous fun z : Phase E => genG lam c τ S K f (up z) :=
    (continuous_genG lam c τ hs hK (c2_of_c3 hf).1).comp continuous_up
  obtain ⟨C, hC⟩ := (compact_genG lam c τ S K cf).exists_bound_of_continuous
    (continuous_genG lam c τ hs hK (c2_of_c3 hf).1)
  let g : BoundedContinuousFunction (Phase E) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z => genG lam c τ S K f (up z)) cg C fun z => hC _
  have t1 : Tendsto (fun i => ∫ z, g z ∂(μ i : Measure (Phase E))) l (𝓝 (∫ z, g z ∂(ν : Measure (Phase E)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim g
  have hl' : Tendsto h l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hl, h0⟩
  have t2 : Tendsto (fun i => ∫ z, g z ∂(μ i : Measure (Phase E))) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have u := Metric.tendstoUniformly_iff.mp (generator_limitG mκ hκ hs hK c τ hf cf) (ε / 2) (half_pos hε)
    filter_upwards [hl'.eventually u, st, h0] with i hi sti hi0
    obtain ⟨i1, i2⟩ := integral_avg mκ hs hK sti hf.continuous cf
    have mf : Measurable fun z : Phase E => f (up z) := (hf.continuous.comp continuous_up).measurable
    obtain ⟨C', hC'⟩ := cf.exists_bound_of_continuous hf.continuous
    have i3 : Integrable (fun z => f (up z)) (μ i : Measure (Phase E)) :=
      (integrable_const C').mono' mf.aestronglyMeasurable (.of_forall fun p => hC' _)
    have i4 : Integrable (fun z => (avgG κ S K c τ (h i) f z - f (up z)) / h i) (μ i : Measure (Phase E)) :=
      (i1.sub i3).div_const _
    have i5 : Integrable (fun z => g z) (μ i : Measure (Phase E)) :=
      (integrable_const C).mono' cg.measurable.aestronglyMeasurable (.of_forall fun p => hC _)
    have e0 : ∫ z, (avgG κ S K c τ (h i) f z - f (up z)) / h i ∂(μ i : Measure (Phase E)) = 0 := by
      rw [integral_div, integral_sub i1 i3, i2, sub_self, zero_div]
    have e : ∫ z, g z ∂(μ i : Measure (Phase E)) =
        ∫ z, (g z - (avgG κ S K c τ (h i) f z - f (up z)) / h i) ∂(μ i : Measure (Phase E)) := by
      rw [integral_sub i5 i4, e0, sub_zero]
    rw [dist_zero_right, e]
    have b : ∀ᵐ z ∂(μ i : Measure (Phase E)),
        ‖g z - (avgG κ S K c τ (h i) f z - f (up z)) / h i‖ ≤ ε / 2 := .of_forall fun z => by
      have := hi z
      rw [Real.dist_eq] at this
      exact this.le
    have := norm_integral_le_of_norm_le_const b
    rw [probReal_univ, mul_one] at this
    linarith
  exact tendsto_nhds_unique t1 t2

/-- `thm:aniso`: every weak limit, as the step size tends to zero, of stationary laws of the noisy chain is
annihilated by the generator `𝓛`. -/
theorem weak_limit {lam : ℝ} {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2)
    (hκ : IsShear lam κ) {s : E → E} {K : E → E →L[ℝ] E} (hs : Continuous s) (hK : Continuous K) (c τ : ℝ)
    {ι : Type*} {l : Filter ι} [NeBot l] {h : ι → ℝ} (h0 : ∀ᶠ i in l, 0 < h i) (hl : Tendsto h l (𝓝 0))
    {μ : ι → ProbabilityMeasure (Phase E)} {ν : ProbabilityMeasure (Phase E)}
    (st : ∀ᶠ i in l, Stat (step κ s K c τ (h i)) (μ i : Measure (Phase E))) (lim : Tendsto μ l (𝓝 ν))
    {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) (cf : HasCompactSupport f) :
    ∫ z, gen lam c τ s K f (up z) ∂(ν : Measure (Phase E)) = 0 :=
  weak_limitG mκ hκ (hs.comp continuous_fst) (hK.comp continuous_fst) c τ h0 hl st lim hf cf

end RTS.AnisoStationary
