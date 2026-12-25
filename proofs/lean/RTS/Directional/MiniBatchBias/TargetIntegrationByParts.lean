import RTS.Directional.MiniBatchBias.MiniBatchBiasFormula

/-!
# Integration by parts for the target (paper: `thm:minibatch`)

The density `e^{-U}` on the whole space, or on a cell of a lattice when `U` is periodic, satisfies the
score identity of `Prd`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal Pointwise

namespace RTS.TargetLaw

open StepExpansion KineticRefresh StepSplitting BiasFormula CurveTaylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A base measure on which derivatives of functions with the translation symmetry integrate to zero. -/
structure Base (Γ : Set E) (m : Measure E) : Prop where
  ne : m ≠ 0
  sf : SFinite m
  ibp : ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → (∀ g ∈ Γ, ∀ x, ψ (x + g) = ψ x) → ∀ w, Integrable ψ m →
    Integrable (fun x => fderiv ℝ ψ x w) m → ∫ x, fderiv ℝ ψ x w ∂m = 0

/-- The whole space. -/
theorem base_space : Base ({0} : Set E) (volume : Measure E) := by
  refine ⟨NeZero.ne _, inferInstance, fun ψ hψ _ w i0 i1 => ?_⟩
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E)) (𝕜 := ℝ)
    (f := fun _ => (1 : ℝ)) (g := ψ) (v := w) (by simp) (by simpa using i1) (by simpa using i0)
    (fun x _ => differentiableAt_const _) (fun x _ => (hψ.differentiable one_ne_zero).differentiableAt)
  simpa using this

section lattice
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)

/-- The translations of a lattice. -/
noncomputable def lat : Set E := (Submodule.span ℤ (Set.range b) : Set E)

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem per_bdd [NormedSpace ℝ E] [FiniteDimensional ℝ E] (b : Module.Basis ι ℝ E) {G : Type*} [NormedAddCommGroup G]
    {f : E → G} (cf : Continuous f) (hf : ∀ g ∈ (Submodule.span ℤ (Set.range b) : Set E), ∀ x, f (x + g) = f x) :
    ∃ M, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  have c : IsCompact (closure (ZSpan.fundamentalDomain b)) :=
    (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  obtain ⟨M, hM⟩ := c.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨|M|, abs_nonneg _, fun x => ?_⟩
  have : f x = f (ZSpan.fract b x) := by
    rw [ZSpan.fract_apply, sub_eq_add_neg]
    exact (hf _ (neg_mem (ZSpan.floor b x).2) x).symm
  rw [this]
  exact (hM _ (subset_closure (ZSpan.fract_mem_fundamentalDomain b x))).trans (le_abs_self _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem per_fderiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Γ : Set E} {f : E → G}
    (hf : ∀ g ∈ Γ, ∀ x, f (x + g) = f x) : ∀ g ∈ Γ, ∀ x, fderiv ℝ f (x + g) = fderiv ℝ f x := fun g hg x => by
  rw [← fderiv_comp_add_right]; congr 1; exact funext fun y => hf g hg y

theorem per_shift {ψ : E → ℝ} (hψ : ∀ g ∈ lat b, ∀ x, ψ (x + g) = ψ x) (c : E) :
    ∫ x in ZSpan.fundamentalDomain b, ψ (x + c) = ∫ x in ZSpan.fundamentalDomain b, ψ x := by
  have F := ZSpan.isAddFundamentalDomain b (volume : Measure E)
  have F' : IsAddFundamentalDomain (Submodule.span ℤ (Set.range b)) (c +ᵥ ZSpan.fundamentalDomain b) volume :=
    F.vadd_of_comm c
  have e : ∫ x in ZSpan.fundamentalDomain b, ψ (x + c) = ∫ x in c +ᵥ ZSpan.fundamentalDomain b, ψ x := by
    have := (measurePreserving_add_right (volume : Measure E) c).setIntegral_preimage_emb
      (measurableEmbedding_addRight c) ψ (c +ᵥ ZSpan.fundamentalDomain b)
    rw [← this]; congr 2
    ext x; simp only [Set.mem_preimage, Set.mem_vadd_set]
    constructor
    · intro hx; exact ⟨x, hx, by simp [add_comm]⟩
    · rintro ⟨y, hy, hxy⟩
      have : y = x := by simpa [add_comm] using hxy
      rwa [← this]
  have inv : VAddInvariantMeasure (Submodule.span ℤ (Set.range b)) E volume :=
    ⟨fun g A hA => (measurePreserving_add_left (volume : Measure E) (g : E)).measure_preimage hA.nullMeasurableSet⟩
  rw [e]
  refine F'.setIntegral_eq F fun g x => ?_
  have := hψ g g.2 x
  rwa [add_comm] at this

/-- One cell of a lattice. -/
theorem base_cell : Base (lat b) ((volume : Measure E).restrict (ZSpan.fundamentalDomain b)) := by
  have bd := ZSpan.fundamentalDomain_isBounded b
  have fin : IsFiniteMeasure ((volume : Measure E).restrict (ZSpan.fundamentalDomain b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact bd.measure_lt_top⟩
  refine ⟨fun h => ?_, inferInstance, fun ψ hψ hp w i0 i1 => ?_⟩
  · have := congrArg (fun μ : Measure E => μ Set.univ) h
    simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at this
    exact ZSpan.measure_fundamentalDomain_ne_zero b this
  · obtain ⟨M, M0, hM⟩ := per_bdd b (f := fderiv ℝ ψ) (hψ.continuous_fderiv one_ne_zero) (per_fderiv hp)
    have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (volume : Measure E).restrict (ZSpan.fundamentalDomain b)) (F := fun (t : ℝ) x => ψ (x + t • w))
      (F' := fun t x => fderiv ℝ ψ (x + t • w) w) (x₀ := 0) (bound := fun _ => M * ‖w‖) (s := Set.univ) Filter.univ_mem
      (.of_forall fun t => (hψ.continuous.comp (by fun_prop)).aestronglyMeasurable) (by simpa using i0)
      (((hψ.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const).aestronglyMeasurable
      (.of_forall fun x t _ => (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hM _))
      (integrable_const _) (.of_forall fun x t _ => ?_)).2
    · have c : (fun t : ℝ => ∫ x in ZSpan.fundamentalDomain b, ψ (x + t • w)) =
          fun _ => ∫ x in ZSpan.fundamentalDomain b, ψ x := funext fun t => per_shift b hp (t • w)
      rw [c] at d
      have := d.unique (hasDerivAt_const _ _)
      simpa using this
    · have h1 : HasDerivAt (fun t : ℝ => x + t • w) w t := by
        simpa using ((hasDerivAt_id t).smul_const w).const_add x
      exact ((hψ.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t h1

end lattice

variable {V : E × E → ℝ} {Cv : ℝ} {Γ : Set E} {s : E → E} {U : E → ℝ} {m : Measure E}

/-- **The score identity.** -/
theorem prd (Q : Quad V Cv) (B : Base Γ m) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    (pU : ∀ g ∈ Γ, ∀ x, U (x + g) = U x) (iU : Integrable (fun x => exp (-U x)) m)
    (scs : SC V fun z : E × E => s z.1) {θ : ℝ} (θ0 : 0 < θ)
    (iV : Integrable (fun z => exp (θ * V z)) ((m.tilted fun x => -U x).prod (stdGaussian E))) :
    Prd V Γ s (m.tilted fun x => -U x) := by
  have := B.sf
  have : NeZero m := ⟨B.ne⟩
  have pp : IsProbabilityMeasure (m.tilted fun x => -U x) := isProbabilityMeasure_tilted iU
  have int : ∀ f : E × E → ℝ, SC V f → Integrable f ((m.tilted fun x => -U x).prod (stdGaussian E)) := fun f hf => by
    obtain ⟨A, A0, hA⟩ := hf.slow θ θ0
    exact (iV.const_mul A).mono' hf.1.continuous.aestronglyMeasurable (.of_forall fun z => by
      simpa using hA z)
  refine ⟨pp, int, fun φ hφ => ?_⟩
  obtain ⟨pr, hpr⟩ : ∃ pr, pr = m.tilted fun x => -U x := ⟨_, rfl⟩
  have sv := SC_vel (V := V) Q
  -- the two parts
  let X₁ : E × E → E × E := fun z => (z.2, 0)
  let X₂ : E × E → E × E := fun z => (0, s z.1)
  have sv2 : SC V fun z : E × E => z.2 := SC.clm Q.nonneg (ContinuousLinearMap.snd ℝ E E) (X := velF) sv
  have s1 : SC V X₁ := SC.clm Q.nonneg (ContinuousLinearMap.inl ℝ E E) sv2
  have s2 : SC V X₂ := SC.up Q.nonneg scs
  let f₁ := along X₁ φ
  let f₂ := along X₂ φ
  have t1 : SC V f₁ := hφ.1.along s1
  have t2 : SC V f₂ := hφ.1.along s2
  let f₃ : E × E → ℝ := fun z => ⟪z.2, s z.1⟫ * φ z
  have t3 : SC V f₃ := by
    have a : SC V fun z : E × E => innerSL ℝ z.2 := SC.clm Q.nonneg (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) sv2
    have c : SC V fun z : E × E => ⟪z.2, s z.1⟫ := StepSplitting.SC.app a scs
    have d : SC V fun z : E × E => ContinuousLinearMap.mul ℝ ℝ ⟪z.2, s z.1⟫ := SC.clm Q.nonneg _ c
    exact StepSplitting.SC.app d hφ.1
  have i1 := int _ t1
  have i2 := int _ t2
  have i3 := int _ t3
  rw [← hpr] at i1 i2 i3 pp ⊢
  have e : ∀ z : E × E, fderiv ℝ φ z (z.2, s z.1) = f₁ z + f₂ z := fun z => by
    have : ((z.2, s z.1) : E × E) = X₁ z + X₂ z := Prod.ext (by simp [X₁, X₂]) (by simp [X₁, X₂])
    rw [this, map_add]; rfl
  have h2 : ∫ z, f₂ z ∂pr.prod (stdGaussian E) = ∫ z, f₃ z ∂pr.prod (stdGaussian E) := by
    rw [integral_prod _ i2, integral_prod _ i3]
    exact integral_congr_ae (.of_forall fun x => (vel_ibp Q hφ.1 x (s x)).2.2.symm)
  have h13 : ∫ z, (f₁ z + f₃ z) ∂pr.prod (stdGaussian E) = 0 := by
    rw [integral_prod_symm (fun z => f₁ z + f₃ z) (i1.add i3)]
    refine integral_eq_zero_of_ae ?_
    have a1 := i1.prod_left_ae
    have a3 := i3.prod_left_ae
    have a0 := (int _ hφ.1).prod_left_ae
    rw [← hpr] at a0
    filter_upwards [a1, a3, a0] with v h1 h3 h0
    rw [hpr] at h1 h3 h0 ⊢
    let ψ : E → ℝ := fun x => exp (-U x) * φ (x, v)
    have dφ : ∀ x, HasFDerivAt (fun x => φ (x, v)) (fderiv ℝ φ (x, v) ∘L ContinuousLinearMap.inl ℝ E E) x := fun x =>
      ((hφ.1.1.differentiable (by simp)).differentiableAt.hasFDerivAt (x := (x, v))).comp x (hasFDerivAt_prodMk_left x v)
    have dU : ∀ x, HasFDerivAt (fun x => exp (-U x)) (exp (-U x) • -fderiv ℝ U x) x := fun x =>
      ((hU.differentiable (by simp)).differentiableAt.hasFDerivAt.neg).exp
    have dψ : ∀ x, fderiv ℝ ψ x v = exp (-U x) • (f₁ (x, v) + f₃ (x, v)) := fun x => by
      have dd : HasFDerivAt ψ _ x := (dU x).mul (dφ x)
      rw [dd.fderiv]
      have g1 := gr x v
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        _root_.neg_apply, smul_eq_mul, g1, neg_neg, f₁, f₃, along, X₁]
      rw [real_inner_comm]; ring
    have cψ : ContDiff ℝ 1 ψ := by
      have : ContDiff ℝ ∞ ψ := (hU.neg.exp).mul (hφ.1.1.comp (by fun_prop))
      exact this.of_le (by simp)
    have j0 : Integrable ψ m := (integrable_tilted_iff iU _).mp h0
    have j1 : Integrable (fun x => fderiv ℝ ψ x v) m := by
      simp only [dψ]; exact (integrable_tilted_iff iU _).mp (h1.add h3)
    have z := B.ibp ψ cψ (fun g hg x => by
      have := hφ.2 g hg (x, v)
      simp only [Prod.mk_add_mk, add_zero] at this
      simp only [ψ, pU g hg, this]) v j0 j1
    simp only [dψ] at z
    rw [integral_tilted]
    have : ∀ x, (exp (-U x) / ∫ x, exp (-U x) ∂m) • (f₁ (x, v) + f₃ (x, v)) =
        (∫ x, exp (-U x) ∂m)⁻¹ * (exp (-U x) • (f₁ (x, v) + f₃ (x, v))) := fun x => by
      simp only [smul_eq_mul]; ring
    simp only [this, Pi.zero_apply]
    rw [integral_const_mul, z, mul_zero]
  simp only [e]
  rw [integral_add i1 i3] at h13
  rw [integral_add i1 i2, h2, h13]

end RTS.TargetLaw
