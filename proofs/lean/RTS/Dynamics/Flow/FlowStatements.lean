import RTS.Dynamics.Flow.FrequencyGaussian
import RTS.Dynamics.Flow.NoEigenvalueOne
import RTS.Dynamics.Flow.KickFieldDivergence

/-!
# The statements of the flow group in the form of the paper

`thm:invariance`(ii), `thm:jacobian`(ii), `prop:radial-targets`, `thm:omega-L` and `thm:no-eig-one` for
the flow of the potential `L` itself, with the hypotheses that the paper states: radial profiles `g`
are defined on `[0, ∞)` only, and `Var L > 0` follows from the integrability of `e^{-L}`.
-/

open MeasureTheory Measure ProbabilityTheory Real Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ENNReal NNReal Laplacian

namespace RTS.FlowPaper

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance RTS.FlowRadial RTS.FlowOmega RTS.FlowLaplace
open RTS.GaussianStart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `J` is a Jacobian of `T` with respect to `dx du`. -/
def IsJac (T : Phase E → Phase E) (J : Phase E → ℝ) : Prop :=
  Measurable J ∧ (∀ z, 0 < J z) ∧ ∀ f : Phase E → ℝ≥0∞, Measurable f →
    ∫⁻ z, f (T z) * ENNReal.ofReal (J z) ∂(volume.prod (unif E)) = ∫⁻ z, f z ∂(volume.prod (unif E))

/-- `thm:invariance`(ii): for every `c̃` there is one ray through each point, it exists for all times,
`|x(t) - x(0)| ≤ |t|`, and the flow has a Jacobian whose logarithm has the derivative
`-c̃ (D-1) u · s(x)` at time `0`, the divergence of the field. -/
theorem invariance_ii {L : E → ℝ} {s : E → E} (h : Score L s) (a : ℝ) :
    (∀ z : Phase E, ∃! γ : ℝ → Phase E, IsRay (fun x => a • s x) γ ∧ γ 0 = z) ∧
    (∀ (z : Phase E) t, ‖(flow (fun x => a • s x) t z).1 - z.1‖ ≤ |t|) ∧
    ∃ J : ℝ → Phase E → ℝ, (∀ t, IsJac (flow (fun x => a • s x) t) (J t)) ∧
      ∀ z : Phase E, HasDerivAt (fun t => log (J t z)) (-(a * cod E * ⟪(z.2 : E), s z.1⟫)) 0 := by
  have hF := lip_smul a h.lip
  have cL : Continuous L := continuous_iff_continuousAt.mpr fun x =>
    (hasGradientAt_iff_hasFDerivAt.mp (h.grad x)).continuousAt
  refine ⟨fun z => ⟨fun t => flow _ t z, ⟨isRay_flow hF z, flow_zero hF z⟩, fun γ hγ => ?_⟩,
    fun z t => disp_flow hF t z, fun t z => exp (a * cod E * L (flow (fun x => a • s x) t z).1 -
      a * cod E * L z.1), fun t => ⟨?_, fun z => exp_pos _, fun f hf => flow_jacobian hF (h.pot a) t hf⟩,
    fun z => ?_⟩
  · funext t
    rw [← hγ.2]; exact hγ.1.eq_flow hF t
  · have m1 : Measurable fun z => (flow (fun x => a • s x) t z).1 :=
      measurable_fst.comp (measurable_flow_right hF t)
    exact (((cL.measurable.comp m1).const_mul _).sub
      ((cL.measurable.comp measurable_fst).const_mul _)).exp
  · simp only [log_exp]
    have d := (isRay_flow hF z).comp_deriv (fun x => (h.grad x).hasFDerivAt) 0
    refine ((d.const_mul (a * cod E)).sub_const _).congr_deriv ?_
    rw [flow_zero hF, InnerProductSpace.toDual_apply_apply, inner_neg_left, real_inner_comm]; ring

/-- `thm:jacobian`(ii) for the flow of the sampler: the time-`S` map has the Jacobian
`e^{L(x_S) - L(x_0)}`, its energy error is `0` at every point, and every other Jacobian of the map
gives `W = 0` almost everywhere. -/
theorem jacobian_ii {L : E → ℝ} {s : E → E} (h : Score L s) (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ)
    {Φ : Phase E → Phase E} (hΦ : Φ = flow (fun x => (cod E : ℝ)⁻¹ • s x) S) :
    (IsJac Φ (fun z => exp (L (Φ z).1 - L z.1)) ∧
      ∀ z, -log (exp (-L (Φ z).1) * exp (L (Φ z).1 - L z.1) / exp (-L z.1)) = 0) ∧
    ∀ J, IsJac Φ J → ∀ᵐ z ∂(volume.prod (unif E)), -log (exp (-L (Φ z).1) * J z / exp (-L z.1)) = 0 := by
  have hF := lip_smul (cod E : ℝ)⁻¹ h.lip
  have c0 : (cod E : ℝ) ≠ 0 := by
    have : cod E ≠ 0 := by unfold cod; omega
    exact_mod_cast this
  have hV : FlowSteps.Pot (fun x => (cod E : ℝ)⁻¹ • s x) L := by
    have := h.pot (cod E : ℝ)⁻¹
    simpa [inv_mul_cancel₀ c0] using this
  have cL : Continuous L := hV.continuous
  subst hΦ
  refine ⟨⟨⟨?_, fun z => exp_pos _, fun f hf => flow_jacobian hF hV S hf⟩, fun z => ?_⟩,
    fun J hJ => flow_energy_zero hF hV S hJ.1 hJ.2.1 hJ.2.2⟩
  · have m1 : Measurable fun z => (flow (fun x => (cod E : ℝ)⁻¹ • s x) S z).1 :=
      measurable_fst.comp (measurable_flow_right hF S)
    exact ((cL.measurable.comp m1).sub (cL.measurable.comp measurable_fst)).exp
  · rw [← exp_add, ← exp_sub, log_exp]; ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- A profile `g` on `[0, ∞)` with a locally Lipschitz derivative extends to the line. -/
theorem extend {g g' : ℝ → ℝ} (dg : ∀ r, 0 ≤ r → HasDerivWithinAt g (g' r) (Ici 0) r)
    (hg' : LocallyLipschitzOn (Ici 0) g') : ∃ G G' : ℝ → ℝ, (∀ r, HasDerivAt G (G' r) r) ∧
      LocallyLipschitz G' ∧ ∀ r, 0 ≤ r → G r = g r ∧ G' r = g' r := by
  refine ⟨fun r => g (max r 0) + g' 0 * min r 0, fun r => g' (max r 0), fun r => ?_, fun r => ?_,
    fun r hr => by simp [hr]⟩
  · rcases lt_trichotomy r 0 with hr | rfl | hr
    · have d : HasDerivAt (fun r : ℝ => g 0 + g' 0 * r) (g' 0) r := by
        simpa using ((hasDerivAt_id r).const_mul (g' 0)).const_add (g 0)
      simp only [max_eq_right hr.le]
      refine d.congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hr] with y hy
      rw [max_eq_right hy.le, min_eq_left hy.le]
    · simp only [max_self]
      have d1 : HasDerivWithinAt (fun r => g (max r 0) + g' 0 * min r 0) (g' 0) (Ici 0) 0 :=
        (dg 0 le_rfl).congr (fun y hy => by simp [mem_Ici.mp hy]) (by simp)
      have d2 : HasDerivWithinAt (fun r => g (max r 0) + g' 0 * min r 0) (g' 0) (Iic 0) 0 := by
        have d : HasDerivAt (fun r : ℝ => g 0 + g' 0 * r) (g' 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (g' 0)).const_add (g 0)
        exact d.hasDerivWithinAt.congr (fun y hy => by simp [mem_Iic.mp hy]) (by simp)
      have := d1.union d2
      rwa [Ici_union_Iic, hasDerivWithinAt_univ] at this
    · simp only [max_eq_left hr.le]
      refine ((dg r hr.le).hasDerivAt (Ici_mem_nhds hr)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hr] with y hy
      rw [max_eq_left hy.le, min_eq_right hy.le, mul_zero, add_zero]
  · have lm : LipschitzWith 1 fun r : ℝ => max r 0 := LipschitzWith.id.max_const 0
    have h0 : max r 0 ∈ Ici (0 : ℝ) := mem_Ici.mpr (le_max_right r 0)
    obtain ⟨K, t, ht, hK⟩ := hg' h0
    refine ⟨K, (fun r : ℝ => max r 0) ⁻¹' t, ?_, fun a ha b hb => ?_⟩
    · exact tendsto_nhdsWithin_iff.mpr ⟨lm.continuous.tendsto r, .of_forall fun y => mem_Ici.mpr (le_max_right y 0)⟩ ht
    · refine (hK ha hb).trans (mul_le_mul_right ?_ _)
      simpa using lm a b

omit [MeasurableSpace E] [BorelSpace E] in
theorem neg_grad {g g' : ℝ → ℝ} (dg : ∀ r, HasDerivAt g (g' r) r) (hg' : LocallyLipschitz g')
    {L : E → ℝ} (hL : ∀ x, L x = g (‖x‖ ^ 2)) (x : E) : -(gradient L x) = rs g' x := by
  rw [show L = fun x => g (‖x‖ ^ 2) from funext hL, ((score_rs (E := E) dg hg').2 x).gradient, neg_neg]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `prop:radial-targets`. Let `L(x) = g(|x|²)`, where `g` has a locally Lipschitz derivative on
`[0, ∞)`. The ray of `L` through `z` stays in the plane of `x(0)` and `u(0)`, `(R, q)` solves the closed
system, and `m e^{-2cL}` is constant. The bending constant `c` is arbitrary. -/
theorem radial_targets {g g' : ℝ → ℝ} (dg : ∀ r, 0 ≤ r → HasDerivWithinAt g (g' r) (Ici 0) r)
    (hg' : LocallyLipschitzOn (Ici 0) g') {L : E → ℝ} (hL : ∀ x, L x = g (‖x‖ ^ 2)) (c : ℝ) (z : Phase E)
    {φ : ℝ → Phase E} (hφ : φ = fun t => flow (fun x => c • -(gradient L x)) t z) :
    (IsRay (fun x => c • -(gradient L x)) φ ∧ φ 0 = z) ∧
    (∀ t, (φ t).1 ∈ Submodule.span ℝ {z.1, (z.2 : E)} ∧
      ((φ t).2 : E) ∈ Submodule.span ℝ {z.1, (z.2 : E)}) ∧
    (∀ t, HasDerivAt (fun t => ‖(φ t).1‖ ^ 2) (2 * ⟪(φ t).1, ((φ t).2 : E)⟫) t) ∧
    (∀ t, HasDerivAt (fun t => ⟪(φ t).1, ((φ t).2 : E)⟫)
      (1 - 2 * c * g' (‖(φ t).1‖ ^ 2) * (‖(φ t).1‖ ^ 2 - ⟪(φ t).1, ((φ t).2 : E)⟫ ^ 2)) t) ∧
    ∀ t, (‖(φ t).1‖ ^ 2 - ⟪(φ t).1, ((φ t).2 : E)⟫ ^ 2) * exp (-(2 * c * L (φ t).1)) =
      (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2) * exp (-(2 * c * L z.1)) := by
  obtain ⟨K, K', dK, lK, e⟩ := extend dg hg'
  have hK : ∀ x : E, L x = K (‖x‖ ^ 2) := fun x => by rw [hL, (e _ (sq_nonneg _)).1]
  have hs : (fun x => c • -(gradient L x)) = fun x : E => c • rs K' x :=
    funext fun x => by rw [neg_grad dK lK hK]
  have hF : LocallyLipschitz fun x : E => c • rs K' x := lip_smul c (lip_rs lK)
  rw [hs] at hφ ⊢
  obtain ⟨a1, a2, a3, a4⟩ := FlowRadial.radial_targets dK lK z hφ
  refine ⟨⟨hφ ▸ isRay_flow hF z, by rw [hφ]; exact flow_zero hF z⟩, a1, a2, fun t => ?_, fun t => ?_⟩
  · rw [← (e _ (sq_nonneg ‖(φ t).1‖)).2]; exact a3 t
  · rw [hK, hK]; exact a4 t

/-- **`thm:no-eig-one`.** `L(x) = g(|x|²)`, where `g` has a locally Lipschitz derivative on `[0, ∞)`,
`e^{-L}` is integrable, `S > 0` and `D ≥ 2`. If `f ∈ L²(π)` is radial and `P f = f`, where
`P f(x) = E_u f(x_S(x, u))` for the flow of `L`, then `f` is constant almost everywhere. If in addition
`E_π f = 0`, then `f = 0` almost everywhere. -/
theorem no_eig_one {g g' : ℝ → ℝ} (hD : 2 ≤ Module.finrank ℝ E)
    (dg : ∀ r, 0 ≤ r → HasDerivWithinAt g (g' r) (Ici 0) r) (hg' : LocallyLipschitzOn (Ici 0) g')
    {L : E → ℝ} (hL : ∀ x, L x = g (‖x‖ ^ 2)) (hi : Integrable fun x : E => exp (-L x)) {S : ℝ}
    (hS : 0 < S) {f : E → ℝ} (hf : MemLp f 2 (piL L)) {φ : ℝ → ℝ} (mφ : Measurable φ)
    (hr : ∀ᵐ x ∂piL L, f x = φ ‖x‖)
    (hP : ∀ᵐ x ∂piL L, ∫ u, f (flow (fld L) S (x, u)).1 ∂unif E = f x) :
    (∃ a, ∀ᵐ x ∂piL L, f x = a) ∧ (∫ x, f x ∂piL L = 0 → ∀ᵐ x ∂piL L, f x = 0) := by
  obtain ⟨K, K', dK, lK, e⟩ := extend dg hg'
  have hK : ∀ x : E, L x = K (‖x‖ ^ 2) := fun x => by rw [hL, (e _ (sq_nonneg _)).1]
  have hs : fld L = fun x : E => (cod E : ℝ)⁻¹ • rs K' x :=
    funext fun x => by rw [fld, neg_grad dK lK hK]
  simp_rw [hK] at hi
  exact FlowNoEig.no_eig_one hD dK lK hi hS (funext hK) hs hf mφ hr hP

/-- `thm:no-eig-one` on the standard normal, whose flow has the field `-x/(D-1)`. -/
theorem no_eig_one_gauss (hD : 2 ≤ Module.finrank ℝ E) {S : ℝ} (hS : 0 < S) {f : E → ℝ}
    (hf : MemLp f 2 (stdGaussian E)) {φ : ℝ → ℝ} (mφ : Measurable φ)
    (hr : ∀ᵐ x ∂stdGaussian E, f x = φ ‖x‖)
    (hP : ∀ᵐ x ∂stdGaussian E, ∫ u, f (flow (FlowVarW.G E) S (x, u)).1 ∂unif E = f x) :
    (∃ a, ∀ᵐ x ∂stdGaussian E, f x = a) ∧
      (∫ x, f x ∂stdGaussian E = 0 → ∀ᵐ x ∂stdGaussian E, f x = 0) := by
  have hi : Integrable fun x : E => exp (-L0 x) := by
    have h : IsFiniteMeasure (piL (L0 : E → ℝ)) := by rw [FlowOmegaGauss.piL_L0]; infer_instance
    refine ⟨measurable_L0.neg.exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => (exp_pos _).le)]
    have := measure_lt_top (piL (L0 : E → ℝ)) univ
    rwa [piL, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  rw [← FlowOmegaGauss.piL_L0] at hf hr hP ⊢
  rw [← FlowOmegaGauss.fld_L0] at hP
  refine no_eig_one (g := fun r => r / 2 + Module.finrank ℝ E / 2 * log (2 * π)) (g' := fun _ => 1 / 2) hD
    (fun r _ => (((hasDerivAt_id r).div_const 2).add_const _).hasDerivWithinAt)
    (LipschitzWith.const _).locallyLipschitz.locallyLipschitzOn (fun x => ?_) hi hS hf mφ hr hP
  rw [L0]

/-- `Var_π L > 0`: a constant `L` has no integrable `e^{-L}`. -/
theorem var_pos {L : E → ℝ} (cL : Continuous L) [Nontrivial E] [IsProbabilityMeasure (piL L)]
    (hm : MemLp L 2 (piL L)) : 0 < Var[L; piL L] := by
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h => ?_
  have h1 := ae_eq_integral_of_variance_eq_zero hm h.symm
  have ac : (volume : Measure E) ≪ piL L := withDensity_absolutelyContinuous'
    (cL.neg.rexp.measurable.ennreal_ofReal.aemeasurable) (.of_forall fun x => by simpa using exp_pos _)
  have h3 : ∀ᵐ x ∂(volume : Measure E), L x = ∫ y, L y ∂piL L := ac.ae_le h1
  have h4 : ∫⁻ x, ENNReal.ofReal (exp (-L x)) ∂(volume : Measure E) =
      ∫⁻ _, ENNReal.ofReal (exp (-∫ y, L y ∂piL L)) ∂(volume : Measure E) :=
    lintegral_congr_ae (h3.mono fun x hx => by simp only [hx])
  have h2 : piL L univ = ⊤ := by
    rw [piL, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h4, lintegral_const,
      measure_univ_of_isAddLeftInvariant, ENNReal.mul_top]
    simpa using exp_pos _
  rw [measure_univ] at h2
  exact ENNReal.one_ne_top h2

/-- **`thm:omega-L`.** The potential `L ∈ C³` has the normalised density `e^{-L}`, and `L`, `L̇`, `L̈`
and the third derivative of `L` along the flow are square integrable under `ρ₀`. -/
theorem omega_L {L : E → ℝ} (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E)
    [IsProbabilityMeasure (rho L)] (hm : ∀ k ≤ 3, MemLp (dot (fld L) L k) 2 (rho L)) :
    0 < Var[L; piL L] ∧
    -- (i) the two forms of the frequency and the expansion
    (0 < om2 L ∧ Integrable (Δ L) (piL L) ∧
      om2 L = (∫ x, Δ L x ∂piL L) / (Module.finrank ℝ E * Var[L; piL L]) ∧
      ∀ S, |corr L S - (1 - om2 L * S ^ 2 / 2 + om4 L * S ^ 4 / 24)| ≤
        S ^ 6 * (∫ z, dot (fld L) L 3 z ^ 2 ∂rho L) / (720 * Var[L; piL L])) ∧
    -- (ii) the spectral measure and its moments
    ((∃! ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν.map (fun ω => -ω) = ν ∧
        ∀ S, ∫ ω, cos (ω * S) ∂ν = corr L S) ∧
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → (∀ S, ∫ ω, cos (ω * S) ∂ν = corr L S) →
        Integrable (fun ω : ℝ => ω ^ 4) ν ∧ ∫ ω, ω ^ 2 ∂ν = om2 L ∧ ∫ ω, ω ^ 4 ∂ν = om4 L ∧
        Var[fun ω => ω ^ 2; ν] / (∫ ω, ω ^ 2 ∂ν) ^ 2 = om4 L / om2 L ^ 2 - 1) ∧
    -- (iii) comparison with the cosine
    (∀ S, |corr L S - cos (√(om2 L) * S)| ≤ √(om2 L) * |S| * √(om4 L / om2 L ^ 2 - 1)) ∧
    1 - corr L (2 * π / √(om2 L)) ≤ 2 * π ^ 2 * (om4 L / om2 L ^ 2 - 1) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  haveI : SFinite (piL L) := by unfold piL; infer_instance
  have mp : MeasurePreserving (Prod.fst : Phase E → E) (rho L) (piL L) := by
    rw [rho_eq]; exact measurePreserving_fst
  haveI : IsProbabilityMeasure (piL L) := by
    rw [← mp.map_eq]; exact (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).mpr inferInstance
  have m0 : MemLp L 2 (piL L) := by
    have h := hm 0 (by norm_num)
    have e : dot (fld L) L 0 = L ∘ (Prod.fst : Phase E → E) := funext fun z => by
      have hF : LocallyLipschitz (fld L) := ((contDiff_fld hL).of_le (by norm_num)).locallyLipschitz
      simp [dot, flow_zero hF]
    rw [e] at h
    rw [← mp.map_eq]
    exact (memLp_map_measure_iff hL.continuous.aestronglyMeasurable mp.aemeasurable).mpr h
  have hV := var_pos hL.continuous m0
  exact ⟨hV, FlowLaplace.omega_L hL hD hm hV⟩

end RTS.FlowPaper
