import RTS.Dynamics.Flow.FlowStatements

/-!
# The bending constant is fixed by the target (paper: section 2, `thm:invariance`)

If the flow `x' = u`, `u' = a P_u s(x)` preserves `ρ₀ = π ⊗ Unif` for an integrable `π = e^{-L}`, then
`a = 1/(D-1)`. The two Jacobians of the flow that follow from the invariance of `e^{-a(D-1)L}` and of
`e^{-L}` agree, so `(a(D-1) - 1)(L(x_t) - L(x_0)) = 0`.
-/

open MeasureTheory Measure ProbabilityTheory Real Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.FlowUnique

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance RTS.FlowLaplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An integrable `e^{-L}` excludes a score that vanishes everywhere. -/
theorem score_ne_zero {L : E → ℝ} {s : E → E} (h : Score L s) [Nontrivial E] [IsFiniteMeasure (piL L)] :
    ¬ ∀ x, s x = 0 := by
  intro h0
  have hc : ∀ x, L x = L 0 := fun x => by
    refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun y => (h.grad y).hasFDerivAt.differentiableAt)
      (fun y => ?_) x 0
    rw [(h.grad y).hasFDerivAt.fderiv, h0, neg_zero, map_zero]
  have h2 : piL L univ = ⊤ := by
    rw [piL, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [hc]
    rw [lintegral_const, measure_univ_of_isAddLeftInvariant, ENNReal.mul_top]
    simpa using exp_pos _
  exact measure_ne_top _ _ h2

/-- Section 2: the flow with the bending constant `a` preserves `π ⊗ Unif` for all times only if
`a = 1/(D-1)`. The converse is `FlowInvariance.flow_target`. -/
theorem unique_c {L : E → ℝ} {s : E → E} (h : Score L s) (hD : 2 ≤ Module.finrank ℝ E)
    [IsFiniteMeasure (piL L)] {a : ℝ}
    (hinv : ∀ t, MeasurePreserving (flow (fun x => a • s x) t) (rho L) (rho L)) :
    a = (cod E : ℝ)⁻¹ := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hF := lip_smul a h.lip
  have cL : Continuous L := continuous_iff_continuousAt.mpr fun x =>
    (hasGradientAt_iff_hasFDerivAt.mp (h.grad x)).continuousAt
  have mL : Measurable L := cL.measurable
  have c0 : (cod E : ℝ) ≠ 0 := by
    have : cod E ≠ 0 := by unfold cod; omega
    exact_mod_cast this
  by_contra hne
  have hk : a * cod E - 1 ≠ 0 := fun h1 => hne (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h1))
  -- at every fixed time `L` does not change, almost surely
  have fixed : ∀ t, ∀ᵐ z ∂((volume : Measure E).prod (unif E)),
      L (flow (fun x => a • s x) t z).1 = L z.1 := by
    intro t
    have mφ := measurable_flow_right hF t
    have m1 : Measurable fun z => L (flow (fun x => a • s x) t z).1 := mL.comp (measurable_fst.comp mφ)
    have m2 : Measurable fun z : Phase E => L z.1 := mL.comp measurable_fst
    have J : ∀ f : Phase E → ℝ≥0∞, Measurable f →
        ∫⁻ z, f (flow (fun x => a • s x) t z) *
          ENNReal.ofReal (exp (L (flow (fun x => a • s x) t z).1 - L z.1)) ∂(volume.prod (unif E)) =
            ∫⁻ z, f z ∂(volume.prod (unif E)) := fun f hf => by
      have n1 : Measurable fun z : Phase E => f z * ENNReal.ofReal (exp (L z.1)) := by fun_prop
      have n2 : Measurable fun z : Phase E => f (flow (fun x => a • s x) t z) *
          ENNReal.ofReal (exp (L (flow (fun x => a • s x) t z).1)) := n1.comp mφ
      have e := (hinv t).lintegral_comp n1
      rw [lintegral_rho mL n2, lintegral_rho mL n1] at e
      refine Eq.trans (lintegral_congr fun z => ?_) (e.trans (lintegral_congr fun z => ?_))
      · rw [sub_eq_add_neg, exp_add, ENNReal.ofReal_mul (exp_pos _).le]; ring
      · rw [mul_comm, mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_neg_cancel,
          exp_zero, ENNReal.ofReal_one, mul_one]
    filter_upwards [flow_energy_zero hF (h.pot a) t (m1.sub m2).exp (fun z => exp_pos _) J] with z hz
    rw [← exp_add, ← exp_sub, log_exp] at hz
    simp only [Pi.sub_apply] at hz
    have : (a * cod E - 1) * (L (flow (fun x => a • s x) t z).1 - L z.1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hk)
  -- hence `u · s(x) = 0` almost surely
  have orth : ∀ᵐ z ∂((volume : Measure E).prod (unif E)), ⟪(z.2 : E), s z.1⟫ = 0 := by
    have all : ∀ᵐ z ∂((volume : Measure E).prod (unif E)), ∀ q : ℚ,
        L (flow (fun x => a • s x) (q : ℝ) z).1 = L z.1 := ae_all_iff.mpr fun q => fixed q
    filter_upwards [all] with z hz
    have c : Continuous fun t => L (flow (fun x => a • s x) t z).1 :=
      cL.comp (continuous_fst.comp (isRay_flow hF z).continuous)
    have e : (fun t => L (flow (fun x => a • s x) t z).1) = fun _ => L z.1 :=
      Rat.denseRange_cast.equalizer c continuous_const (funext hz)
    have d := (isRay_flow hF z).comp_deriv (fun x => (h.grad x).hasFDerivAt) 0
    rw [e] at d
    have d2 := d.unique (hasDerivAt_const (0 : ℝ) (L z.1))
    rw [flow_zero hF, InnerProductSpace.toDual_apply_apply, inner_neg_left, neg_eq_zero] at d2
    rw [real_inner_comm]; exact d2
  -- averaging over the direction
  have s0 : ∀ᵐ x ∂(volume : Measure E), s x = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod orth] with x hx
    have e1 : ∫ u : Dir E, ⟪(u : E), s x⟫ ^ 2 ∂unif E = 0 := by
      rw [integral_congr_ae (hx.mono fun u hu => by rw [hu])]; simp
    rw [SphereMoments.second, div_eq_zero_iff] at e1
    rcases e1 with e1 | e1
    · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp e1)
    · have : (Module.finrank ℝ E : ℝ) ≠ 0 := by
        have : Module.finrank ℝ E ≠ 0 := by omega
        exact_mod_cast this
      exact absurd e1 this
  have := (h.lip.continuous.ae_eq_iff_eq volume continuous_const).mp s0
  exact score_ne_zero h fun x => congrFun this x

/-- `thm:invariance`(iii): the flow with the bending constant `a` preserves `π ⊗ Unif` for all times if
and only if `a = 1/(D-1)`. -/
theorem iff_c {L : E → ℝ} {s : E → E} (h : Score L s) (hD : 2 ≤ Module.finrank ℝ E)
    [IsFiniteMeasure (piL L)] (a : ℝ) :
    (∀ t, MeasurePreserving (flow (fun x => a • s x) t) (rho L) (rho L)) ↔ a = (cod E : ℝ)⁻¹ :=
  ⟨unique_c h hD, fun e t => e ▸ flow_target h hD t⟩

end RTS.FlowUnique
