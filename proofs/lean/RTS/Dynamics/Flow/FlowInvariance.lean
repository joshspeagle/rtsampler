import RTS.Dynamics.Flow.StepsToFlow

/-!
# The flow preserves the target (paper: `prop:step`(i), `thm:invariance`(iii), `thm:jacobian`(ii))

`K` steps of arc `S/K` satisfy the exact change of variables `∫ f(Ψ z) e^{-W(z)} dρ = ∫ f dρ`. For
the indicator of an open set `A`, the steps converge to the flow and `W → 0`, so Fatou's lemma gives
`ρ(φ_S⁻¹ A) ≤ ρ(A)`. The same bound for the inverse flow gives equality. The total mass of the target
may be infinite.
-/

open MeasureTheory Measure Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.FlowInvariance

open RTS.Sampler RTS.FlowMap RTS.FlowSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : E → E} {V : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem empty_dir [Subsingleton E] : IsEmpty (Dir E) := ⟨fun u => by
  have := norm_dir u
  rw [Subsingleton.elim (u : E) 0, norm_zero] at this
  exact zero_ne_one this⟩

instance : IsFiniteMeasure (unif E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have := empty_dir (E := E)
    rw [Measure.eq_zero_of_isEmpty (unif E)]; infer_instance
  · infer_instance

theorem open_le_pos (hF : LocallyLipschitz F) (hV : Pot F V) {S : ℝ} (hS : 0 ≤ S)
    {A : Set (Phase E)} (hA : IsOpen A) : rho V (flow F S ⁻¹' A) ≤ rho V A := by
  obtain ⟨d1, d2⟩ := DKD_sums
  have mF : Measurable fun p : E × Unit => (fun _ : Unit => F) p.2 p.1 :=
    hF.continuous.measurable.comp measurable_fst
  have mV : Measurable V := hV.continuous.measurable
  set l : ℕ → List (Sub × Unit) := fun K => moves ((DKD 1).map (scale (S / K))) fun _ : Fin K => ()
    with l_def
  have mA : Measurable (A.indicator (1 : Phase E → ℝ≥0∞)) := measurable_one.indicator hA.measurableSet
  have step : ∀ K, ∫⁻ z, A.indicator 1 (run (fun _ : Unit => F) (l K) z) *
      ENNReal.ofReal (exp (-energy V (fun _ : Unit => F) (l K) z)) ∂rho V = rho V A := fun K => by
    rw [lintegral_energy mF mV _ mA]
    exact lintegral_indicator_one hA.measurableSet
  have low : ∀ z, (flow F S ⁻¹' A).indicator 1 z ≤
      liminf (fun K => A.indicator (1 : Phase E → ℝ≥0∞) (run (fun _ : Unit => F) (l K) z) *
        ENNReal.ofReal (exp (-energy V (fun _ : Unit => F) (l K) z))) atTop := by
    intro z
    by_cases hz : flow F S z ∈ A
    · have h1 : ∀ᶠ K in atTop, run (fun _ : Unit => F) (l K) z ∈ A :=
        (tendsto_run hF d1 d2 hS z).eventually (hA.mem_nhds hz)
      have h2 : Tendsto (fun K => ENNReal.ofReal (exp (-energy V (fun _ : Unit => F) (l K) z)))
          atTop (𝓝 1) := by
        have := (tendsto_energy hF hV d1 d2 hS z).neg.rexp
        simpa using ENNReal.tendsto_ofReal this
      have h3 : Tendsto (fun K => A.indicator (1 : Phase E → ℝ≥0∞) (run (fun _ : Unit => F) (l K) z) *
          ENNReal.ofReal (exp (-energy V (fun _ : Unit => F) (l K) z))) atTop (𝓝 1) := by
        refine h2.congr' ?_
        filter_upwards [h1] with K hK
        simp [hK]
      rw [h3.liminf_eq]
      exact indicator_le_self' (fun _ _ => zero_le_one) z
    · simp [hz]
  have mK : ∀ K, Measurable fun z => A.indicator (1 : Phase E → ℝ≥0∞) (run (fun _ : Unit => F) (l K) z) *
      ENNReal.ofReal (exp (-energy V (fun _ : Unit => F) (l K) z)) := by
    intro K
    obtain ⟨a, b⟩ := measurable_run' (g := fun _ : Unit => F) mF (l K)
    have mW : Measurable (energy V (fun _ : Unit => F) (l K)) := by unfold energy; fun_prop
    exact (mA.comp a).mul (measurable_exp.comp mW.neg).ennreal_ofReal
  calc rho V (flow F S ⁻¹' A) = ∫⁻ z, (flow F S ⁻¹' A).indicator 1 z ∂rho V :=
        (lintegral_indicator_one (measurable_flow_right hF S hA.measurableSet)).symm
    _ ≤ ∫⁻ z, liminf (fun K => A.indicator (1 : Phase E → ℝ≥0∞) (run (fun _ : Unit => F) (l K) z) *
        ENNReal.ofReal (exp (-energy V (fun _ : Unit => F) (l K) z))) atTop ∂rho V := lintegral_mono low
    _ ≤ liminf (fun K => ∫⁻ z, A.indicator (1 : Phase E → ℝ≥0∞) (run (fun _ : Unit => F) (l K) z) *
        ENNReal.ofReal (exp (-energy V (fun _ : Unit => F) (l K) z)) ∂rho V) atTop :=
        lintegral_liminf_le mK
    _ = rho V A := by simp only [step, liminf_const]

/-- The bound for every time, since `φ_{-S} = R φ_S R` with the flip `R`. -/
theorem open_le (hF : LocallyLipschitz F) (hV : Pot F V) (t : ℝ) {A : Set (Phase E)}
    (hA : IsOpen A) : rho V (flow F t ⁻¹' A) ≤ rho V A := by
  rcases le_total 0 t with h | h
  · exact open_le_pos hF hV h hA
  have cf : Continuous (Sampler.flip : Phase E → Phase E) :=
    (Isometry.of_dist_eq fun z z' => dist_flip z z').continuous
  have hfl : ∀ B : Set (Phase E), IsOpen B → rho V (Sampler.flip ⁻¹' B) = rho V B := fun B hB =>
    flip_rho.measure_preimage hB.measurableSet.nullMeasurableSet
  have e : flow F t ⁻¹' A = Sampler.flip ⁻¹' (flow F (-t) ⁻¹' (Sampler.flip ⁻¹' A)) := by
    ext z
    simp only [mem_preimage]
    rw [← flow_neg hF, neg_neg]
  have oA := hA.preimage cf
  rw [e, hfl _ (oA.preimage (continuous_flow_right hF (-t)))]
  exact (open_le_pos hF hV (by linarith) oA).trans_eq (hfl A hA)

/-- The flow of `F` preserves `e^{-V} dx ⊗ Unif` when `∇V = -(D-1) F`. -/
theorem flow_rho (hF : LocallyLipschitz F) (hV : Pot F V) (t : ℝ) :
    MeasurePreserving (flow F t) (rho V) (rho V) := by
  refine ⟨measurable_flow_right hF t, ?_⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · have := empty_dir (E := E)
    have : IsEmpty (Phase E) := ⟨fun z => IsEmpty.false z.2⟩
    rw [Measure.eq_zero_of_isEmpty (rho V)]; simp
  have lf : IsLocallyFiniteMeasure (rho V) := by
    have : IsLocallyFiniteMeasure ((volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-V x))) :=
      IsLocallyFiniteMeasure.withDensity_ofReal (Real.continuous_exp.comp hV.continuous.neg)
    unfold rho; infer_instance
  have o1 : OuterRegular ((rho V).map (flow F t)) := OuterRegular.map (flowHomeo hF t) (rho V)
  refine OuterRegular.ext_isOpen fun A hA => ?_
  rw [Measure.map_apply (measurable_flow_right hF t) hA.measurableSet]
  refine le_antisymm (open_le hF hV t hA) ?_
  have h := open_le hF hV (-t) (hA.preimage (continuous_flow_right hF t))
  have e : flow F (-t) ⁻¹' (flow F t ⁻¹' A) = A := by
    ext z; simp only [mem_preimage, flow_flow_neg hF]
  rwa [e] at h

/-- A score of `e^{-L}`: a locally Lipschitz field `s` with `∇L = -s`. -/
structure Score (L : E → ℝ) (s : E → E) : Prop where
  lip : LocallyLipschitz s
  grad : ∀ x, HasGradientAt L (-(s x)) x

omit [MeasurableSpace E] [BorelSpace E] in
/-- The hypothesis of the paper, `log π ∈ C²`, gives a score. -/
theorem Score.of_contDiff {L : E → ℝ} (h : ContDiff ℝ 2 L) : Score L fun x => -(gradient L x) where
  lip := by
    have h1 : ContDiff ℝ 1 fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ L x) :=
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
        (h.fderiv_right (by norm_num))
    exact h1.neg.locallyLipschitz
  grad x := by
    rw [neg_neg]
    exact (h.differentiable (by norm_num) x).hasGradientAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lip_smul (a : ℝ) {s : E → E} (h : LocallyLipschitz s) : LocallyLipschitz fun x => a • s x :=
  (contDiff_const.smul contDiff_id : ContDiff ℝ 1 fun x : E => a • x).locallyLipschitz.comp h

variable {L : E → ℝ} {s : E → E}

omit [MeasurableSpace E] [BorelSpace E] in
theorem Score.pot (h : Score L s) (a : ℝ) : Pot (fun x => a • s x) fun x => a * cod E * L x := by
  intro x
  have h1 := (h.grad x).hasFDerivAt.const_mul (a * cod E)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h1.congr_fderiv ?_
  ext v
  simp only [_root_.smul_apply, InnerProductSpace.toDual_apply_apply, inner_neg_left,
    real_inner_smul_left, smul_eq_mul]
  ring

/-- `thm:invariance`(iii): for every `c̃` the flow with `u' = c̃ P_u s(x)` preserves
`π^{c̃ (D-1)} ⊗ Unif`. -/
theorem flow_score_rho (h : Score L s) (a t : ℝ) :
    MeasurePreserving (flow (fun x => a • s x) t) (rho fun x => a * cod E * L x)
      (rho fun x => a * cod E * L x) :=
  flow_rho (lip_smul a h.lip) (h.pot a) t

/-- `prop:step`(i) and `thm:invariance`(iii) with `c̃ = c = 1/(D-1)`: the flow preserves
`ρ₀ = π ⊗ Unif`. -/
theorem flow_target (h : Score L s) (hD : 2 ≤ Module.finrank ℝ E) (t : ℝ) :
    MeasurePreserving (flow (fun x => (cod E : ℝ)⁻¹ • s x) t) (rho L) (rho L) := by
  have c0 : (cod E : ℝ) ≠ 0 := by
    have : 1 ≤ cod E := by unfold cod; omega
    positivity
  have := flow_score_rho h (cod E : ℝ)⁻¹ t
  simpa only [inv_mul_cancel₀ c0, one_mul] using this

/-- `prop:step`(i) as in the paper, for `π = e^{-L}` with `L ∈ C²`: the flow exists for all times and
preserves `ρ₀`. -/
theorem prop_step {L : E → ℝ} (hL : ContDiff ℝ 2 L) (hD : 2 ≤ Module.finrank ℝ E) :
    (∀ z, flow (fun x => (cod E : ℝ)⁻¹ • -(gradient L x)) 0 z = z ∧
      IsRay (fun x => (cod E : ℝ)⁻¹ • -(gradient L x)) fun t =>
        flow (fun x => (cod E : ℝ)⁻¹ • -(gradient L x)) t z) ∧
    ∀ t, MeasurePreserving (flow (fun x => (cod E : ℝ)⁻¹ • -(gradient L x)) t) (rho L) (rho L) :=
  ⟨flow_spec (lip_smul _ (Score.of_contDiff hL).lip), flow_target (Score.of_contDiff hL) hD⟩

/-! ### The Jacobian of the flow -/

/-- The time-`t` map of the flow has the Jacobian `e^{V(x_t) - V(x_0)}` with respect to `dx du`. -/
theorem flow_jacobian (hF : LocallyLipschitz F) (hV : Pot F V) (t : ℝ) {f : Phase E → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f (flow F t z) * ENNReal.ofReal (exp (V (flow F t z).1 - V z.1)) ∂(volume.prod (unif E)) =
      ∫⁻ z, f z ∂(volume.prod (unif E)) := by
  have mV : Measurable V := hV.continuous.measurable
  have mφ := measurable_flow_right hF t
  have m1 : Measurable fun z : Phase E => f z * ENNReal.ofReal (exp (V z.1)) := by fun_prop
  have m2 : Measurable fun z : Phase E => f (flow F t z) * ENNReal.ofReal (exp (V (flow F t z).1)) :=
    m1.comp mφ
  have h := (flow_rho hF hV t).lintegral_comp m1
  rw [lintegral_rho mV m2, lintegral_rho mV m1] at h
  refine Eq.trans (lintegral_congr fun z => ?_) (h.trans (lintegral_congr fun z => ?_))
  · rw [sub_eq_add_neg, exp_add, ENNReal.ofReal_mul (exp_pos _).le]; ring
  · rw [mul_comm, mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_neg_cancel, exp_zero,
      ENNReal.ofReal_one, mul_one]

/-- `thm:jacobian`(ii): for the time-`t` map of the flow, every Jacobian `J` gives
`W = -log (ρ₀(φ z) J(z) / ρ₀(z)) = 0` almost everywhere. -/
theorem flow_energy_zero (hF : LocallyLipschitz F) (hV : Pot F V) (t : ℝ) {J : Phase E → ℝ}
    (mJ : Measurable J) (J0 : ∀ z, 0 < J z)
    (hJ : ∀ f : Phase E → ℝ≥0∞, Measurable f →
      ∫⁻ z, f (flow F t z) * ENNReal.ofReal (J z) ∂(volume.prod (unif E)) =
        ∫⁻ z, f z ∂(volume.prod (unif E))) :
    ∀ᵐ z ∂(volume.prod (unif E)), -log (exp (-V (flow F t z).1) * J z / exp (-V z.1)) = 0 := by
  have mV : Measurable V := hV.continuous.measurable
  have mφ := measurable_flow_right hF t
  have mI := measurable_flow_right hF (-t)
  have m1 : Measurable fun z => ENNReal.ofReal (J z) := mJ.ennreal_ofReal
  have m2 : Measurable fun z => ENNReal.ofReal (exp (V (flow F t z).1 - V z.1)) := by
    have : Measurable fun z => V (flow F t z).1 := mV.comp (measurable_fst.comp mφ)
    fun_prop
  have e : ((volume : Measure E).prod (unif E)).withDensity (fun z => ENNReal.ofReal (J z)) =
      ((volume : Measure E).prod (unif E)).withDensity
        fun z => ENNReal.ofReal (exp (V (flow F t z).1 - V z.1)) := by
    ext A hA
    rw [withDensity_apply _ hA, withDensity_apply _ hA, ← lintegral_indicator hA, ← lintegral_indicator hA]
    have mg : Measurable fun z => A.indicator (1 : Phase E → ℝ≥0∞) (flow F (-t) z) :=
      (measurable_one.indicator hA).comp mI
    have h := (hJ _ mg).trans (flow_jacobian hF hV t mg).symm
    simp only [flow_neg_flow hF] at h
    refine Eq.trans (lintegral_congr fun z => ?_) (h.trans (lintegral_congr fun z => ?_)) <;>
      by_cases hz : z ∈ A <;> simp [hz]
  have h := (withDensity_eq_iff_of_sigmaFinite m1.aemeasurable m2.aemeasurable).mp e
  filter_upwards [h] with z hz
  have : J z = exp (V (flow F t z).1 - V z.1) :=
    (ENNReal.ofReal_eq_ofReal_iff (J0 z).le (exp_pos _).le).mp hz
  rw [this, ← exp_add, ← exp_sub, log_exp]
  ring

end RTS.FlowInvariance
