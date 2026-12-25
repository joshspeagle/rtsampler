import RTS.Dynamics.Flow.FlowStatements

/-!
# The energy error of a general bijection (paper: `thm:jacobian`(iii))

`Ψ` is any measurable map of the phase space with a positive Jacobian `J`, and
`W = -log (ρ₀(Ψ z) J(z) / ρ₀(z))`. The mean `E W ∈ [0, ∞]` is stated through the positive and the
negative part of `W`. If the flip `R` reverses `Ψ`, then `J(RΨz) J(z) = 1` almost everywhere, which
gives the symmetry of `W` and the mean acceptance.
-/

open MeasureTheory Measure Real Set Filter
open scoped ENNReal

namespace RTS.FlowWork

open RTS.Sampler RTS.FlowPaper

section mean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℝ}

theorem pointwise (w : ℝ) : 1 + ENNReal.ofReal (-w) ≤ ENNReal.ofReal (exp (-w)) + ENNReal.ofReal w ∧
    (ENNReal.ofReal (exp (-w)) + ENNReal.ofReal w ≤ 1 + ENNReal.ofReal (-w) → w = 0) := by
  have e1 : 1 + ENNReal.ofReal (-w) = ENNReal.ofReal (1 + max (-w) 0) := by
    rw [ENNReal.ofReal_add zero_le_one (le_max_right _ _), ENNReal.ofReal_one, ENNReal.ofReal_max]
    simp
  have e2 : ENNReal.ofReal (exp (-w)) + ENNReal.ofReal w = ENNReal.ofReal (exp (-w) + max w 0) := by
    rw [ENNReal.ofReal_add (exp_pos _).le (le_max_right _ _), ENNReal.ofReal_max]
    simp
  have e3 : max w 0 - max (-w) 0 = w := by
    rcases le_total w 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  rw [e1, e2]
  constructor
  · exact ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (-w)])
  · intro h
    have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
    by_contra hne
    linarith [add_one_lt_exp (neg_ne_zero.mpr hne)]

/-- If `E e^{-W} = 1`, the negative part of `W` has mean at most `1`, and `E W ≥ 0` in `[0, ∞]`, with
equality only for `W = 0` almost everywhere. -/
theorem mean_nonneg [IsProbabilityMeasure P] (hm : Measurable W)
    (h1 : ∫⁻ z, ENNReal.ofReal (exp (-W z)) ∂P = 1) :
    ∫⁻ z, ENNReal.ofReal (-W z) ∂P ≤ 1 ∧
      ∫⁻ z, ENNReal.ofReal (-W z) ∂P ≤ ∫⁻ z, ENNReal.ofReal (W z) ∂P ∧
      (∫⁻ z, ENNReal.ofReal (-W z) ∂P = ∫⁻ z, ENNReal.ofReal (W z) ∂P ↔ W =ᵐ[P] 0) := by
  have mn : Measurable fun z => ENNReal.ofReal (-W z) := hm.neg.ennreal_ofReal
  have mp : Measurable fun z => ENNReal.ofReal (W z) := hm.ennreal_ofReal
  have me : Measurable fun z => ENNReal.ofReal (exp (-W z)) := hm.neg.exp.ennreal_ofReal
  have b : ∫⁻ z, ENNReal.ofReal (-W z) ∂P ≤ 1 := by
    rw [← h1]
    exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (-W z)])
  have eA : ∫⁻ z, (1 + ENNReal.ofReal (-W z)) ∂P = 1 + ∫⁻ z, ENNReal.ofReal (-W z) ∂P := by
    rw [lintegral_add_left measurable_const]; simp
  have eB : ∫⁻ z, (ENNReal.ofReal (exp (-W z)) + ENNReal.ofReal (W z)) ∂P =
      1 + ∫⁻ z, ENNReal.ofReal (W z) ∂P := by
    rw [lintegral_add_left me, h1]
  refine ⟨b, ?_, fun h => ?_, fun h => ?_⟩
  · have := lintegral_mono (μ := P) fun z => (pointwise (W z)).1
    rw [eA, eB] at this
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp this
  · have hf : ∫⁻ z, (1 + ENNReal.ofReal (-W z)) ∂P ≠ ⊤ := by
      rw [eA]; exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ne_top_of_le_ne_top ENNReal.one_ne_top b⟩
    have := ae_eq_of_ae_le_of_lintegral_le (.of_forall fun z => (pointwise (W z)).1) hf
      (me.add mp).aemeasurable (by rw [eA, eB, h])
    filter_upwards [this] with z hz
    exact (pointwise (W z)).2 hz.ge
  · refine lintegral_congr_ae ?_
    filter_upwards [h] with z hz
    simp only [Pi.zero_apply] at hz
    rw [hz, neg_zero]

end mean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {L : E → ℝ} {Ψ : Phase E → Phase E} {J W : Phase E → ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem exp_neg_W (J0 : ∀ z, 0 < J z) (hW : ∀ z, W z = -log (exp (-L (Ψ z).1) * J z / exp (-L z.1)))
    (z : Phase E) : exp (-L z.1) * exp (-W z) = exp (-L (Ψ z).1) * J z := by
  have := J0 z
  rw [hW, neg_neg, exp_log (by positivity)]
  field_simp

/-- The change of variables under `ρ₀`. -/
theorem change (mL : Measurable L) (mΨ : Measurable Ψ) (hJ : IsJac Ψ J)
    (hW : ∀ z, W z = -log (exp (-L (Ψ z).1) * J z / exp (-L z.1))) (mW : Measurable W)
    {f : Phase E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (Ψ z) * ENNReal.ofReal (exp (-W z)) ∂rho L = ∫⁻ z, f z ∂rho L := by
  have m0 : Measurable fun z : Phase E => ENNReal.ofReal (exp (-L z.1)) :=
    (mL.comp measurable_fst).neg.exp.ennreal_ofReal
  have m1 : Measurable fun z => f (Ψ z) * ENNReal.ofReal (exp (-W z)) :=
    (hf.comp mΨ).mul mW.neg.exp.ennreal_ofReal
  have m2 : Measurable fun z => ENNReal.ofReal (exp (-L z.1)) * f z := m0.mul hf
  rw [lintegral_rho mL m1, lintegral_rho mL hf, ← hJ.2.2 _ m2]
  refine lintegral_congr fun z => ?_
  calc ENNReal.ofReal (exp (-L z.1)) * (f (Ψ z) * ENNReal.ofReal (exp (-W z)))
      = f (Ψ z) * (ENNReal.ofReal (exp (-L z.1)) * ENNReal.ofReal (exp (-W z))) := by ring
    _ = f (Ψ z) * (ENNReal.ofReal (exp (-L (Ψ z).1)) * ENNReal.ofReal (J z)) := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, exp_neg_W hJ.2.1 hW, ENNReal.ofReal_mul (exp_pos _).le]
    _ = _ := by ring

theorem measurable_W (mL : Measurable L) (mΨ : Measurable Ψ) (mJ : Measurable J)
    (hW : ∀ z, W z = -log (exp (-L (Ψ z).1) * J z / exp (-L z.1))) : Measurable W := by
  have m1 : Measurable fun z => L (Ψ z).1 := mL.comp (measurable_fst.comp mΨ)
  have m2 : Measurable fun z : Phase E => L z.1 := mL.comp measurable_fst
  rw [funext hW]
  fun_prop

/-- The flip preserves the reference measure `dx du`. -/
theorem flip_ref : MeasurePreserving (Sampler.flip : Phase E → Phase E) (volume.prod (unif E))
    (volume.prod (unif E)) := (MeasurePreserving.id _).prod unif_neg

/-- If the flip reverses `Ψ`, its Jacobian satisfies `J(RΨz) J(z) = 1` almost everywhere. -/
theorem jac_inv (mΨ : Measurable Ψ) (hJ : IsJac Ψ J)
    (hR : ∀ z, Sampler.flip (Ψ (Sampler.flip (Ψ z))) = z) :
    ∀ᵐ z ∂((volume : Measure E).prod (unif E)), J (Sampler.flip (Ψ z)) * J z = 1 := by
  have mR : Measurable (Sampler.flip : Phase E → Phase E) := measurable_flip
  have mF : Measurable fun z => Sampler.flip (Ψ z) := mR.comp mΨ
  have hF : ∀ f : Phase E → ℝ≥0∞, Measurable f →
      ∫⁻ z, f (Sampler.flip (Ψ z)) * ENNReal.ofReal (J z) ∂(volume.prod (unif E)) =
        ∫⁻ z, f z ∂(volume.prod (unif E)) := fun f hf => by
    rw [hJ.2.2 (fun z => f (Sampler.flip z)) (hf.comp mR)]
    exact flip_ref.lintegral_comp hf
  have m1 : Measurable fun z => ENNReal.ofReal (J (Sampler.flip (Ψ z)) * J z) :=
    ((hJ.1.comp mF).mul hJ.1).ennreal_ofReal
  have key := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := (volume : Measure E).prod (unif E))
    m1 (measurable_const (a := (1 : ℝ≥0∞))) fun A hA _ => by
      rw [← lintegral_indicator hA, ← lintegral_indicator hA]
      have mA : Measurable (A.indicator (1 : Phase E → ℝ≥0∞)) := measurable_one.indicator hA
      have a := hF (fun z => A.indicator (1 : Phase E → ℝ≥0∞) (Sampler.flip (Ψ z)) * ENNReal.ofReal (J z))
        ((mA.comp mF).mul hJ.1.ennreal_ofReal)
      simp only [hR] at a
      refine Eq.trans (lintegral_congr fun z => ?_) (a.trans ((hF _ mA).trans (lintegral_congr fun z => ?_)))
      · by_cases hz : z ∈ A <;> simp [hz, ENNReal.ofReal_mul (hJ.2.1 _).le]
      · by_cases hz : z ∈ A <;> simp [hz]
  filter_upwards [key] with z hz
  exact ENNReal.ofReal_eq_one.mp hz

/-- `thm:jacobian`(iii). `Ψ` is measurable with a positive Jacobian `J`, and `W` is its energy error for
`ρ₀ = e^{-L} ⊗ Unif`. Then `E e^{-W} = 1`, the negative part of `W` is integrable, and `E W ≥ 0` in
`[0, ∞]` with equality only for `W = 0` almost everywhere. If `RΨR = Ψ⁻¹`, then
`E f(W) = E [f(-W) e^{-W}]` for measurable `f ≥ 0`, and the mean acceptance is
`2 P(W < 0) + P(W = 0)`. -/
theorem jacobian_iii (mL : Measurable L) [IsProbabilityMeasure (rho L)] (mΨ : Measurable Ψ)
    (hJ : IsJac Ψ J) (hW : ∀ z, W z = -log (exp (-L (Ψ z).1) * J z / exp (-L z.1))) :
    (∫⁻ z, ENNReal.ofReal (exp (-W z)) ∂rho L = 1 ∧
      ∫⁻ z, ENNReal.ofReal (-W z) ∂rho L ≤ 1 ∧
      ∫⁻ z, ENNReal.ofReal (-W z) ∂rho L ≤ ∫⁻ z, ENNReal.ofReal (W z) ∂rho L ∧
      (∫⁻ z, ENNReal.ofReal (-W z) ∂rho L = ∫⁻ z, ENNReal.ofReal (W z) ∂rho L ↔ W =ᵐ[rho L] 0)) ∧
    ((∀ z, Sampler.flip (Ψ (Sampler.flip (Ψ z))) = z) →
      (∀ f : ℝ → ℝ≥0∞, Measurable f →
        ∫⁻ z, f (W z) ∂rho L = ∫⁻ z, f (-W z) * ENNReal.ofReal (exp (-W z)) ∂rho L) ∧
      ∫⁻ z, ENNReal.ofReal (min 1 (exp (-W z))) ∂rho L =
        2 * rho L {z | W z < 0} + rho L {z | W z = 0}) := by
  have mW := measurable_W mL mΨ hJ.1 hW
  have one : ∫⁻ z, ENNReal.ofReal (exp (-W z)) ∂rho L = 1 := by
    simpa using change mL mΨ hJ hW mW (measurable_const (a := (1 : ℝ≥0∞)))
  refine ⟨⟨one, mean_nonneg mW one⟩, fun hR => ?_⟩
  have odd : ∀ᵐ z ∂rho L, W (Sampler.flip (Ψ z)) = -W z := by
    have ac : rho L ≪ (volume : Measure E).prod (unif E) :=
      (withDensity_absolutelyContinuous _ _).prod Measure.AbsolutelyContinuous.rfl
    filter_upwards [ac.ae_le (jac_inv mΨ hJ hR)] with z hz
    have h1 : (Ψ (Sampler.flip (Ψ z))).1 = z.1 := by
      change (Sampler.flip (Ψ (Sampler.flip (Ψ z)))).1 = z.1
      rw [hR z]
    have h2 := hJ.2.1 z
    have h3 : J (Sampler.flip (Ψ z)) = (J z)⁻¹ := eq_inv_of_mul_eq_one_left hz
    rw [hW, hW z, h1, h3, neg_neg, ← log_inv]
    congr 1
    simp only [Sampler.flip]
    field_simp
  have crooks : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ z, f (W z) ∂rho L = ∫⁻ z, f (-W z) * ENNReal.ofReal (exp (-W z)) ∂rho L := fun f hf => by
    have a := change mL mΨ hJ hW mW ((hf.comp mW).comp measurable_flip)
    have b := (flip_rho (E := E) (L := L)).lintegral_comp (hf.comp mW)
    refine (a.trans b).symm.trans (lintegral_congr_ae ?_)
    filter_upwards [odd] with z hz
    simp only [Function.comp_apply, hz]
  refine ⟨crooks, ?_⟩
  have m1 : MeasurableSet {z | W z < 0} := mW measurableSet_Iio
  have m2 : MeasurableSet {z | W z = 0} := mW (measurableSet_singleton 0)
  have hneg : rho L {z | W z < 0} =
      ∫⁻ z, (if 0 < W z then ENNReal.ofReal (exp (-W z)) else 0) ∂rho L := by
    have := crooks (Set.indicator (Set.Iio 0) 1) (measurable_one.indicator measurableSet_Iio)
    rw [← lintegral_indicator_one m1]
    refine (lintegral_congr fun z => ?_).trans (this.trans (lintegral_congr fun z => ?_))
    · simp [Set.indicator]
    · by_cases hz : 0 < W z <;> simp [Set.indicator, hz]
  have split : ∀ z, ENNReal.ofReal (min 1 (exp (-W z))) =
      (Set.indicator {z | W z < 0} 1 z + Set.indicator {z | W z = 0} 1 z) +
        (if 0 < W z then ENNReal.ofReal (exp (-W z)) else 0) := by
    intro z
    rcases lt_trichotomy (W z) 0 with hz | hz | hz
    · have : 1 ≤ exp (-W z) := one_le_exp (by linarith)
      simp [Set.indicator, hz, hz.ne, not_lt.mpr hz.le, this]
    · simp [Set.indicator, hz]
    · have : exp (-W z) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      simp [Set.indicator, hz.ne', not_lt.mpr hz.le, hz, min_eq_right this]
  have i1 : Measurable fun z => Set.indicator {z | W z < 0} (1 : Phase E → ℝ≥0∞) z :=
    measurable_one.indicator m1
  have i12 : Measurable fun z => Set.indicator {z | W z < 0} (1 : Phase E → ℝ≥0∞) z +
      Set.indicator {z | W z = 0} (1 : Phase E → ℝ≥0∞) z := i1.add (measurable_one.indicator m2)
  simp_rw [split]
  rw [lintegral_add_left i12, lintegral_add_left i1, lintegral_indicator_one m1,
    lintegral_indicator_one m2, ← hneg]
  ring

end RTS.FlowWork
