import RTS.Bias.Shadow.ModifiedDensity
import RTS.Bias.BiasRemarks.FlowRemarks

/-!
# Invariance and the one-step defect (paper: Section 3.1)

`ShadowMain.defect_push` is the push-forward `ρ ↦ ρ (e^{𝔡} ∘ Ψ⁻¹)`. `invariant_iff_ae` and `invariant_iff` add that a positive density `ρ` is invariant
under a pass `Ψ` of drifts and kicks if and only if its defect vanishes, almost everywhere for measurable data and at every point for continuous data.
-/

open MeasureTheory Measure Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.TextCleanDefect

open RTS.Sampler RTS.FlowMap RTS.FlowSteps RTS.ShadowMain RTS.ShadowDensity RTS.AvgKick

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inverse of a pass: flip, run the pass backwards, flip. -/
theorem left_inverse (F : E → E) (l : List Sub) (z : Phase E) :
    Sampler.flip (st F l.reverse (Sampler.flip (st F l z))) = z := by
  have := run_reverse (g := fun _ : Unit => F) (l.map fun m => (m, ())) z
  rw [← List.map_reverse] at this
  change Sampler.flip (run (fun _ : Unit => F) (l.reverse.map fun m => (m, ()))
    (Sampler.flip (run (fun _ : Unit => F) (l.map fun m => (m, ())) z))) = z
  rw [this, Sampler.flip_flip]

section continuity
variable [FiniteDimensional ℝ E] {F : E → E}

theorem continuous_ZK {Y : Type*} [TopologicalSpace Y] {w : Y → E} {u : Y → Dir E} (hw : Continuous w) (hu : Continuous u) :
    Continuous fun y => ZK (w y) (u y) := by
  have h : Continuous fun p : E × E => Zt p.1 p.2 := (contDiff_Zt (E := E) (n := 0)).continuous
  have h2 : Continuous fun y => ((w y, (u y : E)) : E × E) := hw.prodMk (continuous_subtype_val.comp hu)
  exact (h.comp h2).congr fun y => Zt_dir (w y) (u y)

theorem continuous_act (cF : Continuous F) (m : Sub) : Continuous (act (fun _ : Unit => F) (m, ())) := by
  cases m with
  | drift a =>
    change Continuous fun z : Phase E => (z.1 + a • (z.2 : E), z.2)
    fun_prop
  | kick a =>
    change Continuous fun z : Phase E => (z.1, KK (a • F z.1) z.2)
    exact continuous_fst.prodMk (continuous_KK (continuous_const.smul (cF.comp continuous_fst)) continuous_snd)

theorem continuous_lz (cF : Continuous F) (m : Sub) : Continuous (lz (fun _ : Unit => F) (m, ())) := by
  cases m with
  | drift a => exact continuous_const
  | kick a =>
    change Continuous fun z : Phase E => log (ZK (a • F z.1) z.2)
    exact (continuous_ZK (continuous_const.smul (cF.comp continuous_fst)) continuous_snd).log fun z => (ZK_pos _ _).ne'

theorem continuous_pass (cF : Continuous F) (l : List Sub) : Continuous (st F l) ∧ Continuous (lt F l) := by
  induction l with
  | nil => exact ⟨continuous_id, continuous_const⟩
  | cons m l ih =>
    have h := continuous_act cF m
    refine ⟨(ih.1.comp h).congr fun z => (st_cons F m l z).symm, ?_⟩
    exact ((continuous_lz cF m).add (ih.2.comp h)).congr fun z => (lt_cons F m l z).symm

end continuity

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {F : E → E} {ρ : Phase E → ℝ}

/-- The measure with the density `ρ` with respect to `dx du`. -/
noncomputable def dm (ρ : Phase E → ℝ) : Measure (Phase E) :=
  ((volume : Measure E).prod (unif E)).withDensity fun z => ENNReal.ofReal (ρ z)

theorem measurable_st (hF : Measurable F) (l : List Sub) : Measurable (st F l) :=
  (measurable_run' (B := Unit) (g := fun _ => F) (hF.comp measurable_fst) _).1

theorem lintegral_dm (hρ : Measurable ρ) {f : Phase E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂dm ρ = ∫⁻ z, f z * ENNReal.ofReal (ρ z) ∂((volume : Measure E).prod (unif E)) := by
  rw [dm, lintegral_withDensity_eq_lintegral_mul _ hρ.ennreal_ofReal hf]
  refine lintegral_congr fun z => ?_
  simp [mul_comm]

/-- Section 3.1: a positive density is invariant under a pass if and only if its defect vanishes almost everywhere. -/
theorem invariant_iff_ae (hF : Measurable F) (l : List Sub) (h0 : ∀ z, 0 < ρ z) (hρ : Measurable ρ) (hd : Measurable (defect ρ F l)) :
    MeasurePreserving (st F l) (dm ρ) (dm ρ) ↔ ∀ᵐ z ∂((volume : Measure E).prod (unif E)), defect ρ F l z = 0 := by
  have mst := measurable_st hF l
  constructor
  · intro hp
    have mi : Measurable fun z : Phase E => Sampler.flip (st F l.reverse (Sampler.flip z)) :=
      measurable_flip.comp ((measurable_st hF l.reverse).comp measurable_flip)
    have key : (fun z => ENNReal.ofReal (exp (-defect ρ F l z) * ρ z)) =ᵐ[(volume : Measure E).prod (unif E)]
        fun z => ENNReal.ofReal (ρ z) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hd.neg.exp.mul hρ).ennreal_ofReal hρ.ennreal_ofReal fun B hB _ => ?_
      set A : Set (Phase E) := (fun z => Sampler.flip (st F l.reverse (Sampler.flip z))) ⁻¹' B with hA
      have mA : MeasurableSet A := mi hB
      have hi : ∀ z, A.indicator (1 : Phase E → ℝ≥0∞) (st F l z) = B.indicator 1 z := fun z => by
        have e : st F l z ∈ A ↔ z ∈ B := by rw [hA, mem_preimage, left_inverse]
        by_cases hz : z ∈ B
        · rw [indicator_of_mem hz, indicator_of_mem (e.mpr hz)]; rfl
        · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz (e.mp h)]
      have mI : Measurable (A.indicator (1 : Phase E → ℝ≥0∞)) := measurable_one.indicator mA
      have e1 := defect_push hF l h0 hρ mI
      have e2 := hp.lintegral_comp mI
      rw [lintegral_dm hρ mI, lintegral_dm hρ (f := fun z => A.indicator (1 : Phase E → ℝ≥0∞) (st F l z)) (mI.comp mst)] at e2
      simp only [hi] at e1 e2
      have fin : ∀ f : Phase E → ℝ≥0∞, ∫⁻ z in B, f z ∂((volume : Measure E).prod (unif E)) =
          ∫⁻ z, B.indicator 1 z * f z ∂((volume : Measure E).prod (unif E)) := fun f => by
        rw [← lintegral_indicator hB]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ B <;> simp [hz]
      rw [fin, fin, e1, e2]
    filter_upwards [key] with z hz
    have h1 := (ENNReal.ofReal_eq_ofReal_iff (mul_pos (exp_pos _) (h0 z)).le (h0 z).le).mp hz
    have h2 : exp (-defect ρ F l z) = 1 := by
      have := (h0 z).ne'
      field_simp at h1; linarith
    rw [exp_eq_one_iff] at h2; linarith
  · intro h
    refine ⟨mst, ?_⟩
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf mst, lintegral_dm hρ hf, lintegral_dm hρ (f := fun z => f (st F l z)) (hf.comp mst),
      ← defect_push hF l h0 hρ hf]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with z hz
    simp [hz]

/-- Section 3.1: for a continuous positive density and a continuous field, `ρ` is invariant under the step if and only if `𝔡[ρ] ≡ 0`. -/
theorem invariant_iff (cF : Continuous F) (l : List Sub) (h0 : ∀ z, 0 < ρ z) (cρ : Continuous ρ) :
    MeasurePreserving (st F l) (dm ρ) (dm ρ) ↔ ∀ z, defect ρ F l z = 0 := by
  obtain ⟨c1, c2⟩ := continuous_pass cF l
  have cj : Continuous (jac F l) := ((continuous_const.mul c2).neg).rexp
  have cd : Continuous (defect ρ F l) := by
    refine (Continuous.log (((cρ.comp c1).mul cj).div cρ fun z => (h0 z).ne') fun z => ?_).neg
    exact (div_pos (mul_pos (h0 _) (exp_pos _)) (h0 z)).ne'
  rw [invariant_iff_ae cF.measurable l h0 cρ.measurable cd.measurable]
  have := TextCleanFlow.openPos_unif (E := E)
  constructor
  · intro h
    exact fun z => congrFun ((cd.ae_eq_iff_eq _ continuous_const).mp h) z
  · intro h; exact .of_forall h

end RTS.TextCleanDefect
