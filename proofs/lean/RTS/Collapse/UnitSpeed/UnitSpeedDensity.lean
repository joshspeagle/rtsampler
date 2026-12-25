import RTS.Collapse.UnitSpeed.UnitSpeedLinearPart
import RTS.Concentration.Coordinates.AffineMeanSquareChains
import RTS.Dynamics.GaussianPlane.RadialFrequency

/-!
# Stationary laws of the unit-speed step have a density and second moments (finite step, `thm:unit-speed`)

Here the noise covariance does not depend on the midpoint. Every stationary law is absolutely continuous, whatever the rank of the
noise, and `|x|²` satisfies a drift condition.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.SphereDirectionalAC

open Sampler ProductStart GaussOp MidpointLaw CoordPath SphereDirectionalStep SphereDirectionalLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Assumptions for a constant noise covariance `R²`, with `Z = h² R²` at most `ζ`. -/
structure Con (h c s ζ : ℝ) (Z P R : E →L[ℝ] E) : Prop where
  h0 : 0 < h
  h2 : h < 2
  c0 : 0 ≤ c
  s0 : 0 < s
  cs : c ^ 2 + s ^ 2 = 1
  D : Damp Z P
  symR : ∀ a b, ⟪R a, b⟫ = ⟪a, R b⟫
  sqR : ∀ a, h ^ 2 • R (R a) = Z a
  z0 : 0 ≤ ζ
  z : ∀ x, ‖Z x‖ ≤ ζ * ‖x‖

variable {h c s ζ : ℝ} {Z P R : E →L[ℝ] E}

theorem Con.par (A : Con h c s ζ Z P R) : Par h c s (fun _ => Z) (fun _ => P) (fun _ => R) :=
  ⟨A.h0, A.h2, A.c0, A.s0, A.cs, fun _ => A.D, fun _ => A.symR, fun _ => A.sqR, by fun_prop, by fun_prop⟩

/-- The chain with constant noise covariance. -/
noncomputable abbrev Pc (h c s : ℝ) (P R : E →L[ℝ] E) (e : Dir E) : (E × E) × (E × E) → E × E :=
    Ph h c s (fun _ => P) (fun _ => R) e

theorem kstep_fst (h : ℝ) (P R : E →L[ℝ] E) (z : E × E) (g : E) : (kstep h (fun _ => P) (fun _ => R) z g).1 =
    (z.1 - (h ^ 2 / 2) • P z.1) + ((h * (1 - h ^ 2 / 4)) • P z.2 + (h ^ 2 / 2) • P (R g)) := by
  simp only [kstep, next, map_add, map_neg, map_smul]
  module

theorem kstep_snd (h : ℝ) (P R : E →L[ℝ] E) (z : E × E) (g : E) : (kstep h (fun _ => P) (fun _ => R) z g).2 =
    -(h • P z.1) + ((2 * (1 - h ^ 2 / 4)) • P z.2 - z.2) + h • P (R g) := by
  simp only [kstep, next, map_add, map_neg, map_smul]
  module

/-- The preimage of a null set under an affine map with linear part `t P` is a null set. -/
theorem null_affine (D : Damp Z P) {t : ℝ} (t0 : t ≠ 0) (a : E) {B : Set E} (hB : (volume : Measure E) B = 0) :
    (volume : Measure E) {ξ | a + t • P ξ ∈ B} = 0 := by
  let f : E →L[ℝ] E := t⁻¹ • (ContinuousLinearMap.id ℝ E + (1 / 4 : ℝ) • Z)
  have sub : {ξ | a + t • P ξ ∈ B} ⊆ f '' ((fun x => x + a) ⁻¹' B) := fun ξ hξ => by
    refine ⟨t • P ξ, by simpa [add_comm] using hξ, ?_⟩
    change t⁻¹ • (t • P ξ + (1 / 4 : ℝ) • Z (t • P ξ)) = ξ
    rw [map_smul, smul_comm (1 / 4 : ℝ) t, ← smul_add, D.inv', smul_smul, inv_mul_cancel₀ t0, one_smul]
  refine measure_mono_null sub ?_
  rw [addHaar_image_continuousLinearMap, measure_preimage_add_right, hB, mul_zero]

theorem null_scale {t : ℝ} (t0 : t ≠ 0) (a : E) {B : Set E} (hB : (volume : Measure E) B = 0) :
    (volume : Measure E) {ξ | a + t • ξ ∈ B} = 0 :=
  null_affine (Z := 0) (P := ContinuousLinearMap.id ℝ E) ⟨by simp, by simp, by simp⟩ t0 a hB

theorem vol_ac : (volume : Measure E) ≪ stdGaussian E := by
  rw [← GaussianStart.withDensity_L0]
  exact withDensity_absolutelyContinuous' (GaussianStart.measurable_L0.neg.exp.ennreal_ofReal.aemeasurable)
    (.of_forall fun x => by simpa using exp_pos _)

theorem refr_split (h c s : ℝ) (e : Dir E) (v ξ : E) : refr h c s e v ξ = refr h c s e v 0 + (ta h * s) • ξ := by
  unfold refr; module

/-- For fixed score noise the new position avoids a given null set almost surely. -/
theorem fst_avoid (A : Con h c s ζ Z P R) (e : Dir E) {B : Set E} (hB : (volume : Measure E) B = 0) (z : E × E) (g : E) :
    ∀ᵐ ξ ∂stdGaussian E, (kstep h (fun _ => P) (fun _ => R) (z.1, refr h c s e z.2 ξ) g).1 ∉ B := by
  obtain ⟨t0, -, m0⟩ := ta_facts A.h0 A.h2
  obtain ⟨a, ha⟩ : ∃ a, a = (z.1 - (h ^ 2 / 2) • P z.1) + ((h * (1 - h ^ 2 / 4)) • P (refr h c s e z.2 0) +
      (h ^ 2 / 2) • P (R g)) :=
    ⟨_, rfl⟩
  have t1 : h * (1 - h ^ 2 / 4) * (ta h * s) ≠ 0 := by have := A.h0; have := A.s0; positivity
  have n := RadialFreq.absCont (null_affine A.D t1 a hB)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp n] with ξ hξ hm
  refine hξ ?_
  rw [kstep_fst] at hm
  simp only at hm
  rw [refr_split, map_add, map_smul] at hm
  have e1 : a + (h * (1 - h ^ 2 / 4) * (ta h * s)) • P ξ = (z.1 - (h ^ 2 / 2) • P z.1) +
      ((h * (1 - h ^ 2 / 4)) • (P (refr h c s e z.2 0) + (ta h * s) • P ξ) + (h ^ 2 / 2) • P (R g)) := by rw [ha]; module
  change a + (h * (1 - h ^ 2 / 4) * (ta h * s)) • P ξ ∈ B
  rw [e1]; exact hm

/-- The position of a stationary law has a density. -/
theorem fst_null (A : Con h c s ζ Z P R) (e : Dir E) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (Pc h c s P R e) (NN E) μ) {B : Set E} (mB : MeasurableSet B) (hB : (volume : Measure E) B = 0) :
    μ {z | z.1 ∈ B} = 0 := by
  have mS : MeasurableSet {z : E × E | z.1 ∈ B} := measurable_fst mB
  obtain ⟨F, hF⟩ : ∃ F : E × E → ℝ≥0∞, F = {z : E × E | z.1 ∈ B}.indicator 1 := ⟨_, rfl⟩
  have mF : Measurable F := by rw [hF]; exact measurable_one.indicator mS
  have F0 : ∀ z : E × E, z.1 ∉ B → F z = 0 := fun z hz => by
    rw [hF]; exact Set.indicator_of_notMem (s := {z : E × E | z.1 ∈ B}) hz (1 : E × E → ℝ≥0∞)
  have h1 := st.lint (Ph_meas A.par e) mF
  have zero : ∀ z, Op (Pc h c s P R e) (NN E) F z = 0 := fun z => by
    have mk : Measurable fun p : E × E => F (kstep h (fun _ => P) (fun _ => R) (z.1, refr h c s e z.2 p.1) p.2) := by
      refine mF.comp ((kstep_meas A.par).comp ((measurable_const.prodMk ?_).prodMk measurable_snd))
      exact (refr_meas h c s e).comp (measurable_const.prodMk measurable_fst)
    rw [Op_two A.par e mF, lintegral_lintegral_swap mk.aemeasurable]
    refine (lintegral_congr fun g => ?_).trans lintegral_zero
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [fst_avoid A e hB z g] with ξ hξ
    exact F0 _ hξ
  rw [lintegral_congr zero, lintegral_zero, hF, lintegral_indicator_one mS] at h1
  exact h1

/-- **Every stationary law has a density**, whatever the rank of the noise. -/
theorem ac (A : Con h c s ζ Z P R) (e : Dir E) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (Pc h c s P R e) (NN E) μ) : μ ≪ Pi0 E h := by
  obtain ⟨t0, -, m0⟩ := ta_facts A.h0 A.h2
  refine AbsolutelyContinuous.mk fun B mB hB => ?_
  have mF : Measurable (B.indicator (1 : E × E → ℝ≥0∞)) := measurable_one.indicator mB
  let g : E × E → ℝ≥0∞ := fun z => ∫⁻ g, B.indicator (1 : E × E → ℝ≥0∞) (kstep h (fun _ => P) (fun _ => R) z g) ∂stdGaussian E
  have mg : Measurable g := (mF.comp (kstep_meas A.par)).lintegral_prod_right'
  have g0 : ∫⁻ z, g z ∂Pi0 E h = 0 := by
    have := kstep_inv A.par mF
    rw [lintegral_indicator_one mB, hB] at this
    exact this
  let C : Set (E × E) := {z | g z ≠ 0}
  have mC : MeasurableSet C := (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage mg
  have hC : Pi0 E h C = 0 := by
    have := (lintegral_eq_zero_iff mg).mp g0
    exact this
  rw [Pi0, Measure.measure_prod_null mC] at hC
  let N0 : Set E := {x | ((stdGaussian E).map fun x => ta h • x) (Prod.mk x ⁻¹' C) ≠ 0}
  have mN : MeasurableSet N0 := (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage (measurable_measure_prodMk_left mC)
  have hN : (volume : Measure E) N0 = 0 := vol_ac hC
  have n1 := fst_null A e st mN hN
  have h1 := st.lint (Ph_meas A.par e) mF
  rw [lintegral_indicator_one mB] at h1
  rw [h1, lintegral_eq_zero_iff (measurable_Op (Ph_meas A.par e) mF)]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp n1] with z hz
  have hz' : ((stdGaussian E).map fun x => ta h • x) (Prod.mk z.1 ⁻¹' C) = 0 := by
    by_contra hne; exact hz hne
  have mr : Measurable fun ξ : E => refr h c s e z.2 ξ := (refr_meas h c s e).comp measurable_prodMk_left
  rw [Op_two A.par e mF]
  change ∫⁻ ξ, g (z.1, refr h c s e z.2 ξ) ∂stdGaussian E = 0
  have mgr : Measurable fun ξ : E => g (z.1, refr h c s e z.2 ξ) := mg.comp (measurable_const.prodMk mr)
  rw [lintegral_eq_zero_iff mgr]
  rw [Measure.map_apply (by fun_prop) (mC.preimage measurable_prodMk_left)] at hz'
  have n2 := RadialFreq.absCont (null_scale A.s0.ne' (c • (rd E • (dir e z.2 : E))) (vol_ac hz'))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp n2] with ξ hξ
  by_contra hne
  exact hξ hne

/-! ### Second moments -/

theorem damp_one (D : Damp Z P) (x : E) : ‖P x‖ ^ 2 ≤ ⟪P x, x⟫ ∧ ‖P x‖ ≤ ‖x‖ := by
  have h1 := D.inv' x
  have h2 := D.pos (P x)
  have h3 : ‖P x‖ ^ 2 ≤ ⟪P x, x⟫ := by
    nth_rewrite 3 [← h1]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]; linarith
  refine ⟨h3, ?_⟩
  rcases (norm_nonneg (P x)).eq_or_lt with z | z
  · rw [← z]; exact norm_nonneg x
  · have := h3.trans (real_inner_le_norm (P x) x)
    nlinarith

/-- The part of the new position that depends on the old one contracts. -/
theorem pos_contr (A : Con h c s ζ Z P R) (x : E) :
    ‖x - (h ^ 2 / 2) • P x‖ ^ 2 ≤ (1 - h ^ 2 * (1 - h ^ 2 / 4) / (1 + ζ / 4) ^ 2) * ‖x‖ ^ 2 := by
  obtain ⟨-, -, m0⟩ := ta_facts A.h0 A.h2
  have h1 := (damp_one A.D x).1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (le_damp A.D A.z x) 2
  have z1 : 0 < 1 + ζ / 4 := by have := A.z0; positivity
  rw [mul_pow] at h2
  have h3 : ‖x‖ ^ 2 / (1 + ζ / 4) ^ 2 ≤ ‖P x‖ ^ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by have := A.h0; positivity : 0 ≤ h ^ 2 * (1 - h ^ 2 / 4))
  have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs, real_inner_comm]
  have e : (1 - h ^ 2 * (1 - h ^ 2 / 4) / (1 + ζ / 4) ^ 2) * ‖x‖ ^ 2 =
      ‖x‖ ^ 2 - h ^ 2 * (1 - h ^ 2 / 4) * (‖x‖ ^ 2 / (1 + ζ / 4) ^ 2) := by ring
  rw [e]; nlinarith

/-- **Drift condition for the position.** -/
theorem x_drift [Nontrivial E] (A : Con h c s ζ Z P R) (e : Dir E) : ∃ b c' : ℝ, 0 ≤ b ∧ 0 ≤ c' ∧ c' < 1 ∧ ∀ z : E × E,
    Op (Pc h c s P R e) (NN E) (fun z => ENNReal.ofReal (‖z.1‖ ^ 2)) z ≤ ENNReal.ofReal b +
      ENNReal.ofReal c' * ENNReal.ofReal (‖z.1‖ ^ 2) := by
  obtain ⟨t0, -, m0⟩ := ta_facts A.h0 A.h2
  obtain ⟨d0, -⟩ := rd_facts (E := E)
  have hp := A.h0
  have h2 := A.h2
  have z1 : 1 ≤ 1 + ζ / 4 := by have := A.z0; linarith
  have c1 : c ≤ 1 := by nlinarith [A.cs, sq_nonneg s, A.c0]
  have s1 : s ≤ 1 := by nlinarith [A.cs, sq_nonneg c, A.s0]
  obtain ⟨a, ha⟩ : ∃ a, a = h ^ 2 * (1 - h ^ 2 / 4) / (1 + ζ / 4) ^ 2 := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have a1 : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]
    have : h ^ 2 * (1 - h ^ 2 / 4) ≤ 1 := by nlinarith [sq_nonneg (h ^ 2 / 2 - 1)]
    nlinarith
  let G : E × E → ℝ := fun ω => (1 + 1 / a) * (16 * ta h ^ 2 * (rd E ^ 2 + ‖ω.1‖ ^ 2) + 8 * ‖R‖ ^ 2 * ‖ω.2‖ ^ 2)
  have n2 : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) := ChiMoments.integrable_norm 2
  have i1 : Integrable (fun ω : E × E => ‖ω.1‖ ^ 2) (NN E) := n2.comp_fst _
  have i2 : Integrable (fun ω : E × E => ‖ω.2‖ ^ 2) (NN E) := n2.comp_snd _
  have iG : Integrable G (NN E) := ((((integrable_const _).add i1).const_mul _).add (i2.const_mul _)).const_mul _
  have G0 : ∀ ω, 0 ≤ G ω := fun ω => by positivity
  refine ⟨∫ ω, G ω ∂NN E, 1 - a ^ 2, integral_nonneg G0, by nlinarith, by nlinarith, fun z => ?_⟩
  have pt : ∀ ω : E × E, ‖(Pc h c s P R e (z, ω)).1‖ ^ 2 ≤ G ω + (1 - a ^ 2) * ‖z.1‖ ^ 2 := fun ω => by
    obtain ⟨w, hw⟩ : ∃ w, w = refr h c s e z.2 ω.1 := ⟨_, rfl⟩
    have e1 : (Pc h c s P R e (z, ω)).1 = (z.1 - (h ^ 2 / 2) • P z.1) + ((h * (1 - h ^ 2 / 4)) • P w +
        (h ^ 2 / 2) • P (R ω.2)) := by
      rw [hw]; exact kstep_fst h P R _ _
    have b1 := norm_sq_add_le a0 (z.1 - (h ^ 2 / 2) • P z.1) ((h * (1 - h ^ 2 / 4)) • P w + (h ^ 2 / 2) • P (R ω.2))
    have b2 := pos_contr A z.1
    rw [← ha] at b2
    have hu : ‖(dir e z.2 : E)‖ = 1 := by simpa using (dir e z.2).2
    have w1 : ‖w‖ ≤ ta h * (rd E + ‖ω.1‖) := by
      rw [hw, refr, norm_smul, norm_of_nonneg t0.le]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) t0.le
      rw [norm_smul, norm_smul, norm_smul, norm_of_nonneg A.c0, norm_of_nonneg A.s0.le, norm_of_nonneg d0.le, hu, mul_one]
      nlinarith [norm_nonneg ω.1]
    have b3 : ‖(h * (1 - h ^ 2 / 4)) • P w + (h ^ 2 / 2) • P (R ω.2)‖ ≤ 2 * (ta h * (rd E + ‖ω.1‖)) + 2 * (‖R‖ * ‖ω.2‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)]
      have p1 := (damp_one A.D w).2.trans w1
      have p2 := (damp_one A.D (R ω.2)).2.trans (R.le_opNorm ω.2)
      have q1 : h * (1 - h ^ 2 / 4) ≤ 2 := by nlinarith [sq_nonneg h]
      have q2 : h ^ 2 / 2 ≤ 2 := by nlinarith
      have g1 := mul_le_mul q1 p1 (norm_nonneg _) (by norm_num)
      have g2 := mul_le_mul q2 p2 (norm_nonneg _) (by norm_num)
      linarith
    have b4 := pow_le_pow_left₀ (norm_nonneg _) b3 2
    have b5 : (2 * (ta h * (rd E + ‖ω.1‖)) + 2 * (‖R‖ * ‖ω.2‖)) ^ 2 ≤
        16 * ta h ^ 2 * (rd E ^ 2 + ‖ω.1‖ ^ 2) + 8 * ‖R‖ ^ 2 * ‖ω.2‖ ^ 2 := by
      have k1 : (rd E + ‖ω.1‖) ^ 2 ≤ 2 * (rd E ^ 2 + ‖ω.1‖ ^ 2) := by nlinarith [sq_nonneg (rd E - ‖ω.1‖)]
      have k2 := mul_le_mul_of_nonneg_left k1 (sq_nonneg (ta h))
      nlinarith [sq_nonneg (ta h * (rd E + ‖ω.1‖) - ‖R‖ * ‖ω.2‖)]
    have b6 := mul_le_mul_of_nonneg_left (b4.trans b5) (by positivity : 0 ≤ 1 + 1 / a)
    have b7 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 1 + a)
    rw [e1]
    refine b1.trans ?_
    have e2 : (1 + a) * ((1 - a) * ‖z.1‖ ^ 2) = (1 - a ^ 2) * ‖z.1‖ ^ 2 := by ring
    rw [e2] at b7
    linarith
  have c0 : 0 ≤ 1 - a ^ 2 := by nlinarith
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (G ω) + ENNReal.ofReal (1 - a ^ 2) * ENNReal.ofReal (‖z.1‖ ^ 2)) ∂NN E := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_add (G0 ω) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (pt ω)
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, ofReal_integral_eq_lintegral_ofReal iG (.of_forall G0)]
        simp

/-- The position has a second moment under every stationary law. -/
theorem x_moment [Nontrivial E] (A : Con h c s ζ Z P R) (e : Dir E) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (Pc h c s P R e) (NN E) μ) : ∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2) ∂μ ≠ ∞ := by
  obtain ⟨b, c', b0, c0, c1, dr⟩ := x_drift A e
  refine ne_top_of_le_ne_top ?_ (CoordAffine.stat_bound (Ph_meas A.par e) st (by fun_prop)
      (fun _ => ENNReal.ofReal_ne_top) b0 c0 c1 dr)
  exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top

end RTS.SphereDirectionalAC
