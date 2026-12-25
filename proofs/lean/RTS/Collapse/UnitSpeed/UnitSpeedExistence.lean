import RTS.Collapse.UnitSpeed.UnitSpeedDensity
import RTS.Concentration.Coordinates.KrylovBogoliubov

/-!
# Existence of a stationary law of the unit-speed step (finite step, `thm:unit-speed`)

The next state depends on the old velocity only through its direction. The chain of position and direction lives on `E × S`, where
the direction is compact and `|x|²` is a Lyapunov function. It is continuous at every state almost surely, because the new
velocity vanishes with probability zero. The only exception is `h² = 2` without gradient noise, where a stationary law is written
down directly.
-/

open MeasureTheory Measure Real ProbabilityTheory Topology
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.SphereDirectionalExist

open Sampler ProductStart GaussOp MidpointLaw CoordPath SphereDirectionalStep SphereDirectionalLinear SphereDirectionalAC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {h c s ζ : ℝ} {Z P R : E →L[ℝ] E}

theorem dir_cont (e : Dir E) {x : E} (hx : x ≠ 0) : ContinuousAt (dir e) x := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have h1 : ContinuousAt (fun y : E => ‖y‖⁻¹ • y) x := (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact (dir_of e hy).symm

theorem dir_self (e u : Dir E) : dir e (u : E) = u := by
  have hu : ‖(u : E)‖ = 1 := by simpa using u.2
  have h0 : (u : E) ≠ 0 := by rw [← norm_ne_zero_iff, hu]; norm_num
  ext; rw [dir_of e h0, hu]; simp

/-- The set where an affine map with nonzero linear part vanishes is a null set. -/
theorem null_lin {L : E →L[ℝ] E} (hL : L ≠ 0) (a : E) : (stdGaussian E) {ξ | a + L ξ = 0} = 0 := by
  refine RadialFreq.absCont ?_
  rcases Set.eq_empty_or_nonempty {ξ | a + L ξ = 0} with e | ⟨ξ₀, h0⟩
  · rw [e]; exact measure_empty
  · have h0' : a + L ξ₀ = 0 := h0
    have sub : {ξ | a + L ξ = 0} ⊆ (fun ξ => ξ + -ξ₀) ⁻¹' (LinearMap.ker (L : E →ₗ[ℝ] E) : Set E) := fun ξ hξ => by
      have hξ' : a + L ξ = 0 := hξ
      change L (ξ + -ξ₀) = 0
      rw [map_add, map_neg, ← sub_eq_add_neg, ← add_sub_add_left_eq_sub _ _ a, hξ', h0', sub_zero]
    refine measure_mono_null sub ?_
    rw [measure_preimage_add_right]
    refine Measure.addHaar_submodule _ _ fun ht => hL ?_
    have := LinearMap.ker_eq_top.mp ht
    ext x; exact LinearMap.congr_fun this x

theorem null_pair {L M : E →L[ℝ] E} (hLM : L ≠ 0 ∨ M ≠ 0) (a : E) : ∀ᵐ ω ∂NN E, a + L ω.1 + M ω.2 ≠ 0 := by
  have ms : MeasurableSet {ω : E × E | a + L ω.1 + M ω.2 = 0} := (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have key : NN E {ω : E × E | a + L ω.1 + M ω.2 = 0} = 0 := by
    rcases hLM with hL | hM
    · rw [NN, Measure.prod_apply_symm ms]
      refine (lintegral_congr fun g => ?_).trans lintegral_zero
      have := null_lin hL (a + M g)
      refine Eq.trans (congrArg _ ?_) this
      ext ξ; simp only [Set.mem_preimage, Set.mem_setOf_eq]; rw [add_right_comm]
    · rw [NN, Measure.prod_apply ms]
      exact (lintegral_congr fun ξ => null_lin hM (a + L ξ)).trans lintegral_zero
  exact measure_eq_zero_iff_ae_notMem.mp key

/-- The step as a function of the position and of the direction of the old velocity. -/
noncomputable def kd (h c s : ℝ) (P R : E →L[ℝ] E) (p : (E × Dir E) × (E × E)) : E × E :=
  kstep h (fun _ => P) (fun _ => R) (p.1.1, ta h • (c • (rd E • (p.1.2 : E)) + s • p.2.1)) p.2.2

/-- Position and direction of the velocity. -/
noncomputable def pd (e : Dir E) (z : E × E) : E × Dir E := (z.1, dir e z.2)

theorem pd_meas (e : Dir E) : Measurable (pd e : E × E → E × Dir E) := measurable_fst.prodMk ((dir_meas e).comp measurable_snd)

theorem kd_meas (A : Con h c s ζ Z P R) : Measurable (kd h c s P R) := by
  refine (kstep_meas A.par).comp ((measurable_fst.fst.prodMk ?_).prodMk measurable_snd.snd)
  have h1 : Measurable fun p : (E × Dir E) × (E × E) => (p.1.2 : E) := measurable_subtype_coe.comp measurable_fst.snd
  have h2 : Measurable fun p : (E × Dir E) × (E × E) => p.2.1 := measurable_snd.fst
  exact (((h1.const_smul (rd E)).const_smul c).add (h2.const_smul s)).const_smul (ta h)

theorem Pc_eq (h c s : ℝ) (P R : E →L[ℝ] E) (e : Dir E) (z ω : E × E) : Pc h c s P R e (z, ω) = kd h c s P R (pd e z, ω) := rfl

/-- A stationary law of position and direction gives a stationary law of the chain. -/
theorem lift (A : Con h c s ζ Z P R) (e : Dir E) {ν : Measure (E × Dir E)} [IsProbabilityMeasure ν]
    (st : Stat (fun p => pd e (kd h c s P R p)) (NN E) ν) : ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧
      Stat (Pc h c s P R e) (NN E) μ := by
  have mk := kd_meas A
  have mp := pd_meas (E := E) e
  have p1 : IsProbabilityMeasure ((ν.prod (NN E)).map (kd h c s P R)) :=
    (Measure.isProbabilityMeasure_map_iff mk.aemeasurable).mpr inferInstance
  refine ⟨(ν.prod (NN E)).map (kd h c s P R), p1, ?_⟩
  have h1 : ((ν.prod (NN E)).map (kd h c s P R)).map (pd e) = ν := by rw [Measure.map_map mp mk]; exact st
  have h2 := Measure.map_prod_map ((ν.prod (NN E)).map (kd h c s P R)) (NN E) mp (measurable_id (α := E × E))
  rw [h1, Measure.map_id] at h2
  change (((ν.prod (NN E)).map (kd h c s P R)).prod (NN E)).map (Pc h c s P R e) = _
  have h3 : (Pc h c s P R e) = kd h c s P R ∘ Prod.map (pd e) id := by funext p; rfl
  rw [h3, ← Measure.map_map mk (mp.prodMap measurable_id), ← h2]

theorem kd_snd (h c s : ℝ) (P R : E →L[ℝ] E) (y : E × Dir E) (ω : E × E) : (kd h c s P R (y, ω)).2 =
    (-(h • P y.1) + (ta h * c * rd E) • ((2 * (1 - h ^ 2 / 4)) • P (y.2 : E) - (y.2 : E))) +
      ((ta h * s) • ((2 * (1 - h ^ 2 / 4)) • P - ContinuousLinearMap.id ℝ E)) ω.1 + (h • P.comp R) ω.2 := by
  rw [kd, kstep_snd]
  simp only [map_add, map_smul]
  change _ = (-(h • P y.1) + (ta h * c * rd E) • ((2 * (1 - h ^ 2 / 4)) • P (y.2 : E) - (y.2 : E))) +
      (ta h * s) • ((2 * (1 - h ^ 2 / 4)) • P ω.1 - ω.1) + h • P (R ω.2)
  module

/-- The generic case: the new velocity is almost surely nonzero. -/
theorem exists_generic [Nontrivial E] (A : Con h c s ζ Z P R) (e : Dir E) (hne : h ^ 2 ≠ 2 ∨ R ≠ 0) :
    ∃ ν : Measure (E × Dir E), IsProbabilityMeasure ν ∧ Stat (fun p => pd e (kd h c s P R p)) (NN E) ν := by
  obtain ⟨t0, -, m0⟩ := ta_facts A.h0 A.h2
  have mk := kd_meas A
  have mp := pd_meas (E := E) e
  have hLM : (ta h * s) • ((2 * (1 - h ^ 2 / 4)) • P - ContinuousLinearMap.id ℝ E) ≠ 0 ∨ h • P.comp R ≠ 0 := by
    by_cases hR : R = 0
    · left
      have h2 : h ^ 2 ≠ 2 := hne.resolve_right fun hn => hn hR
      have hZ : ∀ x, Z x = 0 := fun x => by rw [← A.sqR]; simp [hR]
      have hP : ∀ x, P x = x := fun x => by have := A.D.inv' x; rwa [hZ, smul_zero, add_zero] at this
      obtain ⟨x, hx⟩ := exists_ne (0 : E)
      intro h0
      have h1 : (ta h * s) • ((2 * (1 - h ^ 2 / 4)) • P x - x) = 0 := DFunLike.congr_fun h0 x
      rw [hP] at h1
      have h3 : (ta h * s * (1 - h ^ 2 / 2)) • x = 0 := by rw [← h1]; module
      rcases smul_eq_zero.mp h3 with h4 | h4
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · exact (mul_pos t0 A.s0).ne' h5
        · exact h2 (by linarith)
      · exact hx h4
    · right
      intro h0
      apply hR
      ext x
      have h1 : h • P (R x) = 0 := DFunLike.congr_fun h0 x
      have h2 : P (R x) = 0 := (smul_eq_zero.mp h1).resolve_left A.h0.ne'
      have h3 := A.D.inv' (R x)
      rw [h2, map_zero, smul_zero, add_zero] at h3
      simpa using h3.symm
  have ct : ∀ y : E × Dir E, ∀ᵐ ω ∂NN E, ContinuousAt (fun y => pd e (kd h c s P R (y, ω))) y := fun y => by
    filter_upwards [null_pair hLM (-(h • P y.1) + (ta h * c * rd E) • ((2 * (1 - h ^ 2 / 4)) • P (y.2 : E) -
        (y.2 : E)))] with ω hω
    rw [← kd_snd] at hω
    have c1 : Continuous fun y : E × Dir E => (kd h c s P R (y, ω)).1 := by
      have : (fun y : E × Dir E => (kd h c s P R (y, ω)).1) = fun y : E × Dir E => (y.1 - (h ^ 2 / 2) • P y.1) +
          ((h * (1 - h ^ 2 / 4)) • P (ta h • (c • (rd E • (y.2 : E)) + s • ω.1)) + (h ^ 2 / 2) • P (R ω.2)) := by
        funext y; exact kstep_fst h P R _ _
      rw [this]
      have : Continuous fun y : E × Dir E => (y.2 : E) := continuous_subtype_val.comp continuous_snd
      fun_prop
    have c2 : Continuous fun y : E × Dir E => (kd h c s P R (y, ω)).2 := by
      have : (fun y : E × Dir E => (kd h c s P R (y, ω)).2) = fun y : E × Dir E => -(h • P y.1) + ((2 * (1 - h ^ 2 / 4)) •
          P (ta h • (c • (rd E • (y.2 : E)) + s • ω.1)) - ta h • (c • (rd E • (y.2 : E)) + s • ω.1)) + h • P (R ω.2) := by
        funext y; exact kstep_snd h P R _ _
      rw [this]
      have : Continuous fun y : E × Dir E => (y.2 : E) := continuous_subtype_val.comp continuous_snd
      fun_prop
    exact c1.continuousAt.prodMk (ContinuousAt.comp (f := fun y : E × Dir E => (kd h c s P R (y, ω)).2)
        (dir_cont e hω) c2.continuousAt)
  obtain ⟨b, c', b0, c0, c1, dr⟩ := x_drift A e
  let G : E × Dir E → ℝ≥0∞ := fun y => ENNReal.ofReal (‖y.1‖ ^ 2)
  have mG : Measurable G := by fun_prop
  have dr' : ∀ y, Op (fun p => pd e (kd h c s P R p)) (NN E) G y ≤ ENNReal.ofReal b + ENNReal.ofReal c' * G y := fun y => by
    have h1 := dr (y.1, (y.2 : E))
    have h2 : ∀ ω, Pc h c s P R e ((y.1, (y.2 : E)), ω) = kd h c s P R (y, ω) := fun ω => by
      rw [Pc_eq, pd]; simp only [dir_self]
    unfold Op at h1 ⊢
    simp only [h2] at h1
    exact h1
  obtain ⟨m, hm, hc⟩ := CoordAffine.exists_half c0 c1
  have it := CoordAffine.iter_drift (mp.comp mk) b0 c0 c1 dr'
  refine CoordExist.exists_stat (Φ := fun p => pd e (kd h c s P R p)) (mp.comp mk) ct mG (fun n => ?_) hm
    (b := ENNReal.ofReal (b / (1 - c'))) ENNReal.ofReal_ne_top
    (fun y => (it m y).trans (add_le_add_right (mul_le_mul_left hc _) _)) ((0 : E), e) fun j _ => ?_
  · refine ⟨Metric.closedBall 0 (√n) ×ˢ Set.univ, (isCompact_closedBall _ _).prod isCompact_univ,
        fun y hy => ⟨?_, Set.mem_univ _⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ?_
    have hy' : ENNReal.ofReal (‖y.1‖ ^ 2) < ENNReal.ofReal n := by rw [ENNReal.ofReal_natCast]; exact hy
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _)).mp hy').le
  · refine ne_top_of_le_ne_top ?_ (it j ((0 : E), e))
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

/-- The degenerate case `h² = 2` without noise in the gradient. Position and direction are independent. -/
theorem exists_special [Nontrivial E] (A : Con h c s ζ Z P R) (e : Dir E) (h2 : h ^ 2 = 2) (hR : R = 0) :
    ∃ ν : Measure (E × Dir E), IsProbabilityMeasure ν ∧ Stat (fun p => pd e (kd h c s P R p)) (NN E) ν := by
  obtain ⟨t0, t2, m0⟩ := ta_facts A.h0 A.h2
  have mk := kd_meas A
  have mp := pd_meas (E := E) e
  have hZ : ∀ x, Z x = 0 := fun x => by rw [← A.sqR]; simp [hR]
  have hP : ∀ x, P x = x := fun x => by have := A.D.inv' x; rwa [hZ, smul_zero, add_zero] at this
  have hR0 : ∀ x, R x = 0 := fun x => by rw [hR]; rfl
  have th1 : h / 2 * ta h = 1 := by
    have h3 : (h / 2 * ta h) ^ 2 = 1 := by
      have : ta h ^ 2 = 2 := by rw [h2] at t2; linarith
      rw [mul_pow, div_pow, h2, this]; norm_num
    have h4 : 0 < h / 2 * ta h := by have := A.h0; positivity
    nlinarith
  let F : Dir E × E → E := fun q => c • (rd E • (q.1 : E)) + s • q.2
  let g : E → Dir E := fun x => dir e (-(h • x))
  have cF : Continuous F := by
    have : Continuous fun q : Dir E × E => (q.1 : E) := continuous_subtype_val.comp continuous_fst
    fun_prop
  have mg : Measurable g := (dir_meas e).comp (by fun_prop)
  have key : ∀ (y : E × Dir E) (ω : E × E), pd e (kd h c s P R (y, ω)) = (F (y.2, ω.1), g y.1) := fun y ω => by
    have e1 : (kd h c s P R (y, ω)).1 = F (y.2, ω.1) := by
      rw [kd, kstep_fst]
      simp only [hP, hR0, h2, F]
      have : h * (1 - 2 / 4) * ta h = 1 := Eq.trans (by ring) th1
      rw [smul_smul, this]; module
    have e2 : (kd h c s P R (y, ω)).2 = -(h • y.1) := by
      rw [kd, kstep_snd]
      simp only [hP, hR0, h2]
      module
    rw [pd, e1, e2]
  have ct : ∀ u : Dir E, ∀ᵐ ξ ∂stdGaussian E, ContinuousAt (fun u => g (F (u, ξ))) u := fun u => by
    have hs : (-(h * s)) • ContinuousLinearMap.id ℝ E ≠ 0 := by
      obtain ⟨x, hx⟩ := exists_ne (0 : E)
      intro h0
      have h1 : (-(h * s)) • x = 0 := DFunLike.congr_fun h0 x
      rcases smul_eq_zero.mp h1 with h4 | h4
      · exact (mul_pos A.h0 A.s0).ne' (neg_eq_zero.mp h4)
      · exact hx h4
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (null_lin hs (-(h • (c • (rd E • (u : E))))))] with ξ hξ
    have hne : -(h • F (u, ξ)) ≠ 0 := fun h0 => hξ (by
      change -(h • (c • (rd E • (u : E)))) + (-(h * s)) • ξ = 0
      rw [← h0]; simp only [F]; module)
    have c1 : Continuous fun u : Dir E => -(h • F (u, ξ)) := ((cF.comp (continuous_id.prodMk continuous_const)).const_smul h).neg
    exact ContinuousAt.comp (f := fun u : Dir E => -(h • F (u, ξ))) (dir_cont e hne) c1.continuousAt
  obtain ⟨β, hβ, sβ⟩ := CoordExist.exists_stat (Φ := fun p : Dir E × E => g (F p)) (N := stdGaussian E) (mg.comp cF.measurable) ct
    (G := fun _ => 0) measurable_const (fun n => ⟨Set.univ, isCompact_univ, fun _ _ => Set.mem_univ _⟩) one_ne_zero (b := 0)
    ENNReal.zero_ne_top (fun u => by simp [Op]) e (fun j hj => by
      have : j = 0 := by omega
      subst this; simp)
  obtain ⟨α, hα⟩ : ∃ α, α = (β.prod (stdGaussian E)).map F := ⟨_, rfl⟩
  have pα : IsProbabilityMeasure α := by
    rw [hα]
    exact (Measure.isProbabilityMeasure_map_iff cF.measurable.aemeasurable).mpr inferInstance
  have αβ : α.map g = β := by rw [hα, Measure.map_map mg cF.measurable]; exact sβ
  refine ⟨α.prod β, inferInstance, ?_⟩
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have ll := lint_law (Φ := fun p => pd e (kd h c s P R p)) (N := NN E) (μ := α.prod β) (mp.comp mk) hf
  refine ll.trans ?_
  have m1 : Measurable fun q : E × (Dir E × E) => f (F q.2, g q.1) :=
    hf.comp ((cF.measurable.comp measurable_snd).prodMk (mg.comp measurable_fst))
  have op : ∀ y : E × Dir E, Op (fun p => pd e (kd h c s P R p)) (NN E) f y = ∫⁻ ξ, f (F (y.2, ξ), g y.1) ∂stdGaussian E :=
      fun y => by
    have m2 : Measurable fun ω : E × E => f (F (y.2, ω.1), g y.1) :=
      hf.comp ((cF.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_const)
    calc _ = ∫⁻ ω, f (F (y.2, ω.1), g y.1) ∂NN E := lintegral_congr fun ω => congrArg f (key y ω)
      _ = _ := by
          rw [NN, lintegral_prod _ m2.aemeasurable]
          exact lintegral_congr fun ξ => by simp
  have m3 : Measurable fun y : E × Dir E => ∫⁻ ξ, f (F (y.2, ξ), g y.1) ∂stdGaussian E := by
    have : Measurable fun q : (E × Dir E) × E => f (F (q.1.2, q.2), g q.1.1) :=
      m1.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact this.lintegral_prod_right'
  calc _ = ∫⁻ y, ∫⁻ ξ, f (F (y.2, ξ), g y.1) ∂stdGaussian E ∂α.prod β := lintegral_congr op
    _ = ∫⁻ x, ∫⁻ u, ∫⁻ ξ, f (F (u, ξ), g x) ∂stdGaussian E ∂β ∂α := lintegral_prod _ m3.aemeasurable
    _ = ∫⁻ x, ∫⁻ x', f (x', g x) ∂α ∂α := lintegral_congr fun x => by
        have m4 : Measurable fun q : Dir E × E => f (F q, g x) := m1.comp (measurable_const.prodMk measurable_id)
        have m5 : Measurable fun x' : E => f (x', g x) := hf.comp (measurable_id.prodMk measurable_const)
        rw [← lintegral_prod _ m4.aemeasurable, hα]
        exact (lintegral_map m5 cF.measurable).symm
    _ = ∫⁻ x', ∫⁻ x, f (x', g x) ∂α ∂α := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact hf.comp (measurable_snd.prodMk (mg.comp measurable_fst))
    _ = ∫⁻ x', ∫⁻ u, f (x', u) ∂β ∂α := lintegral_congr fun x' => by
        have m6 : Measurable fun u : Dir E => f (x', u) := hf.comp (measurable_const.prodMk measurable_id)
        rw [← αβ]; exact (lintegral_map m6 mg).symm
    _ = _ := (lintegral_prod _ hf.aemeasurable).symm

/-- **A stationary law exists.** -/
theorem exists_law [Nontrivial E] (A : Con h c s ζ Z P R) (e : Dir E) : ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧
    Stat (Pc h c s P R e) (NN E) μ := by
  by_cases hc : h ^ 2 = 2 ∧ R = 0
  · obtain ⟨ν, pν, sν⟩ := exists_special A e hc.1 hc.2
    exact lift A e sν
  · obtain ⟨ν, pν, sν⟩ := exists_generic A e (by tauto)
    exact lift A e sν

end RTS.SphereDirectionalExist
