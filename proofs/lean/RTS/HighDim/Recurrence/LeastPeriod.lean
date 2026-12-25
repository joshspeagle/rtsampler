import RTS.HighDim.Recurrence.RadialWavePeriod
import RTS.HighDim.Recurrence.RadialRecurrence

/-!
# The least period and the shares of the harmonics (paper: `res:recurrence`(i))

`q = x·u` vanishes with probability zero (`q_ne`). Almost every ray therefore has a motion of `(R, q)` that is not constant, and
`TR` is its least positive period (`least`). The variance of `R` is the sum of the parts in the harmonics of the motion along
the rays and of the variance of the means of `R` over the periods (`radial_shares`).
-/

open MeasureTheory Measure Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeLeast

open Sampler FlowFrequency GaussianStart FlowRadial LargePeriod LargeOrbit LargeSwing LargeRecurrence LargeWave

/-! ### The variance over one period -/

/-- The variance over one period is the sum over the harmonics. -/
theorem var_sum {u : ℝ → ℝ} (cu : Continuous u) :
    HasSum (fun n : ℕ => hv u (n + 1)) ((∫ s in (0 : ℝ)..1, u s ^ 2) - (∫ s in (0 : ℝ)..1, u s) ^ 2) := by
  have z : ‖cf u 0‖ ^ 2 = (∫ s in (0 : ℝ)..1, u s) ^ 2 := by
    have : cf u 0 = ((∫ s in (0 : ℝ)..1, u s : ℝ) : ℂ) := by
      rw [cf, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 := (parseval cu).nat_add_neg
  have h2 : HasSum (fun n : ℕ => hv u n) ((∫ s in (0 : ℝ)..1, u s ^ 2) + ‖cf u 0‖ ^ 2) :=
    h1.congr_fun fun n => by rw [hv, cf_neg]; ring
  have h3 := (hasSum_nat_add_iff' 1).mpr h2
  have e : (∫ s in (0 : ℝ)..1, u s ^ 2) + ‖cf u 0‖ ^ 2 - ∑ i ∈ Finset.range 1, hv u i =
      (∫ s in (0 : ℝ)..1, u s ^ 2) - (∫ s in (0 : ℝ)..1, u s) ^ 2 := by
    rw [Finset.sum_range_one, hv, Nat.cast_zero, z]; ring
  rw [e] at h3
  exact h3

section orbit

variable {Z : Type*} [MeasurableSpace Z] {φ : ℝ → Z → Z} {ρ : Measure Z}

/-- The mean of `f` over one period of the orbit of `z`. -/
noncomputable def om (φ : ℝ → Z → Z) (f T : Z → ℝ) (z : Z) : ℝ := ∫ s in (0 : ℝ)..1, orb φ f T z s

variable [IsProbabilityMeasure ρ] {f f' f'' T : Z → ℝ} (h : Flow φ ρ) (P : Per φ ρ f f' f'' T)
include h P

theorem measurable_om : Measurable (om φ f T) := by
  have := ((measurable_orb h P P.mf).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  have e : om φ f T = fun z => ∫ s in Ioc (0 : ℝ) 1, orb φ f T z s := by
    funext z; rw [om, intervalIntegral.integral_of_le zero_le_one]
  rw [e]; exact this

/-- `E f² = Σ_n E v_n + E (orbit mean)²`. -/
theorem square_sum : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂ρ =
    (∑' n : ℕ, ∫⁻ z, ENNReal.ofReal (vn φ f T (n + 1) z) ∂ρ) + ∫⁻ z, ENNReal.ofReal (om φ f T z ^ 2) ∂ρ := by
  have m1 : ∀ n : ℕ, Measurable fun z => ENNReal.ofReal (vn φ f T (n + 1) z) := fun n => (measurable_vn h P (n + 1)).ennreal_ofReal
  have m2 : Measurable fun z => ENNReal.ofReal (om φ f T z ^ 2) := ((measurable_om h P).pow_const 2).ennreal_ofReal
  rw [orbit_mean h P.mT P.inv (P.mf.pow_const 2).ennreal_ofReal, ← lintegral_tsum fun n => (m1 n).aemeasurable,
    ← lintegral_add_right _ m2]
  refine lintegral_congr fun z => ?_
  have c := (orb_cont P z).1
  have s := var_sum c
  have n0 : ∀ n : ℕ, 0 ≤ hv (orb φ f T z) (n + 1) := fun n => hv_nonneg _ _
  have e1 : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (f (φ (s * T z) z) ^ 2) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..1, orb φ f T z s ^ 2) := lint_unit (c.pow 2) fun s => sq_nonneg _
  have e2 : ∑' n : ℕ, ENNReal.ofReal (vn φ f T (n + 1) z) =
      ENNReal.ofReal ((∫ s in (0 : ℝ)..1, orb φ f T z s ^ 2) - (∫ s in (0 : ℝ)..1, orb φ f T z s) ^ 2) := by
    rw [← s.tsum_eq, ENNReal.ofReal_tsum_of_nonneg n0 s.summable]; rfl
  have p : 0 ≤ (∫ s in (0 : ℝ)..1, orb φ f T z s ^ 2) - (∫ s in (0 : ℝ)..1, orb φ f T z s) ^ 2 := s.nonneg n0
  rw [e1, e2, om, ← ENNReal.ofReal_add p (sq_nonneg _), sub_add_cancel]

/-- The orbit means have the mean of `f`. -/
theorem mean_om (hf : Integrable f ρ) : ∫ z, om φ f T z ∂ρ = ∫ z, f z ∂ρ := by
  have m := measurable_orb h P P.mf
  have i : Integrable (fun p : Z × ℝ => orb φ f T p.1 p.2) (ρ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine ⟨m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ m.enorm.aemeasurable]
    have := orbit_mean h P.mT P.inv P.mf.enorm
    simp only [orb]
    rw [← this]
    exact hf.2
  have e : ∀ z, om φ f T z = ∫ s in Ioc (0 : ℝ) 1, orb φ f T z s := fun z => by
    rw [om, intervalIntegral.integral_of_le zero_le_one]
  simp only [e]
  rw [integral_integral_swap i]
  have k : ∀ s : ℝ, ∫ z, orb φ f T z s ∂ρ = ∫ z, f z ∂ρ := fun s => by
    have mp : MeasurePreserving (fun z => φ (s * T z) z) ρ ρ :=
      move h (P.mT.const_mul s) fun t z => by simp only [P.inv]
    have := integral_map mp.measurable.aemeasurable (μ := ρ) (f := f) (by rw [mp.map_eq]; exact P.mf.aestronglyMeasurable)
    rw [mp.map_eq] at this
    exact this.symm
  simp [k]

/-- **The shares.** `Var f = Σ_n E v_n + Var (orbit mean)`. -/
theorem shares (hf : MemLp f 2 ρ) :
    HasSum (fun n : ℕ => ∫ z, vn φ f T (n + 1) z ∂ρ) (Var[f; ρ] - Var[om φ f T; ρ]) := by
  have sq := square_sum h P
  have i2 := hf.integrable_sq
  have fin : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂ρ ≠ ∞ :=
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)).mp i2.2).ne
  have mo := measurable_om h P
  have fin1 : ∑' n : ℕ, ∫⁻ z, ENNReal.ofReal (vn φ f T (n + 1) z) ∂ρ ≠ ∞ := fun e => fin (by rw [sq, e, _root_.top_add])
  have fin2 : ∫⁻ z, ENNReal.ofReal (om φ f T z ^ 2) ∂ρ ≠ ∞ := fun e => fin (by rw [sq, e, _root_.add_top])
  have io : Integrable (fun z => om φ f T z ^ 2) ρ :=
    ⟨(mo.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)).mpr
      fin2.lt_top⟩
  have ho : MemLp (om φ f T) 2 ρ := (memLp_two_iff_integrable_sq mo.aestronglyMeasurable).mpr io
  have s := ENNReal.hasSum_toReal fin1
  have e1 : ∀ n : ℕ, (∫⁻ z, ENNReal.ofReal (vn φ f T (n + 1) z) ∂ρ).toReal = ∫ z, vn φ f T (n + 1) z ∂ρ := fun n =>
    (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => vn_nonneg _ _ _ _)
      (measurable_vn h P (n + 1)).aestronglyMeasurable).symm
  have e3 := ENNReal.tsum_toReal_eq (f := fun n : ℕ => ∫⁻ z, ENNReal.ofReal (vn φ f T (n + 1) z) ∂ρ)
    (ENNReal.ne_top_of_tsum_ne_top fin1)
  simp only [e1] at s e3
  have e2 : (∑' n : ℕ, ∫⁻ z, ENNReal.ofReal (vn φ f T (n + 1) z) ∂ρ).toReal = Var[f; ρ] - Var[om φ f T; ρ] := by
    have a := congrArg ENNReal.toReal sq
    rw [ENNReal.toReal_add fin1 fin2, ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _) i2.1,
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _) io.1] at a
    rw [variance_eq_sub hf, variance_eq_sub ho, mean_om h P (hf.integrable one_le_two)]
    simp only [Pi.pow_apply]
    linarith
  rwa [← e3, e2] at s

end orbit

/-! ### The radial motion -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {g g' : ℝ → ℝ}

/-- `x·u ≠ 0` for almost every start of the Gaussian. -/
theorem qq_ne [Nontrivial E] {n : ℕ} (hn : Module.finrank ℝ E = n + 1) : ∀ᵐ z ∂rho (L0 : E → ℝ), qq z ≠ 0 := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≠ 0} := measurable_fst (measurableSet_singleton (0 : ℝ)).compl
  have key : ∀ u : Dir E, ∀ᵐ x ∂stdGaussian E, qq (x, u) ≠ 0 := by
    intro u
    have mq : Measurable fun x : E => (qq (x, u), mm (x, u)) :=
      measurable_qm.comp (measurable_id.prodMk measurable_const)
    have my : Measurable fun y : Fin (n + 1) → ℝ => (y 0, ∑ k : Fin n, y k.succ ^ 2) := by fun_prop
    have h := (ae_map_iff mq.aemeasurable hs (μ := stdGaussian E)).symm
    refine h.mpr ?_
    rw [law_fixed hn u, ae_map_iff my.aemeasurable hs]
    have : ∀ᵐ t ∂gaussianReal 0 1, t ≠ (0 : ℝ) := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact Measure.ae_ne _ 0
    exact (measurePreserving_eval (fun _ : Fin (n + 1) => gaussianReal 0 1) 0).quasiMeasurePreserving.ae this
  have hS : MeasurableSet {z : Phase E | qq z ≠ 0} := measurable_qm hs
  rw [rho_L0, ae_iff]
  have hc : MeasurableSet {z : Phase E | ¬qq z ≠ 0} := hS.compl
  rw [Measure.prod_apply_symm hc]
  have : ∀ u : Dir E, stdGaussian E ((fun x => (x, u)) ⁻¹' {z : Phase E | ¬qq z ≠ 0}) = 0 := fun u => ae_iff.mp (key u)
  simp only [this, lintegral_zero]

/-- `x·u ≠ 0` for almost every start of a radial target. -/
theorem q_ne (hD : 2 ≤ Module.finrank ℝ E) : ∀ᵐ z ∂rL E g, ⟪z.1, (z.2 : E)⟫ ≠ 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h := qq_ne (E := E) (n := Module.finrank ℝ E - 1) (by omega)
  have ac : rL E g ≪ rho (L0 : E → ℝ) := by
    have h1 : (volume : Measure E).withDensity (fun x => ENNReal.ofReal (exp (-g (‖x‖ ^ 2)))) ≪
        (volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L0 x)) :=
      (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous'
        (measurable_L0.neg.exp.ennreal_ofReal.aemeasurable) (.of_forall fun x => by simpa using exp_pos _))
    exact h1.prod AbsolutelyContinuous.rfl
  exact ac.ae_le h

/-- **The least period.** Along almost every ray `TR` is the least positive period of `(R, q)`. -/
theorem least (dg : ∀ r, HasDerivAt g (g' r) r) (hg' : LocallyLipschitz g') (hD : 2 ≤ Module.finrank ℝ E)
    (hm : MonotoneOn g' (Ici 0)) {r₁ : ℝ} (h1 : 0 ≤ r₁) (hr₁ : 0 < g' r₁) :
    ∀ᵐ z ∂rL E g, IsLeast {L : ℝ | 0 < L ∧ ∀ t, Rq (fE E g' (t + L) z) = Rq (fE E g' t z)} (TR g' z) := by
  filter_upwards [ae_pos hD, q_ne hD] with z hz hq
  have W := wave dg hg' hm h1 hr₁ (c_pos hD) hz fun h => hq h.1
  refine ⟨⟨W.pos, fun t => Prod.ext (W.per t).1 (W.per t).2⟩, fun L hL => W.least L hL.1 fun t => ?_⟩
  have := hL.2 t
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **The shares `f_n` of `Var R`.** Their sum is `1 - Var (orbit mean of R)/Var R`. -/
theorem radial_shares (dg : ∀ r, HasDerivAt g (g' r) r) (hg' : LocallyLipschitz g') (hD : 2 ≤ Module.finrank ℝ E)
    [IsProbabilityMeasure (rL E g)] (hm : MonotoneOn g' (Ici 0)) {r₁ : ℝ} (h1 : 0 ≤ r₁) (hr₁ : 0 < g' r₁) :
    HasSum (fun n : ℕ => (∫ z, vR g' (n + 1) z ∂rL E g) / Var[rr; rL E g])
      (1 - Var[om (fE E g') rr (TR g'); rL E g] / Var[rr; rL E g]) := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
  have F := fl_Flow (E := E) dg hg' hD
  have P := per_R (E := E) dg hg' hD hm h1 hr₁
  have hf : MemLp rr 2 (rL E g) := by
    refine LargeTilt.memLp_sq (σ := √(1 / (2 * g' r₁))) (κ := g r₁ - g' r₁ * r₁) (sqrt_pos.mpr (by positivity)) cg fun r hr => ?_
    have := tangent_le dg hm h1 hr
    have e : r / (2 * √(1 / (2 * g' r₁)) ^ 2) = g' r₁ * r := by rw [sq_sqrt (by positivity)]; field_simp
    rw [e]; linarith
  have v0 := var_pos dg hg' hD hf
  have s := (shares F P hf).div_const Var[rr; rL E g]
  rw [sub_div, div_self v0.ne'] at s
  exact s

end RTS.LargeLeast
