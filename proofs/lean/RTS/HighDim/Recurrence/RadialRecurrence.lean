import RTS.HighDim.Recurrence.PeriodicObservable
import RTS.HighDim.Recurrence.RadialMotionPeriodic
import RTS.HighDim.Recurrence.RadialAgainstGaussian

/-!
# Recurrence on radial targets (paper: `res:recurrence`)

`L(x) = g(|x|²)` with `g` convex on `[0, ∞)` and `g'(r₁) > 0` for some `r₁`, so that all moments of the target are finite.
`R = |x|²` is periodic along almost every ray, with the period `T = period`. `recurrence` states the exact formula for the
deficit of the autocorrelation of `R` in the harmonics of the radial motion and the leading order in the dispersion of the
period with its remainder.
-/

open MeasureTheory Measure Real Filter Set ProbabilityTheory
open scoped RealInnerProductSpace Topology ENNReal

namespace RTS.LargeRecurrence

open Sampler FlowFrequency FlowRadial FlowInvariance LargeOrbit LargePeriod LargeTilt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {g g' : ℝ → ℝ}

/-- The law `ρ₀` of the target `e^{-g(|x|²)}`. -/
noncomputable abbrev rL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (g : ℝ → ℝ) : Measure (Phase E) := rho fun x : E => g (‖x‖ ^ 2)

/-- The flow of the ray tracer on the target, with `c = 1/(D-1)`. -/
noncomputable abbrev fE (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (g' : ℝ → ℝ) :
    ℝ → Phase E → Phase E := fl (cod E : ℝ)⁻¹ g'

/-- `R = |x|²`. -/
def rr (z : Phase E) : ℝ := ‖z.1‖ ^ 2

/-- The autocorrelation of `R` along the flow. -/
noncomputable def corrR (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (g g' : ℝ → ℝ) (S : ℝ) : ℝ :=
  cov[rr, fun z => rr (fE E g' S z); rL E g] / Var[rr; rL E g]

/-- The variance of `R` in the `n`-th harmonic of the radial motion through `z`. -/
noncomputable def vR (g' : ℝ → ℝ) (n : ℕ) (z : Phase E) : ℝ := vn (fE E g') rr (period (cod E : ℝ)⁻¹ g') n z

/-- The period of the radial motion through `z`. -/
noncomputable def TR (g' : ℝ → ℝ) (z : Phase E) : ℝ := period (cod E : ℝ)⁻¹ g' z

section
variable (dg : ∀ r, HasDerivAt g (g' r) r) (hg' : LocallyLipschitz g') (hD : 2 ≤ Module.finrank ℝ E)
include dg hg' hD

omit [MeasurableSpace E] [BorelSpace E] dg hg' in
theorem c_pos : (0 : ℝ) < (cod E : ℝ)⁻¹ := by
  have : 0 < cod E := by unfold cod; omega
  positivity

theorem fl_Flow : Flow (fE E g') (rL E g) := by
  have sc : Score (fun x : E => g (‖x‖ ^ 2)) (rs g') := ⟨(score_rs dg hg').1, (score_rs dg hg').2⟩
  exact ⟨fl_zero hg', fl_add hg', flow_target sc hD, (fl_cont hg').measurable⟩

omit dg hg' in
/-- Almost surely `x` is not parallel to `u`. -/
theorem ae_pos : ∀ᵐ z ∂rL E g, 0 < ‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h := GaussianStart.mm_pos (E := E) (n := Module.finrank ℝ E - 1) (by omega) (by omega)
  have ac : rL E g ≪ rho (GaussianStart.L0 : E → ℝ) := by
    have h1 : (volume : Measure E).withDensity (fun x => ENNReal.ofReal (exp (-g (‖x‖ ^ 2)))) ≪
        (volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-GaussianStart.L0 x)) :=
      (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous'
        (GaussianStart.measurable_L0.neg.exp.ennreal_ofReal.aemeasurable) (.of_forall fun x => by simpa using exp_pos _))
    exact h1.prod AbsolutelyContinuous.rfl
  exact ac.ae_le h

theorem per_R (hm : MonotoneOn g' (Ici 0)) {r₁ : ℝ} (h1 : 0 ≤ r₁) (hr₁ : 0 < g' r₁) :
    Per (fE E g') (rL E g) rr (fun z => 2 * ⟪z.1, (z.2 : E)⟫)
      (fun z => 2 * acq (cod E : ℝ)⁻¹ g' z) (period (cod E : ℝ)⁻¹ g') where
  mf := by unfold rr; fun_prop
  mf' := by fun_prop
  mf'' := by
    have : Measurable g' := hg'.continuous.measurable
    unfold acq; fun_prop
  mT := measurable_period hg'
  pos := period_pos
  inv := period_inv dg hg'
  d1 z t := (fl_deriv dg hg' z t).1
  d2 z t := (fl_deriv dg hg' z t).2.const_mul 2
  c2 z := by
    have c1 : Continuous fun t => fE E g' t z := (fl_cont hg').comp (by fun_prop : Continuous fun t : ℝ => (t, z))
    have := hg'.continuous
    unfold acq; fun_prop
  per := by
    filter_upwards [ae_pos hD] with z hz t
    obtain ⟨P, P0, hP⟩ := periodic_orbit dg hg' hm h1 hr₁ (c_pos hD) hz
    have ne : (pers (cod E : ℝ)⁻¹ g' z).Nonempty := ⟨P, P0, by have := hP 0; rwa [zero_add, fl_zero hg'] at this⟩
    exact congrArg Prod.fst (period_per dg hg' ne t)

variable [IsProbabilityMeasure (rL E g)]

/-- `Var R > 0`. -/
theorem var_pos (hf : MemLp rr 2 (rL E g)) : 0 < Var[rr; rL E g] := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h => ?_
  have h1 := ae_eq_integral_of_variance_eq_zero hf h.symm
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
  have mg : Measurable fun x : E => g (‖x‖ ^ 2) := cg.measurable.comp (by fun_prop)
  obtain ⟨C, hC⟩ : ∃ C, C = ∫ z, rr z ∂rL E g := ⟨_, rfl⟩
  have ms : MeasurableSet {z : Phase E | rr z ≠ C} := by
    have : Measurable (rr : Phase E → ℝ) := by unfold rr; fun_prop
    exact (this (measurableSet_singleton C)).compl
  have h2 : ∀ᵐ x ∂(volume : Measure E).withDensity (fun x => ENNReal.ofReal (exp (-g (‖x‖ ^ 2)))), ‖x‖ ^ 2 = C := by
    have h3 : ∀ᵐ z ∂rL E g, ‖z.1‖ ^ 2 = C := by filter_upwards [h1] with z hz; rw [hC]; exact hz
    have h4 := (Measure.ae_ae_of_ae_prod h3)
    filter_upwards [h4] with x hx
    have : (unif E) ≠ 0 := IsProbabilityMeasure.ne_zero _
    have : (ae (unif E)).NeBot := ae_neBot.mpr this
    exact hx.exists.choose_spec
  have ac : (volume : Measure E) ≪ (volume : Measure E).withDensity (fun x => ENNReal.ofReal (exp (-g (‖x‖ ^ 2)))) :=
    withDensity_absolutelyContinuous' (mg.neg.exp.ennreal_ofReal.aemeasurable) (.of_forall fun x => by simpa using exp_pos _)
  have h5 : ∀ᵐ x ∂(volume : Measure E), ‖x‖ ^ 2 = C := ac.ae_le h2
  have h6 : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) (√C) :=
      measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere _ _ _)
  have h7 : ∀ᵐ _x ∂(volume : Measure E), False := by
    filter_upwards [h5, h6] with x hx hx'
    exact hx' (by rw [mem_sphere_zero_iff_norm, ← hx, sqrt_sq (norm_nonneg _)])
  exact (NeZero.ne (volume : Measure E)) (ae_eq_bot.mp (eventually_false_iff_eq_bot.mp h7))

/-- `1 - C_R(S) = E (R_S - R_0)²/(2 Var R)`. -/
theorem one_sub_corr (hf : MemLp rr 2 (rL E g)) (S : ℝ) :
    1 - corrR E g g' S = (∫ z, (rr (fE E g' S z) - rr z) ^ 2 ∂rL E g) / (2 * Var[rr; rL E g]) := by
  have F := fl_Flow (E := E) dg hg' hD
  have mS := F.mp S
  have mr : Measurable (rr : Phase E → ℝ) := by unfold rr; fun_prop
  have hS : MemLp (fun z => rr (fE E g' S z)) 2 (rL E g) := hf.comp_measurePreserving mS
  have v0 := var_pos dg hg' hD hf
  have e1 : ∫ z, rr (fE E g' S z) ∂rL E g = ∫ z, rr z ∂rL E g := by
    have := integral_map mS.measurable.aemeasurable (f := rr) (μ := rL E g) mr.aestronglyMeasurable
    rw [mS.map_eq] at this; exact this.symm
  have e2 : ∫ z, rr (fE E g' S z) ^ 2 ∂rL E g = ∫ z, rr z ^ 2 ∂rL E g := by
    have := integral_map mS.measurable.aemeasurable (f := fun z => rr z ^ 2) (μ := rL E g) (mr.pow_const 2).aestronglyMeasurable
    rw [mS.map_eq] at this; exact this.symm
  have i1 := hf.integrable_sq
  have i2 := hS.integrable_sq
  have i3 : Integrable (fun z => rr z * rr (fE E g' S z)) (rL E g) := hf.integrable_mul hS
  have e3 : ∫ z, (rr (fE E g' S z) - rr z) ^ 2 ∂rL E g =
      2 * (∫ z, rr z ^ 2 ∂rL E g) - 2 * ∫ z, rr z * rr (fE E g' S z) ∂rL E g := by
    have : ∀ z, (rr (fE E g' S z) - rr z) ^ 2 = (rr (fE E g' S z) ^ 2 + rr z ^ 2) - 2 * (rr z * rr (fE E g' S z)) :=
      fun z => by ring
    simp only [this]
    have i4 : Integrable (fun z => rr (fE E g' S z) ^ 2 + rr z ^ 2) (rL E g) := i2.add i1
    rw [integral_sub i4 (i3.const_mul 2), integral_add i2 i1, integral_const_mul, e2]; ring
  have c1 : cov[rr, fun z => rr (fE E g' S z); rL E g] =
      (∫ z, rr z * rr (fE E g' S z) ∂rL E g) - (∫ z, rr z ∂rL E g) * ∫ z, rr z ∂rL E g := by
    rw [covariance_eq_sub hf hS, e1]; rfl
  have c2 : Var[rr; rL E g] = (∫ z, rr z ^ 2 ∂rL E g) - (∫ z, rr z ∂rL E g) ^ 2 := by
    rw [variance_eq_sub hf]; rfl
  rw [corrR, e3, eq_div_iff (by positivity)]
  field_simp
  rw [c1, c2]; ring

end

/-! ### The theorem -/

/-- `2π² Σ_n n² f_n CV_n²` at the arc `S`, where `f_n CV_n² = E [v_n (S/T - 1)²]/Var R`. -/
noncomputable def disp2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (g g' : ℝ → ℝ) (S : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (2 * π ^ 2 * (n + 1) ^ 2) *
    ((∫⁻ z : Phase E, ENNReal.ofReal (vR g' (n + 1) z * (S / TR g' z - 1) ^ 2) ∂rL E g) / ENNReal.ofReal (Var[rr; rL E g]))

/-- `(2π⁴/3) Σ_n n⁴ f_n E_n (S/T - 1)⁴` at the arc `S`. -/
noncomputable def disp4 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (g g' : ℝ → ℝ) (S : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (2 * π ^ 4 / 3 * (n + 1) ^ 4) *
    ((∫⁻ z : Phase E, ENNReal.ofReal (vR g' (n + 1) z * (S / TR g' z - 1) ^ 4) ∂rL E g) / ENNReal.ofReal (Var[rr; rL E g]))

theorem scale_sum {V : ℝ} (hV : 0 < V) {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} {f : ℕ → Z → ℝ}
    (mf : ∀ n, Measurable (f n))
    {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, a n = 2 * b n) :
    (∑' n, ∫⁻ z, ENNReal.ofReal (a n * f n z) ∂ρ) / ENNReal.ofReal (2 * V) =
      ∑' n, ENNReal.ofReal (b n) * ((∫⁻ z, ENNReal.ofReal (f n z) ∂ρ) / ENNReal.ofReal V) := by
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  have b0 : 0 ≤ b n := by have := ha n; rw [hb] at this; linarith
  have e : ∀ z, ENNReal.ofReal (a n * f n z) = ENNReal.ofReal (a n) * ENNReal.ofReal (f n z) := fun z =>
      ENNReal.ofReal_mul (ha n)
  simp only [e]
  rw [lintegral_const_mul _ (mf n).ennreal_ofReal, hb, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ENNReal.div_eq_inv_mul]
  have h2 : (ENNReal.ofReal 2)⁻¹ * ENNReal.ofReal 2 = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
  calc _ = ((ENNReal.ofReal 2)⁻¹ * ENNReal.ofReal 2) * (ENNReal.ofReal (b n) * ((ENNReal.ofReal V)⁻¹ *
        ∫⁻ z, ENNReal.ofReal (f n z) ∂ρ)) := by ring
    _ = _ := by rw [h2, one_mul]

/-- **`res:recurrence`, the deficit in harmonics.** `L(x) = g(|x|²)` has the normalised density `e^{-L}` on a space of dimension
`D ≥ 2`, `g'` is locally Lipschitz and increasing on `[0, ∞)`, and `g'(r₁) > 0` for some `r₁ ≥ 0`. Then `(R, q)` is periodic
along almost every ray with the period `T(z) > 0`, a measurable function that is constant along rays. For every arc `S`,

* `1 - C_R(S) = Σ_{n ≥ 1} E [v_n (1 - cos (2πn S/T))]/Var R`, with `v_n` the variance of `R` in the `n`-th harmonic of the ray;
* `1 - C_R(S) ≤ 2π² Σ n² f_n CV_n² ≤ 1 - C_R(S) + (2π⁴/3) Σ n⁴ f_n E_n (S/T - 1)⁴`;
* `2π² Σ n² f_n CV_n² = 2 E [(S - T)² q²]/Var R`. -/
theorem recurrence (dg : ∀ r, HasDerivAt g (g' r) r) (hg' : LocallyLipschitz g') (hD : 2 ≤ Module.finrank ℝ E)
    [IsProbabilityMeasure (rL E g)] (hm : MonotoneOn g' (Ici 0)) {r₁ : ℝ} (h1 : 0 ≤ r₁) (hr₁ : 0 < g' r₁) :
    (∀ z : Phase E, 0 < TR g' z) ∧ Measurable (TR g' : Phase E → ℝ) ∧ (∀ t (z : Phase E), TR g' (fE E g' t z) = TR g' z) ∧
    (∀ᵐ z ∂rL E g, ∀ t, Rq (fE E g' (t + TR g' z) z) = Rq (fE E g' t z)) ∧
    0 < Var[rr; rL E g] ∧ ∀ S,
      HasSum (fun n : ℕ => (∫ z, vR g' (n + 1) z * (1 - cos (2 * π * (n + 1) * (S / TR g' z))) ∂rL E g) / Var[rr; rL E g])
        (1 - corrR E g g' S) ∧
      ENNReal.ofReal (1 - corrR E g g' S) ≤ disp2 E g g' S ∧
      disp2 E g g' S ≤ ENNReal.ofReal (1 - corrR E g g' S) + disp4 E g g' S ∧
      disp2 E g g' S = (∫⁻ z : Phase E, ENNReal.ofReal (2 * (S - TR g' z) ^ 2 * ⟪z.1, (z.2 : E)⟫ ^ 2) ∂rL E g) /
        ENNReal.ofReal (Var[rr; rL E g]) := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
  have F := fl_Flow (E := E) dg hg' hD
  have P := per_R (E := E) dg hg' hD hm h1 hr₁
  -- the moments
  have hf : MemLp rr 2 (rL E g) := by
    refine memLp_sq (σ := √(1 / (2 * g' r₁))) (κ := g r₁ - g' r₁ * r₁) (sqrt_pos.mpr (by positivity)) cg fun r hr => ?_
    have := tangent_le dg hm h1 hr
    have e : r / (2 * √(1 / (2 * g' r₁)) ^ 2) = g' r₁ * r := by rw [sq_sqrt (by positivity)]; field_simp
    rw [e]; linarith
  have v0 := var_pos dg hg' hD hf
  obtain ⟨V, hV⟩ : ∃ V, V = Var[rr; rL E g] := ⟨_, rfl⟩
  have mT : Measurable (TR g' : Phase E → ℝ) := measurable_period hg'
  have mv : ∀ n, Measurable (vR g' n : Phase E → ℝ) := fun n => measurable_vn F P n
  refine ⟨period_pos, mT, period_inv dg hg', ?_, v0, fun S => ?_⟩
  · filter_upwards [ae_pos hD] with z hz t
    obtain ⟨Q, Q0, hQ⟩ := periodic_orbit dg hg' hm h1 hr₁ (c_pos hD) hz
    exact period_per dg hg' ⟨Q, Q0, by have := hQ 0; rwa [zero_add, fl_zero hg'] at this⟩ t
  have e0 := one_sub_corr dg hg' hD hf S
  rw [← hV] at v0 e0 ⊢
  have i0 : Integrable (fun z => (rr (fE E g' S z) - rr z) ^ 2) (rL E g) :=
      ((hf.comp_measurePreserving (F.mp S)).sub hf).integrable_sq
  have e1 : ENNReal.ofReal (1 - corrR E g g' S) =
      (∫⁻ z, ENNReal.ofReal ((rr (fE E g' S z) - rr z) ^ 2) ∂rL E g) / ENNReal.ofReal (2 * V) := by
    rw [e0, ENNReal.ofReal_div_of_pos (by positivity), ofReal_integral_eq_lintegral_ofReal i0 (.of_forall fun z => sq_nonneg _)]
  have s1 : (∫⁻ z : Phase E, ENNReal.ofReal ((S - TR g' z) ^ 2 * (2 * ⟪z.1, (z.2 : E)⟫) ^ 2) ∂rL E g) / ENNReal.ofReal (2 * V) =
      disp2 E g g' S := by
    have := slope_sum F P S
    rw [disp2, ← hV, ← scale_sum (V := V) v0 (ρ := rL E g) (f := fun n z => vR g' (n + 1) z * (S / TR g' z - 1) ^ 2)
      (fun n => (mv (n + 1)).mul (((measurable_const.div mT).sub_const 1).pow_const 2)) (a := fun n : ℕ => (2 * π * (n + 1)) ^ 2)
      (fun n => by positivity) fun n => by ring]
    exact congrArg (· / ENNReal.ofReal (2 * V)) this
  have s2 : (∫⁻ z : Phase E,
      ENNReal.ofReal ((S - TR g' z) ^ 4 / 12 * (2 * acq (cod E : ℝ)⁻¹ g' z) ^ 2) ∂rL E g) / ENNReal.ofReal (2 * V) =
      disp4 E g g' S := by
    have := curve_sum F P S
    rw [disp4, ← hV, ← scale_sum (V := V) v0 (ρ := rL E g) (f := fun n z => vR g' (n + 1) z * (S / TR g' z - 1) ^ 4)
      (fun n => (mv (n + 1)).mul (((measurable_const.div mT).sub_const 1).pow_const 4))
      (a := fun n : ℕ => (2 * π * (n + 1)) ^ 4 / 12)
      (fun n => by positivity) fun n => by ring]
    exact congrArg (· / ENNReal.ofReal (2 * V)) this
  obtain ⟨b1, b2⟩ := increment_bounds F P S
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (increment_sum F P hf S).div_const (2 * V)
    rw [← e0] at h
    refine h.congr_fun fun n => ?_
    rw [integral_const_mul, mul_div_mul_left _ _ two_ne_zero]; rfl
  · rw [e1, ← s1]; exact ENNReal.div_le_div_right b1 _
  · rw [e1, ← s1, ← s2, ← ENNReal.add_div]; exact ENNReal.div_le_div_right b2 _
  · rw [← s1]
    have e : ∀ z : Phase E, ENNReal.ofReal ((S - TR g' z) ^ 2 * (2 * ⟪z.1, (z.2 : E)⟫) ^ 2) =
        ENNReal.ofReal 2 * ENNReal.ofReal (2 * (S - TR g' z) ^ 2 * ⟪z.1, (z.2 : E)⟫ ^ 2) := fun z => by
      rw [← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
    simp only [e]
    rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul zero_le_two, ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]

end RTS.LargeRecurrence
