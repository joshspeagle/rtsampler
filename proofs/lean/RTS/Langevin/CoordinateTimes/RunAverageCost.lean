import RTS.Langevin.CoordinateTimes.RunAverageVariance
import RTS.Concentration.FixedStep.ConcentrationSequences
import RTS.Concentration.Coordinates.CoordinatesToLangevin
import RTS.Concentration.UTurn.SquaredCoordinateFlow

/-!
# The variance of the average over a run (paper: `thm:chain-times`(v))

* `start_times`: from every start that is invariant under rotations and has `E exp(2|X|) ≤ A`, the variance of the average of
  `n` records times `n` is within `ε + C/n` of `R` times the integrated autocorrelation time of the limit linear chain.
* `gstart`: the start `x ~ N(0, I_D)` with a uniform direction.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.IatAttain

open Sampler NoisyStep StepNoise StepMoments StepDrift Existence CoordPath CoordNoisy LangevinLimit IatNear IatLag IatCorr IatRun

variable {γn γr : ℝ}

/-- **`thm:chain-times`(v).** -/
theorem start_times (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∃ C₀, 0 ≤ C₀ ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 →
    ∃ R, 0 < R ∧ |R - 1| ≤ C₀ * h ∧ Fl h σ T (R, 0) = (R, 0) ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω)
      [IsProbabilityMeasure Q] (w : ℕ × Fin 2 → Ω → ℝ), LinChain.Noise w Q → ∀ A ε : ℝ, 0 < A → 0 < ε →
      ∃ D₀ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ →
        ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Inv μ →
          ∫⁻ s, ENNReal.ofReal (exp (2 * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal A → ∀ e : E, ‖e‖ = 1 →
            (∀ i, ∫ p, coord h σ d κ ν e i p ∂μ.prod (seqL (NL E)) = 0) ∧ ∀ n : ℕ, n ≠ 0 →
              |n * Var[fun p => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, coord h σ d κ ν e i p; μ.prod (seqL (NL E))] -
                R * iat (acf Q w h σ T R fun x => x)| ≤ ε + C / n := by
  obtain ⟨h0, h00, C₀, C₀0, HS⟩ := setup hγ hr
  refine ⟨h0, h00, C₀, C₀0, fun h σ T S hh => ?_⟩
  obtain ⟨R, H, HR⟩ := HS h σ T S hh
  refine ⟨R, H.hR, HR, H.fix, fun Ω _ Q _ w hw A ε hA hε => ?_⟩
  have a : acf Q w h σ T R (fun x => x) = fun k => (LimitLinear.M h σ T R ^ k) 0 0 :=
    funext fun k => acf_eq H.h0 H.hσ H.hT H.hR H.fix hw k
  rw [a]
  exact run_var H hA hε

section start

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The start `x ~ N(0, I_D)` with a uniform direction that is independent of `x`. The first component is `x/√D`. -/
noncomputable def gstart : Measure (E × Dir E) :=
  ((stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y).prod (unif E)

theorem meas_scale : Measurable fun y : E => (√(Module.finrank ℝ E : ℝ))⁻¹ • y := by fun_prop

theorem gstart_prob [Nontrivial E] : IsProbabilityMeasure (gstart E) := by
  haveI : IsProbabilityMeasure ((stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y) :=
    (Measure.isProbabilityMeasure_map_iff (meas_scale E).aemeasurable).mpr inferInstance
  unfold gstart
  infer_instance

theorem gstart_inv [Nontrivial E] : Inv (gstart E) := fun g => by
  haveI : IsProbabilityMeasure ((stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y) :=
    (Measure.isProbabilityMeasure_map_iff (meas_scale E).aemeasurable).mpr inferInstance
  have mg : Measurable (g : E → E) := g.continuous.measurable
  have mr : Measurable (rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have e1 : ((stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y).map g =
      (stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y := by
    conv_rhs => rw [← stdGaussian_map g]
    rw [Measure.map_map mg (meas_scale E), Measure.map_map (meas_scale E) mg]
    congr 1
    funext y
    exact g.map_smul _ y
  have e2 : (rotS g : E × Dir E → E × Dir E) = Prod.map g (rotD g) := rfl
  unfold gstart
  rw [e2, ← Measure.map_prod_map _ _ mg mr, e1, LargeSquare.unif_rot]

/-- `E exp(2|x|/√D)` is bounded uniformly in the dimension. -/
theorem gstart_exp [Nontrivial E] (h16 : 16 ≤ Module.finrank ℝ E) :
    ∫⁻ s, ENNReal.ofReal (exp (2 * ‖s.1‖)) ∂gstart E ≤ ENNReal.ofReal (exp 2 * (6 * exp 4)) := by
  obtain ⟨d, hd⟩ : ∃ d, d = √(Module.finrank ℝ E : ℝ) := ⟨_, rfl⟩
  have hD : d ^ 2 = Module.finrank ℝ E := by rw [hd]; exact sq_sqrt (Nat.cast_nonneg _)
  have d1 : 1 ≤ d := by
    rw [hd]; refine le_sqrt_of_sq_le ?_
    have : (16 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast h16
    linarith
  have d0 : 0 < d := by linarith
  haveI : IsProbabilityMeasure ((stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y) :=
    (Measure.isProbabilityMeasure_map_iff (meas_scale E).aemeasurable).mpr inferInstance
  have mf : Measurable fun x : E => ENNReal.ofReal (exp (2 * ‖x‖)) :=
    (measurable_exp.comp (measurable_norm.const_mul 2)).ennreal_ofReal
  have t := lintegral_map (μ := gstart E) mf measurable_fst
  have fs : (gstart E).map Prod.fst = (stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y := by
    unfold gstart; rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [fs, lintegral_map mf (meas_scale E), ← hd] at t
  rw [← t]
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  have J := lintegral_J3 (E := E) (d := d) d0.le hD h16 hu hu
  have mJ := measurable_J3 (E := E) d u u
  have pt : ∀ y : E, ENNReal.ofReal (exp (2 * ‖d⁻¹ • y‖)) ≤ ENNReal.ofReal (exp 2) * ENNReal.ofReal (J3 d u u y) := fun y => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have n1 : ‖d⁻¹ • y‖ ^ 2 ≤ 1 + |Yn d y| := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg d0.le, mul_pow]
      have y1 : d⁻¹ ^ 2 * ‖y‖ ^ 2 = 1 + Yn d y / d := by unfold Yn; field_simp; ring
      rw [y1]
      have : Yn d y / d ≤ |Yn d y| := by
        refine (div_le_div_of_nonneg_right (le_abs_self _) d0.le).trans (div_le_self (abs_nonneg _) d1)
      linarith
    have n2 : 2 * ‖d⁻¹ • y‖ ≤ 2 + |Yn d y| := by nlinarith [sq_nonneg (‖d⁻¹ • y‖ - 1)]
    calc exp (2 * ‖d⁻¹ • y‖) ≤ exp (2 + |Yn d y|) := exp_le_exp.mpr n2
      _ = exp 2 * exp |Yn d y| := exp_add _ _
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        unfold J3
        linarith [exp_pos |⟪u, y⟫|]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_const_mul _ mJ.ennreal_ofReal, ENNReal.ofReal_mul (exp_pos _).le]
  exact mul_le_mul_right J _

end start

end RTS.IatAttain
