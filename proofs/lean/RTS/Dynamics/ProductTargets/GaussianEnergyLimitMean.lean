import RTS.Basics.Metropolis.AcceptanceOfSum
import RTS.Dynamics.Step.RayTracer

/-!
# The mean of a Gaussian limit of energy errors (paper: `thm:product`)

The fluctuation relation holds for the energy error of every palindromic trajectory and passes to limits in law. A Gaussian
limit `N(b, σ²)` therefore has `b = σ²/2`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal

namespace RTS.FluctLimit

open Acceptance

/-- The relation in a bounded form. -/
theorem fluct_iff (μ : Measure ℝ) : Fluct μ ↔ ∀ f : ℝ → ℝ≥0∞, Measurable f →
    ∫⁻ x, f (-x) * ENNReal.ofReal (min 1 (exp (-x))) ∂μ = ∫⁻ x, f x * ENNReal.ofReal (min 1 (exp (-x))) ∂μ := by
  have key : ∀ x : ℝ, ENNReal.ofReal (min 1 (exp (- -x))) * ENNReal.ofReal (exp (-x)) = ENNReal.ofReal (min 1 (exp (-x))) :=
    fun x => by
      rw [← ENNReal.ofReal_mul (le_min zero_le_one (exp_pos _).le), mul_comm, mul_min_of_nonneg _ _ (exp_pos _).le, mul_one,
        ← exp_add, min_comm]
      simp
  constructor
  · intro h f hf
    have := h (fun x => f x * ENNReal.ofReal (min 1 (exp (-x)))) (by fun_prop)
    rw [← this]
    refine lintegral_congr fun x => ?_
    rw [mul_assoc, key]
  · intro h f hf
    have e : ∀ x : ℝ, ENNReal.ofReal (min 1 (exp (-x))) * (ENNReal.ofReal (min 1 (exp (-x))))⁻¹ = 1 := fun x =>
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (lt_min one_pos (exp_pos _))).ne' ENNReal.ofReal_ne_top
    have := h (fun x => f x * (ENNReal.ofReal (min 1 (exp (-x))))⁻¹) (by fun_prop)
    have a : ∀ x : ℝ, f x * (ENNReal.ofReal (min 1 (exp (-x))))⁻¹ * ENNReal.ofReal (min 1 (exp (-x))) = f x := fun x => by
      rw [mul_assoc, mul_comm (_⁻¹), e, mul_one]
    simp only [a] at this
    rw [← this]
    refine lintegral_congr fun x => ?_
    rw [← key x, mul_assoc, ← mul_assoc (_⁻¹), mul_comm (_⁻¹), e, one_mul]

/-- The relation passes to limits in law. -/
theorem fluct_limit {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} (h : ∀ n, Fluct (μ n : Measure ℝ))
    (t : Tendsto μ atTop (𝓝 ν)) : Fluct (ν : Measure ℝ) := by
  let m : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (min 1 (exp (-x)))
  have mm : Measurable m := by fun_prop
  have m1 : ∀ x, m x ≤ 1 := fun x => by
    simp only [m]; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have fin : IsFiniteMeasure ((ν : Measure ℝ).withDensity m) := isFiniteMeasure_withDensity (by
    refine ((lintegral_mono m1).trans_lt ?_).ne
    simp)
  have key : ((ν : Measure ℝ).withDensity m).map (fun x => -x) = (ν : Measure ℝ).withDensity m := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
    have mf : Measurable fun x => (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
    have mn : Measurable fun x => (f (-x) : ℝ≥0∞) := mf.comp measurable_neg
    rw [lintegral_map mf measurable_neg, lintegral_withDensity_eq_lintegral_mul _ mm mn,
      lintegral_withDensity_eq_lintegral_mul _ mm mf]
    -- bounded continuous test functions
    have cm : Continuous fun x : ℝ => (min 1 (exp (-x))).toNNReal := by fun_prop
    have b1 : ∀ x : ℝ, (min 1 (exp (-x))).toNNReal ≤ 1 := fun x => by
      rw [← Real.toNNReal_one]; exact Real.toNNReal_le_toNNReal (min_le_left _ _)
    let mb : BoundedContinuousFunction ℝ NNReal := BoundedContinuousFunction.mkOfBound ⟨_, cm⟩ 1 fun x y => by
      rw [NNReal.dist_eq, ContinuousMap.coe_mk, abs_le]
      have hx : ((min 1 (exp (-x))).toNNReal : ℝ) ≤ 1 := by exact_mod_cast b1 x
      have hy : ((min 1 (exp (-y))).toNNReal : ℝ) ≤ 1 := by exact_mod_cast b1 y
      have hx0 := (min 1 (exp (-x))).toNNReal.coe_nonneg
      have hy0 := (min 1 (exp (-y))).toNNReal.coe_nonneg
      constructor <;> linarith
    let fr : BoundedContinuousFunction ℝ NNReal := f.compContinuous ⟨fun x => -x, continuous_neg⟩
    have T := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp t
    have A := T (mb * fr)
    have B := T (mb * f)
    have e : ∀ n, ∫⁻ x, ((mb * fr) x : ℝ≥0∞) ∂(μ n : Measure ℝ) = ∫⁻ x, ((mb * f) x : ℝ≥0∞) ∂(μ n : Measure ℝ) := fun n => by
      have := (fluct_iff _).mp (h n) (fun x => (f x : ℝ≥0∞)) mf
      convert this using 2 <;> · funext x; rw [mul_comm]; rfl
    simp only [e] at A
    have := tendsto_nhds_unique A B
    convert this using 2 <;> · funext x; rfl
  refine (fluct_iff _).mpr fun f hf => ?_
  have a : ∫⁻ x, f x ∂((ν : Measure ℝ).withDensity m).map (fun x => -x) = ∫⁻ x, f x ∂(ν : Measure ℝ).withDensity m := by rw [key]
  have mn : Measurable fun x => f (-x) := hf.comp measurable_neg
  rw [lintegral_map hf measurable_neg, lintegral_withDensity_eq_lintegral_mul _ mm mn,
    lintegral_withDensity_eq_lintegral_mul _ mm hf] at a
  convert a using 2 <;> · funext x; rw [mul_comm]; rfl

/-- A Gaussian law with the relation has mean `σ²/2`. -/
theorem gauss_mean {b : ℝ} {v : NNReal} (h : Fluct (gaussianReal b v)) : b = v / 2 := by
  have a := h (fun _ => 1) measurable_const
  simp only [one_mul, lintegral_one, measure_univ] at a
  have c := mgf_gaussianReal (p := gaussianReal b v) (X := id) (μ := b) (v := v) HasLaw.id (-1)
  have i := integrable_exp_mul_gaussianReal (μ := b) (v := v) (-1)
  rw [mgf] at c
  simp only [id, neg_one_mul] at c i
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => (exp_pos _).le), c, ENNReal.ofReal_eq_one, exp_eq_one_iff] at a
  linarith

section

open Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] {B : Type*} [MeasurableSpace B] {g : B → E → E} {L : E → ℝ}

/-- The energy error of a palindromic list of moves satisfies the relation. -/
theorem fluct_energy (hg : Measurable fun p : E × B => g p.2 p.1) (hL : Measurable L) {l : List (Sub × B)} (hl : l.reverse = l) :
    Fluct ((rho L).map (energy L g l)) := by
  intro f hf
  obtain ⟨a, b⟩ := measurable_run' hg l
  have hW : Measurable (energy L g l) := by unfold energy; fun_prop
  rw [lintegral_map (by fun_prop) hW, lintegral_map hf hW]
  have r : ∀ z, energy L g l (Sampler.flip (run g l z)) = -energy L g l z := fun z => by
    have h1 := run_reverse g l z
    have h2 := tot_reverse g l z
    rw [hl] at h1 h2
    rw [energy, h1, h2, energy]; simp only [Sampler.flip]; ring
  have := lintegral_energy hg hL l (f := fun z => f (energy L g l (Sampler.flip z))) (hf.comp (hW.comp measurable_flip))
  simp only [r] at this
  rw [this]
  exact (flip_rho (L := L)).lintegral_comp (hf.comp hW)

end

end RTS.FluctLimit
