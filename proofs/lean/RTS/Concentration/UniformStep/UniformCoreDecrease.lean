import RTS.Concentration.UniformStep.UniformObservables
import RTS.Concentration.UniformStep.FlowLyapunovNoLog

/-!
# The mean of a function of two variables, and the length of one noisy step (`lem:unif-core`, used for `thm:uniform`)
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.DstarCore

open Sampler NoisyStep DstarNear StepMoments LyapunovStep DstarState DstarObs DstarFlow

/-- The mean of a smooth function of two variables that are near `a` and `b`. -/
theorem near_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ} {a b ε C l m : ℝ}
    {K K' : ℕ → ℝ} {V : ℝ × ℝ → ℝ} (hf : Near P ε K f a) (hg : Near P ε K' g b) (mV : Measurable V) (ε0 : 0 ≤ ε)
    (hl : |l| ≤ C) (hm : |m| ≤ C)
    (h : ∀ ω, |V (f ω, g ω) - V (a, b) - (l * (f ω - a) + m * (g ω - b))| ≤ C * ((f ω - a) ^ 2 + (g ω - b) ^ 2)) :
    ∫ ω, V (f ω, g ω) ∂P ≤ V (a, b) + C * (|K 0| + |K' 0| + |K 1| + |K' 1|) * ε := by
  have C0 := (abs_nonneg _).trans hl
  have i1 : Integrable (fun ω => f ω - a) P := hf.integrable.sub (integrable_const _)
  have i2 : Integrable (fun ω => g ω - b) P := hg.integrable.sub (integrable_const _)
  have i1' : Integrable (fun ω => l * (f ω - a)) P := i1.const_mul _
  have i2' : Integrable (fun ω => m * (g ω - b)) P := i2.const_mul _
  have q1 := hf.integrable_pow 2
  have q2 := hg.integrable_pow 2
  have iq : Integrable (fun ω => C * ((f ω - a) ^ 2 + (g ω - b) ^ 2)) P := (q1.add q2).const_mul _
  have il : Integrable (fun ω => l * (f ω - a) + m * (g ω - b)) P := i1'.add i2'
  have ic : Integrable (fun ω => V (a, b) + (l * (f ω - a) + m * (g ω - b))) P := (integrable_const _).add il
  have ir : Integrable (fun ω => V (a, b) + (l * (f ω - a) + m * (g ω - b)) + C * ((f ω - a) ^ 2 + (g ω - b) ^ 2)) P :=
    ic.add iq
  have mf := hf.meas
  have mg := hg.meas
  have mVf : Measurable fun ω => V (f ω, g ω) := mV.comp (mf.prodMk mg)
  have iV : Integrable (fun ω => V (f ω, g ω)) P := by
    have il' : Integrable (fun ω => ‖V (a, b) + (l * (f ω - a) + m * (g ω - b))‖ + C * ((f ω - a) ^ 2 + (g ω - b) ^ 2)) P :=
      ic.norm.add iq
    refine il'.mono' mVf.aestronglyMeasurable (.of_forall fun ω => ?_)
    have h1 := h ω
    have h2 := abs_add_le (V (f ω, g ω) - V (a, b) - (l * (f ω - a) + m * (g ω - b)))
      (V (a, b) + (l * (f ω - a) + m * (g ω - b)))
    rw [show V (f ω, g ω) - V (a, b) - (l * (f ω - a) + m * (g ω - b)) + (V (a, b) + (l * (f ω - a) + m * (g ω - b))) =
      V (f ω, g ω) by ring] at h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith
  calc ∫ ω, V (f ω, g ω) ∂P ≤
        ∫ ω, (V (a, b) + (l * (f ω - a) + m * (g ω - b)) + C * ((f ω - a) ^ 2 + (g ω - b) ^ 2)) ∂P :=
        integral_mono iV ir fun ω => by have := (abs_le.mp (h ω)).2; simp only; linarith
    _ = V (a, b) + (l * (∫ ω, f ω ∂P - a) + m * (∫ ω, g ω ∂P - b)) +
        C * (∫ ω, (f ω - a) ^ 2 ∂P + ∫ ω, (g ω - b) ^ 2 ∂P) := by
        rw [integral_add ic iq, integral_add (integrable_const _) il, integral_add i1' i2', integral_const_mul,
          integral_const_mul, integral_const_mul, integral_add q1 q2, integral_sub hf.integrable (integrable_const _),
          integral_sub hg.integrable (integrable_const _)]; simp
    _ ≤ _ := by
        have d1 : |∫ ω, f ω ∂P - a| ≤ |K 0| * ε := hf.mean.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
        have d2 : |∫ ω, g ω ∂P - b| ≤ |K' 0| * ε := hg.mean.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
        have d3 := hf.sq_le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
        have d4 := hg.sq_le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
        have u1 := mul_le_mul hl d1 (abs_nonneg _) C0
        have u2 := mul_le_mul hm d2 (abs_nonneg _) C0
        rw [← abs_mul] at u1 u2
        have u3 := mul_le_mul_of_nonneg_left (add_le_add d3 d4) C0
        linarith [le_abs_self (l * (∫ ω, f ω ∂P - a)), le_abs_self (m * (∫ ω, g ω ∂P - b))]

theorem step_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h σ d κ ν : ℝ} (h0 : 0 ≤ h)
    (s : E × Dir E) (ω : E × E) : ‖(step h σ d κ ν s ω).1 - s.1‖ ≤ h := by
  have e : (step h σ d κ ν s ω).1 - s.1 = (h / 2) • ((s.2 : E) + (dirK h σ d κ s.1 s.2 ω.1 : E)) := by
    simp only [step, mid]; module
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  have := norm_add_le (s.2 : E) (dirK h σ d κ s.1 s.2 ω.1 : E)
  rw [unit_dir, unit_dir] at this
  nlinarith

end RTS.DstarCore
