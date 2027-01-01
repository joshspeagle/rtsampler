import RTS.Concentration.UniformStep.FarDriftCosh
import RTS.Concentration.FixedStep.ConditionalStepMean

/-!
# Bounds on mean and second moment in two stages, and the radius at the midpoint (`lem:unif-far`, used for `thm:uniform`)
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.DstarFarDrift

open Sampler NoisyStep DstarNear DstarMoments DstarKick DstarState DstarTurn DstarRadial DstarIncr DstarFar StepMoments

section Bd
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {a b : ℝ}

theorem Bd.fst [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : Ω → ℝ} (h : Bd P X a b) :
    Bd (P.prod P') (fun p => X p.1) a b := by
  refine ⟨h.i1.comp_fst P', h.i2.comp_fst P', ?_, ?_⟩
  · rw [integral_fun_fst (μ := P) (ν := P') X]; simpa using h.mean
  · rw [integral_fun_fst (μ := P) (ν := P') fun ω => X ω ^ 2]; simpa using h.sq

theorem Bd.prod [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {F : Ω × Ω' → ℝ} (mF : Measurable F)
    (bF : ∃ B, ∀ p, |F p| ≤ B) (h : ∀ ω, Bd P' (fun ω' => F (ω, ω')) a b) : Bd (P.prod P') F a b := by
  have i1 : Integrable F (P.prod P') := integrable_bdd mF bF
  have i2 : Integrable (fun p => F p ^ 2) (P.prod P') := by
    refine integrable_bdd (mF.pow_const 2) ?_
    obtain ⟨B, hB⟩ := bF
    exact ⟨B ^ 2, fun p => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB p) 2⟩
  refine ⟨i1, i2, ?_, ?_⟩
  · rw [integral_prod _ i1]
    refine (integral_mono i1.integral_prod_left (integrable_const a) fun ω => (h ω).mean).trans ?_
    simp
  · rw [integral_prod _ i2]
    refine (integral_mono i2.integral_prod_left (integrable_const b) fun ω => (h ω).sq).trans ?_
    simp

end Bd

section fns
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mid_norm {h : ℝ} (h0 : 0 ≤ h) (X : E) (u : Dir E) : ‖X‖ - h / 2 ≤ ‖mid h X u‖ ∧ ‖mid h X u‖ ≤ ‖X‖ + h / 2 := by
  have e : ‖(h / 2) • (u : E)‖ = h / 2 := by rw [norm_smul, unit_dir, mul_one, Real.norm_of_nonneg (by positivity)]
  unfold mid
  constructor
  · have := norm_sub_norm_le X (-((h / 2) • (u : E)))
    rw [sub_neg_eq_add, norm_neg, e] at this; linarith
  · have := norm_add_le X ((h / 2) • (u : E)); rwa [e] at this

end fns

end RTS.DstarFarDrift
