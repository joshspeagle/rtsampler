import RTS.Concentration.UniformStep.RadialLyapunov
import RTS.Concentration.UniformStep.UniformStepNearLimit

/-!
# Bounds on mean and second moment for the increment of the radial Lyapunov function (`lem:unif-far`, used for `thm:uniform`)
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.DstarIncr

open Sampler NoisyStep DstarNear DstarMoments DstarKick DstarState DstarTurn DstarRadial

/-! ### Random variables with a bound on mean and second moment -/

/-- `X` and `X²` are integrable, with integrals at most `a` and `b`. -/
structure Bd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (a b : ℝ) : Prop where
  i1 : Integrable X P
  i2 : Integrable (fun ω => X ω ^ 2) P
  mean : ∫ ω, X ω ∂P ≤ a
  sq : ∫ ω, X ω ^ 2 ∂P ≤ b

section Bd
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {a b a' b' : ℝ}

theorem Bd.mono (h : Bd P X a b) (ha : a ≤ a') (hb : b ≤ b') : Bd P X a' b' :=
  ⟨h.i1, h.i2, h.mean.trans ha, h.sq.trans hb⟩

theorem Bd.add (h : Bd P X a b) (h' : Bd P Y a' b') : Bd P (fun ω => X ω + Y ω) (a + a') (2 * (b + b')) := by
  have i : Integrable (fun ω => 2 * (X ω ^ 2 + Y ω ^ 2)) P := (h.i2.add h'.i2).const_mul 2
  have le : ∀ ω, (X ω + Y ω) ^ 2 ≤ 2 * (X ω ^ 2 + Y ω ^ 2) := fun ω => by nlinarith [sq_nonneg (X ω - Y ω)]
  have i2 : Integrable (fun ω => (X ω + Y ω) ^ 2) P := by
    refine i.mono' ((h.i1.add h'.i1).aestronglyMeasurable.pow 2) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact le ω
  refine ⟨h.i1.add h'.i1, i2, ?_, ?_⟩
  · rw [integral_add h.i1 h'.i1]; exact add_le_add h.mean h'.mean
  · calc ∫ ω, (X ω + Y ω) ^ 2 ∂P ≤ ∫ ω, 2 * (X ω ^ 2 + Y ω ^ 2) ∂P := integral_mono i2 i le
      _ = 2 * (∫ ω, X ω ^ 2 ∂P + ∫ ω, Y ω ^ 2 ∂P) := by rw [integral_const_mul, integral_add h.i2 h'.i2]
      _ ≤ _ := by gcongr; exacts [h.sq, h'.sq]

theorem Bd.const [IsProbabilityMeasure P] (k : ℝ) : Bd P (fun _ => k) k (k ^ 2) :=
  ⟨integrable_const _, integrable_const _, by simp, by simp⟩

end Bd

/-! ### Gaussian moments -/

section gauss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℝ}

theorem norm_sq_Yn (hd : 0 < d) (ζ : E) : ‖ζ‖ ^ 2 = d ^ 2 + d * StepNoise.Yn d ζ := by
  unfold StepNoise.Yn; field_simp; ring

end gauss

end RTS.DstarIncr
