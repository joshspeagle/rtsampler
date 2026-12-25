import RTS.Directional.MiniBatchBias.MiniBatchTorusSpace

/-!
# The full-gradient chain as a case of the mini-batch theorem (paper: `thm:minibatch`)

One batch without noise and without damping satisfies the assumptions, and its noise term is zero, so the
coefficient `-∫ T0 φ` is the bias of the full-gradient chain.
-/

open MeasureTheory Measure Real
open scoped RealInnerProductSpace ContDiff

namespace RTS.FullGradient

open MinibatchTheorem BiasFormula BiasTerm StepExpansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem batch (Γ : Set E) : Batch Γ (fun (_ : Unit) (_ : E) => (0 : E)) (fun _ _ => 0) (dirac ())
    (fun _ _ _ => 1) (fun _ => 0) 1 0 where
  h0 := one_pos
  R0 := le_rfl
  sn := fun _ => contDiff_const
  sS := fun _ => contDiff_const
  dn := fun _ k x => by simp [show (fun _ : E => (0 : E)) = 0 from rfl]
  dS := fun _ k x => by simp [show (fun _ : E => (0 : E →L[ℝ] E)) = 0 from rfl]
  pn := fun _ _ _ _ => rfl
  pS := fun _ _ _ _ => rfl
  pK := fun _ _ _ _ _ => rfl
  mean := fun _ => by simp
  cov := fun _ _ => by simp
  damp := fun h _ _ _ _ => by simp
  lipK := fun h _ x y => by simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem noiseTerm_zero (s : E → E) (φ : E × E → ℝ) (z : E × E) :
    noiseTerm s (fun (_ : Unit) (_ : E) => (0 : E)) (fun _ _ => 0) (dirac ()) φ z = 0 := by
  have z0 : ∀ ψ : E × E → ℝ, along (nf (fun (_ : Unit) (_ : E) => (0 : E)) ()) ψ = fun _ => 0 := fun ψ => by
    funext y
    simp only [along, nf]
    exact map_zero _
  have e : ((0 : E), (0 : E)) = 0 := rfl
  simp [noiseTerm, z0, e]

end RTS.FullGradient
