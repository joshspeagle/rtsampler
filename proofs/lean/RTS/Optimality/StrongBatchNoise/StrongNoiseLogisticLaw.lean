import RTS.Optimality.StrongBatchNoise.StrongNoiseLogistic
import RTS.Optimality.StrongBatchNoise.StrongNoiseUnique

/-!
# The unique stationary law for logistic regression with strong noise (paper: `thm:strong-general`)

The hypotheses of `StrnUniq.unique_law` hold for every target of `HypoSize.Target` with the errors `± √D e_j`, in particular for the
posterior of logistic regression with a Gaussian prior.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.StrnInst

open StepExpansion StepBias ChainStep ChainGenerator ChainBounds MinibatchTheorem ExplGrad TavgAlgo CutSharp BatchVar GrowData
  HypoSize StrnAlgo StrnCase
open LogisticBias (score loss)

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type v} [Fintype J] [DecidableEq J] {κ γr γn : ℝ}

variable (J) in
/-- Exactly one stationary law of Algorithm 2 at every small step, for the score `s` with the errors `± √D e_j`. -/
def OneLaw (s : E → E) (κ γr γn : ℝ) : Prop :=
  ∃ (ν : Measure ((J → Ix E) × (J → Ix E))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (wx E)) b) ∧
    ∃ h₂, 0 < h₂ ∧ ∀ h, 0 < h → h ≤ h₂ → ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧
      Stat {0} (Pk s (nB (J := J) (loud J γn axis h)) ν (KB κ fun _ => loud J γn axis h) γr h) μ ∧
      ∀ μ' : Measure (E × E), IsProbabilityMeasure μ' →
        Stat {0} (Pk s (nB (J := J) (loud J γn axis h)) ν (KB κ fun _ => loud J γn axis h) γr h) μ' → μ' = μ

/-- **One stationary law** for every target of `HypoSize.Target`. -/
theorem target [Nontrivial E] {U : E → ℝ} {s : E → E} {η lam : ℝ} (T : Target U s η lam) (g1 : 0 < γr) (g2 : 0 < γn) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) : OneLaw J s κ γr γn := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨ν, hν, h⟩ := batch_law (E := E) (J := J)
  exact ⟨ν, hν, h, StrnUniq.unique_law g1 g2 T.smooth T.grad hs α0 inw κ0 hN wx_pos wx_sum axis_bd axis_mean axis_cov h⟩

/-- **One stationary law** for logistic regression with a Gaussian prior of precision `lam`, for every data set. -/
theorem logistic [Nontrivial E] {I : Type*} [Fintype I] (a : I → E) (y : I → ℝ) {lam : ℝ} (l0 : 0 < lam) (g1 : 0 < γr) (g2 : 0 < γn)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) : OneLaw J (LogisticBias.full (fun i => score (a i) (y i)) lam) κ γr γn :=
  target (logistic_target a y l0) g1 g2 κ0 hN

end RTS.StrnInst
