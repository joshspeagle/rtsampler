import RTS.Concentration.UniformStep.UniformMeanRate

/-!
# The radius of the noisy circular orbit is unique (`thm:uniform`)

`orbit_unique`: near `1` the limit map has one fixed point for all refresh levels at once. The theorem on the concentration around this orbit is
`StepUUniform.uniform_one`. -/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.DstarUniform

open Sampler NoisyStep StepMoments LyapunovStep LocalContraction DstarState DstarJoint Existence

/-- Near `1` the fixed point of the limit map is unique, for all refresh levels at once. So `Rs h` in `StepUUniform.uniform_one` is the
radius `R_σ` of `lem:apx-local` and `thm:concentration`. -/
theorem orbit_unique {γn : ℝ} (hγ : 0 < γn) : ∃ r h₁ : ℝ, 0 < r ∧ 0 < h₁ ∧ ∀ h σ σ' T T' R R' : ℝ, 0 < h → h ≤ h₁ →
    σ ^ 2 * h = 2 * γn → σ' ^ 2 * h = 2 * γn → |R - 1| ≤ r → |R' - 1| ≤ r → Fl h σ T (R, 0) = (R, 0) →
    Fl h σ' T' (R', 0) = (R', 0) → R = R' := by
  obtain ⟨t0, t00, -, C, C0, H⟩ := KK_bounds hγ
  obtain ⟨t, ht⟩ : ∃ t, t = min t0 (1 / (2 * (C + 1))) := ⟨_, rfl⟩
  have tp : 0 < t := by rw [ht]; positivity
  have tC : C * t ≤ 1 / 2 := by
    have : t ≤ 1 / (2 * (C + 1)) := by rw [ht]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have key : ∀ h σ T R : ℝ, 0 < h → σ ^ 2 * h = 2 * γn → Fl h σ T (R, 0) = (R, 0) → KK γn h R 0 = 1 := fun h σ T R h0 hs e => by
    have e := congrArg Prod.fst e
    simp only [Fl] at e
    rw [show σ ^ 2 * h ^ 2 = 2 * γn * h by linear_combination h * hs, F1_eq] at e
    have h2 : h ^ 2 * (1 - KK γn h R 0) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (by positivity)
    · linarith
  refine ⟨t, t, tp, tp, fun h σ σ' T T' R R' h0 hh hs hs' hR hR' e e' => ?_⟩
  have := (H t h R 0 R' 0 tp (by rw [ht]; exact min_le_left _ _) h0 hh hR (by simpa using tp.le) hR' (by simpa using tp.le)).2
  rw [key h σ T R h0 hs e, key h σ' T' R' h0 hs' e'] at this
  have h5 : |R - R'| ≤ C * t * |R - R'| := by simpa [abs_sub_comm] using this
  have h6 : |R - R'| ≤ 0 := by nlinarith [abs_nonneg (R - R')]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h6)

end RTS.DstarUniform
