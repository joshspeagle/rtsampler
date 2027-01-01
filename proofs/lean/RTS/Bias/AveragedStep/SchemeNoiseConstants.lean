import RTS.Bias.AveragedStep.NoiseSource
import RTS.Dynamics.LinearLangevin.SplittingConstants

/-!
# The noise constants of a sequence of steps (paper: `res:schemes`)

`kap 0 l` is the constant `κ` of the word `l` in `AvgSource.word_noise`, `kgam l` is the constant of the noise friction, and `nev l` is the
number of score evaluations.

* `kap_append`, `kgam_append`: `κ` is additive over steps with equal drift arc and kick arc, and the constant of the noise friction is
  additive over all words.
* `dsum_append`, `ksum_append`: the drift arcs and the kick arcs of two words add up.
* `const_dkd`: the constants of one DKD step.
* `kgam_step`: what one more step adds if the steps are DKD or KDK and two KDK steps in a row share an evaluation.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.AvgSchemes

open Sampler AvgStep AvgSource FlowSteps Finset

/-! ### Two words in a row -/

theorem kap_append (Δ : ℝ) (l l' : List (Sub × ℝ)) :
    kap Δ (l ++ l') = kap Δ l + kap (Δ + dsum (sub l) - ksum (sub l)) l' := by
  induction l generalizing Δ with
  | nil => simp [kap, sub, dsum, ksum]
  | cons m l ih =>
    obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m
    · simp only [List.cons_append, kap, ih]
      congr 2
      simp only [sub, List.map, dsum, ksum]; ring
    · simp only [List.cons_append, kap, ih, add_assoc]
      congr 3
      simp only [sub, List.map, dsum, ksum]; ring

theorem dsum_append (l l' : List Sub) : dsum (l ++ l') = dsum l + dsum l' := by
  induction l with
  | nil => simp [dsum]
  | cons m l ih => cases m <;> simp only [List.cons_append, dsum, ih, add_assoc]

theorem ksum_append (l l' : List Sub) : ksum (l ++ l') = ksum l + ksum l' := by
  induction l with
  | nil => simp [ksum]
  | cons m l ih => cases m <;> simp only [List.cons_append, ksum, ih, add_assoc]

/-! ### Constants of the noise friction and the number of evaluations -/

/-- The noise friction constant `∑ ν_e²`. -/
noncomputable def kgam : List (Sub × ℝ) → ℝ
  | [] => 0
  | (.drift _, _) :: l => kgam l
  | (.kick a, r) :: l => (a * r) ^ 2 + kgam l

/-- The number of kicks, which is the number of score evaluations. -/
def nev : List (Sub × ℝ) → ℕ
  | [] => 0
  | (.drift _, _) :: l => nev l
  | (.kick _, _) :: l => 1 + nev l

theorem kgam_append (l l' : List (Sub × ℝ)) : kgam (l ++ l') = kgam l + kgam l' := by
  induction l with
  | nil => simp [kgam]
  | cons m l ih =>
    obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m <;> simp only [List.cons_append, kgam, ih, add_assoc]

/-! ### One KDK and one DKD step -/

/-- One KDK step with independent noise in its two half-kicks. -/
noncomputable def kdk : List (Sub × ℝ) := [(.kick (1 / 2), 1), (.drift 1, 1), (.kick (1 / 2), 1)]

theorem const_dkd : kap 0 (dkd 1) = 1 ∧ kgam (dkd 1) = 1 ∧ nev (dkd 1) = 1 ∧ dsum (sub (dkd 1)) = 1 ∧
    ksum (sub (dkd 1)) = 1 := by
  refine ⟨kap_dkd, ?_, ?_, ?_, ?_⟩ <;> simp [kgam, nev, sub, dkd, DKD, dsum, ksum] <;> norm_num

/-! ### Random choice of the step -/

/-- The word of a trajectory whose steps are DKD (`true`) or KDK (`false`). The first argument says that the closing
half-kick of a KDK step is still to be done. Two KDK steps in a row share the evaluation at their common position. -/
noncomputable def rword : Bool → List Bool → List (Sub × ℝ)
  | false, [] => []
  | true, [] => [(.kick (1 / 2), 1)]
  | false, true :: l => dkd 1 ++ rword false l
  | false, false :: l => (.kick (1 / 2), 1) :: (.drift 1, 1) :: rword true l
  | true, true :: l => (.kick (1 / 2), 1) :: (dkd 1 ++ rword false l)
  | true, false :: l => (.kick 1, 1) :: (.drift 1, 1) :: rword true l

theorem kgam_step (l : List Bool) :
    kgam (rword false (true :: l)) = 1 + kgam (rword false l) ∧
    kgam (rword false (false :: l)) = 1 / 4 + kgam (rword true l) ∧
    kgam (rword true (true :: l)) = 5 / 4 + kgam (rword false l) ∧
    kgam (rword true (false :: l)) = 1 + kgam (rword true l) := by
  obtain ⟨-, a, -, -, -⟩ := const_dkd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rword, kgam_append, a]
  · rw [rword, kgam, kgam]; norm_num
  · rw [rword, kgam, kgam_append, a]; norm_num; ring
  · rw [rword, kgam, kgam]; norm_num

end RTS.AvgSchemes
