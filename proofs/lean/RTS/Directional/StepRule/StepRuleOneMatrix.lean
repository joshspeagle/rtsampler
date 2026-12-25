import RTS.Directional.NoiseLimit.NoiseLimitMatrix
import RTS.Directional.StepRule.StepRuleStatement

/-!
# The limit of the algorithm is one matrix (paper: `thm:step-rule`)

`HalvesRule.step_rule` gives the limit of the second moment of each linear function of the position. By `NfxForm.law_matrix` one
symmetric matrix `S` gives all these limits, and every entry of the matrix of second moments converges geometrically to the
entry of `S`.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.DampCov RTS.DampLimit RTS.NoiseLimit RTS.HalvesRule
open scoped RealInnerProductSpace

namespace RTS.NfxRule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {γ : ℝ}

/-- **`thm:step-rule` with one matrix `S`**, the limit of the second moments of `x - m` under the algorithm from every start. The
matrix `I` is the inverse of `H`. The bounds and the interval of steps are those of `HalvesRule.step_rule`. -/
theorem step_rule (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧
      (∀ h, 0 < h → (∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) → ∃ S : E →L[ℝ] E, (∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) ∧
        (∀ X, Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k x y,
          |∫ z, ⟪x, z.1 - m⟫ * ⟪y, z.1 - m⟫ ∂run J w ξ H m h γ X k - ⟪x, S y⟫| ≤ C * ρ ^ k * (⟪x, I x⟫ + ⟪y, I y⟫)) ∧
        (∀ u, 0.514 * ⟪u, I u⟫ ≤ ⟪u, S u⟫ ∧
          ⟪u, S u⟫ ≤ max 1.485 (1 + 0.944 * (exc J w ξ h / tanh (γ * h / 2))) * ⟪u, I u⟫) ∧
        (Rule J w ξ γ h → ∀ u, 0.841 * ⟪u, I u⟫ ≤ ⟪u, S u⟫ ∧ ⟪u, S u⟫ ≤ 1.146 * ⟪u, I u⟫)) ∧
      (0 < tr w ξ → ∃ hmax, 0 < hmax ∧ ∀ h, 0 < h → (Rule J w ξ γ h ↔ h ≤ hmax)) := by
  obtain ⟨I, hI, a, b⟩ := HalvesRule.step_rule (m := m) (J := J) w0 w1 hξ hN sH posH hγ
  refine ⟨I, hI, fun h h0 hH => ?_, b⟩
  obtain ⟨G, conv, b1, b2⟩ := a h h0 hH
  have P := (half_batch (J := J) (h := h) w0 w1 hξ hN).pair (ω := 3 / 2) (by norm_num)
  have conv' : ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k u,
      |∫ z, ⟪u, z.1 - m⟫ ^ 2 ∂law2 J w ξ (3 / 2) H m h γ X k - G u| ≤ C * ρ ^ k * ⟪u, I u⟫ := fun X hX => by
    obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := conv X hX
    exact ⟨C, ρ, C0, ρ0, ρ1, fun n u => by rw [← run_eq hN]; exact k n u⟩
  obtain ⟨S, sS, dS, cS⟩ := NfxForm.law_matrix (J := I) (G := G) P.p0 P.p1 conv'
  refine ⟨S, sS, fun X hX => ?_, fun u => by rw [dS]; exact b1 u, fun r u => by rw [dS]; exact b2 r u⟩
  obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := cS X hX
  exact ⟨C, ρ, C0, ρ0, ρ1, fun n x y => by rw [run_eq hN]; exact k n x y⟩

end RTS.NfxRule
