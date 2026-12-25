import RTS.Directional.MiniBatchBias.MiniBatchOnePoisson

/-!
# Two step sizes instead of one (paper: `thm:minibatch` and `thm:models`)

`NfxBias.Order2` says that the mean of `f` under every stationary law of the step `h` is `E f + b h² + O(h³)`. Two runs with the
steps `h` and `h / 2` therefore give an estimate of `E f` whose error is of order `h³`, and an estimate of the bias of each run.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.MdlRunRich

open StepBias NfxBias

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {Γ : Set E} {pr : Measure E} {k : ℝ → Kernel (E × E) (E × E)} {h₁ b : ℝ} {f : E → ℝ}

/-- **Extrapolation.** Let `μ` and `μ'` be stationary laws of the steps `h` and `h / 2`. Then `(4 E_{μ'} f - E_μ f) / 3` differs
from `E f` by at most a constant times `h³`, and `4 / 3 (E_μ f - E_{μ'} f)` differs from the bias `b h²` of the step `h` by at most
a constant times `h³`. The constants do not depend on `h`, and `b` need not be known. -/
theorem richardson (H : Order2 Γ pr k h₁ f b) : ∃ D, 0 ≤ D ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ μ μ' : Measure (E × E),
    IsProbabilityMeasure μ → Stat Γ (k h) μ → IsProbabilityMeasure μ' → Stat Γ (k (h / 2)) μ' →
    |(4 * ∫ z, f z.1 ∂μ' - ∫ z, f z.1 ∂μ) / 3 - ∫ x, f x ∂pr| ≤ D * h ^ 3 ∧
    |4 / 3 * (∫ z, f z.1 ∂μ - ∫ z, f z.1 ∂μ') - h ^ 2 * b| ≤ 3 * D * h ^ 3 := by
  obtain ⟨D, D0, hD⟩ := H
  refine ⟨D / 2, by positivity, fun h h0 hh μ μ' pμ sμ pμ' sμ' => ?_⟩
  have a := (hD h h0 hh μ pμ sμ).2
  have a' := (hD (h / 2) (half_pos h0) ((half_le_self h0.le).trans hh) μ' pμ' sμ').2
  rw [abs_le] at a a'
  have e : D * (h / 2) ^ 3 = D * h ^ 3 / 8 := by ring
  have e2 : (h / 2) ^ 2 * b = h ^ 2 * b / 4 := by ring
  rw [e, e2] at a'
  constructor
  · rw [abs_le]; constructor <;> linarith [a.1, a.2, a'.1, a'.2]
  · rw [abs_le]; constructor <;> linarith [a.1, a.2, a'.1, a'.2]

end RTS.MdlRunRich
