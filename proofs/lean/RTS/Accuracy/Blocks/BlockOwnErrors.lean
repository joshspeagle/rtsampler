import RTS.Accuracy.Blocks.BlockExample

/-!
# The errors of uniform draws from finitely many data (paper: `cor:blocks`)

`uniform_err`: for bounded scores the errors of uniform draws are bounded and have mean zero.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkOwn

open StepExpansion MinibatchBias BatchVar ExplAlgo ExplFull ExplBound NfxBias AlgoTwo AnisoCollapse BlkGeom BlkAlgo
open ChainStep (Pk)
open CutSharp (nv Rb pp Kx BD law_batch)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Submodule ℝ E}

/-! ### Uniform draws -/

section pairs
variable {ι₁ ι₂ : Type*}

variable [Fintype ι₁] [Fintype ι₂] {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ} {ζ₁ : ι₁ → K → K} {ζ₂ : ι₂ → Kᗮ → Kᗮ}

variable [MeasurableSpace E] [BorelSpace E] {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace (J → ι₁ × ι₂)]
  [MeasurableSingletonClass ((J → ι₁ × ι₂) × (J → ι₁ × ι₂))]

omit [Fintype ι₂] [MeasurableSpace E] [BorelSpace E] in
/-- The errors of uniform draws from finitely many data with bounded scores. -/
theorem uniform_err {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nonempty ι₁] {r : ι₁ → F → F}
    (hr : ∀ i, BD (r i)) :
    ∑ _ : ι₁, (Fintype.card ι₁ : ℝ)⁻¹ = 1 ∧ (∀ i, BD (LogisticBias.err r i)) ∧
      ∀ x, ∑ i, (Fintype.card ι₁ : ℝ)⁻¹ • LogisticBias.err r i x = 0 := by
  have N0 : (Fintype.card ι₁ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have bP : BD fun x => ∑ i, r i x := BD.sum fun i _ => hr i
  refine ⟨by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ N0], fun i => ((hr i).smul _).sub bP, fun x => ?_⟩
  simp only [LogisticBias.err, ← smul_sum, smul_sub, sum_sub_distrib, sum_const, card_univ]
  rw [smul_smul, inv_mul_cancel₀ N0, one_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ N0, one_smul, sub_self]

end pairs

end RTS.BlkOwn
