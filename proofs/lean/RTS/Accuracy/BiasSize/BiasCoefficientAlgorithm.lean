import RTS.Accuracy.BiasSize.BiasCoefficientBound
import RTS.Accuracy.Contraction.LogisticContraction

/-!
# Test functions for the bias coefficient on strongly log-concave targets (paper: `prop:bias-size`)

`mean_fn`, `var_fn`: the test functions `⟨e, x⟩` and `⟨e, x - c⟩²` belong to the class, and `E|∇f|²` is `|e|²` and
`4 |e|² E⟨e, x - c⟩²`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.ExplSize

open KineticRefresh StepExpansion StepSplitting SplitStep MinibatchBias BatchVar ExplGrad ExplNoise ExplThird ExplAlgo ExplFull
  ExplBound MinibatchTheorem MinibatchInstances NfxBias AlgoTwo
open ChainBounds (Force)
open ChainStep (Pk)
open CutSharp (nv Rb pp BatchP Kx half_batch batch_ok bd_av bd_Rb law_batch BD)
open GaussIBP (SC_linear slow_sq)
open LogisticBias (err score loss)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section space
variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν]
  {Kh : ℝ → β → E → E →L[ℝ] E} {M' : ℕ → ℝ} {h₀ R γ m M : ℝ} {U : E → ℝ} {s : E → E} {S : ℕ → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A strongly log-concave target points inward. -/
theorem inward (hs : ContDiff ℝ ∞ s) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) (m0 : 0 < m) (mM : m ≤ M)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (hi : ∀ x w, -⟪fderiv ℝ s x w, w⟫ ≤ M * ‖w‖ ^ 2) (x : E) :
    ⟪x, s x⟫ ≤ -(m / 2) * ‖x‖ ^ 2 + ‖s 0‖ ^ 2 / (2 * m) := by
  have T : RateTarget.Tgt s m M := RateTarget.tgt_of_hessian (H := fun x => -(fderiv ℝ s x)) m0 mM
    (fun x => by rw [neg_neg]; exact (hs.differentiable (by simp)).differentiableAt.hasFDerivAt)
    (fun x u v => by rw [_root_.neg_apply, _root_.neg_apply, inner_neg_left, inner_neg_right, sym])
    (fun x v => by rw [_root_.neg_apply, inner_neg_left]; exact lo x v)
    (fun x v => by rw [_root_.neg_apply, inner_neg_left]; exact hi x v)
  have a := T.mono x 0
  rw [sub_zero, inner_sub_left, real_inner_comm x (s x)] at a
  have b : ⟪s 0, x⟫ ≤ ‖s 0‖ * ‖x‖ := real_inner_le_norm _ _
  have c : ‖s 0‖ * ‖x‖ ≤ m / 2 * ‖x‖ ^ 2 + ‖s 0‖ ^ 2 / (2 * m) := by
    have : m / 2 * ‖x‖ ^ 2 + ‖s 0‖ ^ 2 / (2 * m) - ‖s 0‖ * ‖x‖ = (m * ‖x‖ - ‖s 0‖) ^ 2 / (2 * m) := by field_simp; ring
    have : 0 ≤ (m * ‖x‖ - ‖s 0‖) ^ 2 / (2 * m) := by positivity
    linarith
  linarith

end space

section algorithm
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem quadN : Quad (fun z : E × E => ‖z‖ ^ 2) 2 := by
  refine ⟨by fun_prop, fun z => sq_nonneg _, by norm_num, fun z w => ?_, fun z => ?_⟩
  · have := norm_add_le z w
    have := sq_nonneg (‖z‖ - ‖w‖)
    nlinarith [norm_nonneg (z + w), norm_nonneg z, norm_nonneg w]
  · have := norm_snd_le z
    nlinarith [norm_nonneg z.2, norm_nonneg z]

end algorithm

/-! ### Means and variances -/

section examples

omit [MeasurableSpace E] [BorelSpace E] in
theorem SC_fst : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => z.1 :=
  SC_linear (fun _ => sq_nonneg _) (ContinuousLinearMap.fst ℝ E E) (slow_sq (C := 1) (fun _ => sq_nonneg _) zero_le_one fun z => by
    change ‖z.1‖ ^ 2 ≤ 1 * (1 + ‖z‖ ^ 2)
    have := norm_fst_le z
    nlinarith [norm_nonneg z.1])

omit [MeasurableSpace E] [BorelSpace E] in
/-- The mean in the direction `e`. -/
theorem mean_fn (e : E) : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => ⟪e, z.1⟫) ∧
    ∀ x : E, ‖fderiv ℝ (fun x : E => ⟪e, x⟫) x‖ ^ 2 = ‖e‖ ^ 2 := by
  refine ⟨⟨SC_inner (fun _ => sq_nonneg _) (SC.const (fun _ => sq_nonneg _) e) SC_fst, fun g hg z => ?_⟩, fun x => ?_⟩
  · rw [Set.mem_singleton_iff.mp hg]; simp
  · rw [show fderiv ℝ (fun x : E => ⟪e, x⟫) x = innerSL ℝ e from (innerSL ℝ e).fderiv, innerSL_apply_norm]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The variance in the direction `e`, with `c` the mean of the target. -/
theorem var_fn (e c : E) : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => ⟪e, z.1 - c⟫ ^ 2) ∧
    ∀ x : E, ‖fderiv ℝ (fun x : E => ⟪e, x - c⟫ ^ 2) x‖ ^ 2 = 4 * ‖e‖ ^ 2 * ⟪e, x - c⟫ ^ 2 := by
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun _ => sq_nonneg _
  refine ⟨⟨?_, fun g hg z => ?_⟩, fun x => ?_⟩
  · have a : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => ⟪e, z.1 - c⟫ := by
      have := SC_inner V0 (SC.const V0 e) (SC_fst.add (SC.const V0 (-c)))
      refine cast (congrArg (SC _) (funext fun z => ?_)) this
      rw [sub_eq_add_neg]
    have := SC_mul V0 a a
    refine cast (congrArg (SC _) (funext fun z => ?_)) this
    rw [pow_two]
  · rw [Set.mem_singleton_iff.mp hg]; simp
  · have h1 : HasFDerivAt (fun x : E => ⟪e, x - c⟫) (innerSL ℝ e) x :=
      (((innerSL ℝ e).hasFDerivAt (x := x - c)).comp x ((hasFDerivAt_id x).sub_const c)).congr_fderiv (by ext; simp)
    have h2 := h1.pow 2
    rw [h2.fderiv, norm_smul, innerSL_apply_norm, mul_pow, Real.norm_eq_abs, sq_abs]
    simp; ring

end examples

end RTS.ExplSize
