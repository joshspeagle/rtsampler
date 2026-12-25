import RTS.Accuracy.GrowingNoise.SlowGrowthNoise
import RTS.Directional.MiniBatchBias.LogisticRegressionBias

/-!
# Logistic regression in the bias theorem for growing noise (paper: `thm:minibatch`)

`bounded_scores` verifies every condition of `GrowSlow.bounded` for a Gaussian prior and losses whose gradients are bounded
together with all their derivatives. `logistic` is logistic regression with uniform draws. The batch has any size, and no score
is clipped.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.GrowLogistic

open CutSharp GrowData GrowMain GrowRegression MinibatchInstances LogisticBias
open BatchVar (pr)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Bounded per-datum scores and a Gaussian prior.** `l i` is the loss of the data point `i` and `r i` its score. -/
theorem bounded_scores {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace (J → ι)]
    [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
    {l : ι → E → ℝ} {r : ι → E → E} (hl : ∀ i, ContDiff ℝ ∞ (l i)) (hr : ∀ i, BD (r i))
    (gr : ∀ i x w, fderiv ℝ (l i) x w = -⟪r i x, w⟫) {lam γ κ : ℝ} (l0 : 0 < lam) (hγ : 0 < γ) (κ0 : 0 < κ)
    (κ1 : κ + κ ^ 2 / 16 < 2) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr fun _ : ι => 1 / (Fintype.card ι : ℝ)) b) :
    GrowTheorem.Bias (fun h => trans h γ κ (LogisticBias.one r lam) ν)
      (volume.tilted fun x => -(∑ i, l i x + lam / 2 * ‖x‖ ^ 2)) (full r lam)
      (nB fun i y => LogisticBias.one r lam i y - full r lam y) (SB fun i y => LogisticBias.one r lam i y - full r lam y)
      ν γ := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have bP : BD fun x => ∑ i, r i x := BD.sum fun i _ => hr i
  obtain ⟨S, hS⟩ := force bP lam
  obtain ⟨ζ, hζ⟩ := inward bP l0
  choose Sg hg using fun i => force ((hr i).smul (Fintype.card ι : ℝ)) lam
  obtain ⟨C, -, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ i y, ‖err r i y‖ ≤ C :=
    unif (P := fun i C => ∀ y, ‖err r i y‖ ≤ C) (fun _ c c' hc h y => (h y).trans hc)
      fun i => (((hr i).smul (Fintype.card ι : ℝ)).sub bP).bound
  refine GrowSlow.bounded (U₀ := fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (w := fun _ => 1 / (Fintype.card ι : ℝ)) (C := C)
    κ0 κ1 hγ (fun _ => by positivity) (by simp [N0]) ?_ ?_ hS (half_pos l0) hζ hg (fun y => ?_) (fun i y => ?_) hN hν
  · exact (ContDiff.sum fun i _ => hl i).add (contDiff_const.mul (contDiff_norm_sq ℝ))
  · intro x w
    have a : HasFDerivAt (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (∑ i, fderiv ℝ (l i) x + (lam / 2) • (2 • innerSL ℝ x)) x :=
      (HasFDerivAt.fun_sum fun i _ => ((hl i).differentiable (by simp) x).hasFDerivAt).add
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (lam / 2))
    rw [a.fderiv]
    simp only [_root_.add_apply, _root_.sum_apply, Finset.sum_apply, gr, _root_.smul_apply, innerSL_apply_apply, full,
      inner_sub_left, sum_inner, inner_smul_left]
    simp only [sum_neg_distrib, smul_eq_mul, nsmul_eq_mul, conj_trivial]
    push_cast; ring
  · simp only [LogisticBias.one, full, smul_sub, sum_sub_distrib, smul_smul, sum_const, card_univ]
    rw [one_div, inv_mul_cancel₀ N0, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← mul_assoc, mul_inv_cancel₀ N0]
    simp only [one_smul, one_mul]
  · rw [one_eq, add_sub_cancel_left]; exact hC i y

/-- **Logistic regression with a Gaussian prior**, for `N` data points with features `a i` and labels `y i`, and two halves of
`B ≥ 2` uniform draws each. The cut is `3/2`, and no score is clipped. -/
theorem logistic {N B : ℕ} [NeZero N] (hB : 2 ≤ B) (a : Fin N → E) (y : Fin N → ℝ) {lam γ : ℝ} (l0 : 0 < lam) (hγ : 0 < γ) :
    GrowTheorem.Bias (fun h => trans h γ (3 / 2) (LogisticBias.one (fun i => LogisticBias.score (a i) (y i)) lam) (draws B N))
      (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2))
      (full (fun i => LogisticBias.score (a i) (y i)) lam)
      (nB fun i x => LogisticBias.one (fun i => LogisticBias.score (a i) (y i)) lam i x -
        full (fun i => LogisticBias.score (a i) (y i)) lam x)
      (SB fun i x => LogisticBias.one (fun i => LogisticBias.score (a i) (y i)) lam i x -
        full (fun i => LogisticBias.score (a i) (y i)) lam x) (draws B N) γ := by
  have : Nonempty (Fin N) := ⟨0⟩
  refine bounded_scores (l := fun i => loss (a i) (y i)) (fun i => loss_smooth _ _) (fun i => score_bd _ _)
    (fun i => loss_grad _ _) l0 hγ (by norm_num) (by norm_num) (by rwa [Fintype.card_fin]) fun b => ?_
  rw [Fintype.card_fin]; exact draws_eq B b

end RTS.GrowLogistic
