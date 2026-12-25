import RTS.Cost.CostLaw.ControlVariateCost

/-!
# The covariance of the kick error in the invariant state (paper: `thm:control`(i))

`CostChain.Chain` fixes the quadratic form of `Z` by the formula in `eq:control-kick`. Here a state has the mean `(m, 0)` and the
second moments `J`, `W` of the invariant state, a batch `b` is drawn with probability `p b`, and `ξ` is a standard Gaussian vector,
all independent. The error of the kick at the midpoint `y = x + (h / 2) v` is `h (s_b(y) - s(y)) + C ξ`. It has mean zero and
the covariance `Z`. -/

open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.RevCCov

open DampCov (Gs)
open NoiseLimit (lin)
open CostChain (Chain mid mid_form add)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*}

/-- The score of batch `b` (`eq:control-score`). -/
noncomputable def score (H : E →L[ℝ] E) (Eb : B → E →L[ℝ] E) (n : B → E) (m : E) (b : B) (y : E) : E :=
  -((H + Eb b) (y - m)) + n b

/-- The error of the kick at the midpoint `y = x + (h / 2) v`, where the score of the target is `-H (y - m)`. -/
noncomputable def err (H : E →L[ℝ] E) (Eb : B → E →L[ℝ] E) (n : B → E) (m : E) (C : E →L[ℝ] E) (h : ℝ) (b : B)
    (w : (E × E) × E) : E :=
  h • (score H Eb n m b (w.1.1 + (h / 2) • w.1.2) - -(H (w.1.1 + (h / 2) • w.1.2 - m))) + C w.2

variable [Fintype B] {p : B → ℝ} {Eb : B → E →L[ℝ] E} {n : B → E} {H J W Z P C C' : E →L[ℝ] E} {h : ℝ} {m : E}

theorem err_eq (S : Chain p Eb n H J W Z P C C' h) (b : B) (e : E) (w : (E × E) × E) :
    ⟪e, err H Eb n m C h b w⟫ = lin m (-(h • Eb b e), -((h ^ 2 / 2) • Eb b e)) w.1 + h * ⟪e, n b⟫ + ⟪C' e, w.2⟫ := by
  have a1 : ⟪e, C w.2⟫ = ⟪C' e, w.2⟫ := by rw [real_inner_comm, S.adj, real_inner_comm]
  have a2 : ∀ y, ⟪e, Eb b y⟫ = ⟪Eb b e, y⟫ := fun y => (S.sE b e y).symm
  have a3 : score H Eb n m b (w.1.1 + (h / 2) • w.1.2) - -(H (w.1.1 + (h / 2) • w.1.2 - m)) =
      -(Eb b (w.1.1 - m)) - (h / 2) • Eb b w.1.2 + n b := by
    have e1 : (H + Eb b) (w.1.1 + (h / 2) • w.1.2 - m) = H (w.1.1 + (h / 2) • w.1.2 - m) + Eb b (w.1.1 + (h / 2) • w.1.2 - m) := rfl
    have e2 : w.1.1 + (h / 2) • w.1.2 - m = (w.1.1 - m) + (h / 2) • w.1.2 := by abel
    have e3 : Eb b (w.1.1 + (h / 2) • w.1.2 - m) = Eb b (w.1.1 - m) + (h / 2) • Eb b w.1.2 := by rw [e2, map_add, map_smul]
    unfold score
    rw [e1, e3]; abel
  unfold err
  rw [a3, inner_add_right, a1, real_inner_smul_right, inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right, a2,
    a2]
  simp only [lin, inner_neg_left, real_inner_smul_left]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **`thm:control`(i), the covariance of the noise.** In the invariant state the error of the kick has mean zero and the
covariance `Z`. -/
theorem covariance (S : Chain p Eb n H J W Z P C C' h) {X : Measure (E × E)} [IsProbabilityMeasure X]
    (h0 : ∀ z, MemLp (lin m z) 2 X) (h1 : ∀ z, ∫ x, lin m z x ∂X = 0) (h2 : ∀ z, ∫ x, lin m z x ^ 2 ∂X = Gs J W z) (e : E) :
    ∑ b, p b * ∫ w, ⟪e, err H Eb n m C h b w⟫ ∂X.prod (stdGaussian E) = 0 ∧
      ∑ b, p b * ∫ w, ⟪e, err H Eb n m C h b w⟫ ^ 2 ∂X.prod (stdGaussian E) = ⟪Z e, e⟫ := by
  have q := fun b => CostLinear.sqsum (h0 (-(h • Eb b e), -((h ^ 2 / 2) • Eb b e))) (h * ⟪e, n b⟫) (C' e)
  simp only [err_eq S, fun b => (q b).2.1, fun b => (q b).2.2, h1, h2, mul_zero, add_zero, zero_add]
  constructor
  · have : ∑ b, p b * (h * ⟪e, n b⟫) = h * ⟪e, ∑ b, p b • n b⟫ := by
      rw [inner_sum, mul_sum]; exact sum_congr rfl fun b _ => by rw [real_inner_smul_right]; ring
    rw [this, S.nm, inner_zero_right, mul_zero]
  · have g : ∀ b, Gs J W (-(h • Eb b e), -((h ^ 2 / 2) • Eb b e)) = h ^ 2 * ⟪mid J W h (Eb b e), Eb b e⟫ := fun b => by
      rw [mid_form]
      simp only [Gs, map_neg, map_smul, inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (J (Eb b e)) (Eb b e), real_inner_comm (W (Eb b e)) (Eb b e)]
      ring
    rw [S.cov e]
    have s : ∀ b, p b * (h ^ 2 * ⟪mid J W h (Eb b e), Eb b e⟫ + (h * ⟪e, n b⟫) ^ 2 + ‖C' e‖ ^ 2) =
        h ^ 2 * (p b * ⟪mid J W h (Eb b e), Eb b e⟫) + h ^ 2 * (p b * ⟪e, n b⟫ ^ 2) + p b * ‖C' e‖ ^ 2 := fun b => by ring
    simp only [g, s, sum_add_distrib, ← mul_sum, ← sum_mul, S.p1, one_mul, add]
    ring

end RTS.RevCCov
