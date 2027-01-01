import RTS.Directional.StepRule.BatchCovarianceSpread
import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Directional.GaussianNoise.GaussianByCovariance

/-!
# Scores with the fourth moments of a Gaussian law (paper: `thm:step-rule`(i) and the text after it)

`Matched` says that `E |ε|² (ε·e)² = tr Σ₁ Σ₁[e] + 2 |Σ₁ e|²`, as for a Gaussian law. `matched_spread` is the spread of the batch covariance for
such scores.
-/

open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.KappaGauss

open BatchVar

/-! ### Finite sets of scores -/

section finite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E}

/-- Scores with the fourth moments of a Gaussian law. -/
def Matched (w : ι → ℝ) (ξ : ι → E) : Prop :=
  ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) = tr w ξ * ⟪Cv w ξ e, e⟫ + 2 * ‖Cv w ξ e‖ ^ 2

theorem Cv_sym (x y : E) : ⟪Cv w ξ x, y⟫ = ⟪x, Cv w ξ y⟫ := by
  rw [Cv_apply, Cv_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm x]; ring

/-- **The spread of the batch covariance** for scores with Gaussian fourth moments: `(tr Z Z[e] + |Z e|²) / (B - 1)`. -/
theorem matched_spread {J : Type*} [Fintype J] [DecidableEq J] (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hM : Matched w ξ)
    (hN : 2 ≤ Fintype.card J) (h : ℝ) (e : E) :
    ∑ β : J → ι, pr w β * ‖Zh ξ h β e - (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e‖ ^ 2 =
      (h ^ 2 / Fintype.card J * tr w ξ * ⟪(h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e, e⟫ + ‖(h ^ 2 / Fintype.card J : ℝ) • Cv
          w ξ e‖ ^ 2) /
        (Fintype.card J - 1) := by
  have s := spread (J := J) w1 hξ hN h e
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  change ∑ β : J → ι, pr w β * _ = _ at s
  rw [s, hM e, real_inner_smul_left, norm_smul, mul_pow, norm_eq_abs, sq_abs]
  field_simp; ring

end finite

end RTS.KappaGauss
