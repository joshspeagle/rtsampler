import RTS.LargeData.GaussianRates.BatchCloseToMode
import RTS.Cost.CostLaw.CostUnderStepRule

/-!
# An explicit lower bound of the mean damping (paper: `prop:near-gauss`, `alg:directional`)

`loss_low`: the mean loss `1 - A` of the damping at the mode is at least half of the covariance of the kick noise, up to the mean excess over the cut. It gives
the number `a` of `GsrRule.near_gauss` in terms of the covariance of the errors.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrMargin

open AlgoTwo BatchVar CutSharp DampCov HalvesRule GsrStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E}

/-- **The mean loss of the damping.** With batches of `B = 2 N` draws it is at least `(h² Σ₁ / B - e) / 2`, where `e` is the mean excess of the largest
eigenvalue over the cut, the quantity in the second condition of the step rule. -/
theorem loss_low (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ i, w i • ξ i = 0) (hN : 2 ≤ Fintype.card J) (h : ℝ) (e : E) :
    1 / 2 * (h ^ 2 / (2 * Fintype.card J) * ⟪Cv w ξ e, e⟫ - exc J w ξ h * ‖e‖ ^ 2) ≤ ⟪e - Ag J w ξ h e, e⟫ := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  have P := T.pair (ω := 3 / 2) (by norm_num)
  have dm : 2 * ⟪e - Ag J w ξ h e, e⟫ = ⟪XM (pp (pr w)) (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) (fun b => cutm (3 / 2) (Rb ξ h b.2)) e, e⟫ := NoiseLimit.dA _ e
  have f := form P e
  have u := P.U_nonneg e
  have ex : ∀ (β : J → ι) (x : E), ⟪Rb ξ h β x, x⟫ ≤ (3 / 2 + max (h ^ 2 * top ξ β - 3 / 2) 0) * ‖x‖ ^ 2 := fun β x =>
    (half_top h β x).trans (by
      have := le_max_left (h ^ 2 * top ξ β - 3 / 2) 0
      gcongr; linarith)
  have k : ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ ≤ ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ + exc J w ξ h * ‖e‖ ^ 2 := by
    rw [Cm_apply, sum_inner, exc, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun β _ => ?_
    have a := mul_le_mul_of_nonneg_left (excess (T.sym β) (le_max_right _ _) (ex β) e) (T.p0 β)
    rw [real_inner_smul_left]
    linarith
  rw [half_cov w0 w1 hξ hN, real_inner_smul_left] at k
  linarith

end RTS.GsrMargin
