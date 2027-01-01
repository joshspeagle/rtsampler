import RTS.Cost.CostLaw.ReferencePointRegression
import RTS.Cost.CostLaw.CostUnderStepRule
import RTS.Bias.SmallArcs.SmallArcRaysFar

/-!
# Special cases in the text on the cost law (paper: the text after `thm:cost-law` and `prop:deff`)

`iso_refresh` compares the part of the refresh with the formula of `prop:damping`. `share` is the share of the data in the
information along a direction.
-/

open Real Finset
open scoped RealInnerProductSpace

namespace RTS.CostText

open CostLaw (unit)
open CostHalves (lam)
open CostRegression

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The part of the refresh for `H = 1`. It is at most the term `(γ / γₙ) σ₁²` of `prop:damping`, where `γₙ = h σ₁² / (2 B)` is
the friction of the noise. -/
theorem iso_refresh {J : Type*} [Fintype J] [Nonempty J] {h γ σ2 : ℝ} (h0 : 0 < h) (γ0 : 0 ≤ γ) (σ0 : 0 < σ2) {w : E}
    (hw : w ≠ 0) :
    lam J h γ * unit (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E) w ≤
      γ / (h * σ2 / (2 * (2 * Fintype.card J))) * σ2 := by
  have hJ : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hv : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) 2
  have t : tanh (γ * h / 2) ≤ γ * h / 2 := by
    have := CleanSeriesRadial.tanh_diff (γ * h / 2) 0
    rw [tanh_zero, sub_zero, sub_zero, abs_of_nonneg (by positivity : 0 ≤ γ * h / 2)] at this
    exact (le_abs_self _).trans this
  have e : unit (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E) w = 1 := by
    rw [CostHalves.unit_one]
    change ‖w‖ ^ 2 / ⟪w, w⟫ = 1
    rw [real_inner_self_eq_norm_sq, div_self hv.ne']
  rw [e, mul_one, lam]
  calc 4 * (2 * (Fintype.card J : ℝ)) / h ^ 2 * tanh (γ * h / 2) ≤ 4 * (2 * (Fintype.card J : ℝ)) / h ^ 2 * (γ * h / 2) :=
        mul_le_mul_of_nonneg_left t (by positivity)
    _ = γ / (h * σ2 / (2 * (2 * Fintype.card J))) * σ2 := by field_simp; ring

/-- The share of the data in the information along `w` is between `0` and `1`, and over uncorrelated coordinates with unit
variances the shares add up to the effective dimension. -/
theorem share [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {a : ι → E} {Λ H J : E →L[ℝ] E} (hH : ∀ x, H x = Λ x + Hd a x)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HJ : ∀ x, H (J x) = x) (sJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫) (Λ0 : ∀ x, 0 ≤ ⟪Λ x, x⟫) :
    (∀ w, w ≠ 0 → 0 ≤ unit J (Hd a) w ∧ unit J (Hd a) w ≤ 1) ∧
    ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] {u : κ → E}, (∀ i j, ⟪u i, J (u j)⟫ = if i = j then 1 else 0) →
      Fintype.card κ = Module.finrank ℝ E → ∑ i, unit J (Hd a) (u i) = deff J a := by
  refine ⟨fun w hw => ⟨?_, ?_⟩, fun hu hc => ?_⟩
  · refine div_nonneg ?_ (CostLaw.posJ posH HJ hw).le
    rw [Hd_form]; exact sum_nonneg fun j _ => sq_nonneg _
  · refine (CostLaw.worst posH HJ).mpr (fun x => ?_) w hw
    rw [one_mul, hH, inner_add_left]; linarith [Λ0 x]
  · rw [CostLaw.total sJ hu hc, trace_data]

end RTS.CostText
