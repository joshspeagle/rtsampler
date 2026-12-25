import RTS.Cost.CostLaw.ReferencePointRegression
import RTS.Cost.CostLaw.CostUnderStepRule
import RTS.Bias.SmallArcs.SmallArcRaysFar

/-!
# Numbers and special cases in the text on the cost law (paper: the text after `thm:cost-law` and `prop:deff`)

`refresh_share` compares the two parts of the cost. `numbers` has the values of the factor with the fourth moments of the scores.
`iso_refresh` compares the part of the refresh with the formula of `prop:damping`. `share` is the share of the data in the
information along a direction. -/

open Real Finset
open scoped RealInnerProductSpace

namespace RTS.CostText

open CostLaw (unit)
open CostHalves (lam)
open CostRegression

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two parts of the cost along `w`. For the covariance `Z = h² C / B` of the noise in one kick and `u = H⁻¹ w`, the part of
the refresh is `4 tanh (γ h / 2) |u|² / ⟪Z u, u⟫` times the part of the noise. -/
theorem refresh_share {J : Type*} [Fintype J] [Nonempty J] {I C : E →L[ℝ] E} {h γ : ℝ} (h0 : 0 < h) {w : E}
    (hz : ⟪C (I w), I w⟫ ≠ 0) :
    lam J h γ * unit I (ContinuousLinearMap.id ℝ E) w =
      4 * tanh (γ * h / 2) * ‖I w‖ ^ 2 / (h ^ 2 / (2 * Fintype.card J) * ⟪C (I w), I w⟫) * unit I C w := by
  have hJ : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 := h0.ne'
  rw [CostHalves.unit_one, unit, lam]
  by_cases hV : ⟪w, I w⟫ = 0
  · rw [hV, div_zero, div_zero, mul_zero, mul_zero]
  · field_simp

/-- The factor of the noise part with fourth moments: for `κ ≤ 6/5` and halves of at least eight draws it is at most `1.43`,
`1.19` and `1.09` when the mean of the largest eigenvalue is at most `0.4`, `0.2` and `0.1`. -/
theorem numbers {J : Type*} [Fintype J] (hJ : 8 ≤ Fintype.card J) {κ : ℝ} (κ1 : κ ≤ 6 / 5) :
    (∀ z σ : ℝ, 0 ≤ z → σ = z + StepRule.zeta J κ (2 * z) → σ ≤ 3.4 * z) ∧
    (∀ σ : ℝ, σ ≤ 3.4 * 0.4 → σ < 6 ∧ 1 + 0.241 * ((1 - σ / 6)⁻¹ * min σ (3 / 2)) ≤ 1.43) ∧
    (∀ σ : ℝ, σ ≤ 3.4 * 0.2 → σ < 6 ∧ 1 + 0.241 * ((1 - σ / 6)⁻¹ * min σ (3 / 2)) ≤ 1.19) ∧
    ∀ σ : ℝ, σ ≤ 3.4 * 0.1 → σ < 6 ∧ 1 + 0.241 * ((1 - σ / 6)⁻¹ * min σ (3 / 2)) ≤ 1.09 := by
  have key : ∀ s M σ : ℝ, 0 < M → s < 6 → σ ≤ s → 0 ≤ s → 0.241 * s ≤ (M - 1) * (1 - s / 6) →
      σ < 6 ∧ 1 + 0.241 * ((1 - σ / 6)⁻¹ * min σ (3 / 2)) ≤ M := by
    intro s M σ M0 s6 hs s0 hM
    have a1 : 0 < 1 - σ / 6 := by linarith
    have a2 : 0 < 1 - s / 6 := by linarith
    refine ⟨by linarith, ?_⟩
    have b1 : (1 - σ / 6)⁻¹ * min σ (3 / 2) ≤ (1 - s / 6)⁻¹ * s := by
      have c1 : (1 - σ / 6)⁻¹ ≤ (1 - s / 6)⁻¹ := inv_anti₀ a2 (by linarith)
      have c2 : min σ (3 / 2) ≤ s := (min_le_left _ _).trans hs
      calc (1 - σ / 6)⁻¹ * min σ (3 / 2) ≤ (1 - σ / 6)⁻¹ * s := mul_le_mul_of_nonneg_left c2 (inv_pos.mpr a1).le
        _ ≤ (1 - s / 6)⁻¹ * s := mul_le_mul_of_nonneg_right c1 s0
    have b2 : 0.241 * ((1 - s / 6)⁻¹ * s) ≤ M - 1 := by
      rw [← mul_assoc, mul_comm (0.241 : ℝ), mul_assoc, inv_mul_le_iff₀ a2, mul_comm (1 - s / 6)]
      exact hM
    linarith
  refine ⟨?_, fun σ hσ => key _ _ σ (by norm_num) (by norm_num) hσ (by norm_num) (by norm_num),
    fun σ hσ => key _ _ σ (by norm_num) (by norm_num) hσ (by norm_num) (by norm_num),
    fun σ hσ => key _ _ σ (by norm_num) (by norm_num) hσ (by norm_num) (by norm_num)⟩
  intro z σ z0 hσ
  have n8 : (8 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  have a : κ * (1 - 1 / (Fintype.card J : ℝ)) + 1 / ((Fintype.card J : ℝ) - 1) ≤ 6 / 5 := by
    have p1 : 0 ≤ 1 - 1 / (Fintype.card J : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have p2 : κ * (1 - 1 / (Fintype.card J : ℝ)) ≤ 6 / 5 * (1 - 1 / (Fintype.card J : ℝ)) := mul_le_mul_of_nonneg_right κ1 p1
    have p3 : 1 / ((Fintype.card J : ℝ) - 1) ≤ 6 / 5 * (1 / (Fintype.card J : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith
  rw [hσ, StepRule.zeta]
  nlinarith [mul_le_mul_of_nonneg_right a (by linarith : 0 ≤ 2 * z)]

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
