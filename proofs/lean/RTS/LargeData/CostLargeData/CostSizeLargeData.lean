import RTS.LargeData.Window.ReferenceNoiseRate
import RTS.Cost.CostLaw.CostTwoHalves

/-!
# The size of the cost for large data sets (paper: `cor:ld-cost`)

`unit I C w` is the number of datum-gradients that a noise of the single scores with covariance `C` costs for one effective sample along `w`, and `lam` is the part of the refresh. For a data set with `N` data and a step of the order `1 / N`
the first number is of the order `N` for the errors of the single scores, and the part of the refresh is bounded.

* `unit_size`: the bounds `ς / (4 κ) N` and `4 (κ (1 + r))² / l N` for the errors at a point near the mode.
* `refresh_size`: the part of the refresh is at most `4 |J| γ₁ / (β₀ l)`.
-/

open Real Finset
open scoped RealInnerProductSpace

namespace RTS.BigCostSize

open BigDefs BigDataBall BigWinNoise BatchVar
open CostLaw (unit)
open CostHalves (lam unit_one)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {g : ι → E → E} {m q₀ : E} {H I : E →L[ℝ] E}
  {κ l ς r ρ : ℝ}

/-- The variance of the target along `w` in terms of `y = (N H)⁻¹ w`. -/
theorem target_form (D : Data g m H κ l ς r) (card0 : 0 < Fintype.card ι) (HI : ∀ x, ((Fintype.card ι : ℝ) • H) (I x) = x) {w : E} (hw : w ≠ 0) :
    0 < ‖I w‖ ∧ Fintype.card ι * l * ‖I w‖ ^ 2 ≤ ⟪w, I w⟫ ∧ ⟪w, I w⟫ ≤ Fintype.card ι * κ * ‖I w‖ ^ 2 := by
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card0
  have y0 : I w ≠ 0 := fun k => hw (by rw [← HI w, k, map_zero])
  have e : ⟪w, I w⟫ = Fintype.card ι * ⟪H (I w), I w⟫ := by
    have := form_N (Fintype.card ι) H (I w)
    rwa [HI] at this
  refine ⟨norm_pos_iff.mpr y0, ?_, ?_⟩
  · rw [e, mul_assoc]; exact mul_le_mul_of_nonneg_left (D.low _) N0.le
  · rw [e, mul_assoc]; exact mul_le_mul_of_nonneg_left (top_form D _) N0.le

theorem target_pos (D : Data g m H κ l ς r) (card0 : 0 < Fintype.card ι) (HI : ∀ x, ((Fintype.card ι : ℝ) • H) (I x) = x) {w : E} (hw : w ≠ 0) : 0 < ⟪w, I w⟫ := by
  obtain ⟨a, b, -⟩ := target_form D card0 HI hw
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card0
  have := D.l0
  exact lt_of_lt_of_le (by positivity) b

/-- **The cost of the noise of the single scores is of the order `N`.** -/
theorem unit_size (D : Data g m H κ l ς r) (card0 : 0 < Fintype.card ι) (ρr : ρ ≤ r) (ρς : 16 * (κ * ρ) ^ 2 ≤ ς) (hq : ‖q₀ - m‖ ≤ ρ)
    (HI : ∀ x, ((Fintype.card ι : ℝ) • H) (I x) = x) {w : E} (hw : w ≠ 0) :
    ς / (4 * κ) * Fintype.card ι ≤ unit I (Cv (unif ι) fun i => err g i q₀) w ∧ unit I (Cv (unif ι) fun i => err g i q₀) w ≤ 4 * (κ * (1 + r)) ^ 2 / l * Fintype.card ι := by
  obtain ⟨a, b, c⟩ := target_form D card0 HI hw
  have p := target_pos D card0 HI hw
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card0
  have κ0 : 0 < κ := zero_lt_one.trans_le D.κ1
  have l0 := D.l0
  have ς0 := D.ς0
  have w0 := unif_nonneg (ι := ι)
  have w1 := unif_sum (ι := ι) card0
  have low := err_low D card0 ρr ρς hq (I w)
  have up : ∑ i, unif ι i * ⟪err g i q₀, I w⟫ ^ 2 ≤ (2 * Fintype.card ι * (κ * (1 + r))) ^ 2 * ‖I w‖ ^ 2 := by
    calc _ ≤ ∑ i, unif ι i * ((2 * Fintype.card ι * (κ * (1 + r))) ^ 2 * ‖I w‖ ^ 2) := sum_le_sum fun i _ => by
          refine mul_le_mul_of_nonneg_left ?_ (w0 i)
          rw [← mul_pow, ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_) 2
          exact mul_le_mul_of_nonneg_right (err_le D i (hq.trans ρr)) (norm_nonneg _)
      _ = _ := by rw [← sum_mul, w1, one_mul]
  rw [unit, Cv_form]
  constructor
  · rw [le_div_iff₀ p]
    calc _ ≤ ς / (4 * κ) * Fintype.card ι * (Fintype.card ι * κ * ‖I w‖ ^ 2) := by gcongr
      _ = (Fintype.card ι : ℝ) ^ 2 * (ς / 4 * ‖I w‖ ^ 2) := by field_simp
      _ ≤ _ := low
  · rw [div_le_iff₀ p]
    calc _ ≤ _ := up
      _ = 4 * (κ * (1 + r)) ^ 2 / l * Fintype.card ι * (Fintype.card ι * l * ‖I w‖ ^ 2) := by field_simp; ring
      _ ≤ _ := by gcongr

/-- The part of the refresh is at most `2 |B| γ / h`. -/
theorem lam_le (J : Type*) [Fintype J] {h γ : ℝ} (h0 : 0 < h) (γ0 : 0 ≤ γ) : lam J h γ ≤ 4 * Fintype.card J * γ / h := by
  have t := (KickStep.tanh_le (x := γ * h / 2) (by positivity)).2
  calc lam J h γ ≤ 4 * (2 * Fintype.card J) / h ^ 2 * (γ * h / 2) := by unfold lam; gcongr
    _ = _ := by field_simp

/-- **The part of the refresh is bounded.** -/
theorem refresh_size (J : Type*) [Fintype J] [DecidableEq J] (D : Data g m H κ l ς r) (card0 : 0 < Fintype.card ι) (HI : ∀ x, ((Fintype.card ι : ℝ) • H) (I x) = x) {h γ β₀ γ₁ : ℝ}
    (β0 : 0 < β₀) (h1 : β₀ ≤ Fintype.card ι * h) (γ0 : 0 ≤ γ) (g2 : γ ≤ γ₁) {w : E} (hw : w ≠ 0) :
    0 ≤ lam J h γ * unit I (ContinuousLinearMap.id ℝ E) w ∧ lam J h γ * unit I (ContinuousLinearMap.id ℝ E) w ≤ 4 * Fintype.card J * γ₁ / (β₀ * l) := by
  obtain ⟨a, b, -⟩ := target_form D card0 HI hw
  have p := target_pos D card0 HI hw
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card0
  have l0 := D.l0
  have h0 : 0 < h := (mul_pos_iff_of_pos_left N0).mp (β0.trans_le h1)
  have u : unit I (ContinuousLinearMap.id ℝ E) w ≤ 1 / (Fintype.card ι * l) := by
    rw [unit_one, div_le_div_iff₀ p (by positivity)]; linarith
  have u0 : 0 ≤ unit I (ContinuousLinearMap.id ℝ E) w := by rw [unit_one]; positivity
  have γ1 : 0 ≤ γ₁ := γ0.trans g2
  refine ⟨mul_nonneg (CostHalves.lam_nonneg h0 γ0) u0, ?_⟩
  calc _ ≤ 4 * Fintype.card J * γ / h * (1 / (Fintype.card ι * l)) := mul_le_mul (lam_le J h0 γ0) u u0 (by positivity)
    _ = 4 * Fintype.card J * γ / (Fintype.card ι * h * l) := by field_simp
    _ ≤ _ := by gcongr

end RTS.BigCostSize
