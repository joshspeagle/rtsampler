import RTS.LargeData.WarmUp.WarmUpFailure
import RTS.LargeData.WarmUp.WarmUpOneDirection

/-!
# An example for the automatic step with explicit numbers

This file belongs to `thm:automatic` of the paper on mini-batches. It shows that the assumptions of `SafeStep.automatic` can hold, and it computes the numbers of the theorem.

The errors of the scores are `e` and `-e` for a unit vector `e`, each with probability one half, and a batch has four draws. The estimate from a half is `h²/2 · e eᵀ` if its two draws
differ, and zero otherwise. So no eigenvalue exceeds the cap for `h² ≤ 3`, and `E λ̄ = h²/4`.

* `pm_safe`: the largest step is `h₊ = √(32/15)`, for every friction.
* `pm_failure`: the moment ratio of `λ̄` is `3/2`, so `p₊ ≤ exp (-R / 19)`.
* `pm_automatic`: the theorem for 1000 batches and every normal posterior.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.BatchVar RTS.WarmRule RTS.WarmBounds
open RTS.WarmUp (draws batch)
open scoped RealInnerProductSpace

namespace RTS.SafeStep

/-- The two signs. -/
def sign (i : Bool) : ℝ := if i then 1 else -1

/-- The probabilities of the two errors. -/
noncomputable def fair : Bool → ℝ := fun _ => 1 / 2

/-- The same probabilities as a measure. -/
noncomputable def coin : Measure Bool := uniformOn Set.univ

instance : IsProbabilityMeasure coin := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

theorem coin_law (i : Bool) : coin.real {i} = fair i := by
  rw [coin, Measure.real, uniformOn_univ, Measure.count_singleton]; simp [fair]

theorem fair_nonneg (i : Bool) : 0 ≤ fair i := by simp [fair]

theorem fair_sum : ∑ i, fair i = 1 := by simp [fair]

theorem sign_cases (i : Bool) : sign i = 1 ∨ sign i = -1 := by cases i <;> simp [sign]

theorem sign_mean : ∑ i, fair i * sign i = 0 := by simp [fair, sign]

theorem sign_second : ∑ i, fair i * sign i ^ 2 = 1 := by simp [fair, sign]

theorem sign_fourth : ∑ i, fair i * sign i ^ 4 = 1 * (∑ i, fair i * sign i ^ 2) ^ 2 := by
  rw [sign_second]; simp [fair, sign]; norm_num

/-- The eigenvalue of the estimate from a half is at most `1/2` at the step one. -/
theorem val_le (β : Fin 2 → Bool) : RevTSpread.val sign β ≤ 1 / 2 := by
  simp only [RevTSpread.val, av, Fin.sum_univ_two, Fintype.card_fin, smul_eq_mul]
  rcases sign_cases (β 0) with a | a <;> rcases sign_cases (β 1) with b | b <;> rw [a, b] <;> norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {e : E} {γ : ℝ}

/-- The errors `e` and `-e`. -/
noncomputable def pm (e : E) : Bool → E := fun i => sign i • e

omit [FiniteDimensional ℝ E] in
theorem pm_mean (e : E) : ∑ i, fair i • pm e i = 0 := by
  simp only [pm, smul_smul, ← sum_smul]; rw [sign_mean, zero_smul]

omit [FiniteDimensional ℝ E] in
theorem pm_half (e : E) : Half (pr fair) (fun β : Fin 2 → Bool => Rb (pm e) 1 β) (av (pm e)) 1 :=
  half_batch fair_nonneg fair_sum (pm_mean e) (by simp)

/-- The mean of `λ̄` at the step one. -/
theorem pm_both (e1 : ‖e‖ = 1) : ∑ c, pp (pr fair) c * HalvesRule.both (J := Fin 2) (pm e) c = 1 / 4 := by
  have a := RevTSpread.both_mean (J := Fin 2) (w := fair) (a := sign) (e := e) fair_sum sign_mean (by simp) e1
  have b := RevTSpread.val_mean (J := Fin 2) (w := fair) (a := sign) fair_sum sign_mean (by simp)
  rw [b, sign_second] at a
  refine Eq.trans a ?_
  simp; norm_num

/-- **The moment ratio of `λ̄` is `3/2`.** -/
theorem pm_spread (e1 : ‖e‖ = 1) : Spread (pp (pr fair)) (HalvesRule.both (J := Fin 2) (pm e)) (3 / 2) := by
  have a := RevTSpread.line (J := Fin 2) (w := fair) (a := sign) (e := e) fair_sum sign_mean (by simp) e1 (k := 1) sign_fourth
  unfold Spread
  refine le_of_eq (Eq.trans a ?_)
  simp only [Fintype.card_fin]
  congr 1
  norm_num

/-- **The largest step is `h₊ = √(32/15)`.** -/
theorem pm_safe (e1 : ‖e‖ = 1) (hγ : 0 < γ) {h : ℝ} (h0 : 0 < h) :
    Safe (pr fair) (fun β : Fin 2 → Bool => Rb (pm e) 1 β) γ h ↔ h ≤ √(32 / 15) := by
  have T := pm_half e
  have mean : ∑ c, pp (pr fair) c * lmax (pool (fun β : Fin 2 → Bool => Rb (pm e) 1 β) c) = 1 / 4 := pm_both e1
  rw [Real.le_sqrt' h0]
  constructor
  · intro S
    have := S.heat
    rw [mean] at this
    linarith
  · intro k
    refine ⟨by rw [mean]; linarith, fun x => ?_⟩
    have z : lost (pr fair) (fun β : Fin 2 → Bool => Rb (pm e) 1 β) h x = 0 := sum_eq_zero fun β _ => by
      have a := removed_le (T.sym β) h x
      have b := removed_nonneg (T.sym β) h x
      have t : lmax (Rb (pm e) 1 β) ≤ 1 / 2 := (RevTSpread.top_eq (a := sign) (by simp) e1 β).le.trans (val_le β)
      have q : ex h (lmax (Rb (pm e) 1 β)) = 0 := by
        unfold ex
        refine max_eq_right ?_
        have := mul_le_mul_of_nonneg_left t (sq_nonneg h)
        linarith
      rw [q, zero_mul] at a
      rw [le_antisymm a b, mul_zero]
    have k0 := kept_nonneg T h x
    have t0 := tanh_pos (by positivity : 0 < γ * h / 2)
    rw [z]
    positivity

/-- **The probability `p₊` decreases exponentially in the number of batches.** -/
theorem pm_failure (e1 : ‖e‖ = 1) (hγ : 0 < γ) (R : ℕ) :
    failure (batch (Fin 2) coin) (HalvesRule.both (pm e)) (HalvesRule.top (pm e)) γ R √(32 / 15) ≤ exp (-(R / 19)) := by
  have mean : ∑ c, pp (pr fair) c * lmax (pool (fun β : Fin 2 → Bool => Rb (pm e) 1 β) c) = 1 / 4 := pm_both e1
  have k := failure_exp (pm_half e) hγ (WarmUp.batch_law coin_law) (hp := √(32 / 15)) (χ := 3 / 2) (by positivity) (by norm_num)
    (Or.inl ⟨by rw [mean, sq_sqrt (by norm_num)]; norm_num, pm_spread e1⟩) R
  rw [show (32 * (3 / 2) - 29 : ℝ) = 19 by norm_num] at k
  exact k

theorem num_failure : exp (-(((1000 : ℕ) : ℝ) / 19)) ≤ 1e-22 := by
  calc _ ≤ exp (-52) := exp_le_exp.mpr (by norm_num)
    _ = (exp 1 ^ 52)⁻¹ := by rw [← exp_natCast_mul, ← exp_neg]; norm_num
    _ ≤ ((2.7 : ℝ) ^ 52)⁻¹ := by
        have := exp_one_gt_d9
        gcongr; linarith
    _ ≤ _ := by norm_num

/-- **The example for `thm:automatic`.** The target is any normal law `N(m, H⁻¹)`, the errors are `e` and `-e`, a batch has four draws, and the warm-up has 1000 batches. With every step
up to `√(32/15)` and with `h² H ≤ 1/2` the algorithm stays in the bounds. The automatic step has both properties except with a probability of at most `10⁻²² + 3.7 · 10⁻⁶ √D`. -/
theorem pm_automatic [MeasurableSpace E] [BorelSpace E] (e1 : ‖e‖ = 1) (hγ : 0 < γ) {H : E →L[ℝ] E} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (m : E) :
    (∀ h, 0 < h → h ≤ √(32 / 15) → (∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 1 / 2 * ‖x‖ ^ 2) →
      CovKeeps m H (HalvesRule.run (Fin 2) fair (pm e) H m h γ) 0.716 1.267 ∧ Keeps m H (HalvesRule.run (Fin 2) fair (pm e) H m h γ) 0.716 1.267 1.767) ∧
    (draws 1000 (batch (Fin 2) coin) E).real {ω | ¬ (0 < WarmUp.step (pm e) H γ ω ∧ WarmUp.step (pm e) H γ ω ≤ √(32 / 15) ∧
      ∀ x, WarmUp.step (pm e) H γ ω ^ 2 * ⟪H x, x⟫ ≤ 1 / 2 * ‖x‖ ^ 2)} ≤ 1e-22 + 3.7e-6 * √(Module.finrank ℝ E) := by
  have tp : 0 < tr fair (pm e) := by
    have : ∀ i, ‖pm e i‖ ^ 2 = 1 := fun i => by
      rw [pm, norm_smul, e1, mul_one, norm_eq_abs, sq_abs]; rcases sign_cases i with a | a <;> rw [a] <;> norm_num
    simp only [tr, this, mul_one, fair_sum]; norm_num
  obtain ⟨hmax, hp, m0, -, le, p1, i, ii, -⟩ := automatic (J := Fin 2) (m := m) (γ := γ) (H := H) fair_nonneg fair_sum (pm_mean e) (by simp) coin_law sH posH hγ tp
  have p0 : 0 < hp := m0.trans_le le
  have s0 : 0 < √(32 / 15 : ℝ) := by positivity
  obtain rfl : hp = √(32 / 15) := le_antisymm ((pm_safe e1 hγ p0).mp ((p1 hp p0).mpr le_rfl)) ((p1 _ s0).mp ((pm_safe e1 hγ s0).mpr le_rfl))
  refine ⟨i, le_trans (measureReal_mono fun ω hω => ?_) ((ii 1000).trans (add_le_add ((pm_failure e1 hγ 1000).trans num_failure) le_rfl))⟩
  exact fun ⟨a, _, b, c⟩ => hω ⟨a, b, c⟩

end RTS.SafeStep
