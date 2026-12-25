import RTS.LargeData.ReferencePath.FourthMomentsRun

/-!
# An example for the assumptions of the comparison (paper: `thm:large-data`)

The assumptions `Cmp` can hold for every width `e` between `0` and `1`, with constants that do not depend on `e`. The example is one-dimensional. The two batches have
the errors `1` and `-1`, the damping halves the velocity, and the score is `-y` for `|y| ≤ 1` and constant outside. `moments_ex` applies the main theorem of `BigMom` to it.
The data sets of the theorem are treated in `BigDataCmp`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigMomEx

open BigDefs GrowRuns
open ChainStep (mid)

/-- The score `-y`, cut at the distance one from the mode. -/
noncomputable def sc (y : ℝ) : ℝ := -max (-1) (min y 1)

/-- The errors of the two batches. -/
def er (b : Bool) (_ : ℝ) : ℝ := if b then 1 else -1

/-- The damping of the batches. -/
noncomputable def da (_ : Bool) (_ : ℝ) : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

theorem sc_bd (y : ℝ) : |sc y| ≤ 1 ∧ |sc y + y| ≤ y ^ 2 := by
  unfold sc
  rcases le_total y 1 with a | a
  · rw [min_eq_left a]
    rcases le_total (-1) y with b | b
    · rw [max_eq_right b, abs_neg, neg_add_cancel, abs_zero]; exact ⟨abs_le.mpr ⟨b, a⟩, sq_nonneg y⟩
    · rw [max_eq_left b]; refine ⟨by norm_num, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  · rw [min_eq_right a, max_eq_right (by norm_num)]; refine ⟨by norm_num, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

theorem sc_lip (x y : ℝ) : |sc x - sc y| ≤ |x - y| := by
  unfold sc
  rw [neg_sub_neg, abs_sub_comm]
  refine (abs_max_sub_max_le_max (-1) (min x 1) (-1) (min y 1)).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max x 1 y 1).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

/-- The assumptions hold with `C = 2` and `α = 1 / 2` for every `e`. -/
theorem cmp_ex {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1) : Cmp (E := ℝ) (fun _ : Bool => 1 / 2) (ContinuousLinearMap.id ℝ ℝ) sc er da 0 0 (e ^ 2) (1 - e ^ 2 / 2)
    √(1 - (1 - e ^ 2 / 2) ^ 2) e 2 (1 / 2) := by
  have g0 : 0 < e ^ 2 := by positivity
  have g1 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le e1
  have sm : ∀ {x r : ℝ}, 0 ≤ x → x ≤ r → e ^ 2 * x ≤ r := fun h0 h1 => (mul_le_of_le_one_left h0 g1).trans h1
  refine { p0 := fun _ => by norm_num, p1 := by norm_num, cs := by unfold sc; fun_prop, cn := fun b => continuous_const, cK := fun b => continuous_const, e0 := e0, e1 := e1,
           C1 := by norm_num, α0 := by norm_num, α1 := by norm_num, h0 := g0, hh := by linarith, c0 := by linarith, c1 := by linarith, hc := by linarith, σ0 := sqrt_nonneg _,
           hσ := sq_sqrt (by nlinarith), hq := by simpa using e0.le, mean := fun y => by simp [er], firm := fun b y v => ?_, gap := fun y v => ?_, lipK := fun x y v => ?_,
           lipn := fun x y => ?_, bdn := fun b y => ?_, bds := fun y => ?_, lips := fun x y => ?_, lin := fun y => ?_, nH := fun x => ?_ }
  · simp only [da, _root_.smul_apply, ContinuousLinearMap.id_apply, norm_smul, mul_pow, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_abs, sq_abs]
    norm_num; nlinarith [sq_nonneg v]
  · have k : ∑ b : Bool, (1 / 2 : ℝ) • da b y v = (1 / 2 : ℝ) • v := by
      simp only [da, _root_.smul_apply, ContinuousLinearMap.id_apply, Fintype.sum_bool]; module
    rw [k, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith
  · simp only [da, sub_self, norm_zero]; norm_num; positivity
  · simp only [er, sub_self, norm_zero, mul_zero]; norm_num
  · refine sm (norm_nonneg _) ?_
    cases b <;> norm_num [er]
  · exact sm (norm_nonneg _) ((sc_bd y).1.trans (by norm_num))
  · refine sm (norm_nonneg _) ((sc_lip x y).trans ?_)
    rw [norm_eq_abs]; linarith [abs_nonneg (x - y)]
  · refine sm (norm_nonneg _) ?_
    simp only [sub_zero, ContinuousLinearMap.id_apply, norm_eq_abs, sq_abs]
    exact (sc_bd y).2.trans (by linarith [sq_nonneg y])
  · refine sm (norm_nonneg _) ?_
    simp only [ContinuousLinearMap.id_apply]; linarith [norm_nonneg x]

/-- The main theorem of `BigMom` for the example: one bound of the fourth moments for all widths `e` and all runs of at most `T / e ^ 2` steps. -/
theorem moments_ex (T C₀ : ℝ) : ∃ M, 0 ≤ M ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ (ν : Measure Bool) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = 1 / 2) →
    ∀ (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ], ∫⁻ z, ENNReal.ofReal ((‖mid (e ^ 2) z - 0‖ / e) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → ∀ k : ℕ, k * e ^ 2 ≤ T →
    ∫⁻ o, ENNReal.ofReal ((‖mid (e ^ 2) (run (F0 (ContinuousLinearMap.id ℝ ℝ) er da 0 0 (e ^ 2) (1 - e ^ 2 / 2) √(1 - (1 - e ^ 2 / 2) ^ 2)) o.1 o.2 k) - 0‖ / e) ^ 4 +
      ‖(run (F0 (ContinuousLinearMap.id ℝ ℝ) er da 0 0 (e ^ 2) (1 - e ^ 2 / 2) √(1 - (1 - e ^ 2 / 2) ^ 2)) o.1 o.2 k).2‖ ^ 4 +
      ‖(run (F1 sc er da (e ^ 2) (1 - e ^ 2 / 2) √(1 - (1 - e ^ 2 / 2) ^ 2)) o.1 o.2 k).2‖ ^ 4) ∂paths μ ν ≤ ENNReal.ofReal M := by
  obtain ⟨M, M0, hM⟩ := BigMom.moments (E := ℝ) (C := 2) (α := 1 / 2) (T := T) (C₀ := C₀) (by norm_num)
  exact ⟨M, M0, fun e e0 e1 ν _ hν μ _ start k hk => hM (cmp_ex e0 e1) ν hν μ start k hk⟩

end RTS.BigMomEx
