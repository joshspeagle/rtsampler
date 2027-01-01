import RTS.Langevin.GaussianLangevin.OptimalDamping

/-!
# The three limits of the step (paper: `eq:step-choice` and "The Three Limits of the Step" in the Online Supplement)

`N` observations in pre-whitened coordinates give the noise level `σ₁² = N` of one observation. A batch has `B` observations, `ε` and `ε₀` are the
budgets for the bias of the noise and of the steps, and `ω²` is the largest curvature. The step is
`h = min{2B/N, (12 ε B/N)^{1/2}, 2 ε₀^{1/2}/ω}`.

* `step_rule`: this is the largest step with the noise friction `γₙ = N h/(2B) ≤ 1`, the shift `γₙ h/6 ≤ ε` and the bias `ω² h²/4 ≤ ε₀`.
* `plateau`: at the first limit the shift is `B/(3N)`, so every batch size up to `3 ε N` has the cost of one pass within the budget `ε`.
* `crossings`: the two batch sizes at which the limits cross, and the condition `3 ε ω ≤ ε₀^{1/2}` for their order.
* `three_regimes`: the step, the friction and the cost in each of the three regimes.
* `no_second_regime`: for `3 ε ω > ε₀^{1/2}` the second limit is never active, and the step is constant from `B = ε₀^{1/2} N/ω` on.
* `one_percent`: for budgets of one percent the condition is `ω ≤ 10/3`.

The cost `passes` is the number of passes through the data for one effective sample of a direction with the variance `lam` at the total friction one.
An effective sample takes the time `2 lam` there, and a unit of time costs `B/h` gradients. This gives `lam/γₙ` passes (`passes_eq`). For `lam = 1` it
is the cost in `prop:refreshes` (`passes_one`).
-/

open Real

namespace RTS.StepRegimes

/-- **The step** `min{2B/N, (12 ε B/N)^{1/2}, 2 ε₀^{1/2}/ω}`. -/
noncomputable def step (N B ε ε₀ ω : ℝ) : ℝ := min (2 * B / N) (min √(12 * ε * B / N) (2 * √ε₀ / ω))

/-- The noise friction `γₙ = N h/(2B)`. -/
noncomputable def friction (N B h : ℝ) : ℝ := N * h / (2 * B)

/-- The cost of an effective sample in passes: the time `2 lam` at `B/h` gradients per unit of time, divided by `N`. -/
noncomputable def passes (N B h lam : ℝ) : ℝ := 2 * lam * (B / h) / N

variable {N B ε ε₀ ω h lam : ℝ}

theorem passes_eq (lam : ℝ) : passes N B h lam = lam / friction N B h := by
  rw [passes, friction, div_div_eq_mul_div, mul_div_assoc', div_div, mul_comm h N]; ring

/-- For the variance one the cost is that of `prop:refreshes`, the larger of the costs for a coordinate and for its square at the total friction one. -/
theorem passes_one (hN : 0 < N) (hB : 0 < B) (h0 : 0 < h) : passes N B h 1 = DampingChoice.worst N (friction N B h) 1 / N := by
  rw [passes_eq, (DampingChoice.partial_refresh hN (by rw [friction]; positivity)).1]; field_simp

theorem third_le (hω : 0 < ω) (e0 : 0 ≤ ε₀) (h0 : 0 ≤ h) : h ≤ 2 * √ε₀ / ω ↔ ω ^ 2 * h ^ 2 / 4 ≤ ε₀ := by
  rw [le_div_iff₀ hω, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow, sq_sqrt e0]
  constructor <;> intro k <;> linarith

/-- **A step is allowed by the three limits** `γₙ ≤ 1`, `γₙ h/6 ≤ ε` and `ω² h²/4 ≤ ε₀` exactly if it is at most `step N B ε ε₀ ω`. -/
theorem step_rule (hN : 0 < N) (hB : 0 < B) (hω : 0 < ω) (e0 : 0 ≤ ε₀) (h0 : 0 < h) :
    h ≤ step N B ε ε₀ ω ↔ friction N B h ≤ 1 ∧ friction N B h * h / 6 ≤ ε ∧ ω ^ 2 * h ^ 2 / 4 ≤ ε₀ := by
  have a : h ≤ 2 * B / N ↔ friction N B h ≤ 1 := by
    rw [friction, le_div_iff₀ hN, div_le_one (by positivity), mul_comm]
  have b : h ≤ √(12 * ε * B / N) ↔ friction N B h * h / 6 ≤ ε := by
    rw [le_sqrt' h0, friction, le_div_iff₀ hN, show N * h / (2 * B) * h / 6 = h ^ 2 * N / (12 * B) by field_simp; ring, div_le_iff₀ (by positivity)]
    constructor <;> intro k <;> linarith
  rw [step, le_min_iff, le_min_iff, a, b, third_le hω e0 h0.le]

section

variable (hN : 0 < N) (hB : 0 < B) (hε : 0 < ε) (e0 : 0 < ε₀) (hω : 0 < ω)
include hN hB

theorem first_second : (2 * B / N < √(12 * ε * B / N) ↔ B < 3 * ε * N) ∧ (2 * B / N ≤ √(12 * ε * B / N) ↔ B ≤ 3 * ε * N) := by
  have p : 0 < 4 * B * N := by positivity
  have e1 : (2 * B) ^ 2 * N = 4 * B * N * B := by ring
  have e2 : 12 * ε * B * N ^ 2 = 4 * B * N * (3 * ε * N) := by ring
  rw [lt_sqrt (by positivity), le_sqrt' (by positivity), div_pow, div_lt_div_iff₀ (by positivity) hN, div_le_div_iff₀ (by positivity) hN, e1, e2]
  exact ⟨mul_lt_mul_iff_right₀ p, mul_le_mul_iff_right₀ p⟩

include hε e0 hω

omit hB in
theorem second_third : (√(12 * ε * B / N) < 2 * √ε₀ / ω ↔ B < ε₀ * N / (3 * ε * ω ^ 2)) ∧
    (√(12 * ε * B / N) ≤ 2 * √ε₀ / ω ↔ B ≤ ε₀ * N / (3 * ε * ω ^ 2)) := by
  rw [sqrt_lt' (by positivity), sqrt_le_left (by positivity), div_pow, mul_pow, sq_sqrt e0.le, div_lt_div_iff₀ hN (by positivity),
    div_le_div_iff₀ hN (by positivity), lt_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> constructor <;> intro k <;> linarith

/-- **The two batch sizes at which the active limit changes.** The first limit is smaller than the second one exactly for `B < 3 ε N`, and the second one is
smaller than the third one exactly for `B < ε₀ N/(3 ε ω²)`. These two sizes are in this order exactly if `3 ε ω ≤ ε₀^{1/2}`. -/
theorem crossings : (2 * B / N < √(12 * ε * B / N) ↔ B < 3 * ε * N) ∧ (√(12 * ε * B / N) < 2 * √ε₀ / ω ↔ B < ε₀ * N / (3 * ε * ω ^ 2)) ∧
    (3 * ε * N ≤ ε₀ * N / (3 * ε * ω ^ 2) ↔ 3 * ε * ω ≤ √ε₀) := by
  refine ⟨(first_second (ε := ε) hN hB).1, (second_third (B := B) hN hε e0 hω).1, ?_⟩
  rw [le_div_iff₀ (by positivity), le_sqrt' (by positivity), show 3 * ε * N * (3 * ε * ω ^ 2) = (3 * ε * ω) ^ 2 * N by ring]
  exact mul_le_mul_iff_left₀ hN

omit hε in
/-- The friction and the cost at the third limit. -/
theorem third_friction (lam : ℝ) : friction N B (2 * √ε₀ / ω) = √ε₀ * N / (ω * B) ∧ passes N B (2 * √ε₀ / ω) lam = lam * (ω * B / (√ε₀ * N)) := by
  have f : friction N B (2 * √ε₀ / ω) = √ε₀ * N / (ω * B) := by rw [friction]; field_simp
  exact ⟨f, by rw [passes_eq, f, div_eq_mul_inv, inv_div]⟩

omit hε e0 hω in
/-- The friction and the cost at the first limit. -/
theorem first_friction (lam : ℝ) : friction N B (2 * B / N) = 1 ∧ passes N B (2 * B / N) lam = lam := by
  have f : friction N B (2 * B / N) = 1 := by rw [friction]; field_simp
  exact ⟨f, by rw [passes_eq, f, div_one]⟩

omit hε e0 hω in
/-- **The plateau of small batches** (text after `prop:refreshes`). At the step `2B/N` the friction is one, the shift of the noise is `B/(3N)`, which is within the budget
`ε` exactly for `B ≤ 3 ε N`, and for a standard normal target an effective sample costs one pass through the data. -/
theorem plateau : friction N B (2 * B / N) = 1 ∧ friction N B (2 * B / N) * (2 * B / N) / 6 = B / (3 * N) ∧ (B / (3 * N) ≤ ε ↔ B ≤ 3 * ε * N) ∧
    DampingChoice.worst N (friction N B (2 * B / N)) 1 / N = 1 := by
  have f := (first_friction hN hB 1).1
  refine ⟨f, by rw [f]; field_simp; norm_num, ?_, by rw [f, DampingChoice.worst_of_one_le hN one_pos le_rfl]; field_simp⟩
  rw [div_le_iff₀ (by positivity), show ε * (3 * N) = 3 * ε * N by ring]

/-- **The three regimes from small to large batches**, for `3 ε ω ≤ ε₀^{1/2}`. In the first one the friction is `1` and an effective sample costs `lam`
passes. In the second one the friction is `(3 ε N/B)^{1/2}`, and the cost grows like `B^{1/2}`. In the third one the friction is `ε₀^{1/2} N/(ω B)`, and the
cost grows like `B`. -/
theorem three_regimes (order : 3 * ε * ω ≤ √ε₀) (lam : ℝ) :
    (B ≤ 3 * ε * N → step N B ε ε₀ ω = 2 * B / N ∧ friction N B (step N B ε ε₀ ω) = 1 ∧ passes N B (step N B ε ε₀ ω) lam = lam) ∧
    (3 * ε * N ≤ B → B ≤ ε₀ * N / (3 * ε * ω ^ 2) → step N B ε ε₀ ω = √(12 * ε * B / N) ∧
      friction N B (step N B ε ε₀ ω) = √(3 * ε * N / B) ∧ passes N B (step N B ε ε₀ ω) lam = lam * √(B / (3 * ε * N))) ∧
    (ε₀ * N / (3 * ε * ω ^ 2) ≤ B → step N B ε ε₀ ω = 2 * √ε₀ / ω ∧
      friction N B (step N B ε ε₀ ω) = √ε₀ * N / (ω * B) ∧ passes N B (step N B ε ε₀ ω) lam = lam * (ω * B / (√ε₀ * N))) := by
  obtain ⟨a1, a2⟩ := first_second (ε := ε) hN hB
  obtain ⟨b1, b2⟩ := second_third (B := B) hN hε e0 hω
  have c := (crossings hN hB hε e0 hω).2.2.mpr order
  refine ⟨fun k => ?_, fun k k' => ?_, fun k => ?_⟩
  · have s : step N B ε ε₀ ω = 2 * B / N := min_eq_left (le_min (a2.mpr k) ((a2.mpr k).trans (b2.mpr (k.trans c))))
    rw [s]; exact ⟨rfl, first_friction hN hB lam⟩
  · have s : step N B ε ε₀ ω = √(12 * ε * B / N) := by
      rw [step, min_eq_left (b2.mpr k'), min_eq_right (not_lt.mp (a1.not.mpr k.not_gt))]
    have f : friction N B √(12 * ε * B / N) = √(3 * ε * N / B) := by
      rw [← sq_eq_sq₀ (by rw [friction]; positivity) (sqrt_nonneg _), friction, div_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      field_simp; norm_num
    rw [s, passes_eq, f, ← inv_div (3 * ε * N) B, sqrt_inv]; exact ⟨rfl, rfl, rfl⟩
  · have l := not_lt.mp (b1.not.mpr k.not_gt)
    have s : step N B ε ε₀ ω = 2 * √ε₀ / ω := by
      rw [step, min_eq_right l, min_eq_right (l.trans (not_lt.mp (a1.not.mpr (c.trans k).not_gt)))]
    rw [s]; exact ⟨rfl, third_friction hN hB e0 hω lam⟩

/-- **The case `3 ε ω > ε₀^{1/2}`.** The second limit is larger than the step for every batch size, so there is no second regime. The friction is `1` up to
`B = ε₀^{1/2} N/ω`. From there on the step is `2 ε₀^{1/2}/ω`, which does not depend on `B`, and the friction is `ε₀^{1/2} N/(ω B)`. -/
theorem no_second_regime (order : √ε₀ < 3 * ε * ω) (lam : ℝ) :
    step N B ε ε₀ ω < √(12 * ε * B / N) ∧
    (B ≤ √ε₀ * N / ω → step N B ε ε₀ ω = 2 * B / N ∧ friction N B (step N B ε ε₀ ω) = 1 ∧ passes N B (step N B ε ε₀ ω) lam = lam) ∧
    (√ε₀ * N / ω ≤ B → step N B ε ε₀ ω = 2 * √ε₀ / ω ∧
      friction N B (step N B ε ε₀ ω) = √ε₀ * N / (ω * B) ∧ passes N B (step N B ε ε₀ ω) lam = lam * (ω * B / (√ε₀ * N))) := by
  have c := not_le.mp ((crossings hN hB hε e0 hω).2.2.not.mpr order.not_ge)
  have lt : step N B ε ε₀ ω < √(12 * ε * B / N) := by
    rcases lt_or_ge B (3 * ε * N) with k | k
    · exact (min_le_left _ _).trans_lt ((first_second (ε := ε) hN hB).1.mpr k)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
        (not_le.mp ((second_third (B := B) hN hε e0 hω).2.not.mpr (c.trans_le k).not_ge))
  have s : step N B ε ε₀ ω = min (2 * B / N) (2 * √ε₀ / ω) := by
    have l : min (2 * B / N) (min √(12 * ε * B / N) (2 * √ε₀ / ω)) = min √(12 * ε * B / N) (min (2 * B / N) (2 * √ε₀ / ω)) := min_left_comm _ _ _
    rw [step, l] at lt ⊢
    exact min_eq_right (le_of_lt ((min_lt_iff.mp lt).resolve_left (lt_irrefl _)))
  refine ⟨lt, fun k => ?_, fun k => ?_⟩
  · rw [le_div_iff₀ hω] at k
    rw [s, min_eq_left (by rw [div_le_div_iff₀ hN hω]; linarith)]; exact ⟨rfl, first_friction hN hB lam⟩
  · rw [div_le_iff₀ hω] at k
    rw [s, min_eq_right (by rw [div_le_div_iff₀ hω hN]; linarith)]; exact ⟨rfl, third_friction hN hB e0 hω lam⟩

end

/-- **For budgets of one percent** the condition for three regimes is `ω ≤ 10/3`. -/
theorem one_percent : 3 * 0.01 * ω ≤ √0.01 ↔ ω ≤ 10 / 3 := by
  rw [show (0.01 : ℝ) = 0.1 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  constructor <;> intro k <;> linarith

end RTS.StepRegimes
