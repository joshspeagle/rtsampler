import RTS.LargeData.WarmUp.WarmUpStep

/-!
# The measured rule and a fixed bound of the mean excess (paper: `thm:large-data`, `thm:warm-up`)

`thm:warm-up` compares the picked step with the largest step that satisfies the rule with the true means and thresholds larger by a fixed factor. The second of these thresholds is of the order `1 / N` for `N` data, and
events of this probability are not seen in a fixed number of batches. Here the second threshold is a constant `η`. The probability that the picked step is larger than the largest step `hp` of this rule then has a
bound that depends only on the spread of the two quantities.

* `exists_soft`: the step `hp`. One of the two means is equal to its threshold there.
* `soft_mono`: smaller steps satisfy the rule as well.
* `soft_over`: the picked step is rarely larger than `hp`.
* `pick_low`: a step that satisfies the measured rule for every batch is at most the picked step.
-/

open MeasureTheory ProbabilityTheory Real Finset Filter Topology

namespace RTS.BigWarmRule

open AlgoRuleStep CutSharp WarmRule

variable {Ω : Type*} [Fintype Ω] {R : ℕ} {μ : Ω → ℝ} {s : Ω × Ω → ℝ} {l : Ω → ℝ} {γ ρ t z η : ℝ}

/-- The excess grows with the step. -/
theorem ex_mono {h h' x : ℝ} (h0 : 0 ≤ h) (hh : h ≤ h') (x0 : 0 ≤ x) : ex h x ≤ ex h' x := by
  unfold ex
  have : h ^ 2 * x ≤ h' ^ 2 * x := by gcongr
  exact max_le_max (by linarith) le_rfl

/-- **The largest step of the rule with the bound `η` of the mean excess.** One of the two means is equal to its threshold there. -/
theorem exists_soft (z0 : 0 < z) (η0 : 0 < η) (pos : 0 < ∑ c, pp μ c * s c) : ∃ hp, 0 < hp ∧ hp ^ 2 * ∑ c, pp μ c * s c ≤ z ∧ ∑ a, μ a * ex hp (l a) ≤ η ∧
    (hp ^ 2 * ∑ c, pp μ c * s c = z ∨ ∑ a, μ a * ex hp (l a) = η) := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ c, pp μ c * s c := ⟨_, rfl⟩
  rw [← hS] at pos ⊢
  have p1 : 0 < √(z / S) := sqrt_pos.mpr (by positivity)
  have e1 : √(z / S) ^ 2 * S = z := by rw [sq_sqrt (by positivity)]; field_simp
  rcases le_or_gt (∑ a, μ a * ex √(z / S) (l a)) η with h | h
  · exact ⟨√(z / S), p1, e1.le, h, Or.inl e1⟩
  · have c : Continuous fun h : ℝ => ∑ a, μ a * ex h (l a) := by unfold ex; fun_prop
    have e0 : ∑ a, μ a * ex 0 (l a) = 0 := sum_eq_zero fun a _ => by unfold ex; norm_num
    obtain ⟨hp, ⟨a, b⟩, e⟩ := intermediate_value_Icc p1.le c.continuousOn (show η ∈ Set.Icc _ _ from ⟨by simp only [e0]; exact η0.le, h.le⟩)
    have e : ∑ a, μ a * ex hp (l a) = η := e
    have hp0 : 0 < hp := lt_of_le_of_ne a fun k => by rw [← k, e0] at e; exact η0.ne e
    refine ⟨hp, hp0, ?_, e.le, Or.inr e⟩
    rw [← e1]; gcongr

/-- Smaller steps satisfy the rule as well. -/
theorem soft_mono (p0 : ∀ a, 0 ≤ μ a) (s0 : ∀ c, 0 ≤ s c) (l0 : ∀ a, 0 ≤ l a) {h hp : ℝ} (h0 : 0 ≤ h) (hh : h ≤ hp) (a : hp ^ 2 * ∑ c, pp μ c * s c ≤ z)
    (b : ∑ a, μ a * ex hp (l a) ≤ η) : h ^ 2 * ∑ c, pp μ c * s c ≤ z ∧ ∑ a, μ a * ex h (l a) ≤ η := by
  have S0 : 0 ≤ ∑ c, pp μ c * s c := sum_nonneg fun c _ => mul_nonneg (mul_nonneg (p0 _) (p0 _)) (s0 c)
  refine ⟨le_trans (by gcongr) a, (sum_le_sum fun a _ => ?_).trans b⟩
  exact mul_le_mul_of_nonneg_left (ex_mono h0 hh (l0 a)) (p0 a)

/-- **A step that satisfies the measured rule is at most the picked step.** -/
theorem pick_low (s0 : ∀ c, 0 ≤ s c) (l0 : ∀ a, 0 ≤ l a) (hγ : 0 < γ) (ρ0 : 0 < ρ) (b : Fin R → Ω × Ω) {h : ℝ} (h0 : 0 < h) (c1 : h ≤ 0.4 / √ρ)
    (c2 : ∀ c, h ^ 2 * s c ≤ 0.4) (c3 : ∀ a, h ^ 2 * l a ≤ 3 / 2) : h ≤ pick s l γ ρ b := by
  refine ((pick_spec s0 l0 hγ ρ0 b).2 h h0).mp ⟨c1, ?_, ?_⟩
  · unfold mn
    rw [← mul_div_assoc, mul_sum]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) ((sum_le_sum fun r _ => c2 (b r)).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  · have e : ∀ a, ex h (l a) = 0 := fun a => max_eq_right (by linarith [c3 a])
    have : mn (ex2 l h) b = 0 := by unfold mn ex2; simp only [e]; simp
    rw [this]
    have : 0 ≤ tanh (γ * h / 2) := by rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.mpr (by positivity)) (cosh_pos _).le
    positivity

variable {W : Type*} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P] [MeasurableSpace (Ω × Ω)] [MeasurableSingletonClass (Ω × Ω)]
  {b : Fin R → W → Ω × Ω}

/-- **The picked step is rarely larger than the largest step of the rule with the bound `η`.** At `hp` one of the two means is equal to its threshold, and `κ` bounds the second moment of the
contribution of one batch to this mean, relative to the square of the mean. The number `0.41 tanh (γ hp / 2)` of the measured rule is at most `(1 - t) η`. -/
theorem soft_over (D : Draws (pp μ) b P) (p1 : ∑ a, μ a = 1) (s0 : ∀ c, 0 ≤ s c) (l0 : ∀ a, 0 ≤ l a) (hγ : 0 < γ)
    (t0 : 0 < t) (t1 : t < 1) {κ : ℝ} (κ1 : 1 < κ) {hp : ℝ} (h0 : 0 < hp) (η0 : 0 < η) (small : 0.41 * tanh (γ * hp / 2) ≤ (1 - t) * η)
    (hκ : (hp ^ 2 * ∑ c, pp μ c * s c = 0.4 / (1 - t) ∧ Spread (pp μ) s κ) ∨ (∑ a, μ a * ex hp (l a) = η ∧ Spread (pp μ) (ex2 l hp) κ)) (ρ : W → ℝ) :
    P.real {ω | hp < pick s l γ (ρ ω) fun r => b r ω} ≤ exp (-(R * t ^ 2 / (2 * (κ - 1 + t / 3)))) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, exp_zero]; exact measureReal_le_one
  have R0 : (0:ℝ) < R := by exact_mod_cast hR
  have d : 0 < 1 - t := by linarith
  -- a larger picked step satisfies the measured rule at `hp`
  have down : ∀ ω, hp < pick s l γ (ρ ω) (fun r => b r ω) → hp ^ 2 * mn s (fun r => b r ω) ≤ 0.4 ∧
      mn (ex2 l hp) (fun r => b r ω) ≤ 0.41 * tanh (γ * hp / 2) := fun ω hω => by
    have ne : {h | 0 < h ∧ Meas s l γ (ρ ω) (fun r => b r ω) h}.Nonempty := by
      by_contra k
      rw [Set.not_nonempty_iff_eq_empty] at k
      unfold pick at hω
      rw [k, Real.sSup_empty] at hω
      linarith
    obtain ⟨h, ⟨-, hm⟩, lt⟩ := exists_lt_of_lt_csSup ne hω
    have ok := mono (fun _ => by positivity) (fun r => s0 _) (fun _ => by positivity) (fun x => l0 _) hγ h0 lt.le
      ((meas_ok _ _).mp hm).2
    have := (meas_ok (ρ := (0.4 / hp) ^ 2) (fun r => b r ω) hp).mpr ⟨by
      rw [sqrt_sq (by positivity)]; apply le_of_eq; field_simp, ok⟩
    exact this.2
  rcases hκ with ⟨e, k⟩ | ⟨e, k⟩
  · have pos : 0 < ∑ c, pp μ c * s c := by
      have : 0 < hp ^ 2 * ∑ c, pp μ c * s c := by rw [e]; positivity
      exact (pos_iff_pos_of_mul_pos this).mp (by positivity)
    refine le_trans (measureReal_mono fun ω hω => ?_) (D.low s0 κ1 t0 pos k)
    have a := (down ω hω).1
    unfold mn at a
    rw [Set.mem_setOf_eq]
    have e' : hp ^ 2 * ((1 - t) * ∑ c, pp μ c * s c) = 0.4 := by
      rw [mul_left_comm, e]; field_simp
    rw [← e'] at a
    have := le_of_mul_le_mul_left a (by positivity)
    rwa [div_le_iff₀ R0, mul_comm] at this
  · have m1 := mean_half (l := l) p1 hp
    refine le_trans (measureReal_mono fun ω hω => ?_) (D.low (ex2_nonneg l hp) κ1 t0 (by rw [m1, e]; exact η0) k)
    have a := (down ω hω).2.trans small
    unfold mn at a
    rw [Set.mem_setOf_eq, m1, e]
    rw [div_le_iff₀ R0] at a
    linarith

end RTS.BigWarmRule
