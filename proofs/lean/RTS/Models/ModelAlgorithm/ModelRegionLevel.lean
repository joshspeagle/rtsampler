import RTS.Models.PoissonModels.ModelDefs

/-!
# The level of the region (paper: `thm:models`)

A slow function of a weight `N` is at most a small power of `1 / h` where `N` is at most a multiple of `log (1 / h)`. `level` shows
that the multiple may grow: there is a level `l h` with `l h / log (1 / h) → ∞` such that the slow function is at most `h ^ (-ε)` for
every `ε > 0` and all small `h` where `N ≤ l h + 3`. Where `N > l h`, every power of `h` is made up for by `exp (θ N)` (`far`), for
every `θ > 0`. The second chain of the theorem makes the step of the algorithm where `N ≤ l h`.
-/

open Real Filter Topology

namespace RTS.MdlRunLevel

open StepExpansion

/-- **A diagonal argument.** If each of countably many conditions holds for all small `h`, then so does the condition with a number
`n h` that tends to infinity. -/
theorem diagonal {P : ℕ → ℝ → Prop} (hP : ∀ n, ∀ᶠ h in 𝓝[>] (0 : ℝ), P n h) :
    ∃ n : ℝ → ℕ, Tendsto n (𝓝[>] 0) atTop ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), P (n h) h := by
  classical
  refine ⟨fun h => Nat.findGreatest (fun m => P m h) ⌊h⁻¹⌋₊, tendsto_atTop.mpr fun m => ?_, ?_⟩
  · have t : Tendsto (fun h : ℝ => ⌊h⁻¹⌋₊) (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
    filter_upwards [t.eventually_ge_atTop m, hP m] with h h1 h2
    exact Nat.le_findGreatest h1 h2
  · filter_upwards [hP 0] with h h0
    exact Nat.findGreatest_spec (P := fun m => P m h) (Nat.zero_le _) h0

theorem log_top : Tendsto (fun h : ℝ => log (1 / h)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem small_one : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < 1 := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with h hh
  exact ⟨hh.1, hh.2⟩

variable {Z : Type*} {N G : Z → ℝ}

/-- **The level.** On the region `N ≤ l h + 3` the function `G` is at most `h ^ (-ε)`, for every `ε > 0` and all small `h`. -/
theorem level (hG : ∀ θ : ℝ, 0 < θ → ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |G z| ≤ A * exp (θ * N z)) :
    ∃ l : ℝ → ℝ, Tendsto (fun h => l h / log (1 / h)) (𝓝[>] 0) atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z, N z ≤ l h + 3 → |G z| ≤ h ^ (-ε) := by
  have hP : ∀ n : ℕ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z, N z ≤ n * log (1 / h) + 3 → |G z| ≤ h ^ (-(2 / (n + 1 : ℝ))) := fun n => by
    obtain ⟨A, A0, hA⟩ := hG (1 / (n + 1) ^ 2) (by positivity)
    have n1 : (0 : ℝ) < n + 1 := by positivity
    filter_upwards [log_top.eventually_ge_atTop ((n + 1) * (A + 3)), small_one] with h ht hh z hz
    obtain ⟨t, et⟩ : ∃ t, t = log (1 / h) := ⟨_, rfl⟩
    rw [← et] at ht hz
    have t0 : 0 ≤ t := le_trans (by positivity) ht
    have e1 : h ^ (-(2 / (n + 1 : ℝ))) = exp (2 * t / (n + 1)) := by
      rw [rpow_def_of_pos hh.1, et, one_div, log_inv]; congr 1; ring
    have a1 : A + 3 ≤ t / (n + 1) := by rw [le_div_iff₀ n1]; linarith
    have a2 : 1 / (n + 1 : ℝ) ^ 2 * N z ≤ t / (n + 1) + 3 := by
      have b1 : 1 / (n + 1 : ℝ) ^ 2 * N z ≤ 1 / (n + 1 : ℝ) ^ 2 * (n * t + 3) := by gcongr
      have b2 : 1 / (n + 1 : ℝ) ^ 2 * (n * t + 3) ≤ t / (n + 1) + 3 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        have : (t / (n + 1) + 3) * (n + 1 : ℝ) ^ 2 = t * (n + 1) + 3 * (n + 1 : ℝ) ^ 2 := by field_simp
        rw [this]
        nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n, sq_nonneg (n : ℝ)]
      exact b1.trans b2
    have a3 : A ≤ exp (A - 1) := by linarith [add_one_le_exp (A - 1)]
    rw [e1]
    calc |G z| ≤ A * exp (1 / (n + 1) ^ 2 * N z) := hA z
      _ ≤ exp (A - 1) * exp (t / (n + 1) + 3) := by gcongr
      _ = exp (A + 2 + t / (n + 1)) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (2 * t / (n + 1)) := by
          refine exp_le_exp.mpr ?_
          have : 2 * t / (n + 1 : ℝ) = t / (n + 1) + t / (n + 1) := by ring
          linarith
  obtain ⟨n, tn, hn⟩ := diagonal hP
  refine ⟨fun h => n h * log (1 / h), ?_, fun ε ε0 => ?_⟩
  · refine (tendsto_natCast_atTop_atTop.comp tn).congr' ?_
    filter_upwards [log_top.eventually_gt_atTop 0] with h h0
    rw [Function.comp_apply, mul_div_cancel_right₀ _ h0.ne']
  · obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
    filter_upwards [hn, small_one, tn.eventually_ge_atTop m] with h h1 h2 h3 z hz
    refine (h1 z hz).trans (rpow_le_rpow_of_exponent_ge h2.1 h2.2.le (neg_le_neg ?_))
    have m1 : (m : ℝ) ≤ n h := by exact_mod_cast h3
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ ε0] at hm
    nlinarith

variable {l : ℝ → ℝ}

theorem level_top (hl : Tendsto (fun h => l h / log (1 / h)) (𝓝[>] 0) atTop) : Tendsto l (𝓝[>] 0) atTop := by
  refine (hl.atTop_mul_atTop₀ log_top).congr' ?_
  filter_upwards [log_top.eventually_gt_atTop 0] with h h0
  rw [div_mul_cancel₀ _ h0.ne']

/-- **Outside the region every power of `h` is dominated.** -/
theorem far (hl : Tendsto (fun h => l h / log (1 / h)) (𝓝[>] 0) atTop) (p : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ 1 → ∀ x, 0 ≤ x → l h < x → 1 ≤ C * h ^ p * exp (θ * x) := by
  have ev := (hl.eventually_ge_atTop (p / θ)).and (log_top.eventually_gt_atTop 0)
  obtain ⟨h₁, h10, hh₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ev
  have h10 : 0 < h₁ := h10
  refine ⟨1 + (h₁ ^ p)⁻¹, by positivity, fun h h0 h1 x x0 hx => ?_⟩
  have e1 : 1 ≤ exp (θ * x) := one_le_exp (by positivity)
  rcases le_or_gt h h₁ with k | k
  · obtain ⟨a, b⟩ := hh₁ ⟨h0, k⟩
    rw [div_le_div_iff₀ hθ b] at a
    have c : 1 ≤ h ^ p * exp (θ * x) := by
      have e : h ^ p = exp (-(p * log (1 / h))) := by
        rw [one_div, log_inv, ← rpow_natCast, rpow_def_of_pos h0]; congr 1; ring
      rw [e, ← exp_add]
      exact one_le_exp (by nlinarith)
    have : 0 ≤ (h₁ ^ p)⁻¹ * h ^ p * exp (θ * x) := by positivity
    linarith
  · have c : 1 ≤ (h₁ ^ p)⁻¹ * h ^ p := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; gcongr
    calc (1 : ℝ) ≤ ((h₁ ^ p)⁻¹ * h ^ p) * 1 := by linarith
      _ ≤ ((h₁ ^ p)⁻¹ * h ^ p) * exp (θ * x) := by gcongr
      _ ≤ _ := by gcongr; linarith

/-- A condition that holds for all small `h` holds on an interval. -/
theorem interval {P : ℝ → Prop} (hP : ∀ᶠ h in 𝓝[>] (0 : ℝ), P h) : ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h, 0 < h → h ≤ h₀ → P h := by
  obtain ⟨h₁, h10, hh₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hP
  have h10 : 0 < h₁ := h10
  exact ⟨min h₁ 1, by positivity, min_le_right _ _, fun h h0 hh => hh₁ ⟨h0, hh.trans (min_le_left _ _)⟩⟩

end RTS.MdlRunLevel
