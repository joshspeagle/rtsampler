import Mathlib

/-!
# Refresh factors close to `1 - γ_r h`

For `D → ∞` the partial refresh multiplies the velocity by `(1 + T)^{-1/2}`, where `T` is the limit of `ν² D`. `Near γ_r h T` says that this factor lies
between `1 - γ_r h` and `1 - γ_r h + (3/2) (γ_r h)²`. Two refreshes have this property: the one with the factor `1 - γ_r h` (`Near.of_eq`), and the one of
the paper, with `T = 2 γ_r h` and the factor `(1 + 2 γ_r h)^{-1/2}` (`Near.of_level`). The proofs write the factor as `1 - γ' h` with a rate `γ'` that may
change with `h` (`Near.rate`). `Near.tendsto`: the rate tends to `γ_r`.
-/

open Real Filter Topology

namespace RTS.RefreshFactor

/-- The factor `(1 + T)^{-1/2}` of the refresh is `1 - γ_r h` up to `(3/2) (γ_r h)²`. -/
def Near (γr h T : ℝ) : Prop := 1 / √(1 + T) ∈ Set.Icc (1 - γr * h) (1 - γr * h + 3 / 2 * (γr * h) ^ 2)

theorem Near.of_eq {γr h T : ℝ} (e : 1 / √(1 + T) = 1 - γr * h) : Near γr h T := by
  rw [Near, e]; exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩

/-- The factor is `1 - γ' h` with a rate `γ'` close to `γ_r`. -/
theorem Near.rate {γr h T : ℝ} (N : Near γr h T) (h0 : 0 < h) (T0 : 0 ≤ T) :
    ∃ γ', 0 ≤ γ' ∧ γ' ≤ γr ∧ γr - γ' ≤ 3 / 2 * γr ^ 2 * h ∧ 1 / √(1 + T) = 1 - γ' * h := by
  obtain ⟨lo, up⟩ := N
  have s1 : 1 / √(1 + T) ≤ 1 := by rw [div_le_one (by positivity), one_le_sqrt]; linarith
  refine ⟨(1 - 1 / √(1 + T)) / h, div_nonneg (by linarith) h0.le, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ h0]; linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h0]; linarith
  · rw [div_mul_cancel₀ _ h0.ne']; ring

/-- The refresh of the paper, `T = 2 γ_r h`. -/
theorem Near.of_level {γr h T : ℝ} (hr : 0 ≤ γr) (h0 : 0 < h) (hT : T = 2 * γr * h) : Near γr h T := by
  have x0 : 0 ≤ γr * h := by positivity
  have T0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / √(1 + T) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have s2 : s ^ 2 * (1 + 2 * (γr * h)) = 1 := by
    rw [hs, div_pow, one_pow, sq_sqrt (by linarith), hT, show 2 * γr * h = 2 * (γr * h) by ring]
    field_simp
  have s1 : s ≤ 1 := by nlinarith
  have lo : 1 - γr * h ≤ s := by
    by_contra hc
    push Not at hc
    have : 0 ≤ 1 - γr * h := by linarith
    have q : s ^ 2 ≤ (1 - γr * h) ^ 2 := pow_le_pow_left₀ s0.le hc.le 2
    have q2 : s ^ 2 < (1 - γr * h) ^ 2 := pow_lt_pow_left₀ hc s0.le two_ne_zero
    nlinarith [mul_nonneg x0 (sq_nonneg (γr * h)), sq_nonneg (γr * h)]
  have up : s ≤ 1 - γr * h + 3 / 2 * (γr * h) ^ 2 := by
    have ex : γr * h * (2 * s ^ 2) = 1 - s ^ 2 := by linear_combination s2
    have key : 0 ≤ (1 - s) ^ 3 * (8 * s ^ 2 + 9 * s + 3) := by have : 0 ≤ 1 - s := by linarith
                                                               positivity
    have e : (1 - γr * h + 3 / 2 * (γr * h) ^ 2 - s) * (8 * s ^ 4) = (1 - s) ^ 3 * (8 * s ^ 2 + 9 * s + 3) := by
      linear_combination (-4 * s ^ 2 + 3 * (γr * h * (2 * s ^ 2) + (1 - s ^ 2))) * ex
    have p4 : 0 < 8 * s ^ 4 := by positivity
    have := nonneg_of_mul_nonneg_left (e ▸ key) p4
    linarith
  rw [Near, ← hs]; exact ⟨lo, up⟩

/-- For small steps the factor is `1 - γ_r h + o(h)`. -/
theorem Near.tendsto {γr : ℝ} {h T : ℕ → ℝ} (h0 : ∀ j, 0 < h j) (hl : Tendsto h atTop (𝓝 0)) (N : ∀ j, Near γr (h j) (T j)) :
    Tendsto (fun j => (1 - 1 / √(1 + T j)) / h j) atTop (𝓝 γr) := by
  have b : Tendsto (fun j => γr - 3 / 2 * γr ^ 2 * h j) atTop (𝓝 γr) := by simpa using (hl.const_mul (3 / 2 * γr ^ 2)).const_sub γr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le b tendsto_const_nhds (fun j => ?_) fun j => ?_
  · rw [le_div_iff₀ (h0 j)]; linarith [(N j).2]
  · rw [div_le_iff₀ (h0 j)]; linarith [(N j).1]

end RTS.RefreshFactor
