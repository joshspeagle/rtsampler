import RTS.Bias.AveragedStep.TaylorChains
/-!
# Taylor expansion of even functions (tool for `res:finiteD`(i))

A smooth function that is even in its last variable and equals `c s⁴ + O(s⁵)` for each value of the
parameters equals `c s⁴ + O(s⁶)` uniformly on bounded sets of parameters (`even_six`).
-/
open Real Filter Topology Asymptotics Finset
open scoped ContDiff Nat

namespace RTS.FinDTay
open AvgTaylor

/-- A number that is `O(s)` as `s ↓ 0` vanishes. -/
theorem zero_of {a M : ℝ} (h : ∀ᶠ s : ℝ in 𝓝[>] 0, |a| ≤ M * s) : a = 0 := by
  have ht : Tendsto (fun s : ℝ => M * s) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => M * s) (𝓝 0) (𝓝 (M * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto ht h
  exact abs_eq_zero.mp (le_antisymm this (abs_nonneg a))

theorem small_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s ≤ 1 := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs using ⟨hs.1, hs.2.le⟩

/-- The coefficients of a polynomial that is `O(s^k)` vanish below order `k`. -/
theorem coef (k : ℕ) : ∀ (a : ℕ → ℝ) (n : ℕ) (M : ℝ),
    (∀ᶠ s : ℝ in 𝓝[>] 0, |∑ i ∈ range n, a i * s ^ i| ≤ M * s ^ k) → ∀ i < k, i < n → a i = 0 := by
  induction k with
  | zero => intro a n M _ i hi; omega
  | succ k ih =>
    intro a n M h i hi hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have key : ∀ s : ℝ, ∑ i ∈ range (n + 1), a i * s ^ i = s * (∑ i ∈ range n, a (i + 1) * s ^ i) + a 0 := by
      intro s
      rw [sum_range_succ', mul_sum, pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    have a0 : a 0 = 0 := by
      refine zero_of (M := |M| + ∑ i ∈ range n, |a (i + 1)|) ?_
      filter_upwards [h, small_ev] with s hs h1
      rw [key s] at hs
      have h2 : |∑ i ∈ range n, a (i + 1) * s ^ i| ≤ ∑ i ∈ range n, |a (i + 1)| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (pow_nonneg h1.1.le i)]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h1.1.le h1.2)
      have h3 : |a 0| ≤ |s * (∑ i ∈ range n, a (i + 1) * s ^ i) + a 0| + |s * (∑ i ∈ range n, a (i + 1) * s ^ i)| := by
        have := abs_sub (s * (∑ i ∈ range n, a (i + 1) * s ^ i) + a 0) (s * (∑ i ∈ range n, a (i + 1) * s ^ i))
        simpa using this
      have h4 : |s * (∑ i ∈ range n, a (i + 1) * s ^ i)| ≤ s * ∑ i ∈ range n, |a (i + 1)| := by
        rw [abs_mul, abs_of_pos h1.1]; exact mul_le_mul_of_nonneg_left h2 h1.1.le
      have h5 : M * s ^ (k + 1) ≤ |M| * s := by
        have : s ^ (k + 1) ≤ s := by
          rw [pow_succ]; exact mul_le_of_le_one_left h1.1.le (pow_le_one₀ h1.1.le h1.2)
        calc M * s ^ (k + 1) ≤ |M| * s ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (le_abs_self M) (pow_nonneg h1.1.le _)
          _ ≤ |M| * s := by gcongr
      nlinarith
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact a0
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ih (fun i => a (i + 1)) n M ?_ j (by omega) (by omega)
      filter_upwards [h, small_ev] with s hs h1
      rw [key s, a0, add_zero, abs_mul, abs_of_pos h1.1, pow_succ] at hs
      have : s * |∑ i ∈ range n, a (i + 1) * s ^ i| ≤ s * (M * s ^ k) := by linarith
      exact le_of_mul_le_mul_left this h1.1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Even functions.** A pointwise expansion `c s⁴ + O(s⁵)` of an even function improves to `c s⁴ + O(s⁶)`,
uniformly in bounded parameters. -/
theorem even_six {F : X × ℝ → ℝ} (hF : ContDiff ℝ (6 : ℕ) F) (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (x : X) (c : ℝ), ‖x‖ ≤ R →
    (∀ s, F (x, -s) = F (x, s)) → ((fun s : ℝ => F (x, s) - c * s ^ 4) =O[𝓝 0] fun s => s ^ 5) →
      ∀ s : ℝ, |s| ≤ 1 → |F (x, s) - c * s ^ 4| ≤ C * |s| ^ 6 := by
  obtain ⟨B, B0, hB⟩ := line hF R 1
  refine ⟨B, B0, fun x c hx even hO => ?_⟩
  set a : ℕ → ℝ := fun i => (i ! : ℝ)⁻¹ * der F i (x, 0) (0, 1) with ha
  have hT : ∀ s : ℝ, |s| ≤ 1 → |F (x, s) - ∑ i ∈ range 6, a i * s ^ i| ≤ B * |s| ^ 6 := by
    intro s hs
    have hn : ‖((0 : X), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have := hB (x, 0) (0, 1) (by simpa [Prod.norm_def] using hx) s (by rw [hn, mul_one]; exact hs)
    rw [hn, mul_one] at this
    have e : ((x, 0) : X × ℝ) + s • ((0 : X), (1 : ℝ)) = (x, s) := by simp
    rw [e] at this
    refine le_of_eq_of_le ?_ this
    congr 2
    exact sum_congr rfl fun i _ => by simp only [ha]; ring
  obtain ⟨M, hM⟩ := hO.bound
  have hM' : ∀ᶠ s : ℝ in 𝓝[>] 0, |F (x, s) - c * s ^ 4| ≤ M * s ^ 5 := by
    filter_upwards [nhdsWithin_le_nhds hM, small_ev] with s hs h1
    simpa [abs_of_pos h1.1] using hs
  set b : ℕ → ℝ := fun i => a i - if i = 4 then c else 0 with hb
  have hbs : ∀ s : ℝ, ∑ i ∈ range 6, b i * s ^ i = ∑ i ∈ range 6, a i * s ^ i - c * s ^ 4 := by
    intro s; simp [hb, sum_range_succ]; ring
  have hb0 : ∀ i < 5, i < 6 → b i = 0 := by
    refine coef 5 b 6 (B + M) ?_
    filter_upwards [hM', small_ev] with s hs h1
    have h2 := hT s (by rw [abs_of_pos h1.1]; exact h1.2)
    rw [abs_of_pos h1.1] at h2
    have h3 : B * s ^ 6 ≤ B * s ^ 5 := by
      gcongr ?_ * ?_
      exact pow_le_pow_of_le_one h1.1.le h1.2 (by norm_num)
    rw [hbs s]
    rw [abs_le] at *
    constructor <;> linarith [h2.1, h2.2, hs.1, hs.2]
  have hp : ∀ s : ℝ, ∑ i ∈ range 6, a i * s ^ i = c * s ^ 4 + b 5 * s ^ 5 := by
    intro s
    have h := hbs s
    rw [sum_range_succ, sum_eq_zero (fun i hi => by
      rw [hb0 i (by simpa using hi) (by have := mem_range.mp hi; omega), zero_mul])] at h
    linarith
  have h5 : b 5 = 0 := by
    refine zero_of (M := B) ?_
    filter_upwards [small_ev] with s h1
    have e1 := hT s (by rw [abs_of_pos h1.1]; exact h1.2)
    have e2 := hT (-s) (by rw [abs_neg, abs_of_pos h1.1]; exact h1.2)
    rw [hp, abs_of_pos h1.1] at e1
    rw [hp, abs_neg, abs_of_pos h1.1, even] at e2
    have e3 : |b 5| * s ^ 5 ≤ B * s * s ^ 5 := by
      have : |b 5| * s ^ 5 = |b 5 * s ^ 5| := by rw [abs_mul, abs_of_pos (pow_pos h1.1 5)]
      rw [this]
      rw [abs_le] at *
      constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]
    exact le_of_mul_le_mul_right e3 (pow_pos h1.1 5)
  intro s hs
  have := hT s hs
  rw [hp, h5, zero_mul, add_zero] at this
  exact this

end RTS.FinDTay
