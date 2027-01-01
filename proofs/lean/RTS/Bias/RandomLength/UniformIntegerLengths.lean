import RTS.Bias.RandomLength.JitterWindowTempering

/-!
# The uniform law on the integers between two bounds (paper: `prop:random-length`, the example)

* `rsum`: Riemann sums `∑_{k < n K} g(k / K) / K` converge to `∫₀^β g` if `n K / K → β`.
* `law_ends`: the number of steps is uniform on the integers from `lo K` to `hi K`, where `lo K / K → α` and `hi K / K → β` with `α < β`. The lengths converge to the uniform law on
  `[α S, β S]`. This contains the uniform law on `{1, …, K}` (`α = 0`, `β = 1`) and every jitter window.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ZigRound

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasOne BiasSource BiasPath BiasRun BiasDrift
  BiasErgodic BiasGauss BiasPot BiasExp VaryMix VaryErg VaryAvg VaryBias ZigNoise ZigErg ZigBias ZigTemper

universe u

/-! ### Riemann sums -/

theorem range_diff {f : ℕ → ℝ} {a b : ℕ} {c : ℝ} (h : ∀ k, k < a ∨ k < b → ‖f k‖ ≤ c) :
    ‖∑ k ∈ Finset.range a, f k - ∑ k ∈ Finset.range b, f k‖ ≤ c * |(a : ℝ) - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [norm_sub_rev, abs_sub_comm]
    exact this (fun k hk => h k hk.symm) (le_of_not_ge hab)
  have hab' : (b : ℝ) ≤ a := by exact_mod_cast hab
  rw [← Finset.sum_Ico_eq_sub _ hab, abs_of_nonneg (by linarith)]
  refine (norm_sum_le_of_le _ fun k hk => h k (.inl (Finset.mem_Ico.mp hk).2)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab, mul_comm]

/-- **Riemann sums** up to `n K`, where `n K / K → β`. -/
theorem rsum {n : ℕ → ℕ} {β : ℝ} (hn : ∀ K, 1 ≤ K → n K ≤ K + 1) (hβ : Tendsto (fun K : ℕ => (n K : ℝ) / K) atTop (𝓝 β)) (β1 : β ≤ 1) {g : ℝ → ℝ} (cg : Continuous g) :
    Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (n K), g (k / K) * (1 / K)) atTop (𝓝 (∫ s in (0 : ℝ)..β, g s)) := by
  have β0 : 0 ≤ β := ge_of_tendsto' hβ fun K => by positivity
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn cg.continuousOn
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have z : Tendsto (fun K : ℕ => B * (|(n K : ℝ) / K - β| + 1 / K)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ => |(n K : ℝ) / K - β|) atTop (𝓝 0) := by simpa using (hβ.sub_const β).abs
    simpa using (h1.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul B
  have d : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (n K), g (k / K) * (1 / K) - ∑ k ∈ Finset.range ⌊β * (K : ℝ)⌋₊, g (k / K) * (1 / K)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ z
    filter_upwards [eventually_gt_atTop 0] with K hK
    have K0 : (0 : ℝ) < K := by exact_mod_cast hK
    have fl : ⌊β * (K : ℝ)⌋₊ ≤ K := Nat.floor_le_of_le (mul_le_of_le_one_left K0.le β1)
    refine (range_diff (c := B * (1 / K)) fun k hk => ?_).trans ?_
    · have k1 : k ≤ K := by have := hn K hK; omega
      have k1' : (k : ℝ) ≤ K := by exact_mod_cast k1
      rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / K)]
      exact mul_le_mul_of_nonneg_right (hB _ ⟨by positivity, (div_le_one K0).mpr k1'⟩) (by positivity)
    · have f1 := Nat.floor_le (show 0 ≤ β * (K : ℝ) by positivity)
      have f2 := Nat.lt_floor_add_one (β * (K : ℝ))
      have t : |(n K : ℝ) - ⌊β * (K : ℝ)⌋₊| ≤ |(n K : ℝ) - β * K| + 1 := by
        refine (abs_sub_le _ (β * K) _).trans (add_le_add le_rfl ?_)
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      have e : |(n K : ℝ) / K - β| = |(n K : ℝ) - β * K| * (1 / K) := by
        rw [show (n K : ℝ) / K - β = ((n K : ℝ) - β * K) * (1 / K) by field_simp, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / K)]
      rw [e, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ B0
      calc 1 / (K : ℝ) * |(n K : ℝ) - ⌊β * (K : ℝ)⌋₊| ≤ 1 / (K : ℝ) * (|(n K : ℝ) - β * K| + 1) := mul_le_mul_of_nonneg_left t (by positivity)
        _ = _ := by ring
  have s := d.add (WienerIntegral.riemann cg β0)
  rw [zero_add] at s
  exact s.congr fun K => by ring

/-! ### The uniform law on the integers between two bounds -/

/-- The uniform law on the integers from `lo` to `hi`. -/
noncomputable def ui (lo hi k : ℕ) : ℝ := if k ∈ Finset.Icc lo hi then ((Finset.Icc lo hi).card : ℝ)⁻¹ else 0

/-- The uniform law on the interval `[c, d]`. -/
noncomputable def seg (c d : ℝ) : Measure ℝ := ENNReal.ofReal (d - c)⁻¹ • volume.restrict (Ioc c d)

theorem int_seg {c d : ℝ} (h : c < d) (F : ℝ → ℝ) : ∫ T, F T ∂seg c d = (d - c)⁻¹ * ∫ T in c..d, F T := by
  have : 0 < d - c := by linarith
  rw [seg, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, intervalIntegral.integral_of_le h.le]

theorem ui_sum {lo hi K : ℕ} (hK : hi ≤ K) (F : ℕ → ℝ) : ∑ k ∈ Finset.range (K + 1), ui lo hi k * F k = ((Finset.Icc lo hi).card : ℝ)⁻¹ * ∑ k ∈ Finset.Icc lo hi, F k := by
  have sub : Finset.Icc lo hi ⊆ Finset.range (K + 1) := fun k hk => by
    have := (Finset.mem_Icc.mp hk).2
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.mul_sum, ← Finset.sum_subset sub fun k _ hk => by rw [ui, if_neg hk, zero_mul]]
  exact Finset.sum_congr rfl fun k hk => by rw [ui, if_pos hk]

section ends

variable {S α β : ℝ} {lo hi : ℕ → ℕ}

/-- **The uniform law on the integers from `lo K` to `hi K`**, where `lo K / K → α` and `hi K / K → β` with `α < β`. The lengths converge to the uniform law on `[α S, β S]`. -/
theorem law_ends (S0 : 0 < S) (h1 : ∀ K, 1 ≤ K → lo K ≤ hi K) (h2 : ∀ K, 1 ≤ K → hi K ≤ K) (hα : Tendsto (fun K : ℕ => (lo K : ℝ) / K) atTop (𝓝 α))
    (hβ : Tendsto (fun K : ℕ => (hi K : ℝ) / K) atTop (𝓝 β)) (ab : α < β) : Law S (fun K => ui (lo K) (hi K)) (seg (α * S) (β * S)) := by
  have α0 : 0 ≤ α := ge_of_tendsto' hα fun K => by positivity
  have β1 : β ≤ 1 := le_of_tendsto hβ (by
    filter_upwards [eventually_gt_atTop 0] with K hK
    have K0 : (0 : ℝ) < K := by exact_mod_cast hK
    rw [div_le_one K0]; exact_mod_cast h2 K hK)
  have cd : α * S < β * S := mul_lt_mul_of_pos_right ab S0
  have ne : ∀ K, 1 ≤ K → (Finset.Icc (lo K) (hi K)).Nonempty := fun K hK => Finset.nonempty_Icc.mpr (h1 K hK)
  refine ⟨⟨?_⟩, ?_, fun K hK => ⟨fun k => ?_, ?_⟩, fun G cG => ?_⟩
  · have : 0 < β * S - α * S := by linarith
    rw [seg, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ this.ne', ENNReal.ofReal_one]
  · refine Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Ioc).mono fun T hT => ⟨?_, hT.2.trans (mul_le_of_le_one_left S0.le β1)⟩) _
    exact (mul_nonneg α0 S0.le).trans hT.1.le
  · unfold ui; split_ifs <;> positivity
  · have := ui_sum (lo := lo K) (h2 K hK) fun _ => 1
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
    rw [this, inv_mul_cancel₀ (by exact_mod_cast (ne K hK).card_pos.ne')]
  · have hβ' : Tendsto (fun K : ℕ => ((hi K + 1 : ℕ) : ℝ) / K) atTop (𝓝 β) := by
      have := hβ.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [add_zero] at this
      exact this.congr fun K => by push_cast; ring
    have key : ∀ g : ℝ → ℝ, Continuous g → Tendsto (fun K : ℕ => ∑ k ∈ Finset.Icc (lo K) (hi K), g (k / K) * (1 / K)) atTop (𝓝 (∫ s in α..β, g s)) := fun g cg => by
      have r := (rsum (n := fun K => hi K + 1) (fun K hK => Nat.succ_le_succ (h2 K hK)) hβ' β1 cg).sub
        (rsum (n := lo) (fun K hK => ((h1 K hK).trans (h2 K hK)).trans (Nat.le_succ K)) hα (ab.le.trans β1) cg)
      rw [intervalIntegral.integral_interval_sub_left (cg.intervalIntegrable _ _) (cg.intervalIntegrable _ _)] at r
      refine r.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with K hK
      rw [← Finset.sum_Ico_eq_sub _ ((h1 K hK).trans (Nat.le_succ _))]
      exact Finset.sum_congr (by ext k; simp [Nat.lt_succ_iff]) fun _ _ => rfl
    have c := key (fun _ => 1) continuous_const
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at c
    have ab0 : β - α ≠ 0 := by linarith
    have r := (key (fun s => G (S * s)) (cG.comp (by fun_prop))).div c ab0
    have i := intervalIntegral.integral_comp_mul_left (a := α) (b := β) G S0.ne'
    rw [smul_eq_mul, mul_comm S α, mul_comm S β] at i
    have e3 : (∫ s in α..β, G (S * s)) / (β - α) = ∫ T, G T ∂seg (α * S) (β * S) := by
      rw [i, int_seg cd, ← sub_mul]; field_simp
    rw [e3] at r
    refine r.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have K0 : (0 : ℝ) < K := by exact_mod_cast hK
    have c0 : (0 : ℝ) < (Finset.Icc (lo K) (hi K)).card := by exact_mod_cast (ne K hK).card_pos
    rw [ui_sum (h2 K hK) fun k => G (k * (S / K)), Pi.div_apply, ← Finset.sum_mul, ← Finset.sum_mul, mul_div_mul_right _ _ (by positivity : (1 : ℝ) / K ≠ 0), Finset.sum_const,
      nsmul_eq_mul, mul_one, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; ring

end ends

end RTS.ZigRound
