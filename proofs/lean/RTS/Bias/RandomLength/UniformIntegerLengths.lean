import RTS.Bias.RandomLength.JitterWindowTempering

/-!
# The uniform law on the integers between two bounds (paper: `prop:random-length`, the example)

* `rsum`: Riemann sums `∑_{k < n K} g(k / K) / K` converge to `∫₀^β g` if `n K / K → β`.
* `law_ends`: the number of steps is uniform on the integers from `lo K` to `hi K`, where `lo K / K → α` and `hi K / K → β` with `α < β`. The lengths converge to the uniform law on
  `[α S, β S]`, and `adm_ends` gives the assumptions of `prop:random-length`. This contains the uniform law on `{1, …, K}` (`α = 0`, `β = 1`) and every jitter window.
* `loK`, `hiK`: the bounds that the experiments use, where the ends `(1 - w) y` and `(1 + w) y` of the window are rounded to the nearest integers and at least one step is made.
  `win_ends`: for `y = K / 2` the limits are `(1 - w) / 2` and `(1 + w) / 2`.
* `lev2_cos`: the noise level `cos ⟪v, x⟫` is bounded and has a bounded Lipschitz gradient.
* `logistic_window`: `prop:random-length`(i), (ii) for a logistic posterior with a Gaussian prior, the noise level `θ cos ⟪v₀, x⟫` and the rounded window of `±75%`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ZigRound

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasOne BiasSource BiasPath BiasRun BiasDrift
  BiasErgodic BiasGauss BiasPot BiasExp VaryMix VaryErg VaryAvg VaryBias VaryTemper ZigNoise ZigErg ZigBias ZigTemper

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

theorem seg_inf {c d : ℝ} [IsProbabilityMeasure (seg c d)] : (seg c d).support.Infinite := by
  haveI : NullSingletonClass (seg c d) := ⟨fun x => by rw [seg, Measure.smul_apply, measure_singleton, smul_zero]⟩
  exact noatoms_inf

/-- The uniform law on `[0, d]` charges every interval `(0, ε)`. -/
theorem seg_short {d : ℝ} (d0 : 0 < d) {ε : ℝ} (ε0 : 0 < ε) : 0 < seg 0 d (Ioo 0 ε) := by
  have s : Ioo 0 (min ε d) ⊆ Ioo 0 ε ∩ Ioc 0 d := fun x hx => ⟨⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩, hx.1, (hx.2.trans_le (min_le_right _ _)).le⟩
  rw [seg, sub_zero, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioo, smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (ne_of_gt (lt_of_lt_of_le ?_ (measure_mono s)))
  rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr (lt_min ε0 d0)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {g : E → ℝ} {sb Ls Gs : ℝ}

/-- **The assumptions of `prop:random-length` for the uniform law on the integers from `lo K` to `hi K`.** The gradient of `g` is Lipschitz, or `α = 0`. -/
theorem adm_ends (S0 : 0 < S) (h1 : ∀ K, 1 ≤ K → lo K ≤ hi K) (h2 : ∀ K, 1 ≤ K → hi K ≤ K) (hα : Tendsto (fun K : ℕ => (lo K : ℝ) / K) atTop (𝓝 α))
    (hβ : Tendsto (fun K : ℕ => (hi K : ℝ) / K) atTop (𝓝 β)) (ab : α < β) (hg : Lev g sb Ls) (alt : Lev2 g sb Ls Gs ∨ α = 0) :
    Adm g sb Ls Gs S (fun K => ui (lo K) (hi K)) (seg (α * S) (β * S)) := by
  have H := law_ends S0 h1 h2 hα hβ ab
  haveI := H.prob
  refine ⟨H, seg_inf, hg, alt.imp id fun h => fun ε ε0 => ?_⟩
  rw [h, zero_mul]
  exact seg_short (mul_pos (h ▸ ab) S0) ε0

end ends

/-! ### The window of the experiments -/

/-- The smallest number of steps: `(1 - w) y`, rounded to the nearest integer, and at least one. -/
noncomputable def loK (w y : ℝ) : ℕ := max 1 ⌊(1 - w) * y + 1 / 2⌋₊

/-- The largest number of steps: `(1 + w) y`, rounded to the nearest integer, and at least the smallest number. -/
noncomputable def hiK (w y : ℝ) : ℕ := max (loK w y) ⌊(1 + w) * y + 1 / 2⌋₊

theorem near_lim {n : ℕ → ℕ} {a c : ℝ} (h : ∀ K : ℕ, 1 ≤ K → |(n K : ℝ) - a * K| ≤ c) : Tendsto (fun K : ℕ => (n K : ℝ) / K) atTop (𝓝 a) := by
  have z : Tendsto (fun K : ℕ => c * (1 / (K : ℝ))) atTop (𝓝 0) := by simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
  have d : Tendsto (fun K : ℕ => (n K : ℝ) / K - a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ z
    filter_upwards [eventually_gt_atTop 0] with K hK
    have K0 : (0 : ℝ) < K := by exact_mod_cast hK
    have e : (n K : ℝ) / K - a = ((n K : ℝ) - a * K) * (1 / K) := by field_simp
    rw [e, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / K)]
    exact mul_le_mul_of_nonneg_right (h K hK) (by positivity)
  simpa using d.add_const a

theorem round_near {y : ℝ} (y0 : 0 ≤ y) : |((max 1 ⌊y + 1 / 2⌋₊ : ℕ) : ℝ) - y| ≤ 1 := by
  have f1 := Nat.floor_le (show 0 ≤ y + 1 / 2 by positivity)
  have f2 := Nat.lt_floor_add_one (y + 1 / 2)
  rw [Nat.cast_max, Nat.cast_one, abs_le]
  refine ⟨by linarith [le_max_right (1 : ℝ) (⌊y + 1 / 2⌋₊ : ℝ)], ?_⟩
  rcases max_cases (1 : ℝ) (⌊y + 1 / 2⌋₊ : ℝ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **The rounded window of half-width `w`** around the mean number `K / 2` of steps. -/
theorem win_ends {w : ℝ} (w0 : 0 < w) (w1 : w ≤ 1) :
    (∀ K : ℕ, 1 ≤ K → loK w (K / 2) ≤ hiK w (K / 2)) ∧ (∀ K : ℕ, 1 ≤ K → hiK w (K / 2) ≤ K) ∧
      Tendsto (fun K : ℕ => (loK w (K / 2) : ℝ) / K) atTop (𝓝 ((1 - w) / 2)) ∧ Tendsto (fun K : ℕ => (hiK w (K / 2) : ℝ) / K) atTop (𝓝 ((1 + w) / 2)) := by
  have up : ∀ {a : ℝ} {K : ℕ}, 1 ≤ K → a ≤ 2 → ⌊a * ((K : ℝ) / 2) + 1 / 2⌋₊ ≤ K := fun {a K} hK ha => by
    refine Nat.lt_succ_iff.mp ((Nat.floor_lt' (Nat.succ_ne_zero K)).mpr ?_)
    have : a * ((K : ℝ) / 2) ≤ 2 * ((K : ℝ) / 2) := mul_le_mul_of_nonneg_right ha (by positivity)
    push_cast; linarith
  refine ⟨fun K _ => le_max_left _ _, fun K hK => max_le (max_le hK (up hK (by linarith))) (up hK (by linarith)), near_lim (c := 1) fun K _ => ?_, near_lim (c := 1) fun K _ => ?_⟩
  · have := round_near (show 0 ≤ (1 - w) * ((K : ℝ) / 2) from mul_nonneg (by linarith) (by positivity))
    rwa [show (1 - w) / 2 * (K : ℝ) = (1 - w) * ((K : ℝ) / 2) by ring]
  · have m : ⌊(1 - w) * ((K : ℝ) / 2) + 1 / 2⌋₊ ≤ ⌊(1 + w) * ((K : ℝ) / 2) + 1 / 2⌋₊ :=
      Nat.floor_mono (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) le_rfl)
    have e : hiK w (K / 2) = max 1 ⌊(1 + w) * ((K : ℝ) / 2) + 1 / 2⌋₊ := by unfold hiK loK; rw [max_assoc, max_eq_right m]
    have := round_near (show 0 ≤ (1 + w) * ((K : ℝ) / 2) by positivity)
    rwa [e, show (1 + w) / 2 * (K : ℝ) = (1 + w) * ((K : ℝ) / 2) by ring]

/-! ### An example with a noise level that is not constant -/

section inst

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The noise level `cos ⟪v, x⟫` is bounded and has a bounded Lipschitz gradient. -/
theorem lev2_cos (v : E) : Lev2 (fun x : E => cos ⟪v, x⟫) 1 ‖v‖ (‖v‖ ^ 2) := by
  have ip : ∀ x y : E, |⟪v, x⟫ - ⟪v, y⟫| ≤ ‖v‖ * ‖x - y‖ := fun x y => by rw [← inner_sub_right]; exact abs_real_inner_le_norm _ _
  refine ⟨⟨by fun_prop, fun x => abs_cos_le_one _, fun x y => (abs_cos_sub_cos_le _ _).trans (ip x y)⟩, fun x => -sin ⟪v, x⟫ • v, fun x => ?_, fun x y => ?_⟩
  · refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    have h := ((innerSL ℝ v).hasFDerivAt (x := x)).cos
    refine h.congr_fderiv ?_
    ext y
    simp
  · have e : -sin ⟪v, x⟫ • v - -sin ⟪v, y⟫ • v = (sin ⟪v, y⟫ - sin ⟪v, x⟫) • v := by module
    rw [e, norm_smul, Real.norm_eq_abs, sq, mul_comm ‖v‖ ‖v‖, mul_assoc, mul_comm]
    refine mul_le_mul_of_nonneg_left ((abs_sin_sub_sin_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_sub_rev]; exact ip y x

local notation "nn" => (cod E : ℝ)

/-- **`prop:random-length`(i), (ii) for a logistic posterior with a Gaussian prior**, the noise level `θ cos ⟪v₀, x⟫` and the rounded jitter window of `±75%`. -/
theorem logistic_window [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (lm0 : 0 < lm)
    (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {ι : Type*} [Fintype ι] (v : ι → E) (v₀ : E) :
    ∃ L : E → ℝ, (∃ C₀ : ℝ, ∀ x, L x = ⟪x, A x⟫ / 2 + ∑ i, log (1 + exp ⟪v i, x⟫) + C₀) ∧ IsProbabilityMeasure (pos L) ∧
      ∀ S lam Θ : ℝ, 0 < S → 0 < lam → 0 ≤ Θ → ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a aₙ : E → ℝ,
        (∀ K ≥ K₀, ∀ θ : ℝ, |θ| ≤ Θ → Erg (Vk L (fun x => θ * cos ⟪v₀, x⟫) 1 (S / K) (ui (loK (3 / 4) (K / 2)) (hiK (3 / 4) (K / 2))) K) (wt lam) C ρ M' (μ K θ)) ∧
        Potv L (seg (1 / 8 * S) (7 / 8 * S)) lam (srv L (seg (1 / 8 * S) (7 / 8 * S))) a ∧
        Potv L (seg (1 / 8 * S) (7 / 8 * S)) lam (nsv L (seg (1 / 8 * S) (7 / 8 * S)) fun x => cos ⟪v₀, x⟫ ^ 2) aₙ ∧
        ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ θ : ℝ, |θ| ≤ Θ → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ y, f y ∂μ K θ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * θ ^ 2 * (S / K) ^ 2 * ∫ x, aₙ x * f x ∂pos L| ≤
            ε * (S / K) ^ 2 := by
  obtain ⟨C₀, m, b, M, Γ, γ, h⟩ := GapMix.logistic sA lm0 hA v
  refine ⟨_, ⟨C₀, fun x => by simp only [add_zero]⟩, h.prob, fun S lam Θ S0 l0 Θ0 => ?_⟩
  obtain ⟨w1, w2, w3, w4⟩ := win_ends (w := 3 / 4) (by norm_num) (by norm_num)
  rw [show (1 - 3 / 4 : ℝ) / 2 = 1 / 8 by norm_num] at w3
  rw [show (1 + 3 / 4 : ℝ) / 2 = 7 / 8 by norm_num] at w4
  obtain ⟨C, ρ, M', K₀, μ, a, aₙ, h1, h2, h3, -, h4⟩ := random_state h hD S0 l0 Θ0 zero_le_one (norm_nonneg v₀) (sq_nonneg ‖v₀‖)
    (adm_ends S0 w1 w2 w3 w4 (by norm_num) (lev2_cos v₀).lev (.inl (lev2_cos v₀)))
  exact ⟨C, ρ, M', K₀, μ, a, aₙ, h1, h2, h3, h4⟩

end inst

end RTS.ZigRound
