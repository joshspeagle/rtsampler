import RTS.Cost.Subsampling.GaussianPriorBound

/-!
# Score noise that is not Gaussian (paper: `prop:f-laws`)

`informed`: score errors with a positive density `ρ` of finite information. `least`: among all laws with a given covariance the
Gaussian has the smallest information, so its bound is the largest. `midrange`: with errors `±σ` the midrange of `n` answers has
the variance `σ² 2^(1 - n)`, so no bound of the form `σ² / n` holds for every law with variance `σ²`. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.CostLocation

open CostSequential CostOracle CostBayes
open Oracle (lawOf chi ratio lintegral_lawOf shift_start ratio_facts measurable_ratio)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The errors have the information `I` for shifts along `u`. -/
def HasInfo (ρ : E → ℝ) (u : E) (I : ℝ) : Prop :=
  Tendsto (fun t : ℝ => chi ρ (t • u) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal I))

theorem HasInfo.fin {ρ : E → ℝ} {u : E} {I : ℝ} (h : HasInfo ρ u I) : ∀ᶠ t in 𝓝[≠] (0:ℝ), chi ρ (t • u) ≠ ∞ := by
  filter_upwards [h.eventually (gt_mem_nhds ENNReal.ofReal_lt_top), self_mem_nhdsWithin] with t ht t0 h
  rw [h, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at ht
  exact lt_irrefl _ ht

theorem HasInfo.real {ρ : E → ℝ} {u : E} {I : ℝ} (I0 : 0 ≤ I) (h : HasInfo ρ u I) :
    Tendsto (fun t : ℝ => (chi ρ (t • u)).toReal / t ^ 2) (𝓝[≠] 0) (𝓝 I) := by
  have := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  rw [ENNReal.toReal_ofReal I0] at this
  refine this.congr fun t => ?_
  rw [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_ofReal (sq_nonneg t)]

/-- The answer at the point `y`: the score of the Gaussian target with center `c`, with the error `z`. -/
noncomputable def ans (H : E →L[ℝ] E) (c y z : E) : E := -H (y - c) + z

variable {ρ : E → ℝ} [IsProbabilityMeasure (lawOf ρ)]

/-- The oracle of `prop:f-laws`: the errors have a positive density `ρ` with the information `I` for shifts along `H δ`. -/
theorem informed (mρ : Measurable ρ) (ρ0 : ∀ z, 0 < ρ z) (H : E →L[ℝ] E) {δ : E} {I : ℝ} (I0 : 0 ≤ I) (hI : HasInfo ρ (H δ) I) :
    Informed (lawOf ρ) (ans H) δ (fun t _ _ z => ratio ρ (t • H δ) z) (fun _ => 1) I where
  mG := by unfold ans; fun_prop
  mΛ t := (measurable_ratio mρ (t • H δ)).comp measurable_snd
  nn _ _ _ _ := (div_pos (ρ0 _) (ρ0 _)).le
  mb := measurable_const
  b0 _ := zero_le_one
  law t c y F hF := by
    have m : Measurable fun z => F (ans H c y z) := hF.comp (by unfold ans; fun_prop)
    rw [← shift_start mρ ρ0 (t • H δ) m]
    refine lintegral_congr fun z => ?_
    congr 1
    simp only [ans, map_sub, map_add, map_smul]; abel
  info := by
    have x0 : ∀ t : ℝ, 0 ≤ (chi ρ (t • H δ)).toReal := fun t => ENNReal.toReal_nonneg
    refine ⟨fun t => log (1 + (chi ρ (t • H δ)).toReal), ?_, ?_⟩
    · have h1 := hI.real I0
      have h0 := tendsto_zero h1
      have h2 : Tendsto (fun t : ℝ => (chi ρ (t • H δ)).toReal / t ^ 2 / (1 + (chi ρ (t • H δ)).toReal)) (𝓝[≠] 0) (𝓝 I) := by
        have := h1.div (h0.const_add 1) (by norm_num)
        rw [add_zero, div_one] at this
        exact this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h1 (fun t => ?_) fun t => ?_
      · have p : 0 < 1 + (chi ρ (t • H δ)).toReal := by linarith [x0 t]
        have := one_sub_inv_le_log_of_pos p
        rw [div_right_comm]
        refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) this) (sq_nonneg t)
        field_simp; ring
      · have p : 0 < 1 + (chi ρ (t • H δ)).toReal := by linarith [x0 t]
        have := log_le_sub_one_of_pos p
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
    · filter_upwards [hI.fin] with t ht
      have p : 0 < 1 + (chi ρ (t • H δ)).toReal := by linarith [x0 t]
      refine ⟨log_nonneg (by linarith [x0 t]), fun _ _ => le_of_eq ?_⟩
      obtain ⟨h1, -, h3⟩ := ratio_facts mρ ρ0 ht
      rw [mul_one, exp_log p, ← ofReal_integral_eq_lintegral_ofReal h1.integrable_sq (.of_forall fun z => sq_nonneg _)]
      congr 1; linarith

/-- The last claim of `prop:f-laws`: `⟪a, u⟫² ≤ Var ⟪z, a⟫ · I(u)` for every direction `a`. -/
theorem least (mρ : Measurable ρ) (ρ0 : ∀ z, 0 < ρ z) {u : E} {I : ℝ} (I0 : 0 ≤ I) (hI : HasInfo ρ u I) (a : E)
    (h2 : MemLp (fun z : E => ⟪z, a⟫) 2 (lawOf ρ)) : ⟪u, a⟫ ^ 2 ≤ Var[fun z : E => ⟪z, a⟫; lawOf ρ] * I := by
  refine ge_of_tendsto ((hI.real I0).const_mul _) ?_
  filter_upwards [hI.fin, self_mem_nhdsWithin] with t ht t0
  have t0 : t ≠ 0 := t0
  obtain ⟨h1, h3, h4⟩ := ratio_facts mρ ρ0 ht
  have k := likelihood_ratio_bound h2 h1 h3
  rw [h4, ← variance_eq_integral h2.aestronglyMeasurable.aemeasurable] at k
  have e : ∫ z : E, ⟪z, a⟫ * ratio ρ (t • u) z ∂lawOf ρ = ∫ z : E, ⟪z, a⟫ ∂lawOf ρ + t * ⟪u, a⟫ := by
    have := Oracle.integral_of_lintegral (P := lawOf ρ) (X := fun z : E => z + t • u) (Y := fun z => z)
        (measurable_id.add_const _) measurable_id
      (L := ratio ρ (t • u)) (fun z => (div_pos (ρ0 _) (ρ0 _)).le) (measurable_ratio mρ _) (fun F hF => shift_start mρ ρ0 _ hF)
      (T := fun z => ⟪z, a⟫) (by fun_prop)
    rw [← this]
    simp only [inner_add_left, real_inner_smul_left]
    rw [integral_add (h2.integrable one_le_two) (integrable_const _)]
    simp
  rw [e, add_sub_cancel_left, mul_pow] at k
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

/-- The bound for the law `ρ` is at most the bound for Gaussian errors with the same covariance: `⟪w, δ⟫² / I ≤ Var ⟪z, H⁻¹ w⟫`.
-/
theorem floor_le (mρ : Measurable ρ) (ρ0 : ∀ z, 0 < ρ z) {H J : E →L[ℝ] E} (HJ : ∀ x, H (J x) = x)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    {δ : E} {I : ℝ} (I0 : 0 < I) (hI : HasInfo ρ (H δ) I) (w : E) (h2 : MemLp (fun z : E => ⟪z, J w⟫) 2 (lawOf ρ)) :
    ⟪w, δ⟫ ^ 2 / I ≤ Var[fun z : E => ⟪z, J w⟫; lawOf ρ] := by
  have := least mρ ρ0 I0.le hI (J w) h2
  rw [sH, HJ, real_inner_comm] at this
  rwa [div_le_iff₀ I0]

/-! ### Two-point errors -/

/-- The answers for the center `c` with the errors `±σ`. -/
def two (c σ : ℝ) {n : ℕ} (s : Fin n → Bool) (k : Fin n) : ℝ := c + if s k then σ else -σ

/-- The mean of the largest and the smallest answer. -/
noncomputable def mid (c σ : ℝ) {n : ℕ} [NeZero n] (s : Fin n → Bool) : ℝ :=
  ((univ.sup' univ_nonempty (two c σ s)) + univ.inf' univ_nonempty (two c σ s)) / 2

theorem mid_sub {c σ : ℝ} (σ0 : 0 ≤ σ) {n : ℕ} [NeZero n] (s : Fin n → Bool) :
    mid c σ s - c = if s = fun _ => true then σ else if s = fun _ => false then -σ else 0 := by
  have hi : ∀ k, two c σ s k ≤ c + σ := fun k => by unfold two; split_ifs <;> linarith
  have lo : ∀ k, c - σ ≤ two c σ s k := fun k => by unfold two; split_ifs <;> linarith
  by_cases h1 : s = fun _ => true
  · rw [if_pos h1]
    have : two c σ s = fun _ => c + σ := by funext k; simp [two, h1]
    rw [mid, this, sup'_const, inf'_const]; ring
  · rw [if_neg h1]
    by_cases h2 : s = fun _ => false
    · rw [if_pos h2]
      have : two c σ s = fun _ => c + -σ := by funext k; simp [two, h2]
      rw [mid, this, sup'_const, inf'_const]; ring
    · rw [if_neg h2]
      obtain ⟨i, hi'⟩ : ∃ i, s i = false := by
        by_contra h; push Not at h
        exact h1 (funext fun i => by simpa using h i)
      obtain ⟨j, hj⟩ : ∃ j, s j = true := by
        by_contra h; push Not at h
        exact h2 (funext fun i => by simpa using h i)
      have a1 : univ.sup' univ_nonempty (two c σ s) = c + σ := by
        refine le_antisymm (sup'_le _ _ fun k _ => hi k) ?_
        have := le_sup' (two c σ s) (mem_univ j)
        rwa [show two c σ s j = c + σ by simp [two, hj]] at this
      have a2 : univ.inf' univ_nonempty (two c σ s) = c - σ := by
        refine le_antisymm ?_ (le_inf' _ _ fun k _ => lo k)
        have := inf'_le (two c σ s) (mem_univ i)
        rwa [show two c σ s i = c - σ by simp [two, hi', sub_eq_add_neg]] at this
      rw [mid, a1, a2]; ring

/-- Without a density the bound fails (text after the proof of `thm:floor`(i)): for `n` errors that are `σ` or `-σ` with probability one half each, the midrange has mean `c` and
variance `2 σ² / 2ⁿ`. For `n ≥ 3` this is below `σ² / n`. -/
theorem midrange (c : ℝ) {σ : ℝ} (σ0 : 0 < σ) {n : ℕ} [NeZero n] :
    (∑ s : Fin n → Bool, mid c σ s) / 2 ^ n = c ∧ (∑ s : Fin n → Bool, (mid c σ s - c) ^ 2) / 2 ^ n = 2 * σ ^ 2 / 2 ^ n ∧
      (3 ≤ n → n * ((∑ s : Fin n → Bool, (mid c σ s - c) ^ 2) / 2 ^ n) < σ ^ 2) := by
  have ne : (fun _ : Fin n => true) ≠ fun _ => false := fun h => by simpa using congrFun h 0
  have card : (univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  have p : (0:ℝ) < 2 ^ n := by positivity
  have e1 : ∑ s : Fin n → Bool, (mid c σ s - c) = 0 := by
    simp only [mid_sub σ0.le]
    have : ∀ s : Fin n → Bool, (if s = fun _ => true then σ else if s = fun _ => false then -σ else 0) =
        (if s = fun _ => true then σ else 0) + if s = fun _ => false then -σ else 0 := fun s => by
      by_cases h1 : s = fun _ => true
      · rw [if_pos h1, if_pos h1, if_neg (by rw [h1]; exact ne), add_zero]
      · rw [if_neg h1, if_neg h1, zero_add]
    simp only [this]
    rw [sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ]; simp
  have e2 : ∑ s : Fin n → Bool, (mid c σ s - c) ^ 2 = 2 * σ ^ 2 := by
    simp only [mid_sub σ0.le]
    have : ∀ s : Fin n → Bool, (if s = fun _ => true then σ else if s = fun _ => false then -σ else 0) ^ 2 =
        (if s = fun _ => true then σ ^ 2 else 0) + if s = fun _ => false then σ ^ 2 else 0 := fun s => by
      by_cases h1 : s = fun _ => true
      · rw [if_pos h1, if_pos h1, if_neg (by rw [h1]; exact ne), add_zero]
      · rw [if_neg h1, if_neg h1, zero_add]
        split_ifs <;> ring
    simp only [this]
    rw [sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ]; simp; ring
  refine ⟨?_, by rw [e2], fun h3 => ?_⟩
  · rw [sum_sub_distrib, sum_const, card, nsmul_eq_mul] at e1
    push_cast at e1
    rw [div_eq_iff p.ne']; linarith
  · rw [e2, ← mul_div_assoc, div_lt_iff₀ p]
    have k : ∀ m : ℕ, 3 ≤ m → 2 * m < 2 ^ m := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ]; omega
    have : (2 * n : ℝ) < 2 ^ n := by exact_mod_cast k n h3
    nlinarith [pow_pos σ0 2]

end RTS.CostLocation
