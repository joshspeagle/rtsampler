import RTS.Adjusted.NoisyTests.WhitenedCost
import RTS.Adjusted.NoisyTests.PenaltyExample

/-!
# Noisy accept tests on whitened targets (paper: `prop:penalty-white`, parts (i) to (iii))

Every coordinate of the target has variance one. An effective sample of the coordinate that moves least then costs at least
`D σ₁²` datum-gradients with a penalty test (`white_penalty`) and at least `D σ₁² / 4` with any rule that sees one normal
estimate of the log ratio and satisfies detailed balance (`white_any_rule`), for batches of every size. `penalty` and
`any_rule` are the versions for noise of covariance `σ₁² diag c` with `∑ⱼ cⱼ = D`, where only the coordinates with `cⱼ ≠ 0`
need variance one.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.WhitePenalty

open TestChain AnyProposal TextCleanPenalty WhiteScalar WhiteFloor

/-! ### The mean acceptance probability of a pair and its swap -/

theorem cap_eq (s : ℝ) : Penalty.cap s = ENNReal.ofReal (2 * Tuning.Phi (-s / 2)) := by
  rw [Penalty.cap, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
  congr 1
  exact (ofReal_cdf _ _).symm

/-- The penalty test, `f(w) + e^{-w} f(-w) = 2f(w) ≤ 2Φ(-s/2) (1 + e^{-w})`, also without noise. -/
theorem pen_pair (s : ℝ≥0) (w : ℝ) : 2 * (Penalty.accN s w).toReal ≤ 2 * Tuning.Phi (-(s : ℝ) / 2) * (1 + exp (-w)) := by
  have b := accN_balance s w
  have fin : ∀ w, Penalty.accN s w ≠ ∞ := fun w => ne_top_of_le_ne_top ENNReal.one_ne_top (accN_le_one _ _)
  have l1 : ∀ w, (Penalty.accN s w).toReal ≤ 1 := fun w => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (accN_le_one s w)
  rcases eq_or_ne s 0 with rfl | hs
  · have h := congrArg ENNReal.toReal b
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at h
    have h2 := mul_le_mul_of_nonneg_right (l1 (-w)) (exp_pos (-w)).le
    rw [NNReal.coe_zero, neg_zero, zero_div, ExPenalty.Phi_zero]
    rw [NNReal.coe_zero] at h h2 l1
    linarith [l1 w]
  · have p := Penalty.accN_pair hs w
    have P0 := Tuning.Phi_pos (-(s : ℝ) / 2)
    rw [Penalty.e, b, cap_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at p
    have t := ENNReal.toReal_mono ENNReal.ofReal_ne_top p
    rw [ENNReal.toReal_add (fin w) (fin w), ENNReal.toReal_ofReal (by positivity)] at t
    linarith

/-- Every rule, `f(w) + e^{-w} f(-w) = 2f(w) ≤ e^{-v/8} (1 + e^{-w})`. Without noise only the balance at `w` is used. -/
theorem rule_pair {a : ℝ → ℝ} (ha : Measurable a) (a0 : ∀ y, 0 ≤ a y) (a1 : ∀ y, a y ≤ 1) {v : ℝ≥0} (w : ℝ)
    (hdb : v ≠ 0 → ∀ w, AnyRule.acc a v w = exp (-w) * AnyRule.acc a v (-w))
    (hw : AnyRule.acc a v w = exp (-w) * AnyRule.acc a v (-w)) :
    2 * AnyRule.acc a v w ≤ exp (-(v : ℝ) / 8) * (1 + exp (-w)) := by
  have l1 : ∀ w, AnyRule.acc a v w ≤ 1 := fun w => by
    have := integral_mono (AnyRule.integrable_rule ha a0 a1 w v) (integrable_const (1 : ℝ)) a1
    simpa [AnyRule.acc] using this
  rcases eq_or_ne v 0 with rfl | hv
  · have h2 := mul_le_mul_of_nonneg_left (l1 (-w)) (exp_pos (-w)).le
    rw [NNReal.coe_zero, neg_zero, zero_div, exp_zero]
    linarith [l1 w]
  · have p := AnyRule.acc_pair ha a0 a1 hv (hdb hv) w
    linarith

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

variable {q : Kernel (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D))} [IsMarkovKernel q]
  {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
  {T : Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))} {Λ : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ}

/-- If every direction carries noise, a move without noise is no move. -/
theorem eq_of_len {c : Fin D → ℝ} (c0 : ∀ j, 0 ≤ c j) (h : ∀ j, c j ≠ 0) {z : Eu × Eu} (hz : len c z ≤ 0) : z.2 = z.1 := by
  have e := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (c0 j) (sq_nonneg (z.2 j - z.1 j))).mp
    (le_antisymm hz (len_nonneg c0 z))
  ext j
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp (e j (mem_univ j))).resolve_left (h j)))

omit [IsMarkovKernel q] [IsProbabilityMeasure μ] in
theorem mean_le {B : Eu × Eu → ℝ} (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q)) :
    ∫⁻ z in T, ENNReal.ofReal (B z) ∂(μ ⊗ₘ q) ≤ ENNReal.ofReal (∫ z, B z ∂(μ ⊗ₘ q)) := by
  rw [ofReal_integral_eq_lintegral_ofReal iB (.of_forall B0)]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

/-! ### The penalty test -/

/-- **`prop:penalty-white`(iii) for the penalty test.** Noise of covariance `σ₁² diag c` with `∑ⱼ cⱼ = D`, any proposal kernel
`q` and any target `μ` whose coordinates with `cⱼ ≠ 0` have variance one. -/
theorem penalty (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T)
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {s : Eu × Eu → ℝ≥0} (hs : Measurable s)
    (hsw : ∀ z, s z.swap = s z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q))
    {σ2 : ℝ} (σ0 : 0 < σ2) {c : Fin D → ℝ} (c0 : ∀ j, 0 ≤ c j) (cD : ∑ j, c j = D)
    (hv : ∀ j, c j ≠ 0 → Var[fun x : Eu => x j; μ] = 1) (hn : ∀ z, σ2 * len c z ≤ (s z : ℝ) ^ 2 * B z) :
    (mh q _ (measurable_pen hT hs hΛ.measW)).IsReversible μ ∧
    ∀ i, c i ≠ 0 →
    (∀ j, c j ≠ 0 → ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i ≤ ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ j) →
    ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i ≤
      ENNReal.ofReal (4 * (∫ z, B z ∂(μ ⊗ₘ q)) / (D * σ2 + ∫ z, B z ∂(μ ⊗ₘ q))) ∧
    ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
      (_ : ReversibleChain.Chain Q ℱ (mh q _ (measurable_pen hT hs hΛ.measW)) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      D * σ2 ≤ avar * ∫ z, B z ∂(μ ⊗ₘ q) := by
  have bal := pen_balance hTs hΛ.odd hsw
  refine ⟨reversible (hA := measurable_pen hT hs hΛ.measW) hT hΛ (pen_le_one s)
    (fun z hz => Set.indicator_of_notMem hz _) bal, fun i hi hmin => ?_⟩
  have F := WhiteFloor.floor (hA := measurable_pen hT hs hΛ.measW) hT hΛ (pen_le_one s)
    (fun z hz => Set.indicator_of_notMem hz _) bal c0 cD hv (N := fun z => ENNReal.ofReal (B z)) (by fun_prop) one_pos σ0
    (integral_nonneg B0) (mean_le B0 iB) (fun z hz _ _ => by
      rw [pen, Set.indicator_of_mem hz, ENNReal.toReal_ofReal (B0 _), ENNReal.toReal_ofReal (B0 _)]
      refine pair_cost zero_le_one (sq_nonneg (s z : ℝ)) ENNReal.toReal_nonneg (exp_pos _).le (pen_pair (s z) (Λ z))
        (penalty_cap (s z).coe_nonneg) (hn z) ?_ (B0 _) (B0 _)
      have := hn z.swap
      rwa [len_swap, hsw] at this) hi hmin
  simpa only [one_mul] using F

/-- **`prop:penalty-white`(i).** Penalty tests on a target whose coordinates have variance one, for every proposal kernel `q`.
The coordinate that moves least has a squared jump of at most `4 E B / (D σ₁² + E B)`, and an effective sample of it costs at
least `D σ₁²` datum-gradients, whatever the mean batch size is. -/
theorem white_penalty (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T)
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {s : Eu × Eu → ℝ≥0} (hs : Measurable s)
    (hsw : ∀ z, s z.swap = s z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q))
    {σ2 : ℝ} (σ0 : 0 < σ2) (hv : ∀ j, Var[fun x : Eu => x j; μ] = 1) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (s z : ℝ) ^ 2 * B z) :
    (mh q _ (measurable_pen hT hs hΛ.measW)).IsReversible μ ∧
    ∀ i, (∀ j, ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i ≤ ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ j) →
    ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i ≤
      ENNReal.ofReal (4 * (∫ z, B z ∂(μ ⊗ₘ q)) / (D * σ2 + ∫ z, B z ∂(μ ⊗ₘ q))) ∧
    ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
      (_ : ReversibleChain.Chain Q ℱ (mh q _ (measurable_pen hT hs hΛ.measW)) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      D * σ2 ≤ avar * ∫ z, B z ∂(μ ⊗ₘ q) := by
  obtain ⟨h1, h2⟩ := penalty hT hTs hΛ hs hsw mB B0 iB σ0 (c := fun _ => 1) (fun _ => zero_le_one) (by simp) (fun j _ => hv j)
    (fun z => by rw [len_one]; exact hn z)
  exact ⟨h1, fun i hmin => h2 i one_ne_zero fun j _ => hmin j⟩

/-! ### Every rule -/

/-- **`prop:penalty-white`(iii) for every rule.** If some directions carry no noise, moves along them are tested without noise,
and detailed balance is needed at the noise level zero as well. -/
theorem any_rule (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T)
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {v : Eu × Eu → ℝ≥0} (hvm : Measurable v)
    (hvw : ∀ z, v z.swap = v z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q))
    {σ2 : ℝ} (σ0 : 0 < σ2) {c : Fin D → ℝ} (c0 : ∀ j, 0 ≤ c j) (cD : ∑ j, c j = D)
    (hv : ∀ j, c j ≠ 0 → Var[fun x : Eu => x j; μ] = 1) (hn : ∀ z, σ2 * len c z ≤ (v z : ℝ) * B z)
    {a : ℝ≥0 → ℝ → ℝ} (ha : Measurable (Function.uncurry a)) (a0 : ∀ s y, 0 ≤ a s y) (a1 : ∀ s y, a s y ≤ 1)
    (hdb : ∀ s, (s ≠ 0 ∨ ∃ j, c j = 0) → ∀ w, AnyRule.acc (a s) s w = exp (-w) * AnyRule.acc (a s) s (-w)) :
    (mh q _ (measurable_rul hT ha hvm hΛ.measW)).IsReversible μ ∧
    ∀ i, c i ≠ 0 →
    (∀ j, c j ≠ 0 → ejump (mh q _ (measurable_rul hT ha hvm hΛ.measW)) μ i ≤
      ejump (mh q _ (measurable_rul hT ha hvm hΛ.measW)) μ j) →
    ejump (mh q _ (measurable_rul hT ha hvm hΛ.measW)) μ i ≤
      ENNReal.ofReal (4 * (∫ z, B z ∂(μ ⊗ₘ q)) / (1 / 4 * (D * σ2) + ∫ z, B z ∂(μ ⊗ₘ q))) ∧
    ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
      (_ : ReversibleChain.Chain Q ℱ (mh q _ (measurable_rul hT ha hvm hΛ.measW)) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      1 / 4 * (D * σ2) ≤ avar * ∫ z, B z ∂(μ ⊗ₘ q) := by
  have h1 : ∀ v, Measurable (a v) := fun v => ha.comp measurable_prodMk_left
  have n0 : ∀ z w, 0 ≤ AnyRule.acc (a (v z)) (v z) w := fun z w => integral_nonneg (a0 _)
  have n1 : ∀ z, AnyRule.acc (a (v z)) (v z) (Λ z) ≤ 1 := fun z => by
    have := integral_mono (AnyRule.integrable_rule (h1 (v z)) (a0 _) (a1 _) (Λ z) (v z)) (integrable_const (1:ℝ)) (a1 _)
    simpa [AnyRule.acc] using this
  have r1 : ∀ z, rul T a v Λ z ≤ 1 := fun z =>
    Set.indicator_le' (fun z _ => ENNReal.ofReal_le_one.mpr (n1 z)) (fun _ _ => zero_le_one) z
  -- detailed balance at the log ratio of the pair
  have at_ : ∀ z, AnyRule.acc (a (v z)) (v z) (Λ z) = exp (-Λ z) * AnyRule.acc (a (v z)) (v z) (-Λ z) := fun z => by
    by_cases h : v z ≠ 0 ∨ ∃ j, c j = 0
    · exact hdb _ h _
    · simp only [not_or, not_exists, not_not] at h
      have h0 := hn z
      rw [h.1, NNReal.coe_zero, zero_mul] at h0
      have h3 := eq_of_len c0 h.2 (z := z) (by nlinarith)
      have h4 : Λ z = 0 := by
        have := hΛ.odd z
        rw [show z.swap = z from Prod.ext h3 h3.symm] at this; linarith
      rw [h4]; simp
  have bal : ∀ z, rul T a v Λ z.swap * ENNReal.ofReal (exp (-Λ z)) = rul T a v Λ z := fun z => by
    by_cases hz : z ∈ T
    · rw [rul, Set.indicator_of_mem hz, Set.indicator_of_mem ((hTs z).mpr hz), hvw, hΛ.odd, ← ENNReal.ofReal_mul (n0 _ _), at_ z,
        mul_comm]
    · rw [rul, Set.indicator_of_notMem hz, Set.indicator_of_notMem fun h => hz ((hTs z).mp h), zero_mul]
  refine ⟨reversible (hA := measurable_rul hT ha hvm hΛ.measW) hT hΛ r1 (fun z hz => Set.indicator_of_notMem hz _) bal,
    fun i hi hmin => ?_⟩
  exact WhiteFloor.floor (hA := measurable_rul hT ha hvm hΛ.measW) hT hΛ r1 (fun z hz => Set.indicator_of_notMem hz _) bal
    c0 cD hv (N := fun z => ENNReal.ofReal (B z)) (by fun_prop) (by norm_num : (0 : ℝ) < 1 / 4) σ0 (integral_nonneg B0)
    (mean_le B0 iB) (fun z hz _ _ => by
      rw [rul, Set.indicator_of_mem hz, ENNReal.toReal_ofReal (B0 _), ENNReal.toReal_ofReal (B0 _),
        ENNReal.toReal_ofReal (n0 _ _)]
      refine pair_cost (by norm_num) (v z).coe_nonneg (n0 _ _) (exp_pos _).le
        (rule_pair (h1 _) (a0 _) (a1 _) (Λ z) (fun h => hdb _ (.inl h)) (at_ z)) (rule_cap _) (hn z) ?_ (B0 _) (B0 _)
      have := hn z.swap
      rwa [len_swap, hvw] at this) hi hmin

/-- **`prop:penalty-white`(ii).** Every acceptance rule of `prop:any-rule` on a target whose coordinates have variance one. -/
theorem white_any_rule (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T)
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {v : Eu × Eu → ℝ≥0} (hvm : Measurable v)
    (hvw : ∀ z, v z.swap = v z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q))
    {σ2 : ℝ} (σ0 : 0 < σ2) (hv : ∀ j, Var[fun x : Eu => x j; μ] = 1) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (v z : ℝ) * B z)
    {a : ℝ≥0 → ℝ → ℝ} (ha : Measurable (Function.uncurry a)) (a0 : ∀ s y, 0 ≤ a s y) (a1 : ∀ s y, a s y ≤ 1)
    (hdb : ∀ s, s ≠ 0 → ∀ w, AnyRule.acc (a s) s w = exp (-w) * AnyRule.acc (a s) s (-w)) :
    (mh q _ (measurable_rul hT ha hvm hΛ.measW)).IsReversible μ ∧
    ∀ i, (∀ j, ejump (mh q _ (measurable_rul hT ha hvm hΛ.measW)) μ i ≤ ejump (mh q _ (measurable_rul hT ha hvm hΛ.measW)) μ j) →
    ejump (mh q _ (measurable_rul hT ha hvm hΛ.measW)) μ i ≤
      ENNReal.ofReal (4 * (∫ z, B z ∂(μ ⊗ₘ q)) / (1 / 4 * (D * σ2) + ∫ z, B z ∂(μ ⊗ₘ q))) ∧
    ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
      (_ : ReversibleChain.Chain Q ℱ (mh q _ (measurable_rul hT ha hvm hΛ.measW)) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      1 / 4 * (D * σ2) ≤ avar * ∫ z, B z ∂(μ ⊗ₘ q) := by
  obtain ⟨h1, h2⟩ := any_rule hT hTs hΛ hvm hvw mB B0 iB σ0 (c := fun _ => 1) (fun _ => zero_le_one) (by simp) (fun j _ => hv j)
    (fun z => by rw [len_one]; exact hn z) ha a0 a1 (fun s h => hdb s (h.resolve_right fun ⟨_, h⟩ => one_ne_zero h))
  exact ⟨h1, fun i hmin => h2 i one_ne_zero fun j _ => hmin j⟩

end RTS.WhitePenalty
