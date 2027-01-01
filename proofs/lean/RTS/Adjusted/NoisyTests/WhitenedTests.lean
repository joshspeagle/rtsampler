import RTS.Adjusted.NoisyTests.WhitenedCost

/-!
# The cost of noisy accept tests (paper: `prop:s-batch-test`, part (ii))

Take the coordinate whose mean squared jump is the smallest relative to its variance. With any rule that sees one normal estimate of
the log ratio and satisfies detailed balance, an effective sample of this coordinate costs at least `σ₁² ∑ⱼ Var(xⱼ)` datum-gradients,
for batches of every size (`white_any_rule`). This is `D σ₁²` if all variances are one. `any_rule` is the version for noise of
covariance `σ₁² diag c`, with the bound `σ₁² ∑ⱼ cⱼ Var(xⱼ)`.

The proof needs only that the acceptance probability is at most the one of the penalty test (`below`). Every balanced rule has this
property (`AnyRule.acc_le_accN`), and the rule of the penalty test is one of them (`ExPenalty.rule_balance`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.WhitePenalty

open TestChain AnyProposal TextCleanPenalty WhiteScalar WhiteFloor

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
    rw [NNReal.coe_zero, neg_zero, zero_div, PenaltyConst.Phi_zero]
    rw [NNReal.coe_zero] at h h2 l1
    linarith [l1 w]
  · have p := Penalty.accN_pair hs w
    have P0 := Tuning.Phi_pos (-(s : ℝ) / 2)
    rw [Penalty.e, b, PenaltyConst.cap_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at p
    have t := ENNReal.toReal_mono ENNReal.ofReal_ne_top p
    rw [ENNReal.toReal_add (fin w) (fin w), ENNReal.toReal_ofReal (by positivity)] at t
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

/-- **The bound for every test that accepts at most as often as the penalty test.** The noise has the covariance `σ₁² diag c`, the
proposal kernel `q` is arbitrary, and the coordinates of the target `μ` with `cⱼ ≠ 0` have finite variances. -/
theorem below (hT : MeasurableSet T) (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {s : Eu × Eu → ℝ≥0}
    (hsw : ∀ z, s z.swap = s z) {A : Eu × Eu → ℝ≥0∞} {hA : Measurable A} (le : ∀ z, A z ≤ pen T s Λ z)
    (bal : ∀ z, A z.swap * ENNReal.ofReal (exp (-Λ z)) = A z)
    {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q))
    {σ2 : ℝ} (σ0 : 0 < σ2) {c : Fin D → ℝ} (c0 : ∀ j, 0 ≤ c j) (hx : ∀ j, c j ≠ 0 → MemLp (fun x : Eu => x j) 2 μ)
    (hn : ∀ z, σ2 * len c z ≤ (s z : ℝ) ^ 2 * B z) :
    (mh q A hA).IsReversible μ ∧
    ∀ i, c i ≠ 0 → 0 < Var[fun x : Eu => x i; μ] →
    (∀ j, c j ≠ 0 → ejump (mh q A hA) μ i * ENNReal.ofReal Var[fun x : Eu => x j; μ] ≤
      ejump (mh q A hA) μ j * ENNReal.ofReal Var[fun x : Eu => x i; μ]) →
    Floor (mh q A hA) μ i ((∑ j, c j * Var[fun x : Eu => x j; μ]) * σ2) (∫ z, B z ∂(μ ⊗ₘ q)) := by
  have A1 : ∀ z, A z ≤ 1 := fun z => (le z).trans (pen_le_one s z)
  have A0 : ∀ z, z ∉ T → A z = 0 := fun z hz => le_antisymm ((le z).trans_eq (Set.indicator_of_notMem hz _)) zero_le
  refine ⟨reversible_on hT hΛ A1 A0 bal, fun i hi hv hmin => ?_⟩
  have F := WhiteFloor.floor (hA := hA) hT hΛ A1 A0 bal c0 hx (N := fun z => ENNReal.ofReal (B z)) (by fun_prop) one_pos σ0
    (integral_nonneg B0) (mean_le B0 iB) (fun z hz _ _ => by
      rw [ENNReal.toReal_ofReal (B0 _), ENNReal.toReal_ofReal (B0 _)]
      have a1 : (A z).toReal ≤ (Penalty.accN (s z) (Λ z)).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (accN_le_one _ _))
          ((le z).trans_eq (Set.indicator_of_mem hz _))
      refine pair_cost zero_le_one (sq_nonneg (s z : ℝ)) ENNReal.toReal_nonneg (exp_pos _).le
        (by linarith [pen_pair (s z) (Λ z)]) (penalty_cap (s z).coe_nonneg) (hn z) ?_ (B0 _) (B0 _)
      have := hn z.swap
      rwa [len_swap, hsw] at this) hi hv hmin
  simpa only [one_mul] using F

/-- **Every rule**, with noise of covariance `σ₁² diag c`. The rule `a z` may depend on the move `z = (x, x')`, and `a z.swap` is the
rule for the reversed move. If some directions carry no noise, moves along them are tested without noise, and detailed balance is
needed for them as well. -/
theorem any_rule (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T)
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {v : Eu × Eu → ℝ≥0} (hvm : Measurable v)
    (hvw : ∀ z, v z.swap = v z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q))
    {σ2 : ℝ} (σ0 : 0 < σ2) {c : Fin D → ℝ} (c0 : ∀ j, 0 ≤ c j) (hx : ∀ j, c j ≠ 0 → MemLp (fun x : Eu => x j) 2 μ)
    (hn : ∀ z, σ2 * len c z ≤ (v z : ℝ) * B z)
    {a : Eu × Eu → ℝ → ℝ} (ha : Measurable (Function.uncurry a)) (a0 : ∀ z y, 0 ≤ a z y) (a1 : ∀ z y, a z y ≤ 1)
    (hdb : ∀ z ∈ T, (v z ≠ 0 ∨ z.2 ≠ z.1) → ∀ w, AnyRule.acc (a z) (v z) w = exp (-w) * AnyRule.acc (a z.swap) (v z) (-w)) :
    (mh q _ (measurable_rul hT ha hvm hΛ.measW)).IsReversible μ ∧
    ∀ i, c i ≠ 0 → 0 < Var[fun x : Eu => x i; μ] →
    (∀ j, c j ≠ 0 → ejump (mh q _ (measurable_rul hT ha hvm hΛ.measW)) μ i * ENNReal.ofReal Var[fun x : Eu => x j; μ] ≤
      ejump (mh q _ (measurable_rul hT ha hvm hΛ.measW)) μ j * ENNReal.ofReal Var[fun x : Eu => x i; μ]) →
    Floor (mh q _ (measurable_rul hT ha hvm hΛ.measW)) μ i ((∑ j, c j * Var[fun x : Eu => x j; μ]) * σ2) (∫ z, B z ∂(μ ⊗ₘ q)) := by
  obtain ⟨le, bal⟩ := rul_spec hTs hΛ.odd hvw (fun z => ha.comp measurable_prodMk_left) a0 a1 hdb
  exact below hT hΛ (fun z => by rw [hvw]) le bal mB B0 iB σ0 c0 hx fun z => by
    rw [Real.coe_sqrt, sq_sqrt (v z).coe_nonneg]; exact hn z

/-- **`prop:s-batch-test`(ii).** Every balanced rule on a target with finite variances. The rule may depend on the move. -/
theorem white_any_rule (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T)
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {v : Eu × Eu → ℝ≥0} (hvm : Measurable v)
    (hvw : ∀ z, v z.swap = v z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q))
    {σ2 : ℝ} (σ0 : 0 < σ2) (hx : ∀ j, MemLp (fun x : Eu => x j) 2 μ) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (v z : ℝ) * B z)
    {a : Eu × Eu → ℝ → ℝ} (ha : Measurable (Function.uncurry a)) (a0 : ∀ z y, 0 ≤ a z y) (a1 : ∀ z y, a z y ≤ 1)
    (hdb : ∀ z ∈ T, v z ≠ 0 → ∀ w, AnyRule.acc (a z) (v z) w = exp (-w) * AnyRule.acc (a z.swap) (v z) (-w)) :
    (mh q _ (measurable_rul hT ha hvm hΛ.measW)).IsReversible μ ∧
    ∀ i, 0 < Var[fun x : Eu => x i; μ] →
    (∀ j, ejump (mh q _ (measurable_rul hT ha hvm hΛ.measW)) μ i * ENNReal.ofReal Var[fun x : Eu => x j; μ] ≤
      ejump (mh q _ (measurable_rul hT ha hvm hΛ.measW)) μ j * ENNReal.ofReal Var[fun x : Eu => x i; μ]) →
    Floor (mh q _ (measurable_rul hT ha hvm hΛ.measW)) μ i ((∑ j, Var[fun x : Eu => x j; μ]) * σ2) (∫ z, B z ∂(μ ⊗ₘ q)) := by
  obtain ⟨h1, h2⟩ := any_rule hT hTs hΛ hvm hvw mB B0 iB σ0 (c := fun _ => 1) (fun _ => zero_le_one) (fun j _ => hx j)
    (fun z => by rw [len_one]; exact hn z) ha a0 a1 fun z hz h => hdb z hz (by
      exact_mod_cast no_move σ0 (hn z) (h.imp_left fun h => by exact_mod_cast h))
  exact ⟨h1, fun i hv hmin => by simpa only [one_mul] using h2 i one_ne_zero hv fun j _ => hmin j⟩

end RTS.WhitePenalty
