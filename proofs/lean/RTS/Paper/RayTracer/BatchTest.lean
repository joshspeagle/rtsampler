import RTS.Adjusted.NoisyTests.WhitenedExample
import RTS.Basics.Metropolis.ProposalLogRatio

/-!
# Complexity lower bound for mini-batch Metropolis adjustment (`prop:batch-test`, Proposition 12)

The paper (renumbered from Proposition 11 after moving `prop:position` to Section 6.3):

> **Proposition 12 (Complexity lower bound for mini-batch Metropolis adjustment).** Let every coordinate have variance one under `π`. Consider a Metropolis-Hastings chain with
> any proposal and with a test that sees the log ratio `Λ` of a move from `x` to `x'` only through a Gaussian estimate from `B` observations, with
> mean `Λ` and variance at least `σ₁² |x' - x|²/B` that is the same for the reverse move. Suppose that the acceptance probabilities
> satisfy detailed balance for every value of `Λ`. Then an effective sample of the coordinate that moves least costs at least `¼ D σ₁²` single-observation
> gradients, for every batch size.

**Where to look.** `LogRatio` says what the log ratio of a move is, `accepts` is the probability of an acceptance for a normal estimate,
`MetropolisChain` is the chain, and `batch_test` is the proposition.

**Notation.** The proposal is a kernel `q`: from the state `x` the chain proposes a draw `x'` from the distribution `q x`. `π ⊗ₘ q` is the
distribution of the pair `(x, x')` if `x ~ π`. The test sees a draw `y ~ N(Λ, v)` and accepts with the probability `a v y`, for any function
`a` with values in `[0, 1]`. The cost of a draw of the coordinate `i` is the product of two numbers. The first is the number of steps for one
independent draw, that is the limit `τ` of `Var(x_0 + ⋯ + x_{n-1})/n` for the coordinate `i` of the stationary chain, whose variance is one.
The second is the mean batch size.

**Differences from the paper.**
* The batch size `B` and the variance `v` of the estimate may depend on the move.
* The chain rejects every move whose reverse is impossible (`T` is the set of the other moves). For such a move there is no log ratio.
* The limit `τ` is assumed to be finite. If it is infinite, no number of steps gives an independent draw.

**The conditions can hold** together, for example in the case of `batch_test_example`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Real (exp exp_pos)
open scoped ENNReal NNReal

namespace RTS.Paper.RayTracer

set_option linter.unusedSectionVars false

/-! ### Definitions for the statement -/

section Definitions

variable {X : Type*} [MeasurableSpace X]

/-- **`Λ` is the log ratio** of the moves in `T`, for the target `π` and the proposal `q`. Let `x ~ π` and `x' ~ q x`. On `T` the distribution of the
reversed pair `(x', x)` has the density `e^{-Λ(x, x')}` with respect to the distribution of `(x, x')`. If `π` and `q` have densities, this means
`Λ(x, x') = log (π(x) q(x, x') / (π(x') q(x', x)))`. An exact test accepts a move with the probability `min{1, e^{-Λ}}`. -/
structure LogRatio (π : Measure X) (q : Kernel X X) (T : Set (X × X)) (Λ : X × X → ℝ) : Prop where
  set_measurable : MeasurableSet T
  set_reverse : ∀ x x', (x', x) ∈ T ↔ (x, x') ∈ T
  measurable : Measurable Λ
  reverse : ∀ x x', Λ (x', x) = -Λ (x, x')
  density : ∀ f : X × X → ℝ≥0∞, Measurable f →
    ∫⁻ z in T, f (z.2, z.1) * ENNReal.ofReal (exp (-Λ z)) ∂(π ⊗ₘ q) = ∫⁻ z in T, f z ∂(π ⊗ₘ q)

/-- **The probability of an acceptance**, if the test sees a draw `y ~ N(w, v)` and accepts with the probability `a y`. -/
noncomputable def accepts (a : ℝ → ℝ) (v : ℝ≥0) (w : ℝ) : ℝ := ∫ y, a y ∂gaussianReal w v

/-- The probability that the chain accepts the move `z = (x, x')`, if the estimate of `Λ z` has the variance `v z`. -/
noncomputable def moveAccepted (T : Set (X × X)) (a : ℝ≥0 → ℝ → ℝ) (v : X × X → ℝ≥0) (Λ : X × X → ℝ) : X × X → ℝ≥0∞ :=
  T.indicator fun z => ENNReal.ofReal (accepts (a (v z)) (v z) (Λ z))

/-- **A stationary Metropolis-Hastings chain** `x 0, x 1, …` with the target `π`, the proposal `q`, and the probability `A (x, x')` for the
acceptance of the move from `x` to `x'`. The events in `ℱ k` are those that are decided after `k` steps. Given the past, the next state is `x'`
with the probability `A (x, x')` and `x` otherwise, where `x` is the present state and `x' ~ q x`. -/
structure MetropolisChain {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℕ m0) (π : Measure X) (q : Kernel X X)
    (A : X × X → ℝ≥0∞) (x : ℕ → Ω → X) : Prop where
  adapted : ∀ k, Measurable[ℱ k] (x k)
  start : P.map (x 0) = π
  next : ∀ k S, MeasurableSet S → ∀ F, MeasurableSet[ℱ k] F → P (F ∩ x (k + 1) ⁻¹' S) =
    ∫⁻ ω in F, ∫⁻ x', (A (x k ω, x') * S.indicator 1 x' + (1 - A (x k ω, x')) * S.indicator 1 (x k ω)) ∂q (x k ω) ∂P

/-- **The mean square of the move** of the coordinate `i` in one step of the stationary chain. -/
noncomputable def meanSquareMove {D : ℕ} (π : Measure (EuclideanSpace ℝ (Fin D))) (q : Kernel (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D)))
    (A : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ≥0∞) (i : Fin D) : ℝ≥0∞ :=
  ∫⁻ z, A z * ENNReal.ofReal ((z.2 i - z.1 i) ^ 2) ∂(π ⊗ₘ q)

end Definitions

/-! ### From the archive to these definitions -/

section Bridge

open TestChain (mh lintegral_mh lintegral_step)

variable {X : Type*} [MeasurableSpace X]

theorem LogRatio.flip {π : Measure X} {q : Kernel X X} {T : Set (X × X)} {Λ : X × X → ℝ} (h : LogRatio π q T Λ) :
    FlipSymmetric ((π ⊗ₘ q).restrict T) Prod.swap Λ :=
  ⟨measurable_swap, h.measurable, Prod.swap_swap, fun z => h.reverse z.1 z.2, h.density⟩

theorem LogRatio.of_flip {π : Measure X} {q : Kernel X X} {T : Set (X × X)} {Λ : X × X → ℝ} (hT : MeasurableSet T)
    (hs : ∀ z : X × X, z.swap ∈ T ↔ z ∈ T) (h : FlipSymmetric ((π ⊗ₘ q).restrict T) Prod.swap Λ) : LogRatio π q T Λ :=
  ⟨hT, fun x x' => hs (x, x'), h.measW, fun x x' => h.odd (x, x'), h.cov⟩

/-- **Every proposal has a log ratio.** The moves outside of `T` are those whose reverse is impossible: the distribution of these pairs and the distribution of
the reversed pairs live on disjoint sets. -/
theorem logRatio_exists (π : Measure X) [IsProbabilityMeasure π] (q : Kernel X X) [IsMarkovKernel q] :
    ∃ T Λ, LogRatio π q T Λ ∧ ((π ⊗ₘ q).restrict Tᶜ) ⟂ₘ (((π ⊗ₘ q).restrict Tᶜ).map Prod.swap) := by
  obtain ⟨T, Λ, hT, hs, h, hm⟩ := _root_.RTS.LogRatio.exists_logRatio (π ⊗ₘ q)
  exact ⟨T, Λ, LogRatio.of_flip hT hs h, hm⟩

/-- The chain of this file is the one of the archive. -/
theorem metropolis_iff {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m0} {π : Measure X} {q : Kernel X X}
    [IsMarkovKernel q] {A : X × X → ℝ≥0∞} (hA : Measurable A) (A1 : ∀ z, A z ≤ 1) {x : ℕ → Ω → X} :
    MetropolisChain P ℱ π q A x ↔ ReversibleChain.Chain P ℱ (mh q A hA) π x := by
  have e : ∀ y S, MeasurableSet S → mh q A hA y S =
      ∫⁻ x', (A (y, x') * S.indicator 1 x' + (1 - A (y, x')) * S.indicator 1 y) ∂q y := fun y S hS => by
    rw [← lintegral_indicator_one hS, lintegral_mh A1 y (measurable_one.indicator hS)]
  constructor
  · intro h
    refine ⟨h.adapted, h.start, fun k S hS F hF => ?_⟩
    rw [h.next k S hS F hF]
    exact lintegral_congr fun ω => (e _ S hS).symm
  · intro h
    refine ⟨h.adapted, h.start, fun k S hS F hF => ?_⟩
    rw [h.next k S hS F hF]
    exact lintegral_congr fun ω => e _ S hS

theorem move_eq {D : ℕ} {π : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure π]
    {q : Kernel (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D))} [IsMarkovKernel q]
    {A : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ≥0∞} (hA : Measurable A) (A1 : ∀ z, A z ≤ 1) (i : Fin D) :
    AnyProposal.ejump (mh q A hA) π i = meanSquareMove π q A i := by
  have m : Measurable fun z : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) => ENNReal.ofReal ((z.2 i - z.1 i) ^ 2) := by fun_prop
  rw [AnyProposal.ejump, lintegral_step (hA := hA) A1 m, meanSquareMove]
  refine lintegral_congr fun z => ?_
  simp

theorem moveAccepted_le {T : Set (X × X)} {a : ℝ≥0 → ℝ → ℝ} (a1 : ∀ s y, a s y ≤ 1) (v : X × X → ℝ≥0) (Λ : X × X → ℝ) (z : X × X) :
    moveAccepted T a v Λ z ≤ 1 := by
  refine Set.indicator_apply_le' (fun _ => ?_) fun _ => zero_le_one
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases h : Integrable (a (v z)) (gaussianReal (Λ z) (v z))
  · calc accepts (a (v z)) (v z) (Λ z) ≤ ∫ _, (1 : ℝ) ∂gaussianReal (Λ z) (v z) := integral_mono h (integrable_const _) fun y => a1 _ y
      _ = 1 := by simp
  · rw [accepts, integral_undef h]; exact zero_le_one

end Bridge

/-! ### The proposition -/

/-- **Proposition 12 (Complexity lower bound for mini-batch Metropolis adjustment).** -/
theorem batch_test {D : ℕ} {π : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure π]
    -- Every coordinate has the variance one under `π`.
    (unit : ∀ j, Var[fun x => x j; π] = 1)
    -- The chain has any proposal `q`, and `Λ` is the log ratio of a move.
    {q : Kernel (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D))} [IsMarkovKernel q]
    {T : Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))} {Λ : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ}
    (ratio : LogRatio π q T Λ)
    -- The estimate uses `B` data. Its variance `v` is at least `σ₁² |x' - x|²/B` and is the same for the reverse move.
    {B : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ} (B_measurable : Measurable B) (B_nonneg : ∀ z, 0 ≤ B z)
    (B_mean : Integrable B (π ⊗ₘ q)) {σ₁ : ℝ} (hσ : 0 < σ₁)
    {v : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ≥0} (v_measurable : Measurable v)
    (v_lower : ∀ x x', σ₁ ^ 2 * ‖x' - x‖ ^ 2 ≤ v (x, x') * B (x, x')) (v_reverse : ∀ x x', v (x', x) = v (x, x'))
    -- The probabilities of acceptance satisfy detailed balance for every value `w` of `Λ`.
    {a : ℝ≥0 → ℝ → ℝ} (a_measurable : Measurable (Function.uncurry a)) (a_nonneg : ∀ s y, 0 ≤ a s y) (a_le_one : ∀ s y, a s y ≤ 1)
    (balance : ∀ s, s ≠ 0 → ∀ w, accepts (a s) s w = exp (-w) * accepts (a s) s (-w))
    -- The coordinate `i` of the stationary chain moves least, and it needs `τ` steps for a draw.
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {x : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    (chain : MetropolisChain P ℱ π q (moveAccepted T a v Λ) x) {i : Fin D}
    (least : ∀ j, meanSquareMove π q (moveAccepted T a v Λ) i ≤ meanSquareMove π q (moveAccepted T a v Λ) j) {τ : ℝ}
    (steps : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ Finset.range n, x k ω i; P] / n) atTop (𝓝 τ)) :
    -- Then a draw of this coordinate costs at least `D σ₁²/4` data.
    1 / 4 * (D * σ₁ ^ 2) ≤ τ * ∫ z, B z ∂(π ⊗ₘ q) := by
  have hA := AnyProposal.measurable_rul ratio.set_measurable a_measurable v_measurable ratio.measurable
  have A1 : ∀ z, AnyProposal.rul T a v Λ z ≤ 1 := moveAccepted_le a_le_one v Λ
  have H := WhitePenalty.white_any_rule ratio.set_measurable (fun z => ratio.set_reverse z.1 z.2) ratio.flip v_measurable
    (fun z => v_reverse z.1 z.2) B_measurable B_nonneg B_mean (pow_pos hσ 2) unit (fun z => v_lower z.1 z.2) a_measurable a_nonneg a_le_one balance
  refine (H.2 i fun j => ?_).2 ((metropolis_iff hA A1).mp chain) steps
  rw [move_eq hA A1, move_eq hA A1]
  exact least j

/-! ### An example

The target has the mass `1/2` at each of the two points `±(1, …, 1)`, the proposal is `x' = -x`, all batches have the size `b`, and the estimate has
the smallest variance that the proposition allows. The rule is the penalty test of Ceperley and Dewing, `a v y = min{1, e^{-y - v/2}}`. All
hypotheses hold together, and the proposition becomes an inequality for the probability `p = 2 Φ(-(D σ₁²/b)^{1/2})` of an acceptance. -/

section Example

open TestChain ExPenalty EssSharp SeqExample WhiteExample

theorem batch_test_example {D : ℕ} (hD : 0 < D) {σ₁ b : ℝ} (hσ : 0 < σ₁) (hb : 0 < b) :
    1 / 4 * (D * σ₁ ^ 2) ≤ (1 - acp D (σ₁ ^ 2) b) / acp D (σ₁ ^ 2) b * b := by
  have s0 : 0 < σ₁ ^ 2 := pow_pos hσ 2
  have c0 : ∀ j : Fin D, (0 : ℝ) ≤ (fun _ => 1) j := fun _ => zero_le_one
  have cD : ∑ j : Fin D, (fun _ => (1 : ℝ)) j = D := by simp
  have a0 := acp_pos (D := D) (σ2 := σ₁ ^ 2) (b := b)
  have a1 := acp_lt hD s0 hb
  have ml := measurable_lev (σ₁ ^ 2) b fun _ : Fin D => (1 : ℝ)
  have mv : Measurable fun z : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) => lev (σ₁ ^ 2) b (fun _ => 1) z ^ 2 := ml.pow_const 2
  have ratio : LogRatio (two : Measure (EuclideanSpace ℝ (Fin D))) refl Set.univ fun _ => 0 :=
    LogRatio.of_flip MeasurableSet.univ (fun _ => Iff.rfl) ExPenalty.flip
  -- the probability of an acceptance
  have eq : moveAccepted (Set.univ : Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))) rule (fun z => lev (σ₁ ^ 2) b (fun _ => 1) z ^ 2)
      (fun _ => 0) = AnyProposal.pen Set.univ (lev (σ₁ ^ 2) b fun _ => 1) fun _ => 0 := by
    funext z
    rw [moveAccepted, AnyProposal.pen, Set.indicator_univ, Set.indicator_univ]
    change ENNReal.ofReal (AnyRule.acc _ _ _) = _
    rw [acc_rule, NNReal.sqrt_sq, ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (TestChain.accN_le_one _ _)
  have A1 := moveAccepted_le (T := (Set.univ : Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)))) (a := rule)
    (fun _ _ => min_le_left _ _) (fun z => lev (σ₁ ^ 2) b (fun _ => 1) z ^ 2) fun _ => 0
  have hA : Measurable (moveAccepted (Set.univ : Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))) rule
      (fun z => lev (σ₁ ^ 2) b (fun _ => 1) z ^ 2) fun _ => 0) :=
    AnyProposal.measurable_rul MeasurableSet.univ measurable_rule mv measurable_const
  have p1 : moveAccepted (Set.univ : Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))) rule (fun z => lev (σ₁ ^ 2) b (fun _ => 1) z ^ 2)
      (fun _ => 0) (e1, -e1) = ENNReal.ofReal (acp D (σ₁ ^ 2) b) := by
    rw [eq]; exact pen_at s0 hb cD fun j => by rw [e1_apply]; norm_num
  have p2 : moveAccepted (Set.univ : Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))) rule (fun z => lev (σ₁ ^ 2) b (fun _ => 1) z ^ 2)
      (fun _ => 0) (-e1, e1) = ENNReal.ofReal (acp D (σ₁ ^ 2) b) := by
    have := pen_at (x := -(e1 : EuclideanSpace ℝ (Fin D))) s0 hb cD fun j => by
      change (-(e1 : EuclideanSpace ℝ (Fin D)) j) ^ 2 = 1; rw [e1_apply]; norm_num
    rw [eq]; rwa [neg_neg] at this
  have hr : (mh refl _ hA).IsReversible (two : Measure (EuclideanSpace ℝ (Fin D))) :=
    (WhitePenalty.white_any_rule.{0} MeasurableSet.univ (fun _ => Iff.rfl) ExPenalty.flip mv (fun z => by rw [lev_swap]) (B := fun _ => b)
      measurable_const (fun _ => hb.le) (integrable_const _) s0 var_coord
      (fun z => by rw [NNReal.coe_pow, ← TextCleanPenalty.len_one]; exact lev_sq s0 hb c0 z) measurable_rule
      (fun _ _ => le_min zero_le_one (exp_pos _).le) (fun _ _ => min_le_left _ _) fun s _ w => rule_balance s w).1
  have J := flip_jump hA A1 a0 a1 p1 p2 hr
  have := isMarkov_mh (q := (refl : Kernel (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D)))) (hA := hA) A1
  have C := exists_chain (mh refl _ hA) two
  have i : Fin D := ⟨0, hD⟩
  have key := batch_test (π := two) var_coord ratio (B := fun _ => b) measurable_const (fun _ => hb.le) (integrable_const _) hσ mv
    (fun x x' => by
      have := lev_sq s0 hb c0 (x, x')
      rw [TextCleanPenalty.len_one] at this
      rw [NNReal.coe_pow]; exact this)
    (fun x x' => by
      change lev _ _ _ (x, x').swap ^ 2 = _
      rw [lev_swap])
    measurable_rule (fun _ _ => le_min zero_le_one (exp_pos _).le) (fun _ _ => min_le_left _ _) (fun s _ w => rule_balance s w)
    ((metropolis_iff hA A1).mpr C) (i := i)
    (fun j => by rw [← move_eq hA A1, ← move_eq hA A1, (J i).1, (J j).1]) ((J i).2 C)
  simpa using key

end Example

end RTS.Paper.RayTracer
