import RTS.Adjusted.NoisyTests.WhitenedExample
import RTS.Basics.Metropolis.ProposalLogRatio
import RTS.Basics.MarkovChains.AsymptoticVarianceLimit

/-!
# Mini-batch Metropolis bound (`prop:batch-test`, Proposition 12)

The paper:

> **Proposition 12 (Mini-batch Metropolis bound).** Let `π` have finite coordinate variances. Consider any Metropolis-Hastings chain whose
> acceptance rule observes the negative log ratio `Λ` of a move `x → x'` solely through a Gaussian estimate from `B` observations. Suppose
> this estimate has mean `Λ` and variance at least `σ₁² |x' - x|²/B`, identical for the reverse move. If the acceptance probabilities
> satisfy detailed balance for every `Λ ∈ ℝ`, then an effective sample of the slowest-mixing coordinate requires at least
> `σ₁² ∑_{j=1}^D Var_π(x_j)` observation evaluations for every batch size `B`. For unit variances this number is `D σ₁²`.

**Where to look.** `LogRatio` says what the negative log ratio `Λ` of a move is, `accepts` is the probability of an acceptance for a normal estimate,
`MetropolisChain` is the chain, and `batch_test` is the proposition.

**Notation.** The proposal is a kernel `q`: from the state `x` the chain proposes a draw `x'` from the distribution `q x`. `π ⊗ₘ q` is the
distribution of the pair `(x, x')` if `x ~ π`. The test sees a draw `y ~ N(Λ, v)` and accepts with the probability `a (x, x') y`, for any
function `a` with values in `[0, 1]`. Let `τ` be the limit of `Var(x_0 + ⋯ + x_{n-1})/n` for the coordinate `i` of the stationary chain. One
effective sample of this coordinate takes `τ / Var(x_i)` steps, and its cost is the product of this number and the mean batch size.

**Differences from the paper.**
* The coordinate `i` is the one whose mean square of the move is least relative to its variance. The coordinate that mixes most slowly costs at
  least as much.
* The batch size `B`, the variance `v` of the estimate and the rule `a` may depend on the move.
* The chain rejects every move whose reverse is impossible (`T` is the set of the other moves). For such a move there is no log ratio.
* Detailed balance is assumed only for moves whose estimate has noise.
* The limit `τ` is not assumed to exist. Either `Var(x_0 + ⋯ + x_{n-1})/n` tends to infinity, and then no number of steps gives an
  effective sample, or it converges, and then the bound holds.
* The mean square of the move of the coordinate `i` is at most `4 E B Var(x_i) / (σ₁² ∑ⱼ Var(x_j) + E B)`.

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

/-- **`Λ` is the negative log ratio** of the moves in `T`, for the target `π` and the proposal `q`. Let `x ~ π` and `x' ~ q x`. On `T` the distribution of the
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

/-- The probability that the chain accepts the move `z = (x, x')`, if the estimate of `Λ z` has the variance `v z` and the rule is `a z`. -/
noncomputable def moveAccepted (T : Set (X × X)) (a : X × X → ℝ → ℝ) (v : X × X → ℝ≥0) (Λ : X × X → ℝ) : X × X → ℝ≥0∞ :=
  T.indicator fun z => ENNReal.ofReal (accepts (a z) (v z) (Λ z))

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

theorem moveAccepted_le {T : Set (X × X)} {a : X × X → ℝ → ℝ} (a1 : ∀ z y, a z y ≤ 1) (v : X × X → ℝ≥0) (Λ : X × X → ℝ) (z : X × X) :
    moveAccepted T a v Λ z ≤ 1 := by
  refine Set.indicator_apply_le' (fun _ => ?_) fun _ => zero_le_one
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases h : Integrable (a z) (gaussianReal (Λ z) (v z))
  · calc accepts (a z) (v z) (Λ z) ≤ ∫ _, (1 : ℝ) ∂gaussianReal (Λ z) (v z) := integral_mono h (integrable_const _) fun y => a1 _ y
      _ = 1 := by simp
  · rw [accepts, integral_undef h]; exact zero_le_one

end Bridge

/-! ### The proposition -/

/-- **Proposition 12 (Mini-batch Metropolis bound).** Let `i` be the coordinate that moves least relative to its variance. Its mean square of the
move is at most `4 E B Var(x_i) / (σ₁² ∑ⱼ Var(x_j) + E B)`. Either no number of steps gives an effective sample of it, or an effective sample takes
`τ / Var(x_i)` steps and at least `σ₁² ∑ⱼ Var(x_j)` data. -/
theorem batch_test {D : ℕ} {π : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure π]
    -- Every coordinate has a finite variance under `π`.
    (finite : ∀ j, MemLp (fun x => x j) 2 π)
    -- The chain has any proposal `q`, and `Λ` is the log ratio of a move.
    {q : Kernel (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D))} [IsMarkovKernel q]
    {T : Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))} {Λ : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ}
    (ratio : LogRatio π q T Λ)
    -- The estimate uses `B` data. Its variance `v` is at least `σ₁² |x' - x|²/B` and is the same for the reverse move.
    {B : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ} (B_measurable : Measurable B) (B_nonneg : ∀ z, 0 ≤ B z)
    (B_mean : Integrable B (π ⊗ₘ q)) {σ₁ : ℝ} (hσ : 0 < σ₁)
    {v : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ≥0} (v_measurable : Measurable v)
    (v_lower : ∀ x x', σ₁ ^ 2 * ‖x' - x‖ ^ 2 ≤ v (x, x') * B (x, x')) (v_reverse : ∀ x x', v (x', x) = v (x, x'))
    -- The rule `a` may depend on the move. The probabilities of acceptance satisfy detailed balance for every value `w` of `Λ`.
    {a : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ → ℝ} (a_measurable : Measurable (Function.uncurry a))
    (a_nonneg : ∀ z y, 0 ≤ a z y) (a_le_one : ∀ z y, a z y ≤ 1)
    (balance : ∀ x x', (x, x') ∈ T → v (x, x') ≠ 0 →
      ∀ w, accepts (a (x, x')) (v (x, x')) w = exp (-w) * accepts (a (x', x)) (v (x, x')) (-w))
    -- The coordinate `i` of the stationary chain moves least, relative to its variance.
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {x : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    (chain : MetropolisChain P ℱ π q (moveAccepted T a v Λ) x) {i : Fin D} (random : 0 < Var[fun x => x i; π])
    (least : ∀ j, meanSquareMove π q (moveAccepted T a v Λ) i * ENNReal.ofReal Var[fun x => x j; π] ≤
      meanSquareMove π q (moveAccepted T a v Λ) j * ENNReal.ofReal Var[fun x => x i; π]) :
    -- Then its move is small,
    meanSquareMove π q (moveAccepted T a v Λ) i ≤ ENNReal.ofReal
      (4 * (∫ z, B z ∂(π ⊗ₘ q)) * Var[fun x => x i; π] / ((∑ j, Var[fun x => x j; π]) * σ₁ ^ 2 + ∫ z, B z ∂(π ⊗ₘ q))) ∧
    -- and either this coordinate needs infinitely many steps for a draw,
    (Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ Finset.range n, x k ω i; P] / n) atTop atTop ∨
    -- or it needs `τ / Var(x_i)` steps, and the draw costs at least `σ₁² ∑ⱼ Var(x_j)` data.
    ∃ τ, Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ Finset.range n, x k ω i; P] / n) atTop (𝓝 τ) ∧
      (∑ j, Var[fun x => x j; π]) * σ₁ ^ 2 ≤ τ / Var[fun x => x i; π] * ∫ z, B z ∂(π ⊗ₘ q)) := by
  have hA := AnyProposal.measurable_rul ratio.set_measurable a_measurable v_measurable ratio.measurable
  have A1 : ∀ z, AnyProposal.rul T a v Λ z ≤ 1 := moveAccepted_le a_le_one v Λ
  have C := (metropolis_iff hA A1).mp chain
  have := TestChain.isMarkov_mh (q := q) (hA := hA) A1
  obtain ⟨rev, H⟩ := WhitePenalty.white_any_rule ratio.set_measurable (fun z => ratio.set_reverse z.1 z.2) ratio.flip v_measurable
    (fun z => v_reverse z.1 z.2) B_measurable B_nonneg B_mean (pow_pos hσ 2) finite (fun z => v_lower z.1 z.2) a_measurable
    a_nonneg a_le_one fun z => balance z.1 z.2
  have F := H i random fun j => by rw [move_eq hA A1, move_eq hA A1]; exact least j
  refine ⟨(move_eq hA A1 i).ge.trans F.jump, (VarianceLimit.chain_limit C rev (finite i)).imp_right fun ⟨τ, h⟩ => ⟨τ, h, ?_⟩⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ random]
  exact F.cost C h

/-! ### An example

The target has the mass `1/2` at each of the two points `±(1, …, 1)`, the proposal is `x' = -x`, all batches have the size `b`, and the estimate has
the smallest variance that the proposition allows. The rule is the penalty test of Ceperley and Dewing, `a z y = min{1, e^{-y - v z/2}}`. All
hypotheses hold together, and the proposition becomes an inequality for the probability `p = 2 Φ(-(D σ₁²/b)^{1/2})` of an acceptance. -/

section Example

open TestChain ExPenalty EssSharp SeqExample WhiteExample

/-- **The hypotheses hold together.** With the probability `p = acp D σ₁² b` of an acceptance the proposition says `D σ₁² ≤ (1 - p)/p · b`. -/
theorem batch_test_example {D : ℕ} (hD : 0 < D) {σ₁ b : ℝ} (hσ : 0 < σ₁) (hb : 0 < b) :
    D * σ₁ ^ 2 ≤ (1 - acp D (σ₁ ^ 2) b) / acp D (σ₁ ^ 2) b * b := by
  have s0 : 0 < σ₁ ^ 2 := pow_pos hσ 2
  have c0 : ∀ j : Fin D, (0 : ℝ) ≤ (fun _ => 1) j := fun _ => zero_le_one
  have cD : ∑ j : Fin D, (fun _ => (1 : ℝ)) j = D := by simp
  have a0 := acp_pos (D := D) (σ2 := σ₁ ^ 2) (b := b)
  have a1 := acp_lt hD s0 hb
  -- the noise level of a move, and the rule
  obtain ⟨s, hs⟩ : ∃ s : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ≥0, s = lev (σ₁ ^ 2) b fun _ => 1 := ⟨_, rfl⟩
  have ms : Measurable s := hs ▸ measurable_lev (σ₁ ^ 2) b fun _ : Fin D => (1 : ℝ)
  have sw : ∀ z, s z.swap = s z := hs ▸ lev_swap _ _ _
  have low : ∀ z : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D), σ₁ ^ 2 * ‖z.2 - z.1‖ ^ 2 ≤ (s z ^ 2 : ℝ≥0) * b := fun z => by
    have := lev_sq s0 hb c0 z
    rwa [TextCleanPenalty.len_one, ← hs, ← NNReal.coe_pow] at this
  have ratio : LogRatio (two : Measure (EuclideanSpace ℝ (Fin D))) refl Set.univ fun _ => 0 :=
    LogRatio.of_flip MeasurableSet.univ (fun _ => Iff.rfl) ExPenalty.flip
  -- the probability of an acceptance
  have eq : moveAccepted (Set.univ : Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))) (fun z => rule (s z ^ 2)) (fun z => s z ^ 2)
      (fun _ => 0) = AnyProposal.pen Set.univ s fun _ => 0 := rul_rule _ _ _
  have A1 := moveAccepted_le (T := (Set.univ : Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)))) (a := fun z => rule (s z ^ 2))
    (fun _ _ => min_le_left _ _) (fun z => s z ^ 2) fun _ => 0
  have hA : Measurable (moveAccepted (Set.univ : Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))) (fun z => rule (s z ^ 2))
      (fun z => s z ^ 2) fun _ => 0) :=
    AnyProposal.measurable_rul MeasurableSet.univ (measurable_rule_sq ms) (ms.pow_const 2) measurable_const
  have p : ∀ x : EuclideanSpace ℝ (Fin D), (∀ j, x j ^ 2 = 1) → moveAccepted (Set.univ : Set (EuclideanSpace ℝ (Fin D) ×
      EuclideanSpace ℝ (Fin D))) (fun z => rule (s z ^ 2)) (fun z => s z ^ 2) (fun _ => 0) (x, -x) = ENNReal.ofReal (acp D (σ₁ ^ 2) b) :=
    fun x hx => by rw [eq, hs]; exact pen_at s0 hb cD hx
  have p1 := p e1 fun j => by rw [e1_apply]; norm_num
  have p2 := p (-e1) fun j => by change (-(e1 : EuclideanSpace ℝ (Fin D)) j) ^ 2 = 1; rw [e1_apply]; norm_num
  rw [neg_neg] at p2
  have hr : (mh refl _ hA).IsReversible (two : Measure (EuclideanSpace ℝ (Fin D))) := by
    rw [mh_congr (hA' := AnyProposal.measurable_pen MeasurableSet.univ ms measurable_const) eq]
    exact reversible_on MeasurableSet.univ ExPenalty.flip (AnyProposal.pen_le_one _) (fun z hz => absurd (Set.mem_univ z) hz)
      (AnyProposal.pen_balance (fun _ => Iff.rfl) ExPenalty.flip.odd sw)
  have J := flip_jump hA A1 a0 a1 p1 p2 hr
  have := isMarkov_mh (q := (refl : Kernel (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D)))) (hA := hA) A1
  have C := exists_chain (mh refl _ hA) two
  have key := batch_test (π := two) memLp_coord ratio (B := fun _ => b) measurable_const (fun _ => hb.le) (integrable_const _) hσ
    (ms.pow_const 2) (fun x x' => low (x, x')) (fun x x' => congrArg (· ^ 2) (sw (x, x'))) (measurable_rule_sq ms)
    (fun _ _ => le_min zero_le_one (exp_pos _).le) (fun _ _ => min_le_left _ _) (fun x x' _ _ => rule_sq_balance sw (x, x'))
    ((metropolis_iff hA A1).mpr C) (i := ⟨0, hD⟩) (by rw [var_coord]; exact one_pos)
    (fun j => by rw [← move_eq hA A1, ← move_eq hA A1, (J _).1, (J j).1, var_coord, var_coord])
  obtain ⟨-, h | ⟨τ, h, le⟩⟩ := key
  · exact absurd ((J _).2 C) (not_tendsto_nhds_of_tendsto_atTop h _)
  · rw [tendsto_nhds_unique h ((J _).2 C)] at le
    simpa [var_coord] using le

end Example

end RTS.Paper.RayTracer
