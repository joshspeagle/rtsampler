import RTS.Adjusted.NoisyTests.SequentialPair
import RTS.Adjusted.NoisyTests.PenaltyEveryProposal

/-!
# The chain with a sequential accept test (paper: `prop:sequential`, averaging and cost)

`μ` is the target, `q` the proposal kernel, `T` a swap-invariant set of pairs on which the log ratio `Λ` exists
(`LogRatio.exists_logRatio` supplies both for every `μ` and `q`). Proposals outside `T` are rejected without a term. At the
pair `z` the rule `R z` sees independent terms of the law `P z (Λ z)`, whose information is at most that of a normal term with
variance `v z ≥ σ₁² |x' - x|²`. The rule is the same at the pair and at its swap.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real InformationTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.SeqChain

open TestChain AnyProposal SeqRule SeqPair

variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y] {ν : Measure U} [IsProbabilityMeasure ν]

theorem prob_congr (R : Rule U Y) {Q Q' : Measure Y} [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] (h : Q = Q') :
    R.prob ν Q = R.prob ν Q' := by subst h; rfl

theorem terms_congr (R : Rule U Y) {Q Q' : Measure Y} [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] (h : Q = Q') :
    R.terms ν Q = R.terms ν Q' := by subst h; rfl

section Average

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {F : Ω → Ω} {W : Ω → ℝ}

/-- **Average over the pairs.** The expected squared jump is at most four times the mean number of terms, over `σ₁²`. -/
theorem total_jump_le (hF : FlipSymmetric Pr F W) {v : Ω → ℝ} (v0 : ∀ ω, 0 ≤ v ω) (hvF : ∀ ω, v (F ω) = v ω) {r2 : Ω → ℝ≥0∞}
    (hr : Measurable r2) (hrF : ∀ ω, r2 (F ω) = r2 ω) {σ2 : ℝ≥0∞} (hσ : σ2 ≠ 0) (hσ' : σ2 ≠ ∞)
    (hn : ∀ ω, σ2 * r2 ω ≤ ENNReal.ofReal (v ω)) {P : Ω → ℝ → Measure Y} [∀ ω w, IsProbabilityMeasure (P ω w)]
    (hPF : ∀ ω, P (F ω) = P ω) (hP : ∀ ω, v ω ≠ 0 → ∀ w w', klDiv (P ω w) (P ω w') ≤ ENNReal.ofReal ((w - w') ^ 2 / (2 * v ω)))
    {R : Ω → Rule U Y} (hRF : ∀ ω, R (F ω) = R ω) (mA : Measurable fun ω => (R ω).prob ν (P ω (W ω)))
    (mN : Measurable fun ω => (R ω).terms ν (P ω (W ω)))
    (hb : ∀ ω, v ω ≠ 0 → ∀ w, W ω = 0 ∨ w = W ω → Balanced (R ω) ν (P ω) w) :
    σ2 * ∫⁻ ω, r2 ω * (R ω).prob ν (P ω (W ω)) ∂Pr ≤ 4 * ∫⁻ ω, (R ω).terms ν (P ω (W ω)) ∂Pr := by
  rw [← lintegral_const_mul' _ _ hσ', ← lintegral_const_mul _ mN]
  refine Penalty.lintegral_le_of_paired hF ((hr.mul mA).const_mul _) (mN.const_mul _) fun ω => ?_
  have e1 : (R (F ω)).prob ν (P (F ω) (W (F ω))) = (R ω).prob ν (P ω (-W ω)) := by
    rw [hRF]; exact prob_congr _ (by rw [hPF, hF.odd])
  have e2 : (R (F ω)).terms ν (P (F ω) (W (F ω))) = (R ω).terms ν (P ω (-W ω)) := by
    rw [hRF]; exact terms_congr _ (by rw [hPF, hF.odd])
  rw [e1, e2, hrF]
  by_cases hv : v ω = 0
  · have := hn ω
    rw [hv, ENNReal.ofReal_zero, nonpos_iff_eq_zero, mul_eq_zero] at this
    rw [this.resolve_left hσ]; simp
  · have h := pair (lt_of_le_of_ne (v0 ω) (Ne.symm hv)) (hP ω hv) (R ω) (hb ω hv)
    calc _ = σ2 * r2 ω * ((R ω).prob ν (P ω (W ω)) + (R ω).prob ν (P ω (-W ω)) * ENNReal.ofReal (exp (-W ω))) := by
          rw [Penalty.e]; ring
      _ ≤ ENNReal.ofReal (v ω) * ((R ω).prob ν (P ω (W ω)) + (R ω).prob ν (P ω (-W ω)) * ENNReal.ofReal (exp (-W ω))) :=
          mul_le_mul' (hn ω) le_rfl
      _ ≤ _ := h
      _ = _ := by rw [Penalty.e]; ring

end Average

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- The acceptance probability of the chain: the one of the rule on `T`, and zero where the reverse proposal is impossible. -/
noncomputable def acc (T : Set (Eu × Eu)) (ν : Measure U) (R : Eu × Eu → Rule U Y) (P : Eu × Eu → ℝ → Measure Y)
    [∀ z w, IsProbabilityMeasure (P z w)] (Λ : Eu × Eu → ℝ) : Eu × Eu → ℝ≥0∞ :=
  T.indicator fun z => (R z).prob ν (P z (Λ z))

theorem measurable_acc {T : Set (Eu × Eu)} (hT : MeasurableSet T) {R : Eu × Eu → Rule U Y} {P : Eu × Eu → ℝ → Measure Y}
    [∀ z w, IsProbabilityMeasure (P z w)] {Λ : Eu × Eu → ℝ} (mA : Measurable fun z => (R z).prob ν (P z (Λ z))) :
    Measurable (acc T ν R P Λ) := mA.indicator hT

/-- The mean number of terms per proposal at stationarity. -/
noncomputable def meanTerms (μ : Measure Eu) (q : Kernel Eu Eu) (T : Set (Eu × Eu)) (ν : Measure U) (R : Eu × Eu → Rule U Y)
    (P : Eu × Eu → ℝ → Measure Y) [∀ z w, IsProbabilityMeasure (P z w)] (Λ : Eu × Eu → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in T, (R z).terms ν (P z (Λ z)) ∂(μ ⊗ₘ q)

/-- **`prop:sequential` for terms of any law.** Every rule that sees the terms one at a time, decides after each of them
whether to stop, and satisfies detailed balance at every log ratio. At pairs with `Λ ≠ 0` only the detailed balance of the
chain is used. -/
theorem any_terms {q : Kernel Eu Eu} [IsMarkovKernel q] {μ : Measure Eu} [IsProbabilityMeasure μ] {T : Set (Eu × Eu)}
    (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T) {Λ : Eu × Eu → ℝ}
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {v : Eu × Eu → ℝ} (hvs : ∀ z, v z.swap = v z) {σ2 : ℝ} (σ0 : 0 < σ2)
    (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ v z) {P : Eu × Eu → ℝ → Measure Y} [∀ z w, IsProbabilityMeasure (P z w)]
    (hPs : ∀ z, P z.swap = P z) (hP : ∀ z, v z ≠ 0 → ∀ w w', klDiv (P z w) (P z w') ≤ ENNReal.ofReal ((w - w') ^ 2 / (2 * v z)))
    {R : Eu × Eu → Rule U Y} (hRs : ∀ z, R z.swap = R z) (mA : Measurable fun z => (R z).prob ν (P z (Λ z)))
    (mN : Measurable fun z => (R z).terms ν (P z (Λ z)))
    (hb : ∀ z, v z ≠ 0 → ∀ w, Λ z = 0 ∨ w = Λ z → Balanced (R z) ν (P z) w) (iN : meanTerms μ q T ν R P Λ ≠ ∞) :
    (mh q (acc T ν R P Λ) (measurable_acc hT mA)).IsReversible μ ∧
    ENNReal.ofReal σ2 * ∑ i, ejump (mh q (acc T ν R P Λ) (measurable_acc hT mA)) μ i ≤ 4 * meanTerms μ q T ν R P Λ ∧
    ∀ i, (∀ j, ejump (mh q (acc T ν R P Λ) (measurable_acc hT mA)) μ i ≤
      ejump (mh q (acc T ν R P Λ) (measurable_acc hT mA)) μ j) →
    ejump (mh q (acc T ν R P Λ) (measurable_acc hT mA)) μ i ≤ ENNReal.ofReal (4 * (meanTerms μ q T ν R P Λ).toReal / (D * σ2)) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
      (_ : ReversibleChain.Chain Q ℱ (mh q (acc T ν R P Λ) (measurable_acc hT mA)) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      0 < (ejump (mh q (acc T ν R P Λ) (measurable_acc hT mA)) μ i).toReal ∧
      (4 - (ejump (mh q (acc T ν R P Λ) (measurable_acc hT mA)) μ i).toReal) * (D * σ2) / 4 ≤
        avar * (meanTerms μ q T ν R P Λ).toReal ∧
        D * σ2 - (meanTerms μ q T ν R P Λ).toReal ≤
          (4 - (ejump (mh q (acc T ν R P Λ) (measurable_acc hT mA)) μ i).toReal) * (D * σ2) / 4) := by
  have v0 : ∀ z, 0 ≤ v z := fun z => (by positivity : 0 ≤ σ2 * ‖z.2 - z.1‖ ^ 2).trans (hn z)
  have r1 : ∀ z, acc T ν R P Λ z ≤ 1 := fun z => Set.indicator_le' (fun z _ => prob_le_one _ _) (fun _ _ => zero_le_one) z
  have bal : ∀ z, acc T ν R P Λ z.swap * ENNReal.ofReal (exp (-Λ z)) = acc T ν R P Λ z := fun z => by
    by_cases hz : z ∈ T
    · have e1 : (R z.swap).prob ν (P z.swap (Λ z.swap)) = (R z).prob ν (P z (-Λ z)) := by
        rw [hRs]; exact prob_congr _ (by rw [hPs, hΛ.odd])
      rw [acc, Set.indicator_of_mem hz, Set.indicator_of_mem ((hTs z).mpr hz), e1]
      by_cases e : v z = 0
      · -- no noise forces `x' = x`, where the log ratio vanishes
        have h0 := hn z
        rw [e] at h0
        have h2 : ‖z.2 - z.1‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖z.2 - z.1‖]) (sq_nonneg _)
        have h3 : z.2 = z.1 := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))
        have h4 : Λ z = 0 := by
          have := hΛ.odd z
          rw [show z.swap = z from Prod.ext h3 h3.symm] at this; linarith
        rw [show (R z).prob ν (P z (-Λ z)) = (R z).prob ν (P z (Λ z)) from prob_congr _ (by rw [h4, neg_zero]),
          show ENNReal.ofReal (exp (-Λ z)) = 1 by rw [h4]; simp, mul_one]
      · rw [hb z e (Λ z) (.inr rfl), mul_comm]
    · rw [acc, Set.indicator_of_notMem hz, Set.indicator_of_notMem fun h => hz ((hTs z).mp h), zero_mul]
  have hr := AnyProposal.reversible (hA := measurable_acc hT mA) hT hΛ r1 (fun z hz => Set.indicator_of_notMem hz _) bal
  have t := total_jump_le hΛ v0 hvs (r2 := fun z => ENNReal.ofReal (‖z.2 - z.1‖ ^ 2)) (by fun_prop)
    (fun z => by rw [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]) (σ2 :=
      ENNReal.ofReal σ2) (by simpa using σ0) ENNReal.ofReal_ne_top
    (fun z => by rw [← ENNReal.ofReal_mul σ0.le]; exact ENNReal.ofReal_le_ofReal (hn z)) hPs hP hRs mA mN hb
  have t' : ENNReal.ofReal σ2 * ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * acc T ν R P Λ z ∂(μ ⊗ₘ q) ≤
      4 * meanTerms μ q T ν R P Λ := by
    refine le_trans (le_of_eq ?_) t
    rw [← lintegral_off hT fun z hz => by rw [acc, Set.indicator_of_notMem hz, mul_zero]]
    congr 1
    refine setLIntegral_congr_fun hT fun z hz => ?_
    simp only [acc, Set.indicator_of_mem hz]
  refine ⟨hr, by rw [sum_ejump (hA := measurable_acc hT mA) r1]; exact t', fun i hmin => ?_⟩
  have t2 := t'
  rw [← ENNReal.ofReal_toReal iN, ← ENNReal.ofReal_ofNat 4] at t2
  have c := AnyProposal.cost (hA := measurable_acc hT mA) r1 hr σ0 (by norm_num : (0 : ℝ) < 4) ENNReal.toReal_nonneg t2 hmin
  refine ⟨c.1, fun hv Ω m0 Q _ ℱ x C avar hl => ?_⟩
  obtain ⟨c0, c1, c2⟩ := c.2 hv C hl
  rw [div_self (by norm_num : (4 : ℝ) ≠ 0), one_mul] at c2
  exact ⟨c0, c1, c2⟩

end RTS.SeqChain
