import RTS.Paper.Thermostat.NormalPosterior
import RTS.Cost.CostLaw.CostUnderStepRule

/-!
# Minimax information lower bound (`thm:price`, Theorem 9)

The paper (writing `x_⋆` for the unknown target mean, called `m` in the Lean definitions below):

> **Theorem 9 (Minimax information lower bound).** Let `π = N(x_⋆, H⁻¹)` with unknown mean `x_⋆ ∈ ℝ^D`. Consider any sequential algorithm that
> at each oracle query chooses a query point and a batch size `b ≥ 1` (bounded by a query-specific maximum fixed in advance), receives
> `s(x) + η` with `η ~ N(0, Σ₁/b)`, may adapt future choices using prior oracle replies and auxiliary randomness, and stops after finitely many
> queries. If the algorithm estimates `w · x_⋆` with mean squared error at most `wᵀ H⁻¹ w / k` for every `x_⋆ ∈ ℝ^D` using at most `n` expected
> single-observation gradient queries for every `x_⋆`, then `n ≥ k c(w)`.

The cost is `c(w) = wᵀ H⁻¹ Σ₁ H⁻¹ w / wᵀ H⁻¹ w`, equation (24).

**Where to look.** `Method` says what a method is, and `answers`, `queries`, `gradients` and `result` describe what happens when it runs.
`drawCost` is `c(w)`, and `price` is the theorem. `answer_error` says that the error of an answer has the distribution `N(0, Σ₁/b)`.

**Notation.** The matrix `Hinv` is `H⁻¹`. The additional randomness of the method is a random element of a set `W` with any distribution `μ`.
The error of a single estimate is `R ξ`, where `ξ` is a standard normal vector and `R` is a matrix with `R Rᵀ = Σ₁`, so its distribution is
`N(0, Σ₁)`. The vector for the estimate `j` in the answer to the query `i` is `ξ i j`, and all these vectors are independent. The answer to a
query is the mean of its `b` estimates, so it is the score plus an error from `N(0, Σ₁/b)`.

**Differences from the paper.**
* A query may also have `b = 0`. Its answer is then the zero vector and costs nothing.
* The queries, the decision to stop and the estimate are measurable functions of what the method knows. The mean squared error and the
  mean number of estimates are finite, which the paper implies when it bounds them.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The cost of a draw** (24), `c(w) = wᵀ H⁻¹ Σ₁ H⁻¹ w / wᵀ H⁻¹ w`, with `Hinv = H⁻¹` and `Sig = Σ₁`. -/
noncomputable def drawCost (Hinv Sig : E →L[ℝ] E) (w : E) : ℝ := ⟪Hinv w, Sig (Hinv w)⟫ / ⟪w, Hinv w⟫

/-! ### What a method is -/

/-- **A method.** After `n` answers it knows its additional random number `r` and the answers `a 0, …, a (n - 1)`. -/
structure Method (E W : Type*) [MeasurableSpace E] [MeasurableSpace W] where
  /-- The next query: the point `x`, and the number `b` of estimates of the score at `x`, whose mean is the answer. -/
  query : (n : ℕ) → W → (Fin n → E) → E × ℕ
  /-- The decision to stop. -/
  stops : (n : ℕ) → W → (Fin n → E) → Prop
  /-- The estimate of the number `w · m`, if the method stops now. -/
  estimate : (n : ℕ) → W → (Fin n → E) → ℝ
  /-- The maximum of the number `b` in each query. -/
  limit : ℕ → ℕ
  within_limit : ∀ n r a, (query n r a).2 ≤ limit n
  measurable_query : ∀ n, Measurable fun q : W × (Fin n → E) => query n q.1 q.2
  measurable_stops : ∀ n, MeasurableSet {q : W × (Fin n → E) | stops n q.1 q.2}
  measurable_estimate : ∀ n, Measurable fun q : W × (Fin n → E) => estimate n q.1 q.2

/-- The answer to the query `(x, b)`: the mean of `b` estimates of the score `-H (x - m)` with the errors `R (ξ j)`. -/
noncomputable def answer (H R : E →L[ℝ] E) (m : E) (q : E × ℕ) (ξ : ℕ → E) : E :=
  (q.2 : ℝ)⁻¹ • ∑ j ∈ range q.2, (-H (q.1 - m) + R (ξ j))

namespace Method

variable [MeasurableSpace E] {W : Type*} [MeasurableSpace W] (M : Method E W) (H R : E →L[ℝ] E) (m : E) (r : W) (ξ : ℕ → ℕ → E)

/-- The first `n` answers, if the posterior mean is `m`. -/
noncomputable def answers : (n : ℕ) → Fin n → E
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (answers n) (answer H R m (M.query n r (answers n)) (ξ n))

/-- The number of queries: the first `n` at which the method stops. -/
noncomputable def queries : ℕ := sInf {n | M.stops n r (M.answers H R m r ξ n)}

/-- The number of estimates of the score that the method uses. -/
noncomputable def gradients : ℝ := ∑ i ∈ range (M.queries H R m r ξ), ((M.query i r (M.answers H R m r ξ i)).2 : ℝ)

/-- The estimate of `w · m` with which the method ends. -/
noncomputable def result : ℝ := M.estimate (M.queries H R m r ξ) r (M.answers H R m r ξ (M.queries H R m r ξ))

end Method

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {W : Type*} [MeasurableSpace W]

/-- The distribution of all random numbers: the additional randomness has the distribution `μ`, and the vectors `ξ i j` are independent
standard normal vectors. -/
noncomputable def methodLaw (μ : Measure W) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Measure (W × (ℕ → ℕ → E)) :=
  μ.prod (Measure.infinitePi fun _ => Measure.infinitePi fun _ => stdGaussian E)

/-! ### These definitions are those of the archive -/

section Bridge

open CostSequential CostGaussian

variable (M : Method E W) (H R : E →L[ℝ] E) (m : E) (r : W) (ξ : ℕ → ℕ → E)

/-- The first `n` entries of a history. -/
def firsts (n : ℕ) (a : ℕ → E) : Fin n → E := fun i => a i

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem firsts_measurable (n : ℕ) : Measurable fun q : W × (ℕ → E) => (q.1, firsts n q.2) :=
  measurable_fst.prodMk (Measurable.of_eval fun i => (measurable_pi_apply (i : ℕ)).comp measurable_snd)

/-- The method has stopped at or before the time `n`. -/
def stopSet (n : ℕ) : Set (W × (ℕ → E)) := {q | ∃ j ≤ n, M.stops j q.1 (firsts j q.2)}

/-- The method stops exactly at the time `j`. -/
def firstStop (j : ℕ) : Set (W × (ℕ → E)) := {q | M.stops j q.1 (firsts j q.2) ∧ ∀ i < j, ¬ M.stops i q.1 (firsts i q.2)}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem stops_measurable (j : ℕ) : MeasurableSet {q : W × (ℕ → E) | M.stops j q.1 (firsts j q.2)} :=
  firsts_measurable j (M.measurable_stops j)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem stopSet_measurable (n : ℕ) : MeasurableSet (stopSet M n) := by
  have : stopSet M n = ⋃ j ∈ Set.Iic n, {q : W × (ℕ → E) | M.stops j q.1 (firsts j q.2)} := by ext q; simp [stopSet]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun j _ => stops_measurable M j

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem firstStop_measurable (j : ℕ) : MeasurableSet (firstStop M j) := by
  have : firstStop M j = {q : W × (ℕ → E) | M.stops j q.1 (firsts j q.2)} ∩
      ⋂ i ∈ Set.Iio j, {q : W × (ℕ → E) | M.stops i q.1 (firsts i q.2)}ᶜ := by ext q; simp [firstStop]
  rw [this]
  exact (stops_measurable M j).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ => (stops_measurable M i).compl)

open Classical in
/-- The queries of the method in the form of the archive. After it has stopped, it makes no query. -/
noncomputable def rule (k : ℕ) (q : W × (ℕ → E)) : E × ℕ := if q ∈ stopSet M k then (0, 0) else M.query k q.1 (firsts k q.2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem rule_measurable (k : ℕ) : Measurable (rule M k) :=
  Measurable.ite (stopSet_measurable M k) measurable_const ((M.measurable_query k).comp (firsts_measurable k))

open Classical in
/-- The estimate of the method in the form of the archive. -/
noncomputable def outcome (n : ℕ) (q : W × (ℕ → E)) : ℝ :=
  ∑ j ∈ range (n + 1), (firstStop M j).indicator (fun q => M.estimate j q.1 (firsts j q.2)) q

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem outcome_measurable (n : ℕ) : Measurable (outcome M n) :=
  Finset.measurable_sum _ fun j _ => ((M.measurable_estimate j).comp (firsts_measurable j)).indicator (firstStop_measurable M j)

/-- The answers in the archive. -/
noncomputable def history (n : ℕ) : ℕ → E := run (rule M) (batchAns H R m) 0 r ξ n

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem history_succ (n : ℕ) : history M H R m r ξ (n + 1) =
    Function.update (history M H R m r ξ n) n (batchAns H R m (rule M n (r, history M H R m r ξ n)) (ξ n)) := rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Later answers do not change the earlier ones. -/
theorem history_firsts {j n : ℕ} (h : j ≤ n) : firsts j (history M H R m r ξ n) = firsts j (history M H R m r ξ j) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih, history_succ]
    funext i
    exact Function.update_of_ne (by have := i.2; omega) _ _

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- As long as the method has not stopped, the archive has the same answers. -/
theorem history_eq (n : ℕ) (h : ∀ i < n, ¬ M.stops i r (M.answers H R m r ξ i)) :
    firsts n (history M H R m r ξ n) = M.answers H R m r ξ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · funext i; exact i.elim0
    have e := ih n (Nat.lt_succ_self n) fun i hi => h i (hi.trans (Nat.lt_succ_self n))
    have ns : (r, history M H R m r ξ n) ∉ stopSet M n := by
      rintro ⟨j, hj, s⟩
      rw [history_firsts M H R m r ξ hj, ih j (Nat.lt_succ_of_le hj) fun i hi => h i (hi.trans (Nat.lt_succ_of_le hj))] at s
      exact h j (Nat.lt_succ_of_le hj) s
    have q : rule M n (r, history M H R m r ξ n) = M.query n r (M.answers H R m r ξ n) := by
      rw [rule, ite_eq_right ns]; exact congrArg _ e
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Method.answers, Fin.snoc_last, history_succ, q]
      exact Function.update_self _ _ _
    · rw [Method.answers, Fin.snoc_castSucc, ← e, history_succ]
      exact Function.update_of_ne (by have := i.2; simp; omega) _ _

variable {M H R m r ξ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The first stop in the archive is the number of queries. -/
theorem queries_eq {j n : ℕ} (hj : j ≤ n) (h : (r, history M H R m r ξ n) ∈ firstStop M j) :
    M.queries H R m r ξ = j ∧ firsts j (history M H R m r ξ n) = M.answers H R m r ξ j := by
  have a : ∀ i ≤ j, firsts i (history M H R m r ξ n) = M.answers H R m r ξ i := fun i => by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rw [history_firsts M H R m r ξ (hi.trans hj)]
      refine history_eq M H R m r ξ i fun l hl => ?_
      rw [← ih l hl (hl.le.trans hi)]
      exact h.2 l (hl.trans_le hi)
  refine ⟨le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨j, ?_⟩ fun i hi => ?_), a j le_rfl⟩
  · change M.stops j r _; rw [← a j le_rfl]; exact h.1
  · change M.stops j r _; rw [← a j le_rfl]; exact h.1
  · by_contra lt
    push Not at lt
    refine h.2 i lt ?_
    change M.stops i r (firsts i (history M H R m r ξ n))
    rw [a i lt.le]; exact hi

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- If the method stops, it does so after the number of queries. -/
theorem stops_at (h : ∃ i, M.stops i r (M.answers H R m r ξ i)) {n : ℕ} (hn : M.queries H R m r ξ ≤ n) :
    (r, history M H R m r ξ n) ∈ firstStop M (M.queries H R m r ξ) := by
  have b : ∀ i < M.queries H R m r ξ, ¬ M.stops i r (M.answers H R m r ξ i) := fun i hi s => absurd (Nat.sInf_le s) (not_le.mpr hi)
  have a : ∀ i ≤ M.queries H R m r ξ, firsts i (history M H R m r ξ n) = M.answers H R m r ξ i := fun i hi => by
    rw [history_firsts M H R m r ξ (hi.trans hn)]
    exact history_eq M H R m r ξ i fun l hl => b l (hl.trans_le hi)
  refine ⟨?_, fun i hi => ?_⟩
  · change M.stops _ r (firsts _ (history M H R m r ξ n)); rw [a _ le_rfl]
    exact Nat.sInf_mem (s := {n | M.stops n r (M.answers H R m r ξ n)}) h
  · change ¬ M.stops i r (firsts i (history M H R m r ξ n)); rw [a i hi.le]; exact b i hi

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem outcome_eq {n : ℕ} (h : (r, history M H R m r ξ n) ∈ stopSet M n) :
    outcome M n (r, history M H R m r ξ n) = M.result H R m r ξ := by
  classical
  -- the first stop
  obtain ⟨j, hj, s⟩ : ∃ j ≤ n, (r, history M H R m r ξ n) ∈ firstStop M j := by
    obtain ⟨j, hj, s⟩ := h
    have ex : ∃ i, M.stops i r (firsts i (history M H R m r ξ n)) := ⟨j, s⟩
    exact ⟨Nat.find ex, (Nat.find_min' ex s).trans hj, Nat.find_spec ex, fun i hi => Nat.find_min ex hi⟩
  obtain ⟨q, a⟩ := queries_eq hj s
  rw [outcome, sum_eq_single j]
  · rw [Set.indicator_of_mem s, Method.result, q]; exact congrArg _ a
  · intro i _ ne
    refine Set.indicator_of_notMem (fun t => ne ?_) _
    rcases lt_trichotomy i j with l | l | l
    · exact absurd t.1 (s.2 i l)
    · exact l
    · exact absurd s.1 (t.2 j l)
  · intro nj; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hj)) nj

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The archive counts the same estimates. -/
theorem used_le (h : ∃ i, M.stops i r (M.answers H R m r ξ i)) (n : ℕ) :
    used (rule M) (batchAns H R m) 0 (fun q => (q.2 : ℝ)) n r ξ ≤ M.gradients H R m r ξ := by
  classical
  have e : ∀ k, ((rule M k (r, history M H R m r ξ k)).2 : ℝ) =
      if k < M.queries H R m r ξ then ((M.query k r (M.answers H R m r ξ k)).2 : ℝ) else 0 := fun k => by
    split_ifs with hk
    · have b : ∀ i < k, ¬ M.stops i r (M.answers H R m r ξ i) := fun i hi s => absurd (Nat.sInf_le s) (not_le.mpr (hi.trans hk))
      have ns : (r, history M H R m r ξ k) ∉ stopSet M k := by
        rintro ⟨j, hj, s⟩
        rw [history_firsts M H R m r ξ hj, history_eq M H R m r ξ j fun i hi => b i (hi.trans_le hj)] at s
        exact absurd (Nat.sInf_le s) (not_le.mpr (hj.trans_lt hk))
      rw [rule, ite_eq_right ns]
      change ((M.query k r (firsts k (history M H R m r ξ k))).2 : ℝ) = _
      rw [history_eq M H R m r ξ k b]
    · have : (r, history M H R m r ξ k) ∈ stopSet M k := ⟨_, not_lt.mp hk, (stops_at h (not_lt.mp hk)).1⟩
      rw [rule, ite_eq_left this]; simp
  have : used (rule M) (batchAns H R m) 0 (fun q => (q.2 : ℝ)) n r ξ =
      ∑ k ∈ range n, ((rule M k (r, history M H R m r ξ k)).2 : ℝ) := rfl
  rw [this, Method.gradients]
  simp only [e]
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (mem_filter.mp hk).2) fun _ _ _ => Nat.cast_nonneg _

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem used_limit (n : ℕ) (m : E) (r : W) (ξ : ℕ → ℕ → E) :
    used (rule M) (batchAns H R m) 0 (fun q => (q.2 : ℝ)) n r ξ ≤ ∑ k ∈ range n, (M.limit k : ℝ) := by
  classical
  refine sum_le_sum fun k _ => Nat.cast_le.mpr ?_
  rw [rule]; split_ifs
  · exact Nat.zero_le _
  · exact M.within_limit _ _ _

variable (M H R)

theorem sum_measurable (b : ℕ) : Measurable fun q : (E × E) × (ℕ → E) => ∑ j ∈ range b, (-H (q.1.2 - q.1.1) + R (q.2 j)) := by
  have t : ∀ j, Measurable fun q : (E × E) × (ℕ → E) => R (q.2 j) := fun j =>
    R.continuous.measurable.comp ((measurable_pi_apply j).comp measurable_snd)
  have d : Measurable fun q : (E × E) × (ℕ → E) => q.1.2 - q.1.1 :=
    (measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst)
  have s : Measurable fun q : (E × E) × (ℕ → E) => -H (q.1.2 - q.1.1) := (H.continuous.measurable.comp d).neg
  exact Finset.measurable_sum _ fun j _ => s.add (t j)

theorem fixed_measurable (b : ℕ) : Measurable fun q : (E × E) × (ℕ → E) => answer H R q.1.1 (q.1.2, b) q.2 := by
  have u := (sum_measurable H R b).const_smul ((b : ℝ)⁻¹)
  unfold answer
  exact u

theorem number_measurable : Measurable fun q : ℕ × ((E × E) × (ℕ → E)) => answer H R q.2.1.1 (q.2.1.2, q.1) q.2.2 :=
  measurable_from_prod_countable_right (fixed_measurable H R)

theorem answer_measurable : Measurable fun q : (E × (E × ℕ)) × (ℕ → E) => answer H R q.1.1 q.1.2 q.2 := by
  have F : Measurable fun q : (E × (E × ℕ)) × (ℕ → E) => ((q.1.2.2, ((q.1.1, q.1.2.1), q.2)) : ℕ × ((E × E) × (ℕ → E))) :=
    (measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
      (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
  have e := (number_measurable H R).comp F
  exact e

theorem next_measurable (n : ℕ) (ih : Measurable fun q : E × (W × (ℕ → ℕ → E)) => M.answers H R q.1 q.2.1 q.2.2 n) :
    Measurable fun q : E × (W × (ℕ → ℕ → E)) => answer H R q.1 (M.query n q.2.1 (M.answers H R q.1 q.2.1 q.2.2 n)) (q.2.2 n) := by
  have mr : Measurable fun q : E × (W × (ℕ → ℕ → E)) => q.2.1 := measurable_fst.comp measurable_snd
  have mz : Measurable fun q : E × (W × (ℕ → ℕ → E)) => q.2.2 n := (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)
  have qu := (M.measurable_query n).comp (mr.prodMk ih)
  have e := (answer_measurable H R).comp ((measurable_fst.prodMk qu).prodMk mz)
  exact e

/-- The answers are measurable functions of the mean `m` and of all random numbers. -/
theorem answers_measurable (n : ℕ) :
    Measurable fun q : E × (W × (ℕ → ℕ → E)) => M.answers H R q.1 q.2.1 q.2.2 n := by
  induction n with
  | zero => exact Measurable.of_eval fun i => i.elim0
  | succ n ih =>
    have new := next_measurable M H R n ih
    refine Measurable.of_eval fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [Method.answers, Fin.snoc_last] using new
    · have e := (measurable_pi_apply i).comp ih
      simp only [Method.answers, Fin.snoc_castSucc]
      exact e

theorem queries_measurable : Measurable fun q : E × (W × (ℕ → ℕ → E)) => M.queries H R q.1 q.2.1 q.2.2 := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → Set (E × (W × (ℕ → ℕ → E))), Q = fun n => {q | M.stops n q.2.1 (M.answers H R q.1 q.2.1 q.2.2 n)} := ⟨_, rfl⟩
  have mQ : ∀ n, MeasurableSet (Q n) := fun n => by
    rw [hQ]; exact ((measurable_fst.comp measurable_snd).prodMk (answers_measurable M H R n)) (M.measurable_stops n)
  refine measurable_to_countable' fun j => ?_
  have e : (fun q : E × (W × (ℕ → ℕ → E)) => M.queries H R q.1 q.2.1 q.2.2) ⁻¹' {j} =
      (Q j ∩ ⋂ i ∈ Set.Iio j, (Q i)ᶜ) ∪ (if j = 0 then ⋂ i, (Q i)ᶜ else ∅) := by
    ext q
    have hq : M.queries H R q.1 q.2.1 q.2.2 = sInf {n | q ∈ Q n} := by rw [hQ]; rfl
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hq, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter, Set.mem_Iio,
      Set.mem_compl_iff]
    constructor
    · intro h
      by_cases ex : ∃ n, q ∈ Q n
      · have mem : sInf {n | q ∈ Q n} ∈ {n | q ∈ Q n} := Nat.sInf_mem ex
        rw [h] at mem
        exact .inl ⟨mem, fun i hi hq => absurd (Nat.sInf_le hq) (not_le.mpr (h ▸ hi))⟩
      · push Not at ex
        have : {n | q ∈ Q n} = ∅ := Set.eq_empty_iff_forall_notMem.mpr ex
        rw [this, Nat.sInf_empty] at h
        right; rw [ite_eq_left h.symm]; simpa using ex
    · rintro (⟨a, b⟩ | a)
      · refine le_antisymm (Nat.sInf_le a) (le_csInf ⟨j, a⟩ fun i hi => ?_)
        by_contra lt
        exact b i (not_le.mp lt) hi
      · split_ifs at a with j0
        · have : {n | q ∈ Q n} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun n => by simpa using Set.mem_iInter.mp a n
          rw [this, Nat.sInf_empty, j0]
        · exact absurd a (Set.notMem_empty _)
  rw [e]
  refine ((mQ j).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ => (mQ i).compl)).union ?_
  split_ifs
  · exact MeasurableSet.iInter fun i => (mQ i).compl
  · exact MeasurableSet.empty

theorem result_measurable : Measurable fun q : E × (W × (ℕ → ℕ → E)) => M.result H R q.1 q.2.1 q.2.2 := by
  have : Measurable fun q : ℕ × (E × (W × (ℕ → ℕ → E))) => M.estimate q.1 q.2.2.1 (M.answers H R q.2.1 q.2.2.1 q.2.2.2 q.1) :=
    measurable_from_prod_countable_right fun n =>
      (M.measurable_estimate n).comp ((measurable_fst.comp measurable_snd).prodMk (answers_measurable M H R n))
  exact this.comp ((queries_measurable M H R).prodMk measurable_id)

end Bridge

/-! ### The error of an answer -/

/-- **The error of an answer.** The answer to a query with `b ≥ 1` is the score at the point plus an error from `N(0, Σ₁/b)`: the error is
normal, it has the mean zero, and its covariance matrix is `Σ₁/b` with `Σ₁ = R Rᵀ`. -/
theorem answer_error (H R : E →L[ℝ] E) (m x : E) {b : ℕ} (hb : 1 ≤ b) :
    let P := Measure.infinitePi fun _ : ℕ => stdGaussian E
    let error := fun ξ : ℕ → E => answer H R m (x, b) ξ - -H (x - m)
    IsGaussian (P.map error) ∧ ∫ ξ, error ξ ∂P = 0 ∧ covMatrix P error = (b : ℝ)⁻¹ • (R * ContinuousLinearMap.adjoint R) := by
  intro P error
  have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  -- the error is the mean of the errors of the `b` estimates
  have form : error = fun ξ => (b : ℝ)⁻¹ • ∑ j : Fin b, R (ξ j) := funext fun ξ => by
    change (b : ℝ)⁻¹ • ∑ j ∈ range b, (-H (x - m) + R (ξ j)) - -H (x - m) = _
    rw [sum_add_distrib, sum_const, card_range, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ b0, add_sub_cancel_left, sum_range]
  -- these errors are independent and normal
  have law : ∀ j : ℕ, P.map (fun ξ => ξ j) = stdGaussian E := fun j => Measure.infinitePi_map_eval _ j
  have ind : iIndepFun (fun (j : Fin b) (ξ : ℕ → E) => R (ξ j)) P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => stdGaussian E) (X := fun _ => R) fun _ => R.continuous.measurable).precomp Fin.val_injective
  have one : ∀ j : Fin b, HasGaussianLaw (fun ξ : ℕ → E => R (ξ j)) P := fun j => by
    have i : IsGaussian (P.map fun ξ : ℕ → E => ξ j) := by rw [law]; infer_instance
    have c : HasGaussianLaw (fun ξ : ℕ → E => ξ (j : ℕ)) P := IsGaussian.hasGaussianLaw (measurable_pi_apply (j : ℕ)).aemeasurable
    exact c.map R
  have g : HasGaussianLaw error P := by
    rw [form]; exact (iIndepFun.hasGaussianLaw_fun_sum one ind).map ((b : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E)
  have pP : IsProbabilityMeasure P := g.isProbabilityMeasure
  -- the mean and the variance of one of them along a vector `a`
  have at1 : ∀ (a : E) (j : Fin b), (fun ξ : ℕ → E => ⟪a, R (ξ j)⟫) =
      (fun y : E => innerSL ℝ (ContinuousLinearMap.adjoint R a) y) ∘ fun ξ : ℕ → E => ξ j := fun a j =>
    funext fun ξ => (ContinuousLinearMap.adjoint_inner_left R (ξ j) a).symm
  have mean1 : ∀ (a : E) (j : Fin b), ∫ ξ, ⟪a, R (ξ j)⟫ ∂P = 0 := fun a j => by
    have i := integral_map (μ := P) (φ := fun ξ : ℕ → E => ξ j) (f := fun y : E => innerSL ℝ (ContinuousLinearMap.adjoint R a) y)
      (measurable_pi_apply _).aemeasurable (innerSL ℝ (ContinuousLinearMap.adjoint R a)).continuous.aestronglyMeasurable
    rw [law, integral_strongDual_stdGaussian] at i
    rw [at1]; exact i.symm
  have var1 : ∀ (a : E) (j : Fin b), Var[fun ξ : ℕ → E => ⟪a, R (ξ j)⟫; P] = ‖ContinuousLinearMap.adjoint R a‖ ^ 2 := fun a j => by
    have v := variance_dual_stdGaussian (innerSL ℝ (ContinuousLinearMap.adjoint R a))
    rw [innerSL_apply_norm] at v
    rw [at1, ← variance_map (innerSL ℝ (ContinuousLinearMap.adjoint R a)).continuous.measurable.aemeasurable
      (measurable_pi_apply _).aemeasurable, law]
    exact v
  have m2 : ∀ (a : E) (j : Fin b), MemLp (fun ξ : ℕ → E => ⟪a, R (ξ j)⟫) 2 P := fun a j => (one j).memLp_two.const_inner a
  have at2 : ∀ a : E, (fun ξ => ⟪a, error ξ⟫) = fun ξ => (b : ℝ)⁻¹ * (∑ j : Fin b, fun ξ : ℕ → E => ⟪a, R (ξ j)⟫) ξ := fun a => funext fun ξ => by
    rw [form, real_inner_smul_right, inner_sum, Finset.sum_apply]
  refine ⟨g.isGaussian_map, ?_, ext_of_form (covMatrix_sym g.memLp_two) (fun u v => ?_) fun a => ?_⟩
  · refine ext_inner_left ℝ fun a => ?_
    rw [← integral_inner g.integrable, inner_zero_right, at2, integral_const_mul]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ => (m2 a j).integrable one_le_two]
    simp only [mean1, sum_const_zero, mul_zero]
  · change ⟪(b : ℝ)⁻¹ • R (ContinuousLinearMap.adjoint R u), v⟫ = ⟪u, (b : ℝ)⁻¹ • R (ContinuousLinearMap.adjoint R v)⟫
    rw [real_inner_smul_left, real_inner_smul_right]
    congr 1
    exact (ContinuousLinearMap.adjoint_inner_right R _ _).symm.trans (ContinuousLinearMap.adjoint_inner_left R _ _)
  · change _ = ⟪(b : ℝ)⁻¹ • R (ContinuousLinearMap.adjoint R a), a⟫
    rw [real_inner_comm, covMatrix_form g.memLp_two, at2, variance_const_mul,
      IndepFun.variance_sum (fun j _ => m2 a j) fun i _ j _ ij => (ind.indepFun ij).comp (φ := fun y : E => ⟪a, y⟫) (ψ := fun y : E => ⟪a, y⟫)
        (by fun_prop) (by fun_prop)]
    simp only [var1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    field_simp

/-! ### The theorem -/

/-- **Theorem 9** (`thm:price`). -/
theorem price {H Hinv Sig R : E →L[ℝ] E}
    -- the posterior precision `H` is symmetric and positive definite, `Hinv = H⁻¹`, and `R Rᵀ = Σ₁`
    (symm : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (pos : ∀ x, x ≠ 0 → 0 < ⟪x, H x⟫) (inverse : H * Hinv = 1)
    (root : R * ContinuousLinearMap.adjoint R = Sig)
    -- a method with any additional randomness, which stops after finitely many queries
    (M : Method E W) (μ : Measure W) [IsProbabilityMeasure μ]
    (stops : ∀ m, ∀ᵐ ω ∂methodLaw μ E, ∃ i, M.stops i ω.1 (M.answers H R m ω.1 ω.2 i))
    -- its mean squared error is at most `wᵀ H⁻¹ w / k`, and it uses on average at most `n` estimates of the score
    {w : E} (hw : w ≠ 0) {k n : ℝ} (hk : 0 < k)
    (finite_error : ∀ m, MemLp (fun ω => M.result H R m ω.1 ω.2 - ⟪w, m⟫) 2 (methodLaw μ E))
    (error : ∀ m, ∫ ω, (M.result H R m ω.1 ω.2 - ⟪w, m⟫) ^ 2 ∂methodLaw μ E ≤ ⟪w, Hinv w⟫ / k)
    (finite_use : ∀ m, Integrable (fun ω => M.gradients H R m ω.1 ω.2) (methodLaw μ E))
    (use : ∀ m, ∫ ω, M.gradients H R m ω.1 ω.2 ∂methodLaw μ E ≤ n) :
    k * drawCost Hinv Sig w ≤ n := by
  have inv : ∀ x, H (Hinv x) = x := fun x => congrArg (fun T : E →L[ℝ] E => T x) inverse
  have symC : ∀ x y, ⟪Hinv x, y⟫ = ⟪x, Hinv y⟫ := fun x y => by conv_lhs => rw [← inv y, ← symm, inv]
  have rt : ∀ x, R (ContinuousLinearMap.adjoint R x) = Sig x := fun x => congrArg (fun T : E →L[ℝ] E => T x) root
  have main := CostRule.lower (S := R) (C := Sig) (I := Hinv) (w := w) rt (fun x hx => by rw [real_inner_comm]; exact pos x hx) inv symC hw
    (μ := μ) (rule := rule M) (rule_measurable M) (B := fun n => ∑ k ∈ range n, (M.limit k : ℝ)) (fun n c x ξ => used_limit n c x ξ)
    (st := stopSet M) (stopSet_measurable M) (T := outcome M) (outcome_measurable M) (X := fun c ω => M.result H R c ω.1 ω.2)
    (result_measurable M H R) (fun n c x ξ h => outcome_eq h)
    (fun c => (stops c).mono fun ω h => eventually_atTop.mpr ⟨M.queries H R c ω.1 ω.2, fun n hn => ⟨_, hn, (stops_at h hn).1⟩⟩)
    hk finite_error error (N := n) fun c i => ?_
  · have : CostLaw.unit Hinv Sig w = drawCost Hinv Sig w := by
      rw [CostLaw.unit, drawCost, real_inner_comm]
    rwa [this] at main
  · refine le_trans (integral_mono_of_nonneg (.of_forall fun ω => CostSequential.used_nonneg (fun q => Nat.cast_nonneg _) _ _ _)
      (finite_use c) ((stops c).mono fun ω h => used_le h i)) (use c)

end RTS.Paper.Thermostat
