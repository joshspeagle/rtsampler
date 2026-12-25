import RTS.Paper.RayTracer.Lemmas
import RTS.Cost.CostLaw.EffectiveSampleCost
import RTS.Langevin.CoordinateTimes.LimitChainAutocorrelationTime

/-!
# Minimax oracle lower bound (`thm:floor`, Theorem 7)

The paper (writing `x_⋆` for the unknown target center, called `m` in the Lean definitions below):

> Suppose that the target is `N(x_⋆, I)` and that everything about it is known except for the center `x_⋆ ∈ ℝ^D`. A method can query the score
> at any point `x` and for any batch size `B` up to some limit, and it receives `x_⋆ - x + σ₁ B^{-1/2} ζ` with a fresh `ζ ~ N(0, I)`. It may
> choose the next point and the next batch size based on all earlier oracle replies and on additional random numbers, and it may decide in the same
> way when to stop, as long as it stops after finitely many batches. Its start does not depend on `x_⋆`.
>
> **Theorem 7 (Minimax oracle lower bound).**
> (i) If a method uses on average at most `n` observations and estimates `(x_⋆)₁` with mean squared error at most `1/k`, for every `x_⋆ ∈ ℝ^D`, then
> `n ≥ k σ₁²`.
> (ii) Let the ray tracer run without refreshes from a sample of the target and a uniform direction, at a fixed `γ_n > 0`, with batches of `B`
> observations and step `h = 2 γ_n B/σ₁²`. There is `h₁ > 0`, which depends only on `γ_n`, such that for every `h ≤ h₁` and `ε > 0`, all sufficiently
> large `D`, and all sufficiently many steps the average `x̄₁` of the first coordinate satisfies
> `E x̄₁ = (x_⋆)₁` and `n Var(x̄₁) ≤ (1 + ε) σ₁²`,
> where `n` is the number of observations that the run has used.

**Where to look.** `Method` says what a method is, `Method.answers` are the noisy scores that it receives, `Method.batches` is the number of
batches after which it stops, `Method.data` is the number of data that it uses, `Method.result` is its estimate, `centered m` is the function
`L` of the target `N(m, I)`, and `floor` is the theorem.

**Notation.** `w` stands for the start of a method and all of its additional random numbers. Its distribution `μ` is the same for every center
`m`. The earlier answers are a sequence `a`, with `a j` for the answer to the request `j` and with zeros in the places that are not filled yet.
`runLaw μ (stdGaussian E)` is the distribution of `ω = (w, ζ)`, where `w` has the distribution `μ` and `ζ 0, ζ 1, …` are independent draws from
`N(0, I)`. The coordinate is `⟪e, m⟫` with any vector `e` of length one. `∫⁻` is the expectation in the form that has the value `∞` if the
expectation is infinite.

**Differences from the paper.**
* The coordinate can be taken along any direction `e`, and `k` can be any positive number.
* In (ii) the average is taken over the states `x_0, …, x_{N-1}`, and the run is charged with `n = N B` data.
* In (ii) the bounds for `D` and for the number of steps do not depend on the center, on the direction, on `B` or on `σ₁`.

`floor_example` shows that the conditions of the part (i) can hold.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.Paper.RayTracer

set_option linter.unusedSectionVars false

/-! ### Definitions for the statement -/

section Definitions

/-- **A method** that estimates a coordinate of the center from noisy scores. All of its decisions after `k` answers are functions of `q = (w, a)`,
where `w` is its start together with all additional random numbers, and `a` holds the first `k` answers. -/
structure Method (W E : Type*) [MeasurableSpace W] [MeasurableSpace E] where
  /-- The point at which the method requests the next score. -/
  point : ℕ → W × (ℕ → E) → E
  /-- The size of the next batch. -/
  batch : ℕ → W × (ℕ → E) → ℕ
  /-- The method stops after `k` answers if `q ∈ stop k`. -/
  stop : ℕ → Set (W × (ℕ → E))
  /-- Its estimate, if it stops after `k` answers. -/
  estimate : ℕ → W × (ℕ → E) → ℝ
  /-- The limit for the batch sizes. -/
  limit : ℕ
  batch_pos : ∀ k q, 1 ≤ batch k q
  batch_le : ∀ k q, batch k q ≤ limit
  point_measurable : ∀ k, Measurable (point k)
  batch_measurable : ∀ k, Measurable (batch k)
  stop_measurable : ∀ k, MeasurableSet (stop k)
  estimate_measurable : ∀ k, Measurable (estimate k)

variable {W E : Type*} [MeasurableSpace W] [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The first `k` answers**, `m - x + σ₁ B^{-1/2} ζ` with a new `ζ` for the point `x` and the batch size `B` that the method has chosen. -/
noncomputable def Method.answers (A : Method W E) (σ₁ : ℝ) (m : E) (w : W) (ζ : ℕ → E) : ℕ → (ℕ → E)
  | 0 => fun _ => 0
  | k + 1 => Function.update (A.answers σ₁ m w ζ k) k
      (m - A.point k (w, A.answers σ₁ m w ζ k) + (σ₁ / √(A.batch k (w, A.answers σ₁ m w ζ k))) • ζ k)

/-- **The method stops** for the random numbers `ω = (w, ζ)` after finitely many batches. -/
def Method.Stops (A : Method W E) (σ₁ : ℝ) (m : E) (ω : W × (ℕ → E)) : Prop := ∃ k, (ω.1, A.answers σ₁ m ω.1 ω.2 k) ∈ A.stop k

/-- The number of batches after which the method stops. -/
noncomputable def Method.batches (A : Method W E) (σ₁ : ℝ) (m : E) (ω : W × (ℕ → E)) : ℕ :=
  sInf {k | (ω.1, A.answers σ₁ m ω.1 ω.2 k) ∈ A.stop k}

/-- **The number of data** that the method uses. -/
noncomputable def Method.data (A : Method W E) (σ₁ : ℝ) (m : E) (ω : W × (ℕ → E)) : ℕ :=
  ∑ k ∈ Finset.range (A.batches σ₁ m ω), A.batch k (ω.1, A.answers σ₁ m ω.1 ω.2 k)

/-- **The estimate** of the method. -/
noncomputable def Method.result (A : Method W E) (σ₁ : ℝ) (m : E) (ω : W × (ℕ → E)) : ℝ :=
  A.estimate (A.batches σ₁ m ω) (ω.1, A.answers σ₁ m ω.1 ω.2 (A.batches σ₁ m ω))

/-- The function `L` of the target `N(m, I)`. -/
noncomputable def centered (m x : E) : ℝ := ‖x - m‖ ^ 2 / 2

end Definitions

/-! ### Remarks on the target -/

section Remarks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The score of `N(m, I)` is `m - x`. -/
theorem score_centered [CompleteSpace E] (m : E) : score (centered m) = fun x => m - x := by
  funext x
  have h : HasFDerivAt (centered m) (InnerProductSpace.toDual ℝ E (x - m)) x := by
    have a := ((hasStrictFDerivAt_norm_sq (x - m)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const m)).const_mul (1 / 2 : ℝ)
    refine (a.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_fderiv ?_
    · change ‖y - m‖ ^ 2 / 2 = 1 / 2 * ‖y - m‖ ^ 2; ring
    · ext w; simp
  rw [score, (hasGradientAt_iff_hasFDerivAt.mpr h).gradient, neg_sub]

/-- The target with the function `centered m` is the distribution of `m + y` with `y ~ N(0, I)`. -/
theorem target_centered [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : E) :
    target (centered m) = (stdGaussian E).map fun y => m + y := by
  have mm : Measurable fun y : E => m + y := by fun_prop
  have z : ∫ x : E, exp (-centered m x) = ∫ x : E, exp (-(‖x‖ ^ 2 / 2)) := by
    have := integral_add_left_eq_self (μ := (volume : Measure E)) (fun x : E => exp (-centered m x)) m
    rw [← this]
    simp only [centered, add_sub_cancel_left]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf mm, ← target_normal, target, target, lintegral_tilted, lintegral_tilted,
    ← lintegral_add_left_eq_self (μ := (volume : Measure E))
      (fun x => ENNReal.ofReal (exp (-centered m x) / ∫ x, exp (-centered m x)) * f x) m, z]
  simp only [centered, add_sub_cancel_left]

end Remarks

/-! ### From the archive to these definitions: methods

In the archive a method asks forever. After its end it asks for empty batches, which cost nothing and have the answer zero. -/

section Methods

open CostSequential (draws run used measurable_run measurable_used used_nonneg run_succ)
open CostOracle (Informed)
open CostGaussian (lik lik_shift lik_sq lik_one bayes_gaussian)

/-- The index of the first of the sets `S 0, S 1, …` that contains a point is a measurable function. -/
theorem first_meas {Ω : Type*} [MeasurableSpace Ω] {S : ℕ → Set Ω} (hS : ∀ k, MeasurableSet (S k)) :
    Measurable fun ω => sInf {k | ω ∈ S k} := by
  refine measurable_of_Iic fun n => ?_
  have e : (fun ω => sInf {k | ω ∈ S k}) ⁻¹' Set.Iic n = (⋃ k ∈ Set.Iic n, S k) ∪ (⋃ k, S k)ᶜ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff, exists_prop, not_exists]
    constructor
    · intro h
      by_cases ne : {k | ω ∈ S k}.Nonempty
      · exact Or.inl ⟨_, h, Nat.sInf_mem ne⟩
      · exact Or.inr fun k hk => ne ⟨k, hk⟩
    · rintro (⟨k, hk, m⟩ | no)
      · exact (Nat.sInf_le m).trans hk
      · have : {k | ω ∈ S k} = ∅ := Set.eq_empty_iff_forall_notMem.mpr no
        rw [this, Nat.sInf_empty]; exact n.zero_le
  rw [e]
  exact (MeasurableSet.biUnion (Set.to_countable _) fun k _ => hS k).union (MeasurableSet.iUnion hS).compl

/-- A function with a measurable index. -/
theorem index_meas {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {τ : Ω → ℕ} (hτ : Measurable τ) {f : ℕ → Ω → β}
    (hf : ∀ k, Measurable (f k)) : Measurable fun ω => f (τ ω) ω := by
  have h : Measurable fun p : Ω × ℕ => f p.2 p.1 := measurable_from_prod_countable_left fun k => hf k
  exact h.comp (measurable_id.prodMk hτ)

variable {W E : Type*} [MeasurableSpace W] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The first `j` answers of a sequence. -/
def cut (j : ℕ) (a : ℕ → E) : ℕ → E := fun i => if i < j then a i else 0

theorem cut_meas (j : ℕ) : Measurable (cut j : (ℕ → E) → ℕ → E) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold cut
  split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

section Runs

variable (A : Method W E) (σ₁ : ℝ) (m : E) (w : W) (ζ : ℕ → E)

theorem answers_zero {k i : ℕ} (h : k ≤ i) : A.answers σ₁ m w ζ k i = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Method.answers, Function.update_of_ne (by omega), ih (by omega)]

theorem answers_keep {j k i : ℕ} (hjk : j ≤ k) (hi : i < j) : A.answers σ₁ m w ζ k i = A.answers σ₁ m w ζ j i := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [Method.answers, Function.update_of_ne (by omega), ih]

theorem cut_answers (j k : ℕ) : cut j (A.answers σ₁ m w ζ k) = A.answers σ₁ m w ζ (min j k) := by
  funext i
  unfold cut
  split_ifs with h
  · rcases le_total j k with l | l
    · rw [min_eq_left l, answers_keep A σ₁ m w ζ l h]
    · rw [min_eq_right l]
  · exact (answers_zero A σ₁ m w ζ ((min_le_left _ _).trans (not_lt.mp h))).symm

/-- The method has stopped after at most `n` answers. -/
def Method.ended (n : ℕ) : Set (W × (ℕ → E)) := {q | ∃ j ≤ n, (q.1, cut j q.2) ∈ A.stop j}

theorem Method.ended_meas (n : ℕ) : MeasurableSet (A.ended n) := by
  have : A.ended n = ⋃ j ∈ Set.Iic n, (fun q : W × (ℕ → E) => (q.1, cut j q.2)) ⁻¹' A.stop j := by
    ext q; simp [Method.ended]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun j _ =>
    (measurable_fst.prodMk ((cut_meas j).comp measurable_snd)) (A.stop_measurable j)

open Classical in
/-- The questions in the archive. -/
noncomputable def Method.rule (k : ℕ) (q : W × (ℕ → E)) : E × ℕ := if q ∈ A.ended k then (0, 0) else (A.point k q, A.batch k q)

theorem Method.rule_meas (k : ℕ) : Measurable (A.rule k) := by
  classical
  exact Measurable.ite (A.ended_meas k) measurable_const ((A.point_measurable k).prodMk (A.batch_measurable k))

/-- The answer of the paper to a question of the archive. -/
noncomputable def reply (σ₁ : ℝ) (m : E) (q : E × ℕ) (z : E) : E := if q.2 = 0 then 0 else m - q.1 + (σ₁ / √q.2) • z

/-- Before the end the run in the archive has the answers of the method. -/
theorem run_before {n : ℕ} (h : ∀ j < n, (w, A.answers σ₁ m w ζ j) ∉ A.stop j) :
    run A.rule (reply σ₁ m) 0 w ζ n = A.answers σ₁ m w ζ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have no : (w, A.answers σ₁ m w ζ n) ∉ A.ended n := by
      rintro ⟨j, hj, hs⟩
      rw [cut_answers, min_eq_left hj] at hs
      exact h j (Nat.lt_succ_of_le hj) hs
    have b : A.batch n (w, A.answers σ₁ m w ζ n) ≠ 0 := Nat.one_le_iff_ne_zero.mp (A.batch_pos _ _)
    rw [run_succ, ih fun j hj => h j (hj.trans n.lt_succ_self), Method.answers, Method.rule, ite_eq_right no]
    simp only [reply, ite_eq_right b]

/-- After the end nothing changes. -/
theorem run_after {τ : ℕ} (hτ : (w, A.answers σ₁ m w ζ τ) ∈ A.stop τ) (h : ∀ j < τ, (w, A.answers σ₁ m w ζ j) ∉ A.stop j) {n : ℕ}
    (hn : τ ≤ n) : run A.rule (reply σ₁ m) 0 w ζ n = A.answers σ₁ m w ζ τ := by
  induction n, hn using Nat.le_induction with
  | base => exact run_before A σ₁ m w ζ h
  | succ n hn ih =>
    have yes : (w, A.answers σ₁ m w ζ τ) ∈ A.ended n := ⟨τ, hn, by rw [cut_answers, min_self]; exact hτ⟩
    rw [run_succ, ih, Method.rule, ite_eq_left yes]
    simp only [reply, ite_true]
    exact Function.update_eq_self_iff.mpr (answers_zero A σ₁ m w ζ hn).symm

theorem mem_stop (h : A.Stops σ₁ m (w, ζ)) : (w, A.answers σ₁ m w ζ (A.batches σ₁ m (w, ζ))) ∈ A.stop (A.batches σ₁ m (w, ζ)) :=
  Nat.sInf_mem (s := {k | (w, A.answers σ₁ m w ζ k) ∈ A.stop k}) h

theorem notMem_stop {j : ℕ} (h : j < A.batches σ₁ m (w, ζ)) : (w, A.answers σ₁ m w ζ j) ∉ A.stop j :=
  Nat.notMem_of_lt_sInf (s := {k | (w, A.answers σ₁ m w ζ k) ∈ A.stop k}) h

/-- The run in the archive ends. -/
theorem ends (h : A.Stops σ₁ m (w, ζ)) {n : ℕ} (hn : A.batches σ₁ m (w, ζ) ≤ n) :
    (w, run A.rule (reply σ₁ m) 0 w ζ n) ∈ A.ended n := by
  rw [run_after A σ₁ m w ζ (mem_stop A σ₁ m w ζ h) (fun j => notMem_stop A σ₁ m w ζ) hn]
  exact ⟨_, hn, by rw [cut_answers, min_self]; exact mem_stop A σ₁ m w ζ h⟩

/-- The estimate as a function of the start and of the answers in the archive. -/
noncomputable def Method.final (q : W × (ℕ → E)) : ℝ :=
  A.estimate (sInf {j | (q.1, cut j q.2) ∈ A.stop j}) (q.1, cut (sInf {j | (q.1, cut j q.2) ∈ A.stop j}) q.2)

theorem Method.final_meas : Measurable A.final := by
  have mc : ∀ j, Measurable fun q : W × (ℕ → E) => (q.1, cut j q.2) := fun j => measurable_fst.prodMk ((cut_meas j).comp measurable_snd)
  exact index_meas (f := fun j q => A.estimate j (q.1, cut j q.2)) (first_meas fun j => mc j (A.stop_measurable j))
    fun j => (A.estimate_measurable j).comp (mc j)

theorem final_eq {n : ℕ} (h : (w, run A.rule (reply σ₁ m) 0 w ζ n) ∈ A.ended n) :
    A.final (w, run A.rule (reply σ₁ m) 0 w ζ n) = A.result σ₁ m (w, ζ) := by
  -- If no answer before `n` has stopped the method, it cannot have ended.
  have key : ¬ ∀ j ≤ n, (w, A.answers σ₁ m w ζ j) ∉ A.stop j := fun no => by
    rw [run_before A σ₁ m w ζ fun j hj => no j hj.le] at h
    obtain ⟨j, hj, hs⟩ := h
    rw [cut_answers, min_eq_left hj] at hs
    exact no j hj hs
  push Not at key
  obtain ⟨j, hj, hs⟩ := key
  have st : A.Stops σ₁ m (w, ζ) := ⟨j, hs⟩
  have hn : A.batches σ₁ m (w, ζ) ≤ n :=
    (Nat.sInf_le (s := {k | (w, A.answers σ₁ m w ζ k) ∈ A.stop k}) hs).trans hj
  rw [run_after A σ₁ m w ζ (mem_stop A σ₁ m w ζ st) (fun j => notMem_stop A σ₁ m w ζ) hn]
  have f : sInf {j | (w, cut j (A.answers σ₁ m w ζ (A.batches σ₁ m (w, ζ)))) ∈ A.stop j} = A.batches σ₁ m (w, ζ) := by
    have t : A.batches σ₁ m (w, ζ) ∈ {j | (w, cut j (A.answers σ₁ m w ζ (A.batches σ₁ m (w, ζ)))) ∈ A.stop j} := by
      rw [Set.mem_ofPred_eq, cut_answers, min_self]; exact mem_stop A σ₁ m w ζ st
    refine le_antisymm (Nat.sInf_le t) (le_csInf ⟨_, t⟩ fun i hi => ?_)
    by_contra lt
    have hi : (w, cut i (A.answers σ₁ m w ζ (A.batches σ₁ m (w, ζ)))) ∈ A.stop i := hi
    rw [cut_answers, min_eq_left (not_le.mp lt).le] at hi
    exact notMem_stop A σ₁ m w ζ (not_le.mp lt) hi
  rw [Method.final]
  simp only [f]
  rw [cut_answers, min_self]; rfl

/-- The number of data in the archive is at most the number of data of the method. -/
theorem used_le (h : A.Stops σ₁ m (w, ζ)) (n : ℕ) :
    used A.rule (reply σ₁ m) 0 (fun q : E × ℕ => (q.2 : ℝ)) n w ζ ≤ A.data σ₁ m (w, ζ) := by
  have t : ∀ k, ((A.rule k (w, run A.rule (reply σ₁ m) 0 w ζ k)).2 : ℝ) =
      if k < A.batches σ₁ m (w, ζ) then (A.batch k (w, A.answers σ₁ m w ζ k) : ℝ) else 0 := fun k => by
    split_ifs with hk
    · have no : (w, A.answers σ₁ m w ζ k) ∉ A.ended k := by
        rintro ⟨j, hj, hs⟩
        rw [cut_answers, min_eq_left hj] at hs
        exact notMem_stop A σ₁ m w ζ (hj.trans_lt hk) hs
      rw [run_before A σ₁ m w ζ fun j hj => notMem_stop A σ₁ m w ζ (hj.trans hk), Method.rule, ite_eq_right no]
    · rw [Method.rule, ite_eq_left (ends A σ₁ m w ζ h (not_lt.mp hk))]; simp
  rw [used, Method.data]
  simp only [t]
  rw [← Finset.sum_filter]
  push_cast
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => Nat.cast_nonneg _
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2

theorem used_bound (n : ℕ) : used A.rule (reply σ₁ m) 0 (fun q : E × ℕ => (q.2 : ℝ)) n w ζ ≤ n * A.limit := by
  have t : ∀ k ∈ Finset.range n, ((A.rule k (w, run A.rule (reply σ₁ m) 0 w ζ k)).2 : ℝ) ≤ A.limit := fun k _ => by
    rw [Method.rule]
    split_ifs
    · simp
    · exact_mod_cast A.batch_le _ _
  have := Finset.sum_le_card_nsmul _ _ _ t
  rw [Finset.card_range, nsmul_eq_mul] at this
  exact this

end Runs

/-- The answers are measurable functions of the center, the start and the errors. -/
theorem answers_meas (A : Method W E) (σ₁ : ℝ) (k : ℕ) :
    Measurable fun q : E × (W × (ℕ → E)) => A.answers σ₁ q.1 q.2.1 q.2.2 k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases hj : j = k
    · subst hj
      simp only [Method.answers, Function.update_self]
      have p : Measurable fun q : E × (W × (ℕ → E)) => (q.2.1, A.answers σ₁ q.1 q.2.1 q.2.2 j) :=
        (measurable_fst.comp measurable_snd).prodMk ih
      have b : Measurable fun q : E × (W × (ℕ → E)) => σ₁ / √(A.batch j (q.2.1, A.answers σ₁ q.1 q.2.1 q.2.2 j) : ℝ) :=
        measurable_const.div ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp ((A.batch_measurable j).comp p)).sqrt
      have z : Measurable fun q : E × (W × (ℕ → E)) => q.2.2 j := (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
      exact (measurable_fst.sub ((A.point_measurable j).comp p)).add (b.smul z)
    · simp only [Method.answers, Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp ih

theorem result_meas (A : Method W E) (σ₁ : ℝ) : Measurable fun q : E × (W × (ℕ → E)) => A.result σ₁ q.1 q.2 := by
  have p : ∀ k, Measurable fun q : E × (W × (ℕ → E)) => (q.2.1, A.answers σ₁ q.1 q.2.1 q.2.2 k) := fun k =>
    (measurable_fst.comp measurable_snd).prodMk (answers_meas A σ₁ k)
  exact index_meas (f := fun k (q : E × (W × (ℕ → E))) => A.estimate k (q.2.1, A.answers σ₁ q.1 q.2.1 q.2.2 k))
    (first_meas (S := fun k => (fun q : E × (W × (ℕ → E)) => (q.2.1, A.answers σ₁ q.1 q.2.1 q.2.2 k)) ⁻¹' A.stop k)
      fun k => p k (A.stop_measurable k)) fun k => (A.estimate_measurable k).comp (p k)

/-- **The information in one answer** about the coordinate along `e` is `B/σ₁²`, at every point. -/
theorem informed_reply {σ₁ : ℝ} (hσ : 0 < σ₁) {e : E} (he : ‖e‖ = 1) :
    Informed (stdGaussian E) (reply σ₁) e (fun t _ q z => lik (t • (√(q.2 : ℝ) / σ₁) • e) z) (fun q : E × ℕ => (q.2 : ℝ)) (1 / σ₁ ^ 2) := by
  have mb : Measurable fun q : E × ℕ => (q.2 : ℝ) := (measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp measurable_snd
  have mq : Measurable fun p : (E × (E × ℕ)) × E => (p.1.2.2 : ℝ) := mb.comp (measurable_snd.comp measurable_fst)
  have mr : Measurable fun p : (E × (E × ℕ)) × E => reply σ₁ p.1.1 p.1.2 p.2 := by
    unfold reply
    have s : MeasurableSet {p : (E × (E × ℕ)) × E | p.1.2.2 = 0} :=
      (measurable_snd.comp (measurable_snd.comp measurable_fst)) (measurableSet_singleton 0)
    refine Measurable.ite s measurable_const ?_
    exact ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp (measurable_snd.comp measurable_fst))).add
      ((measurable_const.div mq.sqrt).smul measurable_snd)
  refine ⟨mr, fun t => ?_, fun _ _ _ _ => (exp_pos _).le, mb, fun q => Nat.cast_nonneg _, fun t θ q F hF => ?_, ?_⟩
  · have mu : Measurable fun p : (E × (E × ℕ)) × E => t • (√(p.1.2.2 : ℝ) / σ₁) • e :=
      ((mq.sqrt.div_const σ₁).smul_const e).const_smul t
    unfold CostGaussian.lik
    exact measurable_exp.comp ((measurable_snd.inner mu).sub ((mu.norm.pow_const 2).div_const 2))
  · by_cases h0 : q.2 = 0
    · simp only [reply, h0, ite_true, Nat.cast_zero, sqrt_zero, zero_div, zero_smul, smul_zero]
      rw [lintegral_const_mul _ (by unfold CostGaussian.lik; fun_prop), lik_one, lintegral_const, measure_univ]
    · have p0 : 0 < √(q.2 : ℝ) := sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero h0)
      have m : Measurable fun z => F (reply σ₁ θ q z) :=
        hF.comp (mr.comp ((measurable_const (a := (θ, q))).prodMk measurable_id))
      rw [← lik_shift (t • (√(q.2 : ℝ) / σ₁) • e) m]
      refine lintegral_congr fun z => ?_
      congr 1
      simp only [reply, ite_eq_right h0]
      have : (σ₁ / √(q.2 : ℝ)) • (z + t • (√(q.2 : ℝ) / σ₁) • e) = (σ₁ / √(q.2 : ℝ)) • z + t • e := by
        rw [smul_add, smul_smul, smul_smul]
        congr 2; field_simp
      rw [this]; abel
  · refine ⟨fun t => t ^ 2 * (1 / σ₁ ^ 2), ?_, .of_forall fun t => ⟨by positivity, fun _ q => ?_⟩⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : t ≠ 0 := ht
      field_simp
    · rw [lik_sq, norm_smul, norm_smul, he, mul_one, mul_pow, norm_eq_abs, sq_abs, norm_eq_abs, sq_abs, div_pow,
        sq_sqrt (Nat.cast_nonneg _)]
      refine le_of_eq ?_
      congr 2; ring

/-- **From a normal prior to every center.** If an estimate of `⟪w, c⟫` has a mean squared error of at most `V` and uses at most `N` data on
average, for every center `c`, then `⟪w, δ⟫² ≤ V I N` for an oracle with the information `I` per datum in the direction `δ`. This is the
argument of `RTS.CostLaw.needed` for a general oracle. -/
theorem every_center {Z Q R : Type*} [MeasurableSpace Z] [MeasurableSpace Q] [MeasurableSpace R] {ν : Measure Z} [IsProbabilityMeasure ν]
    {G : E → Q → Z → R} {δ : E} {Λ : ℝ → E → Q → Z → ℝ} {b : Q → ℝ} {I : ℝ} (H : Informed ν G δ Λ b I) (I0 : 0 ≤ I) (w : E)
    {μ : Measure W} [IsProbabilityMeasure μ] {rule : ℕ → W × (ℕ → R) → Q} (mr : ∀ k, Measurable (rule k)) (a₀ : R) {B : ℕ → ℝ}
    (hB : ∀ n c x ζ, used rule (G c) a₀ b n x ζ ≤ B n) {st : ℕ → Set (W × (ℕ → R))} (mst : ∀ n, MeasurableSet (st n))
    {T : ℕ → W × (ℕ → R) → ℝ} (mT : ∀ n, Measurable (T n)) {X : E → W × (ℕ → Z) → ℝ}
    (mX : Measurable fun q : E × (W × (ℕ → Z)) => X q.1 q.2)
    (hX : ∀ n c x ζ, (x, run rule (G c) a₀ x ζ n) ∈ st n → T n (x, run rule (G c) a₀ x ζ n) = X c (x, ζ))
    (stop : ∀ c, ∀ᵐ ω : W × (ℕ → Z) ∂μ.prod (draws ν), ∀ᶠ n in atTop, (ω.1, run rule (G c) a₀ ω.1 ω.2 n) ∈ st n)
    {V N : ℝ} (h2 : ∀ c, MemLp (fun ω => X c ω - ⟪w, c⟫) 2 (μ.prod (draws ν)))
    (hV : ∀ c, ∫ ω, (X c ω - ⟪w, c⟫) ^ 2 ∂μ.prod (draws ν) ≤ V)
    (hN : ∀ c n, ∫ ω : W × (ℕ → Z), used rule (G c) a₀ b n ω.1 ω.2 ∂μ.prod (draws ν) ≤ N) : ⟪w, δ⟫ ^ 2 ≤ V * (I * N) := by
  obtain ⟨D, hD⟩ : ∃ D, D = draws ν := ⟨_, rfl⟩
  have pD : IsProbabilityMeasure D := by rw [hD]; infer_instance
  have V0 : 0 ≤ V := (integral_nonneg fun ω => sq_nonneg _).trans (hV 0)
  have N0 : 0 ≤ N := by have := hN 0 0; simpa [used] using this
  -- the center `s θ` with a standard normal `θ`
  have key : ∀ s : ℝ, 0 < s → ⟪w, δ⟫ ^ 2 ≤ V * (‖δ‖ ^ 2 / s ^ 2 + I * N) := fun s s0 => by
    have as := measurePreserving_prodAssoc (stdGaussian E) μ D
    have mc : Measurable fun q : E × (W × (ℕ → Z)) => (s • q.1, q.2) := by fun_prop
    have mg : Measurable fun q : E × (W × (ℕ → Z)) => X (s • q.1) q.2 - ⟪w, s • q.1⟫ := (mX.comp mc).sub (by fun_prop)
    have il : Integrable (fun q : E × (W × (ℕ → Z)) => (X (s • q.1) q.2 - ⟪w, s • q.1⟫) ^ 2) ((stdGaussian E).prod (μ.prod D)) := by
      rw [integrable_prod_iff (mg.pow_const 2).aestronglyMeasurable]
      refine ⟨.of_forall fun θ => by rw [hD]; exact (h2 (s • θ)).integrable_sq, ?_⟩
      refine Integrable.mono' (integrable_const V) ?_ (.of_forall fun θ => ?_)
      · exact ((mg.pow_const 2).norm.aestronglyMeasurable).integral_prod_right'
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        simp only [Real.norm_of_nonneg (sq_nonneg _)]
        rw [hD]; exact hV _
    have l2 : MemLp (fun q : E × (W × (ℕ → Z)) => X (s • q.1) q.2 - ⟪w, s • q.1⟫) 2 ((stdGaussian E).prod (μ.prod D)) :=
      (memLp_two_iff_integrable_sq mg.aestronglyMeasurable).mpr il
    have mu : ∀ n, Measurable fun q : E × (W × (ℕ → Z)) => used rule (G (s • q.1)) a₀ b n q.2.1 q.2.2 := fun n =>
      measurable_used (V := E) (G := G) H.mG H.mb mr (by fun_prop) (by fun_prop) n fun j _ => by fun_prop
    have h := bayes_gaussian H 0 s0 (μ := μ) mr a₀ hB w mst mT (S := fun ω => X (s • ω.1.1) (ω.1.2, ω.2))
      (fun n ω hn => by simp only [zero_add] at hn ⊢; exact hX n _ _ _ hn) ?_ ?_ (N := N) fun n => ?_
    · simp only [zero_add, ← hD] at h
      have e : ∫ ω : (E × W) × (ℕ → Z), (X (s • ω.1.1) (ω.1.2, ω.2) - ⟪w, s • ω.1.1⟫) ^ 2 ∂((stdGaussian E).prod μ).prod D ≤ V := by
        have := as.integral_comp' (g := fun q : E × (W × (ℕ → Z)) => (X (s • q.1) q.2 - ⟪w, s • q.1⟫) ^ 2)
        refine le_of_eq_of_le this ?_
        rw [integral_prod _ il]
        calc _ ≤ ∫ _θ : E, V ∂stdGaussian E := integral_mono il.integral_prod_left (integrable_const V) fun θ => by
              dsimp only; rw [hD]; exact hV _
          _ = V := by simp
      exact h.trans (mul_le_mul_of_nonneg_right e (by positivity))
    · simp only [zero_add, ← hD]
      have hs : ∀ᵐ q : E × (W × (ℕ → Z)) ∂(stdGaussian E).prod (μ.prod D),
          ∀ᶠ n in atTop, (q.2.1, run rule (G (s • q.1)) a₀ q.2.1 q.2.2 n) ∈ st n := by
        refine (Measure.ae_prod_iff_ae_ae ?_).mpr (.of_forall fun θ => by rw [hD]; exact stop (s • θ))
        have mf : ∀ n, Measurable fun q : E × (W × (ℕ → Z)) => (q.2.1, run rule (G (s • q.1)) a₀ q.2.1 q.2.2 n) := fun n =>
          measurable_snd.fst.prodMk (measurable_run (V := E) (G := G) H.mG mr (by fun_prop) (by fun_prop) n fun j _ => by fun_prop)
        have es : {q : E × (W × (ℕ → Z)) | ∀ᶠ n in atTop, (q.2.1, run rule (G (s • q.1)) a₀ q.2.1 q.2.2 n) ∈ st n} =
            ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), (fun q : E × (W × (ℕ → Z)) => (q.2.1, run rule (G (s • q.1)) a₀ q.2.1 q.2.2 n)) ⁻¹' st n := by
          ext q; simp [eventually_atTop]
        rw [es]
        exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => mf n (mst n)
      exact as.quasiMeasurePreserving.ae hs
    · simp only [zero_add, ← hD]
      exact l2.comp_measurePreserving as
    · simp only [zero_add, ← hD]
      have iu : Integrable (fun q : E × (W × (ℕ → Z)) => used rule (G (s • q.1)) a₀ b n q.2.1 q.2.2) ((stdGaussian E).prod (μ.prod D)) := by
        refine Integrable.mono' (integrable_const (B n)) (mu n).aestronglyMeasurable (.of_forall fun q => ?_)
        rw [Real.norm_of_nonneg (used_nonneg H.b0 _ _ _)]
        exact hB _ _ _ _
      have := as.integral_comp' (g := fun q : E × (W × (ℕ → Z)) => used rule (G (s • q.1)) a₀ b n q.2.1 q.2.2)
      refine le_of_eq_of_le this ?_
      rw [integral_prod _ iu]
      calc _ ≤ ∫ _θ : E, N ∂stdGaussian E := integral_mono iu.integral_prod_left (integrable_const N) fun θ => by
            dsimp only; rw [hD]; exact hN _ n
        _ = N := by simp
  -- a flat prior
  have lim : Tendsto (fun s : ℝ => V * (‖δ‖ ^ 2 / s ^ 2 + I * N)) atTop (𝓝 (V * (0 + I * N))) :=
    ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).add_const _).const_mul _
  have h := ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun s hs => key s hs)
  rwa [zero_add] at h

/-- **The part (i).** -/
theorem lower_bound (A : Method W E) (μ : Measure W) [IsProbabilityMeasure μ] {σ₁ k n : ℝ} {e : E} (hσ : 0 < σ₁) (hk : 0 < k)
    (he : ‖e‖ = 1) (stops : ∀ m, ∀ᵐ ω ∂runLaw μ (stdGaussian E), A.Stops σ₁ m ω)
    (data : ∀ m, ∫⁻ ω, (A.data σ₁ m ω : ℝ≥0∞) ∂runLaw μ (stdGaussian E) ≤ ENNReal.ofReal n)
    (error : ∀ m, ∫⁻ ω, ENNReal.ofReal ((A.result σ₁ m ω - ⟪e, m⟫) ^ 2) ∂runLaw μ (stdGaussian E) ≤ ENNReal.ofReal (1 / k)) :
    k * σ₁ ^ 2 ≤ n := by
  have H := informed_reply hσ he
  have mR : ∀ m, Measurable fun ω => A.result σ₁ m ω - ⟪e, m⟫ := fun m =>
    ((result_meas A σ₁).comp (measurable_const.prodMk measurable_id)).sub_const _
  have L2 : ∀ m, MemLp (fun ω => A.result σ₁ m ω - ⟪e, m⟫) 2 (μ.prod (draws (stdGaussian E))) := fun m => by
    refine (memLp_two_iff_integrable_sq (mR m).aestronglyMeasurable).mpr ⟨((mR m).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
    exact (error m).trans_lt ENNReal.ofReal_lt_top
  have key := every_center H (by positivity) e (μ := μ) A.rule_meas 0 (B := fun n => n * A.limit)
    (fun n c x ζ => used_bound A σ₁ c x ζ n) A.ended_meas (T := fun _ => A.final) (fun _ => A.final_meas) (X := A.result σ₁)
    (result_meas A σ₁) (fun n c x ζ => final_eq A σ₁ c x ζ)
    (fun c => (stops c).mono fun ω h => eventually_atTop.mpr ⟨_, fun n hn => ends A σ₁ c ω.1 ω.2 h hn⟩) (V := 1 / k) (N := max n 0) L2
    (fun m => by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) ((mR m).pow_const 2).aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (error m))
    fun m j => by
      have mu : Measurable fun ω : W × (ℕ → E) => used A.rule (reply σ₁ m) 0 (fun q : E × ℕ => (q.2 : ℝ)) j ω.1 ω.2 :=
        measurable_used (V := E) (G := reply σ₁) H.mG H.mb A.rule_meas (measurable_const (a := m)) measurable_fst j
          fun i _ => (measurable_pi_apply i).comp measurable_snd
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => used_nonneg H.b0 _ _ _) mu.aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ((lintegral_mono_ae ((stops m).mono fun ω h => ?_)).trans
        ((data m).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (used_le A σ₁ m ω.1 ω.2 h j)
  rw [real_inner_self_eq_norm_sq, he] at key
  have a : k * σ₁ ^ 2 ≤ max n 0 := by
    have : (1 : ℝ) ≤ max n 0 / (k * σ₁ ^ 2) := by
      calc (1 : ℝ) = (1 ^ 2) ^ 2 := by norm_num
        _ ≤ 1 / k * (1 / σ₁ ^ 2 * max n 0) := key
        _ = _ := by field_simp
    rwa [le_div_iff₀ (by positivity), one_mul] at this
  rcases le_total n 0 with h | h
  · rw [max_eq_right h] at a
    exact absurd a (not_le.mpr (by positivity))
  · rwa [max_eq_left h] at a

end Methods

/-! ### From the archive to these definitions: the ray tracer -/

section Tracer

open Sampler (Phase KK DKD)
open RevFCenter (pstep prun pstart)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A pass without a refresh for the target `N(m, I)` in the units of the archive. -/
theorem pass_centered (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (σ : ℝ) (m : E) (z : Phase E) (ω : E × E) :
    pass h 0 (noisy (fun y => m - y) σ) (ofUnit z) ω = ofUnit (pstep (√(dim E) * h) σ (dim E) m z ω.1) := by
  have e : step h (noisy (fun y => m - y) σ ω.1) (ofUnit z) = ofUnit (pstep (√(dim E) * h) σ (dim E) m z ω.1) := by
    have k := step_eq hD h0 (noisy (fun y => m - y) σ ω.1) z
      (fun (ζ : E) (y : E) => (dim E - 1)⁻¹ • (-(y - m) + σ • ζ)) ω.1 fun y => by rw [noisy, neg_sub]
    rw [k, mul_comm h]
    rfl
  change refresh 0 h (step h (noisy (fun y => m - y) σ ω.1) (ofUnit z)) ω.2 = _
  rw [e]
  exact refresh_zero h _ _ (speed_ofUnit _)

theorem path_centered (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (σ : ℝ) (m : E) (z : Phase E) (ω : ℕ → E × E) (k : ℕ) :
    path (pass h 0 (noisy (fun y => m - y) σ)) (ofUnit z) ω k = ofUnit (prun (√(dim E) * h) σ (dim E) m z ω k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [path, ih, pass_centered hD h0]; rfl

/-- **The part (ii).** -/
theorem attained {γn : ℝ} (hγ : 0 < γn) : ∃ h₁, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ ε : ℝ, 0 < ε → ∃ D₀ N₀ : ℕ,
    ∀ D, D₀ ≤ D → ∀ N, N₀ ≤ N → ∀ m e : EuclideanSpace ℝ (Fin D), ‖e‖ = 1 → ∀ (B : ℕ) (σ₁ : ℝ), 0 < B → 0 < σ₁ →
      h = 2 * γn * B / σ₁ ^ 2 →
        let P := runLaw (equilibrium (centered m)) (normalDraws (EuclideanSpace ℝ (Fin D)))
        let mean := fun q : State (EuclideanSpace ℝ (Fin D)) × (ℕ → EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) =>
          (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ⟪e, (path (pass h 0 (noisy (score (centered m)) (σ₁ / √B))) q.1 q.2 i).1⟫
        ∫ q, mean q ∂P = ⟪e, m⟫ ∧ N * B * Var[mean; P] ≤ (1 + ε) * σ₁ ^ 2 := by
  obtain ⟨h₁, h1, H⟩ := RevFExact.attained hγ
  refine ⟨h₁, h1, fun h h0 hle ε hε => ?_⟩
  obtain ⟨D₀, N₀, K⟩ := H h h0 hle ε hε
  refine ⟨max D₀ 2, N₀, fun D hD N hN m e he B σ₁ hB hσ hh => ?_⟩
  have fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) = D := finrank_euclideanSpace_fin
  have hD2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) := by rw [fr]; exact (le_max_right _ _).trans hD
  have dD : dim (EuclideanSpace ℝ (Fin D)) = D := by rw [dim, fr]
  have nt : Nontrivial (EuclideanSpace ℝ (Fin D)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨k1, k2⟩ := K D ((le_max_left _ _).trans hD) N hN e m he B σ₁ (by exact_mod_cast hB) hσ hh
  intro P mean
  obtain ⟨P', hP'⟩ : ∃ P', P' = (pstart (EuclideanSpace ℝ (Fin D)) m).prod (Measure.infinitePi fun _ : ℕ =>
    normalDraws (EuclideanSpace ℝ (Fin D))) := ⟨_, rfl⟩
  have pS : IsProbabilityMeasure (pstart (EuclideanSpace ℝ (Fin D)) m) := by
    have : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin D))).map fun y => m + y) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    unfold RevFCenter.pstart; infer_instance
  have mT : Measurable (Prod.map (ofUnit (E := EuclideanSpace ℝ (Fin D))) (id : (ℕ → EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) → _)) :=
    ofUnit_meas.prodMap measurable_id
  have eP : P = P'.map (Prod.map ofUnit id) := by
    have : equilibrium (centered m) = (pstart (EuclideanSpace ℝ (Fin D)) m).map ofUnit := by
      rw [equilibrium, uniformVelocity_eq, target_centered, prod_ofUnit]; rfl
    change runLaw _ _ = _
    rw [this, runLaw_map ofUnit_meas, hP']; rfl
  have mm : Measurable mean := by
    refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
    have s : Measurable (score (centered m)) := by rw [score_centered]; fun_prop
    exact (path_meas (pass_meas h 0 (noisy_meas s _)) i).fst.const_inner
  have em : ∀ p, mean (Prod.map ofUnit id p) =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ⟪e, (prun (√(D : ℝ) * h) (σ₁ / √B) D m p.1 p.2 i).1⟫ := fun p => by
    simp only [mean, score_centered, Prod.map_fst, Prod.map_snd, id]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [path_centered hD2 h0, dD]; rfl
  have em' : mean ∘ Prod.map ofUnit id = fun p => (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ⟪e, (prun (√(D : ℝ) * h) (σ₁ / √B) D m p.1 p.2 i).1⟫ :=
    funext em
  rw [eP, integral_map mT.aemeasurable mm.aestronglyMeasurable, variance_map mm.aemeasurable mT.aemeasurable, em']
  simp only [em]
  rw [hP']
  refine ⟨k1, ?_⟩
  exact (sub_le_iff_le_add.mp (abs_le.mp k2).2).trans (le_of_eq (by ring))

end Tracer

/-! ### The theorem -/

/-- **Theorem 7 (A lower bound for the cost).** -/
theorem floor :
    -- (i) A method that estimates a coordinate of `m` with a mean squared error of at most `1/k`, for every center `m`,
    (∀ {W E : Type*} [MeasurableSpace W] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
        [BorelSpace E] (A : Method W E) (μ : Measure W) [IsProbabilityMeasure μ] (σ₁ k n : ℝ) (e : E), 0 < σ₁ → 0 < k → ‖e‖ = 1 →
      (∀ m, ∀ᵐ ω ∂runLaw μ (stdGaussian E), A.Stops σ₁ m ω) →
      (∀ m, ∫⁻ ω, (A.data σ₁ m ω : ℝ≥0∞) ∂runLaw μ (stdGaussian E) ≤ ENNReal.ofReal n) →
      (∀ m, ∫⁻ ω, ENNReal.ofReal ((A.result σ₁ m ω - ⟪e, m⟫) ^ 2) ∂runLaw μ (stdGaussian E) ≤ ENNReal.ofReal (1 / k)) →
        -- uses at least `k σ₁²` data on average.
        k * σ₁ ^ 2 ≤ n) ∧
    -- (ii) The ray tracer without refreshes, from a draw of the target and a uniform direction,
    (∀ γn : ℝ, 0 < γn → ∃ h₁, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ ε : ℝ, 0 < ε → ∃ D₀ N₀ : ℕ,
      ∀ D, D₀ ≤ D → ∀ N, N₀ ≤ N → ∀ m e : EuclideanSpace ℝ (Fin D), ‖e‖ = 1 → ∀ (B : ℕ) (σ₁ : ℝ), 0 < B → 0 < σ₁ →
        h = 2 * γn * B / σ₁ ^ 2 →
          let P := runLaw (equilibrium (centered m)) (normalDraws (EuclideanSpace ℝ (Fin D)))
          let mean := fun q : State (EuclideanSpace ℝ (Fin D)) × (ℕ → EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) =>
            (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ⟪e, (path (pass h 0 (noisy (score (centered m)) (σ₁ / √B))) q.1 q.2 i).1⟫
          -- has the average `mean` over `N` steps with `N B` data.
          ∫ q, mean q ∂P = ⟪e, m⟫ ∧ N * B * Var[mean; P] ≤ (1 + ε) * σ₁ ^ 2) :=
  ⟨fun A μ _ _ _ _ _ hσ hk he stops data error => lower_bound A μ hσ hk he stops data error, fun _ hγ => attained hγ⟩

/-! ### The conditions of the part (i) can hold -/

section Example

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The method that asks once, at the point zero and with a batch of one datum, and returns the coordinate of the answer. -/
noncomputable def askOnce (e : E) : Method Unit E where
  point _ _ := 0
  batch _ _ := 1
  stop k := {_q | k = 1}
  estimate _ q := ⟪e, q.2 0⟫
  limit := 1
  batch_pos _ _ := le_rfl
  batch_le _ _ := le_rfl
  point_measurable _ := measurable_const
  batch_measurable _ := measurable_const
  stop_measurable _ := MeasurableSet.const _
  estimate_measurable _ := ((measurable_pi_apply 0).comp measurable_snd).const_inner

/-- **The conditions of the part (i) can hold, and the bound is attained.** The method `askOnce` uses one datum, and its mean squared error is `σ₁²`. With
`n = 1` and `k = 1/σ₁²` the bound `k σ₁² ≤ n` is an equality. -/
theorem floor_example {σ₁ : ℝ} {e : E} (he : ‖e‖ = 1) (m : E) :
    (∀ᵐ ω ∂runLaw (Measure.dirac ()) (stdGaussian E), (askOnce e).Stops σ₁ m ω) ∧
    ∫⁻ ω, ((askOnce e).data σ₁ m ω : ℝ≥0∞) ∂runLaw (Measure.dirac ()) (stdGaussian E) = 1 ∧
    ∫⁻ ω, ENNReal.ofReal (((askOnce e).result σ₁ m ω - ⟪e, m⟫) ^ 2) ∂runLaw (Measure.dirac ()) (stdGaussian E) = ENNReal.ofReal (σ₁ ^ 2) := by
  have pr : IsProbabilityMeasure (runLaw (Measure.dirac ()) (stdGaussian E)) := by unfold runLaw; infer_instance
  have b : ∀ ω, (askOnce e).batches σ₁ m ω = 1 := fun ω => by
    change sInf {k : ℕ | k = 1} = 1
    rw [Set.ofPred_eq_eq_singleton, csInf_singleton]
  refine ⟨.of_forall fun ω => ⟨1, rfl⟩, ?_, ?_⟩
  · have d : ∀ ω, (askOnce e).data σ₁ m ω = 1 := fun ω => by rw [Method.data, b, Finset.sum_range_one]; rfl
    simp only [d, Nat.cast_one, lintegral_const, measure_univ, mul_one]
  · have r : ∀ ω : Unit × (ℕ → E), (askOnce e).result σ₁ m ω - ⟪e, m⟫ = σ₁ * ⟪e, ω.2 0⟫ := fun ω => by
      have a : (askOnce e).answers σ₁ m ω.1 ω.2 1 0 = m - 0 + (σ₁ / √((1 : ℕ) : ℝ)) • ω.2 0 := Function.update_self _ _ _
      rw [Method.result, b]
      change ⟪e, (askOnce e).answers σ₁ m ω.1 ω.2 1 0⟫ - ⟪e, m⟫ = _
      rw [a, sub_zero, Nat.cast_one, sqrt_one, div_one, inner_add_right, real_inner_smul_right, add_sub_cancel_left]
    have m1 : Measurable fun x : E => ENNReal.ofReal ((σ₁ * ⟪e, x⟫) ^ 2) := by fun_prop
    have mz : Measurable fun ω : Unit × (ℕ → E) => ω.2 0 := (measurable_pi_apply 0).comp measurable_snd
    have l : (runLaw (Measure.dirac ()) (stdGaussian E)).map (fun ω => ω.2 0) = stdGaussian E := by
      have : (fun ω : Unit × (ℕ → E) => ω.2 0) = (fun ζ : ℕ → E => ζ 0) ∘ Prod.snd := rfl
      rw [runLaw, this, ← Measure.map_map (measurable_pi_apply 0) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
        Measure.infinitePi_map_eval]
    have i : Integrable (fun x : E => (σ₁ * ⟪e, x⟫) ^ 2) (stdGaussian E) :=
      (((IsGaussian.memLp_two_id (μ := stdGaussian E)).const_inner e).const_mul σ₁).integrable_sq
    have s := SphereMoments.gauss_sq e
    simp only [real_inner_comm] at s
    calc ∫⁻ ω, ENNReal.ofReal (((askOnce e).result σ₁ m ω - ⟪e, m⟫) ^ 2) ∂runLaw (Measure.dirac ()) (stdGaussian E)
        = ∫⁻ ω, ENNReal.ofReal ((σ₁ * ⟪e, ω.2 0⟫) ^ 2) ∂runLaw (Measure.dirac ()) (stdGaussian E) := by simp only [r]
      _ = ∫⁻ x, ENNReal.ofReal ((σ₁ * ⟪e, x⟫) ^ 2) ∂(runLaw (Measure.dirac ()) (stdGaussian E)).map (fun ω => ω.2 0) := (lintegral_map m1 mz).symm
      _ = ENNReal.ofReal (∫ x, (σ₁ * ⟪e, x⟫) ^ 2 ∂stdGaussian E) := by
          rw [l]; exact (ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => sq_nonneg _)).symm
      _ = ENNReal.ofReal (σ₁ ^ 2) := by
          simp only [mul_pow, integral_const_mul]
          rw [s, he, one_pow, mul_one]

end Example

end RTS.Paper.RayTracer
