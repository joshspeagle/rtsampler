import RTS.Paper.RayTracer.Floor
import RTS.Cost.Subsampling.NonGaussianNoiseBound

/-!
# The floor for other error distributions

Paper on constant-speed samplers, Online Appendix 2, Proposition "Floor for other error distributions" (`prop:f-laws`).

The target is `N(m, I)` with an unknown center `m`. A question at the point `x` with a batch of `b` data has the `b` answers `m - x + z_j`, or a function `Φ` of the question and
of these answers. The errors `z_j` are independent and have a positive density `ρ` with the information `I` for shifts along a direction `e`.

* `BatchMethod` says what a method is, `BatchMethod.answers` are its answers, `BatchMethod.data` is the number of data that it uses, and `BatchMethod.result` is its estimate.
* `lower_bound`: a method with a mean squared error of at most `1/k` for every center uses at least `k/I` data on average. A normal prior on the center with a growing
  variance leads from the bound for a random center to this bound (`RTS.Paper.RayTracer.every_center`).
* `floor_for_errors`: the proposition, with the inequality `1/I ≤ Var z₁`.
* `normal_errors`: the equality for normal errors.
* `ask_once`: a method that satisfies the conditions.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.FloorForErrors

open CostSequential (draws run used measurable_run measurable_used used_nonneg run_succ)
open CostOracle (Informed run_const)
open CostLocation (HasInfo ans)
open CostGaussian (phi lawOf_phi measurable_phi info_phi)
open Oracle (lawOf chi lintegral_lawOf)
open Paper.RayTracer (first_meas index_meas every_center runLaw)

set_option linter.unusedSectionVars false

/-! ### Methods that ask for batches -/

section Definitions

/-- **A method** that estimates a coordinate of the center. All of its decisions after `k` answers are functions of `q = (w, a)`, where `w` is its start together with all
additional random numbers, and `a` holds the first `k` answers. An answer is an element of `R`. -/
structure BatchMethod (W E R : Type*) [MeasurableSpace W] [MeasurableSpace E] [MeasurableSpace R] where
  /-- The point of the next question. -/
  point : ℕ → W × (ℕ → R) → E
  /-- The size of the next batch. -/
  batch : ℕ → W × (ℕ → R) → ℕ
  /-- The method stops after `k` answers if `q ∈ stop k`. -/
  stop : ℕ → Set (W × (ℕ → R))
  /-- Its estimate, if it stops after `k` answers. -/
  estimate : ℕ → W × (ℕ → R) → ℝ
  /-- The limit for the batch sizes. -/
  limit : ℕ
  batch_pos : ∀ k q, 1 ≤ batch k q
  batch_le : ∀ k q, batch k q ≤ limit
  point_measurable : ∀ k, Measurable (point k)
  batch_measurable : ∀ k, Measurable (batch k)
  stop_measurable : ∀ k, MeasurableSet (stop k)
  estimate_measurable : ∀ k, Measurable (estimate k)

variable {W E R : Type*} [MeasurableSpace W] [MeasurableSpace E] [MeasurableSpace R] [NormedAddCommGroup E]

/-- **The answer** to the question at the point `q.1` with a batch of `q.2` data, for the errors `z 0, z 1, …`. It is a function `Φ` of the question and of the answers
`m - x + z_j` for the single data `j < q.2`, with zeros in the other places. For `Φ = Prod.snd` the method sees all of these answers. -/
noncomputable def reply (Φ : (E × ℕ) × (ℕ → E) → R) (m : E) (q : E × ℕ) (z : ℕ → E) : R :=
  Φ (q, fun j => if j < q.2 then m - q.1 + z j else 0)

/-- The entry in the places of the answers that the method does not have yet. -/
def blank (Φ : (E × ℕ) × (ℕ → E) → R) : R := Φ ((0, 0), fun _ => 0)

variable (Φ : (E × ℕ) × (ℕ → E) → R) (A : BatchMethod W E R) (m : E)

/-- **The first `k` answers.** The error of the datum `j` in the batch `k` is `ζ k j`. -/
noncomputable def BatchMethod.answers (w : W) (ζ : ℕ → ℕ → E) : ℕ → (ℕ → R)
  | 0 => fun _ => blank Φ
  | k + 1 => Function.update (BatchMethod.answers w ζ k) k
      (reply Φ m (A.point k (w, BatchMethod.answers w ζ k), A.batch k (w, BatchMethod.answers w ζ k)) (ζ k))

/-- **The method stops** for the random numbers `ω = (w, ζ)` after finitely many batches. -/
def BatchMethod.Stops (ω : W × (ℕ → ℕ → E)) : Prop := ∃ k, (ω.1, A.answers Φ m ω.1 ω.2 k) ∈ A.stop k

/-- The number of batches after which the method stops. -/
noncomputable def BatchMethod.batches (ω : W × (ℕ → ℕ → E)) : ℕ := sInf {k | (ω.1, A.answers Φ m ω.1 ω.2 k) ∈ A.stop k}

/-- **The number of data** that the method uses. -/
noncomputable def BatchMethod.data (ω : W × (ℕ → ℕ → E)) : ℕ :=
  ∑ k ∈ Finset.range (A.batches Φ m ω), A.batch k (ω.1, A.answers Φ m ω.1 ω.2 k)

/-- **The estimate** of the method. -/
noncomputable def BatchMethod.result (ω : W × (ℕ → ℕ → E)) : ℝ :=
  A.estimate (A.batches Φ m ω) (ω.1, A.answers Φ m ω.1 ω.2 (A.batches Φ m ω))

end Definitions

/-! ### Methods in the form of the archive

In the archive a method asks forever. After its end it asks for empty batches, which cost nothing and leave its answers unchanged. The proofs follow
`RTS.Paper.RayTracer.Floor`. -/

section Runs

variable {W E R : Type*} [MeasurableSpace W] [MeasurableSpace E] [MeasurableSpace R] [NormedAddCommGroup E]

/-- The first `j` answers of a sequence. -/
def keep (r₀ : R) (j : ℕ) (a : ℕ → R) : ℕ → R := fun i => if i < j then a i else r₀

theorem keep_meas (r₀ : R) (j : ℕ) : Measurable (keep r₀ j) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold keep
  split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

variable (Φ : (E × ℕ) × (ℕ → E) → R) (A : BatchMethod W E R) (m : E) (w : W) (ζ : ℕ → ℕ → E)

theorem answers_blank {k i : ℕ} (h : k ≤ i) : A.answers Φ m w ζ k i = blank Φ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [BatchMethod.answers, Function.update_of_ne (by omega), ih (by omega)]

theorem answers_keep {j k i : ℕ} (hjk : j ≤ k) (hi : i < j) : A.answers Φ m w ζ k i = A.answers Φ m w ζ j i := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [BatchMethod.answers, Function.update_of_ne (by omega), ih]

theorem keep_answers (j k : ℕ) : keep (blank Φ) j (A.answers Φ m w ζ k) = A.answers Φ m w ζ (min j k) := by
  funext i
  unfold keep
  split_ifs with h
  · rcases le_total j k with l | l
    · rw [min_eq_left l, answers_keep Φ A m w ζ l h]
    · rw [min_eq_right l]
  · exact (answers_blank Φ A m w ζ ((min_le_left _ _).trans (not_lt.mp h))).symm

/-- The method has stopped after at most `n` answers. -/
def BatchMethod.ended (r₀ : R) (n : ℕ) : Set (W × (ℕ → R)) := {q | ∃ j ≤ n, (q.1, keep r₀ j q.2) ∈ A.stop j}

theorem BatchMethod.ended_meas (r₀ : R) (n : ℕ) : MeasurableSet (A.ended r₀ n) := by
  have : A.ended r₀ n = ⋃ j ∈ Set.Iic n, (fun q : W × (ℕ → R) => (q.1, keep r₀ j q.2)) ⁻¹' A.stop j := by
    ext q; simp [BatchMethod.ended]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun j _ =>
    (measurable_fst.prodMk ((keep_meas r₀ j).comp measurable_snd)) (A.stop_measurable j)

open Classical in
/-- The questions in the archive. -/
noncomputable def BatchMethod.rule (r₀ : R) (k : ℕ) (q : W × (ℕ → R)) : E × ℕ := if q ∈ A.ended r₀ k then (0, 0) else (A.point k q, A.batch k q)

theorem BatchMethod.rule_meas (r₀ : R) (k : ℕ) : Measurable (A.rule r₀ k) := by
  classical
  exact Measurable.ite (A.ended_meas r₀ k) measurable_const ((A.point_measurable k).prodMk (A.batch_measurable k))

theorem reply_empty (z : ℕ → E) : reply Φ m (0, 0) z = blank Φ := by simp [reply, blank]

/-- Before the end the run in the archive has the answers of the method. -/
theorem run_before {n : ℕ} (h : ∀ j < n, (w, A.answers Φ m w ζ j) ∉ A.stop j) :
    run (A.rule (blank Φ)) (reply Φ m) (blank Φ) w ζ n = A.answers Φ m w ζ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have no : (w, A.answers Φ m w ζ n) ∉ A.ended (blank Φ) n := by
      rintro ⟨j, hj, hs⟩
      rw [keep_answers, min_eq_left hj] at hs
      exact h j (Nat.lt_succ_of_le hj) hs
    rw [run_succ, ih fun j hj => h j (hj.trans n.lt_succ_self), BatchMethod.answers, BatchMethod.rule, ite_eq_right no]

/-- After the end nothing changes. -/
theorem run_after {τ : ℕ} (hτ : (w, A.answers Φ m w ζ τ) ∈ A.stop τ) (h : ∀ j < τ, (w, A.answers Φ m w ζ j) ∉ A.stop j) {n : ℕ}
    (hn : τ ≤ n) : run (A.rule (blank Φ)) (reply Φ m) (blank Φ) w ζ n = A.answers Φ m w ζ τ := by
  induction n, hn using Nat.le_induction with
  | base => exact run_before Φ A m w ζ h
  | succ n hn ih =>
    have yes : (w, A.answers Φ m w ζ τ) ∈ A.ended (blank Φ) n := ⟨τ, hn, by rw [keep_answers, min_self]; exact hτ⟩
    rw [run_succ, ih, BatchMethod.rule, ite_eq_left yes, reply_empty]
    exact Function.update_eq_self_iff.mpr (answers_blank Φ A m w ζ hn).symm

theorem mem_stop (h : A.Stops Φ m (w, ζ)) : (w, A.answers Φ m w ζ (A.batches Φ m (w, ζ))) ∈ A.stop (A.batches Φ m (w, ζ)) :=
  Nat.sInf_mem (s := {k | (w, A.answers Φ m w ζ k) ∈ A.stop k}) h

theorem notMem_stop {j : ℕ} (h : j < A.batches Φ m (w, ζ)) : (w, A.answers Φ m w ζ j) ∉ A.stop j :=
  Nat.notMem_of_lt_sInf (s := {k | (w, A.answers Φ m w ζ k) ∈ A.stop k}) h

/-- The run in the archive ends. -/
theorem ends (h : A.Stops Φ m (w, ζ)) {n : ℕ} (hn : A.batches Φ m (w, ζ) ≤ n) :
    (w, run (A.rule (blank Φ)) (reply Φ m) (blank Φ) w ζ n) ∈ A.ended (blank Φ) n := by
  rw [run_after Φ A m w ζ (mem_stop Φ A m w ζ h) (fun j => notMem_stop Φ A m w ζ) hn]
  exact ⟨_, hn, by rw [keep_answers, min_self]; exact mem_stop Φ A m w ζ h⟩

/-- The estimate as a function of the start and of the answers in the archive. -/
noncomputable def BatchMethod.final (r₀ : R) (q : W × (ℕ → R)) : ℝ :=
  A.estimate (sInf {j | (q.1, keep r₀ j q.2) ∈ A.stop j}) (q.1, keep r₀ (sInf {j | (q.1, keep r₀ j q.2) ∈ A.stop j}) q.2)

theorem BatchMethod.final_meas (r₀ : R) : Measurable (A.final r₀) := by
  have mc : ∀ j, Measurable fun q : W × (ℕ → R) => (q.1, keep r₀ j q.2) := fun j =>
    measurable_fst.prodMk ((keep_meas r₀ j).comp measurable_snd)
  exact index_meas (f := fun j q => A.estimate j (q.1, keep r₀ j q.2)) (first_meas fun j => mc j (A.stop_measurable j))
    fun j => (A.estimate_measurable j).comp (mc j)

theorem final_eq {n : ℕ} (h : (w, run (A.rule (blank Φ)) (reply Φ m) (blank Φ) w ζ n) ∈ A.ended (blank Φ) n) :
    A.final (blank Φ) (w, run (A.rule (blank Φ)) (reply Φ m) (blank Φ) w ζ n) = A.result Φ m (w, ζ) := by
  have key : ¬ ∀ j ≤ n, (w, A.answers Φ m w ζ j) ∉ A.stop j := fun no => by
    rw [run_before Φ A m w ζ fun j hj => no j hj.le] at h
    obtain ⟨j, hj, hs⟩ := h
    rw [keep_answers, min_eq_left hj] at hs
    exact no j hj hs
  push Not at key
  obtain ⟨j, hj, hs⟩ := key
  have st : A.Stops Φ m (w, ζ) := ⟨j, hs⟩
  have hn : A.batches Φ m (w, ζ) ≤ n := (Nat.sInf_le (s := {k | (w, A.answers Φ m w ζ k) ∈ A.stop k}) hs).trans hj
  rw [run_after Φ A m w ζ (mem_stop Φ A m w ζ st) (fun j => notMem_stop Φ A m w ζ) hn]
  have f : sInf {j | (w, keep (blank Φ) j (A.answers Φ m w ζ (A.batches Φ m (w, ζ)))) ∈ A.stop j} = A.batches Φ m (w, ζ) := by
    have t : A.batches Φ m (w, ζ) ∈ {j | (w, keep (blank Φ) j (A.answers Φ m w ζ (A.batches Φ m (w, ζ)))) ∈ A.stop j} := by
      rw [Set.mem_ofPred_eq, keep_answers, min_self]; exact mem_stop Φ A m w ζ st
    refine le_antisymm (Nat.sInf_le t) (le_csInf ⟨_, t⟩ fun i hi => ?_)
    by_contra lt
    have hi : (w, keep (blank Φ) i (A.answers Φ m w ζ (A.batches Φ m (w, ζ)))) ∈ A.stop i := hi
    rw [keep_answers, min_eq_left (not_le.mp lt).le] at hi
    exact notMem_stop Φ A m w ζ (not_le.mp lt) hi
  rw [BatchMethod.final]
  simp only [f]
  rw [keep_answers, min_self]; rfl

/-- The number of data in the archive is at most the number of data of the method. -/
theorem used_le (h : A.Stops Φ m (w, ζ)) (n : ℕ) :
    used (A.rule (blank Φ)) (reply Φ m) (blank Φ) (fun q : E × ℕ => (q.2 : ℝ)) n w ζ ≤ A.data Φ m (w, ζ) := by
  have t : ∀ k, ((A.rule (blank Φ) k (w, run (A.rule (blank Φ)) (reply Φ m) (blank Φ) w ζ k)).2 : ℝ) =
      if k < A.batches Φ m (w, ζ) then (A.batch k (w, A.answers Φ m w ζ k) : ℝ) else 0 := fun k => by
    split_ifs with hk
    · have no : (w, A.answers Φ m w ζ k) ∉ A.ended (blank Φ) k := by
        rintro ⟨j, hj, hs⟩
        rw [keep_answers, min_eq_left hj] at hs
        exact notMem_stop Φ A m w ζ (hj.trans_lt hk) hs
      rw [run_before Φ A m w ζ fun j hj => notMem_stop Φ A m w ζ (hj.trans hk), BatchMethod.rule, ite_eq_right no]
    · rw [BatchMethod.rule, ite_eq_left (ends Φ A m w ζ h (not_lt.mp hk))]; simp
  rw [used, BatchMethod.data]
  simp only [t]
  rw [← Finset.sum_filter]
  push_cast
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => Nat.cast_nonneg _
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2

theorem used_bound (n : ℕ) :
    used (A.rule (blank Φ)) (reply Φ m) (blank Φ) (fun q : E × ℕ => (q.2 : ℝ)) n w ζ ≤ n * A.limit := by
  have t : ∀ k ∈ Finset.range n, ((A.rule (blank Φ) k (w, run (A.rule (blank Φ)) (reply Φ m) (blank Φ) w ζ k)).2 : ℝ) ≤ A.limit :=
    fun k _ => by
      rw [BatchMethod.rule]
      split_ifs
      · simp
      · exact_mod_cast A.batch_le _ _
  have := Finset.sum_le_card_nsmul _ _ _ t
  rw [Finset.card_range, nsmul_eq_mul] at this
  exact this

end Runs

/-! ### The bound -/

variable {W E R : Type*} [MeasurableSpace W] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace R]

/-- The answers to a batch have the information `I` per datum. The answers to the single data are independent, and a function of them has at most the same information. -/
theorem informed_reply {ρ : E → ℝ} [IsProbabilityMeasure (lawOf ρ)] (mρ : Measurable ρ) (ρ0 : ∀ z, 0 < ρ z) {e : E} {I : ℝ} (I0 : 0 ≤ I)
    (hI : HasInfo ρ e I) {Φ : (E × ℕ) × (ℕ → E) → R} (mΦ : Measurable Φ) :
    ∃ Λ, Informed (draws (lawOf ρ)) (reply Φ) e Λ (fun q : E × ℕ => (q.2 : ℝ)) I := by
  have a : (fun (θ : E) (q : E × ℕ) (ζ : ℕ → E) =>
      Φ (q, run (fun _ (_ : Unit × (ℕ → E)) => q.1) (ans (ContinuousLinearMap.id ℝ E) θ) 0 () ζ q.2)) = reply Φ := by
    funext θ q ζ
    have : run (fun _ (_ : Unit × (ℕ → E)) => q.1) (ans (ContinuousLinearMap.id ℝ E) θ) 0 () ζ q.2 =
        fun j => if j < q.2 then θ - q.1 + ζ j else 0 := by
      funext j
      rw [run_const, ans, ContinuousLinearMap.id_apply, neg_sub]
    rw [this, reply]
  obtain ⟨Λ, h⟩ : ∃ Λ, Informed (draws (lawOf ρ)) (fun (θ : E) (q : E × ℕ) (ζ : ℕ → E) =>
      Φ (q, run (fun _ (_ : Unit × (ℕ → E)) => q.1) (ans (ContinuousLinearMap.id ℝ E) θ) 0 () ζ q.2)) e Λ
      (fun q : E × ℕ => (q.2 : ℝ) * 1) I :=
    ⟨_, ((CostLocation.informed mρ ρ0 (ContinuousLinearMap.id ℝ E) (δ := e) I0 hI).batch 0).map mΦ⟩
  rw [a] at h
  simp only [mul_one] at h
  exact ⟨Λ, h⟩

/-- The answers are measurable functions of the center, the start and the errors. -/
theorem answers_meas {Φ : (E × ℕ) × (ℕ → E) → R} (mr : Measurable fun p : (E × (E × ℕ)) × (ℕ → E) => reply Φ p.1.1 p.1.2 p.2)
    (A : BatchMethod W E R) (k : ℕ) : Measurable fun q : E × (W × (ℕ → ℕ → E)) => A.answers Φ q.1 q.2.1 q.2.2 k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases hj : j = k
    · subst hj
      simp only [BatchMethod.answers, Function.update_self]
      have p : Measurable fun q : E × (W × (ℕ → ℕ → E)) => (q.2.1, A.answers Φ q.1 q.2.1 q.2.2 j) :=
        (measurable_fst.comp measurable_snd).prodMk ih
      have z : Measurable fun q : E × (W × (ℕ → ℕ → E)) => q.2.2 j := (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
      exact mr.comp ((measurable_fst.prodMk (((A.point_measurable j).comp p).prodMk ((A.batch_measurable j).comp p))).prodMk z)
    · simp only [BatchMethod.answers, Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp ih

theorem result_meas {Φ : (E × ℕ) × (ℕ → E) → R} (mr : Measurable fun p : (E × (E × ℕ)) × (ℕ → E) => reply Φ p.1.1 p.1.2 p.2)
    (A : BatchMethod W E R) : Measurable fun q : E × (W × (ℕ → ℕ → E)) => A.result Φ q.1 q.2 := by
  have p : ∀ k, Measurable fun q : E × (W × (ℕ → ℕ → E)) => (q.2.1, A.answers Φ q.1 q.2.1 q.2.2 k) := fun k =>
    (measurable_fst.comp measurable_snd).prodMk (answers_meas mr A k)
  exact index_meas (f := fun k (q : E × (W × (ℕ → ℕ → E))) => A.estimate k (q.2.1, A.answers Φ q.1 q.2.1 q.2.2 k))
    (first_meas (S := fun k => (fun q : E × (W × (ℕ → ℕ → E)) => (q.2.1, A.answers Φ q.1 q.2.1 q.2.2 k)) ⁻¹' A.stop k)
      fun k => p k (A.stop_measurable k)) fun k => (A.estimate_measurable k).comp (p k)

/-- **The bound.** A method with a mean squared error of at most `1/k` for every center uses on average at least `k/I` data. -/
theorem lower_bound {ρ : E → ℝ} [IsProbabilityMeasure (lawOf ρ)] (mρ : Measurable ρ) (ρ0 : ∀ z, 0 < ρ z) {e : E} (he : ‖e‖ = 1) {I : ℝ}
    (I0 : 0 ≤ I) (hI : HasInfo ρ e I) {Φ : (E × ℕ) × (ℕ → E) → R} (mΦ : Measurable Φ) (A : BatchMethod W E R) (μ : Measure W)
    [IsProbabilityMeasure μ] {k n : ℝ} (hk : 0 < k) (stops : ∀ m, ∀ᵐ ω ∂runLaw μ (draws (lawOf ρ)), A.Stops Φ m ω)
    (data : ∀ m, ∫⁻ ω, (A.data Φ m ω : ℝ≥0∞) ∂runLaw μ (draws (lawOf ρ)) ≤ ENNReal.ofReal n)
    (error : ∀ m, ∫⁻ ω, ENNReal.ofReal ((A.result Φ m ω - ⟪e, m⟫) ^ 2) ∂runLaw μ (draws (lawOf ρ)) ≤ ENNReal.ofReal (1 / k)) :
    k / I ≤ n := by
  obtain ⟨Λ, H⟩ := informed_reply mρ ρ0 I0 hI mΦ
  have mR : ∀ m, Measurable fun ω => A.result Φ m ω - ⟪e, m⟫ := fun m =>
    ((result_meas H.mG A).comp (measurable_const.prodMk measurable_id)).sub_const _
  have L2 : ∀ m, MemLp (fun ω => A.result Φ m ω - ⟪e, m⟫) 2 (μ.prod (draws (draws (lawOf ρ)))) := fun m => by
    refine (memLp_two_iff_integrable_sq (mR m).aestronglyMeasurable).mpr ⟨((mR m).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
    exact (error m).trans_lt ENNReal.ofReal_lt_top
  have key := every_center H I0 e (μ := μ) (A.rule_meas (blank Φ)) (blank Φ) (B := fun n => n * A.limit)
    (fun n c x ζ => used_bound Φ A c x ζ n) (A.ended_meas (blank Φ)) (T := fun _ => A.final (blank Φ)) (fun _ => A.final_meas (blank Φ))
    (X := A.result Φ) (result_meas H.mG A) (fun n c x ζ => final_eq Φ A c x ζ)
    (fun c => (stops c).mono fun ω h => eventually_atTop.mpr ⟨_, fun n hn => ends Φ A c ω.1 ω.2 h hn⟩) (V := 1 / k) (N := max n 0) L2
    (fun m => by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) ((mR m).pow_const 2).aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (error m))
    fun m j => by
      have mu : Measurable fun ω : W × (ℕ → ℕ → E) =>
          used (A.rule (blank Φ)) (reply Φ m) (blank Φ) (fun q : E × ℕ => (q.2 : ℝ)) j ω.1 ω.2 :=
        measurable_used (V := E) (G := reply Φ) H.mG H.mb (A.rule_meas (blank Φ)) (measurable_const (a := m)) measurable_fst j
          fun i _ => (measurable_pi_apply i).comp measurable_snd
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => used_nonneg H.b0 _ _ _) mu.aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ((lintegral_mono_ae ((stops m).mono fun ω h => ?_)).trans
        ((data m).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (used_le Φ A m ω.1 ω.2 h j)
  rw [real_inner_self_eq_norm_sq, he] at key
  have a : k ≤ I * max n 0 := by
    have : (1 : ℝ) ≤ I * max n 0 / k := by
      calc (1 : ℝ) = (1 ^ 2) ^ 2 := by norm_num
        _ ≤ 1 / k * (I * max n 0) := key
        _ = _ := by ring
    rwa [le_div_iff₀ hk, one_mul] at this
  have I1 : 0 < I := by
    refine lt_of_le_of_ne I0 fun h => ?_
    rw [← h, zero_mul] at a
    exact absurd a (not_le.mpr hk)
  rcases le_total n 0 with h | h
  · rw [max_eq_right h, mul_zero] at a
    exact absurd a (not_le.mpr hk)
  · rw [max_eq_left h] at a
    rw [div_le_iff₀ I1, mul_comm]; exact a

/-- **Floor for other error distributions** (`prop:f-laws`). The errors of the data are independent and have the positive density `ρ`, and
`I = lim t⁻² ∫ (ρ(z - t e) - ρ(z))²/ρ(z) dz` exists and is finite. The coordinate `z₁` is taken along any direction `e` of length one. -/
theorem floor_for_errors {ρ : E → ℝ} [IsProbabilityMeasure (lawOf ρ)] (mρ : Measurable ρ) (ρ0 : ∀ z, 0 < ρ z) {e : E} (he : ‖e‖ = 1) {I : ℝ}
    (I0 : 0 ≤ I) (hI : Tendsto (fun t : ℝ => (∫⁻ z, ENNReal.ofReal ((ρ (z - t • e) - ρ z) ^ 2 / ρ z)) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0)
      (𝓝 (ENNReal.ofReal I))) (square : MemLp (fun z : E => ⟪z, e⟫) 2 (lawOf ρ)) :
    -- A method that estimates a coordinate of `m` with a mean squared error of at most `1/k`, for every center `m`,
    (∀ {W R : Type*} [MeasurableSpace W] [MeasurableSpace R] {Φ : (E × ℕ) × (ℕ → E) → R}, Measurable Φ → ∀ (A : BatchMethod W E R) (μ : Measure W)
      [IsProbabilityMeasure μ] (k n : ℝ), 0 < k → (∀ m, ∀ᵐ ω ∂runLaw μ (draws (lawOf ρ)), A.Stops Φ m ω) →
      (∀ m, ∫⁻ ω, (A.data Φ m ω : ℝ≥0∞) ∂runLaw μ (draws (lawOf ρ)) ≤ ENNReal.ofReal n) →
      (∀ m, ∫⁻ ω, ENNReal.ofReal ((A.result Φ m ω - ⟪e, m⟫) ^ 2) ∂runLaw μ (draws (lawOf ρ)) ≤ ENNReal.ofReal (1 / k)) →
        -- uses at least `k/I` data on average,
        k / I ≤ n) ∧
    -- and `1/I` is at most the variance of the coordinate of an error.
    0 < I ∧ 1 / I ≤ Var[fun z : E => ⟪z, e⟫; lawOf ρ] := by
  have l := CostLocation.least mρ ρ0 I0 hI e square
  rw [real_inner_self_eq_norm_sq, he, one_pow, one_pow] at l
  have I1 : 0 < I := by
    refine lt_of_le_of_ne I0 fun h => ?_
    rw [← h, mul_zero] at l
    exact absurd l (by norm_num)
  exact ⟨fun mΦ A μ _ _ _ hk stops data error => lower_bound mρ ρ0 he I0 hI mΦ A μ hk stops data error, I1, by rwa [div_le_iff₀ I1]⟩

/-! ### Normal errors -/

/-- The density of `N(0, σ² I)`. -/
noncomputable def normalDensity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (σ : ℝ) (z : E) : ℝ :=
  (σ ^ Module.finrank ℝ E)⁻¹ * phi (σ⁻¹ • z)

theorem scale_int {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ENNReal.ofReal (σ ^ Module.finrank ℝ E) * ∫⁻ x, f (σ • x) := by
  have p : 0 < σ ^ Module.finrank ℝ E := by positivity
  have h := Measure.map_addHaar_smul (volume : Measure E) hσ.ne'
  have e : ∫⁻ x, f (σ • x) = ENNReal.ofReal |(σ ^ Module.finrank ℝ E)⁻¹| * ∫⁻ z, f z := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← h, lintegral_map hf (measurable_const_smul σ)]
  rw [e, ← mul_assoc, ← ENNReal.ofReal_mul p.le, abs_of_pos (inv_pos.mpr p), mul_inv_cancel₀ p.ne', ENNReal.ofReal_one, one_mul]

/-- **Equality for normal errors.** For the distribution `N(0, σ² I)` of the errors `I = 1/σ²`, and `1/I` is the variance `σ²` of a coordinate. -/
theorem normal_errors {σ : ℝ} (hσ : 0 < σ) {e : E} (he : ‖e‖ = 1) :
    lawOf (normalDensity E σ) = (stdGaussian E).map (fun x => σ • x) ∧ Measurable (normalDensity E σ) ∧ (∀ z : E, 0 < normalDensity E σ z) ∧
      HasInfo (normalDensity E σ) e (1 / σ ^ 2) ∧ MemLp (fun z : E => ⟪z, e⟫) 2 (lawOf (normalDensity E σ)) ∧
      1 / (1 / σ ^ 2) = Var[fun z : E => ⟪z, e⟫; lawOf (normalDensity E σ)] := by
  have p : 0 < σ ^ Module.finrank ℝ E := by positivity
  have md : Measurable (normalDensity E σ) := (measurable_phi.comp (measurable_const_smul _)).const_mul _
  have d0 : ∀ z : E, 0 < normalDensity E σ z := fun z => mul_pos (inv_pos.mpr p) (exp_pos _)
  have ms : Measurable fun x : E => σ • x := measurable_const_smul σ
  have L : lawOf (normalDensity E σ) = (stdGaussian E).map (fun x => σ • x) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_lawOf md hf, lintegral_map hf ms, ← lawOf_phi, lintegral_lawOf (H := fun a : E => f (σ • a)) measurable_phi (hf.comp ms),
      scale_int (f := fun y : E => ENNReal.ofReal (normalDensity E σ y) * f y) hσ (md.ennreal_ofReal.mul hf),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul p.le, normalDensity, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul, ← mul_assoc, mul_inv_cancel₀ p.ne',
      one_mul]
  have X : ∀ u : E, chi (normalDensity E σ) u = chi (phi : E → ℝ) (σ⁻¹ • u) := fun u => by
    have mu : Measurable fun z : E => ENNReal.ofReal ((normalDensity E σ (z - u) - normalDensity E σ z) ^ 2 / normalDensity E σ z) :=
      ((((md.comp (measurable_id.sub_const u)).sub md).pow_const 2).div md).ennreal_ofReal
    rw [chi, chi, scale_int hσ mu, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul p.le, normalDensity, normalDensity, smul_sub, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
    congr 1
    have q : phi x ≠ 0 := (exp_pos _).ne'
    generalize phi (x - σ⁻¹ • u) = a
    generalize phi x = b at q ⊢
    generalize σ ^ Module.finrank ℝ E = c at p ⊢
    have := p.ne'
    field_simp
  have hI : HasInfo (normalDensity E σ) e (1 / σ ^ 2) := by
    have h := info_phi (σ⁻¹ • e)
    have q : ‖σ⁻¹ • e‖ ^ 2 = 1 / σ ^ 2 := by rw [norm_smul, he, mul_one, norm_inv, norm_eq_abs, abs_of_pos hσ, inv_pow, one_div]
    rw [q] at h
    refine h.congr fun t => ?_
    rw [X, smul_comm]
  have g2 : MemLp (fun x : E => ⟪x, e⟫) 2 (stdGaussian E) := by
    have h : MemLp (id : E → E) 2 (stdGaussian E) := IsGaussian.memLp_two_id
    exact h.inner_const e
  have mi : Measurable fun z : E => ⟪z, e⟫ := by fun_prop
  have c : (fun z : E => ⟪z, e⟫) ∘ (fun x : E => σ • x) = fun x : E => σ * ⟪x, e⟫ := by
    funext x; simp only [Function.comp_apply, real_inner_smul_left]
  refine ⟨L, md, d0, hI, ?_, ?_⟩
  · rw [L, memLp_map_measure_iff mi.aestronglyMeasurable ms.aemeasurable, c]
    exact g2.const_mul σ
  · have v := variance_dual_stdGaussian (innerSL ℝ e)
    rw [innerSL_apply_norm, he, one_pow] at v
    have v' : Var[fun x : E => ⟪x, e⟫; stdGaussian E] = 1 := by
      rw [← v]; congr 1; funext x; exact real_inner_comm _ _
    rw [L, variance_map mi.aemeasurable ms.aemeasurable, c, variance_const_mul, v', mul_one, one_div_one_div]

/-! ### The conditions can hold -/

/-- The method that asks once, at the point zero and with a batch of one datum, and returns the coordinate of the answer. -/
noncomputable def askOnce (e : E) : BatchMethod Unit E (ℕ → E) where
  point _ _ := 0
  batch _ _ := 1
  stop k := {_q | k = 1}
  estimate _ q := ⟪e, q.2 0 0⟫
  limit := 1
  batch_pos _ _ := le_rfl
  batch_le _ _ := le_rfl
  point_measurable _ := measurable_const
  batch_measurable _ := measurable_const
  stop_measurable _ := MeasurableSet.const _
  estimate_measurable _ := by
    have m : Measurable fun q : Unit × (ℕ → ℕ → E) => q.2 0 0 := (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp measurable_snd)
    exact m.const_inner

/-- **The conditions of the proposition can hold.** For errors with the density `ρ` the method `askOnce` stops after one datum, and the square of its error has the mean `E z₁²`,
for every center. With normal errors, `k = 1/σ²` and `n = 1`, the bound `k/I ≤ n` is an equality. -/
theorem ask_once {ρ : E → ℝ} [IsProbabilityMeasure (lawOf ρ)] (e m : E) :
    (∀ᵐ ω ∂runLaw (Measure.dirac ()) (draws (lawOf ρ)), (askOnce e).Stops Prod.snd m ω) ∧
      ∫⁻ ω, ((askOnce e).data Prod.snd m ω : ℝ≥0∞) ∂runLaw (Measure.dirac ()) (draws (lawOf ρ)) = 1 ∧
      ∫⁻ ω, ENNReal.ofReal (((askOnce e).result Prod.snd m ω - ⟪e, m⟫) ^ 2) ∂runLaw (Measure.dirac ()) (draws (lawOf ρ)) =
        ∫⁻ z, ENNReal.ofReal (⟪e, z⟫ ^ 2) ∂lawOf ρ := by
  have pr : IsProbabilityMeasure (runLaw (Measure.dirac ()) (draws (lawOf ρ))) := by unfold runLaw; infer_instance
  have b : ∀ ω, (askOnce e).batches Prod.snd m ω = 1 := fun ω => by
    change sInf {k : ℕ | k = 1} = 1
    rw [Set.ofPred_eq_eq_singleton, csInf_singleton]
  refine ⟨.of_forall fun ω => ⟨1, rfl⟩, ?_, ?_⟩
  · have d : ∀ ω, (askOnce e).data Prod.snd m ω = 1 := fun ω => by rw [BatchMethod.data, b, Finset.sum_range_one]; rfl
    simp only [d, Nat.cast_one, lintegral_const, measure_univ, mul_one]
  · have r : ∀ ω : Unit × (ℕ → ℕ → E), (askOnce e).result Prod.snd m ω - ⟪e, m⟫ = ⟪e, ω.2 0 0⟫ := fun ω => by
      have a : (askOnce e).answers Prod.snd m ω.1 ω.2 1 0 0 = m - 0 + ω.2 0 0 := rfl
      rw [BatchMethod.result, b]
      change ⟪e, (askOnce e).answers Prod.snd m ω.1 ω.2 1 0 0⟫ - ⟪e, m⟫ = _
      rw [a, sub_zero, inner_add_right, add_sub_cancel_left]
    have m1 : Measurable fun z : E => ENNReal.ofReal (⟪e, z⟫ ^ 2) := by fun_prop
    have l : (runLaw (Measure.dirac ()) (draws (lawOf ρ))).map (fun ω => ω.2 0 0) = lawOf ρ := by
      have : (fun ω : Unit × (ℕ → ℕ → E) => ω.2 0 0) = (fun z : ℕ → E => z 0) ∘ (fun ζ : ℕ → ℕ → E => ζ 0) ∘ Prod.snd := rfl
      rw [runLaw, this, ← Measure.map_map (measurable_pi_apply 0) ((measurable_pi_apply 0).comp measurable_snd),
        ← Measure.map_map (measurable_pi_apply 0) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval, draws,
        Measure.infinitePi_map_eval]
    have mz : Measurable fun ω : Unit × (ℕ → ℕ → E) => ω.2 0 0 :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp measurable_snd)
    simp only [r]
    rw [← lintegral_map (f := fun z : E => ENNReal.ofReal (⟪e, z⟫ ^ 2)) m1 mz, l]

end RTS.FloorForErrors
