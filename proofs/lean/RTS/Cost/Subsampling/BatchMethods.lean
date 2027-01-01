import RTS.Cost.Subsampling.SequentialSubsampling

/-!
# Adaptive methods that question a noisy oracle

A method asks one question after the other. A question is a point `x` together with a number `b` of data, and the answer is a random element
of a set `R`. The method chooses each question with the help of all earlier answers and of additional random numbers, and in the same way it
decides when to stop. Neither the number of questions nor the number of data in a question has a preset maximum. The lower bounds
`thm:floor` and `prop:f-laws` of the paper on constant-speed samplers and `thm:price` of the paper on the thermostat are statements about
these methods, each with its own `answer`.

**Where to look.** `Method` says what a method is. `Method.answers` are the answers that it receives, `Method.batches` is the number of
questions after which it stops, `Method.data` is the number of data that it uses, and `Method.result` is its estimate. `once` is the method
that asks a single question. The common step of the three bounds is `RTS.BatchBound.lower_bound`.

**Notation.** `ω = (w, ζ)` holds all random numbers. `w` is the start of the method together with its additional random numbers, and its
distribution `μ` is the same for every parameter. `ζ k` is the randomness in the answer to the question `k`. The measure `μ.prod (draws ν)`
makes `w` and `ζ 0, ζ 1, …` independent, with the distribution `ν` for each `ζ k`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.BatchMethods

/-! ### What a method is -/

section Definitions

/-- **A method** that estimates a number from the answers to its questions. After `k` answers it knows `q = (w, a)`, where `w` is its start
together with all additional random numbers, and `a 0, …, a (k - 1)` are the answers. All of its decisions are functions of `q`. -/
structure Method (W E R : Type*) [MeasurableSpace W] [MeasurableSpace E] [MeasurableSpace R] where
  /-- The point of the next question. -/
  point : (k : ℕ) → W × (Fin k → R) → E
  /-- The number of data in the next question. -/
  batch : (k : ℕ) → W × (Fin k → R) → ℕ
  /-- The method stops after `k` answers if `q ∈ stop k`. -/
  stop : (k : ℕ) → Set (W × (Fin k → R))
  /-- Its estimate, if it stops after `k` answers. -/
  estimate : (k : ℕ) → W × (Fin k → R) → ℝ
  point_measurable : ∀ k, Measurable (point k)
  batch_measurable : ∀ k, Measurable (batch k)
  stop_measurable : ∀ k, MeasurableSet (stop k)
  estimate_measurable : ∀ k, Measurable (estimate k)

namespace Method

variable {W E R Z : Type*} [MeasurableSpace W] [MeasurableSpace E] [MeasurableSpace R] (A : Method W E R) (answer : E × ℕ → Z → R)

/-- **The first `k` answers.** The answer to the question `(x, b)` with the number `k` is `answer (x, b) (ζ k)`. -/
def answers (w : W) (ζ : ℕ → Z) : (k : ℕ) → Fin k → R
  | 0 => Fin.elim0
  | k + 1 => Fin.snoc (answers w ζ k) (answer (A.point k (w, answers w ζ k), A.batch k (w, answers w ζ k)) (ζ k))

/-- What the method knows after `k` answers. -/
def known (ω : W × (ℕ → Z)) (k : ℕ) : W × (Fin k → R) := (ω.1, A.answers answer ω.1 ω.2 k)

/-- **The method stops** for the random numbers `ω = (w, ζ)` after finitely many questions. -/
def Stops (ω : W × (ℕ → Z)) : Prop := ∃ k, A.known answer ω k ∈ A.stop k

/-- The number of questions after which the method stops. -/
noncomputable def batches (ω : W × (ℕ → Z)) : ℕ := sInf {k | A.known answer ω k ∈ A.stop k}

/-- **The number of data** that the method uses. -/
noncomputable def data (ω : W × (ℕ → Z)) : ℕ := ∑ k ∈ Finset.range (A.batches answer ω), A.batch k (A.known answer ω k)

/-- **The estimate** of the method. -/
noncomputable def result (ω : W × (ℕ → Z)) : ℝ := A.estimate (A.batches answer ω) (A.known answer ω (A.batches answer ω))

end Method

end Definitions

/-! ### Measurability -/

section Measurability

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

variable {W E R Z V : Type*} [MeasurableSpace W] [MeasurableSpace E] [MeasurableSpace R] [MeasurableSpace Z] [MeasurableSpace V]
  {G : V → E × ℕ → Z → R}

/-- What the method knows is a measurable function of the parameter `θ` and of all random numbers. -/
theorem known_meas (mG : Measurable fun p : (V × (E × ℕ)) × Z => G p.1.1 p.1.2 p.2) (A : Method W E R) (k : ℕ) :
    Measurable fun q : V × (W × (ℕ → Z)) => A.known (G q.1) q.2 k := by
  induction k with
  | zero => exact measurable_snd.fst.prodMk (measurable_pi_iff.mpr fun i => i.elim0)
  | succ k ih =>
    have new : Measurable fun q : V × (W × (ℕ → Z)) =>
        G q.1 (A.point k (A.known (G q.1) q.2 k), A.batch k (A.known (G q.1) q.2 k)) (q.2.2 k) :=
      mG.comp ((measurable_fst.prodMk (((A.point_measurable k).comp ih).prodMk ((A.batch_measurable k).comp ih))).prodMk
        ((measurable_pi_apply k).comp measurable_snd.snd))
    refine measurable_snd.fst.prodMk (measurable_pi_iff.mpr fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Method.answers, Fin.snoc_last]; exact new
    · simp only [Method.answers, Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp ih.snd

theorem result_meas (mG : Measurable fun p : (V × (E × ℕ)) × Z => G p.1.1 p.1.2 p.2) (A : Method W E R) :
    Measurable fun q : V × (W × (ℕ → Z)) => A.result (G q.1) q.2 :=
  index_meas (f := fun k (q : V × (W × (ℕ → Z))) => A.estimate k (A.known (G q.1) q.2 k))
    (first_meas (S := fun k => (fun q : V × (W × (ℕ → Z)) => A.known (G q.1) q.2 k) ⁻¹' A.stop k)
      fun k => known_meas mG A k (A.stop_measurable k)) fun k => (A.estimate_measurable k).comp (known_meas mG A k)

end Measurability

/-! ### A single question -/

section Once

open CostSequential (draws)

variable {W E R Z : Type*} [MeasurableSpace W] [MeasurableSpace E] [MeasurableSpace R] [MeasurableSpace Z]

/-- The method that asks one question, at the point `x` and with `b` data, and returns the number `f a` for the answer `a`. -/
noncomputable def once (W : Type*) [MeasurableSpace W] (x : E) (b : ℕ) {f : R → ℝ} (mf : Measurable f) : Method W E R where
  point _ _ := x
  batch _ _ := b
  stop k := {_q | k = 1}
  estimate k q := if h : 0 < k then f (q.2 ⟨0, h⟩) else 0
  point_measurable _ := measurable_const
  batch_measurable _ := measurable_const
  stop_measurable _ := MeasurableSet.const _
  estimate_measurable k := by
    split_ifs with h
    · exact mf.comp ((measurable_pi_apply _).comp measurable_snd)
    · exact measurable_const

variable (x : E) (b : ℕ) {f : R → ℝ} (mf : Measurable f) (g : E × ℕ → Z → R)

omit [MeasurableSpace Z] in
theorem once_batches (ω : W × (ℕ → Z)) : (once W x b mf).batches g ω = 1 := by
  change sInf {k : ℕ | k = 1} = 1
  rw [Set.ofPred_eq_eq_singleton, csInf_singleton]

omit [MeasurableSpace Z] in
/-- The method stops, it uses `b` data, and its estimate is `f` of the answer to its question. -/
theorem once_run (ω : W × (ℕ → Z)) : (once W x b mf).Stops g ω ∧ (once W x b mf).data g ω = b ∧
    (once W x b mf).result g ω = f (g (x, b) (ω.2 0)) := by
  refine ⟨⟨1, rfl⟩, ?_, ?_⟩
  · rw [Method.data, once_batches, Finset.sum_range_one]; rfl
  · rw [Method.result, once_batches]; rfl

/-- The same facts for the means. A function `F` of the estimate has the mean of `F (f a)` for one answer `a`. -/
theorem once_mean {ν : Measure Z} [IsProbabilityMeasure ν] (μ : Measure W) [IsProbabilityMeasure μ] (mg : Measurable (g (x, b))) {F : ℝ → ℝ≥0∞}
    (mF : Measurable F) : (∀ᵐ ω ∂μ.prod (draws ν), (once W x b mf).Stops g ω) ∧ ∫⁻ ω, ((once W x b mf).data g ω : ℝ≥0∞) ∂μ.prod (draws ν) = b ∧
      ∫⁻ ω, F ((once W x b mf).result g ω) ∂μ.prod (draws ν) = ∫⁻ z, F (f (g (x, b) z)) ∂ν := by
  refine ⟨.of_forall fun ω => (once_run x b mf g ω).1, ?_, ?_⟩
  · simp only [(once_run x b mf g _).2.1, lintegral_const, measure_univ, mul_one]
  · simp only [(once_run x b mf g _).2.2]
    have mp : MeasurePreserving (fun ω : W × (ℕ → Z) => ω.2 0) (μ.prod (draws ν)) ν :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0).comp measurePreserving_snd
    exact mp.lintegral_comp (mF.comp (mf.comp mg))

end Once

end RTS.BatchMethods
