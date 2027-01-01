import RTS.Cost.Subsampling.BatchMethods
import RTS.Cost.Subsampling.GaussianPriorBound

/-!
# The lower bound for adaptive methods with any oracle

This is the common step of `thm:floor` and `prop:f-laws` of the paper on constant-speed samplers and of `thm:price` of the paper on the
thermostat.

* `lower_bound`: if each datum has at most the information `I` about a shift of the unknown parameter along `δ`, then a method that
  estimates `⟪w, m⟫` with a mean squared error of at most `V`, for every parameter `m` on a line in the direction `δ`, uses at least
  `⟪w, δ⟫² / (V I)` data on average.
* `coordinate_bound`: the case of a coordinate and of the error `1/k`.

**The proof.** `RTS.CostGaussian.every_center` needs a bound on the number of data, but a method may ask for any number of them. So for each
`N` the run is cut: it goes on only as long as the method neither stops nor asks for more than `N` data (`goes`). The first `N` questions of
the cut run use at most `N²` data, and never more than the method uses (`used_le`). A run that stops has finitely many questions with
finitely many data, so for large `N` nothing is cut (`ends`).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.BatchBound

open BatchMethods

/-! ### The cut run

`RTS.CostSequential.run` keeps the answers in a sequence and never stops. -/

section Runs

open CostSequential (run used run_succ)

variable {W E R Z : Type*} [MeasurableSpace W] [MeasurableSpace E] [MeasurableSpace R] (A : Method W E R)

/-- The method goes on after `k` answers and asks for at most `N` data. -/
def goes (A : Method W E R) (N k : ℕ) : Set (W × (Fin k → R)) := {q | q ∉ A.stop k ∧ A.batch k q ≤ N}

theorem goes_meas (N k : ℕ) : MeasurableSet (goes A N k) := (A.stop_measurable k).compl.inter (A.batch_measurable k measurableSet_Iic)

/-- The part of the first `k` answers. -/
def seen (k : ℕ) (q : W × (ℕ → R)) : W × (Fin k → R) := (q.1, fun i => q.2 i)

theorem seen_meas (k : ℕ) : Measurable (seen k : W × (ℕ → R) → _) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun i => (measurable_pi_apply (i : ℕ)).comp measurable_snd)

open Classical in
/-- The questions of the cut run. After the cut they are empty. -/
noncomputable def rule (A : Method W E R) (N k : ℕ) (q : W × (ℕ → R)) : E × ℕ :=
  (A.point k (seen k q), if ∀ j ≤ k, seen j q ∈ goes A N j then A.batch k (seen k q) else 0)

theorem rule_meas (N k : ℕ) : Measurable (rule A N k) := by
  classical
  have m : MeasurableSet {q : W × (ℕ → R) | ∀ j ≤ k, seen j q ∈ goes A N j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => seen_meas j (goes_meas A N j)
  exact ((A.point_measurable k).comp (seen_meas k)).prodMk (Measurable.ite m ((A.batch_measurable k).comp (seen_meas k)) measurable_const)

/-- The cut run has reached a stop of the method within `N` questions. -/
def ended (A : Method W E R) (N : ℕ) : Set (W × (ℕ → R)) := {q | ∃ j ≤ N, seen j q ∈ A.stop j ∧ ∀ i < j, seen i q ∈ goes A N i}

theorem ended_meas (N : ℕ) : MeasurableSet (ended A N) := by
  have : ended A N = ⋃ j ∈ Set.Iic N, seen j ⁻¹' A.stop j ∩ ⋂ i ∈ Set.Iio j, seen i ⁻¹' goes A N i := by
    ext q
    simp only [ended, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Iic, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_Iio,
      exists_prop]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun j _ => (seen_meas j (A.stop_measurable j)).inter
    (MeasurableSet.biInter (Set.to_countable _) fun i _ => seen_meas i (goes_meas A N i))

/-- The estimate as a function of the sequence of the answers. -/
noncomputable def final (A : Method W E R) (q : W × (ℕ → R)) : ℝ :=
  A.estimate (sInf {j | seen j q ∈ A.stop j}) (seen (sInf {j | seen j q ∈ A.stop j}) q)

theorem final_meas : Measurable (final A) :=
  index_meas (f := fun j q => A.estimate j (seen j q)) (first_meas fun j => seen_meas j (A.stop_measurable j))
    fun j => (A.estimate_measurable j).comp (seen_meas j)

/-- The first index with a property. -/
theorem first_eq {S : ℕ → Prop} {j : ℕ} (h : S j) (n : ∀ i < j, ¬ S i) : sInf {k | S k} = j :=
  le_antisymm (Nat.sInf_le h) (le_csInf ⟨j, h⟩ fun i hi => not_lt.mp fun l => n i l hi)

variable (g : E × ℕ → Z → R) (r₀ : R) (N : ℕ) (w : W) (ζ : ℕ → Z)

omit [MeasurableSpace W] [MeasurableSpace E] [MeasurableSpace R] in
/-- Later answers do not change the earlier ones. -/
theorem seen_run {rule : ℕ → W × (ℕ → R) → E × ℕ} {j n : ℕ} (h : j ≤ n) : seen j (w, run rule g r₀ w ζ n) = seen j (w, run rule g r₀ w ζ j) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    exact Prod.ext rfl (funext fun i => Function.update_of_ne (by have := i.2; omega) _ _)

/-- Before the cut the run has the answers of the method. -/
theorem run_eq (k : ℕ) (h : ∀ j < k, seen j (w, run (rule A N) g r₀ w ζ j) ∈ goes A N j) :
    seen k (w, run (rule A N) g r₀ w ζ k) = A.known g (w, ζ) k := by
  induction k with
  | zero => exact Prod.ext rfl (funext fun i => i.elim0)
  | succ k ih =>
    have e := ih fun j hj => h j (hj.trans k.lt_succ_self)
    have q : rule A N k (w, run (rule A N) g r₀ w ζ k) = (A.point k (A.known g (w, ζ) k), A.batch k (A.known g (w, ζ) k)) := by
      rw [rule, ite_eq_left fun j hj => by rw [seen_run g r₀ w ζ hj]; exact h j (Nat.lt_succ_of_le hj), e]
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [seen, Method.known, Method.answers, Fin.snoc_last, Fin.val_last, run_succ, q, Function.update_self]
    · simp only [seen, Method.known, Method.answers, Fin.snoc_castSucc, Fin.val_castSucc, run_succ, Function.update_of_ne i.2.ne]
      exact congrFun (congrArg Prod.snd e) i

theorem run_eq_known (k : ℕ) (h : ∀ j < k, A.known g (w, ζ) j ∈ goes A N j) :
    seen k (w, run (rule A N) g r₀ w ζ k) = A.known g (w, ζ) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih => exact run_eq A g r₀ N w ζ k fun j hj => by rw [ih j hj fun i hi => h i (hi.trans hj)]; exact h j hj

/-- A cut run that has reached a stop of the method has its estimate. -/
theorem final_eq (h : (w, run (rule A N) g r₀ w ζ N) ∈ ended A N) : final A (w, run (rule A N) g r₀ w ζ N) = A.result g (w, ζ) := by
  obtain ⟨j, hj, s, go⟩ := h
  have e : ∀ i ≤ j, seen i (w, run (rule A N) g r₀ w ζ N) = A.known g (w, ζ) i := fun i hi => by
    rw [seen_run g r₀ w ζ (hi.trans hj)]
    exact run_eq A g r₀ N w ζ i fun l hl => by rw [← seen_run g r₀ w ζ (hl.le.trans (hi.trans hj))]; exact go l (hl.trans_le hi)
  have a : sInf {i | seen i (w, run (rule A N) g r₀ w ζ N) ∈ A.stop i} = j := first_eq s fun i hi => (go i hi).1
  have b : A.batches g (w, ζ) = j :=
    first_eq (S := fun i => A.known g (w, ζ) i ∈ A.stop i) (by rw [← e j le_rfl]; exact s) fun i hi => by rw [← e i hi.le]; exact (go i hi).1
  rw [final, Method.result, a, b, e j le_rfl]

variable {A g} {ω : W × (ℕ → Z)}

theorem mem_stop (h : A.Stops g ω) : A.known g ω (A.batches g ω) ∈ A.stop (A.batches g ω) :=
  Nat.sInf_mem (s := {k | A.known g ω k ∈ A.stop k}) h

theorem notMem_stop {j : ℕ} (h : j < A.batches g ω) : A.known g ω j ∉ A.stop j :=
  Nat.notMem_of_lt_sInf (s := {k | A.known g ω k ∈ A.stop k}) h

/-- If the method stops, then for large `N` the cut run reaches its stop. -/
theorem ends (h : A.Stops g ω) : ∀ᶠ N in atTop, (ω.1, run (rule A N) g r₀ ω.1 ω.2 N) ∈ ended A N := by
  filter_upwards [eventually_ge_atTop (A.batches g ω), eventually_ge_atTop (A.data g ω)] with N h1 h2
  have go : ∀ j < A.batches g ω, A.known g ω j ∈ goes A N j := fun j hj => ⟨notMem_stop hj,
    (Finset.single_le_sum (f := fun k => A.batch k (A.known g ω k)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)).trans h2⟩
  have e : ∀ i ≤ A.batches g ω, seen i (ω.1, run (rule A N) g r₀ ω.1 ω.2 N) = A.known g ω i := fun i hi => by
    rw [seen_run g r₀ ω.1 ω.2 (hi.trans h1)]
    exact run_eq_known A g r₀ N ω.1 ω.2 i fun j hj => go j (hj.trans_le hi)
  exact ⟨_, h1, by rw [e _ le_rfl]; exact mem_stop h, fun i hi => by rw [e i hi.le]; exact go i hi⟩

/-- The cut run uses at most the data of the method. -/
theorem used_le (h : A.Stops g ω) (n : ℕ) : used (rule A N) g r₀ (fun q => (q.2 : ℝ)) n ω.1 ω.2 ≤ A.data g ω := by
  classical
  have t : ∀ k, (rule A N k (ω.1, run (rule A N) g r₀ ω.1 ω.2 k)).2 ≤ if k < A.batches g ω then A.batch k (A.known g ω k) else 0 := fun k => by
    rw [rule]
    by_cases go : ∀ j ≤ k, seen j (ω.1, run (rule A N) g r₀ ω.1 ω.2 k) ∈ goes A N j
    · have e : ∀ i ≤ k, seen i (ω.1, run (rule A N) g r₀ ω.1 ω.2 k) = A.known g ω i := fun i hi => by
        rw [seen_run g r₀ ω.1 ω.2 hi]
        exact run_eq A g r₀ N ω.1 ω.2 i fun l hl => by rw [← seen_run g r₀ ω.1 ω.2 (hl.le.trans hi)]; exact go l (hl.le.trans hi)
      have lt : k < A.batches g ω := not_le.mp fun le => (go _ le).1 (by rw [e _ le]; exact mem_stop h)
      simp only [ite_eq_left go, ite_eq_left lt, e k le_rfl, le_refl]
    · simp only [ite_eq_right go, Nat.zero_le]
  rw [used, ← Nat.cast_sum, Nat.cast_le, Method.data]
  refine (Finset.sum_le_sum fun k _ => t k).trans ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2

theorem used_bound (n : ℕ) : used (rule A N) g r₀ (fun q => (q.2 : ℝ)) n w ζ ≤ n * N := by
  have t : ∀ k ∈ Finset.range n, ((rule A N k (w, run (rule A N) g r₀ w ζ k)).2 : ℝ) ≤ N := fun k _ => by
    rw [rule, Nat.cast_le]
    dsimp only
    split_ifs with go
    · exact (go k le_rfl).2
    · exact N.zero_le
  simpa [used] using Finset.sum_le_card_nsmul _ _ _ t

end Runs

/-! ### The common step of the lower bounds -/

section Bound

open CostSequential (draws run used measurable_used used_nonneg)
open CostOracle (Informed)
open CostGaussian (every_center line)

variable {W E R Z P : Type*} [MeasurableSpace W] [MeasurableSpace P] [MeasurableSpace R] [MeasurableSpace Z] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The bound for all methods.** An answer to a question with `b` data has at most the information `b I` about a shift of the parameter
along `δ`. The parameter is known to lie in a set `C` that contains a line in the direction `δ`. If a method estimates `⟪w, m⟫` with a mean
squared error of at most `V` and uses on average at most `n` data, for every parameter `m` in `C`, then `⟪w, δ⟫² ≤ V I n`. -/
theorem lower_bound {ν : Measure Z} [IsProbabilityMeasure ν] {G : E → P × ℕ → Z → R} {δ : E} {Λ : ℝ → E → P × ℕ → Z → ℝ} {I : ℝ}
    (H : Informed ν G δ Λ (fun q => (q.2 : ℝ)) I) (A : Method W P R) (μ : Measure W) [IsProbabilityMeasure μ] {C : Set E} {c : E}
    (hC : ∀ t : ℝ, c + t • δ ∈ C) (w : E) {V : ℝ} (V0 : 0 ≤ V) {n : ℝ≥0} (stops : ∀ m ∈ C, ∀ᵐ ω ∂μ.prod (draws ν), A.Stops (G m) ω)
    (data : ∀ m ∈ C, ∫⁻ ω, (A.data (G m) ω : ℝ≥0∞) ∂μ.prod (draws ν) ≤ n)
    (error : ∀ m ∈ C, ∫⁻ ω, ENNReal.ofReal ((A.result (G m) ω - ⟪w, m⟫) ^ 2) ∂μ.prod (draws ν) ≤ ENNReal.ofReal V) :
    ⟪w, δ⟫ ^ 2 ≤ V * (I * n) := by
  have stops := fun t : ℝ => stops _ (hC t)
  have data := fun t : ℝ => data _ (hC t)
  have error := fun t : ℝ => error _ (hC t)
  have HL := line H c
  have mX : Measurable fun q : ℝ × (W × (ℕ → Z)) => A.result (G (c + q.1 • δ)) q.2 := result_meas (G := fun t : ℝ => G (c + t • δ)) HL.mG A
  obtain ⟨w₀⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure ν
  have r₀ : R := G c (A.point 0 (w₀, Fin.elim0), 0) z₀
  have ψ : ∀ t : ℝ, ⟪w, c + t • δ⟫ = ⟪w, c⟫ + t * ⟪w, δ⟫ := fun t => by rw [inner_add_right, real_inner_smul_right]
  simp only [ψ] at error
  have mR : ∀ t : ℝ, Measurable fun ω => A.result (G (c + t • δ)) ω - (⟪w, c⟫ + t * ⟪w, δ⟫) := fun t =>
    (mX.comp (measurable_const.prodMk measurable_id)).sub_const _
  refine every_center HL ⟪w, c⟫ ⟪w, δ⟫ (μ := μ) (rule_meas A) r₀ (B := fun n => n * n) (fun n t x ζ => used_bound r₀ n x ζ n) (ended_meas A)
    (T := fun _ => final A) (fun _ => final_meas A) (X := fun t => A.result (G (c + t • δ))) mX
    (fun n t x ζ => final_eq A _ r₀ n x ζ) (fun t => (stops t).mono fun ω h => ends r₀ h) (fun t => ?_) (fun t => ?_) fun t j => ?_
  · refine (memLp_two_iff_integrable_sq (mR t).aestronglyMeasurable).mpr ⟨((mR t).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
    exact (error t).trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) ((mR t).pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal V0 (error t)
  · have mu : Measurable fun ω : W × (ℕ → Z) => used (rule A j) (G (c + t • δ)) r₀ (fun q => (q.2 : ℝ)) j ω.1 ω.2 :=
      measurable_used (V := ℝ) (G := fun t : ℝ => G (c + t • δ)) HL.mG HL.mb (rule_meas A j) (measurable_const (a := t)) measurable_fst j
        fun i _ => (measurable_pi_apply i).comp measurable_snd
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => used_nonneg HL.b0 _ _ _) mu.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal n.2 ((lintegral_mono_ae ((stops t).mono fun ω h => ?_)).trans ((data t).trans_eq ?_))
    · rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (used_le r₀ j h j)
    · exact (ENNReal.ofReal_coe_nnreal).symm

/-- **The bound for a coordinate.** With a mean squared error of at most `1/k` for the coordinate along `e`, a method uses at least `k/I`
data on average. -/
theorem coordinate_bound {ν : Measure Z} [IsProbabilityMeasure ν] {G : E → P × ℕ → Z → R} {e : E} {Λ : ℝ → E → P × ℕ → Z → ℝ} {I : ℝ}
    (H : Informed ν G e Λ (fun q => (q.2 : ℝ)) I) (he : ‖e‖ = 1) (A : Method W P R) (μ : Measure W) [IsProbabilityMeasure μ] {C : Set E} {c : E}
    (hC : ∀ t : ℝ, c + t • e ∈ C) {k n : ℝ} (hk : 0 < k) (stops : ∀ m ∈ C, ∀ᵐ ω ∂μ.prod (draws ν), A.Stops (G m) ω)
    (data : ∀ m ∈ C, ∫⁻ ω, (A.data (G m) ω : ℝ≥0∞) ∂μ.prod (draws ν) ≤ ENNReal.ofReal n)
    (error : ∀ m ∈ C, ∫⁻ ω, ENNReal.ofReal ((A.result (G m) ω - ⟪e, m⟫) ^ 2) ∂μ.prod (draws ν) ≤ ENNReal.ofReal (1 / k)) : k / I ≤ n := by
  have key := lower_bound H A μ hC e (by positivity) (n := n.toNNReal) stops data error
  rw [real_inner_self_eq_norm_sq, he, one_pow, one_pow, one_div, ← div_eq_inv_mul, le_div_iff₀ hk, one_mul, Real.coe_toNNReal'] at key
  have I0 : 0 < I := (CostBayes.info_nonneg H).lt_of_ne fun h => by rw [← h, zero_mul] at key; exact absurd key (not_le.mpr hk)
  have n0 : 0 < n := by
    by_contra h
    rw [max_eq_right (not_lt.mp h), mul_zero] at key
    exact absurd key (not_le.mpr hk)
  rw [max_eq_left n0.le] at key
  rwa [div_le_iff₀' I0]

end Bound

end RTS.BatchBound
