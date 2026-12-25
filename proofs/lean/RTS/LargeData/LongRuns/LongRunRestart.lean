import RTS.LargeData.Window.JoinCouplings
import RTS.LargeData.ReferencePath.TwoRunMeans

/-!
# The last part of a long run (paper: `prop:long-runs`)

A run of `i + j` steps is a run of `j` steps that starts from the law of the state after `i` steps. If this law is close to another law `η`, then the run has almost the same end as
a run of `j` steps with the start `η`.

* `law_add`: the law after `i + j` steps;
* `restart`: a coupling for the start `η` gives a coupling for the long run;
* `trunc`: the start is replaced by a fixed point where it is large;
* `still`: a law that does not change in one step;
* `spread`: a probability law gives a small mass to the values above a large number;
* `late`: the end of a long run of the chain with the safeguard, from a coupling for the last `j` steps of the chain without it;
* `differ`: the runs of two chains differ with a small probability if this holds after a change of the start.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter
open scoped ENNReal

namespace RTS.BigLongRestart

open RateTransport RandomStep BigWinGlue
open GrowRuns (run run_meas)
open GelRun (run_joint)
open CostSequential (draws)

section restart

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ] {F : Z → W → Z}

/-- The law of the state after `i + j` steps is the law after `j` steps from the law after `i` steps. -/
theorem law_add (mF : Measurable fun q : Z × W => F q.1 q.2) (μ : Measure Z) [IsProbabilityMeasure μ] (i j : ℕ) :
    ((((μ.prod (draws ρ)).map fun o => run F o.1 o.2 i).prod (draws ρ)).map fun o => run F o.1 o.2 j) = (μ.prod (draws ρ)).map fun o => run F o.1 o.2 (i + j) := by
  have p : IsProbabilityMeasure ((μ.prod (draws ρ)).map fun o => run F o.1 o.2 i) := (isProbabilityMeasure_map_iff (run_joint mF i).aemeasurable).mpr inferInstance
  rw [law_run mF _ j, law_run mF μ i, law_run mF μ (i + j), Measure.comp_assoc, add_comm i j, pow_add]; rfl

variable [StandardBorelSpace Z] [Nonempty Z]

/-- **The last `j` steps of a long run.** The law of the state after `i` steps has a coupling with `η` in which the two states differ with probability at most `δ₁`. The state after
`j` steps from the start `η` has a coupling with `μs` in which the pair is in the set `U` with probability at most `δ₂`. Then the state after `i + j` steps has a coupling with `μs`
in which the pair is in `U` with probability at most `δ₁ + δ₂`. -/
theorem restart (mF : Measurable fun q : Z × W => F q.1 q.2) {μ η μs : Measure Z} [IsProbabilityMeasure μ] {i j : ℕ} {P₀ Q₂ : Measure (Z × Z)}
    (hP : P₀ ∈ Cpl ((μ.prod (draws ρ)).map fun o => run F o.1 o.2 i) η) {δ₁ δ₂ : ℝ} (h₁ : P₀.real {p | p.1 ≠ p.2} ≤ δ₁)
    (hQ : Q₂ ∈ Cpl ((η.prod (draws ρ)).map fun o => run F o.1 o.2 j) μs) {U : Set (Z × Z)} (mU : MeasurableSet U) (h₂ : Q₂.real U ≤ δ₂) :
    ∃ Q ∈ Cpl ((μ.prod (draws ρ)).map fun o => run F o.1 o.2 (i + j)) μs, Q.real U ≤ δ₁ + δ₂ := by
  have pi : IsProbabilityMeasure ((μ.prod (draws ρ)).map fun o => run F o.1 o.2 i) := (isProbabilityMeasure_map_iff (run_joint mF i).aemeasurable).mpr inferInstance
  have pk : IsProbabilityMeasure ((μ.prod (draws ρ)).map fun o => run F o.1 o.2 (i + j)) := (isProbabilityMeasure_map_iff (run_joint mF (i + j)).aemeasurable).mpr inferInstance
  have pP : IsProbabilityMeasure P₀ := cpl_prob hP
  have mj := run_joint mF j
  have m1 : Measurable fun o : (Z × Z) × (ℕ → W) => run F o.1.1 o.2 j := mj.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have m2 : Measurable fun o : (Z × Z) × (ℕ → W) => run F o.1.2 o.2 j := mj.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have mS : MeasurableSet {p : Z × Z | p.1 ≠ p.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁, Q₁ = (P₀.prod (draws ρ)).map fun o => (run F o.1.1 o.2 j, run F o.1.2 o.2 j) := ⟨_, rfl⟩
  have c₁ : Q₁ ∈ Cpl ((μ.prod (draws ρ)).map fun o => run F o.1 o.2 (i + j)) ((η.prod (draws ρ)).map fun o => run F o.1 o.2 j) := by
    constructor
    · rw [hQ₁, map_map measurable_fst (m1.prodMk m2), ← law_add mF μ i j, ← hP.1]
      have e : (P₀.map Prod.fst).prod (draws ρ) = (P₀.prod (draws ρ)).map (Prod.map Prod.fst id) := by
        rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id]
      rw [e, map_map mj (measurable_fst.prodMap measurable_id)]; rfl
    · rw [hQ₁, map_map measurable_snd (m1.prodMk m2), ← hP.2]
      have e : (P₀.map Prod.snd).prod (draws ρ) = (P₀.prod (draws ρ)).map (Prod.map Prod.snd id) := by
        rw [← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id]
      rw [e, map_map mj (measurable_snd.prodMap measurable_id)]; rfl
  have far : Q₁.real {p | p.1 ≠ p.2} ≤ δ₁ := by
    rw [hQ₁, map_measureReal_apply (m1.prodMk m2) mS]
    refine le_trans ?_ h₁
    have e : P₀.real {p | p.1 ≠ p.2} = (P₀.prod (draws ρ)).real (Prod.fst ⁻¹' {p : Z × Z | p.1 ≠ p.2}) := by
      have : (P₀.prod (draws ρ)).map Prod.fst = P₀ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
      rw [← map_measureReal_apply measurable_fst mS, this]
    rw [e]
    exact measureReal_mono fun o ho k => ho (by change run F o.1.1 o.2 j = run F o.1.2 o.2 j; rw [k])
  obtain ⟨Q, hQ', b⟩ := glue_far c₁ hQ mU mS mU (fun x y z h => by
    by_cases k : x = y
    · right; rw [← k]; exact h
    · left; exact k)
  exact ⟨Q, hQ', b.trans (add_le_add far h₂)⟩

end restart

section trunc

variable {Z : Type*}

open Classical in
/-- The state `z` if it is in the set `A`, and the point `z₀` otherwise. -/
noncomputable def trunc (A : Set Z) (z₀ z : Z) : Z := if z ∈ A then z else z₀

variable {A : Set Z} {z₀ : Z}

theorem trunc_mem (h0 : z₀ ∈ A) (z : Z) : trunc A z₀ z ∈ A := by
  by_cases h : z ∈ A
  · rw [trunc, if_pos h]; exact h
  · rw [trunc, if_neg h]; exact h0

theorem trunc_eq {z : Z} (h : z ∈ A) : trunc A z₀ z = z := if_pos h

theorem trunc_meas [MeasurableSpace Z] (mA : MeasurableSet A) : Measurable (trunc A z₀) := by
  classical
  exact Measurable.ite mA measurable_id measurable_const

end trunc

section late

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ] {F G : Z → W → Z}

/-- A law that does not change in one step does not change in `k` steps. -/
theorem still (mG : Measurable fun q : Z × W => G q.1 q.2) (μ : Measure Z) [IsProbabilityMeasure μ] (h : (μ.prod (draws ρ)).map (fun o => run G o.1 o.2 1) = μ) (k : ℕ) :
    (μ.prod (draws ρ)).map (fun o => run G o.1 o.2 k) = μ := by
  induction k with
  | zero =>
    have : (fun o : Z × (ℕ → W) => run G o.1 o.2 0) = Prod.fst := rfl
    rw [this, Measure.map_fst_prod, measure_univ, one_smul]
  | succ k ih => rw [add_comm k 1, ← law_add mG μ 1 k, h, ih]

/-- **A law gives a small mass to large values.** -/
theorem spread (μ : Measure Z) [IsProbabilityMeasure μ] {f : Z → ℝ} (mf : Measurable f) {δ : ℝ} (δ0 : 0 < δ) (R₀ : ℝ) : ∃ R, R₀ ≤ R ∧ μ.real {z | R < f z} ≤ δ := by
  have p : IsProbabilityMeasure (μ.map f) := (isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  obtain ⟨R, h1, h2⟩ := (((tendsto_cdf_atTop (μ.map f)).eventually (lt_mem_nhds (show 1 - δ < 1 by linarith))).and (eventually_ge_atTop R₀)).exists
  refine ⟨R, h2, ?_⟩
  rw [cdf_eq_real, map_measureReal_apply mf measurableSet_Iic] at h1
  have e : {z | R < f z} = (f ⁻¹' Set.Iic R)ᶜ := by ext z; simp
  rw [e, probReal_compl_eq_one_sub (mf measurableSet_Iic)]
  linarith

variable [StandardBorelSpace Z] [Nonempty Z]

/-- **The end of a long run of the chain `G`.** The map `t` changes the start with probability at most `δ₁`. Let `η` be the law of `G` after `i` steps from the changed start. In `j`
steps from `η` the runs of `F` and `G` differ with probability at most `δ₂`. The state of `F` after `j` steps from `η` has a coupling with `μs` in which the pair is in the set `U`
with probability at most `δ₃`. Then the state of `G` after `i + j` steps has a coupling with `μs` in which the pair is in `U` with probability at most `δ₁ + (δ₂ + δ₃)`. -/
theorem late (mF : Measurable fun q : Z × W => F q.1 q.2) (mG : Measurable fun q : Z × W => G q.1 q.2) {μ μs : Measure Z} [IsProbabilityMeasure μ] {t : Z → Z}
    (mt : Measurable t) {i j : ℕ} {δ₁ δ₂ δ₃ : ℝ} (h₁ : μ.real {z | t z ≠ z} ≤ δ₁)
    (h₂ : (((μ.prod (draws ρ)).map fun o => run G (t o.1) o.2 i).prod (draws ρ)).real {o | run F o.1 o.2 j ≠ run G o.1 o.2 j} ≤ δ₂) {Q₂ : Measure (Z × Z)}
    (hQ : Q₂ ∈ Cpl ((((μ.prod (draws ρ)).map fun o => run G (t o.1) o.2 i).prod (draws ρ)).map fun o => run F o.1 o.2 j) μs) {U : Set (Z × Z)} (mU : MeasurableSet U)
    (h₃ : Q₂.real U ≤ δ₃) : ∃ Q ∈ Cpl ((μ.prod (draws ρ)).map fun o => run G o.1 o.2 (i + j)) μs, Q.real U ≤ δ₁ + (δ₂ + δ₃) := by
  have m1 : Measurable fun o : Z × (ℕ → W) => run G (t o.1) o.2 i := BigIter.run_meas2 mG mt i
  have m2 : Measurable fun o : Z × (ℕ → W) => run G o.1 o.2 i := run_joint mG i
  have mS : MeasurableSet {p : Z × Z | p.1 ≠ p.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  obtain ⟨η, hη⟩ : ∃ η, η = (μ.prod (draws ρ)).map fun o => run G (t o.1) o.2 i := ⟨_, rfl⟩
  have pη : IsProbabilityMeasure η := by rw [hη]; exact (isProbabilityMeasure_map_iff m1.aemeasurable).mpr inferInstance
  rw [← hη] at h₂ hQ
  -- the changed start
  have c₁ : (μ.prod (draws ρ)).map (fun o => (run G o.1 o.2 i, run G (t o.1) o.2 i)) ∈ Cpl ((μ.prod (draws ρ)).map fun o => run G o.1 o.2 i) η := by
    refine ⟨?_, ?_⟩
    · rw [map_map measurable_fst (m2.prodMk m1)]; rfl
    · rw [map_map measurable_snd (m2.prodMk m1), hη]; rfl
  have f₁ : ((μ.prod (draws ρ)).map fun o => (run G o.1 o.2 i, run G (t o.1) o.2 i)).real {p | p.1 ≠ p.2} ≤ δ₁ := by
    rw [map_measureReal_apply (m2.prodMk m1) mS]
    refine le_trans ?_ h₁
    have mt' : MeasurableSet {z | t z ≠ z} := (measurableSet_eq_fun mt measurable_id).compl
    have e : μ.real {z | t z ≠ z} = (μ.prod (draws ρ)).real (Prod.fst ⁻¹' {z | t z ≠ z}) := by
      have : (μ.prod (draws ρ)).map Prod.fst = μ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
      rw [← map_measureReal_apply measurable_fst mt', this]
    rw [e]
    exact measureReal_mono fun o ho k => ho (by change run G o.1 o.2 i = run G (t o.1) o.2 i; rw [k])
  -- the last steps
  have mj : Measurable fun o : Z × (ℕ → W) => (run G o.1 o.2 j, run F o.1 o.2 j) := (run_joint mG j).prodMk (run_joint mF j)
  have pj : IsProbabilityMeasure ((η.prod (draws ρ)).map fun o => run G o.1 o.2 j) := (isProbabilityMeasure_map_iff (run_joint mG j).aemeasurable).mpr inferInstance
  have f₂ : ((η.prod (draws ρ)).map fun o => (run G o.1 o.2 j, run F o.1 o.2 j)).real {p | p.1 ≠ p.2} ≤ δ₂ := by
    rw [map_measureReal_apply mj mS]
    refine le_trans (measureReal_mono ?_) h₂
    exact fun o ho k => ho k.symm
  obtain ⟨Q₃, hQ₃, b⟩ := glue_far (runs_cpl mG mF η j) hQ mU mS mU (fun x y z h => by
    by_cases k : x = y
    · right; rw [← k]; exact h
    · left; exact k)
  exact restart mG c₁ f₁ hQ₃ mU (b.trans (add_le_add f₂ h₃))

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- **Two chains with the same random numbers.** The map `t` changes the start with probability at most `δ₁`. From the changed start the two runs of `k` steps differ with probability
at most `δ₂`. Then they differ from the start itself with probability at most `δ₁ + δ₂`. -/
theorem differ {μ : Measure Z} [IsProbabilityMeasure μ] {t : Z → Z} {k : ℕ} {δ₁ δ₂ : ℝ} (h₁ : μ.real {z | t z ≠ z} ≤ δ₁)
    (h₂ : (μ.prod (draws ρ)).real {o | run F (t o.1) o.2 k ≠ run G (t o.1) o.2 k} ≤ δ₂) : (μ.prod (draws ρ)).real {o | run F o.1 o.2 k ≠ run G o.1 o.2 k} ≤ δ₁ + δ₂ := by
  have e : (μ.prod (draws ρ)).real (Prod.fst ⁻¹' {z | t z ≠ z}) = μ.real {z | t z ≠ z} := by
    have : Prod.fst ⁻¹' {z | t z ≠ z} = {z | t z ≠ z} ×ˢ (Set.univ : Set (ℕ → W)) := by ext o; simp
    rw [this, measureReal_prod_prod]; simp
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le (Prod.fst ⁻¹' {z | t z ≠ z}) {o | run F (t o.1) o.2 k ≠ run G (t o.1) o.2 k}).trans (add_le_add (e.le.trans h₁) h₂))
  intro o ho
  by_cases c : t o.1 = o.1
  · right
    change run F (t o.1) o.2 k ≠ run G (t o.1) o.2 k
    rw [c]; exact ho
  · left; exact c

end late

end RTS.BigLongRestart
