import RTS.LargeData.ReferencePath.LargeDataDefs
import RTS.Langevin.GeneralTargets.CoupledRun

/-!
# Joining two couplings (paper: `thm:large-data`)

The run of the algorithm is close to the run of the reference chain with the same random numbers, and the reference chain has a coupling with its stationary law.
Here the two are joined.

* `glue`: a coupling of `a` with `b` and a coupling of `b` with `c` are the marginals of one law on triples.
* `glue_far`: so there is a coupling of `a` with `c` in which the end points are far apart only if one of the two parts is.
* `law_run`: the law of a run after `k` steps is the `k`-th power of the kernel of one step, applied to the law of the start.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped ENNReal

namespace RTS.BigWinGlue

open RateTransport RandomStep
open GrowRuns (run run_meas)
open GelRun (run_joint)
open CostSequential (draws next)

section glue

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {a b c : Measure Z} [IsProbabilityMeasure a] {P R : Measure (Z × Z)}

/-- **Two couplings with a common marginal** are the marginals of one law on triples. -/
theorem glue (hP : P ∈ Cpl a b) (hR : R ∈ Cpl b c) :
    ∃ M : Measure (Z × (Z × Z)), M.map (fun o => (o.1, o.2.1)) = P ∧ M.map (fun o => (o.2.1, o.2.2)) = R := by
  have pP : IsProbabilityMeasure P := cpl_prob hP
  have pb : IsProbabilityMeasure b := by rw [← hP.2]; exact (isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr pP
  have pR : IsProbabilityMeasure R := cpl_prob hR
  obtain ⟨P', hP'⟩ : ∃ P', P' = P.map Prod.swap := ⟨_, rfl⟩
  have pP' : IsProbabilityMeasure P' := by rw [hP']; exact (isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr pP
  have f1 : P'.fst = b := by
    rw [hP', Measure.fst, map_map measurable_fst measurable_swap]; exact hP.2
  have f2 : R.fst = b := hR.1
  have d1 : b ⊗ₘ P'.condKernel = P' := by rw [← f1]; exact disintegrate P' _
  have d2 : b ⊗ₘ R.condKernel = R := by rw [← f2]; exact disintegrate R _
  have m1 : Measurable fun o : Z × (Z × Z) => (o.2.1, (o.1, o.2.2)) := by fun_prop
  refine ⟨(b ⊗ₘ (P'.condKernel ×ₖ R.condKernel)).map fun o => (o.2.1, (o.1, o.2.2)), ?_, ?_⟩
  · rw [map_map (by fun_prop) m1]
    have e : (fun o : Z × (Z × Z) => (o.1, o.2.1)) ∘ (fun o : Z × (Z × Z) => (o.2.1, (o.1, o.2.2))) = Prod.swap ∘ Prod.map id Prod.fst := rfl
    rw [e, ← map_map measurable_swap (by fun_prop), ← compProd_map measurable_fst]
    have : (P'.condKernel ×ₖ R.condKernel).map Prod.fst = P'.condKernel := by rw [← Kernel.fst_eq]; exact Kernel.fst_prod _ _
    rw [this, d1, hP', map_map measurable_swap measurable_swap]
    exact map_id
  · rw [map_map (by fun_prop) m1]
    have e : (fun o : Z × (Z × Z) => (o.2.1, o.2.2)) ∘ (fun o : Z × (Z × Z) => (o.2.1, (o.1, o.2.2))) = Prod.map id Prod.snd := rfl
    rw [e, ← compProd_map measurable_snd]
    have : (P'.condKernel ×ₖ R.condKernel).map Prod.snd = R.condKernel := by rw [← Kernel.snd_eq]; exact Kernel.snd_prod _ _
    rw [this, d2]

/-- **A coupling of the ends.** If the ends can be in `U` only if the first part is in `S` or the second one in `T`, the probabilities add. -/
theorem glue_far (hP : P ∈ Cpl a b) (hR : R ∈ Cpl b c) {U S T : Set (Z × Z)} (mU : MeasurableSet U) (mS : MeasurableSet S) (mT : MeasurableSet T)
    (h : ∀ x y z, (x, z) ∈ U → (x, y) ∈ S ∨ (y, z) ∈ T) : ∃ Q ∈ Cpl a c, Q.real U ≤ P.real S + R.real T := by
  obtain ⟨M, h1, h2⟩ := glue hP hR
  have pP : IsProbabilityMeasure P := cpl_prob hP
  have n1 : Measurable fun o : Z × (Z × Z) => (o.1, o.2.1) := by fun_prop
  have n2 : Measurable fun o : Z × (Z × Z) => (o.2.1, o.2.2) := by fun_prop
  have n3 : Measurable fun o : Z × (Z × Z) => (o.1, o.2.2) := by fun_prop
  have pM : IsProbabilityMeasure M := by rw [← h1] at pP; exact (isProbabilityMeasure_map_iff n1.aemeasurable).mp pP
  refine ⟨M.map fun o => (o.1, o.2.2), ⟨?_, ?_⟩, ?_⟩
  · rw [map_map measurable_fst n3, ← hP.1, ← h1, map_map measurable_fst n1]; rfl
  · rw [map_map measurable_snd n3, ← hR.2, ← h2, map_map measurable_snd n2]; rfl
  · rw [← h1, ← h2, map_measureReal_apply n3 mU, map_measureReal_apply n1 mS, map_measureReal_apply n2 mT]
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    exact fun o ho => h o.1 o.2.1 o.2.2 ho

omit [StandardBorelSpace Z] [Nonempty Z] [IsProbabilityMeasure a] in
/-- The order of the two laws does not matter. -/
theorem cpl_swap (hP : P ∈ Cpl a b) : P.map Prod.swap ∈ Cpl b a := by
  refine ⟨?_, ?_⟩
  · rw [map_map measurable_fst measurable_swap]; exact hP.2
  · rw [map_map measurable_snd measurable_swap]; exact hP.1

end glue

section run

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ] {F F' : Z → W → Z}

/-- The mean of a function of the state after `k` steps, from a fixed start. -/
theorem lint_run (mF : Measurable fun q : Z × W => F q.1 q.2) (z : Z) (k : ℕ) : ∀ {f : Z → ℝ≥0∞}, Measurable f →
    ∫⁻ u, f (run F z u k) ∂draws ρ = ∫⁻ y, f y ∂(rk ρ (fun q : Z × W => F q.1 q.2) ^ k : Kernel Z Z) z := by
  have mk := rk_markov (ν := ρ) mF
  induction k with
  | zero => intro f mf; rw [lint_pow_zero _ mf]; simp [run]
  | succ k ih =>
    intro f mf
    have m1 : Measurable fun q : Z × W => f (F q.1 q.2) := mf.comp mF
    have e : ∀ y, ∫⁻ w, f (F y w) ∂ρ = ∫⁻ x, f x ∂rk ρ (fun q : Z × W => F q.1 q.2) y := fun y => by
      rw [rk_apply mF, lintegral_map mf (by fun_prop)]
    have := next (run_meas mF z k) m1 (ν := ρ)
    refine this.trans ?_
    simp only [e]
    refine (ih mf.lintegral_kernel).trans ?_
    rw [pow_succ']; exact (Kernel.lintegral_comp _ _ _ mf).symm

/-- **The law of a run** is a power of the kernel of one step. -/
theorem law_run (mF : Measurable fun q : Z × W => F q.1 q.2) (μ : Measure Z) [IsProbabilityMeasure μ] (k : ℕ) :
    (μ.prod (draws ρ)).map (fun o => run F o.1 o.2 k) = (rk ρ (fun q : Z × W => F q.1 q.2) ^ k : Kernel Z Z) ∘ₘ μ := by
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  have m := run_joint mF k
  rw [lintegral_map mf m, lint_comp _ _ mf]
  refine (lintegral_prod _ (mf.comp m).aemeasurable).trans ?_
  exact lintegral_congr fun z => lint_run mF z k mf

/-- Two runs with the same start and the same random numbers are a coupling of their laws. -/
theorem runs_cpl (mF : Measurable fun q : Z × W => F q.1 q.2) (mF' : Measurable fun q : Z × W => F' q.1 q.2) (μ : Measure Z) (k : ℕ) :
    (μ.prod (draws ρ)).map (fun o => (run F o.1 o.2 k, run F' o.1 o.2 k)) ∈
      Cpl ((μ.prod (draws ρ)).map fun o => run F o.1 o.2 k) ((μ.prod (draws ρ)).map fun o => run F' o.1 o.2 k) := by
  have m := run_joint mF k
  have m' := run_joint mF' k
  refine ⟨?_, ?_⟩
  · rw [map_map measurable_fst (m.prodMk m')]; rfl
  · rw [map_map measurable_snd (m.prodMk m')]; rfl

end run

end RTS.BigWinGlue
