import RTS.Concentration.Coordinates.KrylovBogoliubov

/-!
# Means along a chain from a fixed state (paper: `thm:chain-times`)

The chain is `s_{n+1} = Φ(s_n, ω_n)` with independent `ω_n` of law `N`, as in `CoordPath`. `map_run` is the Markov property
from a fixed state: the state at time `m` and the noise after `m` are independent. `lint_step` and `int_split` are the forms
used for the decay of `E[X_k | s_0]`, and `stat_pair` is the stationarity of pairs of observables under a stationary law.
-/

open MeasureTheory Measure Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace RTS.IatPath

open CoordPath CoordExist

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} [IsProbabilityMeasure N]

/-- The noise after time `m`. -/
def shift (m : ℕ) (ω : ℕ → Ω) (n : ℕ) : Ω := ω (n + m)

theorem measurable_shift (m : ℕ) : Measurable (shift (Ω := Ω) m) :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (n + m)

theorem measurable_from (hΦ : Measurable Φ) (s : S) (m : ℕ) : Measurable fun ω : ℕ → Ω => run Φ s ω m :=
  (measurable_run hΦ m).comp measurable_prodMk_left

/-- **Markov property.** From a fixed state the state at time `m` and the later noise are independent. -/
theorem map_run (hΦ : Measurable Φ) (s : S) (m : ℕ) :
    (seqL N).map (fun ω => (run Φ s ω m, shift m ω)) = ((law Φ N)^[m] (dirac s)).prod (seqL N) := by
  have h := iter_law (N := N) (μ := dirac s) hΦ m
  rw [Measure.dirac_prod, Measure.map_map ((measurable_adv hΦ).iterate m) measurable_prodMk_left] at h
  rw [← h]
  congr 1
  funext ω
  rw [Function.comp_apply, adv_iter]
  rfl

theorem map_state (hΦ : Measurable Φ) (s : S) (m : ℕ) :
    (seqL N).map (fun ω => run Φ s ω m) = (law Φ N)^[m] (dirac s) := by
  have p := prob_iter (N := N) (μ := dirac s) hΦ m
  have h := congrArg (Measure.map Prod.fst) (map_run (N := N) hΦ s m)
  rw [Measure.map_map measurable_fst ((measurable_from hΦ s m).prodMk (measurable_shift m)), Measure.map_fst_prod, measure_univ,
    one_smul] at h
  exact h

/-- Iterates of the one-step operator are means along the chain. -/
theorem lint_run (hΦ : Measurable Φ) (s : S) {f : S → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    ∫⁻ ω, f (run Φ s ω m) ∂seqL N = (Op Φ N)^[m] f s := by
  rw [← lintegral_dirac' s (measurable_Op_iter (N := N) hΦ hf m), ← lint_iter hΦ hf m, ← map_state hΦ s m,
    lintegral_map hf (measurable_from hΦ s m)]

/-- One more step. -/
theorem lint_step (hΦ : Measurable Φ) (s : S) {f : S → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    ∫⁻ ω, f (run Φ s ω (m + 1)) ∂seqL N = ∫⁻ ω, Op Φ N f (run Φ s ω m) ∂seqL N := by
  rw [lint_run hΦ s hf, lint_run hΦ s (measurable_Op hΦ hf), Function.iterate_succ_apply]

/-- `m` steps, then `j` steps. -/
theorem lint_add (hΦ : Measurable Φ) (s : S) {f : S → ℝ≥0∞} (hf : Measurable f) (m j : ℕ) :
    ∫⁻ ω, f (run Φ s ω (m + j)) ∂seqL N = ∫⁻ ω, (Op Φ N)^[j] f (run Φ s ω m) ∂seqL N := by
  rw [lint_run hΦ s hf, lint_run hΦ s (measurable_Op_iter hΦ hf j), Function.iterate_add_apply]

/-- The mean of a function of the state at time `m` and of the later noise. -/
theorem int_split {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hΦ : Measurable Φ) (s : S) (m : ℕ)
    {F : S × (ℕ → Ω) → G} (mF : StronglyMeasurable F) (iF : Integrable (fun ω => F (run Φ s ω m, shift m ω)) (seqL N)) :
    ∫ ω, F (run Φ s ω m, shift m ω) ∂seqL N = ∫ ω, ∫ ω', F (run Φ s ω m, ω') ∂seqL N ∂seqL N := by
  have p := prob_iter (N := N) (μ := dirac s) hΦ m
  have mp : Measurable fun ω : ℕ → Ω => (run Φ s ω m, shift m ω) := (measurable_from hΦ s m).prodMk (measurable_shift m)
  have i2 : Integrable F (((law Φ N)^[m] (dirac s)).prod (seqL N)) := by
    rw [← map_run hΦ s m]
    exact (integrable_map_measure mF.aestronglyMeasurable mp.aemeasurable).mpr iF
  rw [← integral_map (φ := fun ω => (run Φ s ω m, shift m ω)) mp.aemeasurable mF.aestronglyMeasurable, map_run hΦ s m,
    integral_prod _ i2, ← map_state hΦ s m,
    integral_map (measurable_from hΦ s m).aemeasurable (mF.integral_prod_right'.aestronglyMeasurable)]

/-- Under a stationary law the state at time `m` with the later noise has the law of the start. -/
theorem stat_shift (hΦ : Measurable Φ) {μ : Measure S} [IsProbabilityMeasure μ] (hμ : Stat Φ N μ) (m : ℕ) :
    (μ.prod (seqL N)).map (fun p => (run Φ p.1 p.2 m, shift m p.2)) = μ.prod (seqL N) := by
  have h := iter_law (N := N) (μ := μ) hΦ m
  rw [hμ.iter] at h
  conv_rhs => rw [← h]
  congr 1
  funext p
  rw [adv_iter]
  rfl

theorem measurable_pair (hΦ : Measurable Φ) (m : ℕ) : Measurable fun p : S × (ℕ → Ω) => (run Φ p.1 p.2 m, shift m p.2) :=
  (measurable_run hΦ m).prodMk ((measurable_shift m).comp measurable_snd)

/-- **Stationarity of pairs**: the means of functions of the states at the times `m` and `m + k` do not depend on `m`. -/
theorem stat_pair {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hΦ : Measurable Φ) {μ : Measure S}
    [IsProbabilityMeasure μ] (hμ : Stat Φ N μ) {f : S × S → G} (mf : StronglyMeasurable f) (m k : ℕ) :
    ∫ p, f (run Φ p.1 p.2 m, run Φ p.1 p.2 (m + k)) ∂μ.prod (seqL N) = ∫ p, f (p.1, run Φ p.1 p.2 k) ∂μ.prod (seqL N) := by
  have mg : StronglyMeasurable fun p : S × (ℕ → Ω) => f (p.1, run Φ p.1 p.2 k) :=
    mf.comp_measurable (measurable_fst.prodMk (measurable_run hΦ k))
  conv_rhs => rw [← stat_shift hΦ hμ m]
  rw [integral_map (measurable_pair hΦ m).aemeasurable mg.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [run_add]
  rfl

/-- The same for the state at one time. -/
theorem stat_one {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hΦ : Measurable Φ) {μ : Measure S}
    [IsProbabilityMeasure μ] (hμ : Stat Φ N μ) {f : S → G} (mf : StronglyMeasurable f) (m : ℕ) :
    ∫ p, f (run Φ p.1 p.2 m) ∂μ.prod (seqL N) = ∫ s, f s ∂μ := by
  have h := stat_pair hΦ hμ (f := fun q : S × S => f q.1) (mf.comp_measurable measurable_fst) m 0
  refine h.trans ?_
  have e := integral_map (μ := μ.prod (seqL N)) (φ := Prod.fst) measurable_fst.aemeasurable
    (f := f) mf.aestronglyMeasurable
  rw [Measure.map_fst_prod, measure_univ, one_smul] at e
  exact e.symm

/-- Integrability at a later time under a stationary law. -/
theorem stat_integrable {G : Type*} [NormedAddCommGroup G] (hΦ : Measurable Φ) {μ : Measure S}
    [IsProbabilityMeasure μ] (hμ : Stat Φ N μ) {f : S → G} (mf : StronglyMeasurable f) (hf : Integrable f μ) (m : ℕ) :
    Integrable (fun p : S × (ℕ → Ω) => f (run Φ p.1 p.2 m)) (μ.prod (seqL N)) := by
  have h : (μ.prod (seqL N)).map (fun p => run Φ p.1 p.2 m) = μ := by
    have := congrArg (Measure.map Prod.fst) (stat_shift (N := N) hΦ hμ m)
    rw [Measure.map_map measurable_fst (measurable_pair hΦ m), Measure.map_fst_prod, measure_univ, one_smul] at this
    exact this
  have k : Integrable f ((μ.prod (seqL N)).map fun p => run Φ p.1 p.2 m) := by rwa [h]
  exact (integrable_map_measure mf.aestronglyMeasurable (measurable_run hΦ m).aemeasurable).mp k

end RTS.IatPath
