import RTS.LargeData.CostLargeData.SumSecondMoment
import RTS.Cost.CostLaw.CostTwoHalves
import RTS.LargeData.GaussianRates.AlgorithmRateHypotheses

/-!
# The cost of an average as a mean over runs (paper: `cor:ld-cost`)

`CostHalves.cost` is defined by the laws of the state together with the running sum of the positions. Here these laws are written as laws of runs with independent batches and refresh
vectors. So the cost of the average of the first `k` positions is a mean over the same random numbers that drive the algorithm.

* `nxt_rk`, `law_run3`: the laws of a random recursion with finitely many maps and a Gaussian vector are the laws of a run.
* `run_add`: a run of the state with its running sum.
* `Fg`, `Fg_meas`, `Fg_eq`: one step of the algorithm on a Gaussian target, as a function of the state and of the random numbers.
* `cost_path`: the cost of the average of the first `k` positions as a mean over runs.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCostLaw

open RandomStep RateTransport
open GrowRuns (run)
open GelRun (run_joint)
open BigWinGlue (law_run)
open CostSequential (draws)
open CutSharp (pp nv algo2_eq)
open BatchVar (pr av)
open GsrPair (Gm Gm_meas lint_batch mass pow_succ_comp)
open GsrStep (Kg)
open CostHalves (run2 law3)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section general

variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] {p : B → ℝ} {ν : Measure B} [IsProbabilityMeasure ν]
variable {st : B → ((E × E) × E) × E → (E × E) × E}

omit [FiniteDimensional ℝ E] in
/-- The random map of one step. The random numbers are the batch and the refresh vector. -/
theorem step_meas (ms : ∀ b, Measurable (st b)) : Measurable fun q : ((E × E) × E) × (B × E) => st q.2.1 (q.1, q.2.2) := by
  have : Measurable fun o : B × (((E × E) × E) × E) => st o.1 o.2 := measurable_from_prod_countable_right fun b => ms b
  exact this.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

/-- One step of the law is the kernel of the random map. -/
theorem nxt_rk (hν : ∀ b, ν.real {b} = p b) (ms : ∀ b, Measurable (st b)) (X : Measure ((E × E) × E)) [SFinite X] :
    CostLinear.nxt p st X = rk (ν.prod (stdGaussian E)) (fun q : ((E × E) × E) × (B × E) => st q.2.1 (q.1, q.2.2)) ∘ₘ X := by
  have mG := step_meas ms
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  rw [CostLinear.nxt, lintegral_finsetSum_measure, lint_comp _ _ mf]
  have k : ∀ z, ∫⁻ y, f y ∂rk (ν.prod (stdGaussian E)) (fun q : ((E × E) × E) × (B × E) => st q.2.1 (q.1, q.2.2)) z =
      ∑ b, ν {b} * ∫⁻ x, f (st b (z, x)) ∂stdGaussian E := fun z => by
    rw [lint_rk mG mf]
    exact lint_batch (f := fun o => f (st o.1 (z, o.2))) (mf.comp (mG.comp measurable_prodMk_left))
  have mb : ∀ b, Measurable fun o : ((E × E) × E) × E => f (st b o) := fun b => mf.comp (ms b)
  simp only [k]
  rw [lintegral_finsetSum _ fun b _ => ((mb b).lintegral_prod_right').const_mul _]
  refine sum_congr rfl fun b _ => ?_
  rw [lintegral_smul_measure, lintegral_map mf (ms b), lintegral_prod _ (mb b).aemeasurable, lintegral_const_mul _ (mb b).lintegral_prod_right', mass hν, smul_eq_mul]

/-- **The laws of the recursion are the laws of a run.** -/
theorem law_run3 (hν : ∀ b, ν.real {b} = p b) (ms : ∀ b, Measurable (st b)) (X : Measure ((E × E) × E)) [IsProbabilityMeasure X] (k : ℕ) :
    CostLinear.law p st X k = (X.prod (draws (ν.prod (stdGaussian E)))).map fun o => run (fun s (w : B × E) => st w.1 (s, w.2)) o.1 o.2 k := by
  have mG := step_meas ms
  have mk := rk_markov (ν := ν.prod (stdGaussian E)) mG
  rw [law_run (F := fun s (w : B × E) => st w.1 (s, w.2)) mG]
  induction k with
  | zero => rw [pow_zero]; exact Measure.id_comp.symm
  | succ k ih =>
    have := pow_markov (rk (ν.prod (stdGaussian E)) fun q : ((E × E) × E) × (B × E) => st q.2.1 (q.1, q.2.2)) k
    rw [pow_succ_comp, ← ih, CostLinear.law_succ, ih, nxt_rk hν ms]

end general

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- The run of a state together with the sum of the centered positions after each step. -/
theorem run_add {W : Type*} {F : E × E → W → E × E} {m : E} (z : E × E) (a : E) (u : ℕ → W) (k : ℕ) :
    run (fun (s : (E × E) × E) w => (F s.1 w, s.2 + ((F s.1 w).1 - m))) (z, a) u k = (run F z u k, a + ∑ j ∈ range k, ((run F z u (j + 1)).1 - m)) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run, ih, sum_range_succ, ← add_assoc]; rfl

section algorithm

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H I : E →L[ℝ] E} {m : E} {h γ : ℝ}

/-- One step of the algorithm for the target `N(m, H⁻¹)` and the errors `ξ i` of the scores. The random numbers are the two halves of the batch and the refresh vector. -/
noncomputable def Fg (ξ : ι → E) (H : E →L[ℝ] E) (m : E) (h γ : ℝ) (z : E × E) (o : ((J → ι) × (J → ι)) × E) : E × E :=
  RateAlgo.step (fun y => -H (y - m)) (fun i _ => ξ i) h γ (z, o)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The step in terms of the damping matrices and of the errors of the batch. -/
theorem Fg_eq (hN : 2 ≤ Fintype.card J) : (fun q : (E × E) × (((J → ι) × (J → ι)) × E) => Fg ξ H m h γ q.1 q.2) =
    Gm (Kg J ξ h) H (nv (av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) := funext fun o => algo2_eq hN o.2.1 o.1.1 o.1.2 o.2.2

variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]

theorem Fg_meas (hN : 2 ≤ Fintype.card J) : Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => Fg ξ H m h γ q.1 q.2 := by
  rw [Fg_eq hN]; exact Gm_meas

variable {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- **The cost of the average of the first `k` positions**, as a mean over runs from the start `μ`. -/
theorem cost_path (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (μ : Measure (E × E)) [IsProbabilityMeasure μ] (u : E) {k : ℕ} (k0 : 0 < k) :
    CostHalves.cost false J w ξ (3 / 2) H I m h γ (μ.prod (dirac 0)) u k = 2 * Fintype.card J *
      ((∫ o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E), (∑ j ∈ range k, ⟪u, (run (Fg ξ H m h γ) o.1 o.2 (j + 1)).1 - m⟫) ^ 2 ∂μ.prod (draws (ν.prod (stdGaussian E)))) / k) / ⟪u, I u⟫ := by
  have mF := Fg_meas (ξ := ξ) (H := H) (m := m) (h := h) (γ := γ) hN
  have k1 : (k : ℝ) ≠ 0 := by exact_mod_cast k0.ne'
  obtain ⟨st, hst⟩ : ∃ st : (J → ι) × (J → ι) → ((E × E) × E) × E → (E × E) × E, st = run2 false ξ (3 / 2) H m h γ := ⟨_, rfl⟩
  have e1 : ∀ b x, st b x = (Fg ξ H m h γ x.1.1 (b, x.2), x.1.2 + ((Fg ξ H m h γ x.1.1 (b, x.2)).1 - m)) := fun b x => by rw [hst]; rfl
  have ms : ∀ b, Measurable (st b) := fun b => by
    have a : Measurable fun x : ((E × E) × E) × E => Fg ξ H m h γ x.1.1 (b, x.2) :=
      mF.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
    have : st b = fun x => (Fg ξ H m h γ x.1.1 (b, x.2), x.1.2 + ((Fg ξ H m h γ x.1.1 (b, x.2)).1 - m)) := funext fun x => e1 b x
    rw [this]
    exact a.prodMk (measurable_fst.snd.add (a.fst.sub_const m))
  have e2 : (fun s (o : ((J → ι) × (J → ι)) × E) => st o.1 (s, o.2)) = fun (s : (E × E) × E) o => (Fg ξ H m h γ s.1 o, s.2 + ((Fg ξ H m h γ s.1 o).1 - m)) :=
    funext fun s => funext fun o => e1 o.1 (s, o.2)
  have mj : ∀ j, Measurable fun o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) => run (Fg ξ H m h γ) o.1 o.2 j := run_joint mF
  have mR := run_joint (F := fun s (o : ((J → ι) × (J → ι)) × E) => st o.1 (s, o.2)) (step_meas ms) k
  have m0 : Measurable fun x : (E × E) × E => ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 := (by fun_prop : Continuous fun x : (E × E) × E => ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2).measurable
  have main : ∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂law3 false J w ξ (3 / 2) H m h γ (μ.prod (dirac 0)) k =
      ∫ o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E), (k : ℝ)⁻¹ ^ 2 * (∑ j ∈ range k, ⟪u, (run (Fg ξ H m h γ) o.1 o.2 (j + 1)).1 - m⟫) ^ 2 ∂μ.prod (draws (ν.prod (stdGaussian E))) := by
    rw [law3, ← hst, law_run3 hν ms, integral_map mR.aemeasurable m0.aestronglyMeasurable, e2]
    have s : (μ.prod (dirac (0 : E))).prod (draws (ν.prod (stdGaussian E))) = (μ.prod (draws (ν.prod (stdGaussian E)))).map
        fun o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) => ((o.1, (0 : E)), o.2) := by
      have a : μ.prod (dirac (0 : E)) = μ.map fun z => (z, (0 : E)) := prod_dirac 0
      rw [a]
      have := Measure.map_prod_map μ (draws (ν.prod (stdGaussian E))) (f := fun z : E × E => (z, (0 : E))) (g := id) (by fun_prop) measurable_id
      rw [Measure.map_id] at this
      rw [this]; rfl
    rw [e2] at mR
    have mi : Measurable fun o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) => ((o.1, (0 : E)), o.2) := by fun_prop
    rw [s]
    refine (integral_map (φ := fun o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) => ((o.1, (0 : E)), o.2)) mi.aemeasurable (m0.comp mR).aestronglyMeasurable).trans ?_
    refine integral_congr_ae (.of_forall fun o => ?_)
    simp only [Function.comp]
    rw [run_add, zero_add, real_inner_smul_right, inner_sum]; ring
  rw [CostHalves.cost, main, integral_const_mul]
  field_simp

end algorithm

end RTS.BigCostLaw
