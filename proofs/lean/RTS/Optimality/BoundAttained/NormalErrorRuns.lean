import RTS.Optimality.BoundAttained.NormalErrorKickFunction
import RTS.Accuracy.ErrorOfAverages.AlgorithmAsChain

/-!
# Runs of the algorithm with normal errors (paper: `thm:optimal`)

* `chain`: a run `RunG` of the algorithm with the step `h = e ^ 2` and errors of the size `c / e` is a Markov chain. Its kernel is the kernel `kern` of the kicks
  `gk₁`, `gk₂`, to which the averages theorem applies.
* `exists_run`: there is a run from every start law, on the space of the start and of a sequence of independent random numbers.
-/

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

namespace RTS.LamRun

open LamDefs LamNormCut TavgRun
open ReversibleChain (Chain)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] {γ κ c t e : ℝ} {s p : E → E} {A : E → E →L[ℝ] E}

/-- **A run is a Markov chain** with the kernel of the kicks. -/
theorem chain {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {p₀ : Measure (E × E)}
    {u : ℕ → Ω → ((J → E) × (J → E)) × E} {z : ℕ → Ω → E × E} (_e0 : 0 < e) (R : RunG Q ℱ (e ^ 2) γ κ (c / e) s p A t p₀ u z)
    (cs : Continuous s) (cp : Continuous p) (cA : Continuous A) :
    Chain Q ℱ (kern (noise J E) e (gk₁ κ c s p A t e) (gk₂ γ κ c s p A t e)) p₀ z := by
  have m₁ := (gk₁_cont (J := J) (κ := κ) (c := c) (t := t) (e := e) cs cp cA).measurable
  have m₂ := (gk₂_cont (J := J) (γ := γ) (κ := κ) (c := c) (t := t) (e := e) cs cp cA).measurable
  exact rec_chain (N := noise J E) (next_meas (e := e) m₁ m₂) (fun x => kern_apply (noise J E) m₁ m₂ x) R.start_meas R.start R.meas R.law
    R.fresh fun k o => (R.step k o).trans (gmove_eq γ κ c s p A t e (z k o) (u k o))

/-- **There is a run from every start law**, on the space of the start and of a sequence of independent random numbers. -/
theorem exists_run (h γ κ σ : ℝ) (s p : E → E) (A : E → E →L[ℝ] E) (t : ℝ) (p₀ : Measure (E × E)) [IsProbabilityMeasure p₀] :
    ∃ (Q : Measure ((E × E) × (ℕ → ((J → E) × (J → E)) × E))) (ℱ : Filtration ℕ inferInstance)
      (u : ℕ → (E × E) × (ℕ → ((J → E) × (J → E)) × E) → ((J → E) × (J → E)) × E)
      (z : ℕ → (E × E) × (ℕ → ((J → E) × (J → E)) × E) → E × E), IsProbabilityMeasure Q ∧ RunG Q ℱ h γ κ σ s p A t p₀ u z := by
  refine ⟨p₀.prod (CoordPath.seqL (noise J E)), pastF _ _, fun k q => q.2 k,
    fun k q => CoordPath.run (fun q => gmove h γ κ σ s p A t q.1 q.2) q.1 q.2 k, inferInstance, past_start, ?_, past_adapted, past_noise,
    past_indep p₀, fun k q => rfl⟩
  change (p₀.prod _).map Prod.fst = p₀
  rw [Measure.map_fst_prod, measure_univ, one_smul]

end RTS.LamRun
