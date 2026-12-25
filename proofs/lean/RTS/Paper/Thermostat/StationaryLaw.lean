import RTS.Paper.Thermostat.Lemmas
import RTS.Models.ModelAlgorithm.CheckedStationaryLaw
import RTS.Models.ModelAlgorithm.ModelDataScores
import RTS.Models.PoissonModels.ModelTargetIntegrals
import RTS.Models.Posteriors.ModelTools

/-!
# Stationary distributions and bias: common definitions of the statements in `sec:bias` and `app:bias`

**Definitions.** `OnlyStationary` says that a chain has exactly one stationary distribution. `BiasSecond` is the equation
`E_{μ_h} f = E_π f + h² b + O(h³)`. `ExponentialGrowth` is the class of functions in Theorem 4.

**Technical part.** The front files describe a chain by its step and by independent random numbers, and the archive uses Markov kernels.
`stationary_iff` connects the two. The other lemmas connect the smooth functions of the paper with the classes of functions in the archive.
No statement of the paper stands here.
-/

open MeasureTheory Measure ProbabilityTheory Finset
open Real (exp)
open scoped RealInnerProductSpace ContDiff

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **`μ` is the only stationary distribution** of the chain with the step `F`, if the random numbers of a step have the distribution
`ρ`. -/
def OnlyStationary {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] (F : S → U → S) (ρ : Measure U) (μ : Measure S) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ ν : Measure S, IsProbabilityMeasure ν → (Stationary F ρ ν ↔ ν = μ)

/-- **A bias of second order.** `E_{μ_h} f = E_π f + h² b + O(h³)` for a function `f` of the position, the distributions `μ h` of the
state, and the steps `h ∈ (0, h₁]`. The means under `μ h` exist. The number `b` is determined by this property. -/
def BiasSecond [MeasurableSpace E] (μ : ℝ → Measure (State E)) (h₁ : ℝ) (π : Measure E) (f : E → ℝ) (b : ℝ) : Prop :=
  ∃ C : ℝ, ∀ h, 0 < h → h ≤ h₁ → Integrable (fun z => f z.1) (μ h) ∧ |∫ z, f z.1 ∂μ h - (∫ x, f x ∂π + h ^ 2 * b)| ≤ C * h ^ 3

/-- `f` is smooth and grows, together with all its derivatives, at most exponentially. -/
def ExponentialGrowth (f : E → ℝ) : Prop := ContDiff ℝ ∞ f ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C * exp (C * ‖x‖)

section Bridge

omit [InnerProductSpace ℝ E] in
/-- A stationary distribution in two forms. -/
theorem stationary_iff [MeasurableSpace E] {U : Type*} [MeasurableSpace U] {T : E × E → U → E × E}
    (mT : Measurable fun q : (E × E) × U => T q.1 q.2) {ρ : Measure U} [IsProbabilityMeasure ρ] {k : Kernel (E × E) (E × E)}
    (hk : ∀ z, k z = ρ.map (T z)) {μ : Measure (E × E)} : Stationary T ρ μ ↔ StepBias.Stat {0} k μ := by
  rw [MdlRunLaw.stat_bind, show k ∘ₘ μ = (μ.prod ρ).map fun q => T q.1 q.2 from Measure.ext fun A mA => ?_]
  · exact Iff.rfl
  rw [Measure.bind_apply mA k.aemeasurable, Measure.map_apply mT mA, Measure.prod_apply (mT mA)]
  exact lintegral_congr fun z => by
    have m : Measurable (T z) := mT.comp measurable_prodMk_left
    rw [hk, Measure.map_apply m mA]; rfl

/-- If the loss grows at least quadratically, a function with exponential growth belongs to the test functions of the archive. -/
theorem ExponentialGrowth.test {L : E → ℝ} (one : ∀ x, 1 ≤ L x) {ρ C : ℝ} (ρ0 : 0 < ρ) (low : ∀ x, ρ * ‖x‖ ^ 2 ≤ L x + C) {f : E → ℝ}
    (hf : ExponentialGrowth f) : StepExpansion.Test (MdlDefs.Nm L) {0} fun z : E × E => f z.1 := by
  refine ⟨MdlRunBatch.sc_fst one hf.1 fun k θ θ0 => ?_, fun u hu z => ?_⟩
  · obtain ⟨D, hD⟩ := hf.2 k
    obtain ⟨A, _, hA⟩ := MdlNetBase.Sl.exp_of_sq (V := L) (u := fun x : E => ‖x‖) ρ0 low D θ θ0
    refine ⟨|D| * A, fun x => (hD x).trans ?_⟩
    calc D * exp (D * ‖x‖) ≤ |D| * exp (D * ‖x‖) := mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le
      _ ≤ |D| * (A * exp (θ * L x)) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hA x)) (abs_nonneg D)
      _ = _ := by ring
  · rw [Set.mem_singleton_iff.mp hu]; exact congrArg f (add_zero z.1)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Test functions of the position are integrable under the target. -/
theorem test_integrable {L : E → ℝ} {F : E → E} (M : MdlDefs.Model L F) {f : E → ℝ}
    (hf : StepExpansion.Test (MdlDefs.Nm L) {0} fun z : E × E => f z.1) : Integrable f (volume.tilted fun x => -L x) := by
  have p := MdlCutLaw.prob_pos M
  have i : Integrable (fun z : E × E => f z.1) ((volume.tilted fun x => -L x).prod (stdGaussian E)) := MdlCutLaw.sc_int M hf.1
  have c : Continuous f := hf.1.1.continuous.comp (Continuous.prodMk_left (0 : E))
  have m : ((volume.tilted fun x => -L x).prod (stdGaussian E)).map Prod.fst = volume.tilted fun x => -L x := by
    rw [Measure.map_fst_prod]; simp
  rw [← m]
  exact (integrable_map_measure c.aestronglyMeasurable measurable_fst.aemeasurable).mpr i

end Bridge

end RTS.Paper.Thermostat
