import RTS.LargeData.ReferencePath.LargeDataDefs
import RTS.LargeData.WarmUp.WarmUpTheorem

/-!
# Large data sets: the conclusion about the stationary law (paper: `thm:large-data`)

`Win` is the conclusion of `BigWin.window` and of `BigWarm.main`: the reference chain has exactly one stationary law, whose mean is the mode and whose covariance is
known up to two factors, and between `T₀ N` and `T N` steps the state of the algorithm is close to a draw from this law.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigWin

open BigDefs GrowRuns
open RateTransport (Cpl)
open NoiseLimit (Fin2)
open GsrMain (Pg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]

/-- **Closeness to the stationary law** for a data set `g` with `N` data, the step `h`, the friction `γ` and the law `μ` of the start. The reference chain with the
Gaussian target `N(m, (N H)⁻¹)` and the errors of the scores at `q₀` has exactly one stationary law `μs`. Its mean is `m`, and its covariance lies between `a'` and
`a` times `(N H)⁻¹`. For `T₀ N ≤ k ≤ T N` the state of the algorithm after `k` steps has a coupling with `μs` in which the distance of the positions is less than
`ε N ^ (-1/2)`, except with probability `ε`. -/
def Win (g : ι → E → E) (m : E) (H : E →L[ℝ] E) (q₀ : E) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (h γ : ℝ) (μ : Measure (E × E))
    (a' a ε T₀ T : ℝ) : Prop :=
  ∃ μs : Measure (E × E), Fin2 m μs ∧ Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ∘ₘ μs = μs ∧
    (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ∘ₘ μ' = μ' → μ' = μs) ∧
    (∀ y, ∫ o, ⟪y, o.1⟫ ∂μs = ⟪y, m⟫) ∧
    (∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ y, a' * ⟪y, I y⟫ ≤ Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ∧
      Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ≤ a * ⟪y, I y⟫) ∧
    ∀ k : ℕ, T₀ * Fintype.card ι ≤ k → k ≤ T * Fintype.card ι → ∃ Q ∈ Cpl ((paths μ ν).map fun o => run (alg g h γ) o.1 o.2 k) μs,
      Q.real {o | ε ≤ √(Fintype.card ι) * ‖o.1.1 - o.2.1‖} ≤ ε

end RTS.BigWin
