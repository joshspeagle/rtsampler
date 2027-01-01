import RTS.LargeData.Window.PosteriorCovariance
import RTS.LargeData.Window.WindowDefs

/-!
# The stationary law and the covariance of the posterior (paper: `thm:large-data`(iv))

`BigWin.Win` compares the second moments of the stationary law of the reference chain with `(N H)⁻¹`. If the loss is convex, the covariance of the posterior is close to
`(N H)⁻¹`, so the second moments of the stationary law are between two factors times the covariance of the posterior.

* `Cov`: the statement about the stationary law and the posterior.
* `cov_of_win`: `Win` with the factors `a'`, `a` implies `Cov` with the factors `a' - ε`, `a + ε` for all large data sets with the same constants.
-/

open MeasureTheory Measure Real Set ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.BigPost

open BigPostGen BigDefs
open BigWin (Win)
open GsrMain (Pg)

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J]

/-- **The covariance relative to the posterior** `P`: the second moments around `m` of every stationary law of the reference chain are between `a'` and `a` times the
covariance of `P`. (`Win` says that there is exactly one stationary law.) -/
def Cov {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)] (P : Measure E) (g : ι → E → E) (m : E) (H : E →L[ℝ] E) (q₀ : E) (ν : Measure ((J → ι) × (J → ι)))
    [IsProbabilityMeasure ν] (h γ a' a : ℝ) : Prop :=
  ∀ μs : Measure (E × E), IsProbabilityMeasure μs → Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ∘ₘ μs = μs →
    ∀ u, a' * Var[fun x => ⟪u, x⟫; P] ≤ ∫ o, ⟪u, o.1 - m⟫ ^ 2 ∂μs ∧ ∫ o, ⟪u, o.1 - m⟫ ^ 2 ∂μs ≤ a * Var[fun x => ⟪u, x⟫; P]

/-- **The stationary law and the posterior.** For a convex loss and at least `N₀` data the factors relative to the covariance of the posterior are those relative to
`(N H)⁻¹` up to `ε`. -/
theorem cov_of_win (κ l ς r B : ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∃ N₀ : ℕ, ∀ {ι : Type u} [Fintype ι] [Nonempty ι] [MeasurableSpace (J → ι)], N₀ ≤ Fintype.card ι →
    ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ {L : E → ℝ}, (∀ x, HasGradientAt L (∑ i, g i x) x) → ConvexOn ℝ univ L →
    ∀ {a' a : ℝ}, 0 ≤ a' → a' ≤ a → a ≤ B → ∀ {q₀ : E} {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {h γ : ℝ} {μ : Measure (E × E)} {δ T₀ T : ℝ},
      Win g m H q₀ ν h γ μ a' a δ T₀ T → Cov (post L) g m H q₀ ν h γ (a' - ε) (a + ε) := by
  by_cases B0 : 0 ≤ B
  swap
  · exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ h1 h2 h3 => absurd (h1.trans (h2.trans h3)) B0⟩
  obtain ⟨N₀, hr⟩ := relative.{u} (E := E) κ l ς r (show 0 < ε / (B + ε) by positivity)
  refine ⟨N₀, fun {ι} _ _ _ hN {g m H} D {L} hL cv {a' a} h1 h2 h3 {q₀ ν} _ {h γ μ δ T₀ T} W μs pμ st u => ?_⟩
  obtain ⟨μ₀, -, -, uniq, -, ⟨I, hI, cov⟩, -⟩ := W
  obtain rfl := uniq μs pμ st
  have N0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have w0 : 0 ≤ ⟪u, I u⟫ := by
    have h4 := (mul_nonneg D.l0.le (sq_nonneg ‖I u‖)).trans (D.low (I u))
    rwa [hI] at h4
  obtain ⟨v1, v2⟩ := hr hN D hL cv I hI u
  obtain ⟨s1, s2⟩ := transfer ε0 h1 h2 h3 rfl w0 v1 v2 (cov u).1 (cov u).2
  constructor
  · refine le_of_mul_le_mul_left ?_ N0; linarith
  · refine le_of_mul_le_mul_left ?_ N0; linarith

end RTS.BigPost
