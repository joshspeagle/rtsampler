import RTS.LargeData.Window.WarmUpAndWindow
import RTS.LargeData.Window.WindowTheorem

/-!
# The warm-up for large data sets (paper: `thm:large-data`, part (iii), `thm:warm-up`)

The algorithm starts at a point `q₀` whose distance from the mode is of the order `N ^ (-1/2)`. The warm-up draws `R` batches at `q₀` and picks a step `ĥ`. The run then starts at `q₀` with a standard normal velocity.

* `rate`: except with a probability that is exponentially small in `R`, the step `ĥ` is of the order `1 / N`, and with `ĥ` and with all smaller steps of this order the run is close to a stationary law whose mean is the mode and
  whose covariance is between `0.841` and `1.146` times `(N H)⁻¹`.
* `main`: the same for a given accuracy, with the numbers `T₀` and `N₀`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigWarm

open BigDefs BigWin BigWarmOf
open BatchVar (pr)
open CutSharp (pp)

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type w} [Fintype J] [DecidableEq J]

/-- **The warm-up works for large data sets.** `R` batches at the point `q₀` and ten steps of power iteration with a matrix `H₀` give the step `ĥ`. The matrix is symmetric and positive definite with eigenvalues at most `N Λ`, for
example the Hessian at `q₀`. The constants `β₀`, `c` and `C`, and `M` for every horizon `T`, depend only on the constants of the data set, on `|J|`, `Λ`, `C₀`, the dimension and the bounds of the friction. For `N ≥ M` data the
following holds except with probability `exp (-c R)`. The step `ĥ` is at least `β₀ / N`. For every step `h` between `β₀ / N` and `ĥ`, in particular for `h = ĥ`, the reference chain has exactly one stationary law. Its mean is the
mode, and its covariance is between `0.841` and `1.146` times `(N H)⁻¹`. For every accuracy `ε ≤ 1/2` with `N ≥ M / ε ^ 5` and for `C log (1 / ε) N ≤ k ≤ T N` the position of the algorithm after `k` steps has a coupling with
this law in which the distance is less than `ε N ^ (-1/2)`, except with probability `ε`. -/
theorem rate (hN : 2 ≤ Fintype.card J) {κ l ς r γ₀ γ₁ C₀ Λ : ℝ} (γ0 : 0 < γ₀) : ∃ β₀ c C : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < C ∧ ∀ T : ℝ, ∃ M : ℝ, 0 < M ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], M ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ γ, γ₀ ≤ γ → γ ≤ γ₁ → ∀ H₀ : E →L[ℝ] E, (∀ x y, ⟪H₀ x, y⟫ = ⟪x, H₀ y⟫) → (∀ x, x ≠ 0 → 0 < ⟪H₀ x, x⟫) →
    (∀ x, ⟪H₀ x, x⟫ ≤ Fintype.card ι * Λ * ‖x‖ ^ 2) → ∀ R : ℕ,
    (WarmUp.draws R ν E).real {ω | ¬ (β₀ ≤ Fintype.card ι * WarmUp.step (fun i => err g i q₀) H₀ γ ω ∧
      ∀ h, β₀ ≤ Fintype.card ι * h → h ≤ WarmUp.step (fun i => err g i q₀) H₀ γ ω → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → M / ε ^ 5 ≤ Fintype.card ι →
        Win g m H q₀ ν h γ ((dirac q₀).prod (stdGaussian E)) 0.841 1.146 ε (C * log (1 / ε)) T)} ≤ exp (-(c * R)) :=
  rate_of.{u, v} hN γ0 fun _ _ _ β0 => by
    obtain ⟨a₁, C, C0, k⟩ := BigWin.rate.{u, v, w} (E := E) (J := J) hN β0 γ0
    refine ⟨a₁, C, C0, fun T => ?_⟩
    obtain ⟨M, M0, k⟩ := k T
    exact ⟨M, M0, fun ε ε0 ε1 _ _ _ _ hn _ _ _ D q₀ hq ν _ hν h γ h1 h2 g1 g2 μ _ mom => (k ε ε0 ε1 hn D q₀ hq ν hν h γ h1 h2 g1 g2 μ mom).1⟩

/-- **The same for a given accuracy `ε`.** The number `T₀` depends on `ε`, and `N₀` on `ε` and on the horizon `T`. For `N ≥ N₀` data the conclusion holds for `T₀ N ≤ k ≤ T N`. -/
theorem main (hN : 2 ≤ Fintype.card J) {κ l ς r γ₀ γ₁ C₀ Λ : ℝ} (γ0 : 0 < γ₀) : ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ N₀ : ℕ,
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ γ, γ₀ ≤ γ → γ ≤ γ₁ → ∀ H₀ : E →L[ℝ] E, (∀ x y, ⟪H₀ x, y⟫ = ⟪x, H₀ y⟫) → (∀ x, x ≠ 0 → 0 < ⟪H₀ x, x⟫) →
    (∀ x, ⟪H₀ x, x⟫ ≤ Fintype.card ι * Λ * ‖x‖ ^ 2) → ∀ R : ℕ,
    (WarmUp.draws R ν E).real {ω | ¬ (β₀ ≤ Fintype.card ι * WarmUp.step (fun i => err g i q₀) H₀ γ ω ∧
      ∀ h, β₀ ≤ Fintype.card ι * h → h ≤ WarmUp.step (fun i => err g i q₀) H₀ γ ω →
        Win g m H q₀ ν h γ ((dirac q₀).prod (stdGaussian E)) 0.841 1.146 ε T₀ T)} ≤ exp (-(c * R)) := by
  obtain ⟨β₀, c, C, β0, c0, C0, k⟩ := rate.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (γ₁ := γ₁) (C₀ := C₀) (Λ := Λ) hN γ0
  refine ⟨β₀, c, β0, c0, fun ε ε0 => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min ε (1 / 2) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : δ ≤ 1 / 2 := by rw [hδ]; exact min_le_right _ _
  have δε : δ ≤ ε := by rw [hδ]; exact min_le_left _ _
  have l0 : 0 < log (1 / δ) := log_pos (by rw [lt_div_iff₀ δ0]; linarith)
  refine ⟨C * log (1 / δ), by positivity, fun T => ?_⟩
  obtain ⟨M, M0, k⟩ := k T
  refine ⟨⌈M / δ ^ 5⌉₊, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν γ g1 g2 H₀ sH pH tH R
  have big : M / δ ^ 5 ≤ Fintype.card ι := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have big1 : M ≤ Fintype.card ι := le_trans (le_div_self M0.le (by positivity) (pow_le_one₀ δ0.le (by linarith))) big
  refine (measureReal_mono fun ω hω => ?_).trans (k big1 D q₀ hq ν hν γ g1 g2 H₀ sH pH tH R)
  exact fun ⟨w1, w2⟩ => hω ⟨w1, fun h h1 h2 => (w2 h h1 h2 δ δ0 δ1 big).mono δε le_rfl⟩

end RTS.BigWarm
