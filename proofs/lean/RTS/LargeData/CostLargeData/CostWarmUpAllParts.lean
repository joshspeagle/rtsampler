import RTS.LargeData.CostLargeData.CostWarmUpStep
import RTS.LargeData.CostLargeData.CostPosteriorMean
import RTS.LargeData.CostLargeData.CostInPasses

/-!
# All parts for the step of the warm-up (paper: `cor:ld-cost`)

`BigCostWarm.main` gives the cost law and the error of the average from the mode for the step of the warm-up. Here the number of passes through the data and the error from the posterior mean are added.

* `Parts`: the cost law with the numbers `1.361` and `0.707`, the cost of finitely many positions, the number of passes, and the error of the average of the algorithm from the mode and, for a convex loss, from the posterior mean.
* `main`: except with a probability that is exponentially small in the number of batches, `Parts` holds for every step up to the step of the warm-up.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCostWarmAll

open BigDefs BatchVar
open BigCost (IsCost Bounds Size Conv AvgErr)
open BigCostPass (InPasses)
open BigPostGen (post)
open CutSharp (pp)

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type w} [Fintype J] [DecidableEq J]

/-- **All statements on the cost for the step `h`.** `k` is the number of `thm:cost-law` for the reference chain. It satisfies the bounds of the cost law with the numbers `1.361` and `0.707`, it is of the order `N`, and the cost of the
average of `K` positions differs from it by at most the factor `C N / K`. In passes through the data it is between `φ(w)` and `1.361 φ(w)` up to `C' / √N`. The error of the average of the algorithm is that of the reference chain up to `δ`
standard deviations. For a convex loss this holds with the mean and the variances of the posterior, too. -/
def Parts {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)] (g : ι → E → E) (m : E) (H : E →L[ℝ] E) (q₀ : E) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (h γ : ℝ) (μ : Measure (E × E)) (C C' δ T₀ T : ℝ) : Prop :=
  ∃ (I : E →L[ℝ] E) (k : Bool → E → ℝ), IsCost J g m H q₀ h γ I k ∧ Bounds J g H q₀ h γ I 1.361 0.707 C k ∧ Size J g q₀ h γ I C ∧ Conv g m H q₀ h γ I ν μ C (k false) ∧
    (∀ K : E →L[ℝ] E, (∀ x, H (K x) = x) → InPasses g m K 1.361 C' k) ∧ AvgErr g m H q₀ ν h γ μ m (fun w => ⟪w, I w⟫) (k false) δ T₀ T ∧
    ∀ L : E → ℝ, (∀ x, HasGradientAt L (∑ i, g i x) x) → ConvexOn ℝ Set.univ L → AvgErr g m H q₀ ν h γ μ (∫ x, x ∂post L) (fun w => Var[fun x => ⟪w, x⟫; post L]) (k false) δ T₀ T

/-- **The cost of averages after the warm-up, all parts.** `R` batches at the point `q₀` and ten steps of power iteration with a matrix `H₀` give the step `ĥ`. The constants `β₀`, `c`, `C` and `C'` do not depend on the data set, `T₀` depends in
addition on the accuracy `δ`, and `N₀` on `δ` and on the horizon `T`. For `N ≥ N₀` data, except with probability `exp (-c R)`, the step `ĥ` is at least `β₀ / N`, and `Parts` holds for every step `h` between `β₀ / N` and `ĥ` and the run that
starts at `q₀` with a standard normal velocity. -/
theorem main [Nontrivial E] (hN : 2 ≤ Fintype.card J) {κ l ς r γ₀ γ₁ C₀ Λ : ℝ} (γ0 : 0 < γ₀) : ∃ β₀ c C C' : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ γ, γ₀ ≤ γ → γ ≤ γ₁ → ∀ H₀ : E →L[ℝ] E, (∀ x y, ⟪H₀ x, y⟫ = ⟪x, H₀ y⟫) → (∀ x, x ≠ 0 → 0 < ⟪H₀ x, x⟫) →
    (∀ x, ⟪H₀ x, x⟫ ≤ Fintype.card ι * Λ * ‖x‖ ^ 2) → ∀ R : ℕ,
    (WarmUp.draws R ν E).real {ω | ¬ (β₀ ≤ Fintype.card ι * WarmUp.step (fun i => err g i q₀) H₀ γ ω ∧
      ∀ h, β₀ ≤ Fintype.card ι * h → h ≤ WarmUp.step (fun i => err g i q₀) H₀ γ ω → Parts g m H q₀ ν h γ ((dirac q₀).prod (stdGaussian E)) C C' δ T₀ T)} ≤ exp (-(c * R)) := by
  by_cases hc : 1 ≤ κ ∧ 0 < ς ∧ 0 < r
  swap
  · refine ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, fun δ _ => ⟨1, one_pos, fun T => ⟨1, one_pos, ?_⟩⟩⟩
    intro ι _ _ _ _ g m H D
    exact absurd ⟨D.κ1, D.ς0, D.r0⟩ hc
  obtain ⟨κ1, ς0, r0⟩ := hc
  obtain ⟨β₀, β₁, C₁, β0, CC, good⟩ := BigCostWarm.good.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (γ₁ := γ₁) (C₀ := C₀) (Λ := Λ) hN γ0
  obtain ⟨f, C, η, C0, η0, N₁, N1, law⟩ := BigCost.law.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₁) hN β0 γ0
  obtain ⟨c, c0, N₂, N2, good⟩ := good η η0
  obtain ⟨ρ, ρr, -, N₅, N5, near⟩ := BigWinNoise.near_start κ1 ς0 r0 C₁
  refine ⟨β₀, c, C, 8 * κ ^ 2 * (1 + r) / l * C₁ * (1 + |1.361| + C) + C * (κ ^ 2 / l), β0, c0, C0, fun δ δ0 => ?_⟩
  obtain ⟨T₁, T1, win⟩ := BigCost.window.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₁) hN β0 γ0 δ0
  obtain ⟨T₂, T2, pos⟩ := BigCostPost.posterior.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₁) hN β0 γ0 δ0
  refine ⟨max T₁ T₂, lt_max_of_lt_left T1, fun T => ?_⟩
  obtain ⟨N₃, N3, win⟩ := win T
  obtain ⟨N₄, N4, pos⟩ := pos T
  refine ⟨N₁ + N₂ + N₃ + N₄ + N₅, by omega, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν γ g1 g2 H₀ sH pH tH R
  refine (measureReal_mono fun ω hω => ?_).trans (good (by omega) D q₀ hq ν hν γ g1 g2 H₀ sH pH tH R)
  refine fun ⟨w1, w2⟩ => hω ⟨w1, fun h h1 h2 => ?_⟩
  obtain ⟨h4, s, mom⟩ := w2 h h1 h2
  have card0 : 0 < Fintype.card ι := by omega
  have hq1 := hq.trans CC
  have hr := (near _ _ (by omega) (norm_nonneg _) hq1).trans ρr
  obtain ⟨I, k, k1, -, soft, -, k3, k4⟩ := law (by omega) D q₀ hq1 ν hν h γ h1 h4 g1 g2
  -- a larger time is allowed
  have later : ∀ {x : E} {V : E → ℝ} {t : ℝ}, t ≤ max T₁ T₂ → AvgErr g m H q₀ ν h γ ((dirac q₀).prod (stdGaussian E)) x V (k false) δ t T →
      AvgErr g m H q₀ ν h γ ((dirac q₀).prod (stdGaussian E)) x V (k false) δ (max T₁ T₂) T := fun ht A =>
    ⟨A.1, fun K w hK hw => A.2 K w ((mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans hK) hw⟩
  exact ⟨I, k, k1, soft s, k3, k4 _ mom, fun K HK => BigCostPass.of_bounds D card0 k1.1 HK hr hq1 C0.le (by norm_num) (soft s) k3,
    later (le_max_left _ _) (win (by omega) D q₀ hq1 ν hν h γ h1 h4 g1 g2 I k k1 _ mom),
    fun L hL cv => later (le_max_right _ _) (pos (by omega) D hL cv q₀ hq1 ν hν h γ h1 h4 g1 g2 I k k1 _ mom)⟩

end RTS.BigCostWarmAll
