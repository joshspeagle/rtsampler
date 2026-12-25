import RTS.LargeData.CostLargeData.CostPosteriorMean
import RTS.LargeData.Logistic.ConvexLossStatements

/-!
# The cost of averages for a convex loss and for logistic regression (paper: `cor:ld-cost`, `prop:ld-logistic`)

All parts of the corollary in one statement, in units of the posterior.

* `Estimates`: the cost of the reference chain and the error of the average of the algorithm as an estimate of the posterior mean.
* `convex_main`: the statement for every convex loss.
* `main`: logistic regression. The constants depend only on the bound `A` of the features, of the mode and of the prior precision, on the constant `lam` of the design, and on the ranges in `BigLogit.Setup`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCostLogit

open BigDefs BatchVar BigCost HalvesRule BigLogit
open BigPostGen (post)

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type w} [Fintype J] [DecidableEq J]

/-- **The cost of the average of the algorithm as an estimate of the posterior mean** for the loss `L` with the gradients `g`. The number `c` of `thm:cost-law` satisfies the bounds of the cost law with the numbers `f` and `0.264`, and with
`1.361` and `0.707` if the step satisfies the rule of `thm:step-rule`, or this rule with both right sides multiplied by `4/3`. It is of the order `N`, and the cost of the average of `K` positions of the reference chain differs from it
by at most the factor `C N / K`. The error of the average of the algorithm from the posterior mean is that of the reference chain up to `δ` standard deviations, where `c` datum-gradients buy the variance of the posterior. -/
def Estimates {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)] (L : E → ℝ) (g : ι → E → E) (m : E) (H : E →L[ℝ] E) (q₀ : E) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (h γ : ℝ) (μ : Measure (E × E))
    (f C δ T₀ T : ℝ) : Prop :=
  ∃ (I : E →L[ℝ] E) (c : Bool → E → ℝ), IsCost J g m H q₀ h γ I c ∧ Bounds J g H q₀ h γ I f 0.264 C c ∧
    (Rule J (unif ι) (fun i => err g i q₀) γ h ∨ WarmRule.Relax (pr (unif ι)) (both (J := J) fun i => err g i q₀) (top fun i => err g i q₀) (1 / 4) γ h → Bounds J g H q₀ h γ I 1.361 0.707 C c) ∧
    Size J g q₀ h γ I C ∧ Conv g m H q₀ h γ I ν μ C (c false) ∧ AvgErr g m H q₀ ν h γ μ (∫ x, x ∂post L) (fun w => Var[fun x => ⟪w, x⟫; post L]) (c false) δ T₀ T

/-- **The cost of averages for a convex loss**, all parts in one statement. The numbers `f` and `C` depend on the constants of the data set and on the ranges of the step, of the friction and of the start, the time `T₀` depends on these and on
`δ`, and the number `N₀` on these and on `T`. -/
theorem convex_main (hJ : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) : ∃ f C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι →
    ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ {L : E → ℝ}, (∀ x, HasGradientAt L (∑ i, g i x) x) → ConvexOn ℝ Set.univ L →
    ∀ (q₀ : E) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (h γ : ℝ) (μ : Measure (E × E)) [IsProbabilityMeasure μ],
      Setup m q₀ ν h γ μ β₀ β₁ γ₀ γ₁ C₀ → Estimates L g m H q₀ ν h γ μ f C δ T₀ T := by
  obtain ⟨f, C, C0, N₁, N1, k1⟩ := BigCost.main.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₀) hJ β0 γ0
  refine ⟨f, C, C0, fun δ δ0 => ?_⟩
  obtain ⟨T₀, T0, k2⟩ := BigCostPost.posterior.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₀) hJ β0 γ0 δ0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₂, N2, k2⟩ := k2 T
  refine ⟨N₁ + N₂, by omega, fun {ι} _ _ _ hn {g m H} D {L} hL cv q₀ ν _ h γ μ _ U => ?_⟩
  obtain ⟨I, c, a1, a2, a3, a4, a5⟩ := k1 (by omega) D q₀ U.point ν U.batch h γ U.step0 U.step1 U.friction0 U.friction1
  exact ⟨I, c, a1, a2, a3, a4, a5 μ U.start, k2 (by omega) D hL cv q₀ U.point ν U.batch h γ U.step0 U.step1 U.friction0 U.friction1 I c a1 μ U.start⟩

/-- **The cost of averages for logistic regression with many data.** Let the features, the mode and the prior precision be bounded by `A`, and let the mean of `(a i · x)²` be at least `lam |x|²`. The numbers `f`, `C`, `T₀` and `N₀` depend on
the data set only through `A` and `lam`. -/
theorem main (hJ : 2 ≤ Fintype.card J) {A lam β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) : ∃ f C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι →
    ∀ {a : ι → E} {y : ι → ℝ} {τ : ℝ} {m : E}, Design a y τ m A lam →
    ∀ (q₀ : E) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (h γ : ℝ) (μ : Measure (E × E)) [IsProbabilityMeasure μ],
      Setup m q₀ ν h γ μ β₀ β₁ γ₀ γ₁ C₀ → Estimates (nll a y τ) (grad a y τ) m (hess a τ m) q₀ ν h γ μ f C δ T₀ T := by
  obtain ⟨f, C, C0, h1⟩ := convex_main.{u, v, w} (E := E) (J := J) hJ (κ := 2 * A ^ 4) (l := low A lam) (ς := low A lam / 4) (r := 1) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₀) β0 γ0
  refine ⟨f, C, C0, fun δ δ0 => ?_⟩
  obtain ⟨T₀, T0, h2⟩ := h1 δ δ0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₁, N1, h3⟩ := h2 T
  refine ⟨max N₁ ⌈4 * A ^ 4 / low A lam⌉₊, lt_of_lt_of_le N1 (le_max_left _ _), fun {ι} _ _ _ hn {a y τ m} D => ?_⟩
  simp only [max_le_iff] at hn
  have ne : Nonempty ι := Fintype.card_pos_iff.1 (N1.trans_le hn.1)
  exact h3 hn.1 (data D ((Nat.le_ceil _).trans (by exact_mod_cast hn.2))) (nll_grad a y τ) (nll_convex D.label D.τ0)

end RTS.BigCostLogit
