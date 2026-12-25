import RTS.LargeData.CostLargeData.CostLargeDataTheorem

/-!
# The cost of averages in units of the posterior (paper: `cor:ld-cost`)

`BigCost.window` measures the error of the average from the mode, in units of the variances of `N(m, (N H)⁻¹)`. If the loss is convex, the posterior mean is much closer to the mode than one standard deviation, and the variances of the posterior are those
of `N(m, (N H)⁻¹)` up to a factor close to one. So the same statement holds for the mean and the variances of the posterior.

* `posterior`: the average of the algorithm as an estimate of the posterior mean.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCostPost

open BigDefs BatchVar BigCost
open BigPostGen (post)
open CutSharp (pp)
open ChainStep (mid)

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type w} [Fintype J] [DecidableEq J]

/-- **The average of the algorithm as an estimate of the posterior mean.** The loss `L` is convex and its gradient is the sum of the gradients of the single data. For every `δ > 0` there is a number `T₀`, and for every horizon `T` a number
`N₀` of data, that do not depend on the data set. For `N ≥ N₀` data, except with probability `δ`, for all `K ≤ T N` and all directions `w` the average of the algorithm minus the posterior mean, along `w`, is the error of the average of
the reference chain up to `δ` standard deviations. For `K ≥ T₀ N` the mean square of the latter is `c(w) Var(w · x) / (2 |J| K)` up to the factor `1 ± δ`, where `Var(w · x)` is the variance of the posterior along `w` and `c(w)` is the
number of `thm:cost-law`. -/
theorem posterior (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) {δ : ℝ} (δ0 : 0 < δ) : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ {L : E → ℝ}, (∀ x, HasGradientAt L (∑ i, g i x) x) → ConvexOn ℝ Set.univ L →
    ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → γ₀ ≤ γ → γ ≤ γ₁ →
    ∀ (I : E →L[ℝ] E) (c : Bool → E → ℝ), IsCost J g m H q₀ h γ I c →
    ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ], ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ →
      AvgErr g m H q₀ ν h γ μ (∫ x, x ∂post L) (fun w => Var[fun x => ⟪w, x⟫; post L]) (c false) δ T₀ T := by
  obtain ⟨T₀, η, T0, η0, k⟩ := core.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₀) hN β0 γ0 δ0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨ε, ε0, N₁, N1, k⟩ := k T
  obtain ⟨N₂, p⟩ := BigPost.posterior.{u} (E := E) κ l ς r ε0
  obtain ⟨N₃, s⟩ := BigPost.relative.{u} (E := E) κ l ς r η0
  refine ⟨N₁ + N₂ + N₃, by omega, ?_⟩
  intro ι _ _ _ hn g m H D L hL cv q₀ hq ν _ hν h γ h1 h2 g1 g2 I c hc μ _ mom
  have card0 : 0 < Fintype.card ι := by omega
  have n0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card0
  have : Nonempty ι := Fintype.card_pos_iff.mp card0
  obtain ⟨pr1, m2, -, -, me⟩ := p (by omega) D hL cv
  refine k (by omega) D q₀ hq ν hν h γ h1 h2 g1 g2 I c hc μ mom _ _ ?_ fun w => ?_
  · -- the posterior mean
    have i1 : Integrable (fun x => x - m) (post L) := m2.integrable one_le_two
    have i2 : Integrable (fun x : E => x) (post L) := (i1.add (integrable_const m)).congr (.of_forall fun x => sub_add_cancel x m)
    have e : ∫ x, (x - m) ∂post L = (∫ x, x ∂post L) - m := by rw [integral_sub i2 (integrable_const m)]; simp
    rwa [e] at me
  · -- the variances of the posterior
    have HI' : ∀ x, H (((Fintype.card ι : ℝ) • I) x) = x := fun x => by
      have := hc.1 x
      change H ((Fintype.card ι : ℝ) • I x) = x
      rw [map_smul]; exact this
    obtain ⟨a, b⟩ := s (by omega) D hL cv _ HI' w
    have e : ⟪w, ((Fintype.card ι : ℝ) • I) w⟫ = Fintype.card ι * ⟪w, I w⟫ := by
      change ⟪w, (Fintype.card ι : ℝ) • I w⟫ = _
      rw [real_inner_smul_right]
    rw [e] at a b
    constructor
    · refine le_of_mul_le_mul_left ?_ n0; linarith
    · refine le_of_mul_le_mul_left ?_ n0; linarith

end RTS.BigCostPost
