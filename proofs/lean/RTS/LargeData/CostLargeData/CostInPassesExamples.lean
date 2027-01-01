import RTS.LargeData.CostLargeData.CostWarmUpAllParts
import RTS.LargeData.Logistic.LogisticExample

/-!
# Logistic regression with the step of the warm-up (paper: `cor:ld-cost`)

`logit_warm`: all parts of the corollary for logistic regression with the step of the warm-up.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCostPassEx

open BigDefs BigDataBall BigCost BigCostPass BigCostWarmAll HalvesRule
open BigDataEx (card_two cauchy_data)
open BigWarmEx (rule_of_le batch_exists curvC curvC_form)
open BatchVar (pr)
open CutSharp (pp)

section logit

open BigLogit BigLogitEx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **All parts for logistic regression with the step of the warm-up**, for the data sets of `BigLogitEx`. The power iteration uses the Hessian at the mode, and the loss is convex, so the last part of `BigCostWarmAll.Parts` applies. -/
theorem logit_warm [Nontrivial E] {D : ℕ} (D1 : 1 ≤ D) (b : OrthonormalBasis (Fin D) ℝ E) {τ : ℝ} (τ0 : 0 ≤ τ) : ∃ β₀ c C C' : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
    ∃ (ν : Measure ((Fin 2 → Fin n × (Fin D × Bool)) × (Fin 2 → Fin n × (Fin D × Bool)))) (_ : IsProbabilityMeasure ν), (∀ β, ν.real {β} = pp (pr (unif (Fin n × (Fin D × Bool)))) β) ∧
      ((∀ x, HasGradientAt (nll (ft b n) (lb D n) τ) (∑ i, BigLogit.grad (ft b n) (lb D n) τ i x) x) ∧ ConvexOn ℝ Set.univ (nll (ft b n) (lb D n) τ)) ∧ ∀ R : ℕ,
      (WarmUp.draws R ν E).real {ω | ¬ (β₀ ≤ Fintype.card (Fin n × (Fin D × Bool)) *
          WarmUp.step (fun i => err (BigLogit.grad (ft b n) (lb D n) τ) i 0) ((Fintype.card (Fin n × (Fin D × Bool)) : ℝ) • hess (ft b n) τ 0) 0.7 ω ∧
        ∀ h, β₀ ≤ Fintype.card (Fin n × (Fin D × Bool)) * h → h ≤ WarmUp.step (fun i => err (BigLogit.grad (ft b n) (lb D n) τ) i 0) ((Fintype.card (Fin n × (Fin D × Bool)) : ℝ) • hess (ft b n) τ 0) 0.7 ω →
          Parts (BigLogit.grad (ft b n) (lb D n) τ) 0 (hess (ft b n) τ 0) 0 ν h 0.7 ((dirac 0).prod (stdGaussian E)) C C' δ T₀ T)} ≤ exp (-(c * R)) := by
  obtain ⟨β₀, c, C, C', β0, c0, C0, main⟩ := BigCostWarmAll.main.{0} (E := E) (J := Fin 2) (κ := 2 * max 1 τ ^ 4) (l := low (max 1 τ) (1 / D)) (ς := low (max 1 τ) (1 / D) / 4) (r := 1) (γ₀ := 0.7) (γ₁ := 0.7)
    (C₀ := 0) (Λ := max 1 τ ^ 2 + max 1 τ) (by simp) (by norm_num)
  refine ⟨β₀, c, C, C', β0, c0, C0, fun δ δ0 => ?_⟩
  obtain ⟨T₀, T0, main⟩ := main δ δ0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₀, N0, main⟩ := main T
  refine ⟨max (max N₀ ⌈4 * max 1 τ ^ 4 / low (max 1 τ) (1 / D)⌉₊) 1, fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨n1, n2⟩, n3⟩ := hn
  have : Nonempty (Fin n) := ⟨⟨0, n3⟩⟩
  have : Nonempty (Fin D) := ⟨⟨0, D1⟩⟩
  have cn : n ≤ Fintype.card (Fin n × (Fin D × Bool)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; exact Nat.le_mul_of_pos_right _ (by omega)
  have des := design D1 b n τ0
  obtain ⟨ν, hν, law⟩ := batch_ex (Fin 2) (Fin n × (Fin D × Bool))
  obtain ⟨s0, p0, b0⟩ := hess_facts des 0
  exact ⟨ν, hν, law, ⟨nll_grad _ _ τ, nll_convex des.label τ0⟩, fun R =>
    main (n1.trans cn) (data des ((Nat.le_ceil _).trans (by exact_mod_cast n2.trans cn))) 0 (by simp) ν law 0.7 le_rfl le_rfl _ s0 p0 b0 R⟩

end logit

end RTS.BigCostPassEx
