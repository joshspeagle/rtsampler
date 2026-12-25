import RTS.LargeData.CostLargeData.CostLogisticRegression
import RTS.LargeData.CostLargeData.CostWarmUpStep
import RTS.LargeData.Logistic.LogisticExample

/-!
# Examples for the cost of averages on large data sets (paper: `cor:ld-cost`)

The assumptions of the theorems on the cost can hold, with the same constants for every number of data.

* `cauchy`: a location parameter with Cauchy errors, so the loss is not convex. Batches of four data, the step `1 / N`, the friction `0.7`, and a start at the mode. The step satisfies the step rule, so the numbers of the cost law are
  `1.361` and `0.707`.
* `cauchy_warm`: the same data with the step of the warm-up. A fixed number of batches is enough for a warm-up that fails with probability at most `0.01`, for all large data sets.
* `logit`: logistic regression, where every vector of an orthonormal basis occurs `n` times as a feature with each of the two labels. The step `1 / N` satisfies the step rule.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCostEx

open BigDefs BigDataBall BigWinNoise BigCost HalvesRule
open BigDataEx (grad card_two cauchy_data start_le)
open BigWarmEx (rule_of_le batch_exists curvC curvC_form)
open BatchVar (pr)
open CutSharp (pp)

/-- **The cost for the data sets with Cauchy errors**: batches of four data, the step `1 / N` with `N = 2 n`, the friction `0.7`, and a start at the mode with a standard normal velocity. -/
theorem cauchy : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (ν : Measure ((Fin 2 → Fin n × Bool) × (Fin 2 → Fin n × Bool))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (unif (Fin n × Bool))) b) ∧
      ∃ (I : ℝ →L[ℝ] ℝ) (c : Bool → ℝ → ℝ), IsCost (Fin 2) (grad n) 0 curvC 0 (1 / (n * 2)) 0.7 I c ∧ Bounds (Fin 2) (grad n) curvC 0 (1 / (n * 2)) 0.7 I 1.361 0.707 C c ∧
        Size (Fin 2) (grad n) 0 (1 / (n * 2)) 0.7 I C ∧ Conv (grad n) 0 curvC 0 (1 / (n * 2)) 0.7 I ν ((dirac 0).prod (stdGaussian ℝ)) C (c false) ∧
        AvgErr (grad n) 0 curvC 0 ν (1 / (n * 2)) 0.7 ((dirac 0).prod (stdGaussian ℝ)) 0 (fun w => ⟪w, I w⟫) (c false) δ T₀ T := by
  obtain ⟨f, C, C0, N₁, N1, k1⟩ := BigCost.main.{0, 0, 0} (E := ℝ) (J := Fin 2) (κ := 2) (l := 24 / 25) (ς := 16 / 25) (r := 1) (β₀ := 1) (β₁ := 1) (γ₀ := 0.7) (γ₁ := 0.7) (C₀ := 6)
    (by simp) one_pos (by norm_num)
  refine ⟨C, C0, fun δ δ0 => ?_⟩
  obtain ⟨T₀, T0, k2⟩ := BigCost.window.{0, 0, 0} (E := ℝ) (J := Fin 2) (κ := 2) (l := 24 / 25) (ς := 16 / 25) (r := 1) (β₀ := 1) (β₁ := 1) (γ₀ := 0.7) (γ₁ := 0.7) (C₀ := 6)
    (by simp) one_pos (by norm_num) δ0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₂, N2, k2⟩ := k2 T
  refine ⟨N₁ + N₂, fun n hn => ?_⟩
  have n0 : 0 < n := by omega
  have n2 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have cn : N₁ ≤ Fintype.card (Fin n × Bool) ∧ N₂ ≤ Fintype.card (Fin n × Bool) := by
    have : Fintype.card (Fin n × Bool) = n * 2 := by simp
    omega
  obtain ⟨ν, hν, law⟩ := batch_exists n n0
  refine ⟨ν, hν, law, ?_⟩
  have c0 : 0 < Fintype.card (Fin n × Bool) := by simp; exact n0
  have e1 : (Fintype.card (Fin n × Bool) : ℝ) * (1 / (n * 2)) = 1 := by rw [card_two]; field_simp
  have mom := start_le (N := Fintype.card (Fin n × Bool)) (h := 1 / (n * 2)) (by rw [card_two]; linarith) (by positivity) e1.le
  have rule : Rule (Fin 2) (unif (Fin n × Bool)) (fun i => err (grad n) i 0) 0.7 (1 / (n * 2)) := by
    refine rule_of_le (B := 0.8) (by simp) unif_nonneg (unif_sum c0) (by positivity) (by norm_num) (fun i => ?_) (by norm_num)
    rw [err_mode (cauchy_data n), abs_of_pos (by positivity), norm_smul, norm_neg, norm_of_nonneg (Nat.cast_nonneg _), ← mul_assoc, mul_comm (1 / ((n : ℝ) * 2)), e1, one_mul]
    rcases i with ⟨k, _ | _⟩ <;> simp only [grad, BigDataEx.val, BigDataEx.slope, if_true, Bool.false_eq_true, if_false, Real.norm_eq_abs] <;> norm_num [abs_le]
  obtain ⟨I, c, a1, -, a3, a4, a5⟩ := k1 cn.1 (cauchy_data n) 0 (by simp) ν law (1 / (n * 2)) 0.7 e1.ge e1.le le_rfl le_rfl
  exact ⟨I, c, a1, a3 (Or.inl rule), a4, a5 _ mom, k2 cn.2 (cauchy_data n) 0 (by simp) ν law (1 / (n * 2)) 0.7 e1.ge e1.le le_rfl le_rfl I c a1 _ mom⟩

/-- **The cost for the data sets with Cauchy errors and the step of the warm-up.** The power iteration uses the curvature `N 24 / 25` at the mode. There is a number `R` of batches for which the warm-up fails with probability at most
`0.01`, for all large data sets. -/
theorem cauchy_warm : ∃ (β₀ C : ℝ) (R : ℕ), 0 < β₀ ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (ν : Measure ((Fin 2 → Fin n × Bool) × (Fin 2 → Fin n × Bool))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (unif (Fin n × Bool))) b) ∧
      (WarmUp.draws R ν ℝ).real {ω | ¬ (β₀ ≤ n * 2 * WarmUp.step (fun i => err (grad n) i 0) (((n : ℝ) * 2) • curvC) 0.7 ω ∧
        ∀ h, β₀ ≤ n * 2 * h → h ≤ WarmUp.step (fun i => err (grad n) i 0) (((n : ℝ) * 2) • curvC) 0.7 ω → ∃ (I : ℝ →L[ℝ] ℝ) (k : Bool → ℝ → ℝ), IsCost (Fin 2) (grad n) 0 curvC 0 h 0.7 I k ∧
          Bounds (Fin 2) (grad n) curvC 0 h 0.7 I 1.361 0.707 C k ∧ Size (Fin 2) (grad n) 0 h 0.7 I C ∧ Conv (grad n) 0 curvC 0 h 0.7 I ν ((dirac 0).prod (stdGaussian ℝ)) C (k false) ∧
          AvgErr (grad n) 0 curvC 0 ν h 0.7 ((dirac 0).prod (stdGaussian ℝ)) 0 (fun w => ⟪w, I w⟫) (k false) δ T₀ T)} ≤ 0.01 := by
  obtain ⟨β₀, c, C, β0, c0, C0, main⟩ := BigCostWarm.main.{0, 0, 0} (E := ℝ) (J := Fin 2) (κ := 2) (l := 24 / 25) (ς := 16 / 25) (r := 1) (γ₀ := 0.7) (γ₁ := 0.7) (C₀ := 0) (Λ := 24 / 25)
    (by simp) (by norm_num)
  refine ⟨β₀, C, ⌈100 / c⌉₊, β0, C0, fun δ δ0 => ?_⟩
  obtain ⟨T₀, T0, main⟩ := main δ δ0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₀, N0, main⟩ := main T
  refine ⟨N₀, fun n hn => ?_⟩
  have n0 : 0 < n := N0.trans_le hn
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have cn : N₀ ≤ Fintype.card (Fin n × Bool) := by
    have : Fintype.card (Fin n × Bool) = n * 2 := by simp
    omega
  obtain ⟨ν, hν, law⟩ := batch_exists n n0
  refine ⟨ν, hν, law, ?_⟩
  have form : ∀ x, ⟪(((n : ℝ) * 2) • curvC) x, x⟫ = n * 2 * (24 / 25 * ‖x‖ ^ 2) := fun x => by rw [form_N, curvC_form]
  have h := main cn (cauchy_data n) 0 (by simp) ν law 0.7 le_rfl le_rfl (((n : ℝ) * 2) • curvC) (symm_N (cauchy_data n) _)
    (fun x hx => by rw [form]; have := norm_pos_iff.mpr hx; positivity) (fun x => by rw [form, card_two]; exact le_of_eq (by ring)) ⌈100 / c⌉₊
  rw [card_two] at h
  refine h.trans ?_
  have a : 100 ≤ c * ⌈100 / c⌉₊ := by
    calc (100 : ℝ) = c * (100 / c) := by field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  calc exp (-(c * ⌈100 / c⌉₊)) ≤ exp (-100) := exp_le_exp.mpr (by linarith)
    _ = (exp 100)⁻¹ := exp_neg _
    _ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (100 : ℝ)])
    _ = 0.01 := by norm_num

section logit

open BigLogit BigLogitEx BigCostLogit
open BigPostGen (post)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The cost for logistic regression**: batches of four data, the step `1 / N`, the friction `0.7`, a start at the mode and a standard normal velocity. The step satisfies the step rule, so the bounds of the cost law hold with the numbers
`1.361` and `0.707`. -/
theorem logit {D : ℕ} (D1 : 1 ≤ D) (b : OrthonormalBasis (Fin D) ℝ E) {τ : ℝ} (τ0 : 0 ≤ τ) : ∃ f C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
    ∃ (ν : Measure ((Fin 2 → Fin n × (Fin D × Bool)) × (Fin 2 → Fin n × (Fin D × Bool)))) (_ : IsProbabilityMeasure ν),
      (∀ β, ν.real {β} = pp (pr (unif (Fin n × (Fin D × Bool)))) β) ∧
      Rule (Fin 2) (unif (Fin n × (Fin D × Bool))) (fun i => err (BigLogit.grad (ft b n) (lb D n) τ) i 0) 0.7 (1 / (n * (D * 2))) ∧
      Estimates (nll (ft b n) (lb D n) τ) (BigLogit.grad (ft b n) (lb D n) τ) 0 (hess (ft b n) τ 0) 0 ν (1 / (n * (D * 2))) 0.7 ((dirac 0).prod (stdGaussian E)) f C δ T₀ T := by
  obtain ⟨f, C, C0, main⟩ := BigCostLogit.main.{0} (E := E) (J := Fin 2) (A := max 1 τ) (lam := 1 / D) (β₀ := 1) (β₁ := 1) (γ₀ := 0.7) (γ₁ := 0.7)
    (C₀ := 8 * 0 ^ 4 + (1 ^ 4 / 2 + 1) * (Module.finrank ℝ E * (Module.finrank ℝ E + 2))) (by simp) one_pos (by norm_num)
  refine ⟨f, C, C0, fun δ δ0 => ?_⟩
  obtain ⟨T₀, T0, main⟩ := main δ δ0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₀, -, main⟩ := main T
  refine ⟨max (max N₀ ⌈4 * max 1 τ ^ 4 / low (max 1 τ) (1 / D)⌉₊) 1, fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨n1, n2⟩, n3⟩ := hn
  have : Nonempty (Fin n) := ⟨⟨0, n3⟩⟩
  have : Nonempty (Fin D) := ⟨⟨0, D1⟩⟩
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast n3
  have D0 : (1 : ℝ) ≤ D := by exact_mod_cast D1
  have cn : n ≤ Fintype.card (Fin n × (Fin D × Bool)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; exact Nat.le_mul_of_pos_right _ (by omega)
  have cN : (Fintype.card (Fin n × (Fin D × Bool)) : ℝ) * (1 / (n * (D * 2))) = 1 := by rw [card_eq]; field_simp
  obtain ⟨ν, hν, law⟩ := batch_ex (Fin 2) (Fin n × (Fin D × Bool))
  have c1 : (1 : ℝ) ≤ Fintype.card (Fin n × (Fin D × Bool)) := by rw [card_eq]; nlinarith
  have U : Setup (0 : E) 0 ν (1 / (n * (D * 2))) 0.7 ((dirac 0).prod (stdGaussian E)) 1 1 0.7 0.7
      (8 * 0 ^ 4 + (1 ^ 4 / 2 + 1) * (Module.finrank ℝ E * (Module.finrank ℝ E + 2))) :=
    ⟨by simp; positivity, law, cN.ge, cN.le, le_rfl, le_rfl, BigWarmData.start_mom c1 (by positivity) cN.le (by simp)⟩
  exact ⟨ν, hν, law, rule D1 b τ0 ((Nat.le_ceil _).trans (by exact_mod_cast n2.trans cn)) n3, main (n1.trans cn) (design D1 b n τ0) 0 ν (1 / (n * (D * 2))) 0.7 _ U⟩

end logit

end RTS.BigCostEx
