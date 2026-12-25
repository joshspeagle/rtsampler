import RTS.LargeData.CostLargeData.CostWarmUpAllParts
import RTS.LargeData.CostLargeData.CostLargeDataExamples

/-!
# Examples for the number of passes through the data (paper: `cor:ld-cost`)

* `cauchy_passes`, `cauchy`: the data sets with Cauchy errors. The noise costs `2/3` of a pass through the data for one effective sample, and with batches of four, the step `1 / N` and the friction `0.7` the cost is at most `0.908` passes, up to a
  multiple of `N ^ (-1/2)`.
* `logit_passes`, `logit`: logistic regression with a flat prior and the mode at zero. The empirical Fisher information is equal to the mean of the Hessians, so the noise costs one pass. For the data sets of `BigLogitEx` the cost is between `1`
  and `1.361` passes.
* `logit_warm`: all parts of the corollary for logistic regression with the step of the warm-up.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCostPassEx

open BigDefs BigDataBall BigCost BigCostPass BigCostWarmAll HalvesRule
open BigDataEx (card_two cauchy_data)
open BigWarmEx (rule_of_le batch_exists curvC curvC_form)
open BatchVar (pr)
open CutSharp (pp)

/-- **The number of passes for the data sets with Cauchy errors** is `2/3`. -/
theorem cauchy_passes {n : ℕ} (n0 : 0 < n) {K : ℝ →L[ℝ] ℝ} (HK : ∀ x, curvC (K x) = x) {w : ℝ} (hw : w ≠ 0) : passes (BigDataEx.grad n) 0 K w = 2 / 3 := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨v, hv⟩ : ∃ v, v = K w := ⟨_, rfl⟩
  have v0 : v ≠ 0 := fun k => hw (by rw [← HK w, ← hv, k, map_zero])
  have v1 : 0 < ‖v‖ := norm_pos_iff.mpr v0
  have e1 : ⟪w, v⟫ = 24 / 25 * ‖v‖ ^ 2 := by rw [← curvC_form, hv, HK]
  have e2 : ∀ i : Fin n × Bool, ⟪BigDataEx.grad n i 0, v⟫ ^ 2 = 16 / 25 * ‖v‖ ^ 2 := fun i => by
    have h : ⟪BigDataEx.grad n i 0, v⟫ = BigDataEx.grad n i 0 * v := by simp [mul_comm]
    have s : BigDataEx.grad n i 0 ^ 2 = 16 / 25 := by
      rcases i with ⟨k, _ | _⟩ <;> simp only [BigDataEx.grad, BigDataEx.val, BigDataEx.slope, if_true, Bool.false_eq_true, if_false] <;> norm_num
    rw [h, mul_pow, s, Real.norm_eq_abs, sq_abs]
  rw [passes, ← hv, e1]
  simp only [e2]
  rw [sum_const, card_univ, nsmul_eq_mul, card_two]
  field_simp
  norm_num

/-- **The cost for the data sets with Cauchy errors in passes through the data**: batches of four data, the step `1 / N` with `N = 2 n`, and the friction `0.7`. One effective sample costs between `2/3` and `0.908` passes, up to a multiple of
`N ^ (-1/2)`. `BigCostEx.cauchy` says that the number `c` exists. -/
theorem cauchy : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (I : ℝ →L[ℝ] ℝ) (c : Bool → ℝ → ℝ), IsCost (Fin 2) (BigDataEx.grad n) 0 curvC 0 (1 / (n * 2)) 0.7 I c → ∀ mid w, w ≠ 0 →
    2 / 3 - C / √(n * 2) ≤ c mid w / (n * 2) ∧ c mid w / (n * 2) ≤ 0.908 + C / √(n * 2) := by
  obtain ⟨f, C, C0, N₀, N0, main⟩ := BigCostPass.main.{0, 0, 0} (E := ℝ) (J := Fin 2) (κ := 2) (l := 24 / 25) (ς := 16 / 25) (r := 1) (β₀ := 1) (β₁ := 1) (γ₀ := 0.7) (γ₁ := 0.7) (C₀ := 6)
    (by simp) one_pos (by norm_num)
  refine ⟨C, C0, N₀, fun n hn I c hc mid w hw => ?_⟩
  have n0 : 0 < n := N0.trans_le hn
  have n2 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have cn : N₀ ≤ Fintype.card (Fin n × Bool) := by
    have : Fintype.card (Fin n × Bool) = n * 2 := by simp
    omega
  obtain ⟨ν, hν, law⟩ := batch_exists n n0
  have c0 : 0 < Fintype.card (Fin n × Bool) := by simp; exact n0
  have e1 : (Fintype.card (Fin n × Bool) : ℝ) * (1 / (n * 2)) = 1 := by rw [card_two]; field_simp
  have rule : Rule (Fin 2) (unif (Fin n × Bool)) (fun i => err (BigDataEx.grad n) i 0) 0.7 (1 / (n * 2)) := by
    refine rule_of_le (B := 0.8) (by simp) unif_nonneg (unif_sum c0) (by positivity) (by norm_num) (fun i => ?_) (by norm_num)
    rw [err_mode (cauchy_data n), abs_of_pos (by positivity), norm_smul, norm_neg, norm_of_nonneg (Nat.cast_nonneg _), ← mul_assoc, mul_comm (1 / ((n : ℝ) * 2)), e1, one_mul]
    rcases i with ⟨k, _ | _⟩ <;> simp only [BigDataEx.grad, BigDataEx.val, BigDataEx.slope, if_true, Bool.false_eq_true, if_false, Real.norm_eq_abs] <;> norm_num [abs_le]
  -- the inverse of the curvature
  have HK : ∀ x, curvC (((25 / 24 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x) = x := fun x => by
    change (24 / 25 : ℝ) • ((25 / 24 : ℝ) • x) = x
    rw [smul_smul]; norm_num
  obtain ⟨-, k⟩ := main cn (cauchy_data n) 0 (by simp) ν law (1 / (n * 2)) 0.7 e1.ge e1.le le_rfl le_rfl I c hc _ HK
  obtain ⟨a, b⟩ := k (Or.inl rule) mid w hw
  rw [cauchy_passes n0 HK hw, card_two] at a b
  exact ⟨a, b.trans (add_le_add (by norm_num) le_rfl)⟩

section logit

open BigLogit BigLogitEx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One pass for logistic regression with a flat prior and the mode at zero.** Every gradient at zero is half of the feature, up to the sign, and every Hessian is a quarter of its square. So the empirical Fisher information is equal to
the mean of the Hessians. -/
theorem logit_passes {ι : Type*} [Fintype ι] {a : ι → E} {y : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (posH : ∀ x, x ≠ 0 → 0 < ⟪hess a 0 0 x, x⟫) {K : E →L[ℝ] E} (HK : ∀ x, hess a 0 0 (K x) = x) {w : E} (hw : w ≠ 0) :
    passes (BigLogit.grad a y 0) 0 K w = 1 := by
  refine passes_one posH HK (fun u => ?_) hw
  have s0 : sigmoid 0 = 1 / 2 := by rw [sigmoid_def]; norm_num
  rw [hess_apply, real_inner_smul_left, zero_smul, add_zero, sum_inner]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have h : BigLogit.grad a y 0 i 0 = (-(1 / 2 * y i)) • a i := by
    rw [BigLogit.grad, LogisticBias.score, inner_zero_right, mul_zero, neg_zero, s0, smul_zero, add_zero, neg_smul]
  have y2 : y i ^ 2 = 1 := by rcases hy i with k | k <;> rw [k] <;> norm_num
  rw [h, real_inner_smul_left, real_inner_smul_left, inner_zero_right, s0, mul_pow]
  calc _ = 1 / 4 * y i ^ 2 * ⟪a i, u⟫ ^ 2 := by ring
    _ = _ := by rw [y2]; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The cost for logistic regression in passes through the data.** Every vector of an orthonormal basis occurs `n` times as a feature with each of the two labels, and the prior is flat. With batches of four data, the step `1 / N` and the
friction `0.7` one effective sample costs between `1` and `1.361` passes, up to a multiple of `N ^ (-1/2)`. `BigCostEx.logit` says that the number `c` exists. -/
theorem logit {D : ℕ} (D1 : 1 ≤ D) (b : OrthonormalBasis (Fin D) ℝ E) {K : E →L[ℝ] E} : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (∀ x, hess (ft b n) 0 0 (K x) = x) →
    ∀ (I : E →L[ℝ] E) (c : Bool → E → ℝ), IsCost (Fin 2) (BigLogit.grad (ft b n) (lb D n) 0) 0 (hess (ft b n) 0 0) 0 (1 / (n * (D * 2))) 0.7 I c → ∀ mid w, w ≠ 0 →
      1 - C / √(n * (D * 2)) ≤ c mid w / (n * (D * 2)) ∧ c mid w / (n * (D * 2)) ≤ 1.361 + C / √(n * (D * 2)) := by
  obtain ⟨f, C, C0, N₀, N0, main⟩ := BigCostPass.main.{0} (E := E) (J := Fin 2) (κ := 2 * max 1 0 ^ 4) (l := low (max 1 0) (1 / D)) (ς := low (max 1 0) (1 / D) / 4) (r := 1) (β₀ := 1) (β₁ := 1) (γ₀ := 0.7) (γ₁ := 0.7)
    (C₀ := 0) (by simp) one_pos (by norm_num)
  refine ⟨C, C0, max (max N₀ ⌈4 * max 1 0 ^ 4 / low (max 1 0) (1 / D)⌉₊) 1, fun n hn HK I c hc mid w hw => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨n1, n2⟩, n3⟩ := hn
  have : Nonempty (Fin n) := ⟨⟨0, n3⟩⟩
  have : Nonempty (Fin D) := ⟨⟨0, D1⟩⟩
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast n3
  have D0 : (1 : ℝ) ≤ D := by exact_mod_cast D1
  have cn : n ≤ Fintype.card (Fin n × (Fin D × Bool)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; exact Nat.le_mul_of_pos_right _ (by omega)
  have cN : (Fintype.card (Fin n × (Fin D × Bool)) : ℝ) * (1 / (n * (D * 2))) = 1 := by rw [card_eq]; field_simp
  have big : 4 * max 1 (0 : ℝ) ^ 4 / low (max 1 0) (1 / D) ≤ Fintype.card (Fin n × (Fin D × Bool)) := (Nat.le_ceil _).trans (by exact_mod_cast n2.trans cn)
  have dat := data (design D1 b n le_rfl) big
  obtain ⟨ν, hν, law⟩ := batch_ex (Fin 2) (Fin n × (Fin D × Bool))
  obtain ⟨-, k⟩ := main (n1.trans cn) dat 0 (by simp) ν law (1 / (n * (D * 2))) 0.7 cN.ge cN.le le_rfl le_rfl I c hc K HK
  obtain ⟨p, q⟩ := k (Or.inl (rule D1 b le_rfl big n3)) mid w hw
  have posH : ∀ x, x ≠ 0 → 0 < ⟪hess (ft b n) 0 0 x, x⟫ := fun x hx => lt_of_lt_of_le (mul_pos dat.l0 (pow_pos (norm_pos_iff.mpr hx) 2)) (dat.low x)
  rw [logit_passes (design D1 b n le_rfl).label posH HK hw, card_eq] at p q
  exact ⟨p, by rw [mul_one] at q; exact q⟩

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
