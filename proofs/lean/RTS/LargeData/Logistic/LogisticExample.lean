import RTS.LargeData.Logistic.LogisticWarmUp
import RTS.LargeData.Window.WarmUpWindowExample

/-!
# An example for the theorems on logistic regression (paper: `prop:ld-logistic`)

Every vector of an orthonormal basis of a space of dimension `D` occurs `n` times as a feature with each of the two labels. The posterior has its mode at zero, and the data sets satisfy
`BigLogit.Design` with the same constants for every number `N = 2 D n` of data. All assumptions of `BigLogit.main` and `BigLogit.warm` hold for batches of four data, the friction
`0.7`, a start at the mode and a standard normal velocity.

* `ft`, `lb`: the features and the labels. `design`: the assumptions on the data set.
* `rule`: the step `1 / N` satisfies the step rule.
* `run`: the conclusions of `BigLogit.main` for the step `1 / N`.
* `warm`: the conclusion of `BigLogit.warm`.
-/

open MeasureTheory Measure Real Finset Set ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLogitEx

open BigDefs BigLogit BigPost BigPostGen
open BigWin (Win)
open BatchVar (pr pr_nonneg pr_sum)
open CutSharp (pp)
open BigDataBall (unif_nonneg unif_sum err_mode)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The features: every vector of the basis occurs `n` times with each of the two labels. -/
noncomputable def ft {D : ℕ} (b : OrthonormalBasis (Fin D) ℝ E) (n : ℕ) : Fin n × (Fin D × Bool) → E := fun i => b i.2.1

/-- The labels. -/
noncomputable def lb (D n : ℕ) : Fin n × (Fin D × Bool) → ℝ := fun i => if i.2.2 then 1 else -1

theorem card_eq (D n : ℕ) : (Fintype.card (Fin n × (Fin D × Bool)) : ℝ) = n * (D * 2) := by simp

theorem sum_eq (D n : ℕ) (f : Fin D × Bool → ℝ) : ∑ i : Fin n × (Fin D × Bool), f i.2 = n * ∑ j, (f (j, true) + f (j, false)) := by
  rw [Fintype.sum_prod_type]
  change ∑ _k : Fin n, ∑ i : Fin D × Bool, f i = _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

/-- **The data sets satisfy the assumptions**, with the mode at zero and the same constants for every `n`. -/
theorem design {D : ℕ} (D1 : 1 ≤ D) (b : OrthonormalBasis (Fin D) ℝ E) (n : ℕ) {τ : ℝ} (τ0 : 0 ≤ τ) : Design (ft b n) (lb D n) τ 0 (max 1 τ) (1 / D) := by
  have D0 : (0 : ℝ) < D := by exact_mod_cast D1
  refine ⟨le_max_left _ _, by positivity, fun i => ?_, fun i => ?_, τ0, le_max_right _ _, ?_, fun θ => ?_, fun x => ?_⟩
  · rw [ft, b.orthonormal.1]; exact le_max_left _ _
  · unfold lb; by_cases h : i.2.2 <;> simp [h]
  · rw [norm_zero]; exact zero_le_one.trans (le_max_left _ _)
  · have h0 : nll (ft b n) (lb D n) τ 0 = n * ∑ _j : Fin D, (log 2 + log 2) := by
      simp only [nll, inner_zero_right, mul_zero, neg_zero, exp_zero, norm_zero]
      rw [sum_eq D n fun _ => log (1 + 1)]; norm_num
    have h1 : nll (ft b n) (lb D n) τ θ = n * ∑ j, (log (1 + exp (-⟪b j, θ⟫)) + log (1 + exp ⟪b j, θ⟫)) + τ / 2 * ‖θ‖ ^ 2 := by
      unfold nll
      congr 1
      rw [← sum_congr rfl fun i _ => show log (1 + exp (-((if i.2.2 = true then (1 : ℝ) else -1) * ⟪b i.2.1, θ⟫))) = log (1 + exp (-(lb D n i * ⟪ft b n i, θ⟫))) from rfl,
        sum_eq D n fun i => log (1 + exp (-((if i.2 = true then (1 : ℝ) else -1) * ⟪b i.1, θ⟫)))]
      simp
    have h2 : ∀ s : ℝ, log 2 + log 2 ≤ log (1 + exp (-s)) + log (1 + exp s) := fun s => by
      have p1 := exp_pos s; have p2 := exp_pos (-s)
      rw [← log_mul two_ne_zero two_ne_zero, ← log_mul (by positivity) (by positivity)]
      refine log_le_log (by norm_num) ?_
      have h3 : exp (-s) * exp s = 1 := by rw [← exp_add]; simp
      nlinarith [add_one_le_exp s, add_one_le_exp (-s)]
    rw [h0, h1]
    have h3 : (n : ℝ) * ∑ _j : Fin D, (log 2 + log 2) ≤ n * ∑ j, (log (1 + exp (-⟪b j, θ⟫)) + log (1 + exp ⟪b j, θ⟫)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => h2 _) (Nat.cast_nonneg _)
    have h4 : 0 ≤ τ / 2 * ‖θ‖ ^ 2 := by positivity
    linarith
  · have h1 : ∑ i, ⟪ft b n i, x⟫ ^ 2 = n * (2 * ‖x‖ ^ 2) := by
      calc ∑ i, ⟪ft b n i, x⟫ ^ 2 = n * ∑ j, (⟪b j, x⟫ ^ 2 + ⟪b j, x⟫ ^ 2) := sum_eq D n fun i => ⟪b i.1, x⟫ ^ 2
        _ = n * (2 * ∑ j, ⟪b j, x⟫ ^ 2) := by congr 1; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ = n * (2 * ‖x‖ ^ 2) := by rw [b.sum_sq_inner_right]
    rw [h1, card_eq]
    exact le_of_eq (by field_simp)

/-- The law of the batches exists. -/
theorem batch_ex (J ι : Type*) [Fintype J] [Fintype ι] [Nonempty ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] :
    ∃ (ν : Measure ((J → ι) × (J → ι))) (_ : IsProbabilityMeasure ν), ∀ b, ν.real {b} = pp (pr (unif ι)) b := by
  classical
  have s : ∑ β : J → ι, pr (unif ι) β = 1 := pr_sum (unif_sum Fintype.card_pos)
  have p1 : ∑ b : (J → ι) × (J → ι), pp (pr (unif ι)) b = 1 := by simp only [pp, Fintype.sum_prod_type, ← mul_sum, s, mul_one]
  obtain ⟨ν, hν, h⟩ := CutSharp.law_batch (μ := pp (pr (J := J) (unif ι))) (fun b => mul_nonneg (pr_nonneg unif_nonneg _) (pr_nonneg unif_nonneg _)) p1
  exact ⟨ν, hν, h⟩

variable [FiniteDimensional ℝ E]

/-- **The step `1 / N` satisfies the step rule**, because every datum gives a kick of size `1 / 2` at the mode. -/
theorem rule {D : ℕ} (D1 : 1 ≤ D) (b : OrthonormalBasis (Fin D) ℝ E) {n : ℕ} {τ : ℝ} (τ0 : 0 ≤ τ)
    (hn : 4 * max 1 τ ^ 4 / low (max 1 τ) (1 / D) ≤ Fintype.card (Fin n × (Fin D × Bool))) (n1 : 1 ≤ n) :
    HalvesRule.Rule (Fin 2) (unif (Fin n × (Fin D × Bool))) (fun i => err (grad (ft b n) (lb D n) τ) i 0) 0.7 (1 / (n * (D * 2))) := by
  have : Nonempty (Fin n) := ⟨⟨0, n1⟩⟩
  have : Nonempty (Fin D) := ⟨⟨0, D1⟩⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have D0 : (0 : ℝ) < D := by exact_mod_cast D1
  refine BigWarmEx.rule_of_le (B := 1 / 2) (by simp) unif_nonneg (unif_sum Fintype.card_pos) (by positivity) (by norm_num) (fun i => ?_) (by norm_num)
  have h1 : ‖grad (ft b n) (lb D n) τ i 0‖ = 1 / 2 := by
    have h2 : |lb D n i| = 1 := by unfold lb; by_cases h : i.2.2 <;> simp [h]
    rw [grad, smul_zero, add_zero, norm_neg, LogisticBias.score, inner_zero_right, mul_zero, neg_zero, norm_smul, norm_mul, norm_eq_abs, norm_eq_abs, h2, ft,
      b.orthonormal.1, sigmoid_def]
    norm_num
  rw [err_mode (data (design D1 b n τ0) hn), norm_smul, norm_neg, norm_of_nonneg (Nat.cast_nonneg _), h1, card_eq, abs_of_pos (by positivity)]
  exact le_of_eq (by field_simp)

variable [MeasurableSpace E] [BorelSpace E]

/-- **All conclusions of `BigLogit.main` for the example**, with batches of four data, the step `1 / N`, the friction `0.7`, a start at the mode and a standard normal velocity. The posterior
is close to a normal law, the algorithm is close to the reference chain, and after `T₀ N` steps it is close to a law whose second moments are between 0.841 and 1.146 times `(N H)⁻¹`, and up to `ε`
between the same factors times the covariance of the posterior. -/
theorem run {D : ℕ} (D1 : 1 ≤ D) (b : OrthonormalBasis (Fin D) ℝ E) {τ : ℝ} (τ0 : 0 ≤ τ) : ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
    Normal (post (nll (ft b n) (lb D n) τ)) (n * (D * 2)) 0 (hess (ft b n) τ 0) ε ∧
    ∃ (ν : Measure ((Fin 2 → Fin n × (Fin D × Bool)) × (Fin 2 → Fin n × (Fin D × Bool)))) (_ : IsProbabilityMeasure ν),
      (∀ β, ν.real {β} = pp (pr (unif (Fin n × (Fin D × Bool)))) β) ∧
      Close (grad (ft b n) (lb D n) τ) 0 (hess (ft b n) τ 0) 0 ν (1 / (n * (D * 2))) 0.7 ((dirac 0).prod (stdGaussian E)) ε T ∧
      Win (grad (ft b n) (lb D n) τ) 0 (hess (ft b n) τ 0) 0 ν (1 / (n * (D * 2))) 0.7 ((dirac 0).prod (stdGaussian E)) 0.841 1.146 ε T₀ T ∧
      Cov (post (nll (ft b n) (lb D n) τ)) (grad (ft b n) (lb D n) τ) 0 (hess (ft b n) τ 0) 0 ν (1 / (n * (D * 2))) 0.7 (0.841 - ε) (1.146 + ε) := by
  intro ε ε0
  obtain ⟨a₁, main⟩ := BigLogit.main.{0} (E := E) (J := Fin 2) (A := max 1 τ) (lam := 1 / D) (β₀ := 1) (β₁ := 1) (γ₀ := 0.7) (γ₁ := 0.7)
    (C₀ := 8 * 0 ^ 4 + (1 ^ 4 / 2 + 1) * (Module.finrank ℝ E * (Module.finrank ℝ E + 2))) (by simp) one_pos (by norm_num)
  obtain ⟨T₀, T0, main⟩ := main ε ε0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₀, main⟩ := main T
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
  obtain ⟨m1, m2⟩ := main (n1.trans cn) (design D1 b n τ0)
  rw [card_eq] at m1
  obtain ⟨ν, hν, law⟩ := batch_ex (Fin 2) (Fin n × (Fin D × Bool))
  have c1 : (1 : ℝ) ≤ Fintype.card (Fin n × (Fin D × Bool)) := by rw [card_eq]; nlinarith
  have U : Setup (0 : E) 0 ν (1 / (n * (D * 2))) 0.7 ((dirac 0).prod (stdGaussian E)) 1 1 0.7 0.7
      (8 * 0 ^ 4 + (1 ^ 4 / 2 + 1) * (Module.finrank ℝ E * (Module.finrank ℝ E + 2))) :=
    ⟨by simp; positivity, law, cN.ge, cN.le, le_rfl, le_rfl, BigWarmData.start_mom c1 (by positivity) cN.le (by simp)⟩
  obtain ⟨w1, -, w2, -⟩ := m2 0 ν (1 / (n * (D * 2))) 0.7 ((dirac 0).prod (stdGaussian E)) U
  obtain ⟨w3, w4⟩ := w2 (rule D1 b τ0 ((Nat.le_ceil _).trans (by exact_mod_cast n2.trans cn)) n3)
  exact ⟨m1, ν, hν, law, w1, w3, w4⟩

/-- **The warm-up for the example**: from the mode the step of the warm-up works except with probability `exp (-c R)`. -/
theorem warm [Nontrivial E] {D : ℕ} (D1 : 1 ≤ D) (b : OrthonormalBasis (Fin D) ℝ E) {τ : ℝ} (τ0 : 0 ≤ τ) : ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧
    ∀ T : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ (ν : Measure ((Fin 2 → Fin n × (Fin D × Bool)) × (Fin 2 → Fin n × (Fin D × Bool)))) (_ : IsProbabilityMeasure ν),
      (∀ β, ν.real {β} = pp (pr (unif (Fin n × (Fin D × Bool)))) β) ∧ ∀ R : ℕ,
      (WarmUp.draws R ν E).real {ω | ¬Works (nll (ft b n) (lb D n) τ) (grad (ft b n) (lb D n) τ) 0 (hess (ft b n) τ 0) 0 ν 0.7 β₀ ε T₀ T
        (WarmUp.step (fun i => err (grad (ft b n) (lb D n) τ) i 0) ((Fintype.card (Fin n × (Fin D × Bool)) : ℝ) • hess (ft b n) τ 0) 0.7 ω)} ≤ exp (-(c * R)) := by
  obtain ⟨β₀, c, β0, c0, main⟩ := BigLogit.warm.{0} (E := E) (J := Fin 2) (A := max 1 τ) (lam := 1 / D) (γ₀ := 0.7) (γ₁ := 0.7) (C₀ := 0) (by simp) (by norm_num)
  refine ⟨β₀, c, β0, c0, fun ε ε0 => ?_⟩
  obtain ⟨T₀, T0, main⟩ := main ε ε0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₀, main⟩ := main T
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  obtain ⟨n1, n3⟩ := max_le_iff.1 hn
  have : Nonempty (Fin n) := ⟨⟨0, n3⟩⟩
  have : Nonempty (Fin D) := ⟨⟨0, D1⟩⟩
  have cn : n ≤ Fintype.card (Fin n × (Fin D × Bool)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨ν, hν, law⟩ := batch_ex (Fin 2) (Fin n × (Fin D × Bool))
  exact ⟨ν, hν, law, fun R => main (n1.trans cn) (design D1 b n τ0) 0 (by simp) ν law 0.7 le_rfl le_rfl R⟩

end RTS.BigLogitEx
