import RTS.LargeData.Logistic.LogisticWarmUp
import RTS.LargeData.Window.WarmUpWindowExample

/-!
# An example of data sets for logistic regression (paper: `prop:ld-logistic`)

Every vector of an orthonormal basis of a space of dimension `D` occurs `n` times as a feature with each of the two labels. The posterior has its mode at zero, and the data sets satisfy
`BigLogit.Design` with the same constants for every number `N = 2 D n` of data.

* `ft`, `lb`: the features and the labels. `design`: the assumptions on the data set.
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

end RTS.BigLogitEx
