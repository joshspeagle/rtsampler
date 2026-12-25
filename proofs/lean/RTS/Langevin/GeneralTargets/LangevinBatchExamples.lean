import RTS.Langevin.GeneralTargets.ProductCoordinates
import RTS.Accuracy.Contraction.LogisticContraction
import RTS.Bias.RadialTargets.RegularTargets
/-!
# Batches, a Gaussian target and logistic regression (paper: `thm:langevin-general`)

The hypotheses of `GelMain.main` hold for the standard normal law and for the posterior of logistic regression. The constants do not contain the
dimension.

* `batch`: the noise comes from batches of `B` data. The friction is `γ = h σ₁² / (2B)`, and one unit of time costs `B/h = σ₁² / (2γ)` gradients
  of single data for every batch size (`batch_cost`).
* `gauss`: the standard normal law in every dimension.
* `logTar`, `logistic`: logistic regression with a Gaussian prior.
* `product_equi`, `logistic_product`: product targets in equilibrium, and a product target that is not Gaussian.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GelEx
open Sampler GelScore GelRay GelRef GelRun GelMain GelCoord GrowRuns RateExample
open CostSequential (draws)

section general
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {M γ h : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

theorem batch_noise {h σ₁ : ℝ} (h0 : 0 < h) (σ0 : 0 ≤ σ₁) (B : ℕ) : √(2 * (h * σ₁ ^ 2 / (2 * B)) / h) = σ₁ / √B := by
  have e : 2 * (h * σ₁ ^ 2 / (2 * B)) / h = σ₁ ^ 2 / B := by field_simp
  rw [e, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq σ0]

/-- **The cost of a unit of time does not depend on the batch size.** There are `1/h` steps in a unit of time, and each step uses `B` data. -/
theorem batch_cost {h σ₁ : ℝ} (h0 : 0 < h) (σ0 : 0 < σ₁) {B : ℕ} (B0 : 0 < B) : (B : ℝ) / h = σ₁ ^ 2 / (2 * (h * σ₁ ^ 2 / (2 * B))) := by
  have b : (0 : ℝ) < B := by exact_mod_cast B0
  field_simp

/-- **Batches.** The gradient of one datum has a normal error with the standard deviation `σ₁` in every direction, and each step uses the mean
of `B` such gradients. Then the friction is `h σ₁² / (2B)`. -/
theorem batch (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (h1 : h ≤ 1) {σ₁ : ℝ} (σ0 : 0 ≤ σ₁) (B : ℕ) {T₀ : ℝ} {n : ℕ}
    (hn : n * h ≤ T₀) {κ : ℝ≥0∞} {μ : Measure (Phase E)} [SFinite μ] (hμ : μ ≤ κ • (law U).prod (unif E)) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (ray s h (σ₁ / √B)) q.1 ω n) (run (ref s (h * σ₁ ^ 2 / (2 * B)) h) (GelMain.start q) ω n))
      ∂draws (stdGaussian E) ∂μ.prod (stdGaussian E) ≤ κ * ENNReal.ofReal (cst M (h * σ₁ ^ 2 / (2 * B)) T₀ * (1 / dd + h ^ 2)) := by
  have := main T hD (γ := h * σ₁ ^ 2 / (2 * B)) (by positivity) h0 h1 hn hμ
  rwa [batch_noise h0 σ0] at this

/-- **The standard normal target.** Both chains start in equilibrium. The constant contains the friction and the length of time only. -/
theorem gauss (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {n : ℕ} (hn : n * h ≤ T₀) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (ray (fun x : E => -x) h √(2 * γ / h)) q.1 ω n) (run (ref (fun x : E => -x) γ h) (GelMain.start q) ω n))
      ∂draws (stdGaussian E) ∂((stdGaussian E).prod (unif E)).prod (stdGaussian E) ≤ ENNReal.ofReal (cst 1 γ T₀ * (1 / dd + h ^ 2)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have := main (gauss_tar (E := E)) hD g0 h0 h1 hn (κ := 1) (μ := (stdGaussian E).prod (unif E)) (by rw [gauss_law, one_smul])
  rwa [one_mul] at this

variable {ι : Type*} [Fintype ι]

/-- **Logistic regression.** The prior is normal with mean `μ₀` and precision `p`. The vector `b i` is the row `i` of the design matrix times the
sign of its label, and `Λ` is an upper bound for the eigenvalues of `∑ i, b i (b i)ᵀ`. The Lipschitz constant of the score is `p + Λ/4`. -/
theorem logTar {p Λ : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (Λ0 : 0 ≤ Λ) :
    Tar (pot p μ₀ b) (scr p μ₀ b) (p + Λ / 4) where
  grad := pot_grad p μ₀ b
  C1 := by
    unfold scr
    refine ((contDiff_id.sub contDiff_const).const_smul p).neg.add (ContDiff.sum fun i _ => ?_)
    exact ((contDiff_sigmoid.of_le le_top).comp (contDiff_const.inner ℝ contDiff_id).neg).smul contDiff_const
  M0 := by positivity
  lip x y := by rw [norm_sub_rev x y]; exact (tgt p0 μ₀ b hΛ Λ0).lip y x
  int := by
    have i := (BiasTame.expint_aux (E := E) (half_pos p0) 0).comp_sub_right μ₀
    have c : Continuous (pot p μ₀ b) := continuous_iff_continuousAt.mpr fun x => (pot_grad p μ₀ b x).continuousAt
    refine i.mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    refine exp_le_exp.mpr ?_
    have : 0 ≤ ∑ i, log (1 + exp (-⟪b i, x⟫)) := Finset.sum_nonneg fun i _ => log_nonneg (by linarith [exp_pos (-⟪b i, x⟫)])
    unfold pot; linarith

/-- **The ray tracer on the posterior of logistic regression.** The constant contains `p + Λ/4`, the friction and the length of time only. So the
bound is uniform over all data sets in all dimensions for which `p + Λ/4` has the same value. -/
theorem logistic {p Λ : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (Λ0 : 0 ≤ Λ)
    (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {n : ℕ} (hn : n * h ≤ T₀) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (ray (scr p μ₀ b) h √(2 * γ / h)) q.1 ω n) (run (ref (scr p μ₀ b) γ h) (GelMain.start q) ω n))
      ∂draws (stdGaussian E) ∂((law (pot p μ₀ b)).prod (unif E)).prod (stdGaussian E) ≤
        ENNReal.ofReal (cst (p + Λ / 4) γ T₀ * (1 / dd + h ^ 2)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have T := logTar p0 μ₀ b hΛ Λ0
  haveI := T.prob
  have := main T hD g0 h0 h1 hn (κ := 1) (μ := (law (pot p μ₀ b)).prod (unif E)) (by rw [one_smul])
  rwa [one_mul] at this

end general

variable {k : ℕ} {l s₁ : ℝ → ℝ} {M γ h : ℝ}

/-- **Product targets in equilibrium.** Every coordinate of the ray tracer is close to its one-dimensional reference chain. By `GelCoord.copies`
these `k` chains are independent copies of one stationary chain. -/
theorem product_equi (T : Tar l s₁ M) (hk : 2 ≤ k) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {n : ℕ} (hn : n * h ≤ T₀) (i : Fin k) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (((run (ray (lift s₁) h √(2 * γ / h)) q.1 ω n).1 i -
          (run (ref s₁ γ h) (q.1.1 i, ‖q.2‖ * (q.1.2 : Rn k) i) (fun m => ω m i) n).1) ^ 2 +
        (√k * ((run (ray (lift s₁) h √(2 * γ / h)) q.1 ω n).2 : Rn k) i -
          (run (ref s₁ γ h) (q.1.1 i, ‖q.2‖ * (q.1.2 : Rn k) i) (fun m => ω m i) n).2) ^ 2) ∂draws (stdGaussian (Rn k))
      ∂((law (sumU l)).prod (unif (Rn k))).prod (stdGaussian (Rn k)) ≤ ENNReal.ofReal (cst M γ T₀ * (1 / k + h ^ 2)) := by
  haveI := (prodTar (k := k) T).prob
  haveI : Nontrivial (Rn k) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have := product T hk g0 h0 h1 hn (κ := 1) (μ := (law (sumU l)).prod (unif (Rn k))) (by rw [one_smul]) (equi_sym T hk) i
  rwa [one_mul] at this

/-- **A product target that is not Gaussian**: `k` independent logistic regressions with one coefficient and the same data `b`. The condition on
the coordinates holds with the constant `p + (∑ b_i²)/4`. -/
theorem logistic_product {ι : Type*} [Fintype ι] {p : ℝ} (p0 : 0 < p) (b : ι → ℝ) :
    Tar (sumU (pot p 0 b) : Rn k → ℝ) (lift (scr p 0 b)) (p + (∑ i, b i ^ 2) / 4) := by
  refine prodTar (logTar p0 0 b (fun v => ?_) (Finset.sum_nonneg fun i _ => sq_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]; ring

end RTS.GelEx
