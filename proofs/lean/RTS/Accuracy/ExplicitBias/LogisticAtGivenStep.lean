import RTS.Accuracy.ExplicitBias.BiasAtGivenStep
import RTS.Accuracy.ExplicitBias.ExplicitBiasLogistic

/-!
# Examples for the speed of convergence and the bias at a given step

This file belongs to the second online appendix of the paper on mini-batches, to the example after `thm:f-bias`. The theorems in `BiasAtGivenStep` have the printed hypotheses.
Here all of these hypotheses are shown to hold.

* `logistic`: logistic regression with a normal prior and uniform draws from the data. If the friction is larger than `5 √Λ`, then all conditions of `thm:f-speed`(ii) and
  `thm:f-bias` hold for every small step, with the numbers `Λ`, `Λ₃`, `e`, `β`, `ℓ` and `σ` that the text names.
* `constant_errors`: errors that do not depend on the position, for every posterior of the section. All conditions of `thm:f-speed`(i) and `thm:f-bias` hold for every small step.

The row `i` of the design matrix times the sign of its label is `b i`, the prior precision is `p`, and `a` is the largest eigenvalue of `∑ i, b i (b i)ᵀ`.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.LogisticAtGivenStep

open BatchVar RateBatch RateAlgo RateGeneral RateExample BiasAtGivenStep

/-! ### The posterior -/

section target

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] {p a r : ℝ} {b : ι → E}

theorem loss_smooth (p : ℝ) (μ₀ : E) (b : ι → E) : ContDiff ℝ 2 (pot p μ₀ b) := by
  unfold pot
  refine (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).add (ContDiff.sum fun i _ => ?_)
  have h1 : ContDiff ℝ 2 fun x : E => 1 + exp (-⟪b i, x⟫) := contDiff_const.add (contDiff_const.inner ℝ contDiff_id).neg.exp
  exact h1.log fun x => by positivity

theorem hes_form (p : ℝ) (b : ι → E) (x v : E) :
    ⟪hes p b x v, v⟫ = p * ‖v‖ ^ 2 + ∑ i, sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫)) * ⟪b i, v⟫ ^ 2 := by
  rw [hes_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sum_inner]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_smul_left]; ring

variable [CompleteSpace E]

theorem loss_gradient (p : ℝ) (μ₀ : E) (b : ι → E) : gradient (pot p μ₀ b) = fun x => -scr p μ₀ b x :=
  funext fun x => (pot_grad p μ₀ b x).gradient

/-- The Hessian of the negative log posterior density. -/
theorem loss_hess (p : ℝ) (μ₀ : E) (b : ι → E) (x : E) : hess (pot p μ₀ b) x = hes p b x := by
  have k : HasFDerivAt (fun x => -scr p μ₀ b x) (- -hes p b x) x := (scr_deriv p μ₀ b x).neg
  rw [hess, loss_gradient, k.fderiv, neg_neg]

end target

section conditions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {p a r : ℝ} {b : ι → E}

/-- **The curvature** lies between the prior precision `p` and `Λ = p + a / 4`. -/
theorem strong [MeasurableSpace E] [BorelSpace E] (p0 : 0 < p) (μ₀ : E) (hr : ∀ i, ‖b i‖ ≤ r) (r0 : 0 ≤ r) (hA : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ a * ‖v‖ ^ 2) (a0 : 0 ≤ a)
    {m : E} (hm : scr p μ₀ b m = 0) : StrongLoss (pot p μ₀ b) m p (p + a / 4) where
  lam_pos := p0
  le := by linarith
  smooth := loss_smooth p μ₀ b
  lower x u := by
    rw [loss_hess, hes_form]
    have : 0 ≤ ∑ i, sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫)) * ⟪b i, u⟫ ^ 2 := sum_nonneg fun i _ => mul_nonneg (quarter _).1 (sq_nonneg _)
    linarith
  upper x u := by
    rw [loss_hess, hes_form]
    have : ∑ i, sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫)) * ⟪b i, u⟫ ^ 2 ≤ ∑ i, 1 / 4 * ⟪b i, u⟫ ^ 2 :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (quarter _).2 (sq_nonneg _)
    rw [← mul_sum] at this
    linarith [hA u]
  minimum x := by
    have k : 0 ≤ pot p μ₀ b x + -pot p μ₀ b m := (NearEx.pot_ok p0 μ₀ b hr r0 hA a0 hm).pos x
    linarith

/-- **The Hessian has the Lipschitz constant `Λ₃ = r a / 10`.** -/
theorem third (μ₀ : E) (hr : ∀ i, ‖b i‖ ≤ r) (r0 : 0 ≤ r) (hA : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ a * ‖v‖ ^ 2) (a0 : 0 ≤ a) (x y u : E) :
    ‖hess (pot p μ₀ b) x u - hess (pot p μ₀ b) y u‖ ≤ r / 10 * a * ‖x - y‖ * ‖u‖ := by
  have e : hes p b x u - hes p b y u = (hes p b x - hes p b y) u := rfl
  rw [loss_hess, loss_hess, e, show r / 10 * a = a * r / 10 by ring]
  exact (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right (NearEx.hes_lip b hr r0 hA a0 x y) (norm_nonneg u))

omit [FiniteDimensional ℝ E] in
/-- **The fourth moments of the errors**, with `σ² = 4 N² r² / (B - 2)` for `N` data. -/
theorem fourth [Nonempty ι] (hr : ∀ i, ‖b i‖ ≤ r) {B σ : ℝ} (B2 : 2 < B) (hσ : σ ^ 2 = 4 * Fintype.card ι ^ 2 * r ^ 2 / (B - 2)) (x : E) :
    ∑ i, (Fintype.card ι : ℝ)⁻¹ * ‖err b i x‖ ^ 4 ≤ (B - 2) ^ 2 * σ ^ 4 := by
  have n : B - 2 ≠ 0 := by linarith
  have e : (B - 2) ^ 2 * σ ^ 4 = (2 * Fintype.card ι * r) ^ 4 := by
    rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ]; field_simp; ring
  rw [e]
  calc _ ≤ ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ * (2 * Fintype.card ι * r) ^ 4 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (err_bd hr i x) 4) (by positivity)
    _ = _ := by rw [← sum_mul, unif_sum, one_mul]

end conditions

/-! ### The examples -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]

/-- Batches of independent uniform draws from the data. -/
theorem uniform_batches : ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧ ∀ c, ν.real {c} = CutSharp.pp (pr fun _ => (Fintype.card ι : ℝ)⁻¹) c := by
  have p0 : ∀ β : J → ι, 0 ≤ pr (fun _ => (Fintype.card ι : ℝ)⁻¹) β := pr_nonneg fun _ => by positivity
  have p1 : ∑ β : J → ι, pr (fun _ => (Fintype.card ι : ℝ)⁻¹) β = 1 := pr_sum unif_sum
  exact CutSharp.law_batch (μ := CutSharp.pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹)) (fun c => mul_nonneg (p0 _) (p0 _))
    (by simp only [CutSharp.pp, Fintype.sum_prod_type, ← mul_sum, p1, mul_one])

/-- **Logistic regression with a normal prior.** The rows of the design matrix have at most the length `r`, and the batches have `B ≥ 4` independent uniform draws from
`N = card ι` data. Let `Λ = p + a / 4`, `Λ₃ = r a / 10`, `e = 2 N r`, `β = e²`, `ℓ = N r² / 2` and `σ² = 4 N² r² / (B - 2)`. If `γ > 5 √Λ`, then every small step satisfies
the conditions `eq:e-step` and `eq:e-noise`, and the bias under the stationary law is at most `h² C_* / p`. -/
theorem logistic {p a r γ σ B : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hr : ∀ i, ‖b i‖ ≤ r) (hA : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ a * ‖v‖ ^ 2) (a0 : 0 ≤ a)
    (hN : 2 ≤ Fintype.card J) (hB : B = 2 * Fintype.card J) (hγ : 5 * √(p + a / 4) < γ) (σ0 : 0 ≤ σ) (hσ : σ ^ 2 = 4 * Fintype.card ι ^ 2 * r ^ 2 / (B - 2)) :
    ∃ (ν : Measure ((J → ι) × (J → ι))) (_ : IsProbabilityMeasure ν) (m : E), (∀ c, ν.real {c} = CutSharp.pp (pr fun _ => (Fintype.card ι : ℝ)⁻¹) c) ∧
      StrongLoss (pot p μ₀ b) m p (p + a / 4) ∧ ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → h * σ ≤ 1 ∧
        NoiseStep h γ p (p + a / 4) (2 * Fintype.card ι * r) (Fintype.card ι * r ^ 2 / 2) ((2 * Fintype.card ι * r) ^ 2) B (Module.finrank ℝ E) ∧
        ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν (fun x => -gradient (pot p μ₀ b) x) (err b) h γ ∘ₘ μs = μs ∧
          ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → |∫ q, f q.1 ∂μs - ∫ x, f x ∂posterior volume (pot p μ₀ b)| ≤
            h ^ 2 * Cstar γ (p + a / 4) (r / 10 * a) σ (Fintype.card ι * r ^ 2 / 2) B (Module.finrank ℝ E) / p := by
  have r0 : 0 ≤ r := by obtain ⟨i⟩ := ‹Nonempty ι›; exact (norm_nonneg _).trans (hr i)
  have H := err_ok hr
  obtain ⟨m, hm⟩ := RateKernel.zero_exists (tgt p0 μ₀ b hA a0)
  have P := strong p0 μ₀ hr r0 hA a0 hm
  obtain ⟨ν, pν, hν⟩ := uniform_batches (J := J) (ι := ι)
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have B2 : 2 < B := by rw [hB]; linarith
  obtain ⟨h₀, h00, sm⟩ := all_small_steps p0 P.Lam_pos hγ (2 * Fintype.card ι * r) (Fintype.card ι * r ^ 2 / 2) ((2 * Fintype.card ι * r) ^ 2)
    (D := Module.finrank ℝ E) B2
  have γ0 : 0 < γ := lt_of_le_of_lt (by positivity) hγ
  refine ⟨ν, pν, m, hν, P, min h₀ (1 / (σ + 1)), by positivity, fun h h0 hh => ?_⟩
  have C := sm h h0 (hh.trans (min_le_left _ _))
  have n2 : h * σ ≤ 1 := by
    have := hh.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨μs, a1, a2, -⟩ := speed (ν := ν) P H hN hν h0 γ0 (hB ▸ C)
  exact ⟨n2, C, μs, a1, a2, fun f hf => bias P (third μ₀ hr r0 hA a0) H hN hν h0 γ0 hB C σ0 n2 (fourth hr B2 hσ) a2 hf⟩

/-- **Errors that do not depend on the position.** The posterior is any one of the section, and the errors `ζ i` are any vectors with the mean zero. If `γ > 5 √Λ`, then
every small step satisfies all conditions of `speed_constant` and `bias_constant`. -/
theorem constant_errors {L : E → ℝ} {m : E} {lam Lam Lam₃ γ B : ℝ} (P : StrongLoss L m lam Lam)
    (third : ∀ x y u, ‖hess L x u - hess L y u‖ ≤ Lam₃ * ‖x - y‖ * ‖u‖) (ζ : ι → E) (m0 : ∑ i, (Fintype.card ι : ℝ)⁻¹ • ζ i = 0) (hN : 2 ≤ Fintype.card J)
    (hB : B = 2 * Fintype.card J) (hγ : 5 * √Lam < γ) :
    ∃ (ν : Measure ((J → ι) × (J → ι))) (_ : IsProbabilityMeasure ν) (S2 σ : ℝ), (∀ c, ν.real {c} = CutSharp.pp (pr fun _ => (Fintype.card ι : ℝ)⁻¹) c) ∧
      0 ≤ S2 ∧ (∀ e, ⟪Cv (fun _ => (Fintype.card ι : ℝ)⁻¹) ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2) ∧ 0 ≤ σ ∧ ∑ i, (Fintype.card ι : ℝ)⁻¹ * ‖ζ i‖ ^ 4 ≤ (B - 2) ^ 2 * σ ^ 4 ∧
      ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → 5 * h * √Lam ≤ 1 - exp (-γ * h) ∧ h * S2 ≤ γ * B ∧ h * σ ≤ 1 ∧
        ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν (fun x => -gradient L x) (fun i _ => ζ i) h γ ∘ₘ μs = μs ∧
          ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) →
            |∫ q, f q.1 ∂μs - ∫ x, f x ∂posterior volume L| ≤ h ^ 2 * Cstar γ Lam Lam₃ σ 0 B (Module.finrank ℝ E) / lam := by
  have w0 : ∀ _ : ι, 0 ≤ (Fintype.card ι : ℝ)⁻¹ := fun _ => by positivity
  obtain ⟨ν, pν, hν⟩ := uniform_batches (J := J) (ι := ι)
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have B2 : 0 < B - 2 := by rw [hB]; linarith
  have γ0 : 0 < γ := lt_of_le_of_lt (by positivity) hγ
  -- a bound for all errors
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ i, ‖ζ i‖ := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have le : ∀ i, ‖ζ i‖ ≤ M := fun i => by rw [hM]; exact single_le_sum (f := fun i => ‖ζ i‖) (fun i _ => norm_nonneg _) (mem_univ i)
  have cov := cov_le w0 unif_sum le
  have s2 : (M / √(B - 2)) ^ 2 = M ^ 2 / (B - 2) := by rw [div_pow, Real.sq_sqrt B2.le]
  have four : ∑ i, (Fintype.card ι : ℝ)⁻¹ * ‖ζ i‖ ^ 4 ≤ (B - 2) ^ 2 * (M / √(B - 2)) ^ 4 := by
    have e : (B - 2) ^ 2 * (M / √(B - 2)) ^ 4 = M ^ 4 := by
      rw [show (M / √(B - 2)) ^ 4 = ((M / √(B - 2)) ^ 2) ^ 2 by ring, s2]; field_simp
    rw [e]
    calc _ ≤ ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ * M ^ 4 :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le i) 4) (w0 i)
      _ = _ := by rw [← sum_mul, unif_sum, one_mul]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = M / √(B - 2) := ⟨_, rfl⟩
  rw [← hσ] at four
  have σ0 : 0 ≤ σ := by rw [hσ]; positivity
  obtain ⟨h₀, h00, sm⟩ := all_small_steps P.lam_pos P.Lam_pos hγ 0 0 0 (D := 0) (B := B) (by linarith)
  have gB : 0 < γ * B := mul_pos γ0 (by linarith)
  refine ⟨ν, pν, M ^ 2, σ, hν, sq_nonneg _, cov, σ0, four, min h₀ (min (1 / (σ + 1)) (γ * B / (M ^ 2 + 1))), by positivity, fun h h0 hh => ?_⟩
  have step := (sm h h0 (hh.trans (min_le_left _ _))).step
  have n2 : h * σ ≤ 1 := by
    have := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have n1 : h * M ^ 2 ≤ γ * B := by
    have := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨μs, a1, a2, -⟩ := speed_constant (ν := ν) P w0 unif_sum m0 hN hν h0 γ0 step cov (sq_nonneg _) hB rfl rfl rfl rfl rfl rfl
  exact ⟨step, n1, n2, μs, a1, a2, fun f hf => bias_constant P third w0 unif_sum m0 hN hν h0 γ0 step hB cov (sq_nonneg _) n1 σ0 n2 four a2 hf⟩

end RTS.LogisticAtGivenStep
