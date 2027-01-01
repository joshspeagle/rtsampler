import RTS.Directional.StepRule.BatchCovarianceSpread
import RTS.Directional.GaussianNoise.GaussianByCovariance

/-!
# The noise level of one datum (paper: `def:noise`, `res:varsigma`, `eq:whitening-J`)

`one` is the noise level of one datum. `batch_noise` is the noise of a batch drawn with replacement. `mode` gives the noise level at the
posterior mode in whitened coordinates, `bartlett` its value `N` in a model that fits, `near_mode` its change away from the mode, and
`linear_model` and `regression` the size of that change in a model with a linear predictor. `scatter_whitening` shows that whitening with
the scatter of the scores makes the noise at the mode isotropic. `rank_scatter` and `no_whitening` show that this needs more data than
parameters.
-/

open Finset
open scoped RealInnerProductSpace

namespace RTS.OneDatum

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [DecidableEq J]

/-- The mean of the per-datum gradients. -/
noncomputable def mn (a : ι → E) : E := (Fintype.card ι : ℝ)⁻¹ • ∑ j, a j

/-- The covariance of the gradient of a datum that is drawn uniformly. -/
noncomputable def Cov (a : ι → E) : E →L[ℝ] E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ j, (innerSL ℝ (a j - mn a)).smulRight (a j - mn a)

/-- The sum of the outer products. -/
noncomputable def scatter (a : ι → E) : E →L[ℝ] E := ∑ j, (innerSL ℝ (a j)).smulRight (a j)

noncomputable def tr (T : E →L[ℝ] E) : ℝ := LinearMap.trace ℝ E T.toLinearMap

/-- The noise level of one datum: `σ₁² = N² tr Cov_j(∇L_j) / D`. -/
noncomputable def one (a : ι → E) : ℝ := (Fintype.card ι : ℝ) ^ 2 * tr (Cov a) / Module.finrank ℝ E

theorem card_pos' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos

theorem Cov_apply (a : ι → E) (x : E) : Cov a x = (Fintype.card ι : ℝ)⁻¹ • ∑ j, ⟪a j - mn a, x⟫ • (a j - mn a) := by
  simp [Cov, _root_.sum_apply, inner_sub_left]
theorem scatter_apply (a : ι → E) (x : E) : scatter a x = ∑ j, ⟪a j, x⟫ • a j := by simp [scatter, _root_.sum_apply]

theorem Cov_form (a : ι → E) (x : E) : ⟪Cov a x, x⟫ = (Fintype.card ι : ℝ)⁻¹ * ∑ j, ⟪a j - mn a, x⟫ ^ 2 := by
  rw [Cov_apply, inner_smul_left, sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real]
  congr 1; exact sum_congr rfl fun j _ => by ring

theorem scatter_form (a : ι → E) (x : E) : ⟪scatter a x, x⟫ = ∑ j, ⟪a j, x⟫ ^ 2 := by
  rw [scatter_apply, sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real]
  exact sum_congr rfl fun j _ => by ring

theorem tr_form (T : E →L[ℝ] E) : tr T = ∑ i, ⟪T (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫ := by
  rw [tr, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  exact sum_congr rfl fun i _ => real_inner_comm _ _

theorem tr_smul (r : ℝ) (T : E →L[ℝ] E) : tr (r • T) = r * tr T := by
  rw [tr_form, tr_form, mul_sum]; exact sum_congr rfl fun i _ => by simp [inner_smul_left]

theorem tr_one : tr (1 : E →L[ℝ] E) = Module.finrank ℝ E := by
  rw [tr_form]; simp

theorem tr_scatter (a : ι → E) : tr (scatter a) = ∑ j, ‖a j‖ ^ 2 := by
  rw [tr_form]
  simp only [scatter_form]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left (a j)]
  exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

theorem Cov_scatter (a : ι → E) : Cov a = (Fintype.card ι : ℝ)⁻¹ • scatter fun j => a j - mn a := rfl

theorem tr_Cov (a : ι → E) : tr (Cov a) = (Fintype.card ι : ℝ)⁻¹ * ∑ j, ‖a j - mn a‖ ^ 2 := by
  rw [Cov_scatter, tr_smul, tr_scatter]

theorem centered (a : ι → E) : ∑ j, (a j - mn a) = 0 := by
  have := (card_pos' (ι := ι)).ne'
  rw [sum_sub_distrib, sum_const, card_univ, mn, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ this, one_smul, sub_self]

section batches

/-- The score of the whole data set, and its estimate from a batch. -/
noncomputable def score (a : ι → E) : E := -∑ j, a j
noncomputable def est (a : ι → E) (β : J → ι) : E := -((Fintype.card ι : ℝ) / Fintype.card J) • ∑ b, a (β b)

/-- The expectation over a batch that is drawn uniformly with replacement. -/
noncomputable def Ex (f : (J → ι) → ℝ) : ℝ := BatchVar.Ex (fun _ => (Fintype.card ι : ℝ)⁻¹) f

theorem w1 : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (card_pos' (ι := ι)).ne']

theorem est_err (hB : 0 < Fintype.card J) (a : ι → E) (β : J → ι) :
    est a β - score a = -((Fintype.card ι : ℝ) / Fintype.card J) • ∑ b, (a (β b) - mn a) := by
  have hb : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hn := (card_pos' (ι := ι)).ne'
  rw [est, score, sum_sub_distrib, sum_const, card_univ, mn, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_sub, smul_smul]
  have : -((Fintype.card ι : ℝ) / Fintype.card J) * (Fintype.card J * (Fintype.card ι : ℝ)⁻¹) = -1 := by field_simp
  rw [this]; module

/-- One direction of the error. -/
theorem batch_dir (hB : 0 < Fintype.card J) (a : ι → E) (e : E) :
    Ex (fun β : J → ι => ⟪est a β - score a, e⟫) = 0 ∧
      Ex (fun β : J → ι => ⟪est a β - score a, e⟫ ^ 2) = (Fintype.card ι : ℝ) ^ 2 / Fintype.card J * ⟪Cov a e, e⟫ := by
  have hb : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hn := (card_pos' (ι := ι)).ne'
  obtain ⟨g, hg⟩ : ∃ g : ι → ℝ, g = fun x => ⟪a x - mn a, e⟫ := ⟨_, rfl⟩
  have g0 : ∑ x, (Fintype.card ι : ℝ)⁻¹ * g x = 0 := by
    rw [← mul_sum, hg, ← sum_inner, centered, inner_zero_left, mul_zero]
  have e1 : ∀ β : J → ι, ⟪est a β - score a, e⟫ = -((Fintype.card ι : ℝ) / Fintype.card J) * ∑ b, g (β b) := fun β => by
    rw [est_err hB, inner_smul_left, sum_inner, hg]; rfl
  constructor
  · simp only [e1, Ex]
    rw [BatchVar.Ex_mul, BatchVar.Ex_sum]
    simp only [BatchVar.Ex_single w1, g0, sum_const_zero, mul_zero]
  · have e2 : ∀ β : J → ι, ⟪est a β - score a, e⟫ ^ 2 =
        ((Fintype.card ι : ℝ) / Fintype.card J) ^ 2 * ∑ b, ∑ b', g (β b) * g (β b') := fun β => by
      rw [e1, mul_pow, neg_sq, sq (∑ b, g (β b)), sum_mul_sum]
    simp only [e2, Ex]
    rw [BatchVar.Ex_mul, BatchVar.Ex_sum]
    simp only [BatchVar.Ex_sum]
    have e3 : ∀ b b' : J, BatchVar.Ex (fun _ => (Fintype.card ι : ℝ)⁻¹) (fun β : J → ι => g (β b) * g (β b')) =
        if b = b' then ⟪Cov a e, e⟫ else 0 := fun b b' => by
      split_ifs with h
      · subst h
        rw [BatchVar.Ex_single w1 b fun x => g x * g x, Cov_form, mul_sum, hg]
        exact sum_congr rfl fun x _ => by ring
      · rw [BatchVar.Ex_pair w1 h fun x y => g x * g y]
        have : ∀ x, ∑ y, (Fintype.card ι : ℝ)⁻¹ * (g x * g y) = g x * ∑ y, (Fintype.card ι : ℝ)⁻¹ * g y := fun x => by
          rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
        simp [this, g0]
    simp only [e3, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- **`def:noise`, a batch with replacement.** The estimate is unbiased with covariance `(N²/B) Cov_j(∇L_j)`, and its mean
square error is `σ² D` with `σ² = σ₁² / B`. -/
theorem batch_noise (hB : 0 < Fintype.card J) (hD : 0 < Module.finrank ℝ E) (a : ι → E) :
    (∀ e, Ex (fun β : J → ι => ⟪est a β - score a, e⟫) = 0) ∧
    (∀ e, Ex (fun β : J → ι => ⟪est a β - score a, e⟫ ^ 2) = ⟪(((Fintype.card ι : ℝ) ^ 2 / Fintype.card J) • Cov a) e, e⟫) ∧
      Ex (fun β : J → ι => ‖est a β - score a‖ ^ 2) = one a / Fintype.card J * Module.finrank ℝ E := by
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨fun e => (batch_dir hB a e).1, fun e => ?_, ?_⟩
  · rw [(batch_dir hB a e).2]
    change _ = ⟪((Fintype.card ι : ℝ) ^ 2 / Fintype.card J) • Cov a e, e⟫
    rw [inner_smul_left]; rfl
  · have : ∀ β : J → ι, ‖est a β - score a‖ ^ 2 = ∑ i, ⟪est a β - score a, stdOrthonormalBasis ℝ E i⟫ ^ 2 := fun β => by
      rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left (est a β - score a)]
      exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    simp only [this, Ex]
    rw [BatchVar.Ex_sum]
    have := fun i => (batch_dir (J := J) hB a (stdOrthonormalBasis ℝ E i)).2
    simp only [Ex] at this
    simp only [this]
    rw [← mul_sum, ← tr_form, one]
    field_simp

end batches

section mode

variable {L : ι → E → ℝ} {θ : E} {R : E →L[ℝ] E}

/-- The per-datum gradients in the coordinates `x` with parameter value `θ + R x`. For `R = H₀^{-1/2}` and `θ` the
posterior mode these are the whitened coordinates `x = H₀^{1/2} (θ' - θ)` of the paper. -/
noncomputable def whit (L : ι → E → ℝ) (θ : E) (R : E →L[ℝ] E) (x : E) (j : ι) : E := gradient (fun x => L j (θ + R x)) x

theorem whit_eq (hL : ∀ j, Differentiable ℝ (L j)) (hR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (x : E) (j : ι) :
    whit L θ R x j = R (gradient (L j) (θ + R x)) := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  have h1 : HasFDerivAt (fun x => θ + R x) R x := R.hasFDerivAt.const_add θ
  have h2 := ((hL j) (θ + R x)).hasGradientAt.hasFDerivAt
  have h3 := h2.comp x h1
  refine h3.congr_fderiv ?_
  ext e
  simp [hR]

theorem scatter_map (hR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (a : ι → E) (x : E) :
    scatter (fun j => R (a j)) x = R (scatter a (R x)) := by
  rw [scatter_apply, scatter_apply, map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, hR]

theorem Cov_of_zero {a : ι → E} (h : ∑ j, a j = 0) : Cov a = (Fintype.card ι : ℝ)⁻¹ • scatter a := by
  have : mn a = 0 := by rw [mn, h, smul_zero]
  rw [Cov_scatter]; simp only [this, sub_zero]

theorem whit_zero_sum (hL : ∀ j, Differentiable ℝ (L j)) (hR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫)
    (hm : ∑ j, gradient (L j) θ = 0) : ∑ j, whit L θ R 0 j = 0 := by
  simp only [whit_eq hL hR, map_zero, add_zero]
  rw [← map_sum, hm, map_zero]

/-- The covariance at the mode is the whitened scatter, without a remainder. -/
theorem Cov_mode (hL : ∀ j, Differentiable ℝ (L j)) (hR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (hm : ∑ j, gradient (L j) θ = 0) :
    Cov (whit L θ R 0) = (Fintype.card ι : ℝ)⁻¹ • (R ∘L (scatter fun j => gradient (L j) θ) ∘L R) := by
  rw [Cov_of_zero (whit_zero_sum hL hR hm)]
  congr 1
  ext x
  have : whit L θ R 0 = fun j => R (gradient (L j) θ) := by
    ext j; rw [whit_eq hL hR, map_zero, add_zero]
  rw [this, scatter_map hR]; rfl

/-- **`res:varsigma`, at the mode.** `σ₁² = N tr(R J R) / D` with `J` the scatter of the per-datum gradients. -/
theorem mode (hL : ∀ j, Differentiable ℝ (L j)) (hR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (hm : ∑ j, gradient (L j) θ = 0) :
    one (whit L θ R 0) = Fintype.card ι * tr (R ∘L (scatter fun j => gradient (L j) θ) ∘L R) / Module.finrank ℝ E := by
  have := (card_pos' (ι := ι)).ne'
  rw [one, Cov_mode hL hR hm, tr_smul]; field_simp

/-- **`res:varsigma`, the information identity.** If `R J R` is within `ε` of the identity, then `σ₁²` is within `ε N` of `N`.
With `J = H₀` and `R = H₀^{-1/2}` this gives `σ₁² = N`. -/
theorem bartlett (hD : 0 < Module.finrank ℝ E) (hL : ∀ j, Differentiable ℝ (L j)) (hR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫)
    (hm : ∑ j, gradient (L j) θ = 0) {ε : ℝ}
    (h : ∀ e, |⟪R ((scatter fun j => gradient (L j) θ) (R e)), e⟫ - ‖e‖ ^ 2| ≤ ε * ‖e‖ ^ 2) :
    |one (whit L θ R 0) - Fintype.card ι| ≤ ε * Fintype.card ι := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hD
  have hn := card_pos' (ι := ι)
  obtain ⟨T, hT⟩ : ∃ T : E →L[ℝ] E, T = R ∘L (scatter fun j => gradient (L j) θ) ∘L R := ⟨_, rfl⟩
  have key : |tr T - Module.finrank ℝ E| ≤ ε * Module.finrank ℝ E := by
    have e1 : tr T - Module.finrank ℝ E = ∑ i, (⟪T (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫ - 1) := by
      rw [tr_form, sum_sub_distrib]; simp
    rw [e1]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i, |⟪T (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫ - 1| ≤ ε := fun i => by
      have := h (stdOrthonormalBasis ℝ E i)
      simpa [hT] using this
    refine (sum_le_sum fun i _ => this i).trans ?_
    simp [mul_comm]
  rw [mode hL hR hm, ← hT]
  have e : (Fintype.card ι : ℝ) * tr T / Module.finrank ℝ E - Fintype.card ι =
      Fintype.card ι / Module.finrank ℝ E * (tr T - Module.finrank ℝ E) := by field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ (Fintype.card ι : ℝ) / Module.finrank ℝ E * (ε * Module.finrank ℝ E) := by gcongr
    _ = _ := by field_simp

/-- The square root of the noise level is a seminorm of the per-datum gradients. -/
theorem sqrt_one (a : ι → E) : √(one a) = √((Fintype.card ι : ℝ) / Module.finrank ℝ E) * ‖WithLp.toLp 2 fun j => a j - mn a‖ := by
  have hn := (card_pos' (ι := ι)).ne'
  rw [PiLp.norm_eq_of_L2, ← Real.sqrt_mul (by positivity), one, tr_Cov]
  congr 1; field_simp

theorem center_le (a : ι → E) : ‖WithLp.toLp 2 fun j => a j - mn a‖ ≤ ‖WithLp.toLp 2 a‖ := by
  have hn := (card_pos' (ι := ι)).ne'
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  have e : ∑ j, ‖a j - mn a‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 - Fintype.card ι * ‖mn a‖ ^ 2 := by
    have h1 : ∑ j, ⟪a j, mn a⟫ = Fintype.card ι * ‖mn a‖ ^ 2 := by
      have s : ∑ j, a j = (Fintype.card ι : ℝ) • mn a := by rw [mn, smul_smul, mul_inv_cancel₀ hn, one_smul]
      rw [← sum_inner, s, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, sum_const, card_univ, nsmul_eq_mul]
    ring
  simp only [e]
  have : 0 ≤ (Fintype.card ι : ℝ) * ‖mn a‖ ^ 2 := by positivity
  linarith

/-- The noise level changes by at most the change of the gradients. -/
theorem one_change (a b : ι → E) :
    |√(one a) - √(one b)| ≤ √((Fintype.card ι : ℝ) / Module.finrank ℝ E) * √(∑ j, ‖a j - b j‖ ^ 2) := by
  rw [sqrt_one, sqrt_one, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans ?_) (Real.sqrt_nonneg _)
  have e : (WithLp.toLp 2 fun j => a j - mn a) - (WithLp.toLp 2 fun j => b j - mn b) =
      WithLp.toLp 2 fun j => (a j - b j) - mn fun j => a j - b j := by
    ext j
    simp only [PiLp.sub_apply, mn, sum_sub_distrib, smul_sub]
    abel
  rw [e]
  refine (center_le _).trans (le_of_eq ?_)
  rw [PiLp.norm_eq_of_L2]

/-- **`res:varsigma`, away from the mode.** If the mean square change of the whitened per-datum gradients is at most
`Λ² |x|²`, then `|σ₁(x) - σ₁(0)| ≤ (N / D)^{1/2} Λ |x|`. -/
theorem near_mode {Λ : ℝ} (hΛ : 0 ≤ Λ) (x : E) (h : ∑ j, ‖whit L θ R x j - whit L θ R 0 j‖ ^ 2 ≤ Λ ^ 2 * ‖x‖ ^ 2) :
    |√(one (whit L θ R x)) - √(one (whit L θ R 0))| ≤ √((Fintype.card ι : ℝ) / Module.finrank ℝ E) * (Λ * ‖x‖) := by
  refine (one_change _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
  rw [← mul_pow, Real.sqrt_sq (by positivity)]

/-- **Models with a linear predictor.** For `L_j(θ) = φ_j(b_j · θ)` with `φ_j'` Lipschitz of constant `c`, whitened predictors
of squared length at most `p`, and `∑ (R b_j · x)² ≤ l |x|²`, the noise level satisfies
`|σ₁(x) - σ₁(0)| ≤ c (l p N / D)^{1/2} |x|`. For linear regression with unit noise `c = l = 1` and `p` is the largest leverage. -/
theorem linear_model {φ : ι → ℝ → ℝ} {b : ι → E} {c p l : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hl : 0 ≤ l)
    (hφ : ∀ j, Differentiable ℝ (φ j)) (hR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫)
    (lip : ∀ j s t, |deriv (φ j) s - deriv (φ j) t| ≤ c * |s - t|) (hb : ∀ j, ‖R (b j)‖ ^ 2 ≤ p)
    (hs : ∀ x, ∑ j, ⟪R (b j), x⟫ ^ 2 ≤ l * ‖x‖ ^ 2) (x : E) :
    |√(one (whit (fun j θ => φ j ⟪b j, θ⟫) θ R x)) - √(one (whit (fun j θ => φ j ⟪b j, θ⟫) θ R 0))| ≤
      c * √(l * p * (Fintype.card ι / Module.finrank ℝ E)) * ‖x‖ := by
  have hL : ∀ j, Differentiable ℝ fun θ : E => φ j ⟪b j, θ⟫ := fun j =>
    (hφ j).comp (innerSL ℝ (b j)).differentiable
  have g : ∀ j (y : E), gradient (fun θ : E => φ j ⟪b j, θ⟫) y = deriv (φ j) ⟪b j, y⟫ • b j := fun j y => by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    have h1 : HasFDerivAt (fun θ : E => ⟪b j, θ⟫) (innerSL ℝ (b j)) y := (innerSL ℝ (b j)).hasFDerivAt
    refine ((hφ j ⟪b j, y⟫).hasDerivAt.comp_hasFDerivAt y h1).congr_fderiv ?_
    ext e; simp
  have w : ∀ y j, whit (fun j θ => φ j ⟪b j, θ⟫) θ R y j = deriv (φ j) ⟪b j, θ + R y⟫ • R (b j) := fun y j => by
    rw [whit_eq hL hR, g, map_smul]
  have key := near_mode (L := fun j θ => φ j ⟪b j, θ⟫) (θ := θ) (R := R) (Λ := c * √(l * p)) (by positivity) x (by
    calc _ ≤ ∑ j, c ^ 2 * p * ⟪R (b j), x⟫ ^ 2 := by
          refine sum_le_sum fun j _ => ?_
          rw [w, w, ← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs]
          have h1 := lip j ⟪b j, θ + R x⟫ ⟪b j, θ + R 0⟫
          have h2 : ⟪b j, θ + R x⟫ - ⟪b j, θ + R 0⟫ = ⟪R (b j), x⟫ := by
            rw [map_zero, add_zero, inner_add_right, add_sub_cancel_left, hR]
          rw [h2] at h1
          have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [mul_pow, sq_abs ⟪R (b j), x⟫] at h3
          calc _ ≤ c ^ 2 * ⟪R (b j), x⟫ ^ 2 * p := mul_le_mul h3 (hb j) (sq_nonneg _) (by positivity)
            _ = _ := by ring
      _ = c ^ 2 * p * ∑ j, ⟪R (b j), x⟫ ^ 2 := by rw [mul_sum]
      _ ≤ c ^ 2 * p * (l * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (hs x) (by positivity)
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)
  refine key.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity) ((Fintype.card ι : ℝ) / Module.finrank ℝ E)]
  ring

/-- **Linear regression.** With `R = H₀^{-1/2}` for `H₀ = ∑ b_j b_jᵀ` and all leverages at most `κ D / N`, the noise level
changes by at most `κ^{1/2} |x|`, which is a relative change of order `|x| / N^{1/2}`. -/
theorem regression {b : ι → E} {y : ι → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hD : 0 < Module.finrank ℝ E)
    (hR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (hH : ∀ x, R (scatter b (R x)) = x)
    (lev : ∀ j, ‖R (b j)‖ ^ 2 ≤ κ * Module.finrank ℝ E / Fintype.card ι) (x : E) :
    |√(one (whit (fun j θ => (y j - ⟪b j, θ⟫) ^ 2 / 2) θ R x)) - √(one (whit (fun j θ => (y j - ⟪b j, θ⟫) ^ 2 / 2) θ R 0))| ≤
      √κ * ‖x‖ := by
  have hn := (card_pos' (ι := ι)).ne'
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have dφ : ∀ j s, HasDerivAt (fun s : ℝ => (y j - s) ^ 2 / 2) (s - y j) s := fun j s => by
    have := (((hasDerivAt_id s).const_sub (y j)).pow 2).div_const 2
    refine this.congr_deriv ?_
    simp; ring
  have := linear_model (φ := fun j s => (y j - s) ^ 2 / 2) (b := b) (c := 1) (l := 1) (θ := θ) (R := R)
    (p := κ * Module.finrank ℝ E / Fintype.card ι) zero_le_one (by positivity) zero_le_one
    (fun j s => (dφ j s).differentiableAt) hR (fun j s t => by rw [(dφ j s).deriv, (dφ j t).deriv]; simp) lev
    (fun x => by
      have h1 := scatter_form (fun j => R (b j)) x
      rw [scatter_map hR, hH, real_inner_self_eq_norm_sq] at h1
      rw [← h1, one_mul]) x
  refine this.trans (le_of_eq ?_)
  rw [one_mul]; congr 2; field_simp

/-- **`eq:whitening-J`.** With the coordinates whitened by the scatter `J` of the gradients at the mode, the covariance of the
noise of a batch of size `B` at the mode is `(N / B) I`, and `σ₁² = N`. -/
theorem scatter_whitening (hD : 0 < Module.finrank ℝ E) (hL : ∀ j, Differentiable ℝ (L j)) (hR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫)
    (hm : ∑ j, gradient (L j) θ = 0) (hJ : ∀ x, R ((scatter fun j => gradient (L j) θ) (R x)) = x) (B : ℝ) :
    ((Fintype.card ι : ℝ) ^ 2 / B) • Cov (whit L θ R 0) = ((Fintype.card ι : ℝ) / B) • (1 : E →L[ℝ] E) ∧
      one (whit L θ R 0) = Fintype.card ι := by
  have hn := (card_pos' (ι := ι)).ne'
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have e : (R ∘L (scatter fun j => gradient (L j) θ) ∘L R) = (1 : E →L[ℝ] E) := by ext x; exact hJ x
  constructor
  · rw [Cov_mode hL hR hm, e, smul_smul]; congr 1; field_simp
  · rw [mode hL hR hm, e, tr_one]; field_simp

/-- The scatter of vectors that sum to zero has rank at most one less than their number. -/
theorem rank_scatter {a : ι → E} (h : ∑ j, a j = 0) :
    Module.finrank ℝ (LinearMap.range (scatter a).toLinearMap) ≤ Fintype.card ι - 1 := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have sub : LinearMap.range (scatter a).toLinearMap ≤ Submodule.span ℝ (((univ.erase j₀).image a : Finset E) : Set E) := by
    rintro _ ⟨x, rfl⟩
    change scatter a x ∈ _
    have mem : ∀ j, a j ∈ Submodule.span ℝ (((univ.erase j₀).image a : Finset E) : Set E) := fun j => by
      rcases eq_or_ne j j₀ with rfl | hj
      · have : a j = -∑ i ∈ univ.erase j, a i := by
          rw [← add_sum_erase univ a (mem_univ j)] at h
          exact eq_neg_of_add_eq_zero_left h
        rw [this]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => Submodule.subset_span ?_)
        exact_mod_cast mem_image_of_mem a hi
      · exact Submodule.subset_span (by exact_mod_cast mem_image_of_mem a (mem_erase.mpr ⟨hj, mem_univ j⟩))
    rw [scatter_apply]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mem j)
  refine (Submodule.finrank_mono sub).trans ((finrank_span_finset_le_card _).trans (card_image_le.trans ?_))
  rw [card_erase_of_mem (mem_univ _), card_univ]

/-- With at most `D` data the scatter at the mode cannot be whitened. -/
theorem no_whitening {a : ι → E} (h : ∑ j, a j = 0) (hN : Fintype.card ι ≤ Module.finrank ℝ E) :
    ¬ ∃ R : E →L[ℝ] E, ∀ x, R (scatter a (R x)) = x := by
  rintro ⟨R, hR⟩
  have inj : Function.Injective R := fun x y hxy => by rw [← hR x, hxy, hR y]
  have sj : Function.Surjective R := LinearMap.surjective_of_injective (f := R.toLinearMap) inj
  have s2 : Function.Injective (scatter a) := fun x y hxy => by
    obtain ⟨x', rfl⟩ := sj x
    obtain ⟨y', rfl⟩ := sj y
    have := congrArg R hxy
    rw [hR, hR] at this; rw [this]
  have r := rank_scatter h
  rw [LinearMap.finrank_range_of_inj (f := (scatter a).toLinearMap) s2] at r
  have := Fintype.card_pos (α := ι)
  omega

end mode

end RTS.OneDatum
