import RTS.Accuracy.Contraction.PositionDependentErrors

/-!
# Logistic regression satisfies the conditions of the mixing theorems (paper: `thm:contraction`)

The target is the posterior of logistic regression with a Gaussian prior of precision `p` and mean `μ₀`. The vector `b i` is the row `i` of the
design matrix times the sign of its label. The curvature lies between `p` and `p + Λ / 4`, where `Λ` is the largest eigenvalue of `∑ i, b i (b i)ᵀ`.

* `logistic`: draws with replacement have score errors that depend on the position. `RateGeneral.mixing_general` applies for every refresh rate
  above `5 √M` and every small step.
* `location`: Gaussian observations with a mean that has the logistic target as its prior. The score errors do not depend on the position, and
  `RateAlgo.mixing_additive` applies for noise of any size.
* `exact_gradient`: `RateLaw.mixing2` for exact gradients.
* `small_of`, `small_all`: simple conditions that imply `RateGeneral.Small`, and all small steps satisfy them.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateExample

open AlgoTwo BatchVar RateForm RateTarget RatePair RateEnergy RateKernel RateDrift RateTransport RateMixing RateLaw RateCut RateBatch
  RandomStep RefreshExpansion RateAlgo RateGeneral

/-! ### The conditions on the step -/

/-- `5 √M h ≤ 1 - e^{-γ h}` holds up to the step `1 / (5 √M) - 1 / γ`. -/
theorem geo_of {h γ M : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (M0 : 0 < M) (hh : h ≤ 1 / (5 * √M) - 1 / γ) : 5 * √M * h ≤ 1 - exp (-γ * h) := by
  have r0 : 0 < √M := Real.sqrt_pos.mpr M0
  have g0 : 0 < γ * h := mul_pos γ0 h0
  have a : exp (-γ * h) ≤ 1 / (1 + γ * h) := by
    rw [show -γ * h = -(γ * h) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (γ * h)])
  have b : 5 * √M * h ≤ 1 - 1 / (1 + γ * h) := by
    rw [show 1 - 1 / (1 + γ * h) = γ * h / (1 + γ * h) by field_simp; ring, le_div_iff₀ (by positivity)]
    have c : 5 * √M * γ * h ≤ γ - 5 * √M := by
      have := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 5 * √M * γ)
      have e : 5 * √M * γ * (1 / (5 * √M) - 1 / γ) = γ - 5 * √M := by field_simp
      rwa [e] at this
    nlinarith
  linarith

theorem sq_geo {h γ M : ℝ} (h0 : 0 < h) (M0 : 0 < M) (hh : 5 * √M * h ≤ 1 - exp (-γ * h)) : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2 := by
  have : 25 * (h ^ 2 * M) = (5 * √M * h) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt M0.le]; ring
  rw [this]
  exact pow_le_pow_left₀ (by positivity) hh 2

/-- **Simple conditions**: each one is an upper bound for the step. -/
theorem small_of {h γ m M Bn ℓd S2 N D : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (m0 : 0 < m) (M0 : 0 < M) (D0 : 0 ≤ D) (N2 : 2 ≤ N)
    (h1 : h ≤ 1 / (5 * √M) - 1 / γ) (h2 : 46 * (h * S2) ^ 2 ≤ 4 * N ^ 2 * m) (h3 : 36 * h * ℓd ^ 2 ≤ N * m * √M)
    (h4 : (h * (Bn * ℓd)) ^ 2 * (1452 * Bn ^ 2 / M + 10890 * D) ≤ m ^ 2 * (N - 1) ^ 2) : Small h γ m M Bn ℓd S2 N D := by
  have g := geo_of h0 γ0 M0 h1
  have r0 : 0 < √M := Real.sqrt_pos.mpr M0
  have n1 : 0 < N - 1 := by linarith
  have N0 : 0 < N := by linarith
  have g0 : 0 < 1 - exp (-γ * h) := lt_of_lt_of_le (by positivity) g
  refine ⟨sq_geo h0 M0 g, ?_, ?_, ?_⟩
  · calc _ = h ^ 2 * (46 * (h * S2) ^ 2) / (4 * N ^ 2) := by field_simp; ring
      _ ≤ h ^ 2 * (4 * N ^ 2 * m) / (4 * N ^ 2) := by gcongr
      _ = _ := by field_simp
  · calc _ = 5 * h * (36 * h * ℓd ^ 2) / N := by ring
      _ ≤ 5 * h * (N * m * √M) / N := by gcongr
      _ = m * (5 * √M * h) := by field_simp
      _ ≤ _ := by gcongr
  · have a : 36300 * h ^ 2 * Bn ^ 2 / (1 - exp (-γ * h)) ^ 2 ≤ 1452 * Bn ^ 2 / M := by
      rw [div_le_div_iff₀ (by positivity) M0]
      have := mul_le_mul_of_nonneg_left (sq_geo h0 M0 g) (by positivity : 0 ≤ 1452 * Bn ^ 2)
      linarith
    calc _ ≤ (h * (Bn * ℓd / (N - 1))) ^ 2 * (1452 * Bn ^ 2 / M + 10890 * D) := by gcongr
      _ = (h * (Bn * ℓd)) ^ 2 * (1452 * Bn ^ 2 / M + 10890 * D) / (N - 1) ^ 2 := by field_simp
      _ ≤ m ^ 2 * (N - 1) ^ 2 / (N - 1) ^ 2 := by gcongr
      _ = _ := by field_simp

/-- **All small steps satisfy the conditions** when the refresh rate is above `5 √M`. -/
theorem small_all {γ m M : ℝ} (m0 : 0 < m) (M0 : 0 < M) (hγ : 5 * √M < γ) (Bn ℓd S2 : ℝ) {N D : ℝ} (D0 : 0 ≤ D) (N2 : 2 ≤ N) :
    ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → Small h γ m M Bn ℓd S2 N D := by
  have r0 : 0 < √M := Real.sqrt_pos.mpr M0
  have γ0 : 0 < γ := lt_trans (by positivity) hγ
  have n1 : 0 < N - 1 := by linarith
  have N0 : 0 < N := by linarith
  have a1 : 0 < 1 / (5 * √M) - 1 / γ := by rw [sub_pos]; exact one_div_lt_one_div_of_lt (by positivity) hγ
  obtain ⟨X, hX⟩ : ∃ X, X = 1452 * Bn ^ 2 / M + 10890 * D := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  -- each condition holds for small steps
  have key : ∀ (A c : ℝ), 0 ≤ A → 0 < c → ∃ δ > 0, ∀ h, 0 < h → h ≤ δ → A * h ≤ c := fun A c A0 c0 => by
    refine ⟨c / (A + 1), by positivity, fun h h0 hh => ?_⟩
    rw [le_div_iff₀ (by positivity)] at hh
    nlinarith
  obtain ⟨d2, d20, k2⟩ := key (46 * S2 ^ 2) (4 * N ^ 2 * m) (by positivity) (by positivity)
  obtain ⟨d3, d30, k3⟩ := key (36 * ℓd ^ 2) (N * m * √M) (by positivity) (by positivity)
  obtain ⟨d4, d40, k4⟩ := key ((Bn * ℓd) ^ 2 * X) (m ^ 2 * (N - 1) ^ 2) (by positivity) (by positivity)
  refine ⟨min (min (1 / (5 * √M) - 1 / γ) 1) (min d2 (min d3 d4)), by positivity, fun h h0 hh => ?_⟩
  simp only [le_min_iff] at hh
  obtain ⟨⟨e1, e0⟩, e2, e3, e4⟩ := hh
  have sq : h ^ 2 ≤ h := by nlinarith
  refine small_of h0 γ0 m0 M0 D0 N2 e1 ?_ ?_ ?_
  · calc _ = 46 * S2 ^ 2 * h ^ 2 := by ring
      _ ≤ 46 * S2 ^ 2 * h := by gcongr
      _ ≤ _ := k2 h h0 e2
  · calc _ = 36 * ℓd ^ 2 * h := by ring
      _ ≤ _ := k3 h h0 e3
  · rw [← hX]
    calc _ = (Bn * ℓd) ^ 2 * X * h ^ 2 := by ring
      _ ≤ (Bn * ℓd) ^ 2 * X * h := by gcongr
      _ ≤ _ := k4 h h0 e4

/-! ### The target -/

section target

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The potential: a Gaussian prior and the logistic loss. -/
noncomputable def pot (p : ℝ) (μ₀ : E) (b : ι → E) (x : E) : ℝ := p / 2 * ‖x - μ₀‖ ^ 2 + ∑ i, log (1 + exp (-⟪b i, x⟫))

/-- The score. -/
noncomputable def scr (p : ℝ) (μ₀ : E) (b : ι → E) (x : E) : E := -(p • (x - μ₀)) + ∑ i, sigmoid (-⟪b i, x⟫) • b i

/-- The Hessian of the potential. -/
noncomputable def hes (p : ℝ) (b : ι → E) (x : E) : E →L[ℝ] E :=
  p • ContinuousLinearMap.id ℝ E +
    ∑ i, (sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫))) • (innerSL ℝ (b i)).smulRight (b i)

theorem hes_apply (p : ℝ) (b : ι → E) (x v : E) :
    hes p b x v = p • v + ∑ i, (sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫))) • (⟪b i, v⟫ • b i) := by
  unfold hes
  rw [_root_.add_apply, _root_.sum_apply]
  rfl

theorem quarter (t : ℝ) : 0 ≤ sigmoid t * (1 - sigmoid t) ∧ sigmoid t * (1 - sigmoid t) ≤ 1 / 4 :=
  ⟨mul_nonneg (sigmoid_nonneg t) (by linarith [sigmoid_le_one t]), by nlinarith [sq_nonneg (sigmoid t - 1 / 2)]⟩

theorem sig_lip (s t : ℝ) : |sigmoid s - sigmoid t| ≤ 1 / 4 * |s - t| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := 1 / 4) (f := sigmoid)
    (fun x _ => (hasDerivAt_sigmoid x).hasDerivWithinAt)
    (fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (quarter x).1]; exact (quarter x).2) convex_univ (Set.mem_univ t) (Set.mem_univ s)
  simpa using this

theorem scr_deriv (p : ℝ) (μ₀ : E) (b : ι → E) (x : E) : HasFDerivAt (scr p μ₀ b) (-(hes p b x)) x := by
  have a : ∀ i, HasFDerivAt (fun x : E => -⟪b i, x⟫) (-(innerSL ℝ (b i))) x := fun i => ((innerSL ℝ (b i)).hasFDerivAt (x := x)).neg
  have d : ∀ i, HasFDerivAt (fun x : E => sigmoid (-⟪b i, x⟫) • b i)
      (((sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫))) • -(innerSL ℝ (b i))).smulRight (b i)) x := fun i => by
    have g0 := HasDerivAt.comp_hasFDerivAt (h₂ := sigmoid) (f := fun x : E => -⟪b i, x⟫) x (hasDerivAt_sigmoid (-⟪b i, x⟫)) (a i)
    have g : HasFDerivAt (fun x : E => sigmoid (-⟪b i, x⟫)) ((sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫))) • -(innerSL ℝ (b i))) x := g0
    exact g.smul_const (b i)
  have e : HasFDerivAt (fun x : E => -(p • (x - μ₀))) (-(p • ContinuousLinearMap.id ℝ E)) x :=
    (((hasFDerivAt_id x).sub_const μ₀).const_smul p).neg
  refine (e.add (HasFDerivAt.fun_sum fun i _ => d i)).congr_fderiv ?_
  ext v
  rw [_root_.neg_apply, hes_apply, _root_.add_apply, _root_.sum_apply, neg_add, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change ((sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫))) * -⟪b i, v⟫) • b i = _
  module

/-- **The posterior is strongly log-concave.** -/
theorem tgt {p Λ : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (Λ0 : 0 ≤ Λ) :
    Tgt (scr p μ₀ b) p (p + Λ / 4) := by
  have q : ∀ x v, ⟪hes p b x v, v⟫ = p * ‖v‖ ^ 2 + ∑ i, sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫)) * ⟪b i, v⟫ ^ 2 := fun x v => by
    rw [hes_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left]; ring
  refine tgt_of_hessian (H := hes p b) p0 (by linarith) (scr_deriv p μ₀ b) (fun x u v => ?_) (fun x v => ?_) fun x v => ?_
  · rw [hes_apply, hes_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm (b i) u]; ring
  · rw [q]
    have : 0 ≤ ∑ i, sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫)) * ⟪b i, v⟫ ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (quarter _).1 (sq_nonneg _)
    linarith
  · rw [q]
    have : ∑ i, sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫)) * ⟪b i, v⟫ ^ 2 ≤ ∑ i, 1 / 4 * ⟪b i, v⟫ ^ 2 :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (quarter _).2 (sq_nonneg _)
    rw [← mul_sum] at this
    linarith [hΛ v]

theorem pot_nonneg {p : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (x : E) : 0 ≤ pot p μ₀ b x := by
  have : ∀ i, 0 ≤ log (1 + exp (-⟪b i, x⟫)) := fun i => Real.log_nonneg (by linarith [exp_pos (-⟪b i, x⟫)])
  have := sum_nonneg fun i (_ : i ∈ univ) => this i
  unfold pot; positivity

theorem pot_grad [CompleteSpace E] (p : ℝ) (μ₀ : E) (b : ι → E) (x : E) : HasGradientAt (pot p μ₀ b) (-(scr p μ₀ b x)) x := by
  have a : ∀ i, HasFDerivAt (fun x : E => -⟪b i, x⟫) (-(innerSL ℝ (b i))) x := fun i => ((innerSL ℝ (b i)).hasFDerivAt (x := x)).neg
  have d : ∀ i, HasFDerivAt (fun x : E => log (1 + exp (-⟪b i, x⟫))) (sigmoid (-⟪b i, x⟫) • -(innerSL ℝ (b i))) x := fun i => by
    have h := (((a i).exp).const_add 1).log (by positivity)
    refine h.congr_fderiv ?_
    rw [smul_smul]
    congr 1
    rw [sigmoid_def, neg_neg, Real.exp_neg]; field_simp; ring
  have n : HasFDerivAt (fun x : E => p / 2 * ‖x - μ₀‖ ^ 2) ((p / 2) • (2 • innerSL ℝ (x - μ₀))) x := by
    have h := (hasStrictFDerivAt_norm_sq (x - μ₀)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const μ₀)
    refine (h.const_mul (p / 2)).congr_fderiv ?_
    ext v; simp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (n.add (HasFDerivAt.fun_sum fun i _ => d i)).congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, _root_.add_apply, _root_.sum_apply, scr, inner_neg_left, inner_add_left, inner_neg_left,
    real_inner_smul_left, sum_inner, neg_add, neg_neg, ← sum_neg_distrib]
  congr 1
  · change p / 2 * (2 • ⟪x - μ₀, v⟫) = _
    rw [nsmul_eq_mul]; push_cast; ring
  · refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]
    change sigmoid (-⟪b i, x⟫) * -⟪b i, v⟫ = _
    ring

/-- The error of the score of one datum that is drawn uniformly. -/
noncomputable def err (b : ι → E) (i : ι) (x : E) : E := (Fintype.card ι * sigmoid (-⟪b i, x⟫)) • b i - ∑ j, sigmoid (-⟪b j, x⟫) • b j

end target

/-! ### The errors of the scores -/

section errors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]

theorem err_bd {b : ι → E} {β : ℝ} (hβ : ∀ i, ‖b i‖ ≤ β) (i : ι) (x : E) : ‖err b i x‖ ≤ 2 * Fintype.card ι * β := by
  have t : ∀ j, ‖sigmoid (-⟪b j, x⟫) • b j‖ ≤ β := fun j => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sigmoid_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sigmoid_le_one _)).trans (hβ j)
  have e : err b i x = (Fintype.card ι : ℝ) • (sigmoid (-⟪b i, x⟫) • b i) - ∑ j, sigmoid (-⟪b j, x⟫) • b j := by rw [err, mul_smul]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have a : ‖(Fintype.card ι : ℝ) • (sigmoid (-⟪b i, x⟫) • b i)‖ ≤ Fintype.card ι * β := by
    rw [norm_smul, Real.norm_natCast]; exact mul_le_mul_of_nonneg_left (t i) (Nat.cast_nonneg _)
  have c : ‖∑ j, sigmoid (-⟪b j, x⟫) • b j‖ ≤ Fintype.card ι * β := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => t j).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

theorem err_lip {b : ι → E} {β : ℝ} (hβ : ∀ i, ‖b i‖ ≤ β) (i : ι) (x y : E) :
    ‖err b i x - err b i y‖ ≤ Fintype.card ι * β ^ 2 / 2 * ‖x - y‖ := by
  have t : ∀ j, ‖(sigmoid (-⟪b j, x⟫) - sigmoid (-⟪b j, y⟫)) • b j‖ ≤ β ^ 2 / 4 * ‖x - y‖ := fun j => by
    have β0 : 0 ≤ β := (norm_nonneg _).trans (hβ j)
    rw [norm_smul, Real.norm_eq_abs]
    have k : |-⟪b j, x⟫ - -⟪b j, y⟫| ≤ β * ‖x - y‖ := by
      have : -⟪b j, x⟫ - -⟪b j, y⟫ = -⟪b j, x - y⟫ := by rw [inner_sub_right]; ring
      rw [this, abs_neg]
      exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact hβ j)
    calc _ ≤ 1 / 4 * (β * ‖x - y‖) * β := mul_le_mul ((sig_lip _ _).trans (by gcongr)) (hβ j) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have e : err b i x - err b i y = (Fintype.card ι : ℝ) • ((sigmoid (-⟪b i, x⟫) - sigmoid (-⟪b i, y⟫)) • b i) -
      ∑ j, (sigmoid (-⟪b j, x⟫) - sigmoid (-⟪b j, y⟫)) • b j := by
    simp only [err, sub_smul, sum_sub_distrib, mul_smul, smul_sub]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have a : ‖(Fintype.card ι : ℝ) • ((sigmoid (-⟪b i, x⟫) - sigmoid (-⟪b i, y⟫)) • b i)‖ ≤ Fintype.card ι * (β ^ 2 / 4 * ‖x - y‖) := by
    rw [norm_smul, Real.norm_natCast]; exact mul_le_mul_of_nonneg_left (t i) (Nat.cast_nonneg _)
  have c : ‖∑ j, (sigmoid (-⟪b j, x⟫) - sigmoid (-⟪b j, y⟫)) • b j‖ ≤ Fintype.card ι * (β ^ 2 / 4 * ‖x - y‖) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => t j).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

theorem unif_sum : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]

theorem cov_le {w : ι → ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) {ζ : ι → E} {B : ℝ} (hB : ∀ i, ‖ζ i‖ ≤ B) (e : E) :
    ⟪Cv w ζ e, e⟫ ≤ B ^ 2 * ‖e‖ ^ 2 := by
  rw [Cv_form]
  calc _ ≤ ∑ i, w i * (B ^ 2 * ‖e‖ ^ 2) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (w0 i)
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB i) (norm_nonneg _))) 2
    _ = _ := by rw [← sum_mul, w1, one_mul]

/-- **Uniform draws with replacement satisfy the conditions on the errors.** -/
theorem err_ok [FiniteDimensional ℝ E] {b : ι → E} {β : ℝ} (hβ : ∀ i, ‖b i‖ ≤ β) :
    Err (fun _ => (Fintype.card ι : ℝ)⁻¹) (err b) (2 * Fintype.card ι * β) (Fintype.card ι * β ^ 2 / 2) ((2 * Fintype.card ι * β) ^ 2) := by
  have β0 : 0 ≤ β := by obtain ⟨i⟩ := ‹Nonempty ι›; exact (norm_nonneg _).trans (hβ i)
  have n0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have w0 : ∀ _ : ι, 0 ≤ (Fintype.card ι : ℝ)⁻¹ := fun _ => by positivity
  refine ⟨w0, unif_sum, fun x => ?_, fun i => ?_, by positivity, by positivity, by positivity, err_bd hβ, fun x y => ?_,
    fun x => cov_le w0 unif_sum fun i => err_bd hβ i x⟩
  · rw [← smul_sum]
    simp only [err, sum_sub_distrib, sum_const, card_univ, mul_smul]
    rw [← smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, sub_self, smul_zero]
  · unfold err
    have a : ∀ j, Continuous fun x : E => sigmoid (-⟪b j, x⟫) • b j := fun j =>
      (continuous_sigmoid.comp (by fun_prop)).smul continuous_const
    have c : Continuous fun x : E => ∑ j, sigmoid (-⟪b j, x⟫) • b j := continuous_finsetSum _ fun j _ => a j
    exact ((continuous_const.mul (continuous_sigmoid.comp (by fun_prop))).smul continuous_const).sub c
  · calc _ ≤ ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι * β ^ 2 / 2 * ‖x - y‖) ^ 2 := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (w0 i)
          exact pow_le_pow_left₀ (norm_nonneg _) (err_lip hβ i x y) 2
      _ = _ := by rw [← sum_mul, unif_sum, one_mul, mul_pow]

end errors

/-! ### The theorems for the examples -/

section main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [Nonempty ι]
  [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]

/-- **Logistic regression.** For every refresh rate above `5 √M`, `M = p + Λ / 4`, and every small step the algorithm with halves of `J ≥ 2`
uniform draws has one stationary law, and every start approaches it at the rate `3 h p / (40 γ)` per step. -/
theorem logistic {p Λ γ β : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hβ : ∀ i, ‖b i‖ ≤ β) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (Λ0 : 0 ≤ Λ)
    (hN : 2 ≤ Fintype.card J) (hγ : 5 * √(p + Λ / 4) < γ) :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧ (∀ a, ν.real {a} = CutSharp.pp (pr fun _ => (Fintype.card ι : ℝ)⁻¹) a) ∧
      ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν (scr p μ₀ b) (err b) h γ ∘ₘ μs = μs ∧
        (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pa ν (scr p μ₀ b) (err b) h γ ∘ₘ μ' = μ' → μ' = μs) ∧
        ∀ x v : E, ∃ C : ℝ, ∀ k : ℕ, ∃ Q ∈ Cpl μs ((Pa ν (scr p μ₀ b) (err b) h γ ^ k) (x, v)),
          ∫⁻ q, ENNReal.ofReal ‖q.1.1 - q.2.1‖ ∂Q ≤ ENNReal.ofReal (exp (-(3 * h * p / (40 * γ))) ^ k * C) := by
  have T := tgt p0 μ₀ b hΛ Λ0
  have H := err_ok hβ
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (fun a => mul_nonneg (pr_nonneg H.w0 a.1) (pr_nonneg H.w0 a.2))
    (halves (J := J) H.w0 H.w1 H.mean hN 0 |>.pair (ω := 3 / 2) (by norm_num)).p1
  have γ0 : 0 < γ := lt_of_le_of_lt (by positivity) hγ
  obtain ⟨x₀, hx⟩ := zero_exists T
  obtain ⟨h₀, h00, sm⟩ := small_all p0 T.M0 hγ (2 * Fintype.card ι * β) (Fintype.card ι * β ^ 2 / 2) ((2 * Fintype.card ι * β) ^ 2)
    (N := Fintype.card J) (D := Module.finrank ℝ E) (Nat.cast_nonneg _) (by exact_mod_cast hN)
  refine ⟨ν, pν, hν, h₀, h00, fun h h0 hh => ?_⟩
  obtain ⟨μs, a1, a2, a3, -, a5⟩ := mixing_general (ν := ν) T hx (pot_grad p μ₀ b) (pot_nonneg p0 μ₀ b) H hN hν h0 γ0 (sm h h0 hh) rfl
  exact ⟨μs, a1, a2, a3, fun x v => ⟨_, a5 x v⟩⟩

/-- **Gaussian observations** `y j` of `x` with a log-concave prior. The errors of the scores do not depend on the position. The rate holds for
every step with `5 h √M ≤ 1 - e^{-γ h}` and for noise of any size. -/
theorem location {p Λ γ h : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (Λ0 : 0 ≤ Λ)
    {κ : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace (J → κ)] [MeasurableSingletonClass ((J → κ) × (J → κ))] (y : κ → E)
    (hN : 2 ≤ Fintype.card J) (h0 : 0 < h) (γ0 : 0 < γ) (geo : 5 * √(p + Fintype.card κ + Λ / 4) * h ≤ 1 - exp (-γ * h)) :
    ∃ ν : Measure ((J → κ) × (J → κ)), IsProbabilityMeasure ν ∧ ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧
      Pa ν (fun x => scr p μ₀ b x + ∑ j, (y j - x)) (fun j _ => (Fintype.card κ : ℝ) • y j - ∑ i, y i) h γ ∘ₘ μs = μs ∧
      ∀ x v : E, ∃ C : ℝ, ∀ k : ℕ,
        ∃ Q ∈ Cpl μs ((Pa ν (fun x => scr p μ₀ b x + ∑ j, (y j - x)) (fun j _ => (Fintype.card κ : ℝ) • y j - ∑ i, y i) h γ ^ k) (x, v)),
          ∫⁻ q, ENNReal.ofReal (‖q.1.1 - q.2.1‖ ^ 2) ∂Q ≤ ENNReal.ofReal ((1 - rho h γ (p + Fintype.card κ) (3 / 2)) ^ k * C) := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card κ := ⟨_, rfl⟩
  have n0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  -- the location term changes the prior mean and the prior precision
  have e : (fun x => scr p μ₀ b x + ∑ j, (y j - x)) = scr (p + n) ((p + n)⁻¹ • (p • μ₀ + ∑ j, y j)) b := funext fun x => by
    have : (p + n) • ((p + n)⁻¹ • (p • μ₀ + ∑ j, y j)) = p • μ₀ + ∑ j, y j := by rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    have e1 : (p + n) • (x - (p + n)⁻¹ • (p • μ₀ + ∑ j, y j)) = (p + n) • x - (p • μ₀ + ∑ j, y j) := by rw [smul_sub, this]
    rw [scr, scr, e1, sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← hn]
    module
  have T : Tgt (fun x => scr p μ₀ b x + ∑ j, (y j - x)) (p + n) (p + n + Λ / 4) := by rw [e]; exact tgt (by positivity) _ b hΛ Λ0
  have w0 : ∀ _ : κ, 0 ≤ (Fintype.card κ : ℝ)⁻¹ := fun _ => by positivity
  have w1 : ∑ _j : κ, (Fintype.card κ : ℝ)⁻¹ = 1 := unif_sum
  have m0 : ∑ j : κ, (Fintype.card κ : ℝ)⁻¹ • ((Fintype.card κ : ℝ) • y j - ∑ i, y i) = 0 := by
    rw [← smul_sum, sum_sub_distrib, sum_const, card_univ, ← smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, sub_self, smul_zero]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ j : κ, ‖(Fintype.card κ : ℝ) • y j - ∑ i, y i‖ ≤ B :=
    ⟨∑ j, ‖(Fintype.card κ : ℝ) • y j - ∑ i, y i‖, fun j => single_le_sum (f := fun j => ‖(Fintype.card κ : ℝ) • y j - ∑ i, y i‖)
      (fun j _ => norm_nonneg _) (mem_univ j)⟩
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (Ω := (J → κ) × (J → κ)) (fun a => mul_nonneg (pr_nonneg w0 a.1) (pr_nonneg w0 a.2))
    (halves (J := J) (ξ := fun j (_ : E) => (Fintype.card κ : ℝ) • y j - ∑ i, y i) w0 w1 (fun _ => m0) hN 0 |>.pair (ω := 3 / 2) (by norm_num)).p1
  obtain ⟨x₀, hx⟩ := zero_exists T
  rw [← hn] at geo ⊢
  obtain ⟨S2, hS2, big⟩ : ∃ S2 : ℝ, B ^ 2 ≤ S2 ∧ 3 / 2 ≤ h ^ 2 * S2 / (2 * Fintype.card J) := by
    have J0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                             exact_mod_cast this
    refine ⟨B ^ 2 + 3 * Fintype.card J / h ^ 2, le_add_of_nonneg_right (by positivity), ?_⟩
    rw [le_div_iff₀ (by positivity), mul_add]
    have : h ^ 2 * (3 * Fintype.card J / h ^ 2) = 3 * Fintype.card J := by field_simp
    rw [this]; nlinarith [mul_nonneg (sq_nonneg h) (sq_nonneg B)]
  obtain ⟨μs, a1, a2, -, -, a5⟩ := mixing_additive (ν := ν) T hx w0 w1 m0 hN hν h0 γ0 (sq_geo h0 T.M0 geo)
    (S2 := S2) (z := 3 / 2) (fun e => (cov_le w0 w1 hB e).trans (by gcongr)) (by rw [min_eq_right big]) ((sq_nonneg B).trans hS2) rfl
  rw [← hn] at a2 a5
  exact ⟨ν, pν, μs, a1, a2, fun x v => ⟨_, a5 x v⟩⟩

/-- **Exact gradients.** The rate `h p / (5 γ)` for the logistic target without noise and without damping. -/
theorem exact_gradient {p Λ γ h : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (Λ0 : 0 ≤ Λ)
    (h0 : 0 < h) (γ0 : 0 < γ) (geo : 5 * √(p + Λ / 4) * h ≤ 1 - exp (-γ * h)) :
    ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧
      rk ((Measure.dirac ()).prod (stdGaussian E)) (Fs (scr p μ₀ b) (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) (cs γ h)) ∘ₘ μs =
        μs ∧ ∀ z : E × E, ∃ C : ℝ, ∀ k : ℕ, ∃ Q ∈ Cpl μs ((rk ((Measure.dirac ()).prod (stdGaussian E))
          (Fs (scr p μ₀ b) (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) (cs γ h)) ^ k) z),
          ∫⁻ q, ENNReal.ofReal (‖q.1.1 - q.2.1‖ ^ 2) ∂Q ≤ ENNReal.ofReal ((1 - h * p / (5 * γ)) ^ k * C) := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have T := tgt p0 μ₀ b hΛ Λ0
  haveI : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  have e1 : exp (-γ * h) = ca γ h := rfl
  have g0 : 0 < 1 - ca γ h := by linarith
  have P := ref_par (E := E) γ0 h0
  have ev1 : ∀ i, 1 - ev (0 : E →L[ℝ] E) i / 2 = 1 := fun i => by
    have := P.lo i; have := P.hi i; linarith
  have Kid : ∀ v : E, Kd (eb (0 : E →L[ℝ] E)) (fun i => 1 - ev (0 : E →L[ℝ] E) i / 2) v = v := fun v => by
    unfold Kd; simp only [ev1, one_mul]; exact (eb (0 : E →L[ℝ] E)).sum_repr' v
  have one : (Measure.dirac ()).real {()} = 1 := by simp [Measure.real]
  have N : Dmp (fun a : Unit => (Measure.dirac ()).real {a}) (eb (0 : E →L[ℝ] E)) (fun i => 1 - ev (0 : E →L[ℝ] E) i / 2)
      (fun _ _ => (0 : E)) (fun _ _ => ContinuousLinearMap.id ℝ E) 0 0 0 := by
    refine ⟨fun a => measureReal_nonneg, by simp [one], le_rfl, le_rfl, fun x => by simp, fun x v => ?_, fun x v => ?_, fun x y v => by simp,
      fun x y => by simp⟩
    · simp [one, real_inner_self_eq_norm_sq]
    · rw [Kid]; simp [one]
  have C : Cond (ca γ h) (h * (1 + ca γ h) / 2) h 1 p (p + Λ / 4) 0 0 :=
    ⟨h0, by nlinarith, by nlinarith, by rw [mul_one, ← e1]; exact sq_geo h0 T.M0 geo, by norm_num; positivity,
      by rw [mul_one]; have := mul_pos p0 g0; norm_num; linarith⟩
  obtain ⟨x₀, hx⟩ := zero_exists T
  obtain ⟨μs, a1, a2, -, -, a5⟩ := mixing2 (ν := Measure.dirac ()) (σ := cs γ h) (V₀ := 0) P N T C (fun _ => continuous_const) (fun _ => continuous_const) hx
    (by simp)
  obtain ⟨r0, r1⟩ := rho_le (z := 0) γ0 h0 p0 le_rfl
  have ez : (1 - 19 / 32 * 0 : ℝ) = 1 := by norm_num
  have er : rho h γ p 0 = h * p / (5 * γ) := by unfold rho; field_simp; ring
  rw [ez, er] at r1
  rw [er] at r0
  obtain ⟨l0, -, l1⟩ := lam_mem P C T.m0 T.mM
  refine ⟨μs, a1, a2, fun z => ⟨10 / (3 * (1 - ca γ h)) * (2 * (CV (ca γ h) (cs γ h) h 1 0 (Module.finrank ℝ E) /
    lam (ca γ h) (h * (1 + ca γ h) / 2) h 1 p) + 2 * Vr (eb (0 : E →L[ℝ] E)) (fun i => 1 - ev (0 : E →L[ℝ] E) i / 2) (ca γ h) h 1 x₀ z), fun k => ?_⟩⟩
  obtain ⟨Q, hQ, q⟩ := a5 z k
  refine ⟨Q, hQ, ?_⟩
  have k1 : ∀ p : (E × E) × (E × E), ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ≤ ENNReal.ofReal (10 / (3 * (1 - ca γ h))) *
      ENNReal.ofReal (NZ (eb (0 : E →L[ℝ] E)) (fun i => 1 - ev (0 : E →L[ℝ] E) i / 2) (ca γ h) h 1 p) := fun p => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (dist_NZ (e := eb (0 : E →L[ℝ] E)) P zero_le_one h0 p).1
    rwa [mul_one] at this
  refine (lintegral_mono k1).trans ?_
  rw [lintegral_const_mul _ (NZ_cont.measurable.ennreal_ofReal)]
  refine (mul_le_mul_right q _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have cv0 := CV_nonneg (σ := cs γ h) (V₀ := 0) P le_rfl (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  have vr0 := Vr_nonneg (x₀ := x₀) (e := eb (0 : E →L[ℝ] E)) P z
  have pk : (1 - lam (ca γ h) (h * (1 + ca γ h) / 2) h 1 p) ^ k ≤ (1 - h * p / (5 * γ)) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right pk (by positivity)

end main

end RTS.RateExample
