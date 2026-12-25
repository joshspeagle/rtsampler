import RTS.Directional.StepRule.BatchCovarianceSpread
import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Directional.GaussianNoise.GaussianByCovariance

/-!
# The constant of the fourth moments of the scores (paper: `thm:step-rule`(i) and the text after it)

The step rule assumes `E |ε|² (ε·e)² ≤ κ tr Σ₁ Σ₁[e]`. `gaussian` computes the left side for a Gaussian law, `kappa` and `sharp`
give the smallest constant `1 + 2 λ_max(Σ₁) / tr Σ₁`. `bounded`, `kurtosis` and `subgaussian` give constants for finite sets of
scores. `matched` and `matched_spread` are the consequences for the batch covariance when the fourth moments are those of a
Gaussian law.
-/

open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.KappaGauss

open BatchVar

section gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} {C : E →L[ℝ] E}

/-- A Gaussian law of mean zero is an image of the standard one. -/
theorem image (h : GaussOp.IsN μ 0 (fun t => ⟪C t, t⟫)) (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (C0 : ∀ x, 0 ≤ ⟪C x, x⟫) :
    ∃ S : E →L[ℝ] E, (∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) ∧ (∀ x, S (S x) = C x) ∧ μ = (stdGaussian E).map S := by
  obtain ⟨S, h1, h2⟩ := GaussOp.exists_sqrt C sC C0
  refine ⟨S, h1, h2, h.ext ?_⟩
  have := (GaussOp.isN_std (E := E)).affine S S h1 0
  simp only [add_zero, map_zero] at this
  exact this.congr rfl fun t => by rw [← h2, h1, real_inner_self_eq_norm_sq]

theorem pow_int (a : E) : Integrable (fun x : E => ⟪x, a⟫ ^ 4) (stdGaussian E) := by
  have := (IsGaussian.memLp_id (stdGaussian E) 4 (by norm_num)).inner_const (𝕜 := ℝ) a
  have k := this.integrable_norm_pow (p := 4) (by norm_num)
  refine k.congr (.of_forall fun x => ?_)
  simp only [id, Real.norm_eq_abs]
  exact Even.pow_abs (by decide) _

/-- `E (ε·a)² (ε·b)² = Σ[a] Σ[b] + 2 (a·Σb)²` for a Gaussian law. -/
theorem pair (h : GaussOp.IsN μ 0 (fun t => ⟪C t, t⟫)) (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (C0 : ∀ x, 0 ≤ ⟪C x, x⟫) (a b : E) :
    Integrable (fun x => ⟪x, a⟫ ^ 2 * ⟪x, b⟫ ^ 2) μ ∧
    ∫ x, ⟪x, a⟫ ^ 2 * ⟪x, b⟫ ^ 2 ∂μ = ⟪C a, a⟫ * ⟪C b, b⟫ + 2 * ⟪C a, b⟫ ^ 2 := by
  obtain ⟨S, h1, h2, rfl⟩ := image h sC C0
  have e : ∀ x : E, ⟪S x, a⟫ ^ 2 * ⟪S x, b⟫ ^ 2 = 1 / 12 * ((⟪x, S (a + b)⟫ ^ 4 + ⟪x, S (a - b)⟫ ^ 4) -
      (2 * ⟪x, S a⟫ ^ 4 + 2 * ⟪x, S b⟫ ^ 4)) := fun x => by
    rw [h1, h1, map_add, map_sub, inner_add_right, inner_sub_right]; ring
  have n : ∀ a : E, ‖S a‖ ^ 2 = ⟪C a, a⟫ := fun a => by rw [← h2, h1, real_inner_self_eq_norm_sq]
  have nn : ∀ a : E, ‖S a‖ ^ 4 = ⟪C a, a⟫ ^ 2 := fun a => by rw [← n]; ring
  have i1 : Integrable (fun x : E => ⟪x, S (a + b)⟫ ^ 4 + ⟪x, S (a - b)⟫ ^ 4) (stdGaussian E) := (pow_int _).add (pow_int _)
  have i2 : Integrable (fun x : E => 2 * ⟪x, S a⟫ ^ 4 + 2 * ⟪x, S b⟫ ^ 4) (stdGaussian E) := ((pow_int _).const_mul _).add
      ((pow_int _).const_mul _)
  constructor
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, e]
    exact (i1.sub i2).const_mul _
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [e]
  rw [integral_const_mul, integral_sub i1 i2, integral_add (pow_int _) (pow_int _), integral_add ((pow_int _).const_mul _)
      ((pow_int _).const_mul _),
    integral_const_mul, integral_const_mul, SphereMoments.gauss_fourth, SphereMoments.gauss_fourth, SphereMoments.gauss_fourth,
    SphereMoments.gauss_fourth, nn, nn, nn, nn]
  have sab : ⟪C b, a⟫ = ⟪C a, b⟫ := by rw [sC, real_inner_comm]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, sab]
  ring

/-- **The fourth moments of a Gaussian law**: `E |ε|² (ε·e)² = tr Σ Σ[e] + 2 |Σ e|²`. -/
theorem gaussian (h : GaussOp.IsN μ 0 (fun t => ⟪C t, t⟫)) (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (C0 : ∀ x, 0 ≤ ⟪C x, x⟫) (e : E) :
    ∫ x, ‖x‖ ^ 2 * ⟪x, e⟫ ^ 2 ∂μ = LinearMap.trace ℝ E C.toLinearMap * ⟪C e, e⟫ + 2 * ‖C e‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  have k : ∀ x : E, ‖x‖ ^ 2 * ⟪x, e⟫ ^ 2 = ∑ i, ⟪x, b i⟫ ^ 2 * ⟪x, e⟫ ^ 2 := fun x => by
    rw [← sum_mul, ← b.sum_sq_inner_left x]
  simp only [k]
  rw [integral_finsetSum _ fun i _ => (pair h sC C0 (b i) e).1]
  simp only [fun i => (pair h sC C0 (b i) e).2]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, LinearMap.trace_eq_sum_inner _ b]
  congr 2
  · exact sum_congr rfl fun i _ => by rw [real_inner_comm]; rfl
  · rw [← b.sum_sq_inner_right (C e)]
    exact sum_congr rfl fun i _ => by rw [sC]

/-- **The constant for Gaussian scores.** `l` bounds the eigenvalues of the covariance `C`. -/
theorem kappa (h : GaussOp.IsN μ 0 (fun t => ⟪C t, t⟫)) (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (C0 : ∀ x, 0 ≤ ⟪C x, x⟫) {l : ℝ}
    (l0 : 0 < l)
    (hl : ∀ x, ⟪C x, x⟫ ≤ l * ‖x‖ ^ 2) (tp : 0 < LinearMap.trace ℝ E C.toLinearMap) (e : E) :
    ∫ x, ‖x‖ ^ 2 * ⟪x, e⟫ ^ 2 ∂μ ≤ (1 + 2 * l / LinearMap.trace ℝ E C.toLinearMap) * LinearMap.trace ℝ E C.toLinearMap *
        ⟪C e, e⟫ := by
  rw [gaussian h sC C0]
  have := DampCov.cs sC C0 hl l0 e
  have k : (1 + 2 * l / LinearMap.trace ℝ E C.toLinearMap) * LinearMap.trace ℝ E C.toLinearMap = LinearMap.trace ℝ E
      C.toLinearMap + 2 * l := by
    field_simp
  rw [k]; linarith

/-- No smaller constant works when `l` is an eigenvalue. -/
theorem sharp (h : GaussOp.IsN μ 0 (fun t => ⟪C t, t⟫)) (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (C0 : ∀ x, 0 ≤ ⟪C x, x⟫) {l : ℝ}
    (l0 : 0 < l)
    {e : E} (e0 : e ≠ 0) (he : C e = l • e) (tp : 0 < LinearMap.trace ℝ E C.toLinearMap) {κ : ℝ}
    (hκ : ∀ e, ∫ x, ‖x‖ ^ 2 * ⟪x, e⟫ ^ 2 ∂μ ≤ κ * LinearMap.trace ℝ E C.toLinearMap * ⟪C e, e⟫) :
    1 + 2 * l / LinearMap.trace ℝ E C.toLinearMap ≤ κ := by
  have k := hκ e
  have n0 : 0 < ‖e‖ ^ 2 := by have := norm_pos_iff.mpr e0; positivity
  rw [gaussian h sC C0, he, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, mul_pow, norm_eq_abs, sq_abs] at k
  have ln : 0 < l * ‖e‖ ^ 2 := mul_pos l0 n0
  have : LinearMap.trace ℝ E C.toLinearMap + 2 * l ≤ κ * LinearMap.trace ℝ E C.toLinearMap := by
    refine le_of_mul_le_mul_right ?_ ln
    linarith
  rw [← sub_nonneg]
  have e1 : κ - (1 + 2 * l / LinearMap.trace ℝ E C.toLinearMap) =
      (κ * LinearMap.trace ℝ E C.toLinearMap - (LinearMap.trace ℝ E C.toLinearMap + 2 * l)) / LinearMap.trace ℝ E C.toLinearMap :=
          by field_simp
  rw [e1]
  exact div_nonneg (by linarith) tp.le

end gauss

/-! ### Finite sets of scores -/

section finite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E}

/-- Scores bounded relative to their mean square. -/
theorem bounded (w0 : ∀ i, 0 ≤ w i) {κ : ℝ} (hb : ∀ x, w x ≠ 0 → ‖ξ x‖ ^ 2 ≤ κ * tr w ξ) (e : E) :
    ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫ := by
  rw [Cv_form, mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases h : w x = 0
  · simp [h]
  · have := mul_le_mul_of_nonneg_right (hb x h) (mul_nonneg (w0 x) (sq_nonneg ⟪ξ x, e⟫))
    linarith

/-- The total is the trace of the covariance. -/
theorem tr_sum {n : Type*} [Fintype n] (b : OrthonormalBasis n ℝ E) : tr w ξ = ∑ i, ⟪Cv w ξ (b i), b i⟫ := by
  simp only [Cv_form]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, b.sum_sq_inner_left]

/-- **Bounded kurtosis.** If every linear function of the score has kurtosis at most `K`, the constant is `K`. -/
theorem kurtosis [FiniteDimensional ℝ E] (w0 : ∀ i, 0 ≤ w i) {K : ℝ} (K0 : 0 ≤ K)
    (hK : ∀ a : E, ∑ x, w x * ⟪ξ x, a⟫ ^ 4 ≤ K * ⟪Cv w ξ a, a⟫ ^ 2) (e : E) :
    ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ K * tr w ξ * ⟪Cv w ξ e, e⟫ := by
  let b := stdOrthonormalBasis ℝ E
  have C0 : ∀ a, 0 ≤ ⟪Cv w ξ a, a⟫ := fun a => by rw [Cv_form]; exact sum_nonneg fun x _ => mul_nonneg (w0 x) (sq_nonneg _)
  have k : ∀ a : E, ∑ x, w x * (⟪ξ x, a⟫ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ K * ⟪Cv w ξ a, a⟫ * ⟪Cv w ξ e, e⟫ := fun a => by
    have c := sum_mul_sq_le_sq_mul_sq univ (fun x => √(w x) * ⟪ξ x, a⟫ ^ 2) fun x => √(w x) * ⟪ξ x, e⟫ ^ 2
    have e1 : ∑ x, √(w x) * ⟪ξ x, a⟫ ^ 2 * (√(w x) * ⟪ξ x, e⟫ ^ 2) = ∑ x, w x * (⟪ξ x, a⟫ ^ 2 * ⟪ξ x, e⟫ ^ 2) :=
        sum_congr rfl fun x _ => by
      calc _ = √(w x) * √(w x) * (⟪ξ x, a⟫ ^ 2 * ⟪ξ x, e⟫ ^ 2) := by ring
        _ = _ := by rw [mul_self_sqrt (w0 x)]
    have e2 : ∀ a : E, ∑ x, (√(w x) * ⟪ξ x, a⟫ ^ 2) ^ 2 = ∑ x, w x * ⟪ξ x, a⟫ ^ 4 := fun a => sum_congr rfl fun x _ => by
      rw [mul_pow, sq_sqrt (w0 x)]; ring
    rw [e1, e2, e2] at c
    have c2 := c.trans (mul_le_mul (hK a) (hK e) (sum_nonneg fun x _ => mul_nonneg (w0 x) (by positivity))
        (mul_nonneg K0 (sq_nonneg _)))
    have r0 : 0 ≤ K * ⟪Cv w ξ a, a⟫ * ⟪Cv w ξ e, e⟫ := mul_nonneg (mul_nonneg K0 (C0 a)) (C0 e)
    refine le_of_sq_le_sq ?_ r0
    calc _ ≤ _ := c2
      _ = _ := by ring
  have s : ∀ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) = ∑ i, w x * (⟪ξ x, b i⟫ ^ 2 * ⟪ξ x, e⟫ ^ 2) := fun x => by
    rw [← mul_sum, ← sum_mul, b.sum_sq_inner_left]
  simp only [s]
  rw [sum_comm, tr_sum b, mul_sum, sum_mul]
  exact sum_le_sum fun i _ => k (b i)

/-- **Sub-Gaussian scores.** If `E exp (ε·a) ≤ exp (τ² Σ₁[a] / 2)` for every `a`, the constant is at most `9.3 τ⁴`. -/
theorem subgaussian [FiniteDimensional ℝ E] (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) {τ : ℝ} (τ0 : 0 < τ)
    (hτ : ∀ a : E, ∑ x, w x * exp ⟪ξ x, a⟫ ≤ exp (τ ^ 2 * ⟪Cv w ξ a, a⟫ / 2)) (e : E) :
    ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ 9.3 * τ ^ 4 * tr w ξ * ⟪Cv w ξ e, e⟫ := by
  refine kurtosis w0 (by positivity) (fun a => ?_) e
  have C0 : 0 ≤ ⟪Cv w ξ a, a⟫ := by rw [Cv_form]; exact sum_nonneg fun x _ => mul_nonneg (w0 x) (sq_nonneg _)
  obtain ⟨v, hv⟩ : ∃ v, v = ⟪Cv w ξ a, a⟫ := ⟨_, rfl⟩
  rw [← hv] at C0 ⊢
  rcases C0.eq_or_lt with z | z
  · have s0 : ∑ x, w x * ⟪ξ x, a⟫ ^ 2 = 0 := by rw [← Cv_form, ← hv, ← z]
    have : ∀ x, w x * ⟪ξ x, a⟫ ^ 2 = 0 := fun x =>
      (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (w0 x) (sq_nonneg _)).mp s0 x (mem_univ x)
    have : ∀ x, w x * ⟪ξ x, a⟫ ^ 4 = 0 := fun x => by
      rw [show w x * ⟪ξ x, a⟫ ^ 4 = w x * ⟪ξ x, a⟫ ^ 2 * ⟪ξ x, a⟫ ^ 2 by ring, this, zero_mul]
    simp only [this, sum_const_zero, ← z]; simp
  · obtain ⟨l, l0, hl⟩ : ∃ l, 0 < l ∧ l ^ 2 * (τ ^ 2 * v) = 3 :=
      ⟨√(3 / (τ ^ 2 * v)), by positivity, by rw [sq_sqrt (by positivity)]; field_simp⟩
    have q : ∀ c : ℝ, c ^ 2 = l ^ 2 → ∑ x, w x * exp (c * ⟪ξ x, a⟫) ≤ exp (3 / 2) := fun c hc => by
      have := hτ (c • a)
      have f : ⟪Cv w ξ (c • a), c • a⟫ = l ^ 2 * v :=
          by rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← hv, ← hc]; ring
      rw [f, show τ ^ 2 * (l ^ 2 * v) / 2 = 3 / 2 by rw [← hl]; ring] at this
      simpa only [real_inner_smul_right] using this
    have c4 : ∀ y : ℝ, y ^ 4 / 24 ≤ (exp y + exp (-y)) / 2 - 1 := fun y => by
      have := sum_le_hasSum (range 3) (fun i _ => by rw [pow_mul]; positivity) (hasSum_cosh y)
      simp only [sum_range_succ, range_zero, sum_empty] at this
      rw [cosh_eq] at this
      norm_num [Nat.factorial] at this
      nlinarith [sq_nonneg y]
    have e3 : exp (3 / 2) ≤ 4.4875 := by
      have a1 : exp (3 / 2) ^ 2 = exp 1 ^ 3 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
      have a2 : exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by gcongr; exact exp_one_lt_d9.le
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [a1]; refine a2.trans (by norm_num)
    have m : l ^ 4 / 24 * ∑ x, w x * ⟪ξ x, a⟫ ^ 4 ≤ exp (3 / 2) - 1 := by
      have k : ∀ x, w x * ((l * ⟪ξ x, a⟫) ^ 4 / 24) ≤ (w x * exp (l * ⟪ξ x, a⟫) + w x * exp (-l * ⟪ξ x, a⟫)) / 2 -
          w x := fun x => by
        have := mul_le_mul_of_nonneg_left (c4 (l * ⟪ξ x, a⟫)) (w0 x)
        rw [neg_mul]; linarith
      have := sum_le_sum fun x (_ : x ∈ univ) => k x
      rw [sum_sub_distrib, ← sum_div, sum_add_distrib, w1] at this
      have q1 := q l rfl
      have q2 := q (-l) (by ring)
      calc _ = ∑ x, w x * ((l * ⟪ξ x, a⟫) ^ 4 / 24) := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
        _ ≤ _ := by linarith
    have l4 : l ^ 4 * (τ ^ 4 * v ^ 2) = 9 := by
      calc _ = (l ^ 2 * (τ ^ 2 * v)) ^ 2 := by ring
        _ = _ := by rw [hl]; norm_num
    have p4 : 0 < l ^ 4 / 24 := by positivity
    refine le_of_mul_le_mul_left ?_ p4
    calc _ ≤ exp (3 / 2) - 1 := m
      _ ≤ 9.3 / 24 * 9 := by norm_num at e3 ⊢; linarith
      _ = l ^ 4 / 24 * (9.3 * τ ^ 4 * v ^ 2) := by rw [← l4]; ring

/-- Scores with the fourth moments of a Gaussian law. -/
def Matched (w : ι → ℝ) (ξ : ι → E) : Prop :=
  ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) = tr w ξ * ⟪Cv w ξ e, e⟫ + 2 * ‖Cv w ξ e‖ ^ 2

theorem Cv_sym (x y : E) : ⟪Cv w ξ x, y⟫ = ⟪x, Cv w ξ y⟫ := by
  rw [Cv_apply, Cv_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm x]; ring

/-- The constant of the step rule for scores with Gaussian fourth moments. -/
theorem matched (w0 : ∀ i, 0 ≤ w i) (hM : Matched w ξ) {l : ℝ} (l0 : 0 < l) (hl : ∀ x, ⟪Cv w ξ x, x⟫ ≤ l * ‖x‖ ^ 2)
    (tp : 0 < tr w ξ) (e : E) :
    ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ (1 + 2 * l / tr w ξ) * tr w ξ * ⟪Cv w ξ e, e⟫ := by
  rw [hM e]
  have := DampCov.cs Cv_sym (fun x => by rw [Cv_form]; exact sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)) hl l0 e
  rw [show (1 + 2 * l / tr w ξ) * tr w ξ = tr w ξ + 2 * l by field_simp]; linarith

/-- **The spread of the batch covariance** for scores with Gaussian fourth moments: `(tr Z Z[e] + |Z e|²) / (B - 1)`. -/
theorem matched_spread {J : Type*} [Fintype J] [DecidableEq J] (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hM : Matched w ξ)
    (hN : 2 ≤ Fintype.card J) (h : ℝ) (e : E) :
    ∑ β : J → ι, pr w β * ‖Zh ξ h β e - (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e‖ ^ 2 =
      (h ^ 2 / Fintype.card J * tr w ξ * ⟪(h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e, e⟫ + ‖(h ^ 2 / Fintype.card J : ℝ) • Cv
          w ξ e‖ ^ 2) /
        (Fintype.card J - 1) := by
  have s := spread (J := J) w1 hξ hN h e
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  change ∑ β : J → ι, pr w β * _ = _ at s
  rw [s, hM e, real_inner_smul_left, norm_smul, mul_pow, norm_eq_abs, sq_abs]
  field_simp; ring

end finite

end RTS.KappaGauss
