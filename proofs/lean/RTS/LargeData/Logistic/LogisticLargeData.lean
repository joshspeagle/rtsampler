import RTS.LargeData.Logistic.GlmLargeData
import RTS.Directional.MiniBatchBias.LogisticRegressionBias

/-!
# Logistic regression with many data (paper: `thm:large-data`, examples)

The labels are `y i = ±1`, the features `a i`, and the prior is `N(0, τ⁻¹)` with `τ ≥ 0`, so the potential of the posterior is
`∑ i, log (1 + exp (-(y i * (a i · θ)))) + τ |θ|² / 2`.

* `nll`, `grad`, `hess`: the potential, the gradient for one datum, which carries the share `1 / N` of the prior, and the mean Hessian at `m`.
* `one_eq`: the scores `-N grad i` in the algorithm are those of `LogisticBias.one`.
* `Design`: the assumptions on the data set. The features, the mode and the prior precision are at most `A`, and the mean of `(a i · x)²` is at least `lam |x|²`.
* `data`: a data set of this kind satisfies `BigDefs.Data` with constants that depend on `A` and `lam` only.
* `Overlap`: for every direction `u` the wrongly classified data have the mean margin `δ |u|`. This condition on the data alone implies `Design`, see `design_of_overlap`.
* `separated`: if a hyperplane separates the two classes, there is no overlap, and without a prior there is no mode.
* `balanced`: a family of data sets of arbitrary size in every dimension that satisfies it.
-/

open Real Finset Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.BigLogit

open BigDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The potential of the posterior in logistic regression. -/
noncomputable def nll (a : ι → E) (y : ι → ℝ) (τ : ℝ) (θ : E) : ℝ := ∑ i, log (1 + exp (-(y i * ⟪a i, θ⟫))) + τ / 2 * ‖θ‖ ^ 2

/-- The gradient of the loss of the datum `i` with its share of the prior. -/
noncomputable def grad (a : ι → E) (y : ι → ℝ) (τ : ℝ) (i : ι) (θ : E) : E := -LogisticBias.score (a i) (y i) θ + (τ / Fintype.card ι) • θ

/-- The mean of the Hessians at `m`. -/
noncomputable def hess (a : ι → E) (τ : ℝ) (m : E) : E →L[ℝ] E := BigLogitGlm.hess a (fun _ t => sigmoid t * (1 - sigmoid t)) τ m

theorem hess_apply (a : ι → E) (τ : ℝ) (m x : E) :
    hess a τ m x = (Fintype.card ι : ℝ)⁻¹ • (∑ i, (sigmoid ⟪a i, m⟫ * (1 - sigmoid ⟪a i, m⟫) * ⟪a i, x⟫) • a i + τ • x) := BigLogitGlm.hess_apply _ _ _ _ _

/-- The scores in the algorithm: `N` times the score of one datum plus the score of the prior. -/
theorem one_eq [Nonempty ι] (a : ι → E) (y : ι → ℝ) (τ : ℝ) (i : ι) (θ : E) :
    -(Fintype.card ι : ℝ) • grad a y τ i θ = LogisticBias.one (fun i => LogisticBias.score (a i) (y i)) τ i θ := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : (Fintype.card ι : ℝ) * (τ / Fintype.card ι) = τ := mul_div_cancel₀ _ N0
  rw [grad, LogisticBias.one, smul_add, smul_smul, neg_mul, e, smul_neg, neg_smul, neg_neg, neg_smul, sub_eq_add_neg]

/-- **The assumptions on the data set.** `m` is the mode of the posterior. The lengths of the features, the length of the mode and the prior precision are at most `A`, and the
mean of the squares `(a i · x)²` is at least `lam |x|²`. -/
structure Design (a : ι → E) (y : ι → ℝ) (τ : ℝ) (m : E) (A lam : ℝ) : Prop where
  A1 : 1 ≤ A
  lam0 : 0 < lam
  feat : ∀ i, ‖a i‖ ≤ A
  label : ∀ i, y i = 1 ∨ y i = -1
  τ0 : 0 ≤ τ
  τA : τ ≤ A
  mA : ‖m‖ ≤ A
  mode : ∀ θ, nll a y τ m ≤ nll a y τ θ
  design : ∀ x, Fintype.card ι * (lam * ‖x‖ ^ 2) ≤ ∑ i, ⟪a i, x⟫ ^ 2

/-- The lower bound of the curvature and of the squared gradients at the mode, for logistic regression. -/
noncomputable def low (A lam : ℝ) : ℝ := sigmoid (-A ^ 2) ^ 2 * lam

theorem low_pos {A lam : ℝ} (h : 0 < lam) : 0 < low A lam := mul_pos (pow_pos (sigmoid_pos _) 2) h

/-! ### The derivatives of the logistic loss -/

theorem d1 (y t : ℝ) : HasDerivAt (fun t => log (1 + exp (-(y * t)))) (-(sigmoid (-(y * t)) * y)) t := by
  have h1 : HasDerivAt (fun t => 1 + exp (-(y * t))) (exp (-(y * t)) * -y) t :=
    ((((hasDerivAt_id t).const_mul y).neg.congr_deriv (by simp)).exp).const_add 1
  refine (h1.log (by positivity)).congr_deriv ?_
  rw [sigmoid_def, neg_neg]
  have h2 : exp (y * t) * exp (-(y * t)) = 1 := by rw [← exp_add]; simp
  field_simp
  linear_combination (-y) * h2

theorem d2 {y : ℝ} (hy : y = 1 ∨ y = -1) (t : ℝ) : HasDerivAt (fun t => -(sigmoid (-(y * t)) * y)) (sigmoid t * (1 - sigmoid t)) t := by
  rcases hy with rfl | rfl
  · have e : (fun t => -(sigmoid (-(1 * t)) * 1)) = fun t => sigmoid t - 1 := funext fun t => by rw [one_mul, sigmoid_neg]; ring
    rw [e]; exact (hasDerivAt_sigmoid t).sub_const 1
  · have e : (fun t => -(sigmoid (-(-1 * t)) * -1)) = fun t => sigmoid t := funext fun t => by ring_nf
    rw [e]; exact hasDerivAt_sigmoid t

theorem sig_lip (s t : ℝ) : |sigmoid t - sigmoid s| ≤ |t - s| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := sigmoid) (f' := fun t => sigmoid t * (1 - sigmoid t)) (C := 1) (x := s) (y := t)
    (fun t _ => (hasDerivAt_sigmoid t).hasDerivWithinAt) (fun t _ => by
      have h0 := sigmoid_pos t; have h1 := sigmoid_lt_one t
      rw [norm_eq_abs, abs_of_nonneg (mul_nonneg h0.le (by linarith))]; nlinarith) (mem_univ _) (mem_univ _)
  simpa using h

/-- The second derivative is bounded by one, and it has the Lipschitz constant one. -/
theorem d2_facts (s t : ℝ) : |sigmoid t * (1 - sigmoid t)| ≤ 1 ∧ |sigmoid t * (1 - sigmoid t) - sigmoid s * (1 - sigmoid s)| ≤ |t - s| := by
  have h0 := sigmoid_pos t; have h1 := sigmoid_lt_one t; have h2 := sigmoid_pos s; have h3 := sigmoid_lt_one s
  refine ⟨by rw [abs_of_nonneg (mul_nonneg h0.le (by linarith))]; nlinarith, ?_⟩
  have e : sigmoid t * (1 - sigmoid t) - sigmoid s * (1 - sigmoid s) = (sigmoid t - sigmoid s) * (1 - sigmoid t - sigmoid s) := by ring
  rw [e, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)).trans (sig_lip s t)

/-- The bounds from below for `|t| ≤ R`. -/
theorem low_facts {y t R : ℝ} (hy : y = 1 ∨ y = -1) (ht : |t| ≤ R) :
    sigmoid (-R) ^ 2 ≤ sigmoid t * (1 - sigmoid t) ∧ sigmoid (-R) ^ 2 ≤ (-(sigmoid (-(y * t)) * y)) ^ 2 := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have h0 := sigmoid_pos (-R)
  have h1 : sigmoid (-R) ≤ sigmoid t := sigmoid_le t1
  have h2 : sigmoid (-R) ≤ sigmoid (-t) := sigmoid_le (by linarith)
  refine ⟨by rw [← sigmoid_neg, sq]; exact mul_le_mul h1 h2 h0.le (sigmoid_nonneg _), ?_⟩
  rcases hy with rfl | rfl
  · rw [one_mul, mul_one, neg_sq]; exact pow_le_pow_left₀ h0.le h2 2
  · rw [show -(-1 * t) = t by ring, show -(sigmoid t * -1) = sigmoid t by ring]; exact pow_le_pow_left₀ h0.le h1 2

/-! ### The assumptions of the theorem on large data sets -/

section

variable {a : ι → E} {y : ι → ℝ} {τ : ℝ} {m : E} {A lam : ℝ}

theorem grad_glm (a : ι → E) (y : ι → ℝ) (τ : ℝ) : grad a y τ = BigLogitGlm.grad a (fun i t => -(sigmoid (-(y i * t)) * y i)) τ := by
  funext i θ
  rw [grad, BigLogitGlm.grad, LogisticBias.score, neg_smul]

/-- Logistic regression as a generalized linear model. -/
theorem Design.glm (D : Design a y τ m A lam) :
    BigLogitGlm.Glm a (fun i t => log (1 + exp (-(y i * t)))) (fun i t => -(sigmoid (-(y i * t)) * y i)) (fun _ t => sigmoid t * (1 - sigmoid t)) τ m A
      (low A lam) := by
  have A0 : 0 ≤ A := zero_le_one.trans D.A1
  have am : ∀ i, |⟪a i, m⟫| ≤ A ^ 2 := fun i => (abs_real_inner_le_norm _ _).trans (by
    rw [sq]; exact mul_le_mul (D.feat i) D.mA (norm_nonneg _) A0)
  have lw : ∀ (f : ι → ℝ), (∀ i, sigmoid (-A ^ 2) ^ 2 ≤ f i) → ∀ x, Fintype.card ι * (low A lam * ‖x‖ ^ 2) ≤ ∑ i, f i * ⟪a i, x⟫ ^ 2 := fun f hf x => by
    calc Fintype.card ι * (low A lam * ‖x‖ ^ 2) = sigmoid (-A ^ 2) ^ 2 * (Fintype.card ι * (lam * ‖x‖ ^ 2)) := by rw [low]; ring
      _ ≤ sigmoid (-A ^ 2) ^ 2 * ∑ i, ⟪a i, x⟫ ^ 2 := mul_le_mul_of_nonneg_left (D.design x) (sq_nonneg _)
      _ = ∑ i, sigmoid (-A ^ 2) ^ 2 * ⟪a i, x⟫ ^ 2 := mul_sum _ _ _
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hf i) (sq_nonneg _)
  refine ⟨D.A1, low_pos D.lam0, fun i t => d1 _ _, fun i t => d2 (D.label i) t, D.feat, D.τ0, D.τA, D.mA, D.mode, fun i => ?_, fun i t _ => ?_, fun i t _ => ?_,
    lw _ fun i => (low_facts (D.label i) (am i)).1, fun x => ?_⟩
  · have h0 := sigmoid_pos (-(y i * ⟪a i, m⟫)); have h1 := sigmoid_lt_one (-(y i * ⟪a i, m⟫))
    have h2 : |y i| = 1 := by rcases D.label i with h | h <;> rw [h] <;> simp
    rw [abs_neg, abs_mul, h2, mul_one, abs_of_pos h0]; linarith [D.A1]
  · exact (d2_facts 0 t).1.trans D.A1
  · exact (d2_facts _ t).2.trans (le_mul_of_one_le_left (abs_nonneg _) D.A1)
  · refine (lw _ (fun i => (low_facts (D.label i) (am i)).2) x).trans (le_of_eq (sum_congr rfl fun i _ => by ring))

/-- `grad` is the gradient of the potential. -/
theorem nll_grad [CompleteSpace E] [Nonempty ι] (a : ι → E) (y : ι → ℝ) (τ : ℝ) (θ : E) : HasGradientAt (nll a y τ) (∑ i, grad a y τ i θ) θ := by
  rw [grad_glm]; exact BigLogitGlm.loss_grad (fun i t => d1 (y i) t) θ

/-- The potential is convex. -/
theorem nll_convex (hy : ∀ i, y i = 1 ∨ y i = -1) (τ0 : 0 ≤ τ) : ConvexOn ℝ univ (nll a y τ) := by
  refine BigLogitGlm.loss_convex (ψ := fun i t => log (1 + exp (-(y i * t)))) (fun i => ?_) τ0
  have e1 : deriv (fun t => log (1 + exp (-(y i * t)))) = fun t => -(sigmoid (-(y i * t)) * y i) := funext fun t => (d1 (y i) t).deriv
  refine Monotone.convexOn_univ_of_deriv (fun t => (d1 (y i) t).differentiableAt) ?_
  rw [e1]
  refine monotone_of_deriv_nonneg (fun t => (d2 (hy i) t).differentiableAt) fun t => ?_
  rw [(d2 (hy i) t).deriv]
  exact mul_nonneg (sigmoid_nonneg _) (by linarith [sigmoid_le_one t])

/-- **Logistic regression satisfies the assumptions of the theorem on large data sets**, with constants that depend on `A` and `lam` only. -/
theorem data [CompleteSpace E] (D : Design a y τ m A lam) (hN : 4 * A ^ 4 / low A lam ≤ Fintype.card ι) :
    Data (grad a y τ) m (hess a τ m) (2 * A ^ 4) (low A lam) (low A lam / 4) 1 := by
  rw [grad_glm]; exact D.glm.data hN

/-! ### A condition on the data alone -/

/-- **The data overlap**: for every direction `u` the margins of the data on the wrong side have at least the mean `δ |u|`. Data that a hyperplane through the origin separates
do not satisfy this for any `δ > 0`. -/
def Overlap (a : ι → E) (y : ι → ℝ) (δ : ℝ) : Prop := ∀ u, Fintype.card ι * (δ * ‖u‖) ≤ ∑ i, max 0 (-(y i * ⟪a i, u⟫))

theorem max_le_log (s : ℝ) : max 0 (-s) ≤ log (1 + exp (-s)) := by
  refine max_le (log_nonneg (by linarith [exp_pos (-s)])) ?_
  calc -s = log (exp (-s)) := (log_exp _).symm
    _ ≤ log (1 + exp (-s)) := log_le_log (exp_pos _) (by linarith)

/-- **Overlapping data have a mode**, and its distance from the origin is at most `log 2 / δ`. -/
theorem mode_of_overlap [FiniteDimensional ℝ E] [Nonempty ι] {δ : ℝ} (δ0 : 0 < δ) (τ0 : 0 ≤ τ) (ov : Overlap a y δ) :
    ∃ m, (∀ θ, nll a y τ m ≤ nll a y τ θ) ∧ ‖m‖ ≤ log 2 / δ := by
  have N0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have lb : ∀ θ, Fintype.card ι * δ * ‖θ‖ ≤ nll a y τ θ := fun θ => by
    have h1 : ∑ i, max 0 (-(y i * ⟪a i, θ⟫)) ≤ ∑ i, log (1 + exp (-(y i * ⟪a i, θ⟫))) := sum_le_sum fun i _ => max_le_log _
    have h2 : 0 ≤ τ / 2 * ‖θ‖ ^ 2 := by positivity
    have h3 := ov θ
    rw [nll]; linarith
  have cont : Continuous (nll a y τ) := continuous_iff_continuousAt.2 fun θ => (nll_grad a y τ θ).hasFDerivAt.continuousAt
  have lim : Tendsto (nll a y τ) (cocompact E) atTop :=
    tendsto_atTop_mono lb (tendsto_norm_cocompact_atTop.const_mul_atTop (by positivity))
  obtain ⟨m, hm⟩ := cont.exists_forall_le lim
  refine ⟨m, hm, ?_⟩
  have h0 : nll a y τ 0 = Fintype.card ι * log 2 := by
    simp only [nll, inner_zero_right, mul_zero, neg_zero, exp_zero, norm_zero]
    rw [sum_const, card_univ, nsmul_eq_mul]; norm_num
  have h1 := (lb m).trans ((hm 0).trans h0.le)
  rw [le_div_iff₀ δ0]
  have h2 : Fintype.card ι * (‖m‖ * δ) ≤ Fintype.card ι * log 2 := by linarith
  exact le_of_mul_le_mul_left h2 N0

/-- **Overlap implies all assumptions**: bounded features that overlap have a mode `m` for which `Design` holds. -/
theorem design_of_overlap [FiniteDimensional ℝ E] [Nonempty ι] {δ : ℝ} (δ0 : 0 < δ) (A1 : 1 ≤ A) (hδ : log 2 / δ ≤ A) (feat : ∀ i, ‖a i‖ ≤ A)
    (label : ∀ i, y i = 1 ∨ y i = -1) (τ0 : 0 ≤ τ) (τA : τ ≤ A) (ov : Overlap a y δ) : ∃ m, Design a y τ m A (δ ^ 2) := by
  have N0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨m, hm, mA⟩ := mode_of_overlap δ0 τ0 ov
  refine ⟨m, A1, by positivity, feat, label, τ0, τA, mA.trans hδ, hm, fun x => ?_⟩
  have h1 : (∑ i, max 0 (-(y i * ⟪a i, x⟫))) ^ 2 ≤ Fintype.card ι * ∑ i, ⟪a i, x⟫ ^ 2 := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [card_univ]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) N0.le
    have h2 : (y i * ⟪a i, x⟫) ^ 2 = ⟪a i, x⟫ ^ 2 := by rcases label i with h | h <;> rw [h] <;> ring
    rw [← h2]
    rcases le_total 0 (-(y i * ⟪a i, x⟫)) with h | h
    · rw [max_eq_right h, neg_sq]
    · rw [max_eq_left h, zero_pow two_ne_zero]; positivity
  have h2 : (Fintype.card ι * (δ * ‖x‖)) ^ 2 ≤ (∑ i, max 0 (-(y i * ⟪a i, x⟫))) ^ 2 := pow_le_pow_left₀ (by positivity) (ov x) 2
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (h2.trans h1)) N0
  ring

/-- **Separated data**: if a hyperplane through the origin separates the two classes, the loss without a prior has no minimum, and `Overlap` does not hold for any `δ > 0`. -/
theorem separated [Nonempty ι] {u : E} (h : ∀ i, 0 < y i * ⟪a i, u⟫) : (¬∃ m, ∀ θ, nll a y 0 m ≤ nll a y 0 θ) ∧ ∀ δ, 0 < δ → ¬Overlap a y δ := by
  constructor
  · rintro ⟨m, hm⟩
    refine absurd (hm (m + u)) (not_le.2 ?_)
    simp only [nll, zero_div, zero_mul, add_zero]
    refine sum_lt_sum_of_nonempty univ_nonempty fun i _ => log_lt_log (by positivity) ?_
    have := exp_lt_exp.2 (show -(y i * ⟪a i, m + u⟫) < -(y i * ⟪a i, m⟫) by rw [inner_add_right, mul_add]; linarith [h i])
    linarith
  · intro δ δ0 ov
    have h1 := ov u
    rw [sum_eq_zero fun i _ => max_eq_left (by linarith [h i])] at h1
    have N0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have u0 : 0 < ‖u‖ := norm_pos_iff.2 (by rintro rfl; simpa using h (Classical.arbitrary ι))
    have : 0 < (Fintype.card ι : ℝ) * (δ * ‖u‖) := by positivity
    linarith

/-! ### Data sets that satisfy the assumptions -/

/-- **A family of data sets of arbitrary size.** Every vector of an orthonormal basis occurs `n` times with each of the two labels. The data overlap with `δ = 1 / (2 D)`. -/
theorem balanced {D : ℕ} (b : OrthonormalBasis (Fin D) ℝ E) (n : ℕ) :
    Overlap (fun i : Fin n × (Fin D × Bool) => b i.2.1) (fun i => if i.2.2 then 1 else -1) (1 / (2 * D)) := fun u => by
  have h1 : ∑ i : Fin n × (Fin D × Bool), max 0 (-((if i.2.2 then (1 : ℝ) else -1) * ⟪b i.2.1, u⟫)) = n * ∑ j, |⟪b j, u⟫| := by
    rw [Fintype.sum_prod_type]
    change ∑ _k : Fin n, ∑ i : Fin D × Bool, max 0 (-((if i.2 then (1 : ℝ) else -1) * ⟪b i.1, u⟫)) = _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_prod_type]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false, one_mul, neg_mul, neg_neg]
    rcases le_total 0 ⟪b j, u⟫ with h | h
    · rw [max_eq_left (by linarith), max_eq_right h, abs_of_nonneg h, zero_add]
    · rw [max_eq_right (by linarith), max_eq_left h, abs_of_nonpos h, add_zero]
  have h2 : ‖u‖ ≤ ∑ j, |⟪b j, u⟫| := by
    calc ‖u‖ = ‖∑ j, ⟪b j, u⟫ • b j‖ := by rw [b.sum_repr']
      _ ≤ ∑ j, ‖⟪b j, u⟫ • b j‖ := norm_sum_le _ _
      _ = ∑ j, |⟪b j, u⟫| := sum_congr rfl fun j _ => by rw [norm_smul, norm_eq_abs, b.orthonormal.1 j, mul_one]
  rw [h1]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rcases Nat.eq_zero_or_pos D with h | h
  · subst h
    have : 0 ≤ (n : ℝ) * ∑ j, |⟪b j, u⟫| := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
    simpa using this
  · have D0 : (0 : ℝ) < D := by exact_mod_cast h
    calc ((n * (D * 2) : ℕ) : ℝ) * (1 / (2 * D) * ‖u‖) = n * ‖u‖ := by push_cast; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- **The assumptions can hold** in every dimension `D ≥ 1`, with the same constants for arbitrarily many data: the data sets `balanced` with `n ≥ 1` have `N = 2 D n` data and
satisfy `Design` with `A = 2 D` and `lam = (2 D)⁻²` for every prior precision `0 ≤ τ ≤ 2 D`. -/
theorem balanced_design [FiniteDimensional ℝ E] {D : ℕ} (D1 : 1 ≤ D) (b : OrthonormalBasis (Fin D) ℝ E) {n : ℕ} (n1 : 1 ≤ n) (τ0 : 0 ≤ τ) (τD : τ ≤ 2 * D) :
    ∃ m, Design (fun i : Fin n × (Fin D × Bool) => b i.2.1) (fun i => if i.2.2 then 1 else -1) τ m (2 * D) ((1 / (2 * D)) ^ 2) := by
  have D0 : (1 : ℝ) ≤ D := by exact_mod_cast D1
  have : Nonempty (Fin n) := ⟨⟨0, n1⟩⟩
  have : Nonempty (Fin D) := ⟨⟨0, D1⟩⟩
  refine design_of_overlap (by positivity) (by linarith) ?_ (fun i => ?_) (fun i => ?_) τ0 τD (balanced b n)
  · rw [div_div_eq_mul_div, div_one]
    have := log_two_lt_d9
    nlinarith
  · rw [b.orthonormal.1]; linarith
  · by_cases h : i.2.2 <;> simp [h]

end

end RTS.BigLogit
