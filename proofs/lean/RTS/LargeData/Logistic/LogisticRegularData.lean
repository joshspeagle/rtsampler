import RTS.Paper.Thermostat.ManyData
import RTS.LargeData.Logistic.LogisticWarmUp

/-!
# Logistic regression satisfies the condition for many data

This file belongs to the first online appendix of the paper on mini-batches, `prop:s-logistic`. The condition `eq:regular` of the paper is
`Paper.Thermostat.Regular`. It asks for a bound of the difference of two Hessians, and `BigLogit.data` proves the weaker bound for the remainder of the
gradient. Here every line of `eq:regular` is proved for the losses `L_i(x) = log (1 + exp (-y_i a_i · x)) + τ |x|² / (2 N)`.

* `loss`: the loss of one datum. `total_loss`: the sum of the losses is the potential `BigLogit.nll`.
* `loss_grad`, `total_hess`: the gradient of one loss and the Hessian of the sum.
* `regular_of_design`: the condition `eq:regular` for a data set with a mode.
* `logistic_regular`: the first part of the proposition. All constants are functions of `A` and `δ`.
* `independent_data`: the second part, for independent data.
* `balanced_regular`: data sets of arbitrary size that satisfy the hypotheses.
-/

open Real Finset Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.LogisticRegularData

open Paper.Thermostat BigLogit BigDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The loss `L_i(x) = log (1 + exp (-y_i a_i · x)) + τ |x|² / (2 N)` of the datum `i`. -/
noncomputable def loss (a : ι → E) (y : ι → ℝ) (τ : ℝ) (i : ι) (x : E) : ℝ := log (1 + exp (-(y i * ⟪a i, x⟫))) + τ / (2 * Fintype.card ι) * ‖x‖ ^ 2

variable {a : ι → E} {y : ι → ℝ} {τ : ℝ} {m : E} {A lam δ : ℝ}

theorem total_loss [Nonempty ι] (a : ι → E) (y : ι → ℝ) (τ : ℝ) : total (loss a y τ) = nll a y τ := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext x
  simp only [total, loss, nll]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  congr 1; field_simp

theorem loss_smooth (a : ι → E) (y : ι → ℝ) (τ : ℝ) (i : ι) : ContDiff ℝ 1 (loss a y τ i) := by
  have h1 : ContDiff ℝ 1 fun x : E => 1 + exp (-(y i * ⟪a i, x⟫)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).neg.exp
  exact (h1.log fun x => by positivity).add (contDiff_const.mul (contDiff_norm_sq ℝ))

section gradients

variable [CompleteSpace E]

/-- The gradient of the loss of one datum. -/
theorem loss_grad (a : ι → E) (y : ι → ℝ) (τ : ℝ) (i : ι) (x : E) : HasGradientAt (loss a y τ i) (grad a y τ i x) x := by
  have h1 : HasFDerivAt (fun x => log (1 + exp (-(y i * ⟪a i, x⟫)))) ((-(sigmoid (-(y i * ⟪a i, x⟫)) * y i)) • innerSL ℝ (a i)) x :=
    (d1 (y i) ⟪a i, x⟫).comp_hasFDerivAt x (innerSL ℝ (a i)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : E => τ / (2 * Fintype.card ι) * ‖x‖ ^ 2) ((τ / (2 * Fintype.card ι)) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul _
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.add h2).congr_fderiv ?_
  ext v
  rw [grad_glm, BigLogitGlm.grad]
  simp
  ring

theorem gradient_loss (a : ι → E) (y : ι → ℝ) (τ : ℝ) (i : ι) : gradient (loss a y τ i) = grad a y τ i := funext fun x => (loss_grad a y τ i x).gradient

theorem gradient_sum [Nonempty ι] (a : ι → E) (y : ι → ℝ) (τ : ℝ) : gradient (total (loss a y τ)) = fun x => ∑ i, grad a y τ i x := funext fun x => by
  rw [total_loss]; exact (nll_grad a y τ x).gradient

end gradients

variable [FiniteDimensional ℝ E]

/-- The Hessian of the sum of the losses. -/
theorem total_hess [Nonempty ι] (hy : ∀ i, y i = 1 ∨ y i = -1) (x : E) :
    HasFDerivAt (gradient (total (loss a y τ))) ((Fintype.card ι : ℝ) • hess a τ x) x := by
  rw [gradient_sum]; exact hess_deriv hy τ x

theorem hessian_loss [Nonempty ι] (hy : ∀ i, y i = 1 ∨ y i = -1) (x : E) : hessian (total (loss a y τ)) x = (Fintype.card ι : ℝ) • hess a τ x :=
  (total_hess hy x).fderiv

omit [FiniteDimensional ℝ E] in
/-- **The bound for the Hessian itself.** The second derivative of `t ↦ log (1 + exp (-t))` has the Lipschitz constant one, so the Hessians at two points differ
by at most `N A³` times the distance of the points. -/
theorem hess_lip [Nonempty ι] (A0 : 0 ≤ A) (feat : ∀ i, ‖a i‖ ≤ A) (x x' : E) :
    ‖(Fintype.card ι : ℝ) • hess a τ x - (Fintype.card ι : ℝ) • hess a τ x'‖ ≤ Fintype.card ι * A ^ 3 * ‖x - x'‖ := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∀ q v, ((Fintype.card ι : ℝ) • hess a τ q) v = ∑ i, (sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫) * ⟪a i, v⟫) • a i + τ • v := fun q v => by
    rw [_root_.smul_apply, hess_apply, smul_smul, mul_inv_cancel₀ N0, one_smul]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e2 : ((Fintype.card ι : ℝ) • hess a τ x - (Fintype.card ι : ℝ) • hess a τ x') v =
      ∑ i, ((sigmoid ⟪a i, x⟫ * (1 - sigmoid ⟪a i, x⟫) - sigmoid ⟪a i, x'⟫ * (1 - sigmoid ⟪a i, x'⟫)) * ⟪a i, v⟫) • a i := by
    change ((Fintype.card ι : ℝ) • hess a τ x) v - ((Fintype.card ι : ℝ) • hess a τ x') v = _
    rw [e, e, add_sub_add_right_eq_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← sub_smul]; congr 1; ring
  rw [e2]
  have k : ∀ i, ‖((sigmoid ⟪a i, x⟫ * (1 - sigmoid ⟪a i, x⟫) - sigmoid ⟪a i, x'⟫ * (1 - sigmoid ⟪a i, x'⟫)) * ⟪a i, v⟫) • a i‖ ≤
      A ^ 3 * ‖x - x'‖ * ‖v‖ := fun i => by
    have b : ∀ u : E, |⟪a i, u⟫| ≤ A * ‖u‖ := fun u => (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (feat i) (norm_nonneg _))
    have c := (d2_facts ⟪a i, x'⟫ ⟪a i, x⟫).2
    rw [← inner_sub_right] at c
    rw [norm_smul, norm_eq_abs, abs_mul]
    calc _ ≤ A * ‖x - x'‖ * (A * ‖v‖) * A :=
          mul_le_mul (mul_le_mul (c.trans (b _)) (b v) (abs_nonneg _) (by positivity)) (feat i) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => k i).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **The condition `eq:regular` for logistic regression.** The mode, the covariates and the prior precision are at most `A`, and the mean of the squares `(a_i · x)²` is
at least `lam |x|²`. -/
theorem regular_of_design (D : Design a y τ m A lam) (hN : 4 * A ^ 4 / low A lam ≤ Fintype.card ι) :
    Regular (loss a y τ) m (2 * A ^ 4) (low A lam) (low A lam / 4) 1 := by
  have A0 : 0 < A := zero_lt_one.trans_le D.A1
  have N0 : 0 < (Fintype.card ι : ℝ) := lt_of_lt_of_le (div_pos (by positivity) (low_pos D.lam0)) hN
  have ne : Nonempty ι := Fintype.card_pos_iff.1 (by exact_mod_cast N0)
  have T := BigLogit.data D hN
  have one : ∀ (t : ℝ) (x : E), (t • (1 : E →L[ℝ] E)) x = t • x := fun t x => rfl
  have s1 : ∀ (t : ℝ) (x z : E), ⟪(t • (1 : E →L[ℝ] E)) x, z⟫ = ⟪x, (t • (1 : E →L[ℝ] E)) z⟫ := fun t x z => by
    rw [one, one, real_inner_smul_left, real_inner_smul_right]
  have sH : ∀ x z, ⟪((Fintype.card ι : ℝ) • hess a τ m) x, z⟫ = ⟪x, ((Fintype.card ι : ℝ) • hess a τ m) z⟫ := (hess_facts D m).1
  exact
    { one_le := T.κ1
      lam_pos := T.l0
      ς_pos := T.ς0
      r_pos := one_pos
      smooth := loss_smooth a y τ
      twice := fun x _ => (total_hess D.label x).differentiableAt
      minimum := Eventually.of_forall fun x => by rw [total_loss]; exact D.mode x
      size := fun i => by rw [gradient_loss]; exact T.size i
      lipschitz := fun i x x' hx hx' => by rw [gradient_loss]; exact T.lip i x x' hx hx'
      hessian_near := fun x _ => by
        rw [hessian_loss D.label, hessian_loss D.label]
        refine (hess_lip A0.le D.feat x m).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ N0.le) (norm_nonneg _))
        have p3 : A ^ 3 ≤ A ^ 4 := pow_le_pow_right₀ D.A1 (by norm_num)
        linarith [pow_pos A0 4]
      lower := by
        rw [hessian_loss D.label]
        refine le_of_form (s1 _) sH fun x => ?_
        rw [one, real_inner_smul_right, _root_.smul_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm, mul_assoc]
        exact mul_le_mul_of_nonneg_left (T.low x) N0.le
      upper := by
        rw [hessian_loss D.label]
        refine le_of_form sH (s1 _) fun x => ?_
        rw [one, real_inner_smul_right, _root_.smul_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans ?_) N0.le
        have := mul_le_mul_of_nonneg_left (T.top x) (norm_nonneg x)
        linarith
      vary := by
        have so : ∀ (s : Finset ι) (v : E), (∑ i ∈ s, outer (gradient (loss a y τ i) m)) v = ∑ i ∈ s, ⟪grad a y τ i m, v⟫ • grad a y τ i m := fun s v => by
          rw [_root_.sum_apply]; exact sum_congr rfl fun i _ => by rw [outer_apply, gradient_loss]
        refine le_of_form (s1 _) (fun x z => ?_) fun x => ?_
        · rw [so, so, sum_inner, inner_sum]
          exact sum_congr rfl fun i _ => by rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x]; ring
        · rw [one, so, real_inner_smul_right, real_inner_self_eq_norm_sq, inner_sum, mul_assoc]
          refine (T.fisher x).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
          rw [real_inner_smul_right, real_inner_comm x]; ring }

/-! ### The condition on the data alone -/

/-- A number that bounds the covariates, the prior precision and the mode. It depends on `A` and `δ` only. -/
noncomputable def bound (A δ : ℝ) : ℝ := max 1 (max A (log 2 / δ))

/-- **`prop:s-logistic`, the first part.** The covariates and the prior precision are at most `A`, the labels are `±1`, and the classes overlap with the number `δ`.
Then `L` is convex and has a minimum `m`, and the condition `eq:regular` holds with `r = 1` if there are at least `4 b⁴ / λ` data. The numbers `b = bound A δ`,
`κ = 2 b⁴`, `λ = low b δ²` and `ς = λ / 4` depend on `A` and `δ` only. -/
theorem logistic_regular [Nonempty ι] (δ0 : 0 < δ) (feat : ∀ i, ‖a i‖ ≤ A) (label : ∀ i, y i = 1 ∨ y i = -1) (τ0 : 0 ≤ τ) (τA : τ ≤ A)
    (overlap : ∀ u, δ * ‖u‖ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, max 0 (-(y i * ⟪a i, u⟫))) :
    ConvexOn ℝ univ (total (loss a y τ)) ∧ ∃ m, (∀ x, total (loss a y τ) m ≤ total (loss a y τ) x) ∧
      (4 * bound A δ ^ 4 / low (bound A δ) (δ ^ 2) ≤ Fintype.card ι →
        Regular (loss a y τ) m (2 * bound A δ ^ 4) (low (bound A δ) (δ ^ 2)) (low (bound A δ) (δ ^ 2) / 4) 1) := by
  have N0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have ov : Overlap a y δ := fun u => by
    have := mul_le_mul_of_nonneg_left (overlap u) N0.le
    rwa [mul_inv_cancel_left₀ N0.ne'] at this
  have b1 : 1 ≤ bound A δ := le_max_left _ _
  have b2 : A ≤ bound A δ := (le_max_left _ _).trans (le_max_right _ _)
  have b3 : log 2 / δ ≤ bound A δ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨m, D⟩ := design_of_overlap (A := bound A δ) δ0 b1 b3 (fun i => (feat i).trans b2) label τ0 (τA.trans b2) ov
  rw [total_loss]
  exact ⟨nll_convex label τ0, m, D.mode, fun hN => by have := regular_of_design D hN; exact this⟩

/-- **`prop:s-logistic`, the second part.** The data `X i = (a_i, y_i)` are independent copies of a pair with the law `ρ`, the covariates are bounded by `A`, the labels
are `±1`, and for every `u ≠ 0` a datum lies on the wrong side of the hyperplane with the normal vector `u` with a positive probability. Then there is `δ > 0` such
that almost surely the first `N` data overlap with the number `δ` for all large `N`. -/
theorem independent_data [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {X : ℕ → Ω → E × ℝ}
    {ρ : Measure (E × ℝ)} [IsProbabilityMeasure ρ] (feat : ∀ᵐ q ∂ρ, ‖q.1‖ ≤ A) (label : ∀ᵐ q ∂ρ, q.2 = 1 ∨ q.2 = -1)
    (wrong : ∀ u : E, u ≠ 0 → 0 < ρ {q | q.2 * ⟪q.1, u⟫ < 0}) (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X Q) (law : ∀ i, Q.map (X i) = ρ) :
    ∃ δ, 0 < δ ∧ ∀ᵐ ω ∂Q, (∀ i, ‖(X i ω).1‖ ≤ A ∧ ((X i ω).2 = 1 ∨ (X i ω).2 = -1)) ∧ ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → 0 < N →
      ∀ u, δ * ‖u‖ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, max 0 (-((X i ω).2 * ⟪(X i ω).1, u⟫)) := by
  obtain ⟨δ, δ0, h⟩ := BigLogitIid.overlap ⟨feat, label, wrong⟩ mX ind law
  refine ⟨δ, δ0, h.mono fun ω ⟨h1, h2, N₀, h3⟩ => ⟨fun i => ⟨h1 i, h2 i⟩, N₀, fun N hN n0 u => ?_⟩⟩
  have N0 : 0 < (N : ℝ) := by exact_mod_cast n0
  have k := h3 N hN u
  rw [Fintype.card_fin] at k
  rwa [← div_eq_inv_mul, le_div_iff₀ N0, mul_comm]

/-- **Data sets that satisfy all hypotheses**, in every dimension `D ≥ 1` and of arbitrary size. Every vector of an orthonormal basis occurs `n` times with each of
the two labels, the prior precision is one, and the condition `eq:regular` holds for all large `n` with the same numbers. -/
theorem balanced_regular {D : ℕ} (D1 : 1 ≤ D) (b : OrthonormalBasis (Fin D) ℝ E) : ∃ κ lam ς : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
    ∃ m, Regular (loss (fun i : Fin n × (Fin D × Bool) => b i.2.1) (fun i => if i.2.2 then 1 else -1) 1) m κ lam ς 1 := by
  have D0 : (1 : ℝ) ≤ D := by exact_mod_cast D1
  refine ⟨2 * (2 * (D : ℝ)) ^ 4, low (2 * D) ((1 / (2 * D)) ^ 2), low (2 * D) ((1 / (2 * D)) ^ 2) / 4, max 1 ⌈4 * (2 * (D : ℝ)) ^ 4 / low (2 * D) ((1 / (2 * D)) ^ 2)⌉₊, fun n hn => ?_⟩
  obtain ⟨m, h⟩ := balanced_design (τ := 1) D1 b (n := n) ((le_max_left _ _).trans hn) zero_le_one (by linarith)
  refine ⟨m, regular_of_design h ?_⟩
  have h1 : 4 * (2 * (D : ℝ)) ^ 4 / low (2 * D) ((1 / (2 * D)) ^ 2) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  refine h1.trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end RTS.LogisticRegularData
