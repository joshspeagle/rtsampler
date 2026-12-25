import RTS.LargeData.ReferencePath.LargeDataDefs

/-!
# Generalized linear models with many data (paper: `thm:large-data`, examples)

The loss of the datum `i` is `ψ i (a i · θ)` with the features `a i`, and the prior is `N(0, τ⁻¹)`, so the potential of the posterior is
`∑ i, ψ i (a i · θ) + τ |θ|² / 2`. Every datum carries the share `1 / N` of the prior. If the features, the mode and the first derivatives of the `ψ i` near the mode have a
common bound `A`, and the mean Hessian and the mean square of the gradients at the mode have the common lower bound `c`, then the data set satisfies
`BigDefs.Data` with constants that depend on `A` and `c` only.

* `loss`, `grad`, `hess`: the potential, the gradient for one datum, and the mean Hessian at `m`.
* `Glm`: the assumptions.
* `loss_grad`, `loss_convex`: `grad` belongs to `loss`, and `loss` is convex if every `ψ i` is.
* `Glm.data`: the assumptions of the theorem on large data sets hold.
-/

open Real Finset Set
open scoped RealInnerProductSpace

namespace RTS.BigLogitGlm

open BigDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The potential of the posterior. -/
noncomputable def loss (a : ι → E) (ψ : ι → ℝ → ℝ) (τ : ℝ) (θ : E) : ℝ := ∑ i, ψ i ⟪a i, θ⟫ + τ / 2 * ‖θ‖ ^ 2

/-- The gradient of the loss of the datum `i` with its share of the prior. The derivative of `ψ i` is `ψ' i`. -/
noncomputable def grad (a : ι → E) (ψ' : ι → ℝ → ℝ) (τ : ℝ) (i : ι) (θ : E) : E := ψ' i ⟪a i, θ⟫ • a i + (τ / Fintype.card ι) • θ

/-- The mean of the Hessians at `m`. The second derivative of `ψ i` is `ψ'' i`. -/
noncomputable def hess (a : ι → E) (ψ'' : ι → ℝ → ℝ) (τ : ℝ) (m : E) : E →L[ℝ] E :=
  (Fintype.card ι : ℝ)⁻¹ • (∑ i, ψ'' i ⟪a i, m⟫ • InnerProductSpace.rankOne ℝ (a i) (a i) + τ • ContinuousLinearMap.id ℝ E)

/-- **The assumptions on a generalized linear model.** The bounds hold with one number `A`, for the derivatives of `ψ i` only at the distance `A` from `a i · m`. The
last two lines say that the mean Hessian of the data and the mean of the squares of their gradients at the mode are at least `c`. -/
structure Glm (a : ι → E) (ψ ψ' ψ'' : ι → ℝ → ℝ) (τ : ℝ) (m : E) (A c : ℝ) : Prop where
  A1 : 1 ≤ A
  c0 : 0 < c
  d1 : ∀ i t, HasDerivAt (ψ i) (ψ' i t) t
  d2 : ∀ i t, HasDerivAt (ψ' i) (ψ'' i t) t
  feat : ∀ i, ‖a i‖ ≤ A
  τ0 : 0 ≤ τ
  τA : τ ≤ A
  mA : ‖m‖ ≤ A
  mode : ∀ θ, loss a ψ τ m ≤ loss a ψ τ θ
  size : ∀ i, |ψ' i ⟪a i, m⟫| ≤ A
  curv : ∀ i t, |t - ⟪a i, m⟫| ≤ A → |ψ'' i t| ≤ A
  lip : ∀ i t, |t - ⟪a i, m⟫| ≤ A → |ψ'' i t - ψ'' i ⟪a i, m⟫| ≤ A * |t - ⟪a i, m⟫|
  low : ∀ x, Fintype.card ι * (c * ‖x‖ ^ 2) ≤ ∑ i, ψ'' i ⟪a i, m⟫ * ⟪a i, x⟫ ^ 2
  fisher : ∀ x, Fintype.card ι * (c * ‖x‖ ^ 2) ≤ ∑ i, (ψ' i ⟪a i, m⟫ * ⟪a i, x⟫) ^ 2

variable {a : ι → E} {ψ ψ' ψ'' : ι → ℝ → ℝ} {τ : ℝ} {m : E} {A c : ℝ}

theorem sum_grad [Nonempty ι] (a : ι → E) (ψ' : ι → ℝ → ℝ) (τ : ℝ) (θ : E) : ∑ i, grad a ψ' τ i θ = ∑ i, ψ' i ⟪a i, θ⟫ • a i + τ • θ := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [grad, sum_add_distrib, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ N0]

theorem hess_apply (a : ι → E) (ψ'' : ι → ℝ → ℝ) (τ : ℝ) (m x : E) :
    hess a ψ'' τ m x = (Fintype.card ι : ℝ)⁻¹ • (∑ i, (ψ'' i ⟪a i, m⟫ * ⟪a i, x⟫) • a i + τ • x) := by
  simp only [hess, _root_.smul_apply, _root_.add_apply, _root_.sum_apply, InnerProductSpace.rankOne_apply, ContinuousLinearMap.id_apply, smul_smul]

/-- `grad` is the gradient of `loss`. -/
theorem loss_grad [CompleteSpace E] [Nonempty ι] (d1 : ∀ i t, HasDerivAt (ψ i) (ψ' i t) t) (θ : E) :
    HasGradientAt (loss a ψ τ) (∑ i, grad a ψ' τ i θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, sum_grad]
  have h1 : HasFDerivAt (fun θ : E => ∑ i, ψ i ⟪a i, θ⟫) (∑ i, ψ' i ⟪a i, θ⟫ • innerSL ℝ (a i)) θ :=
    HasFDerivAt.fun_sum fun i _ => (d1 i ⟪a i, θ⟫).comp_hasFDerivAt θ (innerSL ℝ (a i)).hasFDerivAt
  have h2 : HasFDerivAt (fun θ : E => τ / 2 * ‖θ‖ ^ 2) ((τ / 2) • (2 • innerSL ℝ θ)) θ := (hasStrictFDerivAt_norm_sq θ).hasFDerivAt.const_mul _
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp [sum_inner, inner_add_left, real_inner_smul_left]
  ring

/-- The potential is convex if every `ψ i` is. -/
theorem loss_convex (hψ : ∀ i, ConvexOn ℝ univ (ψ i)) (τ0 : 0 ≤ τ) : ConvexOn ℝ univ (loss a ψ τ) := by
  have h1 : ∀ s : Finset ι, ConvexOn ℝ univ fun θ : E => ∑ i ∈ s, ψ i ⟪a i, θ⟫ := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | insert i s hi ih =>
      simp only [sum_insert hi]
      exact ((hψ i).comp_linearMap (innerSL ℝ (a i)).toLinearMap).add ih
  have h2 : ConvexOn ℝ univ fun θ : E => τ / 2 * ‖θ‖ ^ 2 :=
    ((convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2).smul (by positivity : 0 ≤ τ / 2)
  exact (h1 univ).add h2

namespace Glm

variable (G : Glm a ψ ψ' ψ'' τ m A c)

include G

theorem near {x : E} (hx : ‖x - m‖ ≤ 1) (i : ι) : |⟪a i, x⟫ - ⟪a i, m⟫| ≤ A * ‖x - m‖ ∧ |⟪a i, x⟫ - ⟪a i, m⟫| ≤ A := by
  have h1 : |⟪a i, x⟫ - ⟪a i, m⟫| ≤ A * ‖x - m‖ := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (G.feat i) (norm_nonneg _))
  exact ⟨h1, h1.trans (mul_le_of_le_one_right (zero_le_one.trans G.A1) hx)⟩

/-- The first derivative has the Lipschitz constant `A` near the mode. -/
theorem lip1 (i : ι) {s t : ℝ} (hs : |s - ⟪a i, m⟫| ≤ A) (ht : |t - ⟪a i, m⟫| ≤ A) : |ψ' i t - ψ' i s| ≤ A * |t - s| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ' i) (f' := ψ'' i) (s := Metric.closedBall ⟪a i, m⟫ A) (x := s) (y := t) (C := A)
    (fun t _ => (G.d2 i t).hasDerivWithinAt) (fun t ht => by
      rw [Metric.mem_closedBall, Real.dist_eq] at ht; exact G.curv i t ht) (convex_closedBall _ _) (by rwa [Metric.mem_closedBall, Real.dist_eq])
    (by rwa [Metric.mem_closedBall, Real.dist_eq])
  simpa only [norm_eq_abs] using h

/-- The error of the linear approximation of the first derivative. -/
theorem lin1 (i : ι) {t : ℝ} (ht : |t - ⟪a i, m⟫| ≤ A) :
    |ψ' i t - ψ' i ⟪a i, m⟫ - ψ'' i ⟪a i, m⟫ * (t - ⟪a i, m⟫)| ≤ A * |t - ⟪a i, m⟫| ^ 2 := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => ψ' i s - ψ'' i ⟪a i, m⟫ * s) (f' := fun s => ψ'' i s - ψ'' i ⟪a i, m⟫)
    (s := Metric.closedBall ⟪a i, m⟫ |t - ⟪a i, m⟫|) (x := ⟪a i, m⟫) (y := t) (C := A * |t - ⟪a i, m⟫|)
    (fun s _ => ((G.d2 i s).sub (((hasDerivAt_id s).const_mul _).congr_deriv (mul_one _))).hasDerivWithinAt) (fun s hs => by
      rw [Metric.mem_closedBall, Real.dist_eq] at hs
      exact (G.lip i s (hs.trans ht)).trans (mul_le_mul_of_nonneg_left hs (zero_le_one.trans G.A1))) (convex_closedBall _ _)
    (Metric.mem_closedBall_self (abs_nonneg _)) (by rw [Metric.mem_closedBall, Real.dist_eq])
  simp only [norm_eq_abs] at h
  calc _ = |ψ' i t - ψ'' i ⟪a i, m⟫ * t - (ψ' i ⟪a i, m⟫ - ψ'' i ⟪a i, m⟫ * ⟪a i, m⟫)| := by congr 1; ring
    _ ≤ A * |t - ⟪a i, m⟫| * |t - ⟪a i, m⟫| := h
    _ = _ := by ring

/-- The gradient of the potential vanishes at the mode. -/
theorem mode_zero [CompleteSpace E] [Nonempty ι] : ∑ i, grad a ψ' τ i m = 0 := by
  have h := (loss_grad (a := a) (τ := τ) G.d1 m).hasFDerivAt
  have h1 : IsLocalMin (loss a ψ τ) m := Filter.Eventually.of_forall G.mode
  have h2 := h1.hasFDerivAt_eq_zero h
  exact (InnerProductSpace.toDual ℝ E).map_eq_zero_iff.1 h2

/-- **Generalized linear models satisfy the assumptions of the theorem on large data sets**, with constants that depend on `A` and `c` only. -/
theorem data [CompleteSpace E] (hN : 4 * A ^ 4 / c ≤ Fintype.card ι) : Data (grad a ψ' τ) m (hess a ψ'' τ m) (2 * A ^ 4) c (c / 4) 1 := by
  have A1 := G.A1
  have A0 : 0 < A := zero_lt_one.trans_le A1
  have c0 := G.c0
  have N0 : 0 < (Fintype.card ι : ℝ) := lt_of_lt_of_le (by positivity) hN
  have ne : Nonempty ι := Fintype.card_pos_iff.1 (by exact_mod_cast N0)
  have N1 : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  obtain ⟨N, eN⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  have p2 : A ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ A1 (by norm_num)
  have p3 : A ^ 3 ≤ A ^ 4 := pow_le_pow_right₀ A1 (by norm_num)
  have p1 : A ≤ A ^ 4 := le_self_pow₀ A1 (by norm_num)
  have τN : τ / Fintype.card ι ≤ A := (div_le_self G.τ0 N1).trans G.τA
  have τ1 : 0 ≤ τ / Fintype.card ι := div_nonneg G.τ0 N0.le
  have mz := G.mode_zero
  refine ⟨by nlinarith [one_le_pow₀ (n := 4) A1], c0, by positivity, one_pos, fun i => ?_, mz, fun i => ?_, fun i x y hx hy => ?_, fun x hx => ?_, fun x y => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have h : Continuous (ψ' i) := continuous_iff_continuousAt.2 fun t => (G.d2 i t).continuousAt
    unfold grad; fun_prop
  · calc ‖grad a ψ' τ i m‖ ≤ ‖ψ' i ⟪a i, m⟫ • a i‖ + ‖(τ / Fintype.card ι) • m‖ := norm_add_le _ _
      _ = |ψ' i ⟪a i, m⟫| * ‖a i‖ + τ / Fintype.card ι * ‖m‖ := by rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_nonneg τ1]
      _ ≤ A * A + A * A := add_le_add (mul_le_mul (G.size i) (G.feat i) (norm_nonneg _) A0.le) (mul_le_mul τN G.mA (norm_nonneg _) A0.le)
      _ ≤ 2 * A ^ 4 := by nlinarith
  · have h1 := G.lip1 i (G.near hy i).2 (G.near hx i).2
    have h2 : |⟪a i, x⟫ - ⟪a i, y⟫| ≤ A * ‖x - y‖ := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (G.feat i) (norm_nonneg _))
    have e : grad a ψ' τ i x - grad a ψ' τ i y = (ψ' i ⟪a i, x⟫ - ψ' i ⟪a i, y⟫) • a i + (τ / Fintype.card ι) • (x - y) := by unfold grad; module
    calc ‖grad a ψ' τ i x - grad a ψ' τ i y‖ ≤ ‖(ψ' i ⟪a i, x⟫ - ψ' i ⟪a i, y⟫) • a i‖ + ‖(τ / Fintype.card ι) • (x - y)‖ := by rw [e]; exact norm_add_le _ _
      _ = |ψ' i ⟪a i, x⟫ - ψ' i ⟪a i, y⟫| * ‖a i‖ + τ / Fintype.card ι * ‖x - y‖ := by
          rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_nonneg τ1]
      _ ≤ A * (A * ‖x - y‖) * A + A * ‖x - y‖ := add_le_add (mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 A0.le)) (G.feat i) (norm_nonneg _)
          (by positivity)) (mul_le_mul_of_nonneg_right τN (norm_nonneg _))
      _ = (A ^ 3 + A) * ‖x - y‖ := by ring
      _ ≤ 2 * A ^ 4 * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · have e : ∑ i, grad a ψ' τ i x - (Fintype.card ι : ℝ) • hess a ψ'' τ m (x - m) =
        ∑ i, (ψ' i ⟪a i, x⟫ - ψ' i ⟪a i, m⟫ - ψ'' i ⟪a i, m⟫ * (⟪a i, x⟫ - ⟪a i, m⟫)) • a i := by
      have h1 : ∑ i, grad a ψ' τ i x = ∑ i, grad a ψ' τ i x - ∑ i, grad a ψ' τ i m := by rw [mz, sub_zero]
      rw [h1, sum_grad, sum_grad, hess_apply, smul_smul, mul_inv_cancel₀ N0.ne', one_smul]
      simp only [inner_sub_right, sub_smul, sum_sub_distrib, smul_sub]
      abel
    rw [e]
    calc _ ≤ ∑ i, ‖(ψ' i ⟪a i, x⟫ - ψ' i ⟪a i, m⟫ - ψ'' i ⟪a i, m⟫ * (⟪a i, x⟫ - ⟪a i, m⟫)) • a i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, 2 * A ^ 4 * ‖x - m‖ ^ 2 := sum_le_sum fun i _ => by
          obtain ⟨h1, h2⟩ := G.near hx i
          rw [norm_smul, norm_eq_abs]
          calc _ ≤ A * |⟪a i, x⟫ - ⟪a i, m⟫| ^ 2 * A := mul_le_mul (G.lin1 i h2) (G.feat i) (norm_nonneg _) (by positivity)
            _ ≤ A * (A * ‖x - m‖) ^ 2 * A := by gcongr
            _ = A ^ 4 * ‖x - m‖ ^ 2 := by ring
            _ ≤ 2 * A ^ 4 * ‖x - m‖ ^ 2 := by gcongr; linarith [pow_pos A0 4]
      _ = Fintype.card ι * (2 * A ^ 4 * ‖x - m‖ ^ 2) := by rw [sum_const, card_univ, nsmul_eq_mul]
  · rw [hess_apply, hess_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, sum_inner, inner_sum]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm x]
    congr 2
    exact sum_congr rfl fun i _ => by ring
  · have h1 : ⟪hess a ψ'' τ m x, x⟫ = (Fintype.card ι : ℝ)⁻¹ * (∑ i, ψ'' i ⟪a i, m⟫ * ⟪a i, x⟫ ^ 2 + τ * ‖x‖ ^ 2) := by
      rw [hess_apply, real_inner_smul_left, inner_add_left, sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [real_inner_smul_left]
      congr 2
      exact sum_congr rfl fun i _ => by ring
    rw [h1, ← div_eq_inv_mul, le_div_iff₀ N0]
    have := G.low x
    have := mul_nonneg G.τ0 (sq_nonneg ‖x‖)
    linarith
  · rw [hess_apply, norm_smul, norm_inv, norm_eq_abs, abs_of_pos N0, ← div_eq_inv_mul, div_le_iff₀ N0]
    have h1 : ∀ i, ‖(ψ'' i ⟪a i, m⟫ * ⟪a i, x⟫) • a i‖ ≤ A ^ 3 * ‖x‖ := fun i => by
      have h2 : |⟪a i, x⟫| ≤ A * ‖x‖ := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (G.feat i) (norm_nonneg _))
      rw [norm_smul, norm_eq_abs, abs_mul]
      calc _ ≤ A * (A * ‖x‖) * A := mul_le_mul (mul_le_mul (G.curv i _ (by simpa using A0.le)) h2 (abs_nonneg _) A0.le) (G.feat i) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    calc _ ≤ ‖∑ i, (ψ'' i ⟪a i, m⟫ * ⟪a i, x⟫) • a i‖ + ‖τ • x‖ := norm_add_le _ _
      _ ≤ ∑ _i : ι, A ^ 3 * ‖x‖ + τ * ‖x‖ := add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun i _ => h1 i)) (by
          rw [norm_smul, norm_eq_abs, abs_of_nonneg G.τ0])
      _ = (Fintype.card ι * A ^ 3 + τ) * ‖x‖ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
      _ ≤ 2 * A ^ 4 * Fintype.card ι * ‖x‖ := mul_le_mul_of_nonneg_right (by nlinarith [G.τA]) (norm_nonneg _)
      _ = _ := by ring
  · have h1 : ∀ i, (ψ' i ⟪a i, m⟫ * ⟪a i, x⟫) ^ 2 / 2 - (A / Fintype.card ι * (A * ‖x‖)) ^ 2 ≤ ⟪grad a ψ' τ i m, x⟫ ^ 2 := fun i => by
      have e : ⟪grad a ψ' τ i m, x⟫ = ψ' i ⟪a i, m⟫ * ⟪a i, x⟫ + τ / Fintype.card ι * ⟪m, x⟫ := by
        rw [grad, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h2 : |τ / Fintype.card ι * ⟪m, x⟫| ≤ A / Fintype.card ι * (A * ‖x‖) := by
        rw [abs_mul, abs_of_nonneg τ1]
        exact mul_le_mul (div_le_div_of_nonneg_right G.τA N0.le) ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right G.mA (norm_nonneg _)))
          (abs_nonneg _) (by positivity)
      have h3 : (τ / Fintype.card ι * ⟪m, x⟫) ^ 2 ≤ (A / Fintype.card ι * (A * ‖x‖)) ^ 2 := sq_le_sq' (neg_le_of_abs_le h2) (le_of_abs_le h2)
      rw [e]
      nlinarith [sq_nonneg (ψ' i ⟪a i, m⟫ * ⟪a i, x⟫ + 2 * (τ / Fintype.card ι * ⟪m, x⟫))]
    have h2 := sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul] at h2
    have h3 := G.fisher x
    have h4 : (Fintype.card ι : ℝ) * (A / Fintype.card ι * (A * ‖x‖)) ^ 2 = A ^ 4 / Fintype.card ι * ‖x‖ ^ 2 := by field_simp
    have h5 : A ^ 4 / Fintype.card ι * ‖x‖ ^ 2 ≤ Fintype.card ι * (c / 4 * ‖x‖ ^ 2) := by
      have h6 : A ^ 4 / Fintype.card ι ≤ Fintype.card ι * (c / 4) := by
        rw [div_le_iff₀ N0]
        rw [div_le_iff₀ c0] at hN
        have : (Fintype.card ι : ℝ) * c ≤ Fintype.card ι * c * Fintype.card ι := le_mul_of_one_le_right (by positivity) N1
        nlinarith
      calc _ ≤ Fintype.card ι * (c / 4) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
        _ = _ := by ring
    rw [h4] at h2
    linarith
end Glm

end RTS.BigLogitGlm
