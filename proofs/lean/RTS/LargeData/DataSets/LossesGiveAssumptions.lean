import RTS.LargeData.ReferencePath.LargeDataDefs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Losses with three derivatives give the assumptions on the data set (paper: `thm:large-data`)

`BigDefs.Data` states the assumptions of the theorem for the gradients of the losses, in integrated form. Here they follow from bounds of the first three derivatives of
the losses `L i` in the ball of radius `r` around the mode `m`. The matrix `H` is the mean `hess L m` of the Hessians at the mode. Three assumptions remain that
bounds of derivatives cannot give: the gradient of the total loss vanishes at `m`, the matrix `H` has the lower bound `l`, and the mean of the matrices
`∇L_i(m) ∇L_i(m)ᵀ` has the lower bound `ς`.

* `norm_grad`, `norm_hess`, `norm_third`, `hess_symm`: the derivatives of the gradient of one loss;
* `of_smooth`: the assumptions for a data set;
* `mode_of_min`: the gradient of the total loss vanishes at a local minimum.
-/

open Finset InnerProductSpace
open scoped RealInnerProductSpace

namespace RTS.BigData

open BigDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Riesz map of a real space, as a linear isometry. -/
noncomputable def riesz : StrongDual ℝ E ≃ₗᵢ[ℝ] E where
  toFun := (toDual ℝ E).symm
  invFun := toDual ℝ E
  left_inv x := by simp
  right_inv x := by simp
  map_add' := map_add _
  map_smul' c x := by simp
  norm_map' x := (toDual ℝ E).symm.norm_map x

section one_loss

variable {f : E → ℝ} {x : E}

theorem grad_eq (f : E → ℝ) : gradient f = riesz ∘ fderiv ℝ f := rfl

theorem riesz_inner (φ : StrongDual ℝ E) (v : E) : ⟪riesz φ, v⟫ = φ v := toDual_symm_apply

theorem norm_iter (f : E → ℝ) (x : E) (n : ℕ) : ‖iteratedFDeriv ℝ n (gradient f) x‖ = ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  rw [grad_eq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv]

/-- The gradient has the norm of the first derivative. -/
theorem norm_grad (f : E → ℝ) (x : E) : ‖gradient f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), norm_iter]

/-- The Hessian, as the derivative of the gradient, has the norm of the second derivative. -/
theorem norm_hess (f : E → ℝ) (x : E) : ‖fderiv ℝ (gradient f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iter]

/-- The derivative of the Hessian has the norm of the third derivative. -/
theorem norm_third (f : E → ℝ) (x : E) : ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ = ‖iteratedFDeriv ℝ 3 f x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iter]

theorem grad_c2 (h : ContDiffAt ℝ 3 f x) : ContDiffAt ℝ 2 (gradient f) x :=
  riesz.contDiff.contDiffAt.comp x (h.fderiv_right (by norm_num))

theorem grad_diff (h : ContDiffAt ℝ 3 f x) : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) x) x :=
  ((grad_c2 h).differentiableAt (by norm_num)).hasFDerivAt

theorem hess_diff (h : ContDiffAt ℝ 3 f x) : HasFDerivAt (fderiv ℝ (gradient f)) (fderiv ℝ (fderiv ℝ (gradient f)) x) x :=
  (((grad_c2 h).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt

/-- The Hessian is symmetric. -/
theorem hess_symm (h : ContDiffAt ℝ 3 f x) (u v : E) : ⟪fderiv ℝ (gradient f) x u, v⟫ = ⟪u, fderiv ℝ (gradient f) x v⟫ := by
  have d : DifferentiableAt ℝ (fderiv ℝ f) x := (h.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have e : ∀ w, fderiv ℝ (gradient f) x w = riesz (fderiv ℝ (fderiv ℝ f) x w) := fun w => by
    rw [grad_eq, LinearIsometryEquiv.comp_fderiv]; rfl
  rw [e, e, riesz_inner, real_inner_comm, riesz_inner]
  exact h.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num) u v

/-- Two gradients in the ball differ by at most the bound of the second derivative times the distance. -/
theorem grad_lip {m : E} {κ r : ℝ} (h : ∀ x, ‖x - m‖ ≤ r → ContDiffAt ℝ 3 f x) (b : ∀ x, ‖x - m‖ ≤ r → ‖iteratedFDeriv ℝ 2 f x‖ ≤ κ) {x y : E}
    (hx : ‖x - m‖ ≤ r) (hy : ‖y - m‖ ≤ r) : ‖gradient f x - gradient f y‖ ≤ κ * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := Metric.closedBall m r)
    (fun z hz => (grad_diff (h z (by rwa [mem_closedBall_iff_norm] at hz))).hasFDerivWithinAt)
    (fun z hz => by rw [norm_hess]; exact b z (by rwa [mem_closedBall_iff_norm] at hz)) (convex_closedBall m r)
    (by rwa [mem_closedBall_iff_norm]) (by rwa [mem_closedBall_iff_norm])

/-- The remainder of the first-order expansion of the gradient at the center of the ball. -/
theorem grad_rem {m : E} {κ r : ℝ} (r0 : 0 ≤ r) (h : ∀ x, ‖x - m‖ ≤ r → ContDiffAt ℝ 3 f x) (b : ∀ x, ‖x - m‖ ≤ r → ‖iteratedFDeriv ℝ 3 f x‖ ≤ κ) {x : E}
    (hx : ‖x - m‖ ≤ r) : ‖gradient f x - gradient f m - fderiv ℝ (gradient f) m (x - m)‖ ≤ κ * ‖x - m‖ ^ 2 := by
  have κ0 : 0 ≤ κ := (norm_nonneg _).trans (b m (by simpa using r0))
  have mem : ∀ {z}, z ∈ Metric.closedBall m ‖x - m‖ → ‖z - m‖ ≤ r := fun hz => by
    rw [mem_closedBall_iff_norm] at hz; exact hz.trans hx
  have m0 : m ∈ Metric.closedBall m ‖x - m‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have a : ∀ z ∈ Metric.closedBall m ‖x - m‖, ‖fderiv ℝ (gradient f) z - fderiv ℝ (gradient f) m‖ ≤ κ * ‖x - m‖ := fun z hz => by
    refine (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := Metric.closedBall m ‖x - m‖)
      (fun w hw => (hess_diff (h w (mem hw))).hasFDerivWithinAt) (fun w hw => by rw [norm_third]; exact b w (mem hw)) (convex_closedBall m _) m0 hz).trans ?_
    rw [mem_closedBall_iff_norm] at hz
    gcongr
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (s := Metric.closedBall m ‖x - m‖)
    (fun w hw => (grad_diff (h w (mem hw))).hasFDerivWithinAt) a (convex_closedBall m _) m0 (y := x) (by rw [mem_closedBall_iff_norm])
  calc _ ≤ _ := this
    _ = _ := by ring

end one_loss

variable {ι : Type*} [Fintype ι]

/-- The mean of the Hessians of the losses at the point `m`. -/
noncomputable def hess (L : ι → E → ℝ) (m : E) : E →L[ℝ] E := (Fintype.card ι : ℝ)⁻¹ • ∑ i, fderiv ℝ (gradient (L i)) m

theorem hess_apply (L : ι → E → ℝ) (m v : E) : hess L m v = (Fintype.card ι : ℝ)⁻¹ • ∑ i, fderiv ℝ (gradient (L i)) m v := by
  rw [hess, smul_apply, _root_.sum_apply]

/-- **The assumptions on the data set for smooth losses.** The losses have a continuous gradient everywhere. In the ball of radius `r` around `m` they have three
continuous derivatives, and the norms of these are at most `κ`. The loss need not be convex. -/
theorem of_smooth {L : ι → E → ℝ} {m : E} {κ l ς r : ℝ} (κ1 : 1 ≤ κ) (l0 : 0 < l) (ς0 : 0 < ς) (r0 : 0 < r) (c1 : ∀ i, ContDiff ℝ 1 (L i))
    (c3 : ∀ i x, ‖x - m‖ ≤ r → ContDiffAt ℝ 3 (L i) x) (bd : ∀ i x, ‖x - m‖ ≤ r → ∀ k ∈ Icc 1 3, ‖iteratedFDeriv ℝ k (L i) x‖ ≤ κ)
    (mode : ∑ i, gradient (L i) m = 0) (low : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪hess L m x, x⟫)
    (fisher : ∀ x, Fintype.card ι * (ς * ‖x‖ ^ 2) ≤ ∑ i, ⟪gradient (L i) m, x⟫ ^ 2) :
    Data (fun i => gradient (L i)) m (hess L m) κ l ς r := by
  have mm : ‖m - m‖ ≤ r := by simpa using r0.le
  have N0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  exact
    { κ1, l0, ς0, r0, mode, low, fisher
      cg := fun i => riesz.continuous.comp ((c1 i).continuous_fderiv (by norm_num))
      size := fun i => (norm_grad _ _).trans_le (bd i m mm 1 (by simp))
      lip := fun i x y hx hy => grad_lip (c3 i) (fun z hz => bd i z hz 2 (by simp)) hx hy
      lin := fun x hx => by
        rcases isEmpty_or_nonempty ι with e | e
        · simp
        have n0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        have e : ∑ i, gradient (L i) x - (Fintype.card ι : ℝ) • hess L m (x - m) =
            ∑ i, (gradient (L i) x - gradient (L i) m - fderiv ℝ (gradient (L i)) m (x - m)) := by
          rw [hess_apply, smul_smul, mul_inv_cancel₀ n0, one_smul, sum_sub_distrib, sum_sub_distrib, mode, sub_zero]
        rw [e]
        refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => grad_rem r0.le (c3 i) (fun z hz => bd i z hz 3 (by simp)) hx).trans (le_of_eq ?_))
        rw [sum_const, card_univ, nsmul_eq_mul]
      symm := fun x y => by
        rw [hess_apply, hess_apply, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
        congr 1
        exact sum_congr rfl fun i _ => hess_symm (c3 i m mm) x y
      top := fun x => by
        have a : ‖∑ i, fderiv ℝ (gradient (L i)) m x‖ ≤ Fintype.card ι * (κ * ‖x‖) := by
          refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => (fderiv ℝ (gradient (L i)) m).le_of_opNorm_le ((norm_hess _ _).trans_le (bd i m mm 2 (by simp))) x).trans
            (le_of_eq ?_))
          rw [sum_const, card_univ, nsmul_eq_mul]
        rw [hess_apply, norm_smul, norm_inv, Real.norm_of_nonneg N0]
        rcases N0.eq_or_lt with n | n
        · rw [← n]; simp; positivity
        · rw [inv_mul_le_iff₀ n]; exact a }

/-- At a local minimum of the total loss the sum of the gradients is zero. -/
theorem mode_of_min {L : ι → E → ℝ} {m : E} (c1 : ∀ i, ContDiff ℝ 1 (L i)) (h : IsLocalMin (fun x => ∑ i, L i x) m) : ∑ i, gradient (L i) m = 0 := by
  have a := h.fderiv_eq_zero
  rw [fderiv_fun_sum fun i _ => ((c1 i).differentiable (by norm_num)).differentiableAt] at a
  simp only [grad_eq, Function.comp_apply, ← map_sum, a, map_zero]

end RTS.BigData
