import RTS.Models.Posteriors.FunnelLaw
import RTS.Paper.RayTracer.WeakNoise

/-!
# A hierarchical model with an unknown scale is not regular (paper: Online Supplement, the examples after `thm:s-weak`)

The logarithm `x₁` of the scale has the prior `N(0, w)`, and given `x₁` the effects `x₂ ∈ E` have the prior `N(0, exp(2 x₁) I)`. In the printed case
`E = ℝ`. The potential `MdlHierFunnelLaw.pot` is `½ e^{-2x₁} |x₂|² + J x₁ + x₁²/(2w)`, where `J` is the dimension of `x₂`. Its second derivative in `x₂`
is `e^{-2x₁}`, which is unbounded.

* `hessian_unbounded`: the Hessian of `pot + g` is unbounded for every function `g` with two derivatives and a bounded Hessian.
* `not_regular`: so `pot + g` is not `Regular`, the class of targets of the weak-noise theorem. The function `g` can be the negative logarithm of a
  likelihood, or zero.
* `not_regular_normal`: the printed case `x₂ ∈ ℝ` with `n ≥ 0` observations `y_i ~ N(x₂, s²)`, written out in coordinates.
-/

open Real Module WithLp
open scoped RealInnerProductSpace

namespace RTS.FunnelNotRegular

open MdlHierFunnelLaw Paper.RayTracer

section line

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {F : V → ℝ}

/-- The derivative along a line. -/
theorem hasDerivAt_line (hF : ContDiff ℝ 2 F) (a v : V) (t : ℝ) : HasDerivAt (fun t : ℝ => F (a + t • v)) ⟪gradient F (a + t • v), v⟫ t := by
  have h1 : HasDerivAt (fun t : ℝ => a + t • v) v t := by simpa using! ((hasDerivAt_id t).smul_const v).const_add a
  exact ((hF.differentiable (by norm_num) (a + t • v)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t h1)

/-- A bound `M` of the Hessian bounds the change of the derivative along a unit vector over the distance one. -/
theorem slope_change (hF : ContDiff ℝ 2 F) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ (gradient F) x‖ ≤ M) (a : V) {v : V} (hv : ‖v‖ = 1) :
    |⟪gradient F (a + (1 : ℝ) • v), v⟫ - ⟪gradient F (a + (0 : ℝ) • v), v⟫| ≤ M := by
  have d : Differentiable ℝ (gradient F) :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.differentiable.comp
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x _ => d x) (fun x _ => hM x) (Set.mem_univ (a + (0 : ℝ) • v))
    (Set.mem_univ (a + (1 : ℝ) • v))
  rw [← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hv, mul_one]
  simpa [hv] using h

end line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Along a line in the direction `(e, 0)` the funnel is a parabola with the second derivative `|e|² e^{-2τ}`. -/
theorem pot_line (w τ t : ℝ) (e : E) : pot w (toLp 2 (t • e, τ)) = ‖e‖ ^ 2 * exp (-2 * τ) / 2 * t ^ 2 + pot w (toLp 2 ((0 : E), τ)) := by
  change ‖t • e‖ ^ 2 * exp (-2 * τ) / 2 + finrank ℝ E * τ + τ ^ 2 / (2 * w) =
    _ + (‖(0 : E)‖ ^ 2 * exp (-2 * τ) / 2 + finrank ℝ E * τ + τ ^ 2 / (2 * w))
  rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, norm_zero]; ring

theorem contDiff_pot (w : ℝ) : ContDiff ℝ 2 (pot w : WithLp 2 (E × ℝ) → ℝ) := by
  have h1 : ContDiff ℝ 2 fun x : WithLp 2 (E × ℝ) => x.fst := (fstL 2 ℝ E ℝ).contDiff
  have h2 : ContDiff ℝ 2 fun x : WithLp 2 (E × ℝ) => x.snd := (sndL 2 ℝ E ℝ).contDiff
  have h3 : ContDiff ℝ 2 fun x : WithLp 2 (E × ℝ) => ‖x.fst‖ ^ 2 := h1.norm_sq ℝ
  unfold pot
  fun_prop

variable [FiniteDimensional ℝ E]

/-- **The Hessian is unbounded** for the funnel plus any function `g` whose Hessian is bounded. -/
theorem hessian_unbounded [Nontrivial E] (w : ℝ) {g : WithLp 2 (E × ℝ) → ℝ} (hg : ContDiff ℝ 2 g) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ (gradient g) x‖ ≤ M) :
    ¬ ∃ M' : ℝ, ∀ x, ‖fderiv ℝ (gradient fun x => pot w x + g x) x‖ ≤ M' := by
  rintro ⟨M', hM'⟩
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have cf : ContDiff ℝ 2 fun x : WithLp 2 (E × ℝ) => pot w x + g x := (contDiff_pot w).add hg
  -- at the scale `exp τ` the second derivative in the direction `e` is `exp (-2 τ)`
  have key : ∀ τ : ℝ, exp (-2 * τ) ≤ M' + M := fun τ => by
    obtain ⟨a, ha⟩ : ∃ a : WithLp 2 (E × ℝ), a = toLp 2 ((0 : E), τ) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : WithLp 2 (E × ℝ), v = toLp 2 (e, (0 : ℝ)) := ⟨_, rfl⟩
    have nv : ‖v‖ = 1 := by rw [hv]; simp [he]
    have av : ∀ t : ℝ, a + t • v = toLp 2 (t • e, τ) := fun t => by
      rw [ha, hv, ← toLp_smul, ← toLp_add]; simp
    have d1 := hasDerivAt_line cf a v
    have d2 := hasDerivAt_line hg a v
    have d3 : ∀ t : ℝ, ⟪gradient (fun x => pot w x + g x) (a + t • v), v⟫ = exp (-2 * τ) * t + ⟪gradient g (a + t • v), v⟫ := fun t => by
      refine (d1 t).unique ?_
      have h : HasDerivAt (fun t : ℝ => exp (-2 * τ) / 2 * t ^ 2 + pot w (toLp 2 ((0 : E), τ))) (exp (-2 * τ) * t) t := by
        refine (((hasDerivAt_pow 2 t).const_mul _).add_const _).congr_deriv ?_
        norm_num; ring
      refine (h.add (d2 t)).congr_of_eventuallyEq (.of_forall fun t => ?_)
      change pot w (a + t • v) + g (a + t • v) = _
      rw [av, pot_line, he, one_pow, one_mul, ← av]; rfl
    have h1 := (le_abs_self _).trans (slope_change cf hM' a nv)
    have h2 := (neg_abs_le _).trans' (neg_le_neg (slope_change hg hM a nv))
    rw [d3, d3] at h1
    linarith
  have h1 := key (-(M' + M) / 2)
  have h2 := add_one_le_exp (-2 * (-(M' + M) / 2))
  linarith

/-- **The model is not regular**, with any likelihood whose negative logarithm `g` has a bounded Hessian, and also without observations. -/
theorem not_regular [Nontrivial E] (w : ℝ) {g : WithLp 2 (E × ℝ) → ℝ} (hg : ContDiff ℝ 2 g) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ (gradient g) x‖ ≤ M) : ¬ Regular fun x : WithLp 2 (E × ℝ) => pot w x + g x :=
  fun h => hessian_unbounded w hg hM h.hessian

/-- **The printed model is not regular.** The coordinates are `x₁ = x.snd` and `x₂ = x.fst`, the prior is `x₁ ~ N(0, w)` and `x₂ | x₁ ~ N(0, e^{2x₁})`, and
there are `n` observations `y_i ~ N(x₂, s²)`. The case `n = 0` is the prior alone. -/
theorem not_regular_normal (w s : ℝ) {n : ℕ} (y : Fin n → ℝ) :
    ¬ Regular fun x : WithLp 2 (ℝ × ℝ) =>
      1 / 2 * exp (-2 * x.snd) * x.fst ^ 2 + x.snd + x.snd ^ 2 / (2 * w) + ∑ i, (y i - x.fst) ^ 2 / (2 * s ^ 2) := by
  obtain ⟨v, hv⟩ : ∃ v : WithLp 2 (ℝ × ℝ), v = toLp 2 ((1 : ℝ), (0 : ℝ)) := ⟨_, rfl⟩
  have iv : ∀ x : WithLp 2 (ℝ × ℝ), x.fst = ⟪v, x⟫ := fun x => by rw [hv, prod_inner_apply]; simp
  -- the likelihood term is a parabola in `x₂`
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = n / s ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = -∑ i, y i / s ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ i, y i ^ 2 / (2 * s ^ 2) := ⟨_, rfl⟩
  have para : ∀ q : ℝ, ∑ i, (y i - q) ^ 2 / (2 * s ^ 2) = A / 2 * q ^ 2 + B * q + C := fun q => by
    have h : ∀ i, (y i - q) ^ 2 / (2 * s ^ 2) = q ^ 2 / s ^ 2 / 2 - y i / s ^ 2 * q + y i ^ 2 / (2 * s ^ 2) := fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hA, hB, hC]; ring
  obtain ⟨g, hg⟩ : ∃ g : WithLp 2 (ℝ × ℝ) → ℝ, g = fun x => A / 2 * ⟪v, x⟫ ^ 2 + B * ⟪v, x⟫ + C := ⟨_, rfl⟩
  have cg : ContDiff ℝ 2 g := by
    have h : ContDiff ℝ 2 fun x : WithLp 2 (ℝ × ℝ) => ⟪v, x⟫ := (innerSL ℝ v).contDiff
    rw [hg]; fun_prop
  have dg : gradient g = fun x => (A • (innerSL ℝ v).smulRight v) x + B • v := by
    funext x
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
    have h : HasFDerivAt (fun x : WithLp 2 (ℝ × ℝ) => ⟪v, x⟫) (innerSL ℝ v) x := (innerSL ℝ v).hasFDerivAt
    rw [hg]
    refine ((((h.pow 2).const_mul (A / 2)).add (h.const_mul B)).add_const C).congr_fderiv ?_
    ext z
    simp only [map_add, _root_.add_apply, _root_.smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, map_smul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      nsmul_eq_mul]
    ring
  have bg : ∀ x, ‖fderiv ℝ (gradient g) x‖ ≤ ‖A • (innerSL ℝ v).smulRight v‖ := fun x => by
    rw [dg, fderiv_add_const, ContinuousLinearMap.fderiv]
  have H := not_regular w cg bg
  have e : (fun x : WithLp 2 (ℝ × ℝ) => 1 / 2 * exp (-2 * x.snd) * x.fst ^ 2 + x.snd + x.snd ^ 2 / (2 * w) +
      ∑ i, (y i - x.fst) ^ 2 / (2 * s ^ 2)) = fun x => pot w x + g x := by
    funext x
    rw [para, hg]
    simp only [pot, norm_eq_abs, sq_abs, finrank_self, Nat.cast_one, ← iv]; ring
  rwa [e]

end RTS.FunnelNotRegular
