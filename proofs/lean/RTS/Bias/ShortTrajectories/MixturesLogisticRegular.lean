import RTS.Bias.ShortTrajectories.RegularTargetExamples

/-!
# Mixtures of Gaussians and logistic regression are regular targets (paper: `def:tame`)

`Pert g` says that the derivatives of `g` of the orders one to three are bounded.
Affine functions have this property, and it passes to sums and to the composition with a function of one variable whose derivatives are bounded (`Pert.comp`).
With `log (eᶠ + eᵍ) = g + log (1 + e^(f - g))` this gives the logarithm of a sum of exponentials (`lse`).

* `mixture`: a mixture of Gaussians with a common covariance matrix.
* `logistic`: a Gaussian prior with the likelihood of logistic regression.
-/

open MeasureTheory Measure Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff

namespace RTS.GapMix

open Sampler ShadowThm BiasKernel BiasTame GapClass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The derivatives of the orders one to three are bounded. -/
structure Pert (g : E → ℝ) : Prop where
  smooth : ContDiff ℝ 6 g
  bd : ∃ G₁ G₂ G₃ : ℝ, 0 ≤ G₁ ∧ 0 ≤ G₂ ∧ 0 ≤ G₃ ∧ (∀ x, ‖gradient g x‖ ≤ G₁) ∧ (∀ x, ‖Hess g x‖ ≤ G₂) ∧ ∀ x y, ‖Hess g y - Hess g x‖ ≤ G₃ * ‖y - x‖

theorem Pert.affine (a : E) (b : ℝ) : Pert fun x : E => ⟪a, x⟫ + b := by
  have eg : gradient (fun x : E => ⟪a, x⟫ + b) = fun _ => a := by
    funext x
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    exact ((innerSL ℝ a).hasFDerivAt (x := x)).add_const b
  have eH : ∀ x, Hess (fun x : E => ⟪a, x⟫ + b) x = 0 := fun x => by
    unfold Hess; rw [eg]; exact (hasFDerivAt_const a x).fderiv
  refine ⟨(innerSL ℝ a).contDiff.add contDiff_const, ‖a‖, 0, 0, norm_nonneg _, le_rfl, le_rfl, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · rw [eg]
  · rw [eH, norm_zero]
  · rw [eH, eH, sub_self, norm_zero, zero_mul]

theorem Pert.add {f g : E → ℝ} (hf : Pert f) (hg : Pert g) : Pert fun x => f x + g x := by
  obtain ⟨cf, F₁, F₂, F₃, f1, f2, f3, k1, k2, k3⟩ := hf
  obtain ⟨cg, G₁, G₂, G₃, g1, g2, g3, h1, h2, h3⟩ := hg
  have eg : gradient (fun x => f x + g x) = fun x => gradient f x + gradient g x := by
    funext x
    unfold gradient
    rw [fderiv_fun_add (cf.differentiable (by norm_num) x) (cg.differentiable (by norm_num) x), map_add]
  have eH : ∀ x, Hess (fun x => f x + g x) x = Hess f x + Hess g x := fun x => by
    unfold Hess; rw [eg, fderiv_fun_add (grad_diff cf x) (grad_diff cg x)]
  refine ⟨cf.add cg, F₁ + G₁, F₂ + G₂, F₃ + G₃, by positivity, by positivity, by positivity, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · rw [eg]; exact (norm_add_le _ _).trans (add_le_add (k1 x) (h1 x))
  · rw [eH]; exact (norm_add_le _ _).trans (add_le_add (k2 x) (h2 x))
  · rw [eH, eH, add_sub_add_comm, add_mul]; exact (norm_add_le _ _).trans (add_le_add (k3 x y) (h3 x y))

/-- The composition with a function of one variable whose derivatives of the orders one to three are bounded. -/
theorem Pert.comp {g : E → ℝ} (h : Pert g) {φ φ1 φ2 : ℝ → ℝ} {B : ℝ} (cφ : ContDiff ℝ 6 φ) (d1 : ∀ t, HasDerivAt φ (φ1 t) t)
    (d2 : ∀ t, HasDerivAt φ1 (φ2 t) t) (b1 : ∀ t, |φ1 t| ≤ B) (b2 : ∀ t, |φ2 t| ≤ B) (b3 : ∀ s t, |φ2 s - φ2 t| ≤ B * |s - t|) :
    Pert fun x => φ (g x) := by
  obtain ⟨cg, G₁, G₂, G₃, g1, g2, g3, h1, h2, h3⟩ := h
  have B0 : 0 ≤ B := (abs_nonneg _).trans (b1 0)
  have dg : ∀ x, HasFDerivAt g (fderiv ℝ g x) x := fun x => (cg.differentiable (by norm_num) x).hasFDerivAt
  have dG : ∀ x, HasFDerivAt (gradient g) (Hess g x) x := fun x => (grad_diff cg x).hasFDerivAt
  have nF : ∀ x, ‖fderiv ℝ g x‖ = ‖gradient g x‖ := fun x => by unfold gradient; exact (LinearIsometryEquiv.norm_map _ _).symm
  have nD : ∀ x y, ‖fderiv ℝ g y - fderiv ℝ g x‖ = ‖gradient g y - gradient g x‖ := fun x y => by
    unfold gradient; rw [← map_sub]; exact (LinearIsometryEquiv.norm_map _ _).symm
  have l1 : ∀ x y, |g y - g x| ≤ G₁ * ‖y - x‖ := fun x y => by
    have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (fun z _ => (dg z).hasFDerivWithinAt) (fun z _ => (nF z).trans_le (h1 z))
      convex_univ (mem_univ x) (mem_univ y)
    simpa only [Real.norm_eq_abs] using this
  have l2 : ∀ x y, ‖gradient g y - gradient g x‖ ≤ G₂ * ‖y - x‖ := fun x y =>
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (fun z _ => (dG z).hasFDerivWithinAt) (fun z _ => h2 z) convex_univ (mem_univ x) (mem_univ y)
  have l3 : ∀ x y, |φ1 (g y) - φ1 (g x)| ≤ B * (G₁ * ‖y - x‖) := fun x y => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (fun z _ => (d2 z).hasDerivWithinAt) (fun z _ => b2 z) convex_univ (mem_univ (g x)) (mem_univ (g y))
    simp only [Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (l1 x y) B0)
  have eg : gradient (fun x => φ (g x)) = fun x => φ1 (g x) • gradient g x := by
    funext x
    have : fderiv ℝ (fun x => φ (g x)) x = φ1 (g x) • fderiv ℝ g x := ((d1 (g x)).comp_hasFDerivAt x (dg x)).fderiv
    unfold gradient
    rw [this, map_smul]
  have ap : ∀ x z, Hess (fun x => φ (g x)) x z = φ1 (g x) • Hess g x z + (φ2 (g x) * fderiv ℝ g x z) • gradient g x := fun x z => by
    have : HasFDerivAt (fun x => φ1 (g x) • gradient g x) (φ1 (g x) • Hess g x + (φ2 (g x) • fderiv ℝ g x).smulRight (gradient g x)) x :=
      ((d2 (g x)).comp_hasFDerivAt x (dg x)).smul (dG x)
    have e : Hess (fun x => φ (g x)) x = φ1 (g x) • Hess g x + (φ2 (g x) • fderiv ℝ g x).smulRight (gradient g x) := by
      change fderiv ℝ (gradient fun x => φ (g x)) x = _
      rw [eg]; exact this.fderiv
    rw [e]; rfl
  have sm : ∀ (c : ℝ) (v : E) (a b : ℝ), |c| ≤ a → ‖v‖ ≤ b → ‖c • v‖ ≤ a * b := fun c v a b hc hv => by
    rw [norm_smul]; exact mul_le_mul hc hv (norm_nonneg _) ((abs_nonneg _).trans hc)
  have ml : ∀ c d a b : ℝ, |c| ≤ a → |d| ≤ b → |c * d| ≤ a * b := fun c d a b hc hd => by
    rw [abs_mul]; exact mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc)
  have Fz : ∀ x z, |fderiv ℝ g x z| ≤ G₁ * ‖z‖ := fun x z => ((fderiv ℝ g x).le_opNorm z).trans (by gcongr; exact (nF x).trans_le (h1 x))
  have Fd : ∀ x y z, |fderiv ℝ g y z - fderiv ℝ g x z| ≤ G₂ * ‖y - x‖ * ‖z‖ := fun x y z =>
    ((fderiv ℝ g y - fderiv ℝ g x).le_opNorm z).trans (by gcongr; exact (nD x y).trans_le (l2 x y))
  have Hz : ∀ x z, ‖Hess g x z‖ ≤ G₂ * ‖z‖ := fun x z => ((Hess g x).le_opNorm z).trans (by gcongr; exact h2 x)
  have Hd : ∀ x y z, ‖Hess g y z - Hess g x z‖ ≤ G₃ * ‖y - x‖ * ‖z‖ := fun x y z => ((Hess g y - Hess g x).le_opNorm z).trans (by gcongr; exact h3 x y)
  refine ⟨cφ.comp cg, B * G₁, B * (G₂ + G₁ ^ 2), B * (3 * G₁ * G₂ + G₃ + G₁ ^ 3), by positivity, by positivity, by positivity,
    fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · rw [eg]; exact sm _ _ _ _ (b1 _) (h1 x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    rw [ap]
    have := (norm_add_le _ _).trans (add_le_add (sm _ _ _ _ (b1 (g x)) (Hz x z)) (sm _ _ _ _ (ml _ _ _ _ (b2 (g x)) (Fz x z)) (h1 x)))
    exact this.trans (le_of_eq (by ring))
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    have e : (Hess (fun x => φ (g x)) y - Hess (fun x => φ (g x)) x) z =
        (φ1 (g y) - φ1 (g x)) • Hess g y z + φ1 (g x) • (Hess g y z - Hess g x z) + ((φ2 (g y) - φ2 (g x)) * fderiv ℝ g y z) • gradient g y +
          (φ2 (g x) * (fderiv ℝ g y z - fderiv ℝ g x z)) • gradient g y + (φ2 (g x) * fderiv ℝ g x z) • (gradient g y - gradient g x) := by
      change Hess (fun x => φ (g x)) y z - Hess (fun x => φ (g x)) x z = _
      rw [ap, ap]; module
    rw [e]
    have t1 := sm _ _ _ _ (l3 x y) (Hz y z)
    have t2 := sm _ _ _ _ (b1 (g x)) (Hd x y z)
    have t3 := sm _ _ _ _ (ml _ _ _ _ ((b3 (g y) (g x)).trans (mul_le_mul_of_nonneg_left (l1 x y) B0)) (Fz y z)) (h1 y)
    have t4 := sm _ _ _ _ (ml _ _ _ _ (b2 (g x)) (Fd x y z)) (h1 y)
    have t5 := sm _ _ _ _ (ml _ _ _ _ (b2 (g x)) (Fz x z)) (l2 x y)
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)) t5)).trans (le_of_eq (by ring))

theorem Pert.neg {g : E → ℝ} (h : Pert g) : Pert fun x => -g x :=
  h.comp (φ := fun t => -t) (φ1 := fun _ => -1) (φ2 := fun _ => 0) (B := 1) contDiff_neg (fun t => hasDerivAt_neg t) (fun t => hasDerivAt_const t (-1))
    (fun _ => by norm_num) (fun _ => by norm_num) (fun s t => by simp)

theorem Pert.sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i, Pert (f i)) : Pert fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pert.affine (0 : E) 0
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

/-- The function `log (1 + e^g)`. -/
theorem Pert.softplus {g : E → ℝ} (h : Pert g) : Pert fun x => log (1 + exp (g x)) := by
  have p : ∀ t : ℝ, 0 < 1 + exp t := fun t => by positivity
  refine h.comp (φ := fun t => log (1 + exp t)) (φ1 := fun t => exp t / (1 + exp t)) (φ2 := fun t => exp t / (1 + exp t) ^ 2) (B := 1)
    ((contDiff_const.add contDiff_exp).log fun t => (p t).ne') (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun s t => ?_)
  · exact ((hasDerivAt_exp t).const_add 1).log (p t).ne'
  · refine ((hasDerivAt_exp t).div ((hasDerivAt_exp t).const_add 1) (p t).ne').congr_deriv ?_
    congr 1; ring
  · have := p t
    rw [abs_of_nonneg (by positivity), div_le_one (p t)]; linarith
  · have := p t; have e := exp_pos t
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; nlinarith
  · have d : ∀ t : ℝ, HasDerivAt (fun t => exp t / (1 + exp t) ^ 2) (exp t * (1 - exp t) / (1 + exp t) ^ 3) t := fun t => by
      have q := (p t).ne'
      refine ((hasDerivAt_exp t).div (((hasDerivAt_exp t).const_add 1).pow 2) (pow_ne_zero 2 q)).congr_deriv ?_
      simp only [Pi.pow_apply]
      field_simp; ring
    have b : ∀ t : ℝ, ‖exp t * (1 - exp t) / (1 + exp t) ^ 3‖ ≤ 1 := fun t => by
      have e := exp_pos t
      have q := p t
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < (1 + exp t) ^ 3 by positivity), div_le_one (by positivity), abs_le]
      constructor <;> nlinarith [mul_pos e e, mul_pos (mul_pos e e) e]
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (fun x _ => (d x).hasDerivWithinAt) (fun x _ => b x) convex_univ (mem_univ t) (mem_univ s)
    simpa only [Real.norm_eq_abs] using this

/-- **The logarithm of a sum of exponentials.** -/
theorem lse {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → E → ℝ} (hf : ∀ i, Pert (f i)) : Pert fun x => log (∑ i ∈ s, exp (f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i
  | cons i s hi hs ih =>
    have e : (fun x => log (∑ j ∈ Finset.cons i s hi, exp (f j x))) = fun x => f i x + log (1 + exp (log (∑ j ∈ s, exp (f j x)) + -f i x)) := by
      funext x
      have p : 0 < ∑ j ∈ s, exp (f j x) := Finset.sum_pos (fun _ _ => exp_pos _) hs
      rw [Finset.sum_cons, exp_add, exp_log p]
      generalize ∑ j ∈ s, exp (f j x) = T at p
      have k : exp (f i x) + T = exp (f i x) * (1 + T * exp (-f i x)) := by
        rw [mul_add, mul_one, mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      rw [k, log_mul (exp_pos _).ne' (by positivity), log_exp]
    rw [e]
    exact (hf i).add (ih.add (hf i).neg).softplus

variable [MeasurableSpace E] [BorelSpace E]

/-- **Mixtures of Gaussians with a common covariance matrix** (precision matrix `A`) are regular targets. -/
theorem mixture {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (μ : ι → E) :
    ∃ C m b M Γ γ : ℝ, Tame (fun x => -log (∑ i, w i * exp (-(⟪x - μ i, A (x - μ i)⟫ / 2))) + C) m b M Γ γ := by
  obtain ⟨cg, G₁, G₂, G₃, -, -, g3, h1, h2, h3⟩ :=
    (lse Finset.univ_nonempty (f := fun i x => ⟪A (μ i), x⟫ + (log (w i) - ⟪μ i, A (μ i)⟫ / 2)) fun i => Pert.affine _ _).neg
  obtain ⟨C, m, b, M, Γ, γ, h⟩ := quad_perturb sA l0 hA cg h1 h2 g3 h3
  refine ⟨C, m, b, M, Γ, γ, ?_⟩
  convert h using 1
  funext x
  have e : ∀ i, w i * exp (-(⟪x - μ i, A (x - μ i)⟫ / 2)) = exp (-(⟪x, A x⟫ / 2)) * exp (⟪A (μ i), x⟫ + (log (w i) - ⟪μ i, A (μ i)⟫ / 2)) := fun i => by
    have e1 : ⟪x - μ i, A (x - μ i)⟫ = ⟪x, A x⟫ - 2 * ⟪A (μ i), x⟫ + ⟪μ i, A (μ i)⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← sA (μ i) x, real_inner_comm (A (μ i)) x]; ring
    rw [← exp_add, e1]
    nth_rewrite 1 [← exp_log (hw i)]
    rw [← exp_add]; congr 1; ring
  simp only [e]
  rw [← Finset.mul_sum, log_mul (exp_pos _).ne' (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty).ne', log_exp]
  ring

/-- **The posterior density of logistic regression with a Gaussian prior** is a regular target. The vector `a i` is the predictor of observation `i` times its sign. -/
theorem logistic {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {ι : Type*} [Fintype ι] (a : ι → E) :
    ∃ C m b M Γ γ : ℝ, Tame (fun x => ⟪x, A x⟫ / 2 + ∑ i, log (1 + exp (⟪a i, x⟫ + 0)) + C) m b M Γ γ := by
  obtain ⟨cg, G₁, G₂, G₃, -, -, g3, h1, h2, h3⟩ := Pert.sum Finset.univ (f := fun i x => log (1 + exp (⟪a i, x⟫ + 0))) fun i => (Pert.affine (a i) 0).softplus
  exact quad_perturb sA l0 hA cg h1 h2 g3 h3

end RTS.GapMix
