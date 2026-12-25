import RTS.Bias.Overdamped.ShortCleanBiasSmooth
import RTS.Bias.ShortTrajectories.MixturesLogisticRegular
import RTS.Directional.MiniBatchBias.LogisticRegressionBias

/-!
# Examples of smooth confined targets (paper: `prop:langevin-poisson`, `thm:clean-general`(iv))

* `PB g`: `g` is smooth and its derivatives of every order from one on are bounded. The class contains the affine functions, and it is closed under sums, under
  `log (1 + e^g)` and under the logarithm of a sum of exponentials.
* `quad_pb`: a positive definite quadratic form plus such a function is, up to a constant, the potential of a smooth confined target.
* `gaussian`, `logistic`, `mixture`: Gaussians, the posterior density of logistic regression with a Gaussian prior, and mixtures of Gaussians with a common
  covariance matrix.
* `logistic_solved`, `mixture_solved`: on these targets the equations for `ψ_f` and `a₀` have solutions.
-/

open MeasureTheory Measure Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff Nat

namespace RTS.OverExamples

open Sampler BiasKernel BiasTame GapClass OverTarget OverClean GapGrow GapExp GapSecond ShadowWord
open ShadowThm (scr Hess)
open CutSharp (BD)
open LogisticBias (bd_sigmoid bd_fderiv)

section class_

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth functions whose derivatives of every order from one on are bounded. -/
def PB (g : E → ℝ) : Prop := ContDiff ℝ ∞ g ∧ BD (fderiv ℝ g)

theorem PB.order {g : E → ℝ} (h : PB g) (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨C, hC⟩ := h.2.2 k
  exact ⟨C, fun x => by rw [← norm_iteratedFDeriv_fderiv]; exact hC x⟩

theorem PB.diff {g : E → ℝ} (h : PB g) : Differentiable ℝ g := h.1.differentiable (by simp)

theorem PB.affine (a : E) (b : ℝ) : PB fun x : E => ⟪a, x⟫ + b := by
  have d : fderiv ℝ (fun x : E => ⟪a, x⟫ + b) = fun _ => innerSL ℝ a := by
    funext x
    exact ((innerSL ℝ a).hasFDerivAt.add_const b).fderiv
  exact ⟨(innerSL ℝ a).contDiff.add contDiff_const, by rw [d]; exact BD.const _⟩

theorem PB.add {f g : E → ℝ} (hf : PB f) (hg : PB g) : PB fun x => f x + g x := by
  have d : fderiv ℝ (fun x => f x + g x) = fun x => fderiv ℝ f x + fderiv ℝ g x := by
    funext x; exact ((hf.diff x).hasFDerivAt.add (hg.diff x).hasFDerivAt).fderiv
  exact ⟨hf.1.add hg.1, by rw [d]; exact hf.2.add hg.2⟩

theorem PB.neg {f : E → ℝ} (hf : PB f) : PB fun x => -f x := by
  have d : fderiv ℝ (fun x => -f x) = fun x => (-1 : ℝ) • fderiv ℝ f x := by
    funext x; rw [neg_one_smul]; exact (hf.diff x).hasFDerivAt.neg.fderiv
  exact ⟨hf.1.neg, by rw [d]; exact hf.2.smul _⟩

theorem PB.sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i, PB (f i)) : PB fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PB.affine (0 : E) 0
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

/-- The composition with a function of one variable that is bounded together with all its derivatives. -/
theorem PB.comp {r : ℝ → ℝ} (hr : BD r) {g : E → ℝ} (h : PB g) : BD fun x => r (g x) := by
  refine ⟨hr.1.comp h.1, fun n => ?_⟩
  choose C hC using hr.2
  choose! D hD using h.order
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ i ∈ Finset.range (n + 1), |C i| := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 + ∑ i ∈ Finset.range (n + 1), |D i| := ⟨_, rfl⟩
  have d1 : 1 ≤ d := by rw [hd]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have le : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  refine ⟨n ! * c * d ^ n, fun x => ?_⟩
  refine norm_iteratedFDeriv_comp_le (hr.1.of_le le) (h.1.of_le le) le_rfl x (fun i hi => ?_) (fun i h1 hi => ?_)
  · refine (hC i _).trans ((le_abs_self _).trans ?_)
    rw [hc]; exact Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
  · refine (hD i h1 x).trans ((le_abs_self _).trans ?_)
    have a : |D i| ≤ d := by
      have := Finset.single_le_sum (f := fun i => |D i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : i < n + 1))
      rw [hd]; linarith
    exact a.trans (le_self_pow₀ d1 (by omega))

/-- The function `log (1 + e^g)`. -/
theorem PB.softplus {g : E → ℝ} (h : PB g) : PB fun x => log (1 + exp (g x)) := by
  have p : ∀ t : ℝ, 0 < 1 + exp t := fun t => by positivity
  have d : fderiv ℝ (fun x => log (1 + exp (g x))) = fun x => ContinuousLinearMap.lsmul ℝ ℝ (sigmoid (g x)) (fderiv ℝ g x) := by
    funext x
    have q : HasDerivAt (fun t => log (1 + exp t)) (sigmoid (g x)) (g x) := by
      refine (((hasDerivAt_exp (g x)).const_add 1).log (p _).ne').congr_deriv ?_
      have := exp_pos (g x)
      rw [sigmoid_def, exp_neg]; field_simp; ring
    exact (q.comp_hasFDerivAt x (h.diff x).hasFDerivAt).fderiv
  exact ⟨(contDiff_const.add h.1.exp).log fun x => (p _).ne', by rw [d]; exact (PB.comp bd_sigmoid h).bil h.2 _⟩

/-- **The logarithm of a sum of exponentials.** -/
theorem lse {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → E → ℝ} (hf : ∀ i, PB (f i)) : PB fun x => log (∑ i ∈ s, exp (f i x)) := by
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

/-- The first two derivatives of a quadratic form plus a function of the class. -/
theorem two_quad {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {g : E → ℝ} (hg : PB g) (C : ℝ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (fun x => ⟪x, A x⟫ / 2 + g x + C) x‖ ≤ B := by
  obtain ⟨Q, hQ⟩ : ∃ Q : E →L[ℝ] E →L[ℝ] ℝ, ∀ x y, Q x y = ⟪A x, y⟫ := ⟨(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp A, fun x y => rfl⟩
  have d1 : fderiv ℝ (fun x => ⟪x, A x⟫ / 2 + g x + C) = fun x => Q x + fderiv ℝ g x := by
    funext x
    have d := ((((hasFDerivAt_id x).inner ℝ (A.hasFDerivAt (x := x))).mul_const (1 / 2 : ℝ)).add (hg.diff x).hasFDerivAt).add_const C
    refine HasFDerivAt.fderiv ((d.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_fderiv ?_)
    · simp only [id, Pi.add_apply]; ring
    · congr 1
      ext y
      have e1 : ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (id x, A x)).comp ((ContinuousLinearMap.id ℝ E).prod A)) y = 1 / 2 * (⟪x, A y⟫ + ⟪y, A x⟫) := by
        change (1 / 2 : ℝ) * (fderivInnerCLM ℝ (id x, A x)) (y, A y) = _
        rw [fderivInnerCLM_apply]; rfl
      refine e1.trans ?_
      rw [hQ, real_inner_comm (A x) y, ← sA x y]; ring
  have d2 : fderiv ℝ (fderiv ℝ (fun x => ⟪x, A x⟫ / 2 + g x + C)) = fun x => Q + fderiv ℝ (fderiv ℝ g) x := by
    rw [d1]
    funext x
    exact (Q.hasFDerivAt.add ((hg.2.1.differentiable (by simp)) x).hasFDerivAt).fderiv
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨B, hB⟩ := ((BD.const Q).add (bd_fderiv hg.2)).2 j
  refine ⟨B, fun x => ?_⟩
  rw [show j + 2 = j + 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, d2]
  exact hB x

end class_

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **A positive definite quadratic form plus a function whose derivatives of every order from one on are bounded** is, up to a constant, the potential of a smooth
confined target. -/
theorem quad_pb {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {g : E → ℝ} (hg : PB g) :
    ∃ C m b : ℝ, Smo (fun x => ⟪x, A x⟫ / 2 + g x + C) m b := by
  obtain ⟨G₁, h1⟩ := hg.order 1 le_rfl
  obtain ⟨G₂, h2⟩ := hg.order 2 (by norm_num)
  obtain ⟨G₃, h3⟩ := hg.order 3 (by norm_num)
  have cH : ContDiff ℝ ∞ (Hess g) := (cont_grad hg.1).fderiv_right (by simp)
  obtain ⟨C, m, b, M, Γ, γ, t⟩ := quad_perturb sA l0 hA (g := g) (by exact_mod_cast contDiff_infty.mp hg.1 6) (G₁ := G₁) (G₂ := G₂) (G₃ := G₃)
    (fun x => by
      have := norm_grad hg.1 0 x
      rw [norm_iteratedFDeriv_zero] at this
      rw [this]; exact h1 x)
    (fun x => by
      have := norm_grad hg.1 1 x
      rw [norm_iteratedFDeriv_one] at this
      change ‖fderiv ℝ (gradient g) x‖ ≤ _
      rw [this]; exact h2 x)
    ((norm_nonneg _).trans (h3 0))
    (fun x y => by
      refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => cH.differentiable (by simp) z) (fun z _ => ?_) (mem_univ x) (mem_univ y)
      have e := norm_grad hg.1 2 z
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at e
      change ‖fderiv ℝ (fderiv ℝ (gradient g)) z‖ ≤ _
      rw [e]; exact h3 z)
  exact ⟨C, m, b, (((contDiff_id.inner ℝ A.contDiff).div_const 2).add hg.1).add contDiff_const, t.m0, t.b0, t.diss, two_quad sA hg C, t.mass⟩

/-- **Gaussians** with the precision matrix `A` are smooth confined targets. -/
theorem gaussian {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) :
    ∃ C : ℝ, Smo (fun x => ⟪x, A x⟫ / 2 + C) lm 0 := by
  obtain ⟨C, t⟩ := quad sA l0 hA
  have p : PB fun _ : E => (0 : ℝ) := by simpa using PB.affine (0 : E) 0
  refine ⟨C, ((contDiff_id.inner ℝ A.contDiff).div_const 2).add contDiff_const, t.m0, t.b0, t.diss, fun k hk => ?_, t.mass⟩
  simpa using two_quad sA p C k hk

/-- **The posterior density of logistic regression with a Gaussian prior** is a smooth confined target. The vector `a i` is the predictor of observation `i` times
its sign. -/
theorem logistic {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {ι : Type*} [Fintype ι] (a : ι → E) :
    ∃ C m b : ℝ, Smo (fun x => ⟪x, A x⟫ / 2 + ∑ i, log (1 + exp (⟪a i, x⟫ + 0)) + C) m b :=
  quad_pb sA l0 hA (PB.sum Finset.univ (f := fun i x => log (1 + exp (⟪a i, x⟫ + 0))) fun i => (PB.affine (a i) 0).softplus)

/-- **Mixtures of Gaussians with a common covariance matrix** (precision matrix `A`) are smooth confined targets. -/
theorem mixture {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (μ : ι → E) :
    ∃ C m b : ℝ, Smo (fun x => -log (∑ i, w i * exp (-(⟪x - μ i, A (x - μ i)⟫ / 2))) + C) m b := by
  have p := (lse Finset.univ_nonempty (f := fun i x => ⟪A (μ i), x⟫ + (log (w i) - ⟪μ i, A (μ i)⟫ / 2)) fun i => PB.affine _ _).neg
  obtain ⟨C, m, b, h⟩ := quad_pb sA l0 hA p
  refine ⟨C, m, b, ?_⟩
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

/-- The two equations that `thm:clean-general` refers to have solutions, for every scheme and every smooth `f` whose derivatives grow at most exponentially. -/
def Solved (L : E → ℝ) : Prop :=
  (∀ f : E → ℝ, (∀ n, Gx n f) → ∃ ψ : E → ℝ, (∀ n, Gx n ψ) ∧ ∀ x, gen L ψ x = f x - ∫ y, f y ∂pos L) ∧ ∀ l : List Sub, ∃ a₀ : E → ℝ, (∀ n, Gx n a₀) ∧ Lim L l a₀

theorem solved {L : E → ℝ} {m b : ℝ} (h : Smo L m b) (hD : 2 ≤ Module.finrank ℝ E) : Solved L := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact ⟨fun f hf => langevin_poisson h hD hf, lim_exists h hD⟩

/-- **Logistic regression with a Gaussian prior**: both equations have solutions. -/
theorem logistic_solved (hD : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    {ι : Type*} [Fintype ι] (a : ι → E) : ∃ C : ℝ, Solved fun x => ⟪x, A x⟫ / 2 + ∑ i, log (1 + exp (⟪a i, x⟫ + 0)) + C := by
  obtain ⟨C, m, b, h⟩ := logistic sA l0 hA a
  exact ⟨C, solved h hD⟩

/-- **Mixtures of Gaussians**: both equations have solutions. -/
theorem mixture_solved (hD : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (μ : ι → E) :
    ∃ C : ℝ, Solved fun x => -log (∑ i, w i * exp (-(⟪x - μ i, A (x - μ i)⟫ / 2))) + C := by
  obtain ⟨C, m, b, h⟩ := mixture sA l0 hA hw μ
  exact ⟨C, solved h hD⟩

/-- **Gaussians**: both equations have solutions. -/
theorem gaussian_solved (hD : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) :
    ∃ C : ℝ, Solved fun x => ⟪x, A x⟫ / 2 + C := by
  obtain ⟨C, h⟩ := gaussian sA l0 hA
  exact ⟨C, solved h hD⟩

end RTS.OverExamples
