import RTS.Directional.StepRule.TwoHalvesDamping
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Logistic regression satisfies the assumptions of the mini-batch bias theorem (paper: text after `thm:minibatch`)

A Gaussian prior with per-datum losses whose gradients are bounded together with all their derivatives (`force`, `inward`,
`energy_grad`), and the loss of logistic regression as an example of such a loss, for every data set (`loss_smooth`, `loss_grad`,
`score_bd`). The bias theorems for batches drawn from the data are `NfxBias.bounded_scores` and `NfxBias.logistic`.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.MinibatchInstances RTS.ChainBounds
open scoped ContDiff RealInnerProductSpace

namespace RTS.LogisticBias

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### Bounded derivatives -/

/-- The derivatives of the sigmoid are polynomials in the sigmoid. -/
theorem sigmoid_iter (n : ℕ) : ∃ P : Polynomial ℝ, iteratedDeriv n sigmoid = fun t => P.eval (sigmoid t) := by
  induction n with
  | zero => exact ⟨Polynomial.X, by ext t; simp⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P.derivative * (Polynomial.X * (1 - Polynomial.X)), ?_⟩
    ext t
    rw [iteratedDeriv_succ, hP]
    have := (P.hasDerivAt (sigmoid t)).comp t (hasDerivAt_sigmoid t)
    rw [show (fun t => P.eval (sigmoid t)) = (fun s => P.eval s) ∘ sigmoid from rfl, this.deriv]
    simp

/-- The sigmoid is bounded together with all its derivatives. -/
theorem bd_sigmoid : BD (E := ℝ) sigmoid := by
  refine ⟨contDiff_sigmoid.of_le le_top, fun k => ?_⟩
  obtain ⟨P, hP⟩ := sigmoid_iter k
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn P.continuous.continuousOn
  exact ⟨C, fun t => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hP]
    exact hC _ ⟨(sigmoid_pos t).le, (sigmoid_lt_one t).le⟩⟩

/-- A linear change of the variable keeps the class. -/
theorem bd_comp {f : F → G} (hf : BD f) (L : E →L[ℝ] F) : BD fun x => f (L x) := by
  refine ⟨hf.1.comp L.contDiff, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  refine ⟨C * ‖L‖ ^ k, fun x => ?_⟩
  have e := L.iteratedFDeriv_comp_right (hf.1.of_le (by exact_mod_cast le_top : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞)) x (i := k) le_rfl
  rw [show (fun x => f (L x)) = f ∘ L from rfl, e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  gcongr
  exact hC _

/-- The derivative of a function in the class is in the class. -/
theorem bd_fderiv {f : E → G} (hf : BD f) : BD (fderiv ℝ f) :=
  ⟨hf.1.fderiv_right (by exact_mod_cast le_top), fun k => by
    obtain ⟨C, hC⟩ := hf.2 (k + 1)
    exact ⟨C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hC x⟩⟩

/-- A bounded score plus the score of a Gaussian prior is a force of the bias theorem. -/
theorem force {P : E → E} (hP : BD P) (lam : ℝ) : ∃ S, Force (fun x => P x - lam • x) S := by
  have l : ContDiff ℝ ∞ fun x : E => lam • x := contDiff_const_smul lam
  have d : fderiv ℝ (fun x => P x - lam • x) = fun x => fderiv ℝ P x - lam • ContinuousLinearMap.id ℝ E := by
    ext1 x
    exact (((hP.1.differentiable (by simp)) x).hasFDerivAt.sub ((hasFDerivAt_id x).const_smul lam)).fderiv
  have b : BD (fderiv ℝ fun x => P x - lam • x) := by
    rw [d]; exact (bd_fderiv hP).sub (BD.const _)
  choose C hC using b.2
  refine ⟨fun i => C (i - 1), hP.1.sub l, fun i hi x => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [← norm_iteratedFDeriv_fderiv]
  exact hC k x

/-- The prior pulls inward. -/
theorem inward {P : E → E} (hP : BD P) {lam : ℝ} (l0 : 0 < lam) : ∃ ζ, ∀ x, ⟪x, P x - lam • x⟫ ≤ -(lam / 2) * ‖x‖ ^ 2 + ζ := by
  obtain ⟨C, C0, hC⟩ := hP.bound
  refine ⟨C ^ 2 / (2 * lam), fun x => ?_⟩
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have a : ⟪x, P x⟫ ≤ ‖x‖ * C := (real_inner_le_norm _ _).trans (by gcongr; exact hC x)
  have b : 0 ≤ (lam * ‖x‖ - C) ^ 2 / (2 * lam) := by positivity
  have e : (lam * ‖x‖ - C) ^ 2 / (2 * lam) = lam / 2 * ‖x‖ ^ 2 - ‖x‖ * C + C ^ 2 / (2 * lam) := by field_simp; ring
  linarith

/-! ### Batches from a data set -/

section data

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

/-- The estimate of the full score from datum `i`: `N` times its own score plus the score of the prior `N(0, 1 / lam)`. -/
noncomputable def one (r : ι → E → E) (lam : ℝ) (i : ι) (x : E) : E := (Fintype.card ι : ℝ) • r i x - lam • x

/-- The full score. -/
noncomputable def full (r : ι → E → E) (lam : ℝ) (x : E) : E := ∑ i, r i x - lam • x

/-- The error of the estimate. -/
noncomputable def err (r : ι → E → E) (i : ι) (x : E) : E := (Fintype.card ι : ℝ) • r i x - ∑ k, r k x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem one_eq (r : ι → E → E) (lam : ℝ) (i : ι) (x : E) : one r lam i x = full r lam x + err r i x := by
  unfold one full err; abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem err_sum [Nonempty ι] (r : ι → E → E) (x : E) : ∑ i, err r i x = 0 := by
  simp only [err, sum_sub_distrib, sum_const, card_univ, ← smul_sum]
  rw [← Nat.cast_smul_eq_nsmul ℝ, sub_self]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The energy of losses `l i` with scores `r i` and a Gaussian prior has the score `full r lam`. -/
theorem energy_grad {l : ι → E → ℝ} {r : ι → E → E} (hl : ∀ i, ContDiff ℝ ∞ (l i)) (gr : ∀ i x w, fderiv ℝ (l i) x w = -⟪r i x, w⟫)
    (lam : ℝ) (x w : E) : fderiv ℝ (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) x w = -⟪full r lam x, w⟫ := by
  have a : HasFDerivAt (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (∑ i, fderiv ℝ (l i) x + (lam / 2) • (2 • innerSL ℝ x)) x :=
    (HasFDerivAt.fun_sum fun i _ => ((hl i).differentiable (by simp) x).hasFDerivAt).add
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (lam / 2))
  rw [a.fderiv]
  simp only [add_apply, _root_.sum_apply, Finset.sum_apply, gr, smul_apply, innerSL_apply_apply, full, inner_sub_left, sum_inner, inner_smul_left]
  simp only [sum_neg_distrib, smul_eq_mul, nsmul_eq_mul, conj_trivial]
  push_cast; ring

end data

/-! ### Logistic regression -/

/-- The loss of one datum with features `a` and label `y = ±1`. -/
noncomputable def loss (a : E) (y : ℝ) (x : E) : ℝ := log (1 + exp (-(y * ⟪a, x⟫)))

/-- Its score. -/
noncomputable def score (a : E) (y : ℝ) (x : E) : E := (sigmoid (-(y * ⟪a, x⟫)) * y) • a

theorem loss_smooth (a : E) (y : ℝ) : ContDiff ℝ ∞ (loss a y) := by
  unfold loss
  refine ContDiff.log ?_ fun x => by positivity
  exact contDiff_const.add (((contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).neg).exp)

theorem loss_grad (a : E) (y : ℝ) (x w : E) : fderiv ℝ (loss a y) x w = -⟪score a y x, w⟫ := by
  have i : HasFDerivAt (fun x => -(y * ⟪a, x⟫)) (-(y • innerSL ℝ a)) x := ((innerSL ℝ a).hasFDerivAt.const_mul y).neg
  have h := ((i.exp.const_add 1).log (by positivity : 1 + exp (-(y * ⟪a, x⟫)) ≠ 0))
  rw [show loss a y = fun x => log (1 + exp (-(y * ⟪a, x⟫))) from rfl, h.fderiv]
  simp only [score, smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, conj_trivial, sigmoid_def, neg_neg, exp_neg]
  have : 0 < exp (y * ⟪a, x⟫) := exp_pos _
  field_simp
  ring

theorem score_bd (a : E) (y : ℝ) : BD (score a y) := by
  have h := bd_comp bd_sigmoid (-(y • innerSL ℝ a))
  have := h.clm ((ContinuousLinearMap.toSpanSingleton ℝ (y • a)))
  convert this using 1
  ext1 x
  simp [score, smul_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

/-- The chain of `NfxBias.logistic` is the algorithm with the batch estimates of the full score. -/
theorem logistic_step [Nonempty J] (hN : 2 ≤ Fintype.card J) (r : ι → E → E) (lam h γ κ : ℝ) (β : (J → ι) × (J → ι)) (x v ζ : E) :
    algo2 h γ κ (fun y j => one r lam (β.1 j) y) (fun y j => one r lam (β.2 j) y) x v ζ =
      KineticRefresh.mv (ChainStep.GG (full r lam) (fun b x => nv (av fun i => err r i x) b) (Kx κ fun a x => Rb (fun i => err r i x) 1 a) h β (x, v))
        (RefreshExpansion.ca γ h) (RefreshExpansion.cs γ h) ζ := by
  simp only [one_eq]
  exact algo2_step hN (full r lam) h γ β x v ζ

end RTS.LogisticBias
