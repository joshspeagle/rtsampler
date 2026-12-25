import RTS.Directional.StepRule.TwoHalvesDamping

/-!
# The damping from two cut estimates as a function of the estimates (paper: `thm:minibatch`)

Bounds for `K = 1 - X / 2` with `X = (C₁ + C₂) / 2 + (C₁ - C₂)² / 16`, where `C₁` and `C₂` are two estimates with their
eigenvalues cut at `ω`: the size of the damping, contraction, continuity and Lipschitz bounds. All constants are explicit.
-/

open Real Finset
open scoped RealInnerProductSpace

namespace RTS.GrowCut

open AlgoTwo CutRule CutSharp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ω p : ℝ} {A B P Q R : E →L[ℝ] E}

/-- A matrix is symmetric. -/
def Sy (A : E →L[ℝ] E) : Prop := ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫

theorem diag_sub (u : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (z : Fin (Module.finrank ℝ E) → ℝ) (c : ℝ) (x : E) :
    ‖diag u z x - c • x‖ ^ 2 = ∑ i, (z i - c) ^ 2 * ⟪u i, x⟫ ^ 2 := by
  have : diag u z x - c • x = diag u (fun i => z i - c) x := by
    have h : c • x = ∑ i, (c * ⟪u i, x⟫) • u i := by
      conv_lhs => rw [← u.sum_repr x]
      rw [smul_sum]
      exact sum_congr rfl fun i _ => by rw [u.repr_apply_apply, smul_smul]
    rw [diag_apply, diag_apply, h, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← sub_smul, ← sub_mul]
  rw [this, diag_norm]

/-- **The cut is a Lipschitz function of a symmetric matrix.** -/
theorem cutm_lip (sA : Sy A) (sB : Sy B) : ‖cutm ω A - cutm ω B‖ ≤ Module.finrank ℝ E * ‖A - B‖ := by
  have k : ∀ j, ‖(cutm ω A - cutm ω B) (eb B j)‖ ≤ ‖A - B‖ := fun j => by
    have e1 : cutm ω B (eb B j) = min (ev B j) ω • eb B j := by
      rw [cutm, diag_apply, sum_eq_single j]
      · rw [real_inner_self_eq_norm_sq, (eb B).orthonormal.1 j]; simp
      · intro i _ hij; rw [(eb B).orthonormal.2 hij]; simp
      · intro h; exact absurd (mem_univ j) h
    have e2 : (A - B) (eb B j) = diag (eb A) (ev A) (eb B j) - ev B j • eb B j := by
      rw [spec sA, ← eig sB]; rfl
    have n1 : ‖eb B j‖ = 1 := (eb B).orthonormal.1 j
    have : ‖(cutm ω A - cutm ω B) (eb B j)‖ ^ 2 ≤ ‖(A - B) (eb B j)‖ ^ 2 := by
      have : (cutm ω A - cutm ω B) (eb B j) = diag (eb A) (fun i => min (ev A i) ω) (eb B j) - min (ev B j) ω • eb B j := by
        rw [← e1]; rfl
      rw [this, e2, diag_sub, diag_sub]
      refine sum_le_sum fun i _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      refine sq_le_sq.mpr ?_
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    have a := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    refine a.trans (((A - B).le_opNorm _).trans (le_of_eq ?_))
    rw [n1, mul_one]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have e : (cutm ω A - cutm ω B) x = ∑ j, ⟪eb B j, x⟫ • (cutm ω A - cutm ω B) (eb B j) := by
    conv_lhs => rw [← (eb B).sum_repr x]
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [(eb B).repr_apply_apply, _root_.map_smul]
  rw [e]
  calc _ ≤ ∑ j : Fin (Module.finrank ℝ E), ‖x‖ * ‖A - B‖ := by
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_smul]
        refine mul_le_mul ?_ (k j) (norm_nonneg _) (norm_nonneg _)
        have := abs_real_inner_le_norm (eb B j) x
        rw [(eb B).orthonormal.1 j, one_mul] at this; exact this
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem cutm_sym : Sy (cutm ω R) := diag_sym _ _

theorem cutm_nn (sR : Sy R) (nR : ∀ x, 0 ≤ ⟪R x, x⟫) (ω0 : 0 ≤ ω) (x : E) : 0 ≤ ⟪cutm ω R x, x⟫ := by
  rw [cutm, diag_form]
  exact sum_nonneg fun i _ => mul_nonneg (le_min (ev_nonneg sR nR i) ω0) (sq_nonneg _)

theorem cutm_top (x : E) : ⟪cutm ω R x, x⟫ ≤ ω * ‖x‖ ^ 2 := diag_le _ (fun _ => min_le_right _ _) x

/-- A symmetric matrix with quadratic form in `[-p, p]` has norm at most `p`. -/
theorem sym_norm (sA : Sy A) (h1 : ∀ x, ⟪A x, x⟫ ≤ p * ‖x‖ ^ 2) (h2 : ∀ x, -(p * ‖x‖ ^ 2) ≤ ⟪A x, x⟫) (x : E) :
    ‖A x‖ ^ 2 ≤ p ^ 2 * ‖x‖ ^ 2 := by
  rw [← spec sA x, diag_norm, ← (eb A).sum_sq_inner_right x, mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have n1 := (eb A).orthonormal.1 i
  have a := h1 (eb A i)
  have b := h2 (eb A i)
  rw [← ev_form sA, n1, one_pow, mul_one] at a b
  exact sq_le_sq' b a

/-- For a matrix with quadratic form in `[0, p]`. -/
theorem sym_sq (sA : Sy A) (h0 : ∀ x, 0 ≤ ⟪A x, x⟫) (h1 : ∀ x, ⟪A x, x⟫ ≤ p * ‖x‖ ^ 2) (x : E) :
    ‖A x‖ ^ 2 ≤ p * ⟪A x, x⟫ := by
  rw [← spec sA x, diag_norm, diag_form, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have a := h1 (eb A i)
  rw [← ev_form sA, (eb A).orthonormal.1 i, one_pow, mul_one] at a
  have b := ev_nonneg sA h0 i
  have : ev A i ^ 2 ≤ p * ev A i := by nlinarith
  calc _ ≤ p * ev A i * ⟪eb A i, x⟫ ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    _ = _ := by ring

/-- What the step takes from the velocity: half of `Xm`. -/
noncomputable def Y (P Q : E →L[ℝ] E) : E →L[ℝ] E := (1 / 2 : ℝ) • Xm P Q

omit [FiniteDimensional ℝ E] in
theorem Y_sym (sP : Sy P) (sQ : Sy Q) : Sy (Y P Q) := fun x y => by
  change ⟪(1 / 2 : ℝ) • Xm P Q x, y⟫ = ⟪x, (1 / 2 : ℝ) • Xm P Q y⟫
  rw [real_inner_smul_left, real_inner_smul_right, Xm_apply, Xm_apply]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    map_sub, sP _ _, sQ _ _]
  ring

omit [FiniteDimensional ℝ E] in
theorem Y_form (sP : Sy P) (sQ : Sy Q) (x : E) :
    ⟪Y P Q x, x⟫ = 1 / 4 * (⟪P x, x⟫ + ⟪Q x, x⟫) + 1 / 32 * ‖(P - Q) x‖ ^ 2 := by
  have : ‖(P - Q) x‖ ^ 2 = ⟪P (P x - Q x), x⟫ - ⟪Q (P x - Q x), x⟫ := by
    rw [sP, sQ, ← inner_sub_right, real_inner_self_eq_norm_sq]; rfl
  rw [this]
  change ⟪(1 / 2 : ℝ) • Xm P Q x, x⟫ = _
  rw [real_inner_smul_left, Xm_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
      inner_sub_left]
  ring

/-- The bounds on the damping matrix for two matrices with quadratic form in `[0, p]`. -/
theorem Y_bound (sP : Sy P) (sQ : Sy Q) (nP : ∀ x, 0 ≤ ⟪P x, x⟫) (nQ : ∀ x, 0 ≤ ⟪Q x, x⟫)
    (tP : ∀ x, ⟪P x, x⟫ ≤ p * ‖x‖ ^ 2) (tQ : ∀ x, ⟪Q x, x⟫ ≤ p * ‖x‖ ^ 2) (x : E) :
    0 ≤ ⟪Y P Q x, x⟫ ∧ ⟪Y P Q x, x⟫ ≤ (p + p ^ 2 / 16) / 2 * ‖x‖ ^ 2 := by
  have g := sym_norm (A := P - Q) (p := p) (fun x y => by
    change ⟪P x - Q x, y⟫ = ⟪x, P y - Q y⟫
    rw [inner_sub_left, inner_sub_right, sP, sQ])
    (fun x => by change ⟪P x - Q x, x⟫ ≤ _; rw [inner_sub_left]; linarith [tP x, nQ x])
    (fun x => by change _ ≤ ⟪P x - Q x, x⟫; rw [inner_sub_left]; linarith [tQ x, nP x]) x
  rw [Y_form sP sQ]
  have := nP x
  have := nQ x
  have := tP x
  have := tQ x
  constructor
  · positivity
  · linarith

theorem Y_sq (sP : Sy P) (sQ : Sy Q) (nP : ∀ x, 0 ≤ ⟪P x, x⟫) (nQ : ∀ x, 0 ≤ ⟪Q x, x⟫)
    (tP : ∀ x, ⟪P x, x⟫ ≤ p * ‖x‖ ^ 2) (tQ : ∀ x, ⟪Q x, x⟫ ≤ p * ‖x‖ ^ 2) (x : E) :
    ‖Y P Q x‖ ^ 2 ≤ (p + p ^ 2 / 16) / 2 * ⟪Y P Q x, x⟫ :=
  sym_sq (Y_sym sP sQ) (fun x => (Y_bound sP sQ nP nQ tP tQ x).1) (fun x => (Y_bound sP sQ nP nQ tP tQ x).2) x

theorem norm_of_sq {c : ℝ} (c0 : 0 ≤ c) (h : ∀ x, ‖A x‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2) : ‖A‖ ≤ c := by
  refine A.opNorm_le_bound c0 fun x => ?_
  have := h x
  rw [← mul_pow] at this
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp this

/-- The norm of the damping matrix. -/
theorem Y_norm (p0 : 0 ≤ p) (sP : Sy P) (sQ : Sy Q) (nP : ∀ x, 0 ≤ ⟪P x, x⟫) (nQ : ∀ x, 0 ≤ ⟪Q x, x⟫)
    (tP : ∀ x, ⟪P x, x⟫ ≤ p * ‖x‖ ^ 2) (tQ : ∀ x, ⟪Q x, x⟫ ≤ p * ‖x‖ ^ 2) : ‖Y P Q‖ ≤ (p + p ^ 2 / 16) / 2 := by
  refine norm_of_sq (by positivity) fun x => sym_norm (Y_sym sP sQ) (fun x => (Y_bound sP sQ nP nQ tP tQ x).2) (fun x => ?_) x
  have := (Y_bound sP sQ nP nQ tP tQ x).1
  have : 0 ≤ (p + p ^ 2 / 16) / 2 * ‖x‖ ^ 2 := by positivity
  linarith

/-- The norm of a matrix with quadratic form in `[0, p]`. -/
theorem nn_norm (p0 : 0 ≤ p) (sP : Sy P) (nP : ∀ x, 0 ≤ ⟪P x, x⟫) (tP : ∀ x, ⟪P x, x⟫ ≤ p * ‖x‖ ^ 2) : ‖P‖ ≤ p :=
  norm_of_sq p0 (sym_norm sP tP fun x => by have := nP x; have : 0 ≤ p * ‖x‖ ^ 2 := by positivity
                                            linarith)

omit [FiniteDimensional ℝ E] in
/-- The damping matrix is locally Lipschitz in the two estimates. -/
theorem Y_lip {P' Q' : E →L[ℝ] E} (nP : ‖P‖ ≤ ω) (nQ : ‖Q‖ ≤ ω) (nP' : ‖P'‖ ≤ ω) (nQ' : ‖Q'‖ ≤ ω) :
    ‖Y P Q - Y P' Q'‖ ≤ (1 / 4 + ω / 8) * (‖P - P'‖ + ‖Q - Q'‖) := by
  have e : Y P Q - Y P' Q' = (1 / 4 : ℝ) • ((P - P') + (Q - Q')) + (1 / 32 : ℝ) • ((P - Q).comp ((P - P') - (Q - Q')) +
      ((P - P') - (Q - Q')).comp (P' - Q')) := by
    ext x
    change (1 / 2 : ℝ) • Xm P Q x - (1 / 2 : ℝ) • Xm P' Q' x = (1 / 4 : ℝ) • ((P x - P' x) + (Q x - Q' x)) + (1 / 32 : ℝ) •
      ((P ((P x - P' x) - (Q x - Q' x)) - Q ((P x - P' x) - (Q x - Q' x))) +
        ((P (P' x - Q' x) - P' (P' x - Q' x)) - (Q (P' x - Q' x) - Q' (P' x - Q' x))))
    rw [Xm_apply, Xm_apply]
    simp only [map_sub]
    module
  obtain ⟨d, hd⟩ : ∃ d, d = ‖P - P'‖ + ‖Q - Q'‖ := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have a1 : ‖(P - P') + (Q - Q')‖ ≤ d := by rw [hd]; exact norm_add_le _ _
  have a2 : ‖(P - P') - (Q - Q')‖ ≤ d := by rw [hd]; exact norm_sub_le _ _
  have b1 : ‖P - Q‖ ≤ 2 * ω := (norm_sub_le _ _).trans (by linarith)
  have b2 : ‖P' - Q'‖ ≤ 2 * ω := (norm_sub_le _ _).trans (by linarith)
  have ω0 : 0 ≤ ω := (norm_nonneg _).trans nP
  have c1 : ‖(P - Q).comp ((P - P') - (Q - Q'))‖ ≤ 2 * ω * d :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul b1 a2 (norm_nonneg _) (by positivity))
  have c2 : ‖((P - P') - (Q - Q')).comp (P' - Q')‖ ≤ d * (2 * ω) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul a2 b2 (norm_nonneg _) d0)
  rw [e, ← hd]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  have := (norm_add_le ((P - Q).comp ((P - P') - (Q - Q'))) (((P - P') - (Q - Q')).comp (P' - Q'))).trans (add_le_add c1 c2)
  linarith

end RTS.GrowCut
