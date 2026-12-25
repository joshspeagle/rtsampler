import RTS.Accuracy.Contraction.MiniBatchConvergence
import RTS.Directional.StepRule.TwoHalvesDamping

/-!
# The damping from two halves of the batch satisfies the conditions of the contraction (paper: `thm:contraction`, `alg:directional`)

The algorithm estimates the covariance of the kick noise from two halves of the batch, cuts the eigenvalues at `ω` and damps with
`K_b = 1 - X_b / 2`. For `ω + ω² / 16 ≤ 2` every batch satisfies `|K_b v|² ≤ ⟨K_b v, v⟩`, so the fluctuation of the estimate does not
matter. The cut is a contraction for the sum of the squares of the entries, and this gives the Lipschitz constant of the damping in the
position. `dmp` collects the conditions of `RatePair.Dmp`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateCut

open AlgoTwo CutRule RateForm RatePair

section algebra

open CutSharp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B : Type*} [Fintype B] {p : B → ℝ} {C₁ C₂ : B → E →L[ℝ] E} {A : E →L[ℝ] E} {ω : ℝ}

theorem Xm_form (S : Pair p C₁ C₂ A ω) (b : B) (e : E) :
    ⟪Xm (C₁ b) (C₂ b) e, e⟫ = 1 / 2 * (⟪C₁ b e, e⟫ + ⟪C₂ b e, e⟫) + 1 / 16 * ‖C₁ b e - C₂ b e‖ ^ 2 := by
  have : ⟪C₁ b (C₁ b e - C₂ b e) - C₂ b (C₁ b e - C₂ b e), e⟫ = ‖C₁ b e - C₂ b e‖ ^ 2 := by
    rw [inner_sub_left, S.s1, S.s2, ← inner_sub_right, real_inner_self_eq_norm_sq]
  rw [Xm_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left, this]

theorem Xm_mem (S : Pair p C₁ C₂ A ω) (b : B) (e : E) :
    0 ≤ ⟪Xm (C₁ b) (C₂ b) e, e⟫ ∧ ⟪Xm (C₁ b) (C₂ b) e, e⟫ ≤ (ω + ω ^ 2 / 16) * ‖e‖ ^ 2 := by
  rw [Xm_form S]
  have a1 := S.n1 b e
  have a2 := S.n2 b e
  have b1 := S.l1 b e
  have b2 := S.l2 b e
  have g := S.gap b e
  exact ⟨by positivity, by linarith⟩

/-- **Every batch damps firmly.** -/
theorem firm_one (S : Pair p C₁ C₂ A ω) (ω2 : ω + ω ^ 2 / 16 ≤ 2) (b : B) (e : E) : ‖Ks C₁ C₂ b e‖ ^ 2 ≤ ⟪Ks C₁ C₂ b e, e⟫ := by
  have k := DampCov.cs (Q := Xm (C₁ b) (C₂ b)) (q := 2) (S.sym b) (fun x => (Xm_mem S b x).1)
    (fun x => (Xm_mem S b x).2.trans (by gcongr)) two_pos e
  have e1 : Ks C₁ C₂ b e = e - (1 / 2 : ℝ) • Xm (C₁ b) (C₂ b) e := rfl
  rw [e1, norm_sub_sq_real, inner_sub_left, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs,
    real_inner_self_eq_norm_sq]
  have c := real_inner_comm e (Xm (C₁ b) (C₂ b) e)
  linarith

theorem norm_Ks_le (S : Pair p C₁ C₂ A ω) (ω2 : ω + ω ^ 2 / 16 ≤ 2) (b : B) (e : E) : ‖Ks C₁ C₂ b e‖ ≤ ‖e‖ := by
  have a := (firm_one S ω2 b e).trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (Ks C₁ C₂ b e)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · rw [sq] at a; exact le_of_mul_le_mul_left a h

/-- The mean of the damping matrix is at most `1 + ω / 8` times the mean estimate. -/
theorem XM_mem (S : Pair p C₁ C₂ A ω) {z : ℝ} (hz : ∀ e, ⟪A e, e⟫ ≤ z * ‖e‖ ^ 2) (e : E) :
    0 ≤ ⟪XM p C₁ C₂ e, e⟫ ∧ ⟪XM p C₁ C₂ e, e⟫ ≤ (1 + ω / 8) * z * ‖e‖ ^ 2 := by
  rw [form S]
  have a := S.U_nonneg e
  have b := S.U_le e
  have c := S.A_nonneg e
  have d := mul_le_mul_of_nonneg_left (hz e) (show 0 ≤ 1 + ω / 8 by have := S.ω0; positivity)
  exact ⟨by positivity, by linarith⟩

theorem XM_sym (S : Pair p C₁ C₂ A ω) (x y : E) : ⟪XM p C₁ C₂ x, y⟫ = ⟪x, XM p C₁ C₂ y⟫ := by
  rw [XM_apply, XM_apply, sum_inner, inner_sum]
  exact sum_congr rfl fun b _ => by rw [real_inner_smul_left, real_inner_smul_right, S.sym]

/-- The matrix of the damping is Lipschitz in the two estimates. -/
theorem Xm_lip {P Q P' Q' : E →L[ℝ] E} {a b : ℝ} (h1 : ∀ e, ‖P e - P' e‖ ≤ a * ‖e‖) (h2 : ∀ e, ‖Q e - Q' e‖ ≤ b * ‖e‖)
    (g : ∀ e, ‖P e - Q e‖ ≤ ω * ‖e‖) (g' : ∀ e, ‖P' e - Q' e‖ ≤ ω * ‖e‖) (ω0 : 0 ≤ ω) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (e : E) :
    ‖Xm P Q e - Xm P' Q' e‖ ≤ (1 / 2 + ω / 8) * (a + b) * ‖e‖ := by
  obtain ⟨u, hu⟩ : ∃ u, u = P e - Q e := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = P' e - Q' e := ⟨_, rfl⟩
  have e0 : Xm P Q e - Xm P' Q' e = (1 / 2 : ℝ) • ((P e - P' e) + (Q e - Q' e)) +
      (1 / 16 : ℝ) • ((P (u - u') - Q (u - u')) + ((P u' - P' u') - (Q u' - Q' u'))) := by
    rw [Xm_apply, Xm_apply, ← hu, ← hu', map_sub, map_sub]; module
  have k0 : ‖u - u'‖ ≤ (a + b) * ‖e‖ := by
    have : u - u' = (P e - P' e) - (Q e - Q' e) := by rw [hu, hu']; abel
    rw [this]
    refine (norm_sub_le _ _).trans ((add_le_add (h1 e) (h2 e)).trans (le_of_eq (by ring)))
  have k1 : ‖(P e - P' e) + (Q e - Q' e)‖ ≤ (a + b) * ‖e‖ :=
    (norm_add_le _ _).trans ((add_le_add (h1 e) (h2 e)).trans (le_of_eq (by ring)))
  have k2 : ‖P (u - u') - Q (u - u')‖ ≤ ω * ((a + b) * ‖e‖) := (g _).trans (by gcongr)
  have k3 : ‖(P u' - P' u') - (Q u' - Q' u')‖ ≤ (a + b) * (ω * ‖e‖) := by
    refine (norm_sub_le _ _).trans ((add_le_add (h1 u') (h2 u')).trans ?_)
    have : ‖u'‖ ≤ ω * ‖e‖ := by rw [hu']; exact g' e
    calc a * ‖u'‖ + b * ‖u'‖ = (a + b) * ‖u'‖ := by ring
      _ ≤ _ := by gcongr
  rw [e0]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  have k4 := (norm_add_le (P (u - u') - Q (u - u')) ((P u' - P' u') - (Q u' - Q' u'))).trans (add_le_add k2 k3)
  calc _ ≤ 1 / 2 * ((a + b) * ‖e‖) + 1 / 16 * (ω * ((a + b) * ‖e‖) + (a + b) * (ω * ‖e‖)) := by gcongr
    _ = _ := by ring

end algebra

/-! ### The sum of the squares of the entries -/

section entries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A R R' : E →L[ℝ] E} {ω : ℝ}

/-- The sum of the squares of the entries of a matrix. -/
noncomputable def hs (A : E →L[ℝ] E) : ℝ := ∑ i, ‖A (stdOrthonormalBasis ℝ E i)‖ ^ 2

theorem hs_nonneg (A : E →L[ℝ] E) : 0 ≤ hs A := sum_nonneg fun _ _ => sq_nonneg _

/-- Every orthonormal basis gives the same sum. -/
theorem hs_eq (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℝ E) : ∑ i, ‖A (u i)‖ ^ 2 = hs A := by
  have a : ∀ i, ‖A (u i)‖ ^ 2 = ∑ j, ⟪stdOrthonormalBasis ℝ E j, A (u i)⟫ ^ 2 := fun i => (pars_sq _ _).symm
  have b : ∀ j, ‖A (stdOrthonormalBasis ℝ E j)‖ ^ 2 = ∑ i, ⟪u i, A (stdOrthonormalBasis ℝ E j)⟫ ^ 2 := fun j => (pars_sq _ _).symm
  simp only [hs, a, b]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [← sA, real_inner_comm]

theorem le_hs (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (x : E) : ‖A x‖ ^ 2 ≤ hs A * ‖x‖ ^ 2 := by
  rw [← pars_sq (stdOrthonormalBasis ℝ E) (A x), hs, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← sA]
  have := abs_real_inner_le_norm (A (stdOrthonormalBasis ℝ E j)) x
  calc _ = |⟪A (stdOrthonormalBasis ℝ E j), x⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (‖A (stdOrthonormalBasis ℝ E j)‖ * ‖x‖) ^ 2 := by gcongr
    _ = _ := by ring

theorem hs_smul (c : ℝ) (A : E →L[ℝ] E) : hs (c • A) = c ^ 2 * hs A := by
  unfold hs; rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change ‖c • A _‖ ^ 2 = _
  rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]

theorem diag_basis {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℝ E) (z : ι → ℝ) (i : ι) : diag u z (u i) = z i • u i := by
  classical
  rw [diag_apply, sum_eq_single i (fun j _ ji => by rw [u.orthonormal.2 ji, mul_zero, zero_smul]) (by simp),
    real_inner_self_eq_norm_sq, u.orthonormal.1 i]
  simp

theorem abs_cut (a b ω : ℝ) : |min a ω - min b ω| ≤ |a - b| := by
  rcases le_total a ω with h1 | h1 <;> rcases le_total b ω with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_left h1, min_eq_right h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right h1, min_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _

/-- **The cut of the eigenvalues does not increase the distance of two estimates**, measured by the sum of the squares of the entries. -/
theorem hs_cut (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (sR' : ∀ x y, ⟪R' x, y⟫ = ⟪x, R' y⟫) :
    hs (CutSharp.cutm ω R - CutSharp.cutm ω R') ≤ hs (R - R') := by
  have s1 : ∀ x y, ⟪(CutSharp.cutm ω R - CutSharp.cutm ω R') x, y⟫ = ⟪x, (CutSharp.cutm ω R - CutSharp.cutm ω R') y⟫ := fun x y => by
    change ⟪CutSharp.cutm ω R x - CutSharp.cutm ω R' x, y⟫ = ⟪x, CutSharp.cutm ω R y - CutSharp.cutm ω R' y⟫
    rw [inner_sub_left, inner_sub_right, CutSharp.cutm, CutSharp.cutm, diag_sym, diag_sym]
  have s2 : ∀ x y, ⟪(R - R') x, y⟫ = ⟪x, (R - R') y⟫ := fun x y => by
    change ⟪R x - R' x, y⟫ = ⟪x, R y - R' y⟫
    rw [inner_sub_left, inner_sub_right, sR, sR']
  rw [← hs_eq s1 (eb R), ← hs_eq s2 (eb R)]
  refine sum_le_sum fun i _ => ?_
  rw [← pars_sq (eb R') ((CutSharp.cutm ω R - CutSharp.cutm ω R') (eb R i)), ← pars_sq (eb R') ((R - R') (eb R i))]
  refine sum_le_sum fun j _ => ?_
  have a : ⟪eb R' j, (CutSharp.cutm ω R - CutSharp.cutm ω R') (eb R i)⟫ = (min (ev R i) ω - min (ev R' j) ω) * ⟪eb R' j, eb R i⟫ := by
    change ⟪eb R' j, CutSharp.cutm ω R (eb R i) - CutSharp.cutm ω R' (eb R i)⟫ = _
    rw [inner_sub_right, CutSharp.cutm, CutSharp.cutm, ← diag_sym (eb R'), diag_basis, diag_basis, real_inner_smul_right, real_inner_smul_left]; ring
  have b : ⟪eb R' j, (R - R') (eb R i)⟫ = (ev R i - ev R' j) * ⟪eb R' j, eb R i⟫ := by
    change ⟪eb R' j, R (eb R i) - R' (eb R i)⟫ = _
    rw [inner_sub_right, ← sR', eig sR, eig sR', real_inner_smul_right, real_inner_smul_left]; ring
  rw [a, b, mul_pow, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact sq_le_sq.mpr (abs_cut _ _ _)

end entries

/-! ### The conditions of the contraction -/

section halves

open CutSharp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {R : Ω → E →L[ℝ] E} {v : Ω → E} {ω h : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The estimates for the step size `h`. -/
theorem half_scale (T : Half μ R v 1) (h : ℝ) : Half μ (fun a => h ^ 2 • R a) v h where
  p0 := T.p0
  p1 := T.p1
  sym := fun a x y => by
    change ⟪h ^ 2 • R a x, y⟫ = ⟪x, h ^ 2 • R a y⟫
    rw [real_inner_smul_left, real_inner_smul_right, T.sym]
  nn := fun a x => by
    change 0 ≤ ⟪h ^ 2 • R a x, x⟫
    rw [real_inner_smul_left]; exact mul_nonneg (sq_nonneg _) (T.nn a x)
  hv := T.hv
  unb := fun e => by
    have k : ∀ a, μ a * ⟪(h ^ 2 • R a) e, e⟫ = h ^ 2 * (μ a * ⟪R a e, e⟫) := fun a => by
      change μ a * ⟪h ^ 2 • R a e, e⟫ = _
      rw [real_inner_smul_left]; ring
    simp only [k]
    rw [← mul_sum, T.unb]
    simp only [mul_sum]
    exact sum_congr rfl fun a _ => by ring

theorem sum_pp_fst (T : Half μ R v h) (f : Ω → ℝ) : ∑ b : Ω × Ω, pp μ b * f b.1 = ∑ a, μ a * f a := by
  simp only [pp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have : ∀ a', μ a * μ a' * f a = μ a * f a * μ a' := fun a' => by ring
  simp only [this]; rw [← mul_sum, T.p1, mul_one]

theorem sum_pp_snd (T : Half μ R v h) (f : Ω → ℝ) : ∑ b : Ω × Ω, pp μ b * f b.2 = ∑ a, μ a * f a := by
  simp only [pp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have : ∀ a', μ a' * μ a * f a = μ a * f a * μ a' := fun a' => by ring
  simp only [this]; rw [← mul_sum, T.p1, mul_one]

/-- The mean square of the average of two independent errors of mean zero. -/
theorem half_noise {u : Ω → E} (p1 : ∑ a, μ a = 1) (hu : ∑ a, μ a • u a = 0) :
    ∑ b, pp μ b * ‖nv u b‖ ^ 2 = 1 / 2 * ∑ a, μ a * ‖u a‖ ^ 2 := by
  have k : ∀ a a', pp μ (a, a') * ‖nv u (a, a')‖ ^ 2 = 1 / 4 * (μ a * ‖u a‖ ^ 2) * μ a' + 1 / 4 * μ a * (μ a' * ‖u a'‖ ^ 2) +
      1 / 2 * ⟪μ a • u a, μ a' • u a'⟫ := fun a a' => by
    simp only [pp, nv]
    rw [norm_smul, mul_pow, norm_add_sq_real, norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  rw [Fintype.sum_prod_type]
  simp only [k, sum_add_distrib, ← mul_sum, ← inner_sum, hu, inner_zero_right, mul_zero, add_zero, p1, mul_one, sum_const_zero]
  rw [← sum_mul, ← mul_sum, p1]; ring

variable {S : Ω → E → E →L[ℝ] E} {w : Ω → E → E} {A₀ : E →L[ℝ] E} {χ Ls ℓ : ℝ}

/-- The change of the damping of one batch between two positions. -/
theorem Kx_lip (T : ∀ x, Half μ (fun a => S a x) (fun a => w a x) 1) (ω0 : 0 < ω) (h : ℝ) (b : Ω × Ω) (x y v : E) :
    ‖Kx ω S h b x v - Kx ω S h b y v‖ ^ 2 ≤
      ((1 / 2 + ω / 8) * h ^ 2) ^ 2 * (1 / 2 * (hs (S b.1 x - S b.1 y) + hs (S b.2 x - S b.2 y))) * ‖v‖ ^ 2 := by
  have P := fun x => (half_scale (T x) h).pair ω0
  have sy : ∀ x a u u', ⟪(h ^ 2 • S a x) u, u'⟫ = ⟪u, (h ^ 2 • S a x) u'⟫ := fun x a => (half_scale (T x) h).sym a
  have c : ∀ a u, ‖cutm ω (h ^ 2 • S a x) u - cutm ω (h ^ 2 • S a y) u‖ ≤ h ^ 2 * √(hs (S a x - S a y)) * ‖u‖ := fun a u => by
    refine le_of_sq_le_sq ?_ (by positivity)
    have s1 : ∀ x' y', ⟪(cutm ω (h ^ 2 • S a x) - cutm ω (h ^ 2 • S a y)) x', y'⟫ =
        ⟪x', (cutm ω (h ^ 2 • S a x) - cutm ω (h ^ 2 • S a y)) y'⟫ := fun x' y' => by
      change ⟪cutm ω _ x' - cutm ω _ x', y'⟫ = ⟪x', cutm ω _ y' - cutm ω _ y'⟫
      rw [inner_sub_left, inner_sub_right, cutm, cutm, diag_sym, diag_sym]
    have e : h ^ 2 • S a x - h ^ 2 • S a y = h ^ 2 • (S a x - S a y) := (smul_sub _ _ _).symm
    have k := (le_hs s1 u).trans (mul_le_mul_of_nonneg_right (hs_cut (ω := ω) (sy x a) (sy y a)) (sq_nonneg _))
    rw [e, hs_smul] at k
    calc _ ≤ _ := k
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (hs_nonneg _)]
  have g : ∀ x u, ‖cutm ω (h ^ 2 • S b.1 x) u - cutm ω (h ^ 2 • S b.2 x) u‖ ≤ ω * ‖u‖ := fun x u => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]; exact (P x).gap b u
  have m := Xm_lip (c b.1) (c b.2) (g x) (g y) ω0.le (by positivity) (by positivity) v
  have e0 : Kx ω S h b x v - Kx ω S h b y v = (-(1 / 2) : ℝ) • (Xm (cutm ω (h ^ 2 • S b.1 x)) (cutm ω (h ^ 2 • S b.2 x)) v -
      Xm (cutm ω (h ^ 2 • S b.1 y)) (cutm ω (h ^ 2 • S b.2 y)) v) := by
    change (v - (1 / 2 : ℝ) • Xm _ _ v) - (v - (1 / 2 : ℝ) • Xm _ _ v) = _
    module
  rw [e0, norm_smul, mul_pow, norm_eq_abs, sq_abs]
  obtain ⟨a1, h1⟩ : ∃ a, a = hs (S b.1 x - S b.1 y) := ⟨_, rfl⟩
  obtain ⟨a2, h2⟩ : ∃ a, a = hs (S b.2 x - S b.2 y) := ⟨_, rfl⟩
  have a10 : 0 ≤ a1 := h1 ▸ hs_nonneg _
  have a20 : 0 ≤ a2 := h2 ▸ hs_nonneg _
  rw [← h1, ← h2] at m ⊢
  have q : (√a1 + √a2) ^ 2 ≤ 2 * (a1 + a2) := by
    nlinarith [Real.sq_sqrt a10, Real.sq_sqrt a20, sq_nonneg (√a1 - √a2)]
  calc _ ≤ (-(1 / 2)) ^ 2 * ((1 / 2 + ω / 8) * (h ^ 2 * √a1 + h ^ 2 * √a2) * ‖v‖) ^ 2 := by gcongr
    _ = 1 / 4 * ((1 / 2 + ω / 8) * h ^ 2) ^ 2 * ‖v‖ ^ 2 * (√a1 + √a2) ^ 2 := by ring
    _ ≤ 1 / 4 * ((1 / 2 + ω / 8) * h ^ 2) ^ 2 * ‖v‖ ^ 2 * (2 * (a1 + a2)) := by gcongr
    _ = _ := by ring

/-- **The damping from two halves satisfies the conditions of the contraction.** `1 - A₀ / 2` is the reference for the mean damping, `Ls`
is the Lipschitz constant of the estimate of a half in the position, for the sum of the squares of the entries, and `2 ℓ²` the one of the
error of a half. -/
theorem dmp (T : ∀ x, Half μ (fun a => S a x) (fun a => w a x) 1) (ω0 : 0 < ω) (ω2 : ω + ω ^ 2 / 16 ≤ 2)
    (sA : ∀ x y, ⟪A₀ x, y⟫ = ⟪x, A₀ y⟫) (χ0 : 0 ≤ χ) (Ls0 : 0 ≤ Ls)
    (hA : ∀ x e, ‖XM (pp μ) (fun b => cutm ω (h ^ 2 • S b.1 x)) (fun b => cutm ω (h ^ 2 • S b.2 x)) e - A₀ e‖ ≤ 2 * χ * ‖e‖)
    (hS : ∀ x y, ∑ a, μ a * hs (S a x - S a y) ≤ Ls ^ 2 * ‖x - y‖ ^ 2)
    (hw : ∀ x y, ∑ a, μ a * ‖w a x - w a y‖ ^ 2 ≤ 2 * ℓ ^ 2 * ‖x - y‖ ^ 2) :
    Dmp (pp μ) (eb A₀) (fun i => 1 - ev A₀ i / 2) (fun b x => nv (fun a => w a x) b) (fun b x => Kx ω S h b x) χ
      ((1 / 2 + ω / 8) * h ^ 2 * Ls) ℓ := by
  have P := fun x => (half_scale (T x) h).pair ω0
  have p0 : ∀ b, 0 ≤ pp μ b := (P 0).p0
  exact
    { p0 := p0
      p1 := (P 0).p1
      χ0 := χ0
      L0 := by positivity
      mean := fun x => (T x).noise_mean
      firm := fun x v => by
        rw [sum_inner]
        refine sum_le_sum fun b _ => ?_
        rw [real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left (firm_one (P x) ω2 b v) (p0 b)
      bar := fun x v => by
        have e1 : ∑ b, pp μ b • Kx ω S h b x v = v - (1 / 2 : ℝ) •
            XM (pp μ) (fun b => cutm ω (h ^ 2 • S b.1 x)) (fun b => cutm ω (h ^ 2 • S b.2 x)) v := by
          have k : ∀ b, pp μ b • Kx ω S h b x v = pp μ b • v - (1 / 2 : ℝ) • (pp μ b • Xm (cutm ω (h ^ 2 • S b.1 x))
              (cutm ω (h ^ 2 • S b.2 x)) v) := fun b => by
            change pp μ b • (v - (1 / 2 : ℝ) • Xm (cutm ω (h ^ 2 • S b.1 x)) (cutm ω (h ^ 2 • S b.2 x)) v) = _
            module
          simp only [k]
          rw [sum_sub_distrib, ← sum_smul, (P x).p1, one_smul, ← smul_sum, XM_apply]
        have e2 : Kd (eb A₀) (fun i => 1 - ev A₀ i / 2) v = v - (1 / 2 : ℝ) • A₀ v := by
          have k1 := one_sub (eb A₀) (fun i => 1 - ev A₀ i / 2) v
          have k2 : (fun i => 2 * (1 - (1 - ev A₀ i / 2))) = ev A₀ := funext fun i => by ring
          rw [k2, spec sA, diag_apply] at k1
          exact k1
        have e3 : ∀ X : E, v - (1 / 2 : ℝ) • X - (v - (1 / 2 : ℝ) • A₀ v) = (-(1 / 2) : ℝ) • (X - A₀ v) := fun X => by module
        rw [e1, e2, e3, norm_smul, norm_eq_abs, abs_of_neg (by norm_num)]
        have := hA x v
        linarith
      lipK := fun x y v => by
        refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (Kx_lip T ω0 h b x y v) (p0 b)).trans ?_
        have k : ∀ b : Ω × Ω, pp μ b * (((1 / 2 + ω / 8) * h ^ 2) ^ 2 * (1 / 2 * (hs (S b.1 x - S b.1 y) + hs (S b.2 x - S b.2 y))) *
            ‖v‖ ^ 2) = ((1 / 2 + ω / 8) * h ^ 2) ^ 2 * ‖v‖ ^ 2 * (1 / 2) * (pp μ b * hs (S b.1 x - S b.1 y)) +
              ((1 / 2 + ω / 8) * h ^ 2) ^ 2 * ‖v‖ ^ 2 * (1 / 2) * (pp μ b * hs (S b.2 x - S b.2 y)) := fun b => by ring
        simp only [k]
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_pp_fst (T 0) fun a => hs (S a x - S a y), sum_pp_snd (T 0) fun a => hs (S a x - S a y)]
        calc _ = ((1 / 2 + ω / 8) * h ^ 2) ^ 2 * ‖v‖ ^ 2 * ∑ a, μ a * hs (S a x - S a y) := by ring
          _ ≤ ((1 / 2 + ω / 8) * h ^ 2) ^ 2 * ‖v‖ ^ 2 * (Ls ^ 2 * ‖x - y‖ ^ 2) := by gcongr; exact hS x y
          _ = _ := by ring
      lipn := fun x y => by
        have k : ∀ b, nv (fun a => w a x) b - nv (fun a => w a y) b = nv (fun a => w a x - w a y) b := fun b => by
          simp only [nv]; module
        have m : ∑ a, μ a • (w a x - w a y) = 0 := by
          simp only [smul_sub, sum_sub_distrib]; rw [(T x).hv, (T y).hv, sub_zero]
        simp only [k]
        rw [half_noise (T x).p1 m]
        have := hw x y
        linarith }

/-- The reference damping satisfies the conditions on the parameters. -/
theorem par {c θ κ₀ : ℝ} (c0 : 0 ≤ c) (c1 : c < 1) (θ0 : 0 < θ) (sA : ∀ x y, ⟪A₀ x, y⟫ = ⟪x, A₀ y⟫) (A0 : ∀ e, 0 ≤ ⟪A₀ e, e⟫)
    (κ0 : 0 ≤ κ₀) (hA : ∀ e, ⟪A₀ e, e⟫ ≤ 2 * (1 - κ₀) * ‖e‖ ^ 2) : Par c θ κ₀ 1 (fun i => 1 - ev A₀ i / 2) where
  c0 := c0
  c1 := c1.le
  θ0 := θ0
  κ0 := κ0
  lo := fun i => by
    have := hA (eb A₀ i)
    rw [← ev_form sA, (eb A₀).orthonormal.1 i] at this
    linarith
  hi := fun i => by have := ev_nonneg sA A0 i; linarith
  κ1 := le_rfl
  gap := by linarith

end halves

end RTS.RateCut
