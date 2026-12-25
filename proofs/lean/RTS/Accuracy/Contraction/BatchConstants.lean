import RTS.Accuracy.Contraction.TwoHalvesContraction

/-!
# The constants of a batch (paper: `thm:contraction`, `alg:directional`)

A half of the batch has `J ≥ 2` independent draws. `ξ i x` is the error of the score of the `i`-th datum at the position `x`, bounded by
`nb`, with the Lipschitz constant `ℓd` in mean square. Then the error of the mean of a half has the constant `ℓd / √J`, and the estimate
of the covariance has the constant `nb ℓd / (J - 1)` for the sum of the squares of the entries.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.RateBatch

open AlgoTwo CutRule BatchVar RateForm RatePair RateCut

/-! ### The norm of the entries -/

section entries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The columns of a matrix. -/
noncomputable def col (A : E →L[ℝ] E) : PiLp 2 fun _ : Fin (Module.finrank ℝ E) => E :=
  WithLp.toLp 2 fun i => A (stdOrthonormalBasis ℝ E i)

theorem norm_col (A : E →L[ℝ] E) : ‖col A‖ ^ 2 = hs A := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

theorem col_add (A B : E →L[ℝ] E) : col (A + B) = col A + col B := rfl

theorem col_smul (c : ℝ) (A : E →L[ℝ] E) : col (c • A) = c • col A := rfl

theorem col_sum {α : Type*} (s : Finset α) (A : α → E →L[ℝ] E) : col (∑ j ∈ s, A j) = ∑ j ∈ s, col (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i; simp [col]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, col_add, ih]

theorem norm_col_one (a b : E) : ‖col ((innerSL ℝ a).smulRight b)‖ = ‖a‖ * ‖b‖ := by
  have h : ‖col ((innerSL ℝ a).smulRight b)‖ ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
    rw [norm_col, hs, mul_pow, ← pars_sq (stdOrthonormalBasis ℝ E) a, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    change ‖⟪a, stdOrthonormalBasis ℝ E i⟫ • b‖ ^ 2 = _
    rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, real_inner_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h

/-- The difference of two squares of vectors. -/
theorem norm_col_sub (a b : E) : ‖col ((innerSL ℝ a).smulRight a - (innerSL ℝ b).smulRight b)‖ ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
  have e : (innerSL ℝ a).smulRight a - (innerSL ℝ b).smulRight b =
      (innerSL ℝ a).smulRight (a - b) + (innerSL ℝ (a - b)).smulRight b := by
    ext x
    change ⟪a, x⟫ • a - ⟪b, x⟫ • b = ⟪a, x⟫ • (a - b) + ⟪a - b, x⟫ • b
    rw [inner_sub_left]; module
  rw [e, col_add]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_col_one, norm_col_one]; ring

end entries

section batch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ}

omit [DecidableEq J] [Fintype ι] [FiniteDimensional ℝ E] in
/-- The centered draws have a smaller total square. -/
theorem dev_le (hN : 1 ≤ Fintype.card J) (ζ : ι → E) (β : J → ι) : ∑ j, ‖ζ (β j) - av ζ β‖ ^ 2 ≤ ∑ j, ‖ζ (β j)‖ ^ 2 := by
  have N0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast hN
  have p1 : ∑ _j : J, (Fintype.card J : ℝ)⁻¹ = 1 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ N0.ne']
  have a := var_id p1 (fun j => ζ (β j)) (av ζ β) (by rw [av, smul_sum])
  rw [← mul_sum, ← mul_sum] at a
  have b := sq_nonneg ‖av ζ β‖
  have : (Fintype.card J : ℝ)⁻¹ * ∑ j, ‖ζ (β j) - av ζ β‖ ^ 2 ≤ (Fintype.card J : ℝ)⁻¹ * ∑ j, ‖ζ (β j)‖ ^ 2 := by linarith
  exact le_of_mul_le_mul_left this (inv_pos.mpr N0)

/-- The mean square of the error of the mean of the draws. -/
theorem av_sq (w1 : ∑ i, w i = 1) {ζ : ι → E} (hζ : ∑ i, w i • ζ i = 0) (hN : 1 ≤ Fintype.card J) :
    ∑ β : J → ι, pr w β * ‖av ζ β‖ ^ 2 = (Fintype.card J : ℝ)⁻¹ * ∑ i, w i * ‖ζ i‖ ^ 2 := by
  have a : ∀ β : J → ι, pr w β * ‖av ζ β‖ ^ 2 = ∑ k, pr w β * (1 * ⟪stdOrthonormalBasis ℝ E k, av ζ β⟫) ^ 2 := fun β => by
    rw [← pars_sq (stdOrthonormalBasis ℝ E), mul_sum]; simp only [one_mul]
  have b : ∀ i, w i * ‖ζ i‖ ^ 2 = ∑ k, w i * ⟪ζ i, stdOrthonormalBasis ℝ E k⟫ ^ 2 := fun i => by
    rw [← pars_sq (stdOrthonormalBasis ℝ E), mul_sum]; simp only [real_inner_comm]
  simp only [a, b]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset ι)), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← cov w1 hζ hN 1, real_inner_smul_left, Cv_form]; ring

variable {ξ : ι → E → E}

/-- The Lipschitz constant of the error of the mean of a half. -/
theorem av_lip (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 1 ≤ Fintype.card J) {ℓd : ℝ}
    (hξ : ∀ x y, ∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2 ≤ ℓd ^ 2 * ‖x - y‖ ^ 2) (x y : E) :
    ∑ β : J → ι, pr w β * ‖av (fun i => ξ i x) β - av (fun i => ξ i y) β‖ ^ 2 ≤ ℓd ^ 2 / Fintype.card J * ‖x - y‖ ^ 2 := by
  have k : ∀ β : J → ι, av (fun i => ξ i x) β - av (fun i => ξ i y) β = av (fun i => ξ i x - ξ i y) β := fun β => by
    simp only [av]; rw [← smul_sub, ← sum_sub_distrib]
  have m : ∑ i, w i • (ξ i x - ξ i y) = 0 := by simp only [smul_sub, sum_sub_distrib]; rw [m0, m0, sub_zero]
  simp only [k]
  rw [av_sq w1 m hN]
  calc _ ≤ (Fintype.card J : ℝ)⁻¹ * (ℓd ^ 2 * ‖x - y‖ ^ 2) := by gcongr; exact hξ x y
    _ = _ := by ring

omit [DecidableEq J] [Fintype ι] in
/-- The change of the estimate of one half between two positions. -/
theorem Rb_lip (hN : 2 ≤ Fintype.card J) {nb : ℝ} (nb0 : 0 ≤ nb) (hn : ∀ i x, ‖ξ i x‖ ≤ nb) (β : J → ι) (x y : E) :
    hs (CutSharp.Rb (fun i => ξ i x) 1 β - CutSharp.Rb (fun i => ξ i y) 1 β) ≤
      nb ^ 2 / (Fintype.card J * (Fintype.card J - 1) ^ 2) * ∑ j, ‖ξ (β j) x - ξ (β j) y‖ ^ 2 := by
  obtain ⟨N, hNN⟩ : ∃ N : ℝ, N = Fintype.card J := ⟨_, rfl⟩
  have N2 : (2 : ℝ) ≤ N := by rw [hNN]; exact_mod_cast hN
  have n1 : 0 < N - 1 := by linarith
  let d : E → J → E := fun x j => ξ (β j) x - av (fun i => ξ i x) β
  have e0 : ∀ x, CutSharp.Rb (fun i => ξ i x) 1 β = (1 / (2 * (N * (N - 1)))) • ∑ j, (innerSL ℝ (d x j)).smulRight (d x j) := fun x => by
    rw [CutSharp.Rb, Zh, smul_smul, ← hNN]; congr 1; field_simp
  have e1 : CutSharp.Rb (fun i => ξ i x) 1 β - CutSharp.Rb (fun i => ξ i y) 1 β =
      (1 / (2 * (N * (N - 1)))) • ∑ j, ((innerSL ℝ (d x j)).smulRight (d x j) - (innerSL ℝ (d y j)).smulRight (d y j)) := by
    rw [e0, e0, ← smul_sub, ← sum_sub_distrib]
  have a : ‖col (∑ j, ((innerSL ℝ (d x j)).smulRight (d x j) - (innerSL ℝ (d y j)).smulRight (d y j)))‖ ≤
      ∑ j, (‖d x j‖ + ‖d y j‖) * ‖d x j - d y j‖ := by
    rw [col_sum]; exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_col_sub _ _)
  have tot : ∀ x, ∑ j, ‖d x j‖ ^ 2 ≤ N * nb ^ 2 := fun x => by
    refine (dev_le (by omega) (fun i => ξ i x) β).trans ?_
    refine (sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hn (β j) x) 2).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, hNN]
  have b1 : ∑ j, (‖d x j‖ + ‖d y j‖) ^ 2 ≤ 4 * N * nb ^ 2 := by
    have : ∀ j, (‖d x j‖ + ‖d y j‖) ^ 2 ≤ 2 * ‖d x j‖ ^ 2 + 2 * ‖d y j‖ ^ 2 := fun j => by nlinarith [sq_nonneg (‖d x j‖ - ‖d y j‖)]
    refine (sum_le_sum fun j _ => this j).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith [tot x, tot y]
  have b2 : ∑ j, ‖d x j - d y j‖ ^ 2 ≤ ∑ j, ‖ξ (β j) x - ξ (β j) y‖ ^ 2 := by
    have : ∀ j, d x j - d y j = (fun i => ξ i x - ξ i y) (β j) - av (fun i => ξ i x - ξ i y) β := fun j => by
      simp only [d, av, sum_sub_distrib]; module
    simp only [this]; exact dev_le (by omega) (fun i => ξ i x - ξ i y) β
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ j, ‖ξ (β j) x - ξ (β j) y‖ ^ 2 := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have b3 : (∑ j, (‖d x j‖ + ‖d y j‖) * ‖d x j - d y j‖) ^ 2 ≤ 4 * N * nb ^ 2 * X := by
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [hX]
    exact mul_le_mul b1 b2 (by positivity) (by positivity)
  rw [← norm_col, e1, col_smul, norm_smul, mul_pow, norm_eq_abs, sq_abs, ← hNN, ← hX]
  calc _ ≤ (1 / (2 * (N * (N - 1)))) ^ 2 * (4 * N * nb ^ 2 * X) := by
        gcongr; exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans b3
    _ = _ := by field_simp; ring

/-- **The Lipschitz constant of the estimate of a half** for the sum of the squares of the entries. -/
theorem est_lip (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hN : 2 ≤ Fintype.card J) {nb ℓd : ℝ} (nb0 : 0 ≤ nb) (hn : ∀ i x, ‖ξ i x‖ ≤ nb)
    (hξ : ∀ x y, ∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2 ≤ ℓd ^ 2 * ‖x - y‖ ^ 2) (x y : E) :
    ∑ β : J → ι, pr w β * hs (CutSharp.Rb (fun i => ξ i x) 1 β - CutSharp.Rb (fun i => ξ i y) 1 β) ≤
      (nb * ℓd / (Fintype.card J - 1)) ^ 2 * ‖x - y‖ ^ 2 := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n1 : (0 : ℝ) < Fintype.card J - 1 := by linarith
  refine (sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (Rb_lip hN nb0 hn β x y) (pr_nonneg w0 β)).trans ?_
  have k : ∀ β : J → ι, pr w β * (nb ^ 2 / (Fintype.card J * (Fintype.card J - 1) ^ 2) * ∑ j, ‖ξ (β j) x - ξ (β j) y‖ ^ 2) =
      nb ^ 2 / (Fintype.card J * (Fintype.card J - 1) ^ 2) * (pr w β * ∑ j, ‖ξ (β j) x - ξ (β j) y‖ ^ 2) := fun β => by ring
  simp only [k]
  rw [← mul_sum]
  have e : ∑ β : J → ι, pr w β * ∑ j, ‖ξ (β j) x - ξ (β j) y‖ ^ 2 = Fintype.card J * ∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2 := by
    change Ex w (fun β : J → ι => ∑ j, ‖ξ (β j) x - ξ (β j) y‖ ^ 2) = _
    rw [Ex_sum, sum_congr rfl fun j _ => Ex_single w1 j fun i => ‖ξ i x - ξ i y‖ ^ 2, sum_const, card_univ, nsmul_eq_mul]
  rw [e]
  calc _ ≤ nb ^ 2 / (Fintype.card J * (Fintype.card J - 1) ^ 2) * (Fintype.card J * (ℓd ^ 2 * ‖x - y‖ ^ 2)) := by gcongr; exact hξ x y
    _ = _ := by field_simp

/-! ### Continuity -/

omit [DecidableEq J] [Fintype ι] [FiniteDimensional ℝ E] in
theorem av_cont (cξ : ∀ i, Continuous (ξ i)) (β : J → ι) : Continuous fun x => av (fun i => ξ i x) β :=
  (continuous_finsetSum _ fun j _ => cξ (β j)).const_smul _

omit [DecidableEq J] [Fintype ι] [FiniteDimensional ℝ E] in
theorem Rb_cont (cξ : ∀ i, Continuous (ξ i)) (β : J → ι) : Continuous fun x => CutSharp.Rb (fun i => ξ i x) 1 β := by
  have d : ∀ j, Continuous fun x => ξ (β j) x - av (fun i => ξ i x) β := fun j => (cξ _).sub (av_cont cξ β)
  have q : ∀ j, Continuous fun x => (innerSL ℝ (ξ (β j) x - av (fun i => ξ i x) β)).smulRight (ξ (β j) x - av (fun i => ξ i x) β) := fun j =>
    ((StrongDual.smulRightL ℝ E E).continuous.comp ((innerSL ℝ).continuous.comp (d j))).clm_apply (d j)
  have c1 : Continuous fun x => ∑ j, (innerSL ℝ (ξ (β j) x - av (fun i => ξ i x) β)).smulRight (ξ (β j) x - av (fun i => ξ i x) β) :=
    continuous_finsetSum _ fun j _ => q j
  exact (c1.const_smul ((1 : ℝ) ^ 2 / (Fintype.card J * (Fintype.card J - 1)))).const_smul (1 / 2 : ℝ)

end batch

section cont

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {S : Ω → E → E →L[ℝ] E} {w : Ω → E → E} {ω : ℝ}

/-- The damping of a batch is continuous in the position. -/
theorem Kx_cont (T : ∀ x, CutSharp.Half μ (fun a => S a x) (fun a => w a x) 1) (ω0 : 0 < ω) (cS : ∀ a, Continuous (S a)) (h : ℝ)
    (b : Ω × Ω) : Continuous fun x => CutSharp.Kx ω S h b x := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  let f : E → ℝ := fun x => √(((1 / 2 + ω / 8) * h ^ 2) ^ 2 * (1 / 2 * (hs (S b.1 x - S b.1 y) + hs (S b.2 x - S b.2 y))))
  have ch : ∀ a, Continuous fun x => hs (S a x - S a y) := fun a => by
    unfold hs
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((((cS a).sub continuous_const).clm_apply continuous_const).norm).pow 2
  have cf : Continuous f := (continuous_const.mul (continuous_const.mul ((ch _).add (ch _)))).sqrt
  have f0 : f y = 0 := by
    have : ∀ a, hs (S a y - S a y) = 0 := fun a => by rw [sub_self]; simp [hs]
    simp only [f, this]; simp
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (g := f) (fun x => ?_) ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    have h0 : 0 ≤ 1 / 2 * (hs (S b.1 x - S b.1 y) + hs (S b.2 x - S b.2 y)) := by
      have := hs_nonneg (S b.1 x - S b.1 y); have := hs_nonneg (S b.2 x - S b.2 y); positivity
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact Kx_lip T ω0 h b x y v
  · rw [← f0]; exact cf.tendsto y

end cont

end RTS.RateBatch
