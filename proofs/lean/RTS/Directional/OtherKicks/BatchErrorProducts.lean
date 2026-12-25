import RTS.Directional.OtherKicks.NormalErrors

/-!
# Means of products of the errors of a batch, for errors with any law

Paper: `lem:s-spread` in section `sec:s-halves` of the online appendix of the mini-batch paper. The statements of the lemma are in
`SpreadAnyErrors.lean`, and this file has the steps of its proof.

The errors `ε j` of the `n = |J| ≥ 2` data of a batch are independent with a common law `ν` on a Euclidean space (`batch J ν`). The law has mean
zero, the covariance `C` and finite fourth moments (`Errors ν C`), and nothing else is assumed. It can have infinitely many values and need not be
normal. The estimate is `Ẑ = h² / (n (n - 1)) ∑_j (ε_j - n̄)(ε_j - n̄)ᵀ` (`OtherKicks.Zhat`), and its mean is `Z = (h² / n) C`.

* `split`: `Ẑ e - Z e = (h² / n²) ∑_j Y_j - h² / (n² (n - 1)) W` with `Y_j = (ε_j · e) ε_j - C e` and `W = ∑_{i ≠ j} (ε_j · e) ε_i`.
* `errors_of_moments`: every law with mean zero and finite fourth moments has a covariance `C`.
* `once`: a product in which one error appears only once, through a factor of mean zero, has mean zero.
* `Errors.squares`, `Errors.cross`, `Errors.pairs`: the means of `|∑ Y_j|²`, of `(∑ Y_j) · W` and of `|W|²`.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.SpreadAnyErrors

open OtherKicks
open ConstFrictionMoments (HI)
open MidpointOrder (Gs)
open OneDatum (tr tr_form tr_smul)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type*} [Fintype J]

/-! ### The estimate as a sum of two parts -/

/-- The part of one error, `Y = (ε · e) ε - c` with `c = C e`. -/
def Y (c e x : E) : E := ⟪x, e⟫ • x - c

variable [DecidableEq J]

/-- The part of the pairs of different errors, `W = ∑_{i ≠ j} (ε_j · e) ε_i`. -/
def W (e : E) (ε : J → E) : E := ∑ i, ∑ j, if i = j then 0 else ⟪ε j, e⟫ • ε i

/-- **The two parts of the estimate.** -/
theorem split (hn : 2 ≤ Fintype.card J) (h : ℝ) (ε : J → E) (e c : E) : Zhat h ε e - (h ^ 2 / Fintype.card J : ℝ) • c =
    (h ^ 2 / Fintype.card J ^ 2 : ℝ) • ∑ j, Y c e (ε j) - (h ^ 2 / (Fintype.card J ^ 2 * (Fintype.card J - 1)) : ℝ) • W e ε := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hn
    linarith
  have h1 := BatchVar.split (w := fun _ : J => (0 : ℝ)) (ξ := ε) hn h (id : J → J) e
  have h2 : BatchVar.Zh ε h (id : J → J) e = Zhat h ε e := rfl
  have h3 : BatchVar.Cv (fun _ : J => (0 : ℝ)) ε e = 0 := by simp [BatchVar.Cv_apply]
  have h4 : BatchVar.Xx ε e (id : J → J) = W e ε := rfl
  have h5 : ∀ j, BatchVar.Y (fun _ : J => (0 : ℝ)) ε e (id j) = ⟪ε j, e⟫ • ε j := fun j => by rw [BatchVar.Y, h3, sub_zero, id]
  rw [h2, h3, h4, smul_zero, sub_zero] at h1
  simp only [h5] at h1
  have h6 : ∑ j, Y c e (ε j) = ∑ j, ⟪ε j, e⟫ • ε j - (Fintype.card J : ℝ) • c := by
    simp only [Y, sum_sub_distrib, sum_const, card_univ, Nat.cast_smul_eq_nsmul]
  have h7 : (h ^ 2 / Fintype.card J ^ 2 : ℝ) * Fintype.card J = h ^ 2 / Fintype.card J := by field_simp
  rw [h1, h6, smul_sub, smul_smul, h7]
  abel

/-! ### The law of one error -/

section law

variable [MeasurableSpace E]

/-- **The law `ν` of one error** in the lemma: mean zero, the covariance `C` and finite fourth moments. -/
structure Errors (ν : Measure E) (C : E →L[ℝ] E) : Prop where
  prob : IsProbabilityMeasure ν
  fourth : Integrable (fun x => ‖x‖ ^ 4) ν
  mean : ∫ x, x ∂ν = 0
  cov : ∀ e, ∫ x, ⟪x, e⟫ • x ∂ν = C e

variable [FiniteDimensional ℝ E] [BorelSpace E] {ν : Measure E} {C : E →L[ℝ] E}

theorem moment [IsProbabilityMeasure ν] (h4 : Integrable (fun x : E => ‖x‖ ^ 4) ν) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun x : E => ‖x‖ ^ k) ν := by
  refine ((integrable_const (1 : ℝ)).add h4).mono' (by fun_prop) (.of_forall fun x => ?_)
  change ‖‖x‖ ^ k‖ ≤ 1 + ‖x‖ ^ 4
  rw [Real.norm_of_nonneg (by positivity)]
  rcases le_total ‖x‖ 1 with a | a
  · linarith [pow_le_one₀ (norm_nonneg x) a (n := k), pow_nonneg (norm_nonneg x) 4]
  · linarith [pow_le_pow_right₀ a hk]

theorem square_integrable [IsProbabilityMeasure ν] (h4 : Integrable (fun x : E => ‖x‖ ^ 4) ν) (e : E) :
    Integrable (fun x : E => ⟪x, e⟫ • x) ν := by
  refine ((moment h4 (k := 2) (by norm_num)).mul_const ‖e‖).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_smul]
  calc _ ≤ ‖x‖ * ‖e‖ * ‖x‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = _ := by ring

/-- **Every law with mean zero and finite fourth moments has a covariance**, so the hypotheses are those of the lemma. -/
theorem errors_of_moments [IsProbabilityMeasure ν] (h4 : Integrable (fun x : E => ‖x‖ ^ 4) ν) (h0 : ∫ x, x ∂ν = 0) :
    ∃ C : E →L[ℝ] E, Errors ν C := by
  have i := square_integrable h4
  let T : E →ₗ[ℝ] E :=
    { toFun := fun e => ∫ x, ⟪x, e⟫ • x ∂ν
      map_add' := fun a b => by simp only [inner_add_right, add_smul]; exact integral_add (i a) (i b)
      map_smul' := fun r a => by simp only [real_inner_smul_right, mul_smul, RingHom.id_apply]; exact integral_smul r _ }
  exact ⟨LinearMap.toContinuousLinearMap T, inferInstance, h4, h0, fun e => rfl⟩

namespace Errors

/-- The covariance form. -/
theorem form (hν : Errors ν C) (e u : E) : HI ν (fun x => ⟪x, e⟫ * ⟪x, u⟫) ⟪C e, u⟫ := by
  have := hν.prob
  have i := square_integrable hν.fourth e
  have h1 : ∀ x, ⟪x, e⟫ * ⟪x, u⟫ = ⟪u, ⟪x, e⟫ • x⟫ := fun x => by rw [real_inner_smul_right, real_inner_comm x u]
  simp only [HI, h1]
  exact ⟨i.const_inner u, by rw [integral_inner i, hν.cov, real_inner_comm]⟩

/-- The mean of `|ε|²` is the trace of the covariance. -/
theorem total (hν : Errors ν C) : HI ν (fun x => ‖x‖ ^ 2) (tr C) :=
  (MidpointOrder.HI.sum univ fun i => hν.form (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)).congr
    (fun x => by rw [MidpointOrder.norm_expand]; exact sum_congr rfl fun i _ => by ring) (tr_form C).symm

theorem integrable (hν : Errors ν C) : Integrable (fun x : E => x) ν := by
  have := hν.prob
  exact (moment hν.fourth (k := 1) (by norm_num)).mono' (by fun_prop) (.of_forall fun x => (pow_one _).ge)

theorem third (hν : Errors ν C) : ErrorLaw ν := by
  have := hν.prob
  exact ⟨this, moment hν.fourth (by norm_num), hν.mean⟩

/-- The part `Y` has mean zero. -/
theorem Y_mean (hν : Errors ν C) (e : E) : Integrable (Y (C e) e) ν ∧ ∫ x, Y (C e) e x ∂ν = 0 := by
  have := hν.prob
  have i := square_integrable hν.fourth e
  refine ⟨i.sub (integrable_const _), ?_⟩
  simp only [Y]
  rw [integral_sub i (integrable_const _), hν.cov, integral_const]
  simp

/-- The mean of `|Y|²`. -/
theorem Y_square (hν : Errors ν C) (e : E) :
    HI ν (fun x => ‖Y (C e) e x‖ ^ 2) (∫ x, ‖x‖ ^ 2 * ⟪x, e⟫ ^ 2 ∂ν - ‖C e‖ ^ 2) := by
  have := hν.prob
  have i4 : Integrable (fun x => ‖x‖ ^ 2 * ⟪x, e⟫ ^ 2) ν := by
    refine (hν.fourth.mul_const (‖e‖ ^ 2)).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ ‖x‖ ^ 2 * (‖x‖ * ‖e‖) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = _ := by ring
  have h4 : HI ν (fun x => ‖x‖ ^ 2 * ⟪x, e⟫ ^ 2) (∫ x, ‖x‖ ^ 2 * ⟪x, e⟫ ^ 2 ∂ν) := ⟨i4, rfl⟩
  have h0 : HI ν (fun _ => ‖C e‖ ^ 2) (‖C e‖ ^ 2) := ⟨integrable_const _, by simp⟩
  refine ((h4.sub ((hν.form e (C e)).mul 2)).add h0).congr (fun x => ?_) ?_
  · rw [Y, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]; ring
  · rw [real_inner_self_eq_norm_sq]; ring

end Errors

/-! ### Means over a batch -/

/-- A function of one error. -/
theorem single [IsProbabilityMeasure ν] {f : E → ℝ} {v : ℝ} (hf : HI ν f v) (i : J) : HI (batch J ν) (fun ε => f (ε i)) v :=
  ⟨batch_integrable hf.1 i, (batch_integral hf.1.aestronglyMeasurable i).trans hf.2⟩

/-- **A product in which one error appears only once, through a factor `g` of mean zero, has mean zero.** -/
theorem once [IsProbabilityMeasure ν] {g : E → E} (hg : Integrable g ν ∧ ∫ x, g x ∂ν = 0) (i : J) {F : (J → E) → ℝ}
    (iF : Integrable F (batch J ν)) (u : (J → E) → E) (h : ∀ ε x, F (Function.update ε i x) = ⟪u ε, g x⟫) : HI (batch J ν) F 0 :=
  ⟨iF, integral_zero i iF fun ε => by simp only [h]; rw [integral_inner hg.1, hg.2, inner_zero_right]⟩

theorem inner_integrable {P Q : (J → E) → E} (hP : MemLp P 2 (batch J ν)) (hQ : MemLp Q 2 (batch J ν)) :
    Integrable (fun ε => ⟪P ε, Q ε⟫) (batch J ν) :=
  (hP.norm.integrable_mul hQ.norm).mono' (hP.aestronglyMeasurable.inner hQ.aestronglyMeasurable) (.of_forall fun _ => norm_inner_le_norm _ _)

namespace Errors

/-- The products `(ε_j · e) ε_i` have finite second moments. -/
theorem memLp_product (hν : Errors ν C) (e : E) (i j : J) : MemLp (fun ε : J → E => ⟪ε j, e⟫ • ε i) 2 (batch J ν) := by
  have := hν.prob
  have t : ∀ i : J, Integrable (fun ε : J → E => ‖ε i‖ ^ 4) (batch J ν) := fun i => batch_integrable (f := fun x : E => ‖x‖ ^ 4) hν.fourth i
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ((((t j).add (t i)).const_mul (‖e‖ ^ 2)).mono' (by fun_prop)
    (.of_forall fun ε => ?_))
  change ‖‖⟪ε j, e⟫ • ε i‖ ^ 2‖ ≤ ‖e‖ ^ 2 * (‖ε j‖ ^ 4 + ‖ε i‖ ^ 4)
  rw [Real.norm_of_nonneg (by positivity), norm_smul]
  calc _ ≤ (‖ε j‖ * ‖e‖ * ‖ε i‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)) 2
    _ = ‖e‖ ^ 2 * (‖ε j‖ ^ 2 * ‖ε i‖ ^ 2) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [sq_nonneg (‖ε j‖ ^ 2 - ‖ε i‖ ^ 2), pow_nonneg (norm_nonneg (ε j)) 4, pow_nonneg (norm_nonneg (ε i)) 4]

theorem memLp_Y (hν : Errors ν C) (e : E) (j : J) : MemLp (fun ε : J → E => Y (C e) e (ε j)) 2 (batch J ν) := by
  have := hν.prob
  exact (hν.memLp_product e j j).sub (memLp_const (C e))

/-- The parts `Y_j` are uncorrelated. -/
theorem squares (hν : Errors ν C) (e : E) : HI (batch J ν) (fun ε => ‖∑ j, Y (C e) e (ε j)‖ ^ 2)
    (Fintype.card J * (∫ x, ‖x‖ ^ 2 * ⟪x, e⟫ ^ 2 ∂ν - ‖C e‖ ^ 2)) := by
  have := hν.prob
  obtain ⟨q, hq⟩ : ∃ q, q = ∫ x, ‖x‖ ^ 2 * ⟪x, e⟫ ^ 2 ∂ν - ‖C e‖ ^ 2 := ⟨_, rfl⟩
  have k : ∀ i j : J, HI (batch J ν) (fun ε => ⟪Y (C e) e (ε i), Y (C e) e (ε j)⟫) (if i = j then q else 0) := fun i j => by
    by_cases ij : i = j
    · subst ij
      exact (single (hν.Y_square e) i).congr (fun ε => (real_inner_self_eq_norm_sq _).symm) (by simp [hq])
    · refine (once (hν.Y_mean e) i (inner_integrable (hν.memLp_Y e i) (hν.memLp_Y e j)) (fun ε => Y (C e) e (ε j)) fun ε x => ?_).congr
        (fun _ => rfl) (by simp [ij])
      simp only [Function.update_self, Function.update_of_ne (Ne.symm ij)]
      exact real_inner_comm _ _
  rw [← hq]
  refine (MidpointOrder.HI.sum univ fun i => MidpointOrder.HI.sum univ fun j => k i j).congr (fun ε => ?_) (by simp)
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  exact sum_congr rfl fun i _ => (inner_sum _ _ _).symm

/-- The parts `Y_j` and `W` are uncorrelated. -/
theorem cross (hν : Errors ν C) (e : E) : HI (batch J ν) (fun ε => ⟪∑ j, Y (C e) e (ε j), W e ε⟫) 0 := by
  have := hν.prob
  have k : ∀ j k l : J, HI (batch J ν) (fun ε => ⟪Y (C e) e (ε j), if k = l then 0 else ⟪ε l, e⟫ • ε k⟫) 0 := fun j k l => by
    by_cases kl : k = l
    · exact HI.congr (f := fun _ => (0 : ℝ)) (v := 0) ⟨integrable_const _, by simp⟩ (fun ε => by simp [kl]) rfl
    have I := inner_integrable (hν.memLp_Y e j) (hν.memLp_product e k l)
    refine HI.congr (f := fun ε : J → E => ⟪Y (C e) e (ε j), ⟪ε l, e⟫ • ε k⟫) (v := 0) ?_ (fun ε => by simp [kl]) rfl
    by_cases kj : k = j
    · have lj : l ≠ j := fun h => kl (kj.trans h.symm)
      refine once ⟨hν.integrable, hν.mean⟩ l I (fun ε => ⟪Y (C e) e (ε j), ε k⟫ • e) fun ε x => ?_
      simp only [Function.update_self, Function.update_of_ne lj.symm, Function.update_of_ne kl]
      rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm x e]; ring
    · refine once ⟨hν.integrable, hν.mean⟩ k I (fun ε => ⟪ε l, e⟫ • Y (C e) e (ε j)) fun ε x => ?_
      simp only [Function.update_self, Function.update_of_ne (Ne.symm kl), Function.update_of_ne (Ne.symm kj)]
      rw [real_inner_smul_right, real_inner_smul_left]
  refine (MidpointOrder.HI.sum univ fun j => MidpointOrder.HI.sum univ fun a => MidpointOrder.HI.sum univ fun b => k j a b).congr
    (fun ε => ?_) (by simp)
  rw [sum_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [W, inner_sum]
  exact sum_congr rfl fun a _ => (inner_sum _ _ _).symm

/-- **The mean of `|W|²`.** Only the terms with the same pair of errors remain. -/
theorem pairs (hν : Errors ν C) (e : E) : HI (batch J ν) (fun ε => ‖W e ε‖ ^ 2)
    (Fintype.card J * (Fintype.card J - 1) * (tr C * ⟪C e, e⟫ + ‖C e‖ ^ 2)) := by
  have := hν.prob
  have z : Integrable (fun x : E => x) ν ∧ ∫ x, x ∂ν = 0 := ⟨hν.integrable, hν.mean⟩
  have I : ∀ i j k l : J, Integrable (fun ε : J → E => ⟪⟪ε j, e⟫ • ε i, ⟪ε l, e⟫ • ε k⟫) (batch J ν) := fun i j k l =>
    inner_integrable (hν.memLp_product e i j) (hν.memLp_product e k l)
  have up := fun (ε : J → E) (i : J) (x : E) => Function.update_self i x ε
  -- the same pair in the same order
  have v1 : ∀ i j : J, i ≠ j → HI (batch J ν) (fun ε => ⟪⟪ε j, e⟫ • ε i, ⟪ε j, e⟫ • ε i⟫) (tr C * ⟪C e, e⟫) := fun i j ij => by
    have s := (single (hν.form e e) j).mul (tr C)
    have d := (I i j i j).sub s.1
    have d0 : ∫ ε, (⟪⟪ε j, e⟫ • ε i, ⟪ε j, e⟫ • ε i⟫ - tr C * (⟪ε j, e⟫ * ⟪ε j, e⟫)) ∂batch J ν = 0 := by
      refine integral_zero i d fun ε => ?_
      have a : ∀ x, ⟪⟪Function.update ε i x j, e⟫ • Function.update ε i x i, ⟪Function.update ε i x j, e⟫ • Function.update ε i x i⟫ -
          tr C * (⟪Function.update ε i x j, e⟫ * ⟪Function.update ε i x j, e⟫) = ⟪ε j, e⟫ * ⟪ε j, e⟫ * (‖x‖ ^ 2 - tr C) := fun x => by
        simp only [Function.update_self, Function.update_of_ne (Ne.symm ij)]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
      simp only [a]
      rw [integral_const_mul, integral_sub hν.total.1 (integrable_const _), hν.total.2]
      simp
    rw [integral_sub (I i j i j) s.1, s.2] at d0
    exact ⟨I i j i j, by linarith⟩
  -- the same pair in the other order
  have v2 : ∀ i j : J, i ≠ j → HI (batch J ν) (fun ε => ⟪⟪ε j, e⟫ • ε i, ⟪ε i, e⟫ • ε j⟫) (‖C e‖ ^ 2) := fun i j ij => by
    have s := single (hν.form e (C e)) j
    have d := (I i j j i).sub s.1
    have d0 : ∫ ε, (⟪⟪ε j, e⟫ • ε i, ⟪ε i, e⟫ • ε j⟫ - ⟪ε j, e⟫ * ⟪ε j, C e⟫) ∂batch J ν = 0 := by
      refine integral_zero i d fun ε => ?_
      have a : ∀ x, ⟪⟪Function.update ε i x j, e⟫ • Function.update ε i x i, ⟪Function.update ε i x i, e⟫ • Function.update ε i x j⟫ -
          ⟪Function.update ε i x j, e⟫ * ⟪Function.update ε i x j, C e⟫ = ⟪ε j, e⟫ * (⟪x, e⟫ * ⟪x, ε j⟫ - ⟪C e, ε j⟫) := fun x => by
        simp only [Function.update_self, Function.update_of_ne (Ne.symm ij)]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (C e) (ε j)]; ring
      simp only [a]
      rw [integral_const_mul, integral_sub (hν.form e (ε j)).1 (integrable_const _), (hν.form e (ε j)).2]
      simp
    rw [integral_sub (I i j j i) s.1, s.2, real_inner_self_eq_norm_sq] at d0
    exact ⟨I i j j i, by linarith⟩
  -- all products
  have key : ∀ i j k l : J, HI (batch J ν) (fun ε => ⟪if i = j then 0 else ⟪ε j, e⟫ • ε i, if k = l then 0 else ⟪ε l, e⟫ • ε k⟫)
      (if i = j then 0 else ((if k = i then if l = j then tr C * ⟪C e, e⟫ else 0 else 0) +
        if k = j then if l = i then ‖C e‖ ^ 2 else 0 else 0)) := fun i j k l => by
    have zero : HI (batch J ν) (fun _ => (0 : ℝ)) 0 := ⟨integrable_const _, by simp⟩
    by_cases ij : i = j
    · exact zero.congr (fun ε => by simp [ij]) (by simp [ij])
    by_cases kl : k = l
    · refine zero.congr (fun ε => by simp [kl]) ?_
      by_cases ki : k = i
      · have a : l ≠ j := fun h => ij (ki.symm.trans (kl.trans h))
        have b : k ≠ j := fun h => ij (ki.symm.trans h)
        simp [a, b]
      · have a : ¬ l = i := fun h => ki (kl.trans h)
        simp [ki, a]
    refine HI.congr (f := fun ε : J → E => ⟪⟪ε j, e⟫ • ε i, ⟪ε l, e⟫ • ε k⟫) ?_ (fun ε => by simp [ij, kl]) rfl
    by_cases ki : k = i
    · subst ki
      by_cases lj : l = j
      · subst lj; exact (v1 k l ij).congr (fun _ => rfl) (by simp [ij])
      · refine (once z j (I k j k l) (fun ε => (⟪ε l, e⟫ * ⟪ε k, ε k⟫) • e) fun ε x => ?_).congr (fun _ => rfl) (by simp [ij, lj])
        simp only [Function.update_self, Function.update_of_ne lj, Function.update_of_ne ij]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_comm x e]; ring
    · by_cases li : l = i
      · subst li
        by_cases kj : k = j
        · subst kj; exact (v2 l k ij).congr (fun _ => rfl) (by simp [ij, ki])
        · refine (once z j (I l j k l) (fun ε => (⟪ε l, e⟫ * ⟪ε l, ε k⟫) • e) fun ε x => ?_).congr (fun _ => rfl) (by simp [ki, kj])
          simp only [Function.update_self, Function.update_of_ne ij, Function.update_of_ne kj]
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_comm x e]; ring
      · refine (once z i (I i j k l) (fun ε => (⟪ε j, e⟫ * ⟪ε l, e⟫) • ε k) fun ε x => ?_).congr (fun _ => rfl) (by simp [ki, li])
        simp only [Function.update_self, Function.update_of_ne (Ne.symm ij), Function.update_of_ne li, Function.update_of_ne ki]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_comm x (ε k)]; ring
  refine (MidpointOrder.HI.sum univ fun i => MidpointOrder.HI.sum univ fun j => MidpointOrder.HI.sum univ fun k =>
    MidpointOrder.HI.sum univ fun l => key i j k l).congr (fun ε => ?_) ?_
  · rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [W]
    rw [sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    exact sum_congr rfl fun k _ => (inner_sum _ _ _).symm
  · have s : ∀ i j : J, ∑ k, ∑ l, (if i = j then 0 else ((if k = i then if l = j then tr C * ⟪C e, e⟫ else 0 else 0) +
        if k = j then if l = i then ‖C e‖ ^ 2 else 0 else 0)) =
        (tr C * ⟪C e, e⟫ + ‖C e‖ ^ 2) - if i = j then (tr C * ⟪C e, e⟫ + ‖C e‖ ^ 2) else 0 := fun i j => by
      by_cases ij : i = j
      · simp [ij]
      · simp only [ij, ite_false, sum_add_distrib, sub_zero]
        congr 1
        · rw [sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]; simp
        · rw [sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]; simp
    simp only [s, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
    ring

end Errors

end law

end RTS.SpreadAnyErrors
