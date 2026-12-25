import RTS.Directional.StepRule.FourthMomentConstant
import RTS.Directional.StepRule.ThermostatFactors

/-!
# The unbiased estimate of the squared covariance (paper: `eq:factors`)

`Zh` is the covariance estimate from one batch of `B = card J` independent draws with mean `Z`, and `m = B - 1`. `trace_form`
computes `E tr(A) A[e]` for the matrix `A` of the squared deviations from the batch mean, for every law of the scores. If the
scores have the fourth moments of a Gaussian, `unbiased` shows that `Zh² - Zh tr(Zh) / m` has the mean `(1 + 1/m - 2/m²) Z²`.
`squared` is the consequence for the factors of `eq:factors` before the cut: their squares average to `(1 - Z/2)²`. `exists_law`
gives such a law on finitely many points for every covariance matrix.
-/

open Real Finset
open scoped RealInnerProductSpace

namespace RTS.FactorUnbiased

open BatchVar KappaGauss

section sums

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] {w : ι → ℝ} {ξ : ι → E}

/-- The sum over all pairs of different draws. -/
def off (f : ι → ι → ℝ) (β : J → ι) : ℝ := ∑ i, ∑ j, if i = j then 0 else f (β i) (β j)

omit [Fintype ι] in
theorem sum_split (g : J → ℝ) (i : J) : ∑ j, g j = g i + ∑ j, if i = j then 0 else g j := by
  have : ∀ j, g j = (if i = j then g j else 0) + if i = j then 0 else g j := fun j => by split_ifs <;> simp
  rw [sum_congr rfl fun j _ => this j, sum_add_distrib, sum_ite_eq, if_pos (mem_univ i)]

omit [Fintype ι] in
/-- The squared deviations from the batch mean. -/
theorem dev_norm (hN : 1 ≤ Fintype.card J) (β : J → ι) : ∑ j, ‖ξ (β j) - av ξ β‖ ^ 2 =
    ((Fintype.card J - 1) * ∑ j, ‖ξ (β j)‖ ^ 2 - off (fun x y => ⟪ξ x, ξ y⟫) β) / Fintype.card J := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
                                           linarith
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, ξ (β j) := ⟨_, rfl⟩
  have q : ‖S‖ ^ 2 = ∑ j, ‖ξ (β j)‖ ^ 2 + off (fun x y => ⟪ξ x, ξ y⟫) β := by
    rw [← real_inner_self_eq_norm_sq, hS, sum_inner, off, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum, sum_split _ i, real_inner_self_eq_norm_sq]
  have a : ∀ j, ‖ξ (β j) - av ξ β‖ ^ 2 = ‖ξ (β j)‖ ^ 2 - 2 * (Fintype.card J : ℝ)⁻¹ * ⟪ξ (β j), S⟫ +
      ((Fintype.card J : ℝ)⁻¹) ^ 2 * ‖S‖ ^ 2 := fun j => by
    rw [norm_sub_sq_real, av, ← hS, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
  simp only [a, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [← sum_inner, ← hS, real_inner_self_eq_norm_sq, q]
  field_simp; ring

/-- Pairs of sums over the draws. -/
theorem both (w1 : ∑ i, w i = 1) (f g : ι → ℝ) : Ex w (fun β : J → ι => (∑ i, f (β i)) * ∑ j, g (β j)) =
    Fintype.card J * ∑ x, w x * (f x * g x) + Fintype.card J * (Fintype.card J - 1) * ((∑ x, w x * f x) * ∑ x, w x * g x) := by
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ x, w x * f x := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ x, w x * g x := ⟨_, rfl⟩
  rw [← hP, ← hQ]
  simp only [sum_mul_sum, Ex_sum]
  have k : ∀ i j : J, Ex w (fun β : J → ι => f (β i) * g (β j)) = P * Q +
      if i = j then ∑ x, w x * (f x * g x) - P * Q else 0 := fun i j => by
    split_ifs with ij
    · subst ij
      rw [Ex_single w1 i fun x => f x * g x]; ring
    · rw [Ex_pair w1 ij fun x y => f x * g y, hP, hQ, sum_mul_sum, add_zero]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
  simp only [k, sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **A product in which one draw appears once has mean zero**: a sum over the draws times a sum over the pairs. -/
theorem cross {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ζ : ι → F} (w1 : ∑ i, w i = 1)
    (hζ : ∑ x, w x • ζ x = 0) (f : ι → ℝ) :
    Ex w (fun β : J → ι => (∑ k, f (β k)) * off (fun x y => ⟪ζ x, ζ y⟫) β) = 0 := by
  have : ∀ β : J → ι, (∑ k, f (β k)) * off (fun x y => ⟪ζ x, ζ y⟫) β =
      ∑ k, ∑ i, ∑ j, if i = j then 0 else f (β k) * ⟪ζ (β i), ζ (β j)⟫ := fun β => by
    rw [off, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  simp only [this, Ex_sum]
  refine sum_eq_zero fun k _ => sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases ij : i = j
  · simp only [if_pos ij]; exact Ex_const w1 0
  simp only [if_neg ij]
  by_cases ki : k = i
  · subst ki
    have := iso (J := J) w1 hζ j (fun β => f (β k) • ζ (β k)) fun β x => by simp only [Function.update_of_ne ij]
    rw [← this]; congr 1; funext β; rw [real_inner_smul_right, real_inner_comm]
  · have := iso (J := J) w1 hζ i (fun β => f (β k) • ζ (β j)) fun β x => by
      simp only [Function.update_of_ne ki, Function.update_of_ne (Ne.symm ij)]
    rw [← this]; congr 1; funext β; rw [real_inner_smul_right]

/-- The product of the two sums over pairs. Only equal pairs remain. -/
theorem four (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (e : E) :
    Ex w (fun β : J → ι => off (fun x y => ⟪ξ x, ξ y⟫) β * off (fun x y => ⟪ξ x, e⟫ * ⟪ξ y, e⟫) β) =
      2 * (Fintype.card J * (Fintype.card J - 1)) * ‖Cv w ξ e‖ ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q, q = ‖Cv w ξ e‖ ^ 2 := ⟨_, rfl⟩
  rw [← hq]
  have : ∀ β : J → ι, off (fun x y => ⟪ξ x, ξ y⟫) β * off (fun x y => ⟪ξ x, e⟫ * ⟪ξ y, e⟫) β =
      ∑ i, ∑ j, ∑ k, ∑ l, if i = j then 0 else if k = l then 0 else
        ⟪ξ (β i), ξ (β j)⟫ * (⟪ξ (β k), e⟫ * ⟪ξ (β l), e⟫) := fun β => by
    rw [off, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [off, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by split_ifs <;> simp
  simp only [this, Ex_sum]
  have v : ∀ i j : J, i ≠ j → Ex w (fun β : J → ι => ⟪ξ (β i), ξ (β j)⟫ * (⟪ξ (β i), e⟫ * ⟪ξ (β j), e⟫)) = q := fun i j ij => by
    rw [Ex_pair w1 ij fun x y => ⟪ξ x, ξ y⟫ * (⟪ξ x, e⟫ * ⟪ξ y, e⟫), hq, ← real_inner_self_eq_norm_sq]
    conv_rhs => rw [Cv_apply, sum_inner]
    refine sum_congr rfl fun x _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left, inner_sum]
    simp only [mul_sum]
    exact sum_congr rfl fun y _ => by rw [real_inner_smul_right, real_inner_smul_right]; ring
  have key : ∀ i j k l : J, Ex w (fun β : J → ι => if i = j then 0 else if k = l then 0 else
      ⟪ξ (β i), ξ (β j)⟫ * (⟪ξ (β k), e⟫ * ⟪ξ (β l), e⟫)) =
      if i = j then 0 else ((if k = i then if l = j then q else 0 else 0) + if k = j then if l = i then q else 0 else 0) :=
        fun i j k l => by
    by_cases ij : i = j
    · simp only [if_pos ij]; exact Ex_const w1 0
    simp only [if_neg ij]
    by_cases kl : k = l
    · simp only [if_pos kl]
      rw [Ex_const w1 0]
      by_cases ki : k = i
      · have a : l ≠ j := fun h => ij (ki.symm.trans (kl.trans h))
        have b : k ≠ j := fun h => ij (ki.symm.trans h)
        simp [a, b]
      · have a : ¬ l = i := fun h => ki (kl.trans h)
        simp [ki, a]
    simp only [if_neg kl]
    by_cases ki : k = i
    · subst ki
      by_cases lj : l = j
      · subst lj; simp only [if_true, if_neg ij, add_zero]; exact v k l ij
      · simp only [if_true, if_neg lj, if_neg ij, add_zero]
        have := iso (J := J) w1 hξ l (fun β => (⟪ξ (β k), ξ (β j)⟫ * ⟪ξ (β k), e⟫) • e) fun β x => by
          simp only [Function.update_of_ne kl, Function.update_of_ne (Ne.symm lj)]
        rw [← this]; congr 1; funext β; rw [real_inner_smul_right]; ring
    · by_cases kj : k = j
      · subst kj
        by_cases li : l = i
        · subst li; simp only [if_true, if_neg ki, zero_add]
          rw [← v l k ij]; congr 1; funext β; ring
        · simp only [if_true, if_neg ki, if_neg li, zero_add]
          have := iso (J := J) w1 hξ l (fun β => (⟪ξ (β i), ξ (β k)⟫ * ⟪ξ (β k), e⟫) • e) fun β x => by
            simp only [Function.update_of_ne kl, Function.update_of_ne (Ne.symm li)]
          rw [← this]; congr 1; funext β; rw [real_inner_smul_right]; ring
      · simp only [if_neg ki, if_neg kj, add_zero]
        have := iso (J := J) w1 hξ k (fun β => (⟪ξ (β i), ξ (β j)⟫ * ⟪ξ (β l), e⟫) • e) fun β x => by
          simp only [Function.update_of_ne (Ne.symm ki), Function.update_of_ne (Ne.symm kj), Function.update_of_ne (Ne.symm kl)]
        rw [← this]; congr 1; funext β; rw [real_inner_smul_right]; ring
  simp only [key]
  have s : ∀ i j : J, ∑ k, ∑ l, (if i = j then 0 else ((if k = i then if l = j then q else 0 else 0) +
        if k = j then if l = i then q else 0 else 0)) = 2 * q - if i = j then 2 * q else 0 := fun i j => by
    by_cases ij : i = j
    · simp [ij]
    · simp only [if_neg ij, sum_add_distrib, sub_zero]
      rw [two_mul]
      congr 1
      · rw [sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]; simp
      · rw [sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]; simp
  simp only [s, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **The mean of `tr(A) A[e]`** for the squared deviations `A = ∑ (ε_j - n) (ε_j - n)ᵀ` from the batch mean, for every law of
the scores. -/
theorem trace_form (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 1 ≤ Fintype.card J) (e : E) :
    ∑ β : J → ι, pr w β * ((∑ j, ‖ξ (β j) - av ξ β‖ ^ 2) * ∑ j, ⟪ξ (β j) - av ξ β, e⟫ ^ 2) =
      (Fintype.card J - 1) / Fintype.card J * ((Fintype.card J - 1) * (∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) +
        (Fintype.card J - 1) * (tr w ξ * ⟪Cv w ξ e, e⟫)) + 2 * ‖Cv w ξ e‖ ^ 2) := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
                                           linarith
  have ip : ∀ a b : ℝ, ⟪a, b⟫ = a * b := fun a b => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have d : ∀ β : J → ι, ∑ j, ⟪ξ (β j) - av ξ β, e⟫ ^ 2 = ((Fintype.card J - 1) * ∑ j, ⟪ξ (β j), e⟫ ^ 2 -
      off (fun x y => ⟪ξ x, e⟫ * ⟪ξ y, e⟫) β) / Fintype.card J := fun β => by
    have k := dev_norm (ξ := fun x => ⟪ξ x, e⟫) hN β
    simp only [norm_eq_abs, sq_abs, ip] at k
    rw [← k]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_sub_left, av, av, real_inner_smul_left, sum_inner]; rfl
  have r : ∀ β : J → ι, (∑ j, ‖ξ (β j) - av ξ β‖ ^ 2) * ∑ j, ⟪ξ (β j) - av ξ β, e⟫ ^ 2 =
      ((Fintype.card J : ℝ)⁻¹) ^ 2 * ((Fintype.card J - 1) ^ 2 * ((∑ j, ‖ξ (β j)‖ ^ 2) * ∑ j, ⟪ξ (β j), e⟫ ^ 2) -
        (Fintype.card J - 1) * ((∑ j, ‖ξ (β j)‖ ^ 2) * off (fun x y => ⟪ξ x, e⟫ * ⟪ξ y, e⟫) β) -
        (Fintype.card J - 1) * ((∑ j, ⟪ξ (β j), e⟫ ^ 2) * off (fun x y => ⟪ξ x, ξ y⟫) β) +
        off (fun x y => ⟪ξ x, ξ y⟫) β * off (fun x y => ⟪ξ x, e⟫ * ⟪ξ y, e⟫) β) := fun β => by
    rw [d, dev_norm hN]; field_simp; ring
  have me : ∑ x, w x • ⟪ξ x, e⟫ = 0 := by
    have : ∑ x, w x • ⟪ξ x, e⟫ = ⟪∑ x, w x • ξ x, e⟫ := by
      rw [sum_inner]; exact sum_congr rfl fun x _ => by rw [real_inner_smul_left]; rfl
    rw [this, hξ, inner_zero_left]
  have c1 := cross (J := J) (ζ := fun x => ⟪ξ x, e⟫) w1 me fun x => ‖ξ x‖ ^ 2
  simp only [ip] at c1
  change Ex w _ = _
  simp only [r]
  rw [Ex_mul, Ex_add, Ex_sub, Ex_sub, Ex_mul, Ex_mul, Ex_mul, both w1 (fun x => ‖ξ x‖ ^ 2) fun x => ⟪ξ x, e⟫ ^ 2, c1,
    cross w1 hξ fun x => ⟪ξ x, e⟫ ^ 2, four w1 hξ e, Cv_form, tr]
  field_simp; ring

end sums

section factors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] {w : ι → ℝ} {ξ : ι → E}

/-- The trace of the batch estimate. -/
theorem trace_Zh (h : ℝ) (β : J → ι) : LinearMap.trace ℝ E (Zh ξ h β).toLinearMap =
    h ^ 2 / (Fintype.card J * (Fintype.card J - 1)) * ∑ j, ‖ξ (β j) - av ξ β‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  have : ∀ i, ⟪b i, (Zh ξ h β).toLinearMap (b i)⟫ =
      h ^ 2 / (Fintype.card J * (Fintype.card J - 1)) * ∑ j, ⟪ξ (β j) - av ξ β, b i⟫ ^ 2 := fun i => by
    rw [real_inner_comm]; exact Zh_form h β (b i)
  simp only [this]
  rw [← mul_sum, sum_comm]
  exact congrArg _ (sum_congr rfl fun j _ => b.sum_sq_inner_left _)

/-- **The unbiased estimate of `|Z e|²`.** The batch has `B = m + 1` independent draws, `Zh` is its covariance estimate with the
mean `Z = h² Σ₁ / B`, and the scores have the fourth moments of a Gaussian. -/
theorem unbiased (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hM : Matched w ξ) (hN : 2 ≤ Fintype.card J) (h : ℝ) (e : E)
    {m : ℝ} (hm : m = Fintype.card J - 1) :
    ∑ β : J → ι, pr w β * (‖Zh ξ h β e‖ ^ 2 - LinearMap.trace ℝ E (Zh ξ h β).toLinearMap * ⟪Zh ξ h β e, e⟫ / m) =
      (1 + 1 / m - 2 / m ^ 2) * ‖(h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e‖ ^ 2 := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  -- the first term
  have a : ∑ β : J → ι, pr w β * ‖Zh ξ h β e‖ ^ 2 =
      (h ^ 2 / Fintype.card J * tr w ξ * ⟪(h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e, e⟫ +
        ‖(h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e‖ ^ 2) / (Fintype.card J - 1) +
      ‖(h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e‖ ^ 2 := by
    rw [← matched_spread (J := J) w1 hξ hM hN h e]
    obtain ⟨z, hz⟩ : ∃ z, z = (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e := ⟨_, rfl⟩
    have mz := mean (J := J) w1 hξ hN h e
    rw [← hz] at mz ⊢
    have k : ∀ β : J → ι, pr w β * ‖Zh ξ h β e‖ ^ 2 = pr w β * ‖Zh ξ h β e - z‖ ^ 2 + 2 * ⟪pr w β • Zh ξ h β e, z⟫ -
        pr w β * ‖z‖ ^ 2 := fun β => by
      rw [norm_sub_sq_real, real_inner_smul_left]; ring
    simp only [k, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [← sum_inner, mz, ← sum_mul, pr_sum w1, real_inner_self_eq_norm_sq]; ring
  -- the second term
  have b : ∑ β : J → ι, pr w β * (LinearMap.trace ℝ E (Zh ξ h β).toLinearMap * ⟪Zh ξ h β e, e⟫) =
      (h ^ 2 / (Fintype.card J * (Fintype.card J - 1))) ^ 2 * ((Fintype.card J - 1) ^ 2 * (tr w ξ * ⟪Cv w ξ e, e⟫) +
        2 * (Fintype.card J - 1) * ‖Cv w ξ e‖ ^ 2) := by
    have k : ∀ β : J → ι, pr w β * (LinearMap.trace ℝ E (Zh ξ h β).toLinearMap * ⟪Zh ξ h β e, e⟫) =
        (h ^ 2 / (Fintype.card J * (Fintype.card J - 1))) ^ 2 *
          (pr w β * ((∑ j, ‖ξ (β j) - av ξ β‖ ^ 2) * ∑ j, ⟪ξ (β j) - av ξ β, e⟫ ^ 2)) := fun β => by
      rw [trace_Zh, Zh_form]; ring
    simp only [k]
    rw [← mul_sum, trace_form w1 hξ (by omega) e, hM e]
    congr 1
    field_simp; ring
  have k : ∀ β : J → ι, pr w β * (‖Zh ξ h β e‖ ^ 2 - LinearMap.trace ℝ E (Zh ξ h β).toLinearMap * ⟪Zh ξ h β e, e⟫ / m) =
      pr w β * ‖Zh ξ h β e‖ ^ 2 - m⁻¹ * (pr w β * (LinearMap.trace ℝ E (Zh ξ h β).toLinearMap * ⟪Zh ξ h β e, e⟫)) :=
    fun β => by ring
  simp only [k, sum_sub_distrib, ← mul_sum]
  rw [a, b, hm, real_inner_smul_left, norm_smul, mul_pow, norm_eq_abs, sq_abs]
  field_simp; ring

/-- **The squares of the factors average to the square of the exact factor.** The matrix with the eigenvectors of `Zh` and the
eigenvalues `f_i²` of `eq:factors`, without the cut, has the mean `(1 - Z / 2)²`. -/
theorem squared (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hM : Matched w ξ) (hN : 3 ≤ Fintype.card J) (h : ℝ) (e : E)
    {m : ℝ} (hm : m = Fintype.card J - 1) :
    ∑ β : J → ι, pr w β * ⟪e - Zh ξ h β e + (1 / (4 * (1 + 1 / m - 2 / m ^ 2))) • (Zh ξ h β (Zh ξ h β e) -
        (LinearMap.trace ℝ E (Zh ξ h β).toLinearMap / m) • Zh ξ h β e), e⟫ =
      ‖e - (1 / 2 : ℝ) • (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e‖ ^ 2 := by
  have N3 : (3 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have m2 : 2 ≤ m := by rw [hm]; linarith
  have m0 : 0 < m := by linarith
  have c0 : 0 < 1 + 1 / m - 2 / m ^ 2 := by
    have : 1 + 1 / m - 2 / m ^ 2 = (m ^ 2 + m - 2) / m ^ 2 := by field_simp
    rw [this]; exact div_pos (by nlinarith) (by positivity)
  have u := unbiased (J := J) w1 hξ hM (by omega) h e hm
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + 1 / m - 2 / m ^ 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e := ⟨_, rfl⟩
  have mz := mean (J := J) w1 hξ (by omega : 2 ≤ Fintype.card J) h e
  rw [← hc] at c0 u ⊢
  rw [← hz] at mz u ⊢
  have k : ∀ β : J → ι, pr w β * ⟪e - Zh ξ h β e + (1 / (4 * c)) • (Zh ξ h β (Zh ξ h β e) -
      (LinearMap.trace ℝ E (Zh ξ h β).toLinearMap / m) • Zh ξ h β e), e⟫ = pr w β * ‖e‖ ^ 2 - ⟪pr w β • Zh ξ h β e, e⟫ +
      1 / (4 * c) * (pr w β * (‖Zh ξ h β e‖ ^ 2 - LinearMap.trace ℝ E (Zh ξ h β).toLinearMap * ⟪Zh ξ h β e, e⟫ / m)) :=
        fun β => by
    rw [inner_add_left, inner_sub_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left, Zh_sym h β (Zh ξ h β e) e,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_smul_left]
    ring
  simp only [k, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  rw [← sum_inner, mz, pr_sum w1, u, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs,
    real_inner_comm z e]
  field_simp; ring

end factors

/-! ### Laws with the fourth moments of a Gaussian -/

section law

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The values `0` and `± √3`. -/
noncomputable def val : Fin 3 → ℝ := ![0, √3, -√3]

/-- Their probabilities. The first five moments are those of `N(0, 1)`. -/
noncomputable def prb : Fin 3 → ℝ := ![2 / 3, 1 / 6, 1 / 6]

theorem prb_nonneg (i : Fin 3) : 0 ≤ prb i := by fin_cases i <;> norm_num [prb]

theorem prb_sum : ∑ i, prb i = 1 := by simp only [prb, Fin.sum_univ_three]; norm_num

theorem val_one : ∑ i, prb i * val i = 0 := by simp only [prb, val, Fin.sum_univ_three]; norm_num

theorem val_two : ∑ i, prb i * val i ^ 2 = 1 := by
  have : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  simp only [prb, val, Fin.sum_univ_three]; norm_num

theorem val_four : ∑ i, prb i * val i ^ 4 = 3 := by
  have : √3 ^ 4 = 9 := by
    have := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    calc √3 ^ 4 = (√3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [this]; norm_num
  simp only [prb, val, Fin.sum_univ_three]
  norm_num [this]

theorem two (k l : n) : Ex prb (fun β : n → Fin 3 => val (β k) * val (β l)) = if k = l then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [Ex_single prb_sum k fun x => val x * val x, ← val_two]
    exact sum_congr rfl fun x _ => by ring
  · rw [Ex_pair prb_sum h fun x y => val x * val y]
    have : ∀ x, ∑ y, prb y * (val x * val y) = val x * ∑ y, prb y * val y := fun x => by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    simp only [this, val_one, mul_zero, sum_const_zero]

theorem three (i k l : n) : Ex prb (fun β : n → Fin 3 => val (β i) ^ 2 * (val (β k) * val (β l))) =
    if k = l then (if i = k then 3 else 1) else 0 := by
  have ip : ∀ a b : ℝ, ⟪a, b⟫ = a * b := fun a b => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have z : ∑ x, prb x • val x = 0 := val_one
  split_ifs with h h2
  · subst h; subst h2
    rw [Ex_single prb_sum i fun x => val x ^ 2 * (val x * val x), ← val_four]
    exact sum_congr rfl fun x _ => by ring
  · subst h
    rw [Ex_pair prb_sum h2 fun x y => val x ^ 2 * (val y * val y)]
    have : ∀ x, ∑ y, prb y * (val x ^ 2 * (val y * val y)) = val x ^ 2 * ∑ y, prb y * val y ^ 2 := fun x => by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    simp only [this, val_two, mul_one]
  · by_cases ik : i = k
    · subst ik
      have := iso (J := n) prb_sum z l (fun β => val (β i) ^ 2 * val (β i)) fun β x => by simp only [Function.update_of_ne h]
      rw [← this]; congr 1; funext β; rw [ip]; ring
    · have := iso (J := n) prb_sum z k (fun β => val (β i) ^ 2 * val (β l)) fun β x => by
        simp only [Function.update_of_ne ik, Function.update_of_ne (Ne.symm h)]
      rw [← this]; congr 1; funext β; rw [ip]; ring

/-- Independent coordinates with these values in the basis `b`, with the variances `l i`. -/
noncomputable def pt (b : OrthonormalBasis n ℝ E) (l : n → ℝ) (β : n → Fin 3) : E := ∑ i, (√(l i) * val (β i)) • b i

theorem pt_inner (b : OrthonormalBasis n ℝ E) (l : n → ℝ) (β : n → Fin 3) (e : E) :
    ⟪pt b l β, e⟫ = ∑ i, √(l i) * val (β i) * ⟪b i, e⟫ := by
  rw [pt, sum_inner]; exact sum_congr rfl fun i _ => real_inner_smul_left _ _ _

theorem pt_norm (b : OrthonormalBasis n ℝ E) {l : n → ℝ} (l0 : ∀ i, 0 ≤ l i) (β : n → Fin 3) :
    ‖pt b l β‖ ^ 2 = ∑ i, l i * val (β i) ^ 2 := by
  rw [← b.sum_sq_inner_right (pt b l β)]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, pt_inner]
  rw [sum_eq_single i (fun j _ hj => by rw [b.inner_eq_zero hj, mul_zero]) (by simp), real_inner_self_eq_norm_sq,
    b.orthonormal.1 i, one_pow, mul_one, mul_pow, sq_sqrt (l0 i)]

theorem pt_mean (b : OrthonormalBasis n ℝ E) (l : n → ℝ) : ∑ β, pr prb β • pt b l β = 0 := by
  refine ext_inner_right ℝ fun y => ?_
  rw [inner_zero_left, sum_inner]
  have k : ∀ β : n → Fin 3, ⟪pr prb β • pt b l β, y⟫ = pr prb β * ∑ i, √(l i) * ⟪b i, y⟫ * val (β i) := fun β => by
    rw [real_inner_smul_left, pt_inner]; exact congrArg _ (sum_congr rfl fun i _ => by ring)
  simp only [k]
  change Ex prb _ = 0
  rw [Ex_sum]
  exact sum_eq_zero fun i _ => by rw [Ex_mul, Ex_single prb_sum i, val_one, mul_zero]

theorem pt_cov (b : OrthonormalBasis n ℝ E) {l : n → ℝ} (l0 : ∀ i, 0 ≤ l i) (e : E) :
    Cv (pr prb) (pt b l) e = ∑ i, (l i * ⟪b i, e⟫) • b i := by
  refine ext_inner_right ℝ fun y => ?_
  rw [Cv_apply, sum_inner, sum_inner]
  have k : ∀ β : n → Fin 3, ⟪pr prb β • ⟪pt b l β, e⟫ • pt b l β, y⟫ =
      pr prb β * ∑ i, ∑ j, √(l i) * √(l j) * ⟪b i, e⟫ * ⟪b j, y⟫ * (val (β i) * val (β j)) := fun β => by
    rw [real_inner_smul_left, real_inner_smul_left, pt_inner, pt_inner, sum_mul_sum]
    exact congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
  simp only [k]
  change Ex prb _ = _
  simp only [Ex_sum, Ex_mul, two, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  exact sum_congr rfl fun i _ => by rw [mul_self_sqrt (l0 i), real_inner_smul_left]

/-- **These laws have the fourth moments of a Gaussian.** -/
theorem pt_matched (b : OrthonormalBasis n ℝ E) {l : n → ℝ} (l0 : ∀ i, 0 ≤ l i) : Matched (pr prb) (pt b l) := fun e => by
  have t : tr (pr prb) (pt b l) = ∑ i, l i := by
    unfold tr
    simp only [pt_norm b l0]
    change Ex prb _ = _
    rw [Ex_sum]
    exact sum_congr rfl fun i _ => by rw [Ex_mul, Ex_single prb_sum i fun x => val x ^ 2, val_two, mul_one]
  have c1 : ⟪Cv (pr prb) (pt b l) e, e⟫ = ∑ i, l i * ⟪b i, e⟫ ^ 2 := by
    rw [pt_cov b l0, sum_inner]; exact sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring
  have c2 : ‖Cv (pr prb) (pt b l) e‖ ^ 2 = ∑ i, (l i * ⟪b i, e⟫) ^ 2 := by
    rw [← b.sum_sq_inner_right]
    refine sum_congr rfl fun i _ => ?_
    rw [pt_cov b l0, inner_sum, sum_eq_single i (fun j _ hj => by rw [real_inner_smul_right, b.inner_eq_zero hj.symm, mul_zero])
      (by simp), real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  have k : ∀ β : n → Fin 3, pr prb β * (‖pt b l β‖ ^ 2 * ⟪pt b l β, e⟫ ^ 2) = pr prb β * ∑ i, ∑ j, ∑ k,
      l i * (√(l j) * √(l k) * ⟪b j, e⟫ * ⟪b k, e⟫) * (val (β i) ^ 2 * (val (β j) * val (β k))) := fun β => by
    rw [pt_norm b l0, pt_inner, sq (∑ i, _), sum_mul_sum, sum_mul]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp only [k]
  change Ex prb _ = _
  simp only [Ex_sum, Ex_mul, three, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [t, c1, c2, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have s : ∀ j, (if i = j then l i * (√(l j) * √(l j) * ⟪b j, e⟫ * ⟪b j, e⟫) * 3 else
      l i * (√(l j) * √(l j) * ⟪b j, e⟫ * ⟪b j, e⟫)) =
      l i * (l j * ⟪b j, e⟫ ^ 2) + if i = j then 2 * (l i * ⟪b i, e⟫) ^ 2 else 0 := fun j => by
    split_ifs with h
    · subst h; rw [mul_self_sqrt (l0 i)]; ring
    · rw [mul_self_sqrt (l0 j)]; ring
  simp only [s, sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum]

/-- **Every covariance matrix has such a law on finitely many points**, so the hypotheses of `unbiased` can hold. -/
theorem exists_law [FiniteDimensional ℝ E] {C : E →L[ℝ] E} (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (C0 : ∀ x, 0 ≤ ⟪C x, x⟫) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (ξ : ι → E), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • ξ i = 0 ∧
      (∀ e, Cv w ξ e = C e) ∧ Matched w ξ := by
  have l0 := AlgoTwo.ev_nonneg sC C0
  refine ⟨Fin (Module.finrank ℝ E) → Fin 3, inferInstance, pr prb, pt (AlgoTwo.eb C) (AlgoTwo.ev C), pr_nonneg prb_nonneg,
    pr_sum prb_sum, pt_mean _ _, fun e => ?_, pt_matched _ l0⟩
  rw [pt_cov _ l0, ← AlgoTwo.spec sC e, CutRule.diag_apply]

end law

end RTS.FactorUnbiased
