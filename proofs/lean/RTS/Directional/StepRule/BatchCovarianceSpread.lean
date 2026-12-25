import RTS.Directional.NoiseLimit.NoiseLimitRule

/-!
# The spread of the batch covariance (paper: `thm:step-rule`)

A batch is `N` independent draws, with replacement, from a finite set of scores with errors `ξ` and weights `w`. `spread` computes the
mean square error of the batch covariance, and `rule` bounds it by the average of the largest eigenvalue over batches.
-/

open Finset
open scoped RealInnerProductSpace

namespace RTS.BatchVar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
variable {w : ι → ℝ} {ξ : ι → E}

/-- The probability of a batch. -/
def pr (w : ι → ℝ) (β : J → ι) : ℝ := ∏ j, w (β j)

/-- The expectation over batches. -/
def Ex (w : ι → ℝ) (f : (J → ι) → ℝ) : ℝ := ∑ β, pr w β * f β

theorem pr_nonneg (w0 : ∀ i, 0 ≤ w i) (β : J → ι) : 0 ≤ pr w β := prod_nonneg fun _ _ => w0 _

theorem pr_sum (w1 : ∑ i, w i = 1) : ∑ β : J → ι, pr w β = 1 := by
  classical
  have := (Finset.prod_univ_sum (fun _ : J => (univ : Finset ι)) (fun _ i => w i)).symm
  simp only [Fintype.piFinset_univ, w1, prod_const_one] at this
  exact this

theorem Ex_add (f g : (J → ι) → ℝ) : Ex w (fun β => f β + g β) = Ex w f + Ex w g := by simp only [Ex, mul_add, sum_add_distrib]
theorem Ex_sub (f g : (J → ι) → ℝ) : Ex w (fun β => f β - g β) = Ex w f - Ex w g := by simp only [Ex, mul_sub, sum_sub_distrib]
theorem Ex_mul (c : ℝ) (f : (J → ι) → ℝ) : Ex w (fun β => c * f β) = c * Ex w f := by
  simp only [Ex, mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem Ex_sum {α : Type*} (s : Finset α) (f : α → (J → ι) → ℝ) : Ex w (fun β => ∑ a ∈ s, f a β) = ∑ a ∈ s, Ex w (f a) := by
  simp only [Ex, mul_sum]; exact sum_comm
theorem Ex_const (w1 : ∑ i, w i = 1) (c : ℝ) : Ex (J := J) w (fun _ => c) = c := by simp only [Ex]; rw [← sum_mul, pr_sum w1, one_mul]
theorem Ex_mono (w0 : ∀ i, 0 ≤ w i) {f g : (J → ι) → ℝ} (h : ∀ β, f β ≤ g β) : Ex w f ≤ Ex w g :=
  sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (h β) (pr_nonneg w0 β)

theorem pr_update (β : J → ι) (i : J) (x : ι) : pr w (Function.update β i x) * w (β i) = pr w β * w x := by
  have a : pr w (Function.update β i x) = w x * ∏ j ∈ univ.erase i, w (β j) := by
    rw [pr, ← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have b : pr w β = w (β i) * ∏ j ∈ univ.erase i, w (β j) := (mul_prod_erase univ (fun j => w (β j)) (mem_univ i)).symm
  rw [a, b]; ring

/-- Averaging over one draw first. -/
theorem Ex_one (w1 : ∑ i, w i = 1) (i : J) (f : (J → ι) → ℝ) : Ex w (fun β => ∑ x, w x * f (Function.update β i x)) = Ex w f := by
  have a : Ex w (fun β => ∑ x, w x * f (Function.update β i x)) = ∑ q : (J → ι) × ι, pr w q.1 * w q.2 * f (Function.update q.1 i q.2) := by
    rw [Fintype.sum_prod_type]
    simp only [Ex, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have b : Ex w f = ∑ q : (J → ι) × ι, pr w q.1 * w q.2 * f q.1 := by
    rw [Fintype.sum_prod_type]
    simp only [Ex]
    refine sum_congr rfl fun β _ => ?_
    rw [← sum_mul, ← mul_sum, w1, mul_one]
  let φ : (J → ι) × ι → (J → ι) × ι := fun q => (Function.update q.1 i q.2, q.1 i)
  have inv : Function.Involutive φ := fun q => by
    simp [φ]
  rw [a, b, ← Equiv.sum_comp inv.toPerm]
  refine sum_congr rfl fun q _ => ?_
  change pr w (Function.update q.1 i q.2) * w (q.1 i) * f (Function.update (Function.update q.1 i q.2) i (q.1 i)) = _
  rw [pr_update, Function.update_idem, Function.update_eq_self]

/-- A factor of mean zero whose draw appears nowhere else. -/
theorem iso (w1 : ∑ i, w i = 1) {g : ι → E} (hg : ∑ x, w x • g x = 0) (i : J) (u : (J → ι) → E)
    (hu : ∀ β x, u (Function.update β i x) = u β) : Ex w (fun β => ⟪g (β i), u β⟫) = 0 := by
  rw [← Ex_one w1 i]
  have : ∀ β : J → ι, ∑ x, w x * ⟪g (Function.update β i x i), u (Function.update β i x)⟫ = 0 := fun β => by
    have : ∑ x, w x * ⟪g (Function.update β i x i), u (Function.update β i x)⟫ = ⟪∑ x, w x • g x, u β⟫ := by
      rw [sum_inner]; exact sum_congr rfl fun x _ => by rw [hu, Function.update_self, inner_smul_left]; simp
    rw [this, hg, inner_zero_left]
  simp only [this]; exact Ex_const w1 0

theorem Ex_single (w1 : ∑ i, w i = 1) (i : J) (f : ι → ℝ) : Ex w (fun β : J → ι => f (β i)) = ∑ x, w x * f x := by
  rw [← Ex_one w1 i]; simp only [Function.update_self]; exact Ex_const w1 _

theorem Ex_pair (w1 : ∑ i, w i = 1) {i j : J} (hij : i ≠ j) (f : ι → ι → ℝ) :
    Ex w (fun β : J → ι => f (β i) (β j)) = ∑ x, w x * ∑ y, w y * f x y := by
  rw [← Ex_one w1 j]
  simp only [Function.update_self, Function.update_of_ne hij]
  exact Ex_single w1 i fun x => ∑ y, w y * f x y

/-! ### The batch covariance -/

/-- The covariance of the scores. -/
noncomputable def Cv (w : ι → ℝ) (ξ : ι → E) : E →L[ℝ] E := ∑ x, w x • (innerSL ℝ (ξ x)).smulRight (ξ x)

theorem Cv_apply (e : E) : Cv w ξ e = ∑ x, w x • (⟪ξ x, e⟫ • ξ x) := by simp [Cv, sum_apply]

theorem Cv_form (e : E) : ⟪Cv w ξ e, e⟫ = ∑ x, w x * ⟪ξ x, e⟫ ^ 2 := by
  rw [Cv_apply, sum_inner]
  refine sum_congr rfl fun x _ => ?_
  rw [inner_smul_left, inner_smul_left]; simp only [RCLike.conj_to_real]; ring

/-- The mean error of a batch. -/
noncomputable def av (ξ : ι → E) (β : J → ι) : E := (Fintype.card J : ℝ)⁻¹ • ∑ j, ξ (β j)

/-- The batch estimate of the covariance of the kick noise `h • av`. -/
noncomputable def Zh (ξ : ι → E) (h : ℝ) (β : J → ι) : E →L[ℝ] E :=
  (h ^ 2 / (Fintype.card J * (Fintype.card J - 1))) • ∑ j, (innerSL ℝ (ξ (β j) - av ξ β)).smulRight (ξ (β j) - av ξ β)

theorem Zh_apply (h : ℝ) (β : J → ι) (e : E) : Zh ξ h β e =
    (h ^ 2 / (Fintype.card J * (Fintype.card J - 1))) • ∑ j, ⟪ξ (β j) - av ξ β, e⟫ • (ξ (β j) - av ξ β) := by simp [Zh, sum_apply, inner_sub_left]

theorem Zh_sym (h : ℝ) (β : J → ι) (x y : E) : ⟪Zh ξ h β x, y⟫ = ⟪x, Zh ξ h β y⟫ := by
  rw [Zh_apply, Zh_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, real_inner_comm x]; simp; ring

theorem Zh_form (h : ℝ) (β : J → ι) (e : E) : ⟪Zh ξ h β e, e⟫ =
    h ^ 2 / (Fintype.card J * (Fintype.card J - 1)) * ∑ j, ⟪ξ (β j) - av ξ β, e⟫ ^ 2 := by
  rw [Zh_apply, inner_smul_left, sum_inner]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [inner_smul_left]; simp; ring

/-- The centered single-draw term. -/
noncomputable def Y (w : ι → ℝ) (ξ : ι → E) (e : E) (x : ι) : E := ⟪ξ x, e⟫ • ξ x - Cv w ξ e

theorem Y_mean (w1 : ∑ i, w i = 1) (e : E) : ∑ x, w x • Y w ξ e x = 0 := by
  simp only [Y, smul_sub, sum_sub_distrib]
  rw [← sum_smul, w1, one_smul, Cv_apply, sub_self]

/-- The cross term. -/
noncomputable def Xx (ξ : ι → E) (e : E) (β : J → ι) : E := ∑ i, ∑ j, if i = j then 0 else ⟪ξ (β j), e⟫ • ξ (β i)

theorem split (hN : 2 ≤ Fintype.card J) (h : ℝ) (β : J → ι) (e : E) : Zh ξ h β e - (h ^ 2 / Fintype.card J) • Cv w ξ e =
    (h ^ 2 / Fintype.card J ^ 2) • ∑ j, Y w ξ e (β j) - (h ^ 2 / (Fintype.card J ^ 2 * (Fintype.card J - 1))) • Xx ξ e β := by
  obtain ⟨N, hNN⟩ : ∃ N : ℝ, N = Fintype.card J := ⟨_, rfl⟩
  have N2 : (2 : ℝ) ≤ N := by rw [hNN]; exact_mod_cast hN
  have n0 : N ≠ 0 := by linarith
  have n1 : N - 1 ≠ 0 := by linarith
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, ξ (β j) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ j, ⟪ξ (β j), e⟫ • ξ (β j) := ⟨_, rfl⟩
  have aS : av ξ β = N⁻¹ • S := by rw [av, hNN, hS]
  have x : Xx ξ e β = ⟪S, e⟫ • S - A := by
    have : ∀ i j, (if i = j then 0 else ⟪ξ (β j), e⟫ • ξ (β i)) = ⟪ξ (β j), e⟫ • ξ (β i) - if i = j then ⟪ξ (β j), e⟫ • ξ (β i) else 0 :=
      fun i j => by split_ifs <;> simp
    simp only [Xx, this, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
    rw [← hA]
    congr 1
    simp only [← sum_smul]
    rw [← smul_sum, ← sum_inner, ← hS]
  have y : ∑ j, Y w ξ e (β j) = A - N • Cv w ξ e := by
    simp only [Y, sum_sub_distrib]
    rw [← hA, sum_const, card_univ, hNN, Nat.cast_smul_eq_nsmul]
  have z : ∑ j, ⟪ξ (β j) - av ξ β, e⟫ • (ξ (β j) - av ξ β) = A - (N⁻¹ * ⟪S, e⟫) • S := by
    have : ∀ j, ⟪ξ (β j) - av ξ β, e⟫ • (ξ (β j) - av ξ β) =
        ⟪ξ (β j), e⟫ • ξ (β j) - ⟪ξ (β j), e⟫ • av ξ β - ⟪av ξ β, e⟫ • ξ (β j) + ⟪av ξ β, e⟫ • av ξ β := fun j => by
      rw [inner_sub_left]; module
    simp only [this, sum_add_distrib, sum_sub_distrib]
    rw [← hA, ← sum_smul, ← sum_inner, ← smul_sum, ← hS, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← hNN, aS, inner_smul_left]
    simp only [smul_smul, RCLike.conj_to_real]
    rw [show N * (N⁻¹ * ⟪S, e⟫ * N⁻¹) = N⁻¹ * ⟪S, e⟫ by field_simp, show ⟪S, e⟫ * N⁻¹ = N⁻¹ * ⟪S, e⟫ by ring]
    module
  rw [Zh_apply, z, x, y, ← hNN]
  match_scalars <;> field_simp <;> ring

variable (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0)

/-- The trace of the covariance. -/
noncomputable def tr (w : ι → ℝ) (ξ : ι → E) : ℝ := ∑ x, w x * ‖ξ x‖ ^ 2

include w1 in
theorem YY (e : E) : Ex w (fun β : J → ι => ‖∑ j, Y w ξ e (β j)‖ ^ 2) = Fintype.card J * ∑ x, w x * ‖Y w ξ e x‖ ^ 2 := by
  have : ∀ β : J → ι, ‖∑ j, Y w ξ e (β j)‖ ^ 2 = ∑ i, ∑ j, ⟪Y w ξ e (β i), Y w ξ e (β j)⟫ := fun β => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; exact sum_congr rfl fun i _ => inner_sum _ _ _
  simp only [this, Ex_sum]
  have : ∀ i j : J, Ex w (fun β : J → ι => ⟪Y w ξ e (β i), Y w ξ e (β j)⟫) = if i = j then ∑ x, w x * ‖Y w ξ e x‖ ^ 2 else 0 := fun i j => by
    split_ifs with k
    · subst k; simp only [real_inner_self_eq_norm_sq]; exact Ex_single w1 i fun x => ‖Y w ξ e x‖ ^ 2
    · exact iso w1 (Y_mean w1 e) i (fun β => Y w ξ e (β j)) fun β x => by rw [Function.update_of_ne (Ne.symm k)]
  simp only [this, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]

include w1 hξ in
theorem YX (e : E) : Ex w (fun β : J → ι => ⟪∑ j, Y w ξ e (β j), Xx ξ e β⟫) = 0 := by
  have : ∀ β : J → ι, ⟪∑ j, Y w ξ e (β j), Xx ξ e β⟫ = ∑ j, ∑ k, ∑ l, if k = l then 0 else ⟪ξ (β l), e⟫ * ⟪Y w ξ e (β j), ξ (β k)⟫ := fun β => by
    rw [sum_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [Xx, inner_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [inner_sum]
    exact sum_congr rfl fun l _ => by split_ifs <;> simp [inner_smul_right]
  simp only [this, Ex_sum]
  refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
  split_ifs with kl
  · exact Ex_const w1 0
  · by_cases kj : k = j
    · have lj : l ≠ j := fun h => kl (kj.trans h.symm)
      have lk : l ≠ k := fun h => kl h.symm
      have := iso (J := J) w1 hξ l (fun β => ⟪Y w ξ e (β j), ξ (β k)⟫ • e) fun β x => by
        simp only [Function.update_of_ne lj.symm, Function.update_of_ne lk.symm]
      rw [← this]; congr 1; funext β; rw [inner_smul_right]; ring
    · have := iso (J := J) w1 hξ k (fun β => ⟪ξ (β l), e⟫ • Y w ξ e (β j)) fun β x => by
        simp only [Function.update_of_ne (Ne.symm kl), Function.update_of_ne (Ne.symm kj)]
      rw [← this]; congr 1; funext β; rw [inner_smul_right, real_inner_comm (ξ (β k))]

include w1 hξ in
theorem XX (e : E) : Ex w (fun β : J → ι => ‖Xx ξ e β‖ ^ 2) =
    Fintype.card J * (Fintype.card J - 1) * (tr w ξ * ⟪Cv w ξ e, e⟫ + ‖Cv w ξ e‖ ^ 2) := by
  have : ∀ β : J → ι, ‖Xx ξ e β‖ ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l, if i = j then 0 else if k = l then 0 else
      ⟪ξ (β j), e⟫ * ⟪ξ (β l), e⟫ * ⟪ξ (β i), ξ (β k)⟫ := fun β => by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [Xx]
    rw [sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> simp [inner_smul_left, inner_smul_right]; ring
  simp only [this, Ex_sum]
  have v1 : ∀ i j : J, i ≠ j → Ex w (fun β : J → ι => ⟪ξ (β j), e⟫ * ⟪ξ (β j), e⟫ * ⟪ξ (β i), ξ (β i)⟫) = tr w ξ * ⟪Cv w ξ e, e⟫ := fun i j ij => by
    rw [Ex_pair w1 ij fun x y => ⟪ξ y, e⟫ * ⟪ξ y, e⟫ * ⟪ξ x, ξ x⟫, tr, Cv_form, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun y _ => by rw [real_inner_self_eq_norm_sq]; ring
  have v2 : ∀ i j : J, i ≠ j → Ex w (fun β : J → ι => ⟪ξ (β j), e⟫ * ⟪ξ (β i), e⟫ * ⟪ξ (β i), ξ (β j)⟫) = ‖Cv w ξ e‖ ^ 2 := fun i j ij => by
    rw [Ex_pair w1 ij fun x y => ⟪ξ y, e⟫ * ⟪ξ x, e⟫ * ⟪ξ x, ξ y⟫, ← real_inner_self_eq_norm_sq]
    conv_rhs => rw [Cv_apply, sum_inner]
    refine sum_congr rfl fun x _ => ?_
    rw [inner_smul_left, inner_smul_left, inner_sum]
    simp only [RCLike.conj_to_real, mul_sum]
    exact sum_congr rfl fun y _ => by rw [inner_smul_right, inner_smul_right]; ring
  have key : ∀ i j k l : J, Ex w (fun β : J → ι => if i = j then 0 else if k = l then 0 else
      ⟪ξ (β j), e⟫ * ⟪ξ (β l), e⟫ * ⟪ξ (β i), ξ (β k)⟫) =
      if i = j then 0 else ((if k = i then if l = j then tr w ξ * ⟪Cv w ξ e, e⟫ else 0 else 0) +
        if k = j then if l = i then ‖Cv w ξ e‖ ^ 2 else 0 else 0) := fun i j k l => by
    by_cases ij : i = j
    · simp only [if_pos ij]; exact Ex_const w1 0
    simp only [if_neg ij]
    by_cases kl : k = l
    · simp only [if_pos kl]
      rw [Ex_const w1 0]
      by_cases ki : k = i
      · have : l ≠ j := fun h => ij (ki.symm.trans (kl.trans h))
        have k2 : k ≠ j := fun h => ij (ki.symm.trans h)
        simp [this, k2]
      · have : ¬ l = i := fun h => ki (kl.trans h)
        simp [ki, this]
    simp only [if_neg kl]
    by_cases ki : k = i
    · subst ki
      by_cases lj : l = j
      · subst lj; simp only [if_true, if_neg ij, add_zero]; exact v1 k l ij
      · simp only [if_true, if_neg lj, if_neg ij, add_zero]
        have := iso (J := J) w1 hξ j (fun β => (⟪ξ (β l), e⟫ * ⟪ξ (β k), ξ (β k)⟫) • e) fun β x => by
          simp only [Function.update_of_ne lj, Function.update_of_ne ij]
        rw [← this]; congr 1; funext β; rw [inner_smul_right]; ring
    · by_cases li : l = i
      · subst li
        by_cases kj : k = j
        · subst kj; simp only [if_true, if_neg ki, zero_add]; exact v2 l k ij
        · simp only [if_neg ki, if_neg kj, zero_add]
          have := iso (J := J) w1 hξ j (fun β => (⟪ξ (β l), e⟫ * ⟪ξ (β l), ξ (β k)⟫) • e) fun β x => by
            simp only [Function.update_of_ne ij, Function.update_of_ne kj]
          rw [← this]; congr 1; funext β; rw [inner_smul_right]; ring
      · simp only [if_neg ki, if_neg li, ite_self, add_zero]
        have := iso (J := J) w1 hξ i (fun β => (⟪ξ (β j), e⟫ * ⟪ξ (β l), e⟫) • ξ (β k)) fun β x => by
          simp only [Function.update_of_ne (Ne.symm ij), Function.update_of_ne li, Function.update_of_ne ki]
        rw [← this]; congr 1; funext β; rw [inner_smul_right]
  simp only [key]
  have s : ∀ i j : J, ∑ k, ∑ l, (if i = j then 0 else ((if k = i then if l = j then tr w ξ * ⟪Cv w ξ e, e⟫ else 0 else 0) +
        if k = j then if l = i then ‖Cv w ξ e‖ ^ 2 else 0 else 0)) =
      (tr w ξ * ⟪Cv w ξ e, e⟫ + ‖Cv w ξ e‖ ^ 2) - if i = j then (tr w ξ * ⟪Cv w ξ e, e⟫ + ‖Cv w ξ e‖ ^ 2) else 0 := fun i j => by
    by_cases ij : i = j
    · simp [ij]
    · simp only [if_neg ij, sum_add_distrib, sub_zero]
      congr 1
      · rw [sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]; simp
      · rw [sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]; simp
  simp only [s, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  ring

include w1 in
theorem Y_sq (e : E) : ∑ x, w x * ‖Y w ξ e x‖ ^ 2 = ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) - ‖Cv w ξ e‖ ^ 2 := by
  have a : ∀ x, w x * ‖Y w ξ e x‖ ^ 2 = w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) - 2 * ⟪w x • (⟪ξ x, e⟫ • ξ x), Cv w ξ e⟫ + w x * ‖Cv w ξ e‖ ^ 2 := fun x => by
    rw [Y, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left (_ • _) _ (w x)]; ring
  simp only [a]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, ← Cv_apply, real_inner_self_eq_norm_sq, ← sum_mul, w1]; ring

include w1 hξ in
/-- **The mean square error of the batch covariance.** -/
theorem spread (hN : 2 ≤ Fintype.card J) (h : ℝ) (e : E) :
    Ex w (fun β : J → ι => ‖Zh ξ h β e - (h ^ 2 / Fintype.card J) • Cv w ξ e‖ ^ 2) = h ^ 4 / Fintype.card J ^ 3 *
      ((∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) - ‖Cv w ξ e‖ ^ 2) + (tr w ξ * ⟪Cv w ξ e, e⟫ + ‖Cv w ξ e‖ ^ 2) / (Fintype.card J - 1)) := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  have a : ∀ β : J → ι, ‖Zh ξ h β e - (h ^ 2 / Fintype.card J) • Cv w ξ e‖ ^ 2 =
      (h ^ 2 / Fintype.card J ^ 2) ^ 2 * ‖∑ j, Y w ξ e (β j)‖ ^ 2 -
      (2 * (h ^ 2 / Fintype.card J ^ 2) * (h ^ 2 / (Fintype.card J ^ 2 * (Fintype.card J - 1)))) * ⟪∑ j, Y w ξ e (β j), Xx ξ e β⟫ +
      (h ^ 2 / (Fintype.card J ^ 2 * (Fintype.card J - 1))) ^ 2 * ‖Xx ξ e β‖ ^ 2 := fun β => by
    rw [split hN, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right]
    simp; ring
  simp only [a]
  rw [Ex_add, Ex_sub, Ex_mul, Ex_mul, Ex_mul, YY w1, YX w1 hξ, XX w1 hξ, Y_sq w1]
  field_simp
  ring

/-! ### The largest eigenvalue bounds the total -/

/-- Centered vectors whose form is at most `l` have total square at most `(N - 1) l`. -/
theorem trace_le (d : J → E) (d0 : ∑ j, d j = 0) {l : ℝ} (l0 : 0 ≤ l) (hl : ∀ x, ∑ j, ⟪d j, x⟫ ^ 2 ≤ l * ‖x‖ ^ 2) (hN : 1 ≤ Fintype.card J) :
    ∑ j, ‖d j‖ ^ 2 ≤ (Fintype.card J - 1) * l := by
  have N1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have one : ∀ k, ‖d k‖ ^ 2 ≤ (1 - (Fintype.card J : ℝ)⁻¹) * l := fun k => by
    let a : J → ℝ := fun j => (if j = k then 1 else 0) - (Fintype.card J : ℝ)⁻¹
    have a2 : ∑ j, a j ^ 2 = 1 - (Fintype.card J : ℝ)⁻¹ := by
      have : ∀ j, a j ^ 2 = (if j = k then 1 - 2 * (Fintype.card J : ℝ)⁻¹ else 0) + (Fintype.card J : ℝ)⁻¹ ^ 2 := fun j => by
        simp only [a]; split_ifs <;> ring
      simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
      field_simp; ring
    have e : ‖d k‖ ^ 2 = ∑ j, a j * ⟪d j, d k⟫ := by
      simp only [a, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
      rw [← mul_sum, ← sum_inner, d0, inner_zero_left, mul_zero, sub_zero, real_inner_self_eq_norm_sq]
    have c := sum_mul_sq_le_sq_mul_sq univ a fun j => ⟪d j, d k⟫
    rw [← e, a2] at c
    have i0 : 0 ≤ 1 - (Fintype.card J : ℝ)⁻¹ := by rw [← a2]; exact sum_nonneg fun _ _ => sq_nonneg _
    have c2 := c.trans (mul_le_mul_of_nonneg_left (hl (d k)) i0)
    rcases (sq_nonneg ‖d k‖).eq_or_lt with z | z
    · rw [← z]; exact mul_nonneg i0 l0
    · have : ‖d k‖ ^ 2 * ‖d k‖ ^ 2 ≤ (1 - (Fintype.card J : ℝ)⁻¹) * l * ‖d k‖ ^ 2 := by linarith
      exact le_of_mul_le_mul_right this z
  calc _ ≤ ∑ _j : J, (1 - (Fintype.card J : ℝ)⁻¹) * l := sum_le_sum fun k _ => one k
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp

theorem dev_sum (hN : 1 ≤ Fintype.card J) (β : J → ι) : ∑ j, (ξ (β j) - av ξ β) = 0 := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
                                           linarith
  rw [sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, av, smul_smul, mul_inv_cancel₀ n0, one_smul, sub_self]

include w1 hξ in
/-- The expected total square of the centered draws. -/
theorem dev_sq (hN : 1 ≤ Fintype.card J) : Ex w (fun β : J → ι => ∑ j, ‖ξ (β j) - av ξ β‖ ^ 2) = (Fintype.card J - 1) * tr w ξ := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
                                           linarith
  have a : ∀ β : J → ι, ∑ j, ‖ξ (β j) - av ξ β‖ ^ 2 = ∑ j, ‖ξ (β j)‖ ^ 2 - (Fintype.card J : ℝ)⁻¹ * ∑ i, ∑ j, ⟪ξ (β i), ξ (β j)⟫ := fun β => by
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, ξ (β j) := ⟨_, rfl⟩
    have s2 : ∑ i, ∑ j, ⟪ξ (β i), ξ (β j)⟫ = ‖S‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hS, sum_inner]; exact sum_congr rfl fun i _ => (inner_sum _ _ _).symm
    have : ∀ j, ‖ξ (β j) - av ξ β‖ ^ 2 = ‖ξ (β j)‖ ^ 2 - 2 * ⟪ξ (β j), av ξ β⟫ + ‖av ξ β‖ ^ 2 := fun j => norm_sub_sq_real _ _
    simp only [this, sum_add_distrib, sum_sub_distrib]
    rw [s2, ← mul_sum, ← sum_inner, ← hS, av, ← hS, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      sum_const, card_univ, nsmul_eq_mul]
    field_simp; ring
  simp only [a]
  rw [Ex_sub, Ex_mul, Ex_sum, Ex_sum]
  have b : ∀ j : J, Ex w (fun β : J → ι => ‖ξ (β j)‖ ^ 2) = tr w ξ := fun j => Ex_single w1 j fun x => ‖ξ x‖ ^ 2
  have c : ∀ i : J, Ex w (fun β : J → ι => ∑ j, ⟪ξ (β i), ξ (β j)⟫) = tr w ξ := fun i => by
    rw [Ex_sum, sum_eq_single i (fun j _ ji => iso w1 hξ i (fun β => ξ (β j)) fun β x => by rw [Function.update_of_ne ji]) (by simp)]
    simp only [real_inner_self_eq_norm_sq]; exact b i
  simp only [b, c, sum_const, card_univ, nsmul_eq_mul]
  field_simp

include w1 hξ in
theorem mean (hN : 2 ≤ Fintype.card J) (h : ℝ) (e : E) : ∑ β : J → ι, pr w β • Zh ξ h β e = (h ^ 2 / Fintype.card J) • Cv w ξ e := by
  rw [← sub_eq_zero]
  have a : ∑ β : J → ι, pr w β • Zh ξ h β e - (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e =
      ∑ β : J → ι, pr w β • (Zh ξ h β e - (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e) := by
    simp only [smul_sub (pr w _), sum_sub_distrib]
    rw [← sum_smul, pr_sum w1, one_smul]
  rw [a]
  refine ext_inner_right ℝ fun y => ?_
  rw [inner_zero_left, sum_inner]
  have b : ∀ β : J → ι, ⟪pr w β • (Zh ξ h β e - (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e), y⟫ = pr w β *
      ((h ^ 2 / Fintype.card J ^ 2) * ∑ j, ⟪Y w ξ e (β j), y⟫ - (h ^ 2 / (Fintype.card J ^ 2 * (Fintype.card J - 1))) *
        ∑ i, ∑ j, if i = j then 0 else ⟪ξ (β i), ⟪ξ (β j), e⟫ • y⟫) := fun β => by
    rw [inner_smul_left, split hN, inner_sub_left, inner_smul_left, inner_smul_left, sum_inner, Xx, sum_inner]
    simp only [RCLike.conj_to_real]
    congr 3
    refine sum_congr rfl fun i _ => ?_
    rw [sum_inner]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp [inner_smul_left, inner_smul_right]
  simp only [b]
  change Ex w (fun β : J → ι => _) = 0
  rw [Ex_sub, Ex_mul, Ex_mul, Ex_sum, Ex_sum]
  have c1 : ∀ j : J, Ex w (fun β : J → ι => ⟪Y w ξ e (β j), y⟫) = 0 := fun j => iso w1 (Y_mean w1 e) j (fun _ => y) fun _ _ => rfl
  have c2 : ∀ i : J, Ex w (fun β : J → ι => ∑ j, if i = j then 0 else ⟪ξ (β i), ⟪ξ (β j), e⟫ • y⟫) = 0 := fun i => by
    rw [Ex_sum]
    refine sum_eq_zero fun j _ => ?_
    split_ifs with ij
    · exact Ex_const w1 0
    · exact iso w1 hξ i (fun β => ⟪ξ (β j), e⟫ • y) fun β x => by rw [Function.update_of_ne (Ne.symm ij)]
  simp [c1, c2]

include w1 hξ in
theorem av_mean : ∑ β : J → ι, pr w β • av ξ β = 0 := by
  refine ext_inner_right ℝ fun y => ?_
  rw [inner_zero_left, sum_inner]
  have b : ∀ β : J → ι, ⟪pr w β • av ξ β, y⟫ = pr w β * ((Fintype.card J : ℝ)⁻¹ * ∑ j, ⟪ξ (β j), y⟫) := fun β => by
    rw [inner_smul_left, av, inner_smul_left, sum_inner]; simp
  simp only [b]
  change Ex w (fun β : J → ι => _) = 0
  rw [Ex_mul, Ex_sum, sum_eq_zero fun j _ => iso w1 hξ j (fun _ => y) fun _ _ => rfl, mul_zero]

include w1 hξ in
theorem cov (hN : 1 ≤ Fintype.card J) (h : ℝ) (e : E) :
    ⟪(h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e, e⟫ = ∑ β : J → ι, pr w β * (h * ⟪e, av ξ β⟫) ^ 2 := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
                                           linarith
  have a : ∀ β : J → ι, (h * ⟪e, av ξ β⟫) ^ 2 = (h ^ 2 / Fintype.card J ^ 2) * ∑ i, ∑ j, ⟪ξ (β i), ⟪ξ (β j), e⟫ • e⟫ := fun β => by
    have : ∑ i, ∑ j, ⟪ξ (β i), ⟪ξ (β j), e⟫ • e⟫ = (∑ i, ⟪ξ (β i), e⟫) * ∑ j, ⟪ξ (β j), e⟫ := by
      rw [sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [inner_smul_right]; ring
    rw [this, av, inner_smul_right, inner_sum]
    simp only [real_inner_comm e]
    field_simp
  simp only [a]
  change _ = Ex w (fun β : J → ι => _)
  rw [Ex_mul, Ex_sum]
  have c : ∀ i : J, Ex w (fun β : J → ι => ∑ j, ⟪ξ (β i), ⟪ξ (β j), e⟫ • e⟫) = ⟪Cv w ξ e, e⟫ := fun i => by
    rw [Ex_sum, sum_eq_single i (fun j _ ji => iso w1 hξ i (fun β => ⟪ξ (β j), e⟫ • e) fun β x => by rw [Function.update_of_ne ji]) (by simp),
      Ex_single w1 i fun x => ⟪ξ x, ⟪ξ x, e⟫ • e⟫, Cv_form]
    exact sum_congr rfl fun x _ => by rw [inner_smul_right]; ring
  simp only [c, sum_const, card_univ, nsmul_eq_mul]
  rw [inner_smul_left]; simp; field_simp

include w0 w1 hξ in
/-- **The step rule.** Let `l β` bound the eigenvalues of the batch covariance, with mean at most `z`, and let `κ` bound the
fourth moments of the scores. Then the true covariance is at most `z` and the spread of the estimate is at most
`(κ (1 - 1/N) + 1/(N-1)) z` times the true covariance. -/
theorem rule (hN : 2 ≤ Fintype.card J) {h κ z : ℝ} (κ0 : 0 ≤ κ) (z0 : 0 < z) (l : (J → ι) → ℝ) (l0 : ∀ β, 0 ≤ l β)
    (hl : ∀ β x, ⟪Zh ξ h β x, x⟫ ≤ l β * ‖x‖ ^ 2) (hz : ∑ β : J → ι, pr w β * l β ≤ z)
    (hκ : ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫) :
    (∀ e, ⟪(h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e, e⟫ ≤ z * ‖e‖ ^ 2) ∧
    ∀ e, ∑ β : J → ι, pr w β * ‖Zh ξ h β e - (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e‖ ^ 2 ≤
      (κ * (1 - 1 / Fintype.card J) + 1 / (Fintype.card J - 1)) * z * ⟪(h ^ 2 / Fintype.card J : ℝ) • Cv w ξ e, e⟫ := by
  have sp := fun e => spread (J := J) w1 hξ hN h e
  have dv := dev_sq (J := J) w1 hξ (by omega)
  have mn := fun e => mean (J := J) w1 hξ hN h e
  obtain ⟨N, hNN⟩ : ∃ N : ℝ, N = Fintype.card J := ⟨_, rfl⟩
  have N2 : (2 : ℝ) ≤ N := by rw [hNN]; exact_mod_cast hN
  have n0 : 0 < N := by linarith
  have n1 : 0 < N - 1 := by linarith
  let Z : E →L[ℝ] E := (h ^ 2 / N) • Cv w ξ
  have Ze : ∀ e, Z e = (h ^ 2 / N) • Cv w ξ e := fun e => rfl
  have Zf : ∀ e, ⟪Z e, e⟫ = h ^ 2 / N * ⟪Cv w ξ e, e⟫ := fun e => by rw [Ze, inner_smul_left]; simp
  have C0 : ∀ e, 0 ≤ ⟪Cv w ξ e, e⟫ := fun e => by rw [Cv_form]; exact sum_nonneg fun x _ => mul_nonneg (w0 x) (sq_nonneg _)
  have Z0 : ∀ e, 0 ≤ ⟪Z e, e⟫ := fun e => by rw [Zf]; exact mul_nonneg (by positivity) (C0 e)
  have Zz : ∀ e, ⟪Z e, e⟫ ≤ z * ‖e‖ ^ 2 := fun e => by
    have : ⟪Z e, e⟫ = ∑ β : J → ι, pr w β * ⟪Zh ξ h β e, e⟫ := by
      rw [Ze, hNN, ← mn e, sum_inner]; exact sum_congr rfl fun β _ => by rw [inner_smul_left]; simp
    rw [this]
    calc _ ≤ ∑ β : J → ι, pr w β * (l β * ‖e‖ ^ 2) := sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hl β e) (pr_nonneg w0 β)
      _ = (∑ β : J → ι, pr w β * l β) * ‖e‖ ^ 2 := by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hz (sq_nonneg _)
  have Zs : ∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫ := fun x y => by
    rw [Ze, Ze, inner_smul_left, inner_smul_right, Cv_apply, Cv_apply, sum_inner, inner_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [inner_smul_left, inner_smul_right, real_inner_comm x, RCLike.conj_to_real]; ring
  have Zn : ∀ e, ‖Z e‖ ^ 2 ≤ z * ⟪Z e, e⟫ := fun e => DampCov.cs Zs Z0 Zz z0 e
  -- the total noise
  have T : h ^ 2 / N * tr w ξ ≤ (N - 1) * z := by
    have a : ∀ β : J → ι, h ^ 2 / (N * (N - 1)) * ∑ j, ‖ξ (β j) - av ξ β‖ ^ 2 ≤ (N - 1) * l β := fun β => by
      have t := trace_le (J := J) (fun j => (|h| / √(N * (N - 1))) • (ξ (β j) - av ξ β))
        (by rw [← smul_sum, dev_sum (by omega), smul_zero]) (l0 β) (fun x => by
          have := hl β x
          rw [Zh_form, ← hNN] at this
          refine le_trans (le_of_eq ?_) this
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [inner_smul_left]; simp only [RCLike.conj_to_real]
          rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt (by positivity)]) (by omega)
      rw [← hNN] at t
      refine le_trans (le_of_eq ?_) t
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, sq_abs, Real.sq_sqrt (by positivity)]
    have b := Ex_mono (w := w) w0 a
    rw [Ex_mul, Ex_mul, dv, ← hNN] at b
    have c : h ^ 2 / (N * (N - 1)) * ((N - 1) * tr w ξ) = h ^ 2 / N * tr w ξ := by field_simp
    rw [c] at b
    exact b.trans (mul_le_mul_of_nonneg_left hz n1.le)
  rw [← hNN]
  refine ⟨Zz, fun e => ?_⟩
  have s := sp e
  rw [← hNN] at s
  change ∑ β : J → ι, pr w β * _ = _ at s
  rw [s]
  have k := hκ e
  have ze : ‖Z e‖ ^ 2 = (h ^ 2 / N) ^ 2 * ‖Cv w ξ e‖ ^ 2 := by rw [Ze, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have zn := Zn e
  have q0 := Z0 e
  rw [← Ze]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ⟪Z e, e⟫ := ⟨_, rfl⟩
  have hQ' : h ^ 2 / N * ⟪Cv w ξ e, e⟫ = Q := by rw [hQ, Zf]
  obtain ⟨t, ht⟩ : ∃ t, t = h ^ 2 / N * tr w ξ := ⟨_, rfl⟩
  rw [← hQ] at zn q0 ⊢
  rw [← ht] at T
  calc _ ≤ h ^ 4 / N ^ 3 * (κ * tr w ξ * ⟪Cv w ξ e, e⟫ + (tr w ξ * ⟪Cv w ξ e, e⟫ + ‖Cv w ξ e‖ ^ 2) / (N - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [sq_nonneg ‖Cv w ξ e‖]
    _ = κ / N * (t * Q) + 1 / (N * (N - 1)) * (t * Q + ‖Z e‖ ^ 2) := by
        rw [ze, ← hQ', ht]; field_simp
    _ ≤ κ / N * ((N - 1) * z * Q) + 1 / (N * (N - 1)) * ((N - 1) * z * Q + z * Q) := by
        have := mul_le_mul_of_nonneg_right T q0
        have p1 : 0 ≤ κ / N := by positivity
        have p2 : 0 ≤ 1 / (N * (N - 1)) := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left this p1) (mul_le_mul_of_nonneg_left (add_le_add this zn) p2)
    _ = _ := by field_simp; ring

end RTS.BatchVar
