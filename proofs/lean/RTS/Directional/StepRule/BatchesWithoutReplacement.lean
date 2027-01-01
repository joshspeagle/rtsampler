import RTS.Directional.MiniBatchBias.MiniBatchOnePoisson
import RTS.Directional.StepRule.StepRuleAverages
import RTS.Directional.StepRule.MeasuredStepRule
import RTS.Directional.StepRule.StepRuleInterval

/-!
# Batches without replacement (paper: `thm:step-rule`, `alg:directional`, `prop:finite-population`)

The scores belong to `N = card D` data points, and a batch is an ordered sample `β : J ↪ D` of `B = card J` different points, all
equally likely. `mean` and `cov` give the mean of the batch estimate and the covariance of the kick noise. The estimate `(1 - B /
N) Ẑ` is unbiased (`unbiased`). `couple` writes a batch of independent draws as a sample without replacement in a random pattern,
so that the spread of the corrected estimate is no larger than with independent draws (`spread_le`), and `rule` is the step rule.
`half` and `inst` are the hypotheses of the limit theorems for the damping from two halves and for the factors of the present
algorithm. `step_rule` is the statement of `thm:step-rule` for halves without replacement.
-/

open Real Finset
open scoped RealInnerProductSpace

namespace RTS.BatchNoReplace

open BatchVar CutSharp

/-! ### Laws that do not change under permutations -/

section perm

variable {A : Type*} [Fintype A] [DecidableEq A] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Two different points can be moved to any two different points. -/
theorem two {a b x y : A} (ab : a ≠ b) (xy : x ≠ y) : ∃ τ : Equiv.Perm A, τ a = x ∧ τ b = y := by
  refine ⟨Equiv.swap (Equiv.swap a x b) y * Equiv.swap a x, ?_, ?_⟩
  · have k : x ≠ Equiv.swap a x b := fun h => ab (by
      have := congrArg (Equiv.swap a x) h
      rwa [Equiv.swap_apply_right, Equiv.swap_apply_self] at this)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne k xy]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

theorem perm_one (f : A → V) (a : A) :
    (Fintype.card A : ℝ) • ∑ σ : Equiv.Perm A, f (σ a) = (Fintype.card (Equiv.Perm A) : ℝ) • ∑ x, f x := by
  have t : ∀ x, ∑ σ : Equiv.Perm A, f (σ x) = ∑ σ : Equiv.Perm A, f (σ a) := fun x => by
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap a x)) fun σ : Equiv.Perm A => f (σ a)]
    exact sum_congr rfl fun σ _ => by simp
  have l : ∑ x, ∑ σ : Equiv.Perm A, f (σ x) = (Fintype.card A : ℝ) • ∑ σ : Equiv.Perm A, f (σ a) := by
    simp only [t, sum_const, card_univ, Nat.cast_smul_eq_nsmul]
  rw [← l, sum_comm]
  simp only [fun σ : Equiv.Perm A => Equiv.sum_comp σ f, sum_const, card_univ, Nat.cast_smul_eq_nsmul]

theorem perm_two (G : A → A → V) (G0 : ∀ a, G a a = 0) {a b : A} (ab : a ≠ b) :
    (Fintype.card A * (Fintype.card A - 1) : ℝ) • ∑ σ : Equiv.Perm A, G (σ a) (σ b) =
      (Fintype.card (Equiv.Perm A) : ℝ) • ∑ x, ∑ y, G x y := by
  have t : ∀ x y, ∑ σ : Equiv.Perm A, G (σ x) (σ y) = if x = y then 0 else ∑ σ : Equiv.Perm A, G (σ a) (σ b) := fun x y => by
    split_ifs with xy
    · subst xy; exact sum_eq_zero fun σ _ => G0 _
    · obtain ⟨τ, h1, h2⟩ := two ab xy
      rw [← Equiv.sum_comp (Equiv.mulRight τ) fun σ : Equiv.Perm A => G (σ a) (σ b)]
      exact sum_congr rfl fun σ _ => by simp [h1, h2]
  have l : ∑ x, ∑ y, ∑ σ : Equiv.Perm A, G (σ x) (σ y) = (Fintype.card A * (Fintype.card A - 1) : ℝ) • ∑ σ : Equiv.Perm A,
      G (σ a) (σ b) := by
    obtain ⟨T, hT⟩ : ∃ T, T = ∑ σ : Equiv.Perm A, G (σ a) (σ b) := ⟨_, rfl⟩
    rw [← hT] at t ⊢
    rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => t x y]
    have : ∀ x : A, ∑ y, (if x = y then (0 : V) else T) = ((Fintype.card A : ℝ) - 1) • T := fun x => by
      have : ∀ y, (if x = y then (0 : V) else T) = T - if x = y then T else 0 := fun y => by split_ifs <;> simp
      simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, sub_smul, one_smul,
          Nat.cast_smul_eq_nsmul]
    simp only [this, sum_const, card_univ, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [← l]
  have : ∀ x, ∑ y, ∑ σ : Equiv.Perm A, G (σ x) (σ y) = ∑ σ : Equiv.Perm A, ∑ y, G (σ x) y := fun x => by
    rw [sum_comm]; exact sum_congr rfl fun σ _ => Equiv.sum_comp σ fun y => G (σ x) y
  simp only [this]
  rw [sum_comm]
  simp only [fun σ : Equiv.Perm A => Equiv.sum_comp σ fun x => ∑ y, G x y, sum_const, card_univ, Nat.cast_smul_eq_nsmul]

variable {Ω J : Type*} [Fintype Ω] {p : Ω → ℝ} {X : Ω → J → A}

/-- The law of the random points `X ω j` does not change under a permutation of `A`. -/
def Sym (p : Ω → ℝ) (X : Ω → J → A) : Prop :=
  ∀ σ : Equiv.Perm A, ∃ e : Ω ≃ Ω, (∀ ω, p (e ω) = p ω) ∧ ∀ ω j, X (e ω) j = σ (X ω j)

theorem Sym.one (S : Sym p X) (f : A → V) (j : J) :
    (Fintype.card A : ℝ) • ∑ ω, p ω • f (X ω j) = (∑ ω, p ω) • ∑ x, f x := by
  have n0 : (Fintype.card (Equiv.Perm A) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have a : (Fintype.card (Equiv.Perm A) : ℝ) • ∑ ω, p ω • f (X ω j) = ∑ ω, p ω • ∑ σ : Equiv.Perm A, f (σ (X ω j)) := by
    have : ∀ σ : Equiv.Perm A, ∑ ω, p ω • f (X ω j) = ∑ ω, p ω • f (σ (X ω j)) := fun σ => by
      obtain ⟨e, h1, h2⟩ := S σ
      rw [← Equiv.sum_comp e]; exact sum_congr rfl fun ω _ => by rw [h1, h2]
    calc _ = ∑ _σ : Equiv.Perm A, ∑ ω, p ω • f (X ω j) := by rw [sum_const, card_univ, Nat.cast_smul_eq_nsmul]
      _ = ∑ σ : Equiv.Perm A, ∑ ω, p ω • f (σ (X ω j)) := sum_congr rfl fun σ _ => this σ
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun ω _ => smul_sum.symm
  refine smul_right_injective V n0 ?_
  change (Fintype.card (Equiv.Perm A) : ℝ) • ((Fintype.card A : ℝ) • ∑ ω, p ω • f (X ω j)) = (Fintype.card (Equiv.Perm A) : ℝ) • _
  rw [smul_comm, a, smul_sum]
  simp only [smul_comm (Fintype.card A : ℝ) (p _), perm_one]
  rw [← sum_smul, smul_comm]

theorem Sym.pair (S : Sym p X) (G : A → A → V) (G0 : ∀ a, G a a = 0) (i j : J) :
    (Fintype.card A * (Fintype.card A - 1) : ℝ) • ∑ ω, p ω • G (X ω i) (X ω j) =
      (∑ ω, p ω * if X ω i = X ω j then 0 else 1) • ∑ x, ∑ y, G x y := by
  have n0 : (Fintype.card (Equiv.Perm A) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have a : (Fintype.card (Equiv.Perm A) : ℝ) • ∑ ω, p ω • G (X ω i) (X ω j) =
      ∑ ω, p ω • ∑ σ : Equiv.Perm A, G (σ (X ω i)) (σ (X ω j)) := by
    have : ∀ σ : Equiv.Perm A, ∑ ω, p ω • G (X ω i) (X ω j) = ∑ ω, p ω • G (σ (X ω i)) (σ (X ω j)) := fun σ => by
      obtain ⟨e, h1, h2⟩ := S σ
      rw [← Equiv.sum_comp e]; exact sum_congr rfl fun ω _ => by rw [h1, h2, h2]
    calc _ = ∑ _σ : Equiv.Perm A, ∑ ω, p ω • G (X ω i) (X ω j) := by rw [sum_const, card_univ, Nat.cast_smul_eq_nsmul]
      _ = ∑ σ : Equiv.Perm A, ∑ ω, p ω • G (σ (X ω i)) (σ (X ω j)) := sum_congr rfl fun σ _ => this σ
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun ω _ => smul_sum.symm
  have b : ∀ ω, (Fintype.card A * (Fintype.card A - 1) : ℝ) • ∑ σ : Equiv.Perm A, G (σ (X ω i)) (σ (X ω j)) =
      (if X ω i = X ω j then (0 : ℝ) else 1) • ((Fintype.card (Equiv.Perm A) : ℝ) • ∑ x, ∑ y, G x y) := fun ω => by
    split_ifs with k
    · rw [k, zero_smul, sum_eq_zero fun σ _ => G0 _, smul_zero]
    · rw [one_smul]; exact perm_two G G0 k
  refine smul_right_injective V n0 ?_
  change (Fintype.card (Equiv.Perm A) : ℝ) • ((Fintype.card A * (Fintype.card A - 1) : ℝ) • ∑ ω, p ω • G (X ω i) (X ω j)) =
    (Fintype.card (Equiv.Perm A) : ℝ) • _
  rw [smul_comm, a, smul_sum]
  simp only [smul_comm (Fintype.card A * (Fintype.card A - 1) : ℝ) (p _), b, smul_smul (p _)]
  rw [← sum_smul, smul_comm]

end perm

/-! ### Samples without replacement -/

section sample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D J : Type*} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]

/-- All ordered samples of `card J` different points are equally likely. -/
noncomputable def pu (β : J ↪ D) : ℝ := (fun _ => (Fintype.card (J ↪ D) : ℝ)⁻¹) β

/-- The weight of a data point. -/
noncomputable def un (D : Type*) [Fintype D] : D → ℝ := fun _ => (Fintype.card D : ℝ)⁻¹

theorem pu_nonneg (β : J ↪ D) : 0 ≤ pu β := by unfold pu; positivity

theorem pu_sum (hB : Fintype.card J ≤ Fintype.card D) : ∑ β : J ↪ D, pu β = 1 := by
  have : Nonempty (J ↪ D) := Function.Embedding.nonempty_of_card_le hB
  have n0 : (Fintype.card (J ↪ D) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [pu, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ n0

theorem un_nonneg (x : D) : 0 ≤ un D x := by unfold un; positivity

theorem un_sum (hN : 1 ≤ Fintype.card D) : ∑ x, un D x = 1 := by
  have n0 : (Fintype.card D : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN
                                           linarith
  simp only [un, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ n0

theorem sym : Sym (pu (J := J) (D := D)) fun β j => β j :=
  fun σ => ⟨Equiv.embeddingCongr (Equiv.refl J) σ, fun _ => rfl, fun _ _ => rfl⟩

omit [DecidableEq J] in
/-- The sum over all pairs of differences. -/
theorem pairs (a : J → E) (e : E) : ∑ i, ∑ j, ⟪a i - a j, e⟫ • (a i - a j) =
    (2 * Fintype.card J : ℝ) • ∑ i, ⟪a i, e⟫ • a i - (2 : ℝ) • (⟪∑ i, a i, e⟫ • ∑ i, a i) := by
  have x : ∀ i j, ⟪a i - a j, e⟫ • (a i - a j) = ⟪a i, e⟫ • a i - ⟪a i, e⟫ • a j - ⟪a j, e⟫ • a i + ⟪a j, e⟫ • a j :=
      fun i j => by
    rw [inner_sub_left]; module
  simp only [x, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← smul_sum, ← sum_smul,
      ← sum_inner]
  module

omit [DecidableEq J] in
theorem pairs_sq (a : J → E) : ∑ i, ∑ j, ‖a i - a j‖ ^ 2 = 2 * Fintype.card J * ∑ i, ‖a i‖ ^ 2 - 2 * ‖∑ i, a i‖ ^ 2 := by
  have x : ∀ i j, ‖a i - a j‖ ^ 2 = ‖a i‖ ^ 2 - 2 * ⟪a i, a j⟫ + ‖a j‖ ^ 2 := fun i j => norm_sub_sq_real _ _
  have y : ∑ i, ∑ j, ⟪a i, a j⟫ = ‖∑ i, a i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; exact sum_congr rfl fun i _ => (inner_sum _ _ _).symm
  simp only [x, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [y]; ring

variable {ξ : D → E} {h : ℝ}

/-- The difference term of two scores. -/
noncomputable def dif (ξ : D → E) (e : E) (x y : D) : E := ⟪ξ x - ξ y, e⟫ • (ξ x - ξ y)

/-- The batch estimate from the pairs of differences. -/
theorem Zh_pairs (hN : 2 ≤ Fintype.card J) (h : ℝ) (β : J → D) (e : E) :
    Zh ξ h β e = (h ^ 2 / (2 * Fintype.card J ^ 2 * (Fintype.card J - 1)) : ℝ) • ∑ i, ∑ j, dif ξ e (β i) (β j) := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  have k := pairs (fun j => ξ (β j) - av ξ β) e
  rw [dev_sum (by omega), smul_zero, smul_zero, sub_zero] at k
  simp only [sub_sub_sub_cancel_right] at k
  simp only [dif]
  rw [Zh_apply, k, smul_smul]
  congr 1
  field_simp

omit [DecidableEq D] in
/-- The sum over all pairs of data points. -/
theorem all_pairs (hN : 1 ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0) (e : E) :
    ∑ x, ∑ y, dif ξ e x y = (2 * Fintype.card D ^ 2 : ℝ) • Cv (un D) ξ e := by
  have n0 : (Fintype.card D : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN
                                           linarith
  simp only [dif]
  have c : Cv (un D) ξ e = (Fintype.card D : ℝ)⁻¹ • ∑ x, ⟪ξ x, e⟫ • ξ x := by rw [Cv_apply, smul_sum]; rfl
  rw [pairs, hξ, smul_zero, smul_zero, sub_zero, c, smul_smul]
  congr 1
  field_simp

theorem apart (hB : Fintype.card J ≤ Fintype.card D) (i j : J) :
    ∑ β : J ↪ D, pu β * (if β i = β j then (0 : ℝ) else 1) = if i = j then 0 else 1 := by
  by_cases k : i = j
  · subst k; simp
  · have : ∀ β : J ↪ D, β i ≠ β j := fun β h => k (β.injective h)
    simp only [if_neg (this _), if_neg k, mul_one]
    exact pu_sum hB

theorem off (c : ℝ) : ∑ i : J, ∑ j : J, (if i = j then (0 : ℝ) else c) = Fintype.card J * (Fintype.card J - 1) * c := by
  have : ∀ i j : J, (if i = j then (0 : ℝ) else c) = c - if i = j then c else 0 := fun i j => by split_ifs <;> ring
  simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]; ring

/-- The pairs of a sample, on average. -/
theorem sample_pairs {V : Type*} [AddCommGroup V] [Module ℝ V] (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D)
    (G : D → D → V)
    (G0 : ∀ a, G a a = 0) : ∑ β : J ↪ D, pu β • ∑ i, ∑ j, G (β i) (β j) =
      (Fintype.card J * (Fintype.card J - 1) / (Fintype.card D * (Fintype.card D - 1)) : ℝ) • ∑ x, ∑ y, G x y := by
  have N2 : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN.trans hB
  have n0 : (Fintype.card D : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
  have k : ∀ i j, ∑ β : J ↪ D, pu β • G (β i) (β j) =
      ((Fintype.card D * (Fintype.card D - 1) : ℝ)⁻¹ * if i = j then 0 else 1) • ∑ x, ∑ y, G x y := fun i j => by
    have := (sym (J := J) (D := D)).pair G G0 i j
    rw [apart hB] at this
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ (mul_ne_zero n0 n1), one_smul]
  have l : ∑ β : J ↪ D, pu β • ∑ i, ∑ j, G (β i) (β j) = ∑ i, ∑ j, ∑ β : J ↪ D, pu β • G (β i) (β j) := by
    simp only [smul_sum]
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
  rw [l]
  simp only [k, ← sum_smul, ← mul_sum, off]
  congr 1
  field_simp

variable (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0)

include hN hB hξ

/-- The mean of the uncorrected estimate. -/
theorem mean (h : ℝ) (e : E) : ∑ β : J ↪ D, pu β • Zh ξ h β e =
    (h ^ 2 / Fintype.card J * (Fintype.card D / (Fintype.card D - 1)) : ℝ) • Cv (un D) ξ e := by
  have N2 : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN.trans hB
  have n0 : (Fintype.card D : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
  have B2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have b0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have b1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  simp only [Zh_pairs hN, smul_comm (pu _), ← smul_sum]
  rw [sample_pairs hN hB _ fun a => by simp [dif], all_pairs (by omega) hξ, smul_smul, smul_smul]
  congr 1
  field_simp

omit hN in
theorem av_mean (hJ : 1 ≤ Fintype.card J) : ∑ β : J ↪ D, pu β • av ξ β = 0 := by
  have n0 : (Fintype.card D : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast hJ.trans hB
                                           linarith
  have k : ∀ j, ∑ β : J ↪ D, pu β • ξ (β j) = 0 := fun j => by
    have := (sym (J := J) (D := D)).one ξ j
    rw [hξ, smul_zero] at this
    exact (smul_eq_zero.mp this).resolve_left n0
  simp only [av, smul_comm (pu _), ← smul_sum]
  rw [show ∑ β : J ↪ D, pu β • ∑ j, ξ (β j) = ∑ j, ∑ β : J ↪ D, pu β • ξ (β j) by simp only [smul_sum]; exact sum_comm]
  simp only [k, sum_const_zero, smul_zero]

/-- The covariance of the kick noise. -/
noncomputable def Zc (J : Type*) [Fintype J] (ξ : D → E) (h : ℝ) : E →L[ℝ] E :=
  (h ^ 2 / Fintype.card J * ((Fintype.card D - Fintype.card J) / (Fintype.card D - 1)) : ℝ) • Cv (un D) ξ

/-- **The covariance of the kick noise** for a sample without replacement. -/
theorem cov (h : ℝ) (e : E) : ⟪Zc J ξ h e, e⟫ = ∑ β : J ↪ D, pu β * (h * ⟪e, av ξ β⟫) ^ 2 := by
  have N2 : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN.trans hB
  have n0 : (Fintype.card D : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
  have B2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have b0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have b1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  have a : ∀ β : J ↪ D, (h * ⟪e, av ξ β⟫) ^ 2 = h ^ 2 / Fintype.card J * ∑ j, ⟪ξ (β j), e⟫ ^ 2 - (Fintype.card J - 1) *
      ⟪Zh ξ h β e, e⟫ := fun β => by
    have s : ∑ j, ⟪ξ (β j), e⟫ = Fintype.card J * ⟪e, av ξ β⟫ := by
      rw [av, inner_smul_right, inner_sum, ← mul_assoc, mul_inv_cancel₀ b0, one_mul]
      exact sum_congr rfl fun j _ => real_inner_comm _ _
    have t : ∑ j, ⟪ξ (β j) - av ξ β, e⟫ ^ 2 = ∑ j, ⟪ξ (β j), e⟫ ^ 2 - Fintype.card J * ⟪e, av ξ β⟫ ^ 2 := by
      have : ∀ j, ⟪ξ (β j) - av ξ β, e⟫ ^ 2 = ⟪ξ (β j), e⟫ ^ 2 - 2 * ⟪e, av ξ β⟫ * ⟪ξ (β j), e⟫ + ⟪e, av ξ β⟫ ^ 2 := fun j => by
        rw [inner_sub_left, real_inner_comm e (av ξ β)]; ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      rw [s]; ring
    rw [Zh_form, t]; field_simp; ring
  have c : ∀ j, ∑ β : J ↪ D, pu β * ⟪ξ (β j), e⟫ ^ 2 = ⟪Cv (un D) ξ e, e⟫ := fun j => by
    have := (sym (J := J) (D := D)).one (fun x => ⟪ξ x, e⟫ ^ 2) j
    rw [pu_sum hB] at this
    simp only [smul_eq_mul, one_mul] at this
    rw [Cv_form]
    simp only [un, ← mul_sum]
    rw [← this, ← mul_assoc, inv_mul_cancel₀ n0, one_mul]
  have d : ∑ β : J ↪ D, pu β * ⟪Zh ξ h β e, e⟫ = h ^ 2 / Fintype.card J * (Fintype.card D / (Fintype.card D - 1)) *
      ⟪Cv (un D) ξ e, e⟫ := by
    rw [← real_inner_smul_left, ← mean hN hB hξ h e, sum_inner]
    exact sum_congr rfl fun β _ => by rw [real_inner_smul_left]
  have l : ∑ β : J ↪ D, pu β * (h ^ 2 / Fintype.card J * ∑ j, ⟪ξ (β j), e⟫ ^ 2) = h ^ 2 * ⟪Cv (un D) ξ e, e⟫ := by
    have : ∀ β : J ↪ D, pu β * (h ^ 2 / Fintype.card J * ∑ j, ⟪ξ (β j), e⟫ ^ 2) = h ^ 2 / Fintype.card J * ∑ j,
        pu β * ⟪ξ (β j), e⟫ ^ 2 := fun β => by
      rw [← mul_sum]; ring
    simp only [this]
    rw [← mul_sum, sum_comm]
    simp only [c, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have m : ∑ β : J ↪ D, pu β * ((Fintype.card J - 1) * ⟪Zh ξ h β e, e⟫) = (Fintype.card J - 1) * ∑ β : J ↪ D,
      pu β * ⟪Zh ξ h β e, e⟫ := by
    rw [mul_sum]; exact sum_congr rfl fun β _ => by ring
  simp only [a, mul_sub, sum_sub_distrib]
  rw [l, m, d]
  change ⟪(h ^ 2 / Fintype.card J * ((Fintype.card D - Fintype.card J) / (Fintype.card D - 1)) : ℝ) • Cv (un D) ξ e, e⟫ = _
  rw [real_inner_smul_left]
  field_simp
  ring

/-- The estimate with the factor `1 - B / N` for the finite population. -/
noncomputable def Zw (ξ : D → E) (h : ℝ) (β : J → D) : E →L[ℝ] E := (1 - Fintype.card J / Fintype.card D : ℝ) • Zh ξ h β

/-- **The corrected estimate is unbiased** for the covariance of the kick noise. -/
theorem unbiased (h : ℝ) (e : E) : ∑ β : J ↪ D, pu β • Zw ξ h β e = Zc J ξ h e := by
  have N2 : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN.trans hB
  have n0 : (Fintype.card D : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
  have B2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have b0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  change ∑ β : J ↪ D, pu β • ((1 - Fintype.card J / Fintype.card D : ℝ) • Zh ξ h β e) =
    (h ^ 2 / Fintype.card J * ((Fintype.card D - Fintype.card J) / (Fintype.card D - 1)) : ℝ) • Cv (un D) ξ e
  simp only [smul_comm (pu _), ← smul_sum]
  rw [mean hN hB hξ, smul_smul]
  congr 1
  field_simp

end sample

/-! ### Independent draws as samples in a random pattern -/

section couple

variable {D J : Type*} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]

/-- The number of samples that contain all points of `a`. -/
noncomputable def ct (a : J → D) : ℕ := (univ.filter fun β : J ↪ D => ∀ j, ∃ i, β i = a j).card

theorem ct_perm (σ : Equiv.Perm D) (a : J → D) : ct (fun j => σ (a j)) = ct a := by
  refine (card_equiv (Equiv.embeddingCongr (Equiv.refl J) σ) fun β => ?_).symm
  simp only [mem_filter, mem_univ, true_and]
  exact forall_congr' fun j => exists_congr fun i => (σ.apply_eq_iff_eq (x := β i) (y := a j)).symm

theorem ct_emb (β β' : J ↪ D) (τ : J → J) : ct (fun j => β (τ j)) = ct fun j => β' (τ j) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_smul_eq_embedding β β'
  have k : ∀ i, σ (β i) = β' i := fun i => DFunLike.congr_fun hσ i
  rw [← ct_perm σ]; simp only [k]

theorem ct_pos (hB : Fintype.card J ≤ Fintype.card D) (a : J → D) : 0 < ct a := by
  obtain ⟨T, h1, h2⟩ := exists_superset_card_eq (s := univ.image a) (card_image_le.trans card_univ.le) hB
  let e : J ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_coe, h2])
  refine card_pos.mpr ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  exact fun j => ⟨e.symm ⟨a j, h1 (mem_image_of_mem a (mem_univ j))⟩, by simp⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem count (hB : Fintype.card J ≤ Fintype.card D) (F : (J → D) → V) :
    ∑ β : J ↪ D, ∑ τ : J → J, (ct (fun j => β (τ j)) : ℝ)⁻¹ • F (fun j => β (τ j)) = ∑ a : J → D, F a := by
  have k : ∀ β : J ↪ D, ∑ τ : J → J, (ct (fun j => β (τ j)) : ℝ)⁻¹ • F (fun j => β (τ j)) =
      ∑ a : J → D, if ∀ j, ∃ i, β i = a j then (ct a : ℝ)⁻¹ • F a else 0 := fun β => by
    refine Fintype.sum_of_injective (fun (τ : J → J) j => β (τ j)) (fun τ τ' h => funext fun j => β.injective (congrFun h j)) _ _
      (fun a ha => if_neg fun h => ha ?_) fun τ => (if_pos fun j => ⟨τ j, rfl⟩).symm
    choose τ hτ using h
    exact ⟨τ, funext hτ⟩
  simp only [k]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have c : (ct a : ℝ) ≠ 0 := by exact_mod_cast (ct_pos hB a).ne'
  rw [← sum_filter, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  change ((ct a : ℝ) * (ct a : ℝ)⁻¹) • F a = F a
  rw [mul_inv_cancel₀ c, one_smul]

/-- The law of the pattern: `τ j` is the place in the sample of the `j`-th independent draw. -/
noncomputable def qt (j₀ : J ↪ D) (τ : J → J) : ℝ :=
  Fintype.card (J ↪ D) * (Fintype.card D : ℝ)⁻¹ ^ Fintype.card J * (ct fun j => j₀ (τ j) : ℝ)⁻¹

theorem qt_nonneg (j₀ : J ↪ D) (τ : J → J) : 0 ≤ qt j₀ τ := by unfold qt; positivity

/-- **A batch of independent draws is a sample without replacement in an independent random pattern.** -/
theorem couple (hB : Fintype.card J ≤ Fintype.card D) (j₀ : J ↪ D) (F : (J → D) → V) :
    ∑ a : J → D, pr (un D) a • F a = ∑ β : J ↪ D, pu β • ∑ τ, qt j₀ τ • F fun j => β (τ j) := by
  have n0 : (Fintype.card (J ↪ D) : ℝ) ≠ 0 := by
    have : Nonempty (J ↪ D) := ⟨j₀⟩
    exact_mod_cast Fintype.card_ne_zero
  have p : ∀ a : J → D, pr (un D) a = (Fintype.card D : ℝ)⁻¹ ^ Fintype.card J := fun a => by simp [pr, un]
  simp only [p, ← smul_sum]
  rw [← count hB F, smul_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [smul_sum, smul_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [smul_smul, smul_smul, ct_emb β j₀ τ]
  congr 1
  simp only [pu, qt]
  field_simp

theorem qt_sum (hB : Fintype.card J ≤ Fintype.card D) (hJ : 1 ≤ Fintype.card J) (j₀ : J ↪ D) : ∑ τ, qt j₀ τ = 1 := by
  have := couple hB j₀ fun _ => (1 : ℝ)
  simp only [smul_eq_mul, mul_one, ← sum_mul, pu_sum hB, one_mul] at this
  rw [← this, pr_sum (un_sum (hJ.trans hB))]

theorem qt_sym (j₀ : J ↪ D) : Sym (qt j₀) fun (τ : J → J) j => τ j := fun κ =>
  ⟨Equiv.arrowCongr (Equiv.refl J) κ, fun τ => by
    have : ct (fun j => j₀ (κ (τ j))) = ct fun j => j₀ (τ j) := ct_emb (κ.toEmbedding.trans j₀) j₀ τ
    simp only [qt]
    congr 2
    exact_mod_cast this, fun _ _ => rfl⟩

/-- The chance that two draws are different points. -/
theorem qt_apart (hB : Fintype.card J ≤ Fintype.card D) (hJ : 1 ≤ Fintype.card J) (j₀ : J ↪ D) (i j : J) :
    ∑ τ, qt j₀ τ * (if τ i = τ j then (0 : ℝ) else 1) = if i = j then (0 : ℝ) else 1 - 1 / Fintype.card D := by
  by_cases ij : i = j
  · subst ij; simp
  have n0 : (Fintype.card D : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast hJ.trans hB
                                           linarith
  have k := couple hB j₀ fun a => if a i = a j then (0 : ℝ) else 1
  simp only [smul_eq_mul, Function.Embedding.apply_eq_iff_eq, ← sum_mul, pu_sum hB, one_mul] at k
  rw [if_neg ij, ← k]
  change Ex (un D) (fun a : J → D => if a i = a j then (0 : ℝ) else 1) = _
  rw [Ex_pair (un_sum (hJ.trans hB)) ij fun x y => if x = y then (0 : ℝ) else 1]
  have : ∀ x : D, ∑ y, un D y * (if x = y then (0 : ℝ) else 1) = 1 - 1 / Fintype.card D := fun x => by
    have : ∀ y, un D y * (if x = y then (0 : ℝ) else 1) = un D y - if x = y then un D y else 0 := fun y => by split_ifs <;> ring
    simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
    rw [un_sum (hJ.trans hB), un, one_div]
  simp only [this, ← sum_mul]
  rw [un_sum (hJ.trans hB), one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ξ : D → E} {h : ℝ}

/-- The mean of the estimate from independent draws, given the sample. -/
theorem cond (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (j₀ : J ↪ D) (β : J → D) (e : E) :
    ∑ τ, qt j₀ τ • Zh ξ h (fun j => β (τ j)) e = (1 - 1 / Fintype.card D : ℝ) • Zh ξ h β e := by
  have B2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have b0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have b1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  have k : ∀ i j, ∑ τ, qt j₀ τ • dif ξ e (β (τ i)) (β (τ j)) =
      ((Fintype.card J * (Fintype.card J - 1) : ℝ)⁻¹ * if i = j then (0 : ℝ) else 1 - 1 / Fintype.card D) • ∑ x, ∑ y, dif ξ e
          (β x) (β y) := fun i j => by
    have := (qt_sym j₀).pair (fun x y => dif ξ e (β x) (β y)) (fun a => by simp [dif]) i j
    rw [qt_apart hB (by omega)] at this
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ (mul_ne_zero b0 b1), one_smul]
  have l : ∑ τ, qt j₀ τ • ∑ i, ∑ j, dif ξ e (β (τ i)) (β (τ j)) = ∑ i, ∑ j, ∑ τ, qt j₀ τ • dif ξ e (β (τ i)) (β (τ j)) := by
    simp only [smul_sum]
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
  simp only [Zh_pairs hN, smul_comm (qt j₀ _), ← smul_sum]
  rw [l]
  simp only [k, ← sum_smul, ← mul_sum, off]
  rw [smul_comm (1 - 1 / Fintype.card D : ℝ)]
  congr 2
  field_simp

/-- **The spread of the corrected estimate** is no larger than the one for independent draws, scaled to the same mean. -/
theorem spread_le (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (h : ℝ) (e : E) :
    ∑ β : J ↪ D, pu β * ‖Zw ξ h β e - Zc J ξ h e‖ ^ 2 ≤ ((Fintype.card D - Fintype.card J) / (Fintype.card D - 1) : ℝ) ^ 2 *
      Ex (un D) fun a : J → D => ‖Zh ξ h a e - (h ^ 2 / Fintype.card J : ℝ) • Cv (un D) ξ e‖ ^ 2 := by
  have N2 : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN.trans hB
  have n0 : (Fintype.card D : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
  obtain ⟨j₀⟩ : Nonempty (J ↪ D) := Function.Embedding.nonempty_of_card_le hB
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (Fintype.card D - Fintype.card J) / (Fintype.card D - 1) := ⟨_, rfl⟩
  have k : ∀ β : J ↪ D, Zw ξ h β e - Zc J ξ h e =
      θ • ∑ τ, qt j₀ τ • (Zh ξ h (fun j => β (τ j)) e - (h ^ 2 / Fintype.card J : ℝ) • Cv (un D) ξ e) := fun β => by
    simp only [smul_sub (qt j₀ _), sum_sub_distrib]
    rw [cond hN hB, ← sum_smul, qt_sum hB (by omega), one_smul, smul_sub, smul_smul, smul_smul]
    change (1 - Fintype.card J / Fintype.card D : ℝ) • Zh ξ h β e -
      (h ^ 2 / Fintype.card J * ((Fintype.card D - Fintype.card J) / (Fintype.card D - 1)) : ℝ) • Cv (un D) ξ e = _
    rw [← hθ, mul_comm (h ^ 2 / _)]
    congr 2
    rw [hθ]; field_simp
  have c := couple hB j₀ fun a => ‖Zh ξ h a e - (h ^ 2 / Fintype.card J : ℝ) • Cv (un D) ξ e‖ ^ 2
  simp only [smul_eq_mul] at c
  rw [← hθ]
  change _ ≤ θ ^ 2 * ∑ a : J → D, pr (un D) a * ‖Zh ξ h a e - (h ^ 2 / Fintype.card J : ℝ) • Cv (un D) ξ e‖ ^ 2
  rw [c, mul_sum]
  refine sum_le_sum fun β _ => ?_
  rw [k, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have j := norm_mean_le (qt_nonneg j₀) (qt_sum hB (by omega) j₀)
    fun τ => Zh ξ h (fun j => β (τ j)) e - (h ^ 2 / Fintype.card J : ℝ) • Cv (un D) ξ e
  calc _ ≤ pu β * (θ ^ 2 * ∑ τ, qt j₀ τ * ‖Zh ξ h (fun j => β (τ j)) e - (h ^ 2 / Fintype.card J : ℝ) • Cv (un D) ξ e‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j (sq_nonneg _)) (pu_nonneg β)
    _ = _ := by ring

end couple

/-! ### The step rule -/

section rule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D J : Type*} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] {ξ : D → E} {h : ℝ}

theorem fpc (hB : Fintype.card J ≤ Fintype.card D) : 0 ≤ (1 - Fintype.card J / Fintype.card D : ℝ) :=
  sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hB) (Nat.cast_nonneg _))

/-- The corrected estimate is the uncorrected one with `h √(1 - B / N)` in place of `h`. -/
theorem Zw_eq (hB : Fintype.card J ≤ Fintype.card D) (h : ℝ) (β : J → D) : Zw ξ h β =
    Zh ξ (h * √(1 - Fintype.card J / Fintype.card D)) β := by
  unfold Zw Zh
  rw [smul_smul, mul_pow, sq_sqrt (fpc hB)]
  congr 1; ring

theorem Zw_sym (h : ℝ) (β : J → D) (x y : E) : ⟪Zw ξ h β x, y⟫ = ⟪x, Zw ξ h β y⟫ := by
  change ⟪(1 - Fintype.card J / Fintype.card D : ℝ) • Zh ξ h β x, y⟫ = ⟪x, (1 - Fintype.card J / Fintype.card D : ℝ) • Zh ξ h β y⟫
  rw [real_inner_smul_left, real_inner_smul_right, Zh_sym]

theorem Zw_nonneg (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (h : ℝ) (β : J → D) (x : E) : 0 ≤
    ⟪Zw ξ h β x, x⟫ := by
  have B2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have b1 : 0 < (Fintype.card J : ℝ) - 1 := by linarith
  rw [Zw_eq hB, Zh_form]
  positivity

theorem dev_sq (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0) :
    ∑ β : J ↪ D, pu β * ∑ j, ‖ξ (β j) - av ξ β‖ ^ 2 = (Fintype.card J - 1) * (Fintype.card D / (Fintype.card D - 1)) * tr
        (un D) ξ := by
  have N2 : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN.trans hB
  have n0 : (Fintype.card D : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
  have B2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have b0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have a : ∀ β : J ↪ D, ∑ j, ‖ξ (β j) - av ξ β‖ ^ 2 = (2 * Fintype.card J : ℝ)⁻¹ * ∑ i, ∑ j, ‖ξ (β i) -
      ξ (β j)‖ ^ 2 := fun β => by
    have k := pairs_sq fun j => ξ (β j) - av ξ β
    rw [dev_sum (by omega), norm_zero] at k
    simp only [sub_sub_sub_cancel_right] at k
    rw [k]; field_simp; ring
  have b := sample_pairs (J := J) (V := ℝ) hN hB (fun x y => ‖ξ x - ξ y‖ ^ 2) fun a => by simp
  have c : ∑ x, ∑ y, ‖ξ x - ξ y‖ ^ 2 = 2 * Fintype.card D ^ 2 * tr (un D) ξ := by
    rw [pairs_sq, hξ, norm_zero, tr]
    simp only [un, ← mul_sum]
    field_simp; ring
  simp only [smul_eq_mul] at b
  have d : ∀ β : J ↪ D, pu β * ((2 * Fintype.card J : ℝ)⁻¹ * ∑ i, ∑ j, ‖ξ (β i) - ξ (β j)‖ ^ 2) =
      (2 * Fintype.card J : ℝ)⁻¹ * (pu β * ∑ i, ∑ j, ‖ξ (β i) - ξ (β j)‖ ^ 2) := fun β => by ring
  simp only [a, d]
  rw [← mul_sum, b, c]
  field_simp

theorem Zc_apply (h : ℝ) (e : E) : Zc J ξ h e =
    (h ^ 2 / Fintype.card J * ((Fintype.card D - Fintype.card J) / (Fintype.card D - 1)) : ℝ) • Cv (un D) ξ e := rfl

/-- **The rule for the step size without replacement.** With the corrected estimate the bounds are the ones for independent draws:
the mean largest eigenvalue `z` bounds the noise and the spread, with the same `ζ(B, κ, z)`. -/
theorem rule (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0) {κ z : ℝ} (κ0 : 0 ≤ κ)
    (z0 : 0 < z)
    (l : (J ↪ D) → ℝ) (l0 : ∀ β, 0 ≤ l β) (hl : ∀ (β : J ↪ D) x, ⟪Zw ξ h β x, x⟫ ≤ l β * ‖x‖ ^ 2) (hz : ∑ β : J ↪ D,
        pu β * l β ≤ z)
    (hκ : ∀ e, ∑ x, un D x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr (un D) ξ * ⟪Cv (un D) ξ e, e⟫) :
    (∀ e, ⟪Zc J ξ h e, e⟫ ≤ z * ‖e‖ ^ 2) ∧
    ∀ e, ∑ β : J ↪ D, pu β * ‖Zw ξ h β e - Zc J ξ h e‖ ^ 2 ≤ (κ * (1 - 1 / Fintype.card J) + 1 / (Fintype.card J - 1)) * z *
        ⟪Zc J ξ h e, e⟫ := by
  have D1 : 1 ≤ Fintype.card D := by omega
  have hξ' : ∑ x, un D x • ξ x = 0 := by simp only [un, ← smul_sum]; rw [hξ, smul_zero]
  have sp := fun e => (spread_le (ξ := ξ) hN hB h e).trans_eq (congrArg _ (spread (J := J) (un_sum D1) hξ' hN h e))
  have dv := dev_sq (J := J) hN hB hξ
  have mn := fun e => unbiased (J := J) hN hB hξ h e
  have φ0 := fpc (D := D) hB
  have N2 : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN.trans hB
  have BN : (Fintype.card J : ℝ) ≤ Fintype.card D := by exact_mod_cast hB
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Fintype.card D := ⟨_, rfl⟩
  obtain ⟨N, hNN⟩ : ∃ N : ℝ, N = Fintype.card J := ⟨_, rfl⟩
  have N2' : (2 : ℝ) ≤ N := by rw [hNN]; exact_mod_cast hN
  have n0 : 0 < N := by linarith
  have n1 : 0 < N - 1 := by linarith
  rw [← hM] at N2 BN
  rw [← hNN] at BN
  have m0 : 0 < M := by linarith
  have m1 : 0 < M - 1 := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (M - N) / (M - 1) := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (by linarith) m1.le
  have Ze : ∀ e, Zc J ξ h e = (h ^ 2 / N * θ) • Cv (un D) ξ e := fun e => by rw [Zc_apply, hθ, hNN, hM]
  have Zf : ∀ e, ⟪Zc J ξ h e, e⟫ = h ^ 2 / N * θ * ⟪Cv (un D) ξ e, e⟫ := fun e => by rw [Ze, real_inner_smul_left]
  have C0 : ∀ e, 0 ≤ ⟪Cv (un D) ξ e, e⟫ :=
      fun e => by rw [Cv_form]; exact sum_nonneg fun x _ => mul_nonneg (un_nonneg x) (sq_nonneg _)
  have Z0 : ∀ e, 0 ≤ ⟪Zc J ξ h e, e⟫ := fun e => by rw [Zf]; exact mul_nonneg (by positivity) (C0 e)
  have Zz : ∀ e, ⟪Zc J ξ h e, e⟫ ≤ z * ‖e‖ ^ 2 := fun e => by
    have : ⟪Zc J ξ h e, e⟫ = ∑ β : J ↪ D, pu β * ⟪Zw ξ h β e, e⟫ := by
      rw [← mn e, sum_inner]; exact sum_congr rfl fun β _ => real_inner_smul_left _ _ _
    rw [this]
    calc _ ≤ ∑ β : J ↪ D, pu β * (l β * ‖e‖ ^ 2) := sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hl β e) (pu_nonneg β)
      _ = (∑ β : J ↪ D, pu β * l β) * ‖e‖ ^ 2 := by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hz (sq_nonneg _)
  have Zs : ∀ x y, ⟪Zc J ξ h x, y⟫ = ⟪x, Zc J ξ h y⟫ := fun x y => by
    rw [← mn x, ← mn y, sum_inner, inner_sum]
    exact sum_congr rfl fun β _ => by rw [real_inner_smul_left, real_inner_smul_right, Zw_sym]
  have Zn : ∀ e, ‖Zc J ξ h e‖ ^ 2 ≤ z * ⟪Zc J ξ h e, e⟫ := fun e => DampCov.cs Zs Z0 Zz z0 e
  -- the total noise
  have T : h ^ 2 / N * θ * tr (un D) ξ ≤ (N - 1) * z := by
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = 1 - N / M := ⟨_, rfl⟩
    rw [← hM, ← hNN, ← hφ] at φ0
    have a : ∀ β : J ↪ D, φ * h ^ 2 / (N * (N - 1)) * ∑ j, ‖ξ (β j) - av ξ β‖ ^ 2 ≤ (N - 1) * l β := fun β => by
      have t := trace_le (J := J) (fun j => √(φ * h ^ 2 / (N * (N - 1))) • (ξ (β j) - av ξ β))
        (by rw [← smul_sum, dev_sum (by omega), smul_zero]) (l0 β) (fun x => by
          have := hl β x
          change ⟪(1 - Fintype.card J / Fintype.card D : ℝ) • Zh ξ h β x, x⟫ ≤ _ at this
          rw [real_inner_smul_left, Zh_form, ← hNN, ← hM, ← hφ] at this
          refine le_trans (le_of_eq ?_) this
          rw [← mul_assoc, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [real_inner_smul_left, mul_pow, sq_sqrt (by positivity)]; ring) (by omega)
      rw [← hNN] at t
      refine le_trans (le_of_eq ?_) t
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt (by positivity)]
    have b : ∑ β : J ↪ D, pu β * (φ * h ^ 2 / (N * (N - 1)) * ∑ j, ‖ξ (β j) - av ξ β‖ ^ 2) ≤ ∑ β : J ↪ D,
        pu β * ((N - 1) * l β) :=
      sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (a β) (pu_nonneg β)
    have b1 : ∑ β : J ↪ D, pu β * (φ * h ^ 2 / (N * (N - 1)) * ∑ j, ‖ξ (β j) - av ξ β‖ ^ 2) = h ^ 2 / N * θ * tr (un D) ξ := by
      have : ∀ β : J ↪ D, pu β * (φ * h ^ 2 / (N * (N - 1)) * ∑ j, ‖ξ (β j) - av ξ β‖ ^ 2) =
          φ * h ^ 2 / (N * (N - 1)) * (pu β * ∑ j, ‖ξ (β j) - av ξ β‖ ^ 2) := fun β => by ring
      simp only [this]
      rw [← mul_sum, dv, ← hM, ← hNN, hφ, hθ]
      field_simp
    have b2 : ∑ β : J ↪ D, pu β * ((N - 1) * l β) = (N - 1) * ∑ β : J ↪ D, pu β * l β := by
      rw [mul_sum]; exact sum_congr rfl fun β _ => by ring
    rw [b1, b2] at b
    exact b.trans (mul_le_mul_of_nonneg_left hz n1.le)
  rw [← hNN]
  refine ⟨Zz, fun e => ?_⟩
  have s := sp e
  rw [← hNN, ← hM, ← hθ] at s
  refine s.trans ?_
  have k := hκ e
  have ze : ‖Zc J ξ h e‖ ^ 2 = (h ^ 2 / N * θ) ^ 2 * ‖Cv (un D) ξ e‖ ^ 2 :=
      by rw [Ze, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have zn := Zn e
  have q0 := Z0 e
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ⟪Zc J ξ h e, e⟫ := ⟨_, rfl⟩
  have hQ' : h ^ 2 / N * θ * ⟪Cv (un D) ξ e, e⟫ = Q := by rw [hQ, Zf]
  obtain ⟨t, ht⟩ : ∃ t, t = h ^ 2 / N * θ * tr (un D) ξ := ⟨_, rfl⟩
  rw [← hQ] at zn q0 ⊢
  rw [← ht] at T
  calc _ ≤ θ ^ 2 * (h ^ 4 / N ^ 3 * (κ * tr (un D) ξ * ⟪Cv (un D) ξ e, e⟫ +
          (tr (un D) ξ * ⟪Cv (un D) ξ e, e⟫ + ‖Cv (un D) ξ e‖ ^ 2) / (N - 1))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg _)
        linarith [sq_nonneg ‖Cv (un D) ξ e‖]
    _ = κ / N * (t * Q) + 1 / (N * (N - 1)) * (t * Q + ‖Zc J ξ h e‖ ^ 2) := by
        rw [ze, ← hQ', ht]; field_simp
    _ ≤ κ / N * ((N - 1) * z * Q) + 1 / (N * (N - 1)) * ((N - 1) * z * Q + z * Q) := by
        have := mul_le_mul_of_nonneg_right T q0
        have p1 : 0 ≤ κ / N := by positivity
        have p2 : 0 ≤ 1 / (N * (N - 1)) := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left this p1) (mul_le_mul_of_nonneg_left (add_le_add this zn) p2)
    _ = _ := by field_simp; ring

end rule

/-! ### The damping from two halves -/

section halves

open MeasureTheory AlgoTwo NoiseLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D J : Type*} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] {ξ : D → E} {h : ℝ}

/-- The estimate from one half that was drawn without replacement, for the kick noise of the whole batch. -/
noncomputable def Rw (ξ : D → E) (h : ℝ) (β : J → D) : E →L[ℝ] E := (1 / 2 : ℝ) • Zw ξ h β

/-- **A half that is drawn without replacement** satisfies the conditions of `CutSharp`. The two halves are independent of each
other. -/
theorem half (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0) (h : ℝ) :
    Half (pu (J := J) (D := D)) (fun β => Rw ξ h β) (fun β => av ξ β) h where
  p0 := pu_nonneg
  p1 := pu_sum hB
  sym := fun β x y => by
    change ⟪(1 / 2 : ℝ) • Zw ξ h β x, y⟫ = ⟪x, (1 / 2 : ℝ) • Zw ξ h β y⟫
    rw [real_inner_smul_left, real_inner_smul_right, Zw_sym]
  nn := fun β x => by
    change 0 ≤ ⟪(1 / 2 : ℝ) • Zw ξ h β x, x⟫
    rw [real_inner_smul_left]
    exact mul_nonneg (by norm_num) (Zw_nonneg hN hB h _ x)
  hv := av_mean hB hξ (by omega)
  unb := fun e => by
    rw [← cov hN hB hξ h e, ← unbiased hN hB hξ h e, sum_inner, mul_sum]
    refine sum_congr rfl fun β _ => ?_
    change _ * ⟪(1 / 2 : ℝ) • Zw ξ h β e, e⟫ = _
    rw [real_inner_smul_left, real_inner_smul_left]; ring

theorem half_cov (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0) (e : E) :
    ∑ β : J ↪ D, pu β * ⟪Rw ξ h β e, e⟫ = 1 / 2 * ⟪Zc J ξ h e, e⟫ := by
  rw [(half hN hB hξ h).unb, cov hN hB hξ h e]

variable [FiniteDimensional ℝ E]

/-- **One step of the algorithm for batches without replacement.** The estimates have the factor `φ = 1 - B / (2 N)`. The rest is
the step of `CutSharp.algo2`. -/
noncomputable def algo (φ h γ ω : ℝ) (G₁ G₂ : E → J → E) (x v ζ : E) : E × E :=
  let y := x + (h / 2) • v
  let v₁ := damp2 (h * √φ) ω (G₁ y) (G₂ y) v + (h / 2) • (avg (G₁ y) + avg (G₂ y))
  (y + (h / 2) • v₁, exp (-γ * h) • v₁ + √(1 - exp (-2 * γ * h)) • ζ)

variable {H : E →L[ℝ] E} {m : E} {γ ω : ℝ}

theorem algo_eq (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (β : (J ↪ D) × (J ↪ D)) (x v ζ : E) :
    algo (1 - Fintype.card J / Fintype.card D) h γ ω (fun y j => -H (y - m) + ξ (β.1 j)) (fun y j => -H (y - m) +
        ξ (β.2 j)) x v ζ =
      stp H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) (Ks (fun b : (J ↪ D) × (J ↪ D) => cutm ω (Rw ξ h b.1))
          (fun b => cutm ω (Rw ξ h b.2)) β)
        (nv (fun b : J ↪ D => av ξ b) β) ((x, v), ζ) := by
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = x + (h / 2) • v := ⟨_, rfl⟩
  have k : damp2 (h * √(1 - Fintype.card J / Fintype.card D)) ω (fun j => -H (y - m) + ξ (β.1 j)) (fun j => -H (y - m) +
      ξ (β.2 j)) v +
      (h / 2) • (avg (fun j => -H (y - m) + ξ (β.1 j)) + avg (fun j => -H (y - m) + ξ (β.2 j))) =
      Ks (fun b : (J ↪ D) × (J ↪ D) => cutm ω (Rw ξ h b.1)) (fun b => cutm ω (Rw ξ h b.2)) β v +
        h • (-H (y - m) + nv (fun b : J ↪ D => av ξ b) β) := by
    have e1 : ∀ u, Ks (fun b : (J ↪ D) × (J ↪ D) => cutm ω (Rw ξ h b.1)) (fun b => cutm ω (Rw ξ h b.2)) β u =
        u - (1 / 2 : ℝ) • Xm (cutm ω (Rw ξ h β.1)) (cutm ω (Rw ξ h β.2)) u := fun u => rfl
    rw [e1, Xm_apply]
    simp only [damp2, hest, est_batch hN, avg_batch, Rw, Zw_eq hB, nv]
    module
  simp only [algo, stp, ← hy, k]

variable [MeasurableSpace E] [BorelSpace E]

/-- The law of the algorithm. -/
noncomputable def law (J : Type*) [Fintype J] [DecidableEq J] (ξ : D → E) (ω : ℝ) (H : E →L[ℝ] E) (m : E) (h γ : ℝ)
    (X : Measure (E × E)) (k : ℕ) : Measure (E × E) :=
  chain2 (pu (J := J) (D := D)) (fun β => Rw ξ h β) (fun β => av ξ β) ω H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k

/-- **The bounds for the algorithm** with halves without replacement are the ones for independent draws. -/
theorem limit (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, 1 / 2 * ⟪Zc J ξ h e, e⟫ ≤ 0.4 * ‖e‖ ^ 2)
    {l : (J ↪ D) → ℝ} (l0 : ∀ β, 0 ≤ l β) (hl : ∀ (β : J ↪ D) x, ⟪Rw ξ h β x, x⟫ ≤ (3 / 2 + l β) * ‖x‖ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.841 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤
        max 1.146 (1 + 0.354 * (∑ β : J ↪ D, pu β * l β) * ((1 + exp (-γ * h)) / (1 - exp (-γ * h)))) * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law J ξ (3 / 2) H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ :=
  half_num (half hN hB hξ h) sH posH h0 hγ hH (fun e => by rw [half_cov hN hB hξ]; exact hz e) l0 hl

/-- The algorithm is stable for every noise. -/
theorem free (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) {l : (J ↪ D) → ℝ} (l0 : ∀ β, 0 ≤ l β)
    (hl : ∀ (β : J ↪ D) x, ⟪Rw ξ h β x, x⟫ ≤ (3 / 2 + l β) * ‖x‖ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.514 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤
        max 1.485 (1 + 0.944 * (∑ β : J ↪ D, pu β * l β) * ((1 + exp (-γ * h)) / (1 - exp (-γ * h)))) * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law J ξ (3 / 2) H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ :=
  half_free (half hN hB hξ h) sH posH h0 hγ hH l0 hl

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The step rule bounds the share of the noise that the cut `ω` removes.** -/
theorem half_share (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0) (ω0 : 0 < ω) {κ z : ℝ}
    (κ0 : 0 ≤ κ) (z0 : 0 < z) (l : (J ↪ D) → ℝ) (l0 : ∀ β, 0 ≤ l β) (hl : ∀ (β : J ↪ D) x, ⟪Rw ξ h β x, x⟫ ≤ l β * ‖x‖ ^ 2)
    (hz : ∑ β : J ↪ D, pu β * l β ≤ z)
    (hκ : ∀ e, ∑ x, un D x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr (un D) ξ * ⟪Cv (un D) ξ e, e⟫)
    (hs : z + StepRule.zeta J κ z < 4 * ω) (e : E) :
    ∑ β : J ↪ D, pu β * ⟪Rw ξ h β e, e⟫ ≤
      (1 - (z + StepRule.zeta J κ z) / (4 * ω))⁻¹ * ⟪Cm (pu (J := J) (D := D)) (fun β => Rw ξ h β) ω e, e⟫ + 0 * ‖e‖ ^ 2 := by
  have T := half (J := J) hN hB hξ h
  have re : ∀ (β : J ↪ D) x, Zw ξ h β x = (2 : ℝ) • Rw ξ h β x := fun β x => by
    change _ = (2 : ℝ) • ((1 / 2 : ℝ) • Zw ξ h β x); rw [smul_smul]; norm_num
  obtain ⟨r1, r2⟩ := rule (J := J) (h := h) (z := 2 * z) hN hB hξ κ0 (by linarith) (fun β => 2 * l β)
      (fun β => by linarith [l0 β])
    (fun β x => by rw [re, real_inner_smul_left]; linarith [hl β x]) (by
      have : ∑ β : J ↪ D, pu β * (2 * l β) = 2 * ∑ β : J ↪ D, pu β * l β := by
        rw [mul_sum]; exact sum_congr rfl fun β _ => by ring
      rw [this]; linarith) hκ
  have Z0 : ∀ e, 0 ≤ ⟪Zc J ξ h e, e⟫ := fun e => by
    rw [cov hN hB hξ]; exact sum_nonneg fun b _ => mul_nonneg (pu_nonneg b) (sq_nonneg _)
  have sq := StepRule.mean_sq (K := fun β : J ↪ D => Zw ξ h β) (Z := Zc J ξ h) pu_nonneg (pu_sum hB)
    (unbiased hN hB hξ h) (fun β => Zw_sym h β) Z0 (by linarith : 0 < 2 * z) r1 r2
  refine T.share ω0 (σ := z + StepRule.zeta J κ z) (fun e => ?_) hs e
  have k1 := sq e
  have k2 : ∑ β : J ↪ D, pu β * ‖Zw ξ h β e‖ ^ 2 = 4 * ∑ β : J ↪ D, pu β * ‖Rw ξ h β e‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [re, norm_smul, mul_pow]; norm_num; ring
  have k3 : ⟪Zc J ξ h e, e⟫ = 2 * ∑ β : J ↪ D, pu β * ⟪Rw ξ h β e, e⟫ := by rw [half_cov hN hB hξ]; ring
  rw [k2, k3] at k1
  have k4 : (κ * (1 - 1 / (Fintype.card J : ℝ)) + 1 / (Fintype.card J - 1)) * (2 * z) = 2 * StepRule.zeta J κ z :=
      by unfold StepRule.zeta; ring
  rw [k4] at k1
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The share of the noise that the cut leaves under the step rule.** The largest eigenvalue of the mean of the two half
estimates averages at most `z`. -/
theorem rule_share (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0) (ω0 : 0 < ω) {κ z : ℝ}
    (κ0 : 0 ≤ κ) (z0 : 0 < z) (hr : ∑ b : (J ↪ D) × (J ↪ D), pp pu b * lmax (pool (fun β : J ↪ D => Rw ξ h β) b) ≤ z)
    (hκ : ∀ e, ∑ x, un D x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr (un D) ξ * ⟪Cv (un D) ξ e, e⟫)
    (hs : z + StepRule.zeta J κ (2 * z) < 4 * ω) (e : E) :
    ∑ β : J ↪ D, pu β * ⟪Rw ξ h β e, e⟫ ≤
      (1 - (z + StepRule.zeta J κ (2 * z)) / (4 * ω))⁻¹ * ⟪Cm (pu (J := J) (D := D)) (fun β => Rw ξ h β) ω e, e⟫ +
          0 * ‖e‖ ^ 2 := by
  have T := half (J := J) hN hB hξ h
  obtain ⟨l, l0, hl, lz⟩ := T.rule_half hr
  have re : ∀ (β : J ↪ D) x, Zw ξ h β x = (2 : ℝ) • Rw ξ h β x := fun β x => by
    change _ = (2 : ℝ) • ((1 / 2 : ℝ) • Zw ξ h β x); rw [smul_smul]; norm_num
  obtain ⟨-, r2⟩ := rule (J := J) (h := h) (z := 2 * (2 * z)) hN hB hξ κ0 (by linarith) (fun β => 2 * l β)
      (fun β => by linarith [l0 β])
    (fun β x => by rw [re, real_inner_smul_left]; linarith [hl β x]) (by
      have : ∑ β : J ↪ D, pu β * (2 * l β) = 2 * ∑ β : J ↪ D, pu β * l β := by
        rw [mul_sum]; exact sum_congr rfl fun β _ => by ring
      rw [this]; linarith) hκ
  let Z : E →L[ℝ] E := (1 / 2 : ℝ) • Zc J ξ h
  have Ze : ∀ e, Z e = (1 / 2 : ℝ) • Zc J ξ h e := fun e => rfl
  refine T.share_spread ω0 z0 (T.rule_mean hr) (Z := Z) (fun e => ?_) (fun e => ?_) hs e
  · rw [Ze, ← unbiased hN hB hξ h e, smul_sum]
    refine sum_congr rfl fun β _ => ?_
    change pu β • ((1 / 2 : ℝ) • Zw ξ h β e) = _
    rw [smul_comm]
  · have k : ∀ β : J ↪ D, ‖Rw ξ h β e - Z e‖ ^ 2 = 1 / 4 * ‖Zw ξ h β e - Zc J ξ h e‖ ^ 2 := fun β => by
      rw [Ze]
      change ‖(1 / 2 : ℝ) • Zw ξ h β e - _‖ ^ 2 = _
      rw [← smul_sub, norm_smul, mul_pow]; norm_num
    simp only [k, mul_left_comm _ (1 / 4 : ℝ), ← mul_sum]
    rw [Ze, real_inner_smul_left]
    have := r2 e
    unfold StepRule.zeta
    linarith

/-- **The step rule and the cut together**, for halves without replacement. The numbers are the ones of `CutSharp.algo2_rule`. -/
theorem limit_rule (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0) {κ : ℝ}
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2)
    (hr : ∑ b : (J ↪ D) × (J ↪ D), pp pu b * lmax (pool (fun β : J ↪ D => Rw ξ h β) b) ≤ 0.4) (κ0 : 0 ≤ κ)
    (hκ : ∀ e, ∑ x, un D x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr (un D) ξ * ⟪Cv (un D) ξ e, e⟫)
        (hs : 0.4 + StepRule.zeta J κ 0.8 < 6) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.841 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤ 1.146 * (1 - (0.4 + StepRule.zeta J κ 0.8) / 6)⁻¹ * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law J ξ (3 / 2) H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ := by
  have T := half (J := J) hN hB hξ h
  have ζ0 := StepRule.zeta_nonneg hN κ0 (by norm_num : (0 : ℝ) < 0.8)
  have sh := rule_share (J := J) (h := h) (ω := 3 / 2) hN hB hξ (by norm_num) κ0 (by norm_num : (0 : ℝ) < 0.4) hr hκ
    (by norm_num at hs ⊢; linarith)
  have e : (2 * 0.4 : ℝ) = 0.8 := by norm_num
  have e' : (4 * (3 / 2) : ℝ) = 6 := by norm_num
  rw [e, e'] at sh
  exact half_rel T sH posH h0 hγ hH (T.rule_mean hr) ((one_le_inv₀ (by linarith)).mpr (by linarith)) sh

/-- The algorithm is stable for every noise when `h² H ≤ 1.3`. -/
theorem stable (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 1.3 * ‖x‖ ^ 2) {l : (J ↪ D) → ℝ} (l0 : ∀ β, 0 ≤ l β)
    (hl : ∀ (β : J ↪ D) x, ⟪Rw ξ h β x, x⟫ ≤ (3 / 2 + l β) * ‖x‖ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.229 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤
        max 27.6 (1 + 4.74 * (∑ β : J ↪ D, pu β * l β) * ((1 + exp (-γ * h)) / (1 - exp (-γ * h)))) * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law J ξ (3 / 2) H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ :=
  half_stable (half hN hB hξ h) sH posH h0 hγ hH l0 hl

/-- The law of the algorithm without refresh, together with the sum of its midpoints. -/
noncomputable def claw (J : Type*) [Fintype J] [DecidableEq J] (ξ : D → E) (ω : ℝ) (H : E →L[ℝ] E) (m : E) (h : ℝ)
    (X : Measure (E × E)) (k : ℕ) : Measure ((E × E) × E) :=
  NoiseCost.law (pp (pu (J := J) (D := D))) (Ks (fun b : (J ↪ D) × (J ↪ D) => cutm ω (Rw ξ h b.1)) fun b => cutm ω (Rw ξ h b.2)) H
    (nv fun β : J ↪ D => av ξ β) m h (X.prod (Measure.dirac 0)) k

omit [MeasurableSpace E] [BorelSpace E] in
/-- The variance of the kick noise of the whole batch in the direction `e`. -/
theorem whole (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0) (e : E) :
    ∑ b : (J ↪ D) × (J ↪ D), pp pu b * (h * ⟪e, nv (fun β : J ↪ D => av ξ β) b⟫) ^ 2 = 1 / 2 * ⟪Zc J ξ h e, e⟫ := by
  rw [(half hN hB hξ h).noise_cov, half_cov hN hB hξ]

/-- **Cost under the step rule** for halves without replacement and the algorithm without refresh. The numbers are the ones of
`CutSharp.algo2_rule_cost`. -/
theorem cost_rule (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0) {κ : ℝ}
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2)
    (hr : ∑ b : (J ↪ D) × (J ↪ D), pp pu b * lmax (pool (fun β : J ↪ D => Rw ξ h β) b) ≤ 0.4) (κ0 : 0 ≤ κ)
    (hκ : ∀ e, ∑ x, un D x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr (un D) ξ * ⟪Cv (un D) ξ e, e⟫)
        (hs : 0.4 + StepRule.zeta J κ 0.8 < 6) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ X : Measure (E × E), Fin2 m X → (∀ y, ∫ x, NoiseLimit.lin m y x ∂X = 0) →
      (∀ y, ∫ x, NoiseLimit.lin m y x ^ 2 ∂X ≤ ⟪y.1, I y.1⟫ + ‖y.2‖ ^ 2) → ∀ y, ∃ C, ∀ k : ℕ,
        k * (1 / (2 * h ^ 2) * ⟪Zc J ξ h (I y), I y⟫) - C * (√k + 1) ≤ ∫ x, ⟪y, x.2⟫ ^ 2 ∂claw J ξ (3 / 2) H m h X k ∧
        ∫ x, ⟪y, x.2⟫ ^ 2 ∂claw J ξ (3 / 2) H m h X k ≤ (1 + 0.361 * (1 - (0.4 + StepRule.zeta J κ 0.8) / 6)⁻¹) *
          (k * (1 / (2 * h ^ 2) * ⟪Zc J ξ h (I y), I y⟫)) + C * (√k + 1) := by
  have T := half (J := J) hN hB hξ h
  have ζ0 := StepRule.zeta_nonneg hN κ0 (by norm_num : (0 : ℝ) < 0.8)
  have sh := rule_share (J := J) (h := h) (ω := 3 / 2) hN hB hξ (by norm_num) κ0 (by norm_num : (0 : ℝ) < 0.4) hr hκ
    (by norm_num at hs ⊢; linarith)
  have e : (2 * 0.4 : ℝ) = 0.8 := by norm_num
  have e' : (4 * (3 / 2) : ℝ) = 6 := by norm_num
  rw [e, e'] at sh
  have t1 : 1 ≤ (1 - (0.4 + StepRule.zeta J κ 0.8) / 6)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  have lo : ∀ e, ∑ β : J ↪ D, pu β * ⟪Rw ξ h β e, e⟫ ≤ (1 - (0.4 + StepRule.zeta J κ 0.8) / 6)⁻¹ *
      ⟪Cm (pu (J := J) (D := D)) (fun β => Rw ξ h β) (3 / 2) e, e⟫ := fun e =>
    (sh e).trans (le_of_eq (by rw [zero_mul, add_zero]))
  obtain ⟨I, h1, h2⟩ := half_cost (m := m) T sH posH h0 hH (T.rule_mean hr) t1 lo
  refine ⟨I, h1, fun X hX a b y => ?_⟩
  obtain ⟨C, hC⟩ := h2 X hX a b y
  have w : 1 / (2 * h ^ 2) * ⟪Zc J ξ h (I y), I y⟫ = ∑ b : (J ↪ D) × (J ↪ D), pp pu b * ⟪I y, nv (fun β : J ↪ D =>
      av ξ β) b⟫ ^ 2 := by
    have := whole (h := h) hN hB hξ (I y)
    simp only [mul_pow, mul_left_comm _ (h ^ 2), ← mul_sum] at this
    field_simp
    linarith
  rw [w]
  exact ⟨C, hC⟩

end halves

/-! ### The step rule -/

section steps

open MeasureTheory AlgoTwo NoiseLimit DampCov DampLimit Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {R : Ω → E →L[ℝ] E} {v : Ω → E} {H : E →L[ℝ] E} {m : E} {γ h : ℝ}

/-- The mean excess of the largest eigenvalue of a half estimate over the cut at the step `h`. `R` is the estimate at the step
one. -/
noncomputable def excess (μ : Ω → ℝ) (R : Ω → E →L[ℝ] E) (h : ℝ) : ℝ := ∑ a, μ a * max (h ^ 2 * lmax (R a) - 3 / 2) 0

/-- **The step rule.** The largest eigenvalue of the mean of the two estimates averages at most `0.4`, and the mean excess is at
most `0.41 tanh (γ h / 2)`. -/
def Rule (μ : Ω → ℝ) (R : Ω → E →L[ℝ] E) (γ h : ℝ) : Prop :=
  h ^ 2 * ∑ b, pp μ b * lmax (pool R b) ≤ 0.4 ∧ excess μ R h ≤ 0.41 * tanh (γ * h / 2)

theorem rule_iff : Rule μ R γ h ↔ AlgoRuleStep.Ok (pp μ) (fun b => lmax (pool R b)) μ (fun a => lmax (R a)) γ h := by
  unfold Rule AlgoRuleStep.Ok excess
  rw [mul_sum]
  simp only [mul_left_comm (h ^ 2)]

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem fin2_dirac (m : E) : Fin2 m (Measure.dirac (m, (0 : E))) := by
  refine ⟨inferInstance, fun z => ?_⟩
  exact (memLp_const (lin m z (m, 0))).ae_eq (by rw [ae_dirac_eq]; rfl)

/-- **The statement of `thm:step-rule` for every pair of independent halves** whose estimates grow like `h²`. All bounds are for
the same limit `S`. -/
theorem steps (T : ∀ h, Half μ (fun a => h ^ 2 • R a) v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (hγ : 0 < γ) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧
      (∀ h, 0 < h → (∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) → ∃ S : E → ℝ,
        (∀ X, Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
          |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂chain2 μ (fun a => h ^ 2 • R a) v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k -
            S y| ≤ C * ρ ^ k * ⟪y, I y⟫) ∧
        (∀ y, 0.514 * ⟪y, I y⟫ ≤ S y ∧ S y ≤ max 1.485 (1 + 0.944 * (excess μ R h / tanh (γ * h / 2))) * ⟪y, I y⟫) ∧
        ((∀ e, h ^ 2 * ∑ a, μ a * ⟪R a e, e⟫ ≤ 0.4 * ‖e‖ ^ 2) → ∀ y, 0.841 * ⟪y, I y⟫ ≤ S y ∧
          S y ≤ max 1.146 (1 + 0.354 * (excess μ R h / tanh (γ * h / 2))) * ⟪y, I y⟫) ∧
        (Rule μ R γ h → ∀ y, 0.841 * ⟪y, I y⟫ ≤ S y ∧ S y ≤ 1.146 * ⟪y, I y⟫)) ∧
      ((∃ e, 0 < ∑ a, μ a * ⟪R a e, e⟫) → ∃ hmax, 0 < hmax ∧ ∀ h, 0 < h → (Rule μ R γ h ↔ h ≤ hmax)) := by
  obtain ⟨I, hI, -⟩ := inverse H posH
  have uniq : ∀ I' : E →L[ℝ] E, (∀ x, H (I' x) = x) → I' = I := fun I' h' => by
    ext x
    by_contra k
    have := posH _ (sub_ne_zero.mpr k)
    rw [map_sub, h', hI, sub_self, inner_zero_left] at this
    exact lt_irrefl _ this
  have T1 : Half μ R v 1 := by
    have := T 1
    simp only [one_pow, one_smul] at this
    exact this
  have sm : ∀ (h : ℝ) e, ∑ a, μ a * ⟪(h ^ 2 • R a) e, e⟫ = h ^ 2 * ∑ a, μ a * ⟪R a e, e⟫ := fun h e => by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    change μ a * ⟪h ^ 2 • R a e, e⟫ = _
    rw [real_inner_smul_left]; ring
  have rm : ∀ {h : ℝ}, Rule μ R γ h → ∀ e, h ^ 2 * ∑ a, μ a * ⟪R a e, e⟫ ≤ 0.4 * ‖e‖ ^ 2 := fun {h} hr e => by
    have a := mul_le_mul_of_nonneg_left (T1.rule_mean le_rfl e) (sq_nonneg h)
    refine a.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr.1 (sq_nonneg _)
  refine ⟨I, hI, fun h h0 hH => ?_, fun ⟨e, he⟩ => ?_⟩
  · have th : (1 + exp (-γ * h)) / (1 - exp (-γ * h)) = (tanh (γ * h / 2))⁻¹ := by
      rw [← AlgoRule.tanh_eq, neg_mul, inv_div]
    have tp : 0 < tanh (γ * h / 2) := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_pos (sinh_pos_iff.mpr (by positivity)) (cosh_pos _)
    have ex : ∀ (a : Ω) (x : E), ⟪(h ^ 2 • R a) x, x⟫ ≤ (3 / 2 + max (h ^ 2 * lmax (R a) - 3 / 2) 0) * ‖x‖ ^ 2 := fun a x => by
      have k := mul_le_mul_of_nonneg_left (lmax_le (T1.sym a) x) (sq_nonneg h)
      have l := le_max_left (h ^ 2 * lmax (R a) - 3 / 2) 0
      change ⟪h ^ 2 • R a x, x⟫ ≤ _
      rw [real_inner_smul_left]
      refine k.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have l0 : ∀ a, 0 ≤ max (h ^ 2 * lmax (R a) - 3 / 2) 0 := fun a => le_max_right _ _
    obtain ⟨I₁, h₁, Γ, b1, l1⟩ := half_free (m := m) (T h) sH posH h0 hγ hH l0 ex
    obtain rfl := uniq I₁ h₁
    have mid : (∀ e, h ^ 2 * ∑ a, μ a * ⟪R a e, e⟫ ≤ 0.4 * ‖e‖ ^ 2) → ∀ y, 0.841 * ⟪y, I₁ y⟫ ≤ Γ (y, 0) ∧
        Γ (y, 0) ≤ max 1.146 (1 + 0.354 * (excess μ R h / tanh (γ * h / 2))) * ⟪y, I₁ y⟫ := fun hz => by
      obtain ⟨I₂, h₂, Γ', b2, l2⟩ := half_num (m := m) (T h) sH posH h0 hγ hH (fun e => by rw [sm]; exact hz e) l0 ex
      obtain rfl := uniq I₂ h₂
      have same : ∀ y, Γ' (y, 0) = Γ (y, 0) := fun y => by
        have lim : ∀ G : ℝ, (∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ,
            |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂chain2 μ (fun a => h ^ 2 • R a) v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h))
              (Measure.dirac (m, 0)) k - G| ≤ C * ρ ^ k * ⟪y, I₂ y⟫) →
            Tendsto (fun k : ℕ => ∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂chain2 μ (fun a => h ^ 2 • R a) v (3 / 2) H m h (exp (-γ * h))
              √(1 - exp (-2 * γ * h)) (Measure.dirac (m, 0)) k) atTop (𝓝 G) := by
          rintro G ⟨C, ρ, -, ρ0, ρ1, k⟩
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ => norm_nonneg _) k ?_
          have := ((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0.le ρ1).const_mul C).mul_const ⟪y, I₂ y⟫
          simpa using this
        refine tendsto_nhds_unique (lim _ ?_) (lim _ ?_)
        · obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := l2 _ (fin2_dirac m)
          exact ⟨C, ρ, C0, ρ0, ρ1, fun n => k n y⟩
        · obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := l1 _ (fin2_dirac m)
          exact ⟨C, ρ, C0, ρ0, ρ1, fun n => k n y⟩
      intro y
      have := b2 y
      rw [same, th, ← excess, mul_assoc, ← div_eq_mul_inv] at this
      exact this
    refine ⟨fun y => Γ (y, 0), fun X hX => ?_, fun y => ?_, mid, fun hr y => ?_⟩
    · obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := l1 X hX
      exact ⟨C, ρ, C0, ρ0, ρ1, fun n y => k n y⟩
    · refine ⟨(b1 y).1, (b1 y).2.trans (le_of_eq ?_)⟩
      rw [th, ← excess, mul_assoc, ← div_eq_mul_inv]
    · have k := mid (rm hr) y
      refine ⟨k.1, k.2.trans (mul_le_mul_of_nonneg_right (max_le le_rfl ?_) (inv_form posH h₁ y))⟩
      have := (div_le_iff₀ tp).mpr hr.2
      linarith
  · have pos : 0 < ∑ b, pp μ b * lmax (pool R b) := by
      have a := he.trans_le (T1.rule_mean le_rfl e)
      by_contra k
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp k) (sq_nonneg ‖e‖)
      linarith
    obtain ⟨hmax, p, k⟩ := AlgoRuleStep.interval (r := pp μ) (μ := fun b => lmax (pool R b)) (p := μ) (lam := fun a => lmax (R a))
      (fun b => mul_nonneg (T1.p0 b.1) (T1.p0 b.2)) (fun b => T1.pool_nonneg b) T1.p0
      (fun a => lmax_nonneg (T1.sym a) (T1.nn a)) hγ pos
    exact ⟨hmax, p, fun h h0 => rule_iff.trans (k h h0)⟩

variable {D J : Type*} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] {ξ : D → E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq D] in
theorem Rw_scale (h : ℝ) (β : J → D) : Rw ξ h β = h ^ 2 • Rw ξ 1 β := by
  ext x
  change (1 / 2 : ℝ) • (1 - Fintype.card J / Fintype.card D : ℝ) • Zh ξ h β x =
    h ^ 2 • (1 / 2 : ℝ) • (1 - Fintype.card J / Fintype.card D : ℝ) • Zh ξ 1 β x
  rw [Zh_apply, Zh_apply]
  simp only [smul_smul]
  congr 1; ring

/-- **`thm:step-rule` for halves without replacement.** (i) For every noise the second moments of the algorithm converge from
every start, with the bounds `0.514` and `max 1.485 (1 + 0.944 e / tanh (γ h / 2))`, where `e` is the mean excess. (ii) Under the
step rule the bounds are `0.841` and `1.146`. (iii) If the noise is not zero and a half is not all of the data, the steps that
satisfy the rule form an interval `(0, h_max]`. -/
theorem step_rule (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧
      (∀ h, 0 < h → (∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) → ∃ S : E → ℝ,
        (∀ X, Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
          |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law J ξ (3 / 2) H m h γ X k - S y| ≤ C * ρ ^ k * ⟪y, I y⟫) ∧
        (∀ y, 0.514 * ⟪y, I y⟫ ≤ S y ∧
          S y ≤ max 1.485 (1 + 0.944 * (excess pu (fun β : J ↪ D => Rw ξ 1 β) h / tanh (γ * h / 2))) * ⟪y, I y⟫) ∧
        (Rule pu (fun β : J ↪ D => Rw ξ 1 β) γ h → ∀ y, 0.841 * ⟪y, I y⟫ ≤ S y ∧ S y ≤ 1.146 * ⟪y, I y⟫)) ∧
      (0 < tr (un D) ξ → Fintype.card J < Fintype.card D →
        ∃ hmax, 0 < hmax ∧ ∀ h, 0 < h → (Rule pu (fun β : J ↪ D => Rw ξ 1 β) γ h ↔ h ≤ hmax)) := by
  have sc : ∀ h : ℝ, (fun β : J ↪ D => Rw ξ h β) = fun β : J ↪ D => h ^ 2 • Rw ξ 1 β := fun h => by
    funext β; exact Rw_scale h _
  obtain ⟨I, hI, a, b⟩ := steps (m := m) (γ := γ) (μ := pu (J := J) (D := D)) (R := fun β : J ↪ D => Rw ξ 1 β)
    (v := fun β : J ↪ D => av ξ β) (fun h => by rw [← sc]; exact half hN hB hξ h) sH posH hγ
  refine ⟨I, hI, fun h h0 hH => ?_, fun tp lt => b ?_⟩
  · obtain ⟨S, s1, s2, -, s3⟩ := a h h0 hH
    refine ⟨S, fun X hX => ?_, s2, s3⟩
    obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := s1 X hX
    refine ⟨C, ρ, C0, ρ0, ρ1, fun n y => ?_⟩
    unfold law
    rw [sc]; exact k n y
  · obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < un D i * ‖ξ i‖ ^ 2 := by
      by_contra k
      push_neg at k
      exact absurd (sum_nonpos k) (not_le.mpr tp)
    have wi : 0 < un D i := by
      rcases (un_nonneg i).lt_or_eq with k | k
      · exact k
      · rw [← k, zero_mul] at hi; exact absurd hi (lt_irrefl _)
    have ni : 0 < ‖ξ i‖ ^ 2 := by
      by_contra k
      have := mul_nonpos_of_nonneg_of_nonpos wi.le (not_lt.mp k)
      linarith
    have c : 0 < ⟪Cv (un D) ξ (ξ i), ξ i⟫ := by
      rw [Cv_form]
      refine lt_of_lt_of_le ?_ (single_le_sum (f := fun x => un D x * ⟪ξ x, ξ i⟫ ^ 2)
        (fun x _ => mul_nonneg (un_nonneg x) (sq_nonneg _)) (mem_univ i))
      rw [real_inner_self_eq_norm_sq]
      positivity
    refine ⟨ξ i, ?_⟩
    rw [half_cov hN hB hξ, Zc_apply, real_inner_smul_left]
    have J0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
    have JD : (Fintype.card J : ℝ) < Fintype.card D := by exact_mod_cast lt
    have D1 : (0 : ℝ) < Fintype.card D - 1 := by
      have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
      linarith
    have DJ : (0 : ℝ) < Fintype.card D - Fintype.card J := by linarith
    positivity

end steps

/-! ### The factors of the present algorithm and the plain damping -/

section present

open MeasureTheory AlgoTwo NoiseLimit StepRule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {D J : Type*} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] {ξ : D → E} {h : ℝ}

/-- **The factors of the present algorithm** with the corrected estimate, that is, with `h √(1 - B / N)` in place of `h` in the
estimate. -/
theorem inst (hN : 3 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0) (h : ℝ) :
    Cut (pu (J := J) (D := D)) (fun β => av ξ β) h (fun β => eb (Zw ξ h β)) (fun β => ev (Zw ξ h β))
      (fun β => xs (h * √(1 - Fintype.card J / Fintype.card D)) ξ β) (Zc J ξ h) (3 / 4) 1 (19 / 12) := by
  have hξ' : ∑ x, un D x • ξ x = 0 := by simp only [un, ← smul_sum]; rw [hξ, smul_zero]
  have S := AlgoTwo.inst (J := J) (h := h * √(1 - Fintype.card J / Fintype.card D)) un_nonneg (un_sum (by omega)) hξ' hN
  have e : ∀ β : J ↪ D, Zw ξ h β = Zh ξ (h * √(1 - Fintype.card J / Fintype.card D)) β := fun β => Zw_eq hB h β
  exact
    { p0 := pu_nonneg
      p1 := pu_sum hB
      hn := av_mean hB hξ (by omega)
      mean := fun x => by simp only [spec (Zw_sym h _)]; exact unbiased (by omega) hB hξ h x
      cov := cov (by omega) hB hξ h
      z0 := fun β i => ev_nonneg (Zw_sym h _) (Zw_nonneg (by omega) hB h _) i
      κ0 := by norm_num
      ω0 := one_pos
      ρ1 := by norm_num
      low := fun β i => by rw [e]; exact S.low β i
      up := fun β i => S.up β i
      up' := fun β i => by rw [e]; exact S.up' β i }

variable [MeasurableSpace E] [BorelSpace E] {H : E →L[ℝ] E} {m : E} {c s κ z g : ℝ}

/-- **The average rule without replacement** (`thm:step-rule`(i)), for the damping `1 - (1 - B / N) Ẑ / 2`. -/
theorem average_limit (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0)
    (κ0 : 0 ≤ κ) (z0 : 0 < z) (g0 : 0 ≤ g) (l : (J ↪ D) → ℝ) (l0 : ∀ β, 0 ≤ l β) (hl : ∀ (β : J ↪ D) x, ⟪Zw ξ h β x, x⟫ ≤
        l β * ‖x‖ ^ 2)
    (hz : ∑ β : J ↪ D, pu β * l β ≤ z)
    (hκ : ∀ e, ∑ x, un D x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr (un D) ξ * ⟪Cv (un D) ξ e, e⟫)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
    (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) (hq : z + g + zeta J κ z < 4) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ u, (1 - (z + g) / 4) * ⟪u, I u⟫ ≤ Γ (u, 0) ∧ Γ (u, 0) ≤ (1 - zeta J κ z / (4 - (z + g)))⁻¹ * ⟪u, I u⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k u,
        |∫ y, ⟪u, y.1 - m⟫ ^ 2 ∂NoiseLimit.law (pu (J := J) (D := D)) (fun β => ContinuousLinearMap.id ℝ E -
            (1 / 2 : ℝ) • Zw ξ h β) H
          (fun β => av ξ β) m h c s X k - Γ (u, 0)| ≤ C * γ ^ k * ⟪u, I u⟫ := by
  obtain ⟨r1, r2⟩ := rule (J := J) hN hB hξ κ0 z0 l l0 hl hz hκ
  exact noise_limit (Z := Zc J ξ h) pu_nonneg (pu_sum hB) sH posH h0 cs1 s0 (unbiased hN hB hξ h) (fun β => Zw_sym h β)
    (av_mean hB hξ (by omega)) (cov hN hB hξ h) (by linarith) (fun x => by rw [add_mul]; exact add_le_add (r1 x) (hH x))
    (zeta_nonneg hN κ0 z0) hq r2

end present

/-! ### The bias theorem -/

section bias

open MeasureTheory AlgoTwo MinibatchTheorem MinibatchInstances ChainStep ChainBounds
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {D J : Type*} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] {ξ : D → E → E} {κ : ℝ}

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem Rw_Rb (ζ : D → E) (h : ℝ) (β : J → D) : Rw ζ h β = (1 - Fintype.card J / Fintype.card D : ℝ) • Rb ζ h β := smul_comm _ _ _

/-- One step of the algorithm is one step of the chain in the bias theorem, for every score `s` and every state-dependent noise.
-/
theorem algo_step (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (s : E → E) (h γ : ℝ) (β : (J ↪ D) × (J ↪ D))
    (x v ζ : E) :
    algo (1 - Fintype.card J / Fintype.card D) h γ κ (fun y j => s y + ξ (β.1 j) y) (fun y j => s y + ξ (β.2 j) y) x v ζ =
      KineticRefresh.mv (GG s (fun b x => CutSharp.nv (fun a : J ↪ D => av (fun i => ξ i x) a) b) (Kx κ fun (a : J ↪ D) x =>
          Rw (fun i => ξ i x) 1 a) h β (x, v))
        (RefreshExpansion.ca γ h) (RefreshExpansion.cs γ h) ζ := by
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = x + (h / 2) • v := ⟨_, rfl⟩
  have sc : ∀ a : J ↪ D, h ^ 2 • Rw (fun i => ξ i y) 1 a = Rw (fun i => ξ i y) h a := fun a => by
    rw [Rw_Rb, Rw_Rb, smul_comm, Rb_scale]
  have k : damp2 (h * √(1 - Fintype.card J / Fintype.card D)) κ (fun j => s y + ξ (β.1 j) y) (fun j => s y + ξ (β.2 j) y) v +
      (h / 2) • (avg (fun j => s y + ξ (β.1 j) y) + avg (fun j => s y + ξ (β.2 j) y)) =
      Kx κ (fun (a : J ↪ D) x => Rw (fun i => ξ i x) 1 a) h β y v +
          h • (s y + CutSharp.nv (fun a : J ↪ D => av (fun i => ξ i y) a) β) := by
    have e1 : ∀ u, Kx κ (fun (a : J ↪ D) x => Rw (fun i => ξ i x) 1 a) h β y u =
        u - (1 / 2 : ℝ) • Xm (cutm κ (Rw (fun i => ξ i y) h β.1)) (cutm κ (Rw (fun i => ξ i y) h β.2)) u := fun u => by
      simp only [Kx, Ks, sc]; rfl
    rw [e1, Xm_apply]
    have a1 := fun b : J → D => est_batch (ξ := fun i => ξ i y) (h := h * √(1 - Fintype.card J / Fintype.card D)) hN (s y) b
    have a2 := fun b : J → D => avg_batch (ξ := fun i => ξ i y) (s y) b
    simp only [damp2, hest, a1, a2, Rw, Zw_eq hB, CutSharp.nv]
    module
  simp only [algo, ← hy, k]
  rw [hy]; rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- **Bias of the algorithm for batches without replacement.** `ξ i x` is the error of the score of the data point `i` at `x`. -/
theorem bias {U : E → ℝ} {s : E → E} {S : ℕ → ℝ} {γ α ζ : ℝ} (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    (hs : Force s S) (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, ξ i x = 0)
    [MeasurableSpace (J ↪ D)] [MeasurableSingletonClass ((J ↪ D) × (J ↪ D))] {ν : Measure ((J ↪ D) × (J ↪ D))}
        [IsProbabilityMeasure ν]
    (hν : ∀ b, ν.real {b} = pp pu b) :
    NfxBias.Statement (fun z : E × E => ‖z‖ ^ 2) {0} (volume.tilted fun x => -U x) s
        (fun b x => CutSharp.nv (fun a : J ↪ D => av (fun i => ξ i x) a) b)
      (fun (b : (J ↪ D) × (J ↪ D)) x => (1 / 2 : ℝ) • (Rw (fun i => ξ i x) 1 b.1 + Rw (fun i => ξ i x) 1 b.2)) ν
      (Kx κ fun (a : J ↪ D) x => Rw (fun i => ξ i x) 1 a) γ := by
  have bd : ∀ a : J ↪ D, BD fun x => Rw (fun i => ξ i x) 1 a := fun a => by
    simp only [Rw_Rb]; exact (bd_Rb hξ a).smul _
  obtain ⟨M, h₀, R, B⟩ := batch_ok (Γ := ({0} : Set E)) (S := fun (a : J ↪ D) x => Rw (fun i => ξ i x) 1 a)
    (v := fun a x => av (fun i => ξ i x) a) (fun x => half hN hB (m0 x) 1) κ0 (fun a => bd_av hξ a) bd
    (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
        (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hν
  exact NfxBias.space hγ hU gr hs α0 inw B

/-- **Bias on a torus for batches without replacement.** The potential and the errors of the scores are periodic. -/
theorem bias_torus {κ' : Type*} [Fintype κ'] (b : Module.Basis κ' ℝ E) {U : E → ℝ} {s : E → E} {γ : ℝ} (hγ : 0 < γ)
    (hU : ContDiff ℝ ∞ U) (hs : ContDiff ℝ ∞ s) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    (pU : ∀ g ∈ TargetLaw.lat b, ∀ x, U (x + g) = U x) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, ξ i x = 0)
    (pξ : ∀ i, ∀ g ∈ TargetLaw.lat b, ∀ x, ξ i (x + g) = ξ i x)
    [MeasurableSpace (J ↪ D)] [MeasurableSingletonClass ((J ↪ D) × (J ↪ D))] {ν : Measure ((J ↪ D) × (J ↪ D))}
    [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pp pu b) :
    NfxBias.Statement (fun z : E × E => ‖z.2‖ ^ 2) (TargetLaw.lat b)
      ((volume.restrict (ZSpan.fundamentalDomain b)).tilted fun x => -U x) s
      (fun b x => CutSharp.nv (fun a : J ↪ D => av (fun i => ξ i x) a) b)
      (fun (b : (J ↪ D) × (J ↪ D)) x => (1 / 2 : ℝ) • (Rw (fun i => ξ i x) 1 b.1 + Rw (fun i => ξ i x) 1 b.2)) ν
      (Kx κ fun (a : J ↪ D) x => Rw (fun i => ξ i x) 1 a) γ := by
  have bd : ∀ a : J ↪ D, BD fun x => Rw (fun i => ξ i x) 1 a := fun a => by
    simp only [Rw_Rb]; exact (bd_Rb hξ a).smul _
  obtain ⟨M, h₀, R, B⟩ := batch_ok (Γ := TargetLaw.lat b) (S := fun (a : J ↪ D) x => Rw (fun i => ξ i x) 1 a)
    (v := fun a x => av (fun i => ξ i x) a) (fun x => half hN hB (m0 x) 1) κ0 (fun a => bd_av hξ a) bd
    (fun a g hg x => by simp only [pξ _ g hg]) (fun a g hg x => by simp only [pξ _ g hg]) hν
  exact NfxBias.torus b hγ hU hs gr pU B

end bias

end RTS.BatchNoReplace
