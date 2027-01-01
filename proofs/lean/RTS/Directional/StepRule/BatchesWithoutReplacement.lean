import RTS.Directional.MiniBatchBias.MiniBatchOnePoisson
import RTS.Directional.StepRule.MeasuredStepRule
import RTS.Directional.StepRule.StepRuleInterval

/-!
# Batches without replacement (paper: `prop:finite-population`)

The scores belong to `N = card D` data points, and a batch is an ordered sample `β : J ↪ D` of `B = card J` different points, all
equally likely. `mean` and `cov` give the mean of the batch estimate and the covariance of the kick noise. The estimate `(1 - B /
N) Ẑ` is unbiased (`unbiased`). `half` gives the hypotheses of the limit theorems for the damping from two halves, and `half_cov` and
`whole` give the covariance of the noise of one half and of the whole batch. The first part is about random points whose law does not change under permutations.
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

/-! ### Sums over pairs -/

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

/-! ### The corrected estimate -/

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

variable {H : E →L[ℝ] E} {m : E} {γ ω : ℝ}

variable [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The variance of the kick noise of the whole batch in the direction `e`. -/
theorem whole (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0) (e : E) :
    ∑ b : (J ↪ D) × (J ↪ D), pp pu b * (h * ⟪e, nv (fun β : J ↪ D => av ξ β) b⟫) ^ 2 = 1 / 2 * ⟪Zc J ξ h e, e⟫ := by
  rw [(half hN hB hξ h).noise_cov, half_cov hN hB hξ]

end halves

/-! ### A start with finite second moments -/

section steps

open MeasureTheory AlgoTwo NoiseLimit DampCov DampLimit Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {R : Ω → E →L[ℝ] E} {v : Ω → E} {H : E →L[ℝ] E} {m : E} {γ h : ℝ}

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem fin2_dirac (m : E) : Fin2 m (Measure.dirac (m, (0 : E))) := by
  refine ⟨inferInstance, fun z => ?_⟩
  exact (memLp_const (lin m z (m, 0))).ae_eq (by rw [ae_dirac_eq]; rfl)

end steps

end RTS.BatchNoReplace
