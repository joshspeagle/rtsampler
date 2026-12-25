import RTS.Accuracy.Epochs.HeatWindows
import RTS.Accuracy.Epochs.UniformOrderBias

/-!
# Heat of shuffled epochs, part 5: the errors of the batches (paper: `prop:epoch-heat`)

`N = card D` data points have errors `ξ d` with sum zero, and `σ₁² = var1 ξ u` is the mean of `(u.ξ_d)²`. The batches have `B = card K` data points.

* `shuffled_errs`: if the `m = N / B` batches of an epoch are the consecutive blocks of a uniformly random list of the data, then the mean
  error of a batch has the variance `σ₁²/B (N - B)/(N - 1)` along `u`, and two batches of the same epoch have the covariance `-σ₁²/(N - 1)`.
* `drawn_errs`: a batch of `B` independent draws has mean zero and the variance `σ₁²/B`.
-/

open Finset
open scoped RealInnerProductSpace

namespace RTS.EpoHeat

open EpoWord EpoData EpoShuffle BatchVar BatchNoReplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D K : Type*} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] {m : ℕ} {ξ : D → E} {u : E}

/-- `σ₁²`: the mean over the data of the squares of the errors along `u`. -/
noncomputable def var1 (ξ : D → E) (u : E) : ℝ := (Fintype.card D : ℝ)⁻¹ * ∑ d, ⟪u, ξ d⟫ ^ 2

omit [DecidableEq D] in
theorem var1_nonneg : 0 ≤ var1 ξ u := by unfold var1; positivity

omit [Fintype D] [DecidableEq D] [DecidableEq K] in
theorem inner_av (b : K → D) : ⟪u, av ξ b⟫ = (Fintype.card K : ℝ)⁻¹ * ∑ k, ⟪u, ξ (b k)⟫ := by
  rw [av, inner_smul_right, inner_sum]

omit [DecidableEq D] in
theorem inner_zero_sum (z : ∑ d, ξ d = 0) : ∑ d, ⟪u, ξ d⟫ = 0 := by rw [← inner_sum, z, inner_zero_right]

/-! ### Two places of a random list -/

theorem place_one (hD : Fintype.card D = m * Fintype.card K) (n0 : (Fintype.card D : ℝ) ≠ 0) (f : D → ℝ) (i : Fin m × K) :
    ∑ σ : Fin m × K ≃ D, pe m K D σ * f (σ i) = (Fintype.card D : ℝ)⁻¹ * ∑ d, f d := by
  have := (pe_sym (m := m) (K := K) (D := D)).one f i
  rw [(pe_wt hD).one, one_smul] at this
  simp only [smul_eq_mul] at this
  rw [← this, inv_mul_cancel_left₀ n0]

/-- Two different places of a random list are a pair of different data points, all pairs equally likely. -/
theorem place_two (hD : Fintype.card D = m * Fintype.card K) (hN : 2 ≤ Fintype.card D) (z : ∑ d, ξ d = 0) {i j : Fin m × K} (hij : i ≠ j) :
    ∑ σ : Fin m × K ≃ D, pe m K D σ * (⟪u, ξ (σ i)⟫ * ⟪u, ξ (σ j)⟫) = -(var1 ξ u / (Fintype.card D - 1)) := by
  have N2 : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN
  have n0 : (Fintype.card D : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
  obtain ⟨c, hc⟩ : ∃ c : D → ℝ, c = fun d => ⟪u, ξ d⟫ := ⟨_, rfl⟩
  have c0 : ∑ d, c d = 0 := by rw [hc]; exact inner_zero_sum z
  have h := (pe_sym (m := m) (K := K) (D := D)).pair (fun x y => if x = y then 0 else c x * c y) (fun a => by simp) i j
  have ne : ∀ σ : Fin m × K ≃ D, σ i ≠ σ j := fun σ k => hij (σ.injective k)
  have all : ∑ x, ∑ y, (if x = y then 0 else c x * c y) = -∑ d, c d ^ 2 := by
    have e : ∀ x y, (if x = y then 0 else c x * c y) = c x * c y - if x = y then c x * c y else 0 := fun x y => by split_ifs <;> ring
    simp only [e, sum_sub_distrib, ← mul_sum, c0, mul_zero, sum_ite_eq, mem_univ, ite_true, zero_sub, sum_neg_distrib]
    exact congrArg _ (sum_congr rfl fun x _ => by ring)
  simp only [ne, ite_false, mul_one, smul_eq_mul] at h
  rw [all, (pe_wt hD).one, one_mul] at h
  have e : ∑ σ : Fin m × K ≃ D, pe m K D σ * (⟪u, ξ (σ i)⟫ * ⟪u, ξ (σ j)⟫) = ∑ σ : Fin m × K ≃ D, pe m K D σ * (c (σ i) * c (σ j)) := by
    rw [hc]
  have v : var1 ξ u = (Fintype.card D : ℝ)⁻¹ * ∑ d, c d ^ 2 := by rw [hc, var1]
  rw [e, v]
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ σ : Fin m × K ≃ D, pe m K D σ * (c (σ i) * c (σ j)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ d, c d ^ 2 := ⟨_, rfl⟩
  rw [← hX, ← hY] at h
  rw [← hX, ← hY]
  field_simp
  linarith

/-! ### Batches -/

omit [DecidableEq K] in
theorem dsum (c : ℝ) (x y : K → ℝ) : ∑ k, ∑ l, c * (x k * y l) = c * ((∑ k, x k) * ∑ l, y l) := by
  rw [Finset.sum_mul_sum, mul_sum]; exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm

/-- **The errors of the batches of a shuffled epoch.** -/
theorem shuffled_errs [Nonempty K] (hD : Fintype.card D = m * Fintype.card K) (hN : 2 ≤ Fintype.card D) (z : ∑ d, ξ d = 0) (u : E) :
    Errs (pe m K D) blk (av ξ) u (var1 ξ u / Fintype.card K * ((Fintype.card D - Fintype.card K) / (Fintype.card D - 1)))
      (var1 ξ u / (Fintype.card D - 1)) := by
  have N2 : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN
  have n0 : (Fintype.card D : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
  have b0 : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  -- products of two batch means as double sums over places
  have dbl : ∀ i j : Fin m, ∑ σ : Fin m × K ≃ D, pe m K D σ * (⟪u, av ξ (blk σ i)⟫ * ⟪u, av ξ (blk σ j)⟫) =
      ((Fintype.card K : ℝ)⁻¹) ^ 2 * ∑ k, ∑ l, ∑ σ : Fin m × K ≃ D, pe m K D σ * (⟪u, ξ (σ (i, k))⟫ * ⟪u, ξ (σ (j, l))⟫) := fun i j => by
    have e : ∀ σ : Fin m × K ≃ D, pe m K D σ * (⟪u, av ξ (blk σ i)⟫ * ⟪u, av ξ (blk σ j)⟫) =
        ((Fintype.card K : ℝ)⁻¹) ^ 2 * ∑ k, ∑ l, pe m K D σ * (⟪u, ξ (σ (i, k))⟫ * ⟪u, ξ (σ (j, l))⟫) := fun σ => by
      rw [dsum (pe m K D σ) (fun k => ⟪u, ξ (σ (i, k))⟫) fun l => ⟪u, ξ (σ (j, l))⟫, inner_av, inner_av]; simp only [blk]; ring
    simp only [e]
    rw [← mul_sum, Finset.sum_comm]
    exact congrArg _ (sum_congr rfl fun k _ => Finset.sum_comm)
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · simp only [inner_av, blk, mul_sum]
    rw [Finset.sum_comm]
    refine sum_eq_zero fun k _ => ?_
    have := place_one (m := m) (K := K) hD n0 (fun d => ⟪u, ξ d⟫) (i, k)
    rw [inner_zero_sum z, mul_zero] at this
    simp only [mul_left_comm (pe m K D _), ← mul_sum, this, mul_zero]
  · have h := dbl i i
    simp only [← sq] at h
    have p : ∀ k l : K, ∑ σ : Fin m × K ≃ D, pe m K D σ * (⟪u, ξ (σ (i, k))⟫ * ⟪u, ξ (σ (i, l))⟫) =
        -(var1 ξ u / (Fintype.card D - 1)) + if k = l then var1 ξ u + var1 ξ u / (Fintype.card D - 1) else 0 := fun k l => by
      split_ifs with kl
      · subst kl
        simp only [← sq]
        rw [place_one (m := m) (K := K) hD n0 (fun d => ⟪u, ξ d⟫ ^ 2) (i, k), ← var1]; ring
      · rw [place_two hD hN z fun e => kl (Prod.mk.inj e).2, add_zero]
    rw [h]
    simp only [p, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  · rw [dbl]
    have p : ∀ k l : K, ∑ σ : Fin m × K ≃ D, pe m K D σ * (⟪u, ξ (σ (i, k))⟫ * ⟪u, ξ (σ (j, l))⟫) =
        -(var1 ξ u / (Fintype.card D - 1)) := fun k l => place_two hD hN z fun e => hij (Prod.mk.inj e).1
    simp only [p, sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- **The error of a batch of independent draws** from the data: an epoch of one step. -/
theorem drawn_errs [Nonempty K] [Nonempty D] {p : (K → D) → ℝ} (hp : ∀ b, p b = pr (un D) b) (z : ∑ d, ξ d = 0) (u : E) :
    Errs p (fun b (_ : Fin 1) => b) (av ξ) u (var1 ξ u / Fintype.card K) 0 := by
  have w1 : ∑ d, un D d = 1 := un_sum Fintype.card_pos
  have b0 : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have c0 : ∑ d, un D d * ⟪u, ξ d⟫ = 0 := by simp only [un, ← mul_sum, inner_zero_sum z, mul_zero]
  have hp' : p = pr (un D) := funext hp
  refine ⟨fun _ => ?_, fun _ => ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  · have : ∀ b : K → D, p b * ⟪u, av ξ b⟫ = (Fintype.card K : ℝ)⁻¹ * ∑ k, pr (un D) b * ⟪u, ξ (b k)⟫ := fun b => by
      rw [hp, inner_av, ← mul_sum]; ring
    simp only [this]
    rw [← mul_sum, Finset.sum_comm, sum_eq_zero, mul_zero]
    intro k _
    have := Ex_single (J := K) w1 k fun d => ⟪u, ξ d⟫
    rw [Ex, c0] at this; exact this
  · have e : ∀ b : K → D, p b * ⟪u, av ξ b⟫ ^ 2 =
        ((Fintype.card K : ℝ)⁻¹) ^ 2 * ∑ k, ∑ l, pr (un D) b * (⟪u, ξ (b k)⟫ * ⟪u, ξ (b l)⟫) := fun b => by
      rw [dsum (pr (un D) b) (fun k => ⟪u, ξ (b k)⟫) fun l => ⟪u, ξ (b l)⟫, hp, inner_av]; ring
    simp only [e]
    rw [← mul_sum, Finset.sum_comm]
    have p2 : ∀ k l : K, ∑ b : K → D, pr (un D) b * (⟪u, ξ (b k)⟫ * ⟪u, ξ (b l)⟫) = if k = l then var1 ξ u else 0 := fun k l => by
      split_ifs with kl
      · subst kl
        have := Ex_single (J := K) w1 k fun d => ⟪u, ξ d⟫ * ⟪u, ξ d⟫
        rw [Ex] at this
        rw [this, var1, mul_sum]; exact sum_congr rfl fun d _ => by rw [un]; ring
      · have := Ex_pair (J := K) w1 kl fun x y => ⟪u, ξ x⟫ * ⟪u, ξ y⟫
        rw [Ex] at this
        rw [this]
        exact sum_eq_zero fun x _ => by
          have : ∑ y, un D y * (⟪u, ξ x⟫ * ⟪u, ξ y⟫) = ⟪u, ξ x⟫ * ∑ y, un D y * ⟪u, ξ y⟫ := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
          rw [this, c0, mul_zero, mul_zero]
    have : ∀ k : K, ∑ b : K → D, ∑ l, pr (un D) b * (⟪u, ξ (b k)⟫ * ⟪u, ξ (b l)⟫) = var1 ξ u := fun k => by
      rw [Finset.sum_comm]; simp only [p2, sum_ite_eq, mem_univ, ite_true]
    simp only [this, sum_const, card_univ, nsmul_eq_mul]
    field_simp

end RTS.EpoHeat
