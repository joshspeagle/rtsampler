import RTS.Directional.StepRule.BatchCovarianceSpread
import RTS.Directional.StepRule.DampingWithCut
import RTS.Directional.NoiseLimit.NoiseLimitCost

/-!
# The noise estimate of the directional thermostat and its eigenpairs (paper: `alg:directional`, `thm:step-rule`)

`est` is the estimate that the algorithm computes from the scores `g j` of a batch: `∑ q_j q_jᵀ` with `q_j = h
(g_j - ḡ) / √(B (B - 1))`. `eb` and `ev` are the eigenpairs of a symmetric matrix.
`rank_le`: the estimate has at most `B - 1` nonzero eigenvalues.
-/

open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.AlgoTwo

open DampCov NoiseLimit CutRule BatchVar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Eigenpairs of a symmetric matrix -/

open Classical in
/-- An orthonormal basis of eigenvectors. -/
noncomputable def eb (C : E →L[ℝ] E) : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E :=
  if h : (C : E →ₗ[ℝ] E).IsSymmetric then h.eigenvectorBasis rfl else stdOrthonormalBasis ℝ E

open Classical in
/-- The eigenvalues. -/
noncomputable def ev (C : E →L[ℝ] E) : Fin (Module.finrank ℝ E) → ℝ :=
  if h : (C : E →ₗ[ℝ] E).IsSymmetric then h.eigenvalues rfl else 0

theorem eig {C : E →L[ℝ] E} (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (i : Fin (Module.finrank ℝ E)) : C (eb C i) = ev C i • eb C i := by
  have h : (C : E →ₗ[ℝ] E).IsSymmetric := sC
  simp only [eb, ev, dif_pos h]
  exact h.apply_eigenvectorBasis rfl i

theorem ev_form {C : E →L[ℝ] E} (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (i : Fin (Module.finrank ℝ E)) : ev C i =
    ⟪C (eb C i), eb C i⟫ := by
  rw [eig sC, real_inner_smul_left, real_inner_self_eq_norm_sq, (eb C).orthonormal.1 i]; ring

theorem ev_nonneg {C : E →L[ℝ] E} (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (C0 : ∀ x, 0 ≤ ⟪C x, x⟫) (i : Fin (Module.finrank ℝ E)) : 0 ≤
    ev C i := by
  rw [ev_form sC]; exact C0 _

/-- The matrix is the sum of its eigenpairs. -/
theorem spec {C : E →L[ℝ] E} (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (x : E) : diag (eb C) (ev C) x = C x := by
  rw [diag_apply]
  conv_rhs => rw [← (eb C).sum_repr x, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, eig sC, smul_smul, (eb C).repr_apply_apply, mul_comm]

theorem diag_one {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℝ E) (x : E) : diag u (fun _ => 1) x = x := by
  rw [diag_apply]; simp only [one_mul]
  conv_rhs => rw [← u.sum_repr x]
  exact sum_congr rfl fun i _ => by rw [u.repr_apply_apply]

theorem one_sub {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℝ E) (f : ι → ℝ) (e : E) :
    diag u f e = e - (1 / 2 : ℝ) • diag u (fun i => 2 * (1 - f i)) e := by
  conv_rhs => enter [1]; rw [← diag_one u e]
  rw [diag_apply, diag_apply, diag_apply, smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← sub_smul]; congr 1; ring

/-! ### What the algorithm computes from a batch -/

variable {J : Type*} [Fintype J]

/-- The mean of the scores. -/
noncomputable def avg (g : J → E) : E := (Fintype.card J : ℝ)⁻¹ • ∑ j, g j

/-- The vectors `q_j`. -/
noncomputable def qv (h : ℝ) (g : J → E) (j : J) : E := (h / √(Fintype.card J * (Fintype.card J - 1))) • (g j - avg g)

/-- The estimate `∑ q_j q_jᵀ` of the covariance of the kick noise. -/
noncomputable def est (h : ℝ) (g : J → E) : E →L[ℝ] E := ∑ j, (innerSL ℝ (qv h g j)).smulRight (qv h g j)

omit [FiniteDimensional ℝ E] in
theorem est_apply (h : ℝ) (g : J → E) (e : E) : est h g e = ∑ j, ⟪qv h g j, e⟫ • qv h g j := by simp [est, sum_apply]

omit [FiniteDimensional ℝ E] in
theorem est_sym (h : ℝ) (g : J → E) (x y : E) : ⟪est h g x, y⟫ = ⟪x, est h g y⟫ := by
  rw [est_apply, est_apply, sum_inner, inner_sum]
  exact sum_congr rfl fun j _ => by rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x]; ring

omit [FiniteDimensional ℝ E] in
theorem est_nonneg (h : ℝ) (g : J → E) (x : E) : 0 ≤ ⟪est h g x, x⟫ := by
  rw [est_apply, sum_inner]
  exact sum_nonneg fun j _ => by rw [real_inner_smul_left]; exact mul_self_nonneg _

omit [FiniteDimensional ℝ E] in
theorem qv_sum [Nonempty J] (h : ℝ) (g : J → E) : ∑ j, qv h g j = 0 := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [qv]
  rw [← smul_sum, sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, avg, smul_smul, mul_inv_cancel₀ n0,
      one_smul, sub_self,
    smul_zero]

/-- **The estimate has at most `B - 1` nonzero eigenvalues.** -/
theorem rank_le [Nonempty J] [DecidableEq J] (h : ℝ) (g : J → E) :
    #{i | ev (est h g) i ≠ 0} ≤ Fintype.card J - 1 := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let b := eb (est h g)
  have li : LinearIndependent ℝ fun i : {i // ev (est h g) i ≠ 0} => b i :=
      (b.orthonormal.comp _ Subtype.val_injective).linearIndependent
  have c1 := finrank_span_eq_card li
  have m1 : Submodule.span ℝ (Set.range fun i : {i // ev (est h g) i ≠ 0} => b i) ≤
      Submodule.span ℝ (((univ.erase j₀).image (qv h g) : Finset E) : Set E) := by
    have q0 : ∀ j, qv h g j ∈ Submodule.span ℝ (((univ.erase j₀).image (qv h g) : Finset E) : Set E) := fun j => by
      by_cases hj : j = j₀
      · have : qv h g j = -∑ i ∈ univ.erase j₀, qv h g i := by
          rw [eq_neg_iff_add_eq_zero, hj, add_sum_erase _ _ (mem_univ _)]
          have := Nonempty.intro j₀
          exact qv_sum h g
        rw [this]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => Submodule.subset_span ?_)
        exact mem_coe.mpr (mem_image_of_mem _ hi)
      · exact Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _ (mem_erase.mpr ⟨hj, mem_univ _⟩)))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have e1 : b i = (ev (est h g) i)⁻¹ • est h g (b i) := by
      rw [eig (est_sym h g), smul_smul, inv_mul_cancel₀ i.2, one_smul]
    change b i ∈ _
    rw [e1, est_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (q0 j))
  have c2 := Submodule.finrank_mono m1
  rw [c1] at c2
  have c3 := finrank_span_finset_le_card (R := ℝ) ((univ.erase j₀).image (qv h g))
  have c4 := card_image_le (s := univ.erase j₀) (f := qv h g)
  rw [card_erase_of_mem (mem_univ _), card_univ] at c4
  have c5 : #{i | ev (est h g) i ≠ 0} = Fintype.card {i // ev (est h g) i ≠ 0} := (Fintype.card_subtype _).symm
  rw [c5]; exact c2.trans (c3.trans c4)

/-! ### The estimate for a batch of draws -/

variable {ι : Type*} [Fintype ι] [DecidableEq J] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ : ℝ}

omit [FiniteDimensional ℝ E] [DecidableEq J] [Fintype ι] in
theorem avg_batch [Nonempty J] (a : E) (β : J → ι) : avg (fun j => a + ξ (β j)) = a + av ξ β := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, av, sum_add_distrib, sum_const, card_univ, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀
      n0, one_smul]

omit [FiniteDimensional ℝ E] in
/-- The estimate does not depend on the score at the current state. -/
theorem est_batch (hN : 2 ≤ Fintype.card J) (a : E) (β : J → ι) : est h (fun j => a + ξ (β j)) = Zh ξ h β := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have p0 : 0 < (Fintype.card J : ℝ) * (Fintype.card J - 1) := mul_pos (by linarith) (by linarith)
  ext e
  rw [est_apply, Zh_apply, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  have q : qv h (fun j => a + ξ (β j)) j = (h / √(Fintype.card J * (Fintype.card J - 1))) • (ξ (β j) - av ξ β) := by
    rw [qv, avg_batch]; congr 1; abel
  rw [q, real_inner_smul_left, smul_smul, smul_smul]
  congr 1
  calc _ = (h ^ 2 / √(Fintype.card J * (Fintype.card J - 1)) ^ 2) * ⟪ξ (β j) - av ξ β, e⟫ := by ring
    _ = _ := by rw [sq_sqrt p0.le]

variable (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0)

/-! ### The refresh -/

theorem refresh (hγ : 0 < γ) (h0 : 0 < h) : exp (-γ * h) ^ 2 + √(1 - exp (-2 * γ * h)) ^ 2 = 1 ∧ 0 < √(1 - exp (-2 * γ * h)) := by
  have p : 0 < 1 - exp (-2 * γ * h) := by
    rw [sub_pos, exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
  refine ⟨?_, sqrt_pos.mpr p⟩
  rw [sq_sqrt p.le, ← exp_nat_mul]; push_cast; rw [show 2 * (-γ * h) = -2 * γ * h by ring]; ring

end RTS.AlgoTwo
