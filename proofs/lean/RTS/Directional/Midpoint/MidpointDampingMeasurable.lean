import RTS.Directional.Midpoint.NoiseAsRefresh

/-!
# The damping of the midpoint step is measurable (paper: `thm:midpoint`(i))

`Z(y) = h² Cov(n | y)` is a measurable function of the midpoint because the law of the noise is a kernel, and so is
`P(y) = (1 + Z(y)/4)⁻¹`. The statements of `MidpointLaw` therefore hold for every Gaussian noise kernel.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.MidpointMeas

open GaussOp MidpointLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {κ : Kernel E E} {h : ℝ} {Z : E → E →L[ℝ] E}

theorem measurable_form [IsMarkovKernel κ] (h0 : h ≠ 0) (pZ : ∀ y x, 0 ≤ ⟪Z y x, x⟫)
    (hκ : ∀ y, IsN (κ y) 0 fun t => ⟪Z y t, t⟫ / h ^ 2) (t : E) : Measurable fun y => ⟪Z y t, t⟫ := by
  have sm : ∀ y x, ((h ^ 2)⁻¹ • Z y) x = (h ^ 2)⁻¹ • Z y x := fun _ _ => rfl
  have e : ∀ y, ⟪Z y t, t⟫ = h ^ 2 * ∫ n, ⟪t, n⟫ ^ 2 ∂κ y := fun y => by
    have hN : IsN (κ y) 0 fun t => ⟪((h ^ 2)⁻¹ • Z y) t, t⟫ := (hκ y).congr rfl fun t => by
      rw [sm, real_inner_smul_left, div_eq_inv_mul]
    obtain ⟨m2, m1, v⟩ := hN.moments t (by
      rw [sm, real_inner_smul_left]; have := pZ y t; positivity)
    have := variance_eq_sub m2
    rw [m1, inner_zero_right, v, sm, real_inner_smul_left] at this
    simp only [Pi.pow_apply] at this
    have h2 : h ^ 2 ≠ 0 := pow_ne_zero 2 h0
    field_simp at this
    linarith
  simp only [e]
  have m : StronglyMeasurable fun n : E => ⟪t, n⟫ ^ 2 := (by fun_prop : Continuous fun n : E => ⟪t, n⟫ ^ 2).stronglyMeasurable
  exact (m.integral_kernel (κ := κ)).measurable.const_mul _

theorem measurable_entry [IsMarkovKernel κ] (h0 : h ≠ 0) (sZ : ∀ y a b, ⟪Z y a, b⟫ = ⟪a, Z y b⟫) (pZ : ∀ y x, 0 ≤ ⟪Z y x, x⟫)
    (hκ : ∀ y, IsN (κ y) 0 fun t => ⟪Z y t, t⟫ / h ^ 2) (a b : E) : Measurable fun y => ⟪a, Z y b⟫ := by
  have e : ∀ y, ⟪a, Z y b⟫ = (⟪Z y (a + b), a + b⟫ - ⟪Z y (a - b), a - b⟫) / 4 := fun y => by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [sZ y a b, real_inner_comm a (Z y b)]; ring
  simp only [e]
  exact ((measurable_form h0 pZ hκ _).sub (measurable_form h0 pZ hκ _)).div_const _

/-- The damping `P(y)` exists and is measurable. -/
theorem exists_damping [IsMarkovKernel κ] (h0 : h ≠ 0) (sZ : ∀ y a b, ⟪Z y a, b⟫ = ⟪a, Z y b⟫) (pZ : ∀ y x, 0 ≤ ⟪Z y x, x⟫)
    (hκ : ∀ y, IsN (κ y) 0 fun t => ⟪Z y t, t⟫ / h ^ 2) :
    ∃ P : E → E →L[ℝ] E, (∀ y, Damp (Z y) (P y)) ∧ Measurable fun p : E × E => P p.1 p.2 := by
  choose P hP using fun y => Damp.exists (Z y) (sZ y) (pZ y)
  refine ⟨P, hP, ?_⟩
  let b := stdOrthonormalBasis ℝ E
  let A : E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := fun y => Matrix.of fun i j => ⟪b i, b j + (1 / 4 : ℝ) • Z y (b j)⟫
  let Q : E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := fun y => Matrix.of fun i j => ⟪b i, P y (b j)⟫
  have mA : Measurable A := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    simp only [A, Matrix.of_apply, inner_add_right, real_inner_smul_right]
    exact measurable_const.add ((measurable_entry h0 sZ pZ hκ _ _).const_mul _)
  have ex : ∀ x : E, x = ∑ j, ⟪b j, x⟫ • b j := fun x => (b.sum_repr' x).symm
  have AQ : ∀ y, A y * Q y = 1 := fun y => by
    ext i j
    rw [Matrix.mul_apply]
    have e1 : P y (b j) + (1 / 4 : ℝ) • Z y (P y (b j)) = b j := (hP y).inv' (b j)
    calc ∑ k, A y i k * Q y k j = ⟪b i, ∑ k, ⟪b k, P y (b j)⟫ • (b k + (1 / 4 : ℝ) • Z y (b k))⟫ := by
          rw [inner_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_right, mul_comm]; rfl
      _ = ⟪b i, P y (b j) + (1 / 4 : ℝ) • Z y (P y (b j))⟫ := by
          congr 1
          conv_rhs => rw [ex (P y (b j))]
          simp only [map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib, smul_add]
          exact Finset.sum_congr rfl fun k _ => by rw [smul_comm]
      _ = _ := by rw [e1, b.inner_eq_ite, Matrix.one_apply]
  have eQ : ∀ y, Q y = (A y).det⁻¹ • (A y).adjugate := fun y => by
    rw [← Matrix.inv_eq_right_inv (AQ y), Matrix.inv_def, Ring.inverse_eq_inv']
  have mQ : ∀ i j, Measurable fun y => Q y i j := fun i j => by
    simp only [eQ, Matrix.smul_apply, smul_eq_mul]
    have c1 : Continuous fun M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ => M.det := continuous_id.matrix_det
    have c2 : Continuous fun M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ => M.adjugate i j :=
      (continuous_id.matrix_adjugate).matrix_elem i j
    exact (c1.measurable.comp mA).inv.mul (c2.measurable.comp mA)
  have e : ∀ p : E × E, P p.1 p.2 = ∑ j, ⟪b j, p.2⟫ • ∑ i, Q p.1 i j • b i := fun p => by
    conv_lhs => rw [ex p.2, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; congr 1; exact ex _
  simp only [e]
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  have m1 : Measurable fun p : E × E => ⟪b j, p.2⟫ := by fun_prop
  exact m1.smul (Finset.measurable_fun_sum _ fun i _ => ((mQ i j).comp measurable_fst).smul_const _)

end RTS.MidpointMeas
