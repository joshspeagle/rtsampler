import RTS.Directional.NoiseLimit.NoiseLimitRule
import RTS.Directional.StepRule.DampingWithCut

/-!
# Gaussian laws on a Euclidean space, by mean and covariance form

`IsN μ m q` says that `μ` is the Gaussian law with mean `m` whose covariance has the quadratic form
`q`, for example `q t = ⟪C t, t⟫`.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped RealInnerProductSpace

namespace RTS.GaussOp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The Gaussian law with mean `m` and covariance form `q`. -/
structure IsN (μ : Measure E) (m : E) (q : E → ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  cf : ∀ t, charFun μ t = cexp (⟪m, t⟫ * I - q t / 2)

theorem IsN.ext {μ ν : Measure E} {m : E} {q : E → ℝ} (h : IsN μ m q) (h' : IsN ν m q) : μ = ν := by
  have := h.prob; have := h'.prob
  exact Measure.ext_of_charFun (funext fun t => by rw [h.cf, h'.cf])

theorem IsN.congr {μ : Measure E} {m m' : E} {q q' : E → ℝ} (h : IsN μ m q) (hm : m = m')
    (hq : ∀ t, q t = q' t) : IsN μ m' q' := by
  rw [← hm, ← funext hq]; exact h

theorem isN_std : IsN (stdGaussian E) 0 (fun t => ‖t‖ ^ 2) := by
  refine ⟨inferInstance, fun t => ?_⟩
  rw [charFun_stdGaussian]; congr 1; simp; ring

/-- Affine images. `A'` is the transpose of `A`. -/
theorem IsN.affine {μ : Measure E} {m : E} {q : E → ℝ} (h : IsN μ m q) (A : E →L[ℝ] F) (A' : F → E)
    (hA : ∀ x t, ⟪A x, t⟫ = ⟪x, A' t⟫) (b : F) :
    IsN (μ.map fun x => A x + b) (A m + b) (fun t => q (A' t)) := by
  have := h.prob
  refine ⟨(Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance, fun t => ?_⟩
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have e : ∀ x, cexp (⟪A x + b, t⟫ * I) = cexp (⟪x, A' t⟫ * I) * cexp (⟪b, t⟫ * I) := fun x => by
    rw [inner_add_left, hA, ← Complex.exp_add]; push_cast; ring_nf
  simp only [e]
  rw [integral_mul_const, ← charFun_apply, h.cf, ← Complex.exp_add, inner_add_left, hA]
  congr 1; push_cast; ring

/-- Sums of independent Gaussian vectors. -/
theorem IsN.add {μ ν : Measure E} {m n : E} {q r : E → ℝ} (h : IsN μ m q) (h' : IsN ν n r) :
    IsN ((μ.prod ν).map fun z => z.1 + z.2) (m + n) (fun t => q t + r t) := by
  have := h.prob; have := h'.prob
  refine ⟨(Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance, fun t => ?_⟩
  have := charFun_map_add_prod_eq_mul (μ := μ) (ν := ν)
  rw [this, Pi.mul_apply, h.cf, h'.cf, ← Complex.exp_add, inner_add_left]
  congr 1; push_cast; ring

/-- A symmetric, positive semidefinite operator has a symmetric square root. -/
theorem exists_sqrt (C : E →L[ℝ] E) (hs : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (hp : ∀ x, 0 ≤ ⟪C x, x⟫) :
    ∃ S : E →L[ℝ] E, (∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) ∧ ∀ x, S (S x) = C x := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n := ⟨_, rfl⟩
  have hC : (C : E →ₗ[ℝ] E).IsSymmetric := hs
  let b := hC.eigenvectorBasis hn
  let l := hC.eigenvalues hn
  have hb : ∀ i, C (b i) = l i • b i := fun i => hC.apply_eigenvectorBasis hn i
  have l0 : ∀ i, 0 ≤ l i := fun i => by
    have := hp (b i)
    rwa [hb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at this
  refine ⟨CutRule.diag b fun i => √(l i), CutRule.diag_sym b _, fun x => ?_⟩
  have h1 : C x = ∑ i, (l i * ⟪b i, x⟫) • b i := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, hb, smul_smul, b.repr_apply_apply, mul_comm]
  rw [h1, CutRule.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← CutRule.diag_sym, CutRule.diag_apply, sum_inner]
  simp only [real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← mul_assoc, Real.mul_self_sqrt (l0 i)]

theorem exists_isN (m : E) (C : E →L[ℝ] E) (hs : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (hp : ∀ x, 0 ≤ ⟪C x, x⟫) :
    ∃ μ : Measure E, IsN μ m (fun t => ⟪C t, t⟫) := by
  obtain ⟨S, h1, h2⟩ := exists_sqrt C hs hp
  refine ⟨_, (isN_std.affine S S h1 m).congr (by simp) fun t => ?_⟩
  rw [← h2, h1, real_inner_self_eq_norm_sq]

/-- The law of one coordinate. -/
theorem IsN.coord {μ : Measure E} {m : E} {C : E →L[ℝ] E} (h : IsN μ m (fun t => ⟪C t, t⟫)) (a : E)
    (ha : 0 ≤ ⟪C a, a⟫) : μ.map (fun x => ⟪a, x⟫) = gaussianReal ⟪a, m⟫ ⟪C a, a⟫.toNNReal := by
  have := h.prob
  have : IsProbabilityMeasure (μ.map fun x => ⟪a, x⟫) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun s => ?_)
  rw [charFun_gaussianReal, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have e : ∀ x : E, ⟪⟪a, x⟫, s⟫ = ⟪x, s • a⟫ := fun x => by
    rw [real_inner_smul_right, real_inner_comm x a]; simp [mul_comm]
  simp only [e]
  rw [← charFun_apply, h.cf]
  congr 1
  rw [real_inner_smul_right, map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_comm]
  push_cast
  rw [Real.coe_toNNReal _ ha]
  ring_nf

theorem IsN.moments {μ : Measure E} {m : E} {C : E →L[ℝ] E} (h : IsN μ m (fun t => ⟪C t, t⟫)) (a : E)
    (ha : 0 ≤ ⟪C a, a⟫) : MemLp (fun x => ⟪a, x⟫) 2 μ ∧ ∫ x, ⟪a, x⟫ ∂μ = ⟪a, m⟫ ∧
      Var[fun x => ⟪a, x⟫; μ] = ⟪C a, a⟫ := by
  have := h.prob
  have hl : HasLaw (fun x => ⟪a, x⟫) (gaussianReal ⟪a, m⟫ ⟪C a, a⟫.toNNReal) μ := ⟨by fun_prop, h.coord a ha⟩
  refine ⟨?_, ?_, ?_⟩
  · have := memLp_id_gaussianReal' (μ := ⟪a, m⟫) (v := ⟪C a, a⟫.toNNReal) 2 (by norm_num)
    rw [← hl.map_eq] at this
    exact (memLp_map_measure_iff (by fun_prop) hl.aemeasurable).mp this
  · rw [hl.integral_eq, integral_id_gaussianReal]
  · rw [hl.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ ha]

/-! ### Pairs of vectors -/

/-- A law on `E × F` is determined by the averages of `exp (i (⟪x, a⟫ + ⟪y, b⟫))`. -/
theorem ext_pair {μ ν : Measure (E × F)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, ∫ z, cexp ((⟪z.1, a⟫ + ⟪z.2, b⟫ : ℝ) * I) ∂μ = ∫ z, cexp ((⟪z.1, a⟫ + ⟪z.2, b⟫ : ℝ) * I) ∂ν) :
    μ = ν := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply]
  have e : ∀ z : E × F, L z = ⟪z.1, (InnerProductSpace.toDual ℝ E).symm (L.comp (.inl ℝ E F))⟫ +
      ⟪z.2, (InnerProductSpace.toDual ℝ F).symm (L.comp (.inr ℝ E F))⟫ := fun z => by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, real_inner_comm,
      InnerProductSpace.toDual_symm_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    rw [← map_add]; simp
  simp only [e]
  exact h _ _

/-- The characteristic function of a product of Gaussian laws. -/
theorem prod_cf {μ : Measure E} {ν : Measure F} {m : E} {n : F} {q : E → ℝ} {r : F → ℝ} (h : IsN μ m q)
    (h' : IsN ν n r) (a : E) (b : F) : ∫ z, cexp ((⟪z.1, a⟫ + ⟪z.2, b⟫ : ℝ) * I) ∂(μ.prod ν) =
      cexp ((⟪m, a⟫ + ⟪n, b⟫) * I - (q a + r b) / 2) := by
  have := h.prob; have := h'.prob
  have e : ∀ z : E × F, cexp ((⟪z.1, a⟫ + ⟪z.2, b⟫ : ℝ) * I) = cexp (⟪z.1, a⟫ * I) * cexp (⟪z.2, b⟫ * I) :=
    fun z => by rw [← Complex.exp_add]; push_cast; ring_nf
  simp only [e]
  rw [integral_prod_mul (fun x => cexp (⟪x, a⟫ * I)) fun y => cexp (⟪y, b⟫ * I), ← charFun_apply,
    ← charFun_apply, h.cf, h'.cf, ← Complex.exp_add]
  congr 1; ring

end RTS.GaussOp
