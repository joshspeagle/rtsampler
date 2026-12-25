import RTS.Basics.LinearChains.StableMatrices
import RTS.Basics.Gaussian.ReferenceSamplerLaws

/-!
# The stationary law of a stable linear chain

`z' = A z + w` with independent noise `w` of any law. If `Aⁿ z → 0` for every `z`, at most one
probability law is stationary and every start converges to it. For Gaussian noise on several copies
of `N(0, I_D)` the stationary law is found by solving one matrix equation.
-/

open MeasureTheory ProbabilityTheory Filter Topology Complex Matrix
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.LinearLaw

section general

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

/-- One step of the chain on laws. -/
noncomputable def step (A : F →L[ℝ] F) (κ μ : Measure F) : Measure F :=
  (μ.prod κ).map fun z => A z.1 + z.2

variable (A : F →L[ℝ] F) (κ μ ν : Measure F) [IsProbabilityMeasure κ] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

instance : IsProbabilityMeasure (step A κ μ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem charFunDual_step (L : StrongDual ℝ F) :
    charFunDual (step A κ μ) L = charFunDual μ (L.comp A) * charFunDual κ L := by
  rw [charFunDual_apply, charFunDual_apply, charFunDual_apply, step,
    integral_map (by fun_prop) (by fun_prop), ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [map_add, ofReal_add, add_mul, Complex.exp_add, ContinuousLinearMap.comp_apply]

theorem iterate_prob (k : ℕ) : IsProbabilityMeasure ((step A κ)^[k] μ) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [Function.iterate_succ_apply']; infer_instance

theorem charFunDual_iterate (L : StrongDual ℝ F) (k : ℕ) :
    charFunDual ((step A κ)^[k] μ) L =
      charFunDual μ (L.comp (A ^ k)) * ∏ j ∈ Finset.range k, charFunDual κ (L.comp (A ^ j)) := by
  induction k generalizing L with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ k ih =>
    have := iterate_prob A κ μ k
    rw [Function.iterate_succ_apply', charFunDual_step, ih, Finset.prod_range_succ']
    have e : ∀ j, (L.comp A).comp (A ^ j) = L.comp (A ^ (j + 1)) := fun j => by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    simp only [e, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    ring

variable {A}

theorem tendsto_one (hA : ∀ z, Tendsto (fun k => (A ^ k) z) atTop (𝓝 0)) (L : StrongDual ℝ F) :
    Tendsto (fun k => charFunDual μ (L.comp (A ^ k))) atTop (𝓝 1) := by
  simp only [charFunDual_apply]
  have h1 : (1:ℂ) = ∫ _ : F, (1:ℂ) ∂μ := by simp
  rw [h1]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => by fun_prop)
    (integrable_const _) (fun k => .of_forall fun z => ?_) (.of_forall fun z => ?_)
  · rw [Complex.norm_exp_ofReal_mul_I]
  · have h2 := (L.continuous.tendsto 0).comp (hA z)
    rw [map_zero] at h2
    have h3 := ((Complex.continuous_ofReal.tendsto 0).comp h2).mul_const I
    have h4 := (Complex.continuous_exp.tendsto _).comp h3
    simpa [Function.comp_def] using h4

theorem prod_le_one (L : StrongDual ℝ F) (k : ℕ) :
    ‖∏ j ∈ Finset.range k, charFunDual κ (L.comp (A ^ j))‖ ≤ 1 := by
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [charFunDual_apply]
  refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun z => ?_)).trans (by simp)
  rw [Complex.norm_exp_ofReal_mul_I]

/-- Two starts are forgotten: the characteristic functions of the two laws merge. -/
theorem merge (hA : ∀ z, Tendsto (fun k => (A ^ k) z) atTop (𝓝 0)) (L : StrongDual ℝ F) :
    Tendsto (fun k => charFunDual ((step A κ)^[k] μ) L - charFunDual ((step A κ)^[k] ν) L)
      atTop (𝓝 0) := by
  have h := (tendsto_one μ hA L).sub (tendsto_one ν hA L)
  rw [sub_self] at h
  refine squeeze_zero_norm (fun k => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp h)
  rw [charFunDual_iterate, charFunDual_iterate, ← sub_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one κ L k)

/-- **At most one stationary law.** -/
theorem unique (hA : ∀ z, Tendsto (fun k => (A ^ k) z) atTop (𝓝 0)) (hμ : step A κ μ = μ)
    (hν : step A κ ν = ν) : μ = ν := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have h := merge κ μ ν hA L
  simp only [Function.iterate_fixed hμ, Function.iterate_fixed hν] at h
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h)

/-- Every start converges to the stationary law, in characteristic functions. -/
theorem converges (hA : ∀ z, Tendsto (fun k => (A ^ k) z) atTop (𝓝 0)) (hν : step A κ ν = ν)
    (L : StrongDual ℝ F) :
    Tendsto (fun k => charFunDual ((step A κ)^[k] μ) L) atTop (𝓝 (charFunDual ν L)) := by
  have h := (merge κ μ ν hA L).add_const (charFunDual ν L)
  simp only [Function.iterate_fixed hν, sub_add_cancel, zero_add] at h
  exact h

end general

section gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {l m n : ℕ}

/-- A matrix acting on a tuple of vectors of `E`. -/
noncomputable def act (a : Matrix (Fin n) (Fin m) ℝ) : (Fin m → E) →L[ℝ] (Fin n → E) :=
  ContinuousLinearMap.pi fun i => ∑ j, a i j • ContinuousLinearMap.proj j

theorem act_apply (a : Matrix (Fin n) (Fin m) ℝ) (z : Fin m → E) (i : Fin n) :
    act a z i = ∑ j, a i j • z j := by
  simp [act]

theorem act_mul (a : Matrix (Fin n) (Fin m) ℝ) (b : Matrix (Fin m) (Fin l) ℝ) (z : Fin l → E) :
    act a (act b z) = act (a * b) z := by
  funext i
  simp only [act_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

theorem act_pow (a : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (z : Fin n → E) :
    (act a ^ k) z = act (a ^ k) z := by
  induction k generalizing z with
  | zero => funext i; simp [act_apply, Matrix.one_apply]
  | succ k ih => rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, act_mul, ← pow_succ]

/-- `aᵏ → 0` when all complex eigenvalues of `a` are inside the unit circle. -/
theorem act_tendsto {a : Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ z ∈ spectrum ℂ (a.map ((↑) : ℝ → ℂ)), ‖z‖ < 1) (z : Fin n → E) :
    Tendsto (fun k => (act a ^ k) z) atTop (𝓝 0) := by
  have h : ∀ i j, Tendsto (fun k => (a ^ k) i j) atTop (𝓝 0) := fun i j => by
    have h1 := StableFlow.pow_entry _ ha i j
    have h2 : ∀ k, (a.map ((↑) : ℝ → ℂ) ^ k) i j = ((a ^ k) i j : ℂ) := fun k => by
      have := (Matrix.map_pow (f := Complex.ofRealHom) a k)
      exact (congrFun (congrFun this i) j).symm
    simp only [h2] at h1
    exact_mod_cast (Complex.continuous_re.tendsto 0).comp h1
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [act_pow, act_apply, Pi.zero_apply]
  have := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => (h i j).smul_const (z j)
  simpa using this

/-- The law of `b ξ` for a tuple `ξ` of independent standard normal vectors. -/
noncomputable def block (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b : Matrix (Fin n) (Fin m) ℝ) :
    Measure (Fin n → E) :=
  (Measure.pi fun _ : Fin m => stdGaussian E).map (act b)

instance (b : Matrix (Fin n) (Fin m) ℝ) : IsProbabilityMeasure (block E b) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- The vectors that represent a linear functional on tuples. -/
noncomputable def rep (L : StrongDual ℝ (Fin n → E)) (i : Fin n) : E :=
  (InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.single ℝ (fun _ => E) i))

theorem rep_apply (L : StrongDual ℝ (Fin n → E)) (z : Fin n → E) : L z = ∑ i, ⟪rep L i, z i⟫ := by
  have h : ∀ i, ⟪rep L i, z i⟫ = L (Pi.single i (z i)) := fun i => by
    rw [rep, InnerProductSpace.toDual_symm_apply]; rfl
  simp only [h, ← map_sum]
  rw [Finset.univ_sum_single]

theorem charFunDual_block (b : Matrix (Fin n) (Fin m) ℝ) (L : StrongDual ℝ (Fin n → E)) :
    charFunDual (block E b) L =
      Complex.exp ((-(∑ i, ∑ j, (b * bᵀ) i j * ⟪rep L i, rep L j⟫) / 2 : ℝ)) := by
  rw [charFunDual_apply, block, integral_map (by fun_prop) (by fun_prop)]
  have e1 : ∀ ξ : Fin m → E, L (act b ξ) = ∑ k, ⟪ξ k, ∑ i, b i k • rep L i⟫ := fun ξ => by
    simp only [rep_apply, act_apply, inner_sum, real_inner_smul_right]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  have e2 : ∀ ξ : Fin m → E, Complex.exp (L (act b ξ) * I) =
      ∏ k, Complex.exp (⟪ξ k, ∑ i, b i k • rep L i⟫ * I) := fun ξ => by
    rw [e1, ← Complex.exp_sum]; push_cast; rw [Finset.sum_mul]
  simp only [e2]
  rw [integral_fintype_prod_eq_prod (fun k (x : E) => Complex.exp (⟪x, ∑ i, b i k • rep L i⟫ * I))]
  simp only [← charFun_apply, charFun_stdGaussian]
  rw [← Complex.exp_sum]
  congr 1
  have e3 : ∑ i, ∑ j, (b * bᵀ) i j * ⟪rep L i, rep L j⟫ = ∑ k, ‖∑ i, b i k • rep L i‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    calc _ = ∑ i, ∑ k, ∑ j, b i k * b j k * ⟪rep L i, rep L j⟫ :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, b i k * b j k * ⟪rep L i, rep L j⟫ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e3]; push_cast
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem rep_comp (L : StrongDual ℝ (Fin n → E)) (a : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    rep (L.comp (act a)) i = ∑ p, a p i • rep L p := by
  refine ext_inner_right ℝ fun x => ?_
  have h : ⟪rep (L.comp (act a)) i, x⟫ = L (act a (Pi.single i x)) := by
    rw [rep, InnerProductSpace.toDual_symm_apply]; rfl
  rw [h, rep_apply, sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [act_apply, real_inner_smul_left]
  simp [Pi.single_apply, real_inner_smul_right]

theorem form_comp (l : Fin n → E) (a : Matrix (Fin n) (Fin m) ℝ) (c : Matrix (Fin m) (Fin m) ℝ) :
    ∑ i, ∑ j, c i j * ⟪∑ p, a p i • l p, ∑ q, a q j • l q⟫ =
      ∑ p, ∑ q, (a * c * aᵀ) p q * ⟪l p, l q⟫ := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  have f : ∀ F : Fin m → Fin m → Fin n → Fin n → ℝ,
      ∑ i, ∑ j, ∑ q, ∑ p, F i j q p = ∑ p, ∑ q, ∑ j, ∑ i, F i j q p := fun F =>
    calc _ = ∑ i, ∑ j, ∑ p, ∑ q, F i j q p :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ i, ∑ p, ∑ j, ∑ q, F i j q p := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ p, ∑ i, ∑ j, ∑ q, F i j q p := Finset.sum_comm
      _ = ∑ p, ∑ i, ∑ q, ∑ j, F i j q p :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ p, ∑ q, ∑ i, ∑ j, F i j q p := Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
  rw [f]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- The law depends on `b` only through the covariance `b bᵀ`. -/
theorem block_congr {b : Matrix (Fin n) (Fin m) ℝ} {c : Matrix (Fin n) (Fin l) ℝ}
    (h : b * bᵀ = c * cᵀ) : block E b = block E c := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_block, charFunDual_block, h]

/-- One step of the chain from a Gaussian law. -/
theorem step_block {a : Matrix (Fin n) (Fin n) ℝ} {b : Matrix (Fin n) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin l) ℝ} {k : ℕ} {c : Matrix (Fin n) (Fin k) ℝ}
    (h : a * (b * bᵀ) * aᵀ + s * sᵀ = c * cᵀ) :
    step (act a) (block E s) (block E b) = block E c := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_step, charFunDual_block, charFunDual_block, charFunDual_block, ← Complex.exp_add]
  simp only [rep_comp]
  rw [form_comp, ← h]
  congr 1
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  push_cast; ring

/-- **The stationary law of a stable linear chain with Gaussian noise.** If `b bᵀ` solves the
covariance equation, `N(0, b bᵀ ⊗ I)` is the only stationary law. -/
theorem stationary_iff {a : Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ z ∈ spectrum ℂ (a.map ((↑) : ℝ → ℂ)), ‖z‖ < 1) {b : Matrix (Fin n) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin l) ℝ} (h : a * (b * bᵀ) * aᵀ + s * sᵀ = b * bᵀ)
    (μ : Measure (Fin n → E)) [IsProbabilityMeasure μ] :
    step (act a) (block E s) μ = μ ↔ μ = block E b := by
  constructor
  · intro hμ; exact unique _ _ _ (act_tendsto ha) hμ (step_block h)
  · rintro rfl; exact step_block h

/-- The law of a linear combination of the components. -/
theorem block_comb (b : Matrix (Fin n) (Fin m) ℝ) (r : Fin n → ℝ) {s : ℝ}
    (hs : s ^ 2 = ∑ i, ∑ j, r i * r j * (b * bᵀ) i j) :
    (block E b).map (fun z => ∑ i, r i • z i) = Reference.gauss E s := by
  rw [block, Measure.map_map (by fun_prop) (by fun_prop)]
  have e : ((fun z : Fin n → E => ∑ i, r i • z i) ∘ act b) =
      fun ξ : Fin m → E => ∑ k, (∑ i, r i * b i k) • ξ k := by
    funext ξ
    simp only [Function.comp_apply, act_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  rw [e]
  refine Reference.gauss_sum _ ?_
  rw [hs]
  simp only [sq, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply]
  calc _ = ∑ i, ∑ k, ∑ j, r i * r j * (b i k * b j k) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, r i * r j * (b i k * b j k) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring

end gaussian

/-- Eigenvalues of a real `2 × 2` matrix are the roots of `z² - tr z + det`. -/
theorem spectrum_two (a : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (a.map ((↑) : ℝ → ℂ)) ↔ z ^ 2 - (a.trace : ℂ) * z + (a.det : ℂ) = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two, Polynomial.IsRoot.def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C]
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp

end RTS.LinearLaw
