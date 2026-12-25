import RTS.Concentration.FixedStep.NoisyStepMoments

/-!
# Exponential moments of anisotropic kick noise (paper: `ass:C`(iii))

The noise is `K ζ` with `ζ` standard normal, `tr KᵀK = D` and `‖K‖² ≤ c`. For `√D ≥ 4c` the exponential moments that enter
the one-step estimates are bounded by `6 e^{4c}`, with no dependence on the dimension.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.CoordNoise

open Sampler StepNoise StepMoments NoiseMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The normalization of the noise: `tr KᵀK = D` and `‖K‖² ≤ c`. -/
structure Nrm (K : E →L[ℝ] E) (c : ℝ) : Prop where
  tr : LinearMap.trace ℝ E ((K.adjoint ∘L K : E →L[ℝ] E) : E →ₗ[ℝ] E) = Module.finrank ℝ E
  op : ‖K‖ ^ 2 ≤ c

theorem Nrm.c0 {K : E →L[ℝ] E} {c : ℝ} (h : Nrm K c) : 0 ≤ c := (sq_nonneg _).trans h.op

/-- Isotropic noise is the case `K = 1`. -/
theorem nrm_one : Nrm (1 : E →L[ℝ] E) 1 := by
  refine ⟨?_, ?_⟩
  · have e : ((ContinuousLinearMap.adjoint (1 : E →L[ℝ] E) ∘L 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id := by
      ext x
      have : ContinuousLinearMap.adjoint (1 : E →L[ℝ] E) = 1 := by
        refine ContinuousLinearMap.ext fun y => ext_inner_right ℝ fun z => ?_
        rw [ContinuousLinearMap.adjoint_inner_left]; rfl
      rw [this]; rfl
    rw [e, LinearMap.trace_id]
  · have : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg (1 : E →L[ℝ] E)]

/-- `‖K x‖²` in an orthonormal basis of eigenvectors of `KᵀK`. -/
theorem exists_diag {K : E →L[ℝ] E} {c : ℝ} (h : Nrm K c) : ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (l : Fin (Module.finrank ℝ E) → ℝ), (∀ i, 0 ≤ l i ∧ l i ≤ c) ∧ ∑ i, l i = Module.finrank ℝ E ∧
      ∀ x, ‖K x‖ ^ 2 = ∑ i, l i * ⟪b i, x⟫ ^ 2 := by
  let T : E →L[ℝ] E := K.adjoint ∘L K
  have hT : (T : E →ₗ[ℝ] E).IsSymmetric := (ContinuousLinearMap.isPositive_adjoint_comp_self K).isSymmetric
  have hTx : ∀ x y, ⟪T x, y⟫ = ⟪K x, K y⟫ := fun x y => ContinuousLinearMap.adjoint_inner_left K y (K x)
  let b := hT.eigenvectorBasis rfl
  let l := hT.eigenvalues rfl
  have hb : ∀ i, T (b i) = l i • b i := fun i => hT.apply_eigenvectorBasis rfl i
  have hl : ∀ i, l i = ‖K (b i)‖ ^ 2 := fun i => by
    have := hTx (b i) (b i)
    rw [hb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one, real_inner_self_eq_norm_sq] at this
    simpa using this
  refine ⟨b, l, fun i => ⟨by rw [hl]; positivity, ?_⟩, ?_, fun x => ?_⟩
  · rw [hl]
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm _) 2) ?_
    rw [b.norm_eq_one, mul_one]; exact h.op
  · have := h.tr
    rw [LinearMap.trace_eq_sum_inner _ b] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    change l i = ⟪b i, T (b i)⟫
    rw [hb, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]; simp
  · rw [← real_inner_self_eq_norm_sq, ← hTx, ← b.sum_inner_mul_inner (T x) x]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ⟪T x, b i⟫ = l i * ⟪b i, x⟫ := by
      have e : ⟪T x, b i⟫ = ⟪x, T (b i)⟫ := hT x (b i)
      rw [e, hb, real_inner_smul_right, real_inner_comm]
    rw [this]; ring

theorem std_real : stdGaussian ℝ = gaussianReal 0 1 := by
  have h := law_inner (E := ℝ) (w := 1) (by simp)
  have e : (fun x : ℝ => ⟪(1 : ℝ), x⟫) = id := by funext x; simp
  rwa [e, Measure.map_id] at h

theorem lint_one {t : ℝ} (ht : t < 1 / 2) : ∫⁻ x : ℝ, ENNReal.ofReal (exp (t * x ^ 2)) ∂gaussianReal 0 1 =
    ENNReal.ofReal ((1 - 2 * t) ^ (-(1 / 2 : ℝ))) := by
  have h := lintegral_exp_sq (E := ℝ) ht
  rw [std_real] at h
  simpa using h

theorem int_one {t : ℝ} (ht : t < 1 / 2) : Integrable (fun x : ℝ => exp (t * x ^ 2)) (gaussianReal 0 1) ∧
    ∫ x : ℝ, exp (t * x ^ 2) ∂gaussianReal 0 1 = (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := by
  have h := lint_one ht
  have p : 0 ≤ (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := by have : 0 < 1 - 2 * t := by linarith
                                                  positivity
  have m : AEStronglyMeasurable (fun x : ℝ => exp (t * x ^ 2)) (gaussianReal 0 1) := by fun_prop
  refine ⟨⟨m, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => (exp_pos _).le), h]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => (exp_pos _).le) m, h, ENNReal.toReal_ofReal p]

variable [MeasurableSpace E] [BorelSpace E]

theorem lint_form {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {a : Fin n → ℝ} (ha : ∀ i, a i < 1 / 2) :
    ∫⁻ ζ, ENNReal.ofReal (exp (∑ i, a i * ⟪b i, ζ⟫ ^ 2)) ∂stdGaussian E =
      ENNReal.ofReal (∏ i, (1 - 2 * a i) ^ (-(1 / 2 : ℝ))) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, lintegral_map (by fun_prop) (by fun_prop)]
  have e : ∀ x : Fin n → ℝ, exp (∑ i, a i * ⟪b i, ∑ j, x j • b j⟫ ^ 2) = ∏ i, exp (a i * x i ^ 2) := fun x => by
    rw [exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 3
    simp [inner_sum, real_inner_smul_right, b.inner_eq_ite]
  simp only [e]
  have I : Integrable (fun x : Fin n → ℝ => ∏ i, exp (a i * x i ^ 2)) (Measure.pi fun _ => gaussianReal 0 1) :=
    Integrable.fintype_prod (f := fun i (x : ℝ) => exp (a i * x ^ 2)) fun i => (int_one (ha i)).1
  rw [← ofReal_integral_eq_lintegral_ofReal I (.of_forall fun x => by positivity),
    integral_fintype_prod_eq_prod (fun i (x : ℝ) => exp (a i * x ^ 2))]
  simp only [fun i => (int_one (ha i)).2]

/-- `E e^{s(‖Kζ‖² - D)} ≤ e^{4c}` for `|s| = 1/√D`. -/
theorem exp_sqK {K : E →L[ℝ] E} {c d s : ℝ} (h : Nrm K c) (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E)
    (h4 : 4 * c ≤ d) (hs : |s| = 1 / d) :
    ∫⁻ ζ, ENNReal.ofReal (exp (s * (‖K ζ‖ ^ 2 - d ^ 2))) ∂stdGaussian E ≤ ENNReal.ofReal (exp (4 * c)) := by
  obtain ⟨b, l, l0, ls, hK⟩ := exists_diag h
  have x4 : ∀ i, |s * l i| ≤ 1 / 4 := fun i => by
    rw [abs_mul, hs, abs_of_nonneg (l0 i).1, one_div_mul_eq_div, div_le_iff₀ hd]
    linarith [(l0 i).2]
  have x2 : ∀ i, s * l i < 1 / 2 := fun i => lt_of_le_of_lt (abs_le.mp (x4 i)).2 (by norm_num)
  have e : ∀ ζ : E, ENNReal.ofReal (exp (s * (‖K ζ‖ ^ 2 - d ^ 2))) =
      ENNReal.ofReal (exp (-(s * d ^ 2))) * ENNReal.ofReal (exp (∑ i, (s * l i) * ⟪b i, ζ⟫ ^ 2)) := fun ζ => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, hK]
    congr 2
    rw [mul_sub, Finset.mul_sum]
    simp only [mul_assoc]; ring
  simp only [e]
  rw [lintegral_const_mul _ (by fun_prop), lint_form b x2,
    ← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have one : ∀ i, (1 - 2 * (s * l i)) ^ (-(1 / 2 : ℝ)) ≤ exp (s * l i + 4 * (c / d ^ 2 * l i)) := fun i => by
    have a := abs_le.mp (x4 i)
    have p : 0 < 1 - 2 * (s * l i) := by linarith [a.2]
    rw [rpow_def_of_pos p]
    refine exp_le_exp.mpr ?_
    have L := LyapunovStep.log_bound (z := -2 * (s * l i)) (by rw [abs_mul, abs_neg, abs_two]; linarith [x4 i])
    rw [show 1 + -2 * (s * l i) = 1 - 2 * (s * l i) by ring,
      abs_of_nonneg (by nlinarith [sq_nonneg (s * l i)] : 0 ≤ (-2 * (s * l i)) * (-2 * (s * l i)))] at L
    have q : (s * l i) ^ 2 ≤ c / d ^ 2 * l i := by
      have : (s * l i) ^ 2 = l i * l i / d ^ 2 := by rw [mul_pow, ← sq_abs s, hs]; field_simp
      rw [this, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (l0 i).2 (l0 i).1) (by positivity)
    have := (abs_le.mp L).1
    nlinarith
  have p0 : ∀ i, 0 ≤ (1 - 2 * (s * l i)) ^ (-(1 / 2 : ℝ)) := fun i => by
    have p : 0 < 1 - 2 * (s * l i) := by have := (abs_le.mp (x4 i)).2; linarith
    positivity
  calc _ ≤ exp (-(s * d ^ 2)) * ∏ i, exp (s * l i + 4 * (c / d ^ 2 * l i)) := by
        gcongr with i _
        · exact fun i _ => p0 i
        · exact one i
    _ = exp (4 * c) := by
        rw [← exp_sum, ← exp_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ls, ← hD]
        congr 1; field_simp; ring

theorem exp_innerK {w : E} (a : ℝ) : ∫⁻ x : E, ENNReal.ofReal (exp (a * ⟪w, x⟫)) ∂stdGaussian E =
    ENNReal.ofReal (exp (a ^ 2 * ‖w‖ ^ 2 / 2)) := by
  have L := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ w)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at L
  have M := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖w‖ ^ 2).toNNReal)) a
  rw [mgf, zero_mul, zero_add, coe_toNNReal _ (by positivity)] at M
  have I : Integrable (fun x : ℝ => exp (a * x)) (gaussianReal 0 (‖w‖ ^ 2).toNNReal) := integrable_exp_mul_gaussianReal a
  have k : ∫⁻ x : ℝ, ENNReal.ofReal (exp (a * x)) ∂gaussianReal 0 (‖w‖ ^ 2).toNNReal =
      ENNReal.ofReal (exp (‖w‖ ^ 2 * a ^ 2 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal I (.of_forall fun x => (exp_pos _).le)]
    exact congrArg _ M
  rw [← L, lintegral_map (by fun_prop) (by fun_prop)] at k
  rw [show a ^ 2 * ‖w‖ ^ 2 / 2 = ‖w‖ ^ 2 * a ^ 2 / 2 by ring, ← k]
  rfl

theorem abs_split (x : ℝ) : ENNReal.ofReal (exp |x|) ≤ ENNReal.ofReal (exp x) + ENNReal.ofReal (exp (-x)) := by
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases abs_cases x with h | h <;> rw [h.1] <;> linarith [exp_pos x, exp_pos (-x)]

theorem exp_abs_innerK {K : E →L[ℝ] E} {c : ℝ} (h : Nrm K c) {w : E} (hw : ‖w‖ = 1) :
    ∫⁻ x : E, ENNReal.ofReal (exp |⟪w, K x⟫|) ∂stdGaussian E ≤ ENNReal.ofReal (2 * exp (4 * c)) := by
  have e : ∀ x, ⟪w, K x⟫ = ⟪K.adjoint w, x⟫ := fun x => (ContinuousLinearMap.adjoint_inner_left K x w).symm
  have n : ‖K.adjoint w‖ ^ 2 ≤ c := by
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (K.adjoint.le_opNorm w) 2) ?_
    rw [hw, mul_one, LinearIsometryEquiv.norm_map]; exact h.op
  have one : ∀ a : ℝ, a ^ 2 = 1 → ∫⁻ x : E, ENNReal.ofReal (exp (a * ⟪K.adjoint w, x⟫)) ∂stdGaussian E ≤
      ENNReal.ofReal (exp (4 * c)) := fun a ha => by
    rw [exp_innerK, ha]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [h.c0]))
  calc _ ≤ ∫⁻ x : E, (ENNReal.ofReal (exp (1 * ⟪K.adjoint w, x⟫)) + ENNReal.ofReal (exp (-1 * ⟪K.adjoint w, x⟫)))
        ∂stdGaussian E := by
        refine lintegral_mono fun x => ?_
        rw [one_mul, neg_one_mul, ← e]; exact abs_split _
    _ ≤ ENNReal.ofReal (exp (4 * c)) + ENNReal.ofReal (exp (4 * c)) := by
        rw [lintegral_add_left (by fun_prop)]
        exact add_le_add (one 1 (by norm_num)) (one (-1) (by norm_num))
    _ = _ := by rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]; congr 1; ring

theorem exp_abs_sqK {K : E →L[ℝ] E} {c d : ℝ} (h : Nrm K c) (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E)
    (h4 : 4 * c ≤ d) :
    ∫⁻ x : E, ENNReal.ofReal (exp |Yn d (K x)|) ∂stdGaussian E ≤ ENNReal.ofReal (2 * exp (4 * c)) := by
  calc _ ≤ ∫⁻ x : E, (ENNReal.ofReal (exp (1 / d * (‖K x‖ ^ 2 - d ^ 2))) +
        ENNReal.ofReal (exp (-(1 / d) * (‖K x‖ ^ 2 - d ^ 2)))) ∂stdGaussian E := by
        refine lintegral_mono fun x => ?_
        rw [show 1 / d * (‖K x‖ ^ 2 - d ^ 2) = Yn d (K x) by unfold Yn; ring,
          show -(1 / d) * (‖K x‖ ^ 2 - d ^ 2) = -Yn d (K x) by unfold Yn; ring]
        exact abs_split _
    _ ≤ ENNReal.ofReal (exp (4 * c)) + ENNReal.ofReal (exp (4 * c)) := by
        rw [lintegral_add_left (by fun_prop)]
        exact add_le_add (exp_sqK h hd hD h4 (abs_of_pos (by positivity)))
          (exp_sqK h hd hD h4 (by rw [abs_neg]; exact abs_of_pos (by positivity)))
    _ = _ := by rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]; congr 1; ring

/-- The bound on the exponential moments of the noise components. -/
noncomputable def BK (c : ℝ) : ℝ := 6 * exp (4 * c)

theorem BK_pos (c : ℝ) : 0 < BK c := by unfold BK; positivity

theorem lintegral_J3K {K : E →L[ℝ] E} {c d : ℝ} (h : Nrm K c) (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E)
    (h4 : 4 * c ≤ d) {u n : E} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) :
    ∫⁻ ζ, ENNReal.ofReal (J3 d u n (K ζ)) ∂stdGaussian E ≤ ENNReal.ofReal (BK c) := by
  have hy := measurable_Yn (E := E) d
  have s : ∀ ζ : E, ENNReal.ofReal (J3 d u n (K ζ)) = ENNReal.ofReal (exp |⟪u, K ζ⟫|) +
      ENNReal.ofReal (exp |⟪n, K ζ⟫|) + ENNReal.ofReal (exp |Yn d (K ζ)|) := by
    intro ζ
    rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_add (by positivity)
      (exp_pos _).le, J3]
  simp only [s]
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop)]
  refine (add_le_add (add_le_add (exp_abs_innerK h hu) (exp_abs_innerK h hn)) (exp_abs_sqK h hd hD h4)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity), BK]
  congr 1; ring

end RTS.CoordNoise
