import RTS.Accuracy.ExplicitBias.LocalPathError
import RTS.Bias.AveragedStep.GaussianSecondDifferences
import RTS.Directional.GaussianNoise.GaussianIntegrationByParts
import RTS.Accuracy.Contraction.ContractionAutocorrelation
import RTS.Accuracy.Contraction.TwoHalvesContraction

/-!
# Gaussian means of a smooth test function (paper: `thm:explicit-bias`)

`gauss_sum` is the law of `A ξ + B u` for two independent normal vectors. The section `smooth` studies `x ↦ E φ(K u + x)` for a normal
vector `u` and an invertible `K`. Its derivatives are Gaussian means in which one derivative of `φ` is left (`ibp_one`, `ibp_two`), so the
second derivative is Lipschitz with a constant that contains only the gradient of `φ` (`sec_lip`). `tay_one` and `tay_two` are the
expansions of first and second order that follow.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.NearGauss

open RateCut (hs hs_nonneg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section moments

/-- **Two independent normal vectors.** -/
theorem gauss_sum {A B : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (sB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (h : ∀ x, ‖A x‖ ^ 2 + ‖B x‖ ^ 2 = ‖x‖ ^ 2) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p : E × E => A p.1 + B p.2) = stdGaussian E := by
  have m : Measurable fun p : E × E => A p.1 + B p.2 := by fun_prop
  have pm : IsProbabilityMeasure (((stdGaussian E).prod (stdGaussian E)).map fun p : E × E => A p.1 + B p.2) :=
    (isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have c : ∀ C : E →L[ℝ] E, (∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) →
      ∫ x : E, Complex.exp ((⟪C x, t⟫ : ℝ) * Complex.I) ∂stdGaussian E = Complex.exp (-(‖C t‖ : ℂ) ^ 2 / 2) := fun C sC => by
    have k := charFun_stdGaussian (E := E) (C t)
    rw [charFun_apply] at k
    simp only [sC]; rw [k]
  rw [charFun_apply, integral_map m.aemeasurable (by fun_prop), charFun_stdGaussian]
  have e : ∀ p : E × E, Complex.exp ((⟪A p.1 + B p.2, t⟫ : ℝ) * Complex.I) =
      Complex.exp ((⟪A p.1, t⟫ : ℝ) * Complex.I) * Complex.exp ((⟪B p.2, t⟫ : ℝ) * Complex.I) := fun p => by
    rw [inner_add_left, ← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_prod_mul (fun x : E => Complex.exp ((⟪A x, t⟫ : ℝ) * Complex.I)) (fun x : E => Complex.exp ((⟪B x, t⟫ : ℝ) * Complex.I)),
    c A sA, c B sB, ← Complex.exp_add]
  congr 1
  have k : (‖t‖ : ℂ) ^ 2 = (‖A t‖ : ℂ) ^ 2 + (‖B t‖ : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, ← h t]; push_cast; ring
  rw [k]; ring

theorem int_inner (a : E) (k : ℕ) : Integrable (fun u : E => ⟪u, a⟫ ^ k) (stdGaussian E) :=
  AvgGauss.integrable_poly (by fun_prop) (B := ‖a‖ ^ k) (k := k) fun u => by
    rw [abs_pow, ← mul_pow]
    gcongr
    have := abs_real_inner_le_norm u a
    nlinarith [norm_nonneg u, norm_nonneg a]

/-- The mixed fourth moment. -/
theorem mixed (a b : E) : Integrable (fun u : E => ⟪u, a⟫ ^ 2 * ⟪u, b⟫ ^ 2) (stdGaussian E) ∧
    ∫ u, ⟪u, a⟫ ^ 2 * ⟪u, b⟫ ^ 2 ∂stdGaussian E = ‖a‖ ^ 2 * ‖b‖ ^ 2 + 2 * ⟪a, b⟫ ^ 2 := by
  have e : ∀ u : E, ⟪u, a⟫ ^ 2 * ⟪u, b⟫ ^ 2 = 1 / 12 * ((⟪u, a + b⟫ ^ 4 + ⟪u, a - b⟫ ^ 4) - (2 * ⟪u, a⟫ ^ 4 + 2 * ⟪u, b⟫ ^ 4)) := fun u => by
    rw [inner_add_right, inner_sub_right]; ring
  have i1 : Integrable (fun u : E => ⟪u, a + b⟫ ^ 4 + ⟪u, a - b⟫ ^ 4) (stdGaussian E) := (int_inner (a + b) 4).add (int_inner (a - b) 4)
  have i2 : Integrable (fun u : E => 2 * ⟪u, a⟫ ^ 4 + 2 * ⟪u, b⟫ ^ 4) (stdGaussian E) :=
    ((int_inner a 4).const_mul 2).add ((int_inner b 4).const_mul 2)
  simp only [e]
  refine ⟨(i1.sub i2).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub i1 i2, integral_add (int_inner _ 4) (int_inner _ 4),
    integral_add ((int_inner a 4).const_mul 2) ((int_inner b 4).const_mul 2), integral_const_mul, integral_const_mul,
    SphereMoments.gauss_fourth, SphereMoments.gauss_fourth, SphereMoments.gauss_fourth, SphereMoments.gauss_fourth]
  have h1 : ‖a + b‖ ^ 4 = (‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2) ^ 2 := by rw [← norm_add_sq_real]; ring
  have h2 : ‖a - b‖ ^ 4 = (‖a‖ ^ 2 - 2 * ⟪a, b⟫ + ‖b‖ ^ 2) ^ 2 := by rw [← norm_sub_sq_real]; ring
  rw [h1, h2]; ring

/-- The second Hermite polynomial of a pair of directions. -/
theorem pair_sq (a b : E) : MemLp (fun u : E => ⟪u, a⟫ * ⟪u, b⟫ - ⟪a, b⟫) 2 (stdGaussian E) ∧
    ∫ u, (⟪u, a⟫ * ⟪u, b⟫ - ⟪a, b⟫) ^ 2 ∂stdGaussian E ≤ 2 * (‖a‖ * ‖b‖) ^ 2 := by
  obtain ⟨i1, e1⟩ := mixed a b
  have i2 : Integrable (fun u : E => ⟪u, a⟫ * ⟪u, b⟫) (stdGaussian E) :=
    AvgGauss.integrable_poly (by fun_prop) (B := ‖a‖ * ‖b‖) (k := 2) fun u => by
      rw [abs_mul]
      have h1 := abs_real_inner_le_norm u a
      have h2 := abs_real_inner_le_norm u b
      calc _ ≤ (‖u‖ * ‖a‖) * (‖u‖ * ‖b‖) := by gcongr
        _ = ‖a‖ * ‖b‖ * ‖u‖ ^ 2 := by ring
        _ ≤ _ := by gcongr; linarith
  have e : ∀ u : E, (⟪u, a⟫ * ⟪u, b⟫ - ⟪a, b⟫) ^ 2 = (⟪u, a⟫ ^ 2 * ⟪u, b⟫ ^ 2 - 2 * ⟪a, b⟫ * (⟪u, a⟫ * ⟪u, b⟫)) + ⟪a, b⟫ ^ 2 := fun u => by ring
  have i4 : Integrable (fun u : E => ⟪u, a⟫ ^ 2 * ⟪u, b⟫ ^ 2 - 2 * ⟪a, b⟫ * (⟪u, a⟫ * ⟪u, b⟫)) (stdGaussian E) :=
    i1.sub (i2.const_mul (2 * ⟪a, b⟫))
  have i3 : Integrable (fun u : E => (⟪u, a⟫ ^ 2 * ⟪u, b⟫ ^ 2 - 2 * ⟪a, b⟫ * (⟪u, a⟫ * ⟪u, b⟫)) + ⟪a, b⟫ ^ 2) (stdGaussian E) :=
    i4.add (integrable_const (⟪a, b⟫ ^ 2))
  refine ⟨(memLp_two_iff_integrable_sq (by fun_prop)).mpr (i3.congr (.of_forall fun u => (e u).symm)), ?_⟩
  simp only [e]
  rw [integral_add i4 (integrable_const _), integral_sub i1 (i2.const_mul _), integral_const_mul, e1, AvgGauss.mean_pair,
    integral_const, probReal_univ, one_smul]
  have c := abs_real_inner_le_norm a b
  have : ⟪a, b⟫ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by rw [← sq_abs]; gcongr
  nlinarith

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_sum {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (u : E) :
    ‖A u‖ ^ 2 = ∑ i, ⟪u, A (stdOrthonormalBasis ℝ E i)⟫ ^ 2 := by
  rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right (A u)]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, real_inner_comm, sA]

/-- **Moments of a linear image of a normal vector.** -/
theorem lin_moments {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) :
    Integrable (fun u : E => ‖A u‖ ^ 2) (stdGaussian E) ∧ ∫ u, ‖A u‖ ^ 2 ∂stdGaussian E = hs A ∧
      Integrable (fun u : E => ‖A u‖ ^ 4) (stdGaussian E) ∧ ∫ u, ‖A u‖ ^ 4 ∂stdGaussian E ≤ 3 * hs A ^ 2 := by
  have e4 : ∀ u : E, ‖A u‖ ^ 4 = ∑ i, ∑ j, ⟪u, A (stdOrthonormalBasis ℝ E i)⟫ ^ 2 * ⟪u, A (stdOrthonormalBasis ℝ E j)⟫ ^ 2 := fun u => by
    calc _ = (‖A u‖ ^ 2) ^ 2 := by ring
      _ = _ := by rw [norm_sum sA, sq, sum_mul_sum]
  simp only [e4, norm_sum sA]
  refine ⟨integrable_finsetSum _ fun i _ => int_inner _ 2, ?_, integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (mixed _ _).1, ?_⟩
  · rw [integral_finsetSum _ fun i _ => int_inner _ 2]
    simp only [SphereMoments.gauss_sq]; rfl
  · rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (mixed _ _).1]
    simp only [integral_finsetSum _ fun j _ => (mixed (A (stdOrthonormalBasis ℝ E _)) (A (stdOrthonormalBasis ℝ E j))).1, (mixed _ _).2]
    rw [hs, sq, sum_mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have c := abs_real_inner_le_norm (A (stdOrthonormalBasis ℝ E i)) (A (stdOrthonormalBasis ℝ E j))
    have : ⟪A (stdOrthonormalBasis ℝ E i), A (stdOrthonormalBasis ℝ E j)⟫ ^ 2 ≤
        (‖A (stdOrthonormalBasis ℝ E i)‖ * ‖A (stdOrthonormalBasis ℝ E j)‖) ^ 2 := by rw [← sq_abs]; gcongr
    nlinarith

/-- The first and third moments. -/
theorem lin_moments' {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) :
    Integrable (fun u : E => ‖A u‖) (stdGaussian E) ∧ ∫ u, ‖A u‖ ∂stdGaussian E ≤ √(hs A) ∧
      Integrable (fun u : E => ‖A u‖ ^ 3) (stdGaussian E) ∧ ∫ u, ‖A u‖ ^ 3 ∂stdGaussian E ≤ √3 * √(hs A) ^ 3 := by
  obtain ⟨i2, e2, i4, e4⟩ := lin_moments sA
  have m1 : MemLp (fun u : E => ‖A u‖) 2 (stdGaussian E) := (memLp_two_iff_integrable_sq (by fun_prop)).mpr i2
  have m2 : MemLp (fun u : E => ‖A u‖ ^ 2) 2 (stdGaussian E) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (i4.congr (.of_forall fun u => by ring))
  have a1 := RateEss.sq_int m1
  have a2 := RateEss.cs2 m1 m2
  have e42 : ∫ u : E, (‖A u‖ ^ 2) ^ 2 ∂stdGaussian E = ∫ u : E, ‖A u‖ ^ 4 ∂stdGaussian E := integral_congr_ae (.of_forall fun u => by ring)
  have e3 : ∀ u : E, ‖A u‖ * ‖A u‖ ^ 2 = ‖A u‖ ^ 3 := fun u => by ring
  simp only [e3] at a2
  rw [e42, e2] at a2
  rw [e2] at a1
  have h0 := hs_nonneg A
  refine ⟨m1.integrable (by norm_num), le_sqrt_of_sq_le a1, (m2.integrable_mul m1).congr (.of_forall fun u => by simp only [Pi.mul_apply]; ring), ?_⟩
  have : √3 * √(hs A) ^ 3 = √(3 * hs A ^ 3) := by
    rw [sqrt_mul (by norm_num)]
    congr 1
    rw [show hs A ^ 3 = hs A * hs A ^ 2 by ring, sqrt_mul h0, sqrt_sq h0]
    calc √(hs A) ^ 3 = √(hs A) * √(hs A) ^ 2 := by ring
      _ = _ := by rw [sq_sqrt h0]
  rw [this]
  refine le_sqrt_of_sq_le (a2.trans ?_)
  calc _ ≤ hs A * (3 * hs A ^ 2) := by gcongr
    _ = _ := by ring

end moments

section smooth

variable {φ : E → ℝ} {K : E →L[ℝ] E} {Λ₀ Λ₁ : ℝ}

/-- The qualitative conditions on the test function. The two constants do not appear in any bound. -/
structure Tst (φ : E → ℝ) (Λ₀ Λ₁ : ℝ) : Prop where
  c2 : ContDiff ℝ 2 φ
  d1 : ∀ x, ‖fderiv ℝ φ x‖ ≤ Λ₀
  d2 : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ Λ₁

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Tst.fd (T : Tst φ Λ₀ Λ₁) (x : E) : HasFDerivAt φ (fderiv ℝ φ x) x := (T.c2.differentiable (by norm_num) x).hasFDerivAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Tst.c1 (T : Tst φ Λ₀ Λ₁) : ContDiff ℝ 1 (fderiv ℝ φ) := T.c2.fderiv_right (by norm_num)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Tst.fd2 (T : Tst φ Λ₀ Λ₁) (x : E) : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
  (T.c1.differentiable (by norm_num) x).hasFDerivAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Tst.cc (T : Tst φ Λ₀ Λ₁) : Continuous (fderiv ℝ (fderiv ℝ φ)) := T.c1.continuous_fderiv (by norm_num)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Tst.fde (T : Tst φ Λ₀ Λ₁) (e x : E) : HasFDerivAt (fun x => fderiv ℝ φ x e) ((fderiv ℝ (fderiv ℝ φ) x).flip e) x := by
  have := (T.fd2 x).clm_apply (hasFDerivAt_const e x)
  simpa using this

/-- Differentiation under the Gaussian mean along a line. -/
theorem diff_under {Ψ : E → ℝ} {Ψ' : E → E →L[ℝ] ℝ} (h : ∀ y, HasFDerivAt Ψ (Ψ' y) y) (cΨ : Continuous Ψ') {C : ℝ} (hC : ∀ y, ‖Ψ' y‖ ≤ C)
    {w : E → ℝ} (cw : Continuous w) {B : ℝ} {k : ℕ} (hw : ∀ u, |w u| ≤ B * (1 + ‖u‖) ^ k) (x s : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ u, Ψ (K u + (x + t • s)) * w u ∂stdGaussian E) (∫ u, Ψ' (K u + (x + t • s)) s * w u ∂stdGaussian E) t := by
  have cφ : Continuous Ψ := continuous_iff_continuousAt.mpr fun y => (h y).continuousAt
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have B0 : 0 ≤ B := by have := (abs_nonneg _).trans (hw 0); simpa using this
  have lip : ∀ y, |Ψ y| ≤ |Ψ 0| + C * ‖y‖ := fun y => by
    have a := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := Ψ) (f' := Ψ') (C := C) (s := Set.univ)
      (fun z _ => (h z).hasFDerivWithinAt) (fun z _ => hC z) convex_univ (Set.mem_univ 0) (Set.mem_univ y)
    rw [sub_zero, Real.norm_eq_abs] at a
    have := abs_sub_abs_le_abs_sub (Ψ y) (Ψ 0)
    linarith
  have i0 : ∀ y : E, Integrable (fun u => Ψ (K u + y) * w u) (stdGaussian E) := fun y =>
    AvgGauss.integrable_poly (by fun_prop) (B := (|Ψ 0| + C * (‖K‖ + ‖y‖)) * B) (k := k + 1) fun u => by
      rw [abs_mul]
      have a1 : |Ψ (K u + y)| ≤ (|Ψ 0| + C * (‖K‖ + ‖y‖)) * (1 + ‖u‖) := by
        refine (lip _).trans ?_
        have b : ‖K u + y‖ ≤ ‖K‖ * ‖u‖ + ‖y‖ := (norm_add_le _ _).trans (by gcongr; exact K.le_opNorm u)
        have b2 := mul_le_mul_of_nonneg_left b C0
        have b3 := mul_nonneg (abs_nonneg (Ψ 0)) (norm_nonneg u)
        have b4 := mul_nonneg C0 (norm_nonneg K)
        have b5 := mul_nonneg C0 (mul_nonneg (norm_nonneg y) (norm_nonneg u))
        nlinarith
      calc _ ≤ (|Ψ 0| + C * (‖K‖ + ‖y‖)) * (1 + ‖u‖) * (B * (1 + ‖u‖) ^ k) := mul_le_mul a1 (hw u) (abs_nonneg _) (by positivity)
        _ = _ := by ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussian E) (F := fun t u => Ψ (K u + (x + t • s)) * w u)
    (F' := fun t u => Ψ' (K u + (x + t • s)) s * w u) (bound := fun u => C * ‖s‖ * (B * (1 + ‖u‖) ^ k)) (s := Set.univ) Filter.univ_mem
    (.of_forall fun t => (by fun_prop : Continuous fun u => Ψ (K u + (x + t • s)) * w u).aestronglyMeasurable) (i0 _)
    (by fun_prop : Continuous fun u => Ψ' (K u + (x + t • s)) s * w u).aestronglyMeasurable (.of_forall fun u t _ => ?_) ?_
    (.of_forall fun u t _ => ?_)).2
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (((Ψ' _).le_opNorm s).trans (by gcongr; exact hC _))) (hw u) (abs_nonneg _) (by positivity)
  · have := (AvgGauss.integrable_weight (E := E) k 0).const_mul (C * ‖s‖ * B)
    refine this.congr (.of_forall fun u => ?_)
    simp only [zero_mul, exp_zero, mul_one]; ring
  · have l : HasDerivAt (fun t : ℝ => K u + (x + t • s)) s t := by
      simpa using (((hasDerivAt_id t).smul_const s).const_add x).const_add (K u)
    exact ((h _).comp_hasDerivAt t l).mul_const (w u)

/-- The mean, the first and the second derivative. -/
noncomputable def m0 (φ : E → ℝ) (K : E →L[ℝ] E) (x : E) : ℝ := ∫ u, φ (K u + x) ∂stdGaussian E
noncomputable def m1 (φ : E → ℝ) (K : E →L[ℝ] E) (x e : E) : ℝ := ∫ u, fderiv ℝ φ (K u + x) e ∂stdGaussian E
noncomputable def m2 (φ : E → ℝ) (K : E →L[ℝ] E) (x a e : E) : ℝ := ∫ u, fderiv ℝ (fderiv ℝ φ) (K u + x) a e ∂stdGaussian E

theorem der0 (T : Tst φ Λ₀ Λ₁) (x a : E) (t : ℝ) : HasDerivAt (fun t : ℝ => m0 φ K (x + t • a)) (m1 φ K (x + t • a) a) t := by
  have := diff_under (K := K) T.fd T.c1.continuous T.d1 (w := fun _ => 1) continuous_const (B := 1) (k := 0) (fun u => by simp) x a t
  simpa only [mul_one, m0, m1] using this

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem flip_bd (T : Tst φ Λ₀ Λ₁) (e y : E) : ‖(fderiv ℝ (fderiv ℝ φ) y).flip e‖ ≤ Λ₁ * ‖e‖ :=
  ((fderiv ℝ (fderiv ℝ φ) y).flip.le_opNorm e).trans (by
    rw [ContinuousLinearMap.opNorm_flip]; exact mul_le_mul_of_nonneg_right (T.d2 y) (norm_nonneg _))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem flip_ct (T : Tst φ Λ₀ Λ₁) (e : E) : Continuous fun y => (fderiv ℝ (fderiv ℝ φ) y).flip e := by
  have := T.cc
  have c : Continuous fun y => (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ) (fderiv ℝ (fderiv ℝ φ) y) e := by fun_prop
  exact c

theorem der1 (T : Tst φ Λ₀ Λ₁) (x a e : E) (t : ℝ) : HasDerivAt (fun t : ℝ => m1 φ K (x + t • a) e) (m2 φ K (x + t • a) a e) t := by
  have := diff_under (K := K) (T.fde e) (flip_ct T e) (flip_bd T e) (w := fun _ => 1) continuous_const (B := 1) (k := 0)
    (fun u => by simp) x a t
  simpa only [mul_one, m1, m2, ContinuousLinearMap.flip_apply] using this

theorem int_d1 (T : Tst φ Λ₀ Λ₁) (x e : E) {w : E → ℝ} (cw : Continuous w) {B : ℝ} {k : ℕ} (hw : ∀ u, |w u| ≤ B * (1 + ‖u‖) ^ k) :
    Integrable (fun u => fderiv ℝ φ (K u + x) e * w u) (stdGaussian E) := by
  have c := T.c1.continuous
  refine AvgGauss.integrable_poly (by fun_prop) (B := Λ₀ * ‖e‖ * B) (k := k) fun u => ?_
  have L0 : 0 ≤ Λ₀ := (norm_nonneg _).trans (T.d1 0)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (((fderiv ℝ φ _).le_opNorm e).trans (by gcongr; exact T.d1 _))) (hw u) (abs_nonneg _) (by positivity)

theorem int_d2 (T : Tst φ Λ₀ Λ₁) (x a e : E) {w : E → ℝ} (cw : Continuous w) {B : ℝ} {k : ℕ} (hw : ∀ u, |w u| ≤ B * (1 + ‖u‖) ^ k) :
    Integrable (fun u => fderiv ℝ (fderiv ℝ φ) (K u + x) a e * w u) (stdGaussian E) := by
  have c := T.cc
  refine AvgGauss.integrable_poly (by fun_prop) (B := Λ₁ * ‖a‖ * ‖e‖ * B) (k := k) fun u => ?_
  have L0 : 0 ≤ Λ₁ := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (T.d2 0)
  rw [abs_mul, mul_assoc _ B]
  refine mul_le_mul ((Real.norm_eq_abs _).symm.trans_le ?_) (hw u) (abs_nonneg _) (by positivity)
  exact ((fderiv ℝ (fderiv ℝ φ) _).le_opNorm₂ a e).trans (by gcongr; exact T.d2 _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_poly (a u : E) : |⟪u, a⟫| ≤ ‖a‖ * (1 + ‖u‖) ^ 1 := by
  have := abs_real_inner_le_norm u a
  nlinarith [norm_nonneg u, norm_nonneg a]

/-- **Integration by parts for the second derivative** in the direction `K k`. -/
theorem ibp_one (T : Tst φ Λ₀ Λ₁) (x k e : E) : m2 φ K x (K k) e = ∫ u, fderiv ℝ φ (K u + x) e * ⟪u, k⟫ ∂stdGaussian E := by
  have d : ∀ u, HasFDerivAt (fun u => fderiv ℝ φ (K u + x) e) (((fderiv ℝ (fderiv ℝ φ) (K u + x)).flip e).comp K) u := fun u =>
    HasFDerivAt.comp (g := fun y => fderiv ℝ φ y e) (f := fun u => K u + x) u (T.fde e (K u + x)) (K.hasFDerivAt.add_const x)
  have fe : ∀ u, fderiv ℝ (fun u => fderiv ℝ φ (K u + x) e) u k = fderiv ℝ (fderiv ℝ φ) (K u + x) (K k) e := fun u => by rw [(d u).fderiv]; rfl
  have one := fun u : E => (by simp : |(1 : ℝ)| ≤ 1 * (1 + ‖u‖) ^ 0)
  have i0 := int_d1 (K := K) T x e (w := fun _ => 1) continuous_const one
  have i1 := int_d1 (K := K) T x e (w := fun u => ⟪u, k⟫) (by fun_prop) (inner_poly k)
  have i2 := int_d2 (K := K) T x (K k) e (w := fun _ => 1) continuous_const one
  simp only [mul_one] at i0 i2
  have := GaussIBP.gauss_ibp (f := fun u => fderiv ℝ φ (K u + x) e) (fun u => (d u).differentiableAt) k i0
    (i1.congr (.of_forall fun u => mul_comm _ _)) (by simp only [fe]; exact i2)
  simp only [fe] at this
  rw [m2, ← this]
  exact integral_congr_ae (.of_forall fun u => mul_comm _ _)

/-- Integration by parts with a weight that is linear in the normal vector. -/
theorem ibp_two (T : Tst φ Λ₀ Λ₁) (x k k' e : E) : ∫ u, fderiv ℝ (fderiv ℝ φ) (K u + x) (K k') e * ⟪u, k⟫ ∂stdGaussian E =
    ∫ u, fderiv ℝ φ (K u + x) e * (⟪u, k⟫ * ⟪u, k'⟫ - ⟪k, k'⟫) ∂stdGaussian E := by
  have d : ∀ u, HasFDerivAt (fun u => fderiv ℝ φ (K u + x) e * ⟪u, k⟫) (fderiv ℝ φ (K u + x) e • (innerSL ℝ k) +
      ⟪u, k⟫ • ((fderiv ℝ (fderiv ℝ φ) (K u + x)).flip e).comp K) u := fun u => by
    have a : HasFDerivAt (fun u : E => ⟪u, k⟫) (innerSL ℝ k) u := by
      refine (innerSL ℝ k).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun u => ?_)
      exact real_inner_comm k u
    have b := HasFDerivAt.comp (g := fun y => fderiv ℝ φ y e) (f := fun u => K u + x) u (T.fde e (K u + x)) (K.hasFDerivAt.add_const x)
    exact HasFDerivAt.fun_mul b a
  have fe : ∀ u, fderiv ℝ (fun u => fderiv ℝ φ (K u + x) e * ⟪u, k⟫) u k' =
      fderiv ℝ φ (K u + x) e * ⟪k, k'⟫ + fderiv ℝ (fderiv ℝ φ) (K u + x) (K k') e * ⟪u, k⟫ := fun u => by
    rw [(d u).fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  have one := fun u : E => (by simp : |⟪k, k'⟫| ≤ |⟪k, k'⟫| * (1 + ‖u‖) ^ 0)
  have i0 := int_d1 (K := K) T x e (w := fun u => ⟪u, k⟫) (by fun_prop) (inner_poly k)
  have two : ∀ u : E, |⟪u, k⟫ * ⟪u, k'⟫| ≤ ‖k‖ * ‖k'‖ * (1 + ‖u‖) ^ 2 := fun u => by
    rw [abs_mul]
    calc _ ≤ (‖k‖ * (1 + ‖u‖) ^ 1) * (‖k'‖ * (1 + ‖u‖) ^ 1) := mul_le_mul (inner_poly k u) (inner_poly k' u) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have i1 := int_d1 (K := K) T x e (w := fun u => ⟪u, k⟫ * ⟪u, k'⟫) (by fun_prop) two
  have i2 := int_d2 (K := K) T x (K k') e (w := fun u => ⟪u, k⟫) (by fun_prop) (inner_poly k)
  have i3 := int_d1 (K := K) T x e (w := fun _ => ⟪k, k'⟫) continuous_const one
  have g := GaussIBP.gauss_ibp (f := fun u => fderiv ℝ φ (K u + x) e * ⟪u, k⟫) (fun u => (d u).differentiableAt) k' i0
    (i1.congr (.of_forall fun u => by ring)) (by simp only [fe]; exact i3.add i2)
  simp only [fe] at g
  rw [integral_add i3 i2] at g
  have e1 : ∫ u, fderiv ℝ φ (K u + x) e * (⟪u, k⟫ * ⟪u, k'⟫ - ⟪k, k'⟫) ∂stdGaussian E =
      ∫ u, fderiv ℝ φ (K u + x) e * (⟪u, k⟫ * ⟪u, k'⟫) ∂stdGaussian E - ∫ u, fderiv ℝ φ (K u + x) e * ⟪k, k'⟫ ∂stdGaussian E := by
    rw [← integral_sub i1 i3]; exact integral_congr_ae (.of_forall fun u => by ring)
  have e2 : ∫ u, ⟪u, k'⟫ * (fderiv ℝ φ (K u + x) e * ⟪u, k⟫) ∂stdGaussian E = ∫ u, fderiv ℝ φ (K u + x) e * (⟪u, k⟫ * ⟪u, k'⟫) ∂stdGaussian E :=
    integral_congr_ae (.of_forall fun u => by ring)
  rw [e1, ← e2, g]; ring

/-- A mean of the gradient against a square integrable weight. -/
theorem grad_cs (T : Tst φ Λ₀ Λ₁) (x e : E) {w : E → ℝ} (hw : MemLp w 2 (stdGaussian E)) {G N : ℝ} (G0 : 0 ≤ G) (N0 : 0 ≤ N)
    (hG : ∫ u, ‖fderiv ℝ φ (K u + x)‖ ^ 2 ∂stdGaussian E ≤ G ^ 2) (hN : ∫ u, w u ^ 2 ∂stdGaussian E ≤ N ^ 2) :
    |∫ u, fderiv ℝ φ (K u + x) e * w u ∂stdGaussian E| ≤ ‖e‖ * G * N := by
  have c := T.c1.continuous
  have m : MemLp (fun u => fderiv ℝ φ (K u + x) e) 2 (stdGaussian E) :=
    MemLp.of_bound (by fun_prop : Continuous fun u => fderiv ℝ φ (K u + x) e).aestronglyMeasurable (Λ₀ * ‖e‖) (.of_forall fun u =>
      ((fderiv ℝ φ _).le_opNorm e).trans (mul_le_mul_of_nonneg_right (T.d1 _) (norm_nonneg _)))
  have mn : MemLp (fun u => ‖fderiv ℝ φ (K u + x)‖) 2 (stdGaussian E) :=
    MemLp.of_bound (by fun_prop : Continuous fun u => ‖fderiv ℝ φ (K u + x)‖).aestronglyMeasurable Λ₀ (.of_forall fun u => by
      rw [norm_norm]; exact T.d1 _)
  have h1 : ∫ u, (fderiv ℝ φ (K u + x) e) ^ 2 ∂stdGaussian E ≤ ‖e‖ ^ 2 * G ^ 2 := by
    calc _ ≤ ∫ u, ‖e‖ ^ 2 * ‖fderiv ℝ φ (K u + x)‖ ^ 2 ∂stdGaussian E := by
          refine integral_mono m.integrable_sq (mn.integrable_sq.const_mul _) fun u => ?_
          have := (fderiv ℝ φ (K u + x)).le_opNorm e
          rw [Real.norm_eq_abs] at this
          change (fderiv ℝ φ (K u + x) e) ^ 2 ≤ ‖e‖ ^ 2 * ‖fderiv ℝ φ (K u + x)‖ ^ 2
          rw [← sq_abs, ← mul_pow, mul_comm ‖e‖]; gcongr
      _ ≤ _ := by rw [integral_const_mul]; gcongr
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ _ := RateEss.cs2 m hw
    _ ≤ (‖e‖ ^ 2 * G ^ 2) * N ^ 2 := mul_le_mul h1 hN (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The second derivative is Lipschitz.** `a = K k` is one of its directions and `a' = K k'` the change of the point. -/
theorem sec_lip (T : Tst φ Λ₀ Λ₁) {k k' : E} (e : E) {G : ℝ} (G0 : 0 ≤ G)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ∫ u, ‖fderiv ℝ φ (K u + t • K k')‖ ^ 2 ∂stdGaussian E ≤ G ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) 1, |m2 φ K (t • K k') (K k) e - m2 φ K 0 (K k) e| ≤ √2 * ‖e‖ * ‖k‖ * ‖k'‖ * G * t := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => m2 φ K (0 + t • K k') (K k) e)
      (∫ u, fderiv ℝ φ (K u + (0 + t • K k')) e * (⟪u, k⟫ * ⟪u, k'⟫ - ⟪k, k'⟫) ∂stdGaussian E) t := fun t => by
    simp only [ibp_one T]
    have h := diff_under (K := K) (T.fde e) (flip_ct T e) (flip_bd T e) (w := fun u => ⟪u, k⟫) (by fun_prop) (inner_poly k) 0 (K k') t
    rw [← ibp_two T]
    exact h
  have b : ∀ t ∈ Icc (0 : ℝ) 1, ‖∫ u, fderiv ℝ φ (K u + (0 + t • K k')) e * (⟪u, k⟫ * ⟪u, k'⟫ - ⟪k, k'⟫) ∂stdGaussian E‖ ≤
      √2 * ‖e‖ * ‖k‖ * ‖k'‖ * G * t ^ 0 := fun t ht => by
    obtain ⟨p1, p2⟩ := pair_sq k k'
    rw [Real.norm_eq_abs, zero_add, pow_zero, mul_one]
    refine (grad_cs (K := K) T (t • K k') e p1 G0 (N := √2 * (‖k‖ * ‖k'‖)) (by positivity) (hG t ht) (p2.trans (le_of_eq ?_))).trans (le_of_eq (by ring))
    rw [mul_pow (√2), sq_sqrt (by norm_num)]
  have g := NearPath.grow (E := ℝ) (τ := 1) (f := fun t : ℝ => m2 φ K (0 + t • K k') (K k) e - m2 φ K 0 (K k) e) 0
    (fun t => (d t).sub_const _) (by simp) b
  intro t ht
  have := g t ht
  rw [Real.norm_eq_abs, zero_add] at this
  exact this.trans (le_of_eq (by norm_num))

/-- **Expansion of the first derivative.** -/
theorem tay_one (T : Tst φ Λ₀ Λ₁) {k : E} (e : E) {G : ℝ} (G0 : 0 ≤ G)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ∫ u, ‖fderiv ℝ φ (K u + t • K k)‖ ^ 2 ∂stdGaussian E ≤ G ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) 1, |m1 φ K (t • K k) e - m1 φ K 0 e - t * m2 φ K 0 (K k) e| ≤ √2 * ‖e‖ * ‖k‖ ^ 2 * G * (t ^ 2 / 2) := by
  have g := NearPath.grow (E := ℝ) (τ := 1) (f := fun t : ℝ => m1 φ K (0 + t • K k) e - m1 φ K 0 e - t * m2 φ K 0 (K k) e)
    (f' := fun t => m2 φ K (0 + t • K k) (K k) e - m2 φ K 0 (K k) e) (C := √2 * ‖e‖ * ‖k‖ ^ 2 * G) 1
    (fun t => (((der1 T 0 (K k) e t).sub_const _).sub ((hasDerivAt_id t).mul_const _)).congr_deriv (by simp)) (by simp)
    fun t ht => by
      rw [Real.norm_eq_abs, zero_add]
      exact (sec_lip T e G0 hG t ht).trans (le_of_eq (by ring))
  intro t ht
  have := g t ht
  rw [Real.norm_eq_abs, zero_add] at this
  exact this.trans (le_of_eq (by norm_num))

/-- **Expansion of the mean to second order.** -/
theorem tay_two (T : Tst φ Λ₀ Λ₁) {k : E} {G : ℝ} (G0 : 0 ≤ G)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ∫ u, ‖fderiv ℝ φ (K u + t • K k)‖ ^ 2 ∂stdGaussian E ≤ G ^ 2) :
    |m0 φ K (K k) - m0 φ K 0 - m1 φ K 0 (K k) - 1 / 2 * m2 φ K 0 (K k) (K k)| ≤ √2 / 6 * ‖K k‖ * ‖k‖ ^ 2 * G := by
  have g := NearPath.grow (E := ℝ) (τ := 1)
    (f := fun t : ℝ => m0 φ K (0 + t • K k) - m0 φ K 0 - t * m1 φ K 0 (K k) - t ^ 2 / 2 * m2 φ K 0 (K k) (K k))
    (f' := fun t => m1 φ K (0 + t • K k) (K k) - m1 φ K 0 (K k) - t * m2 φ K 0 (K k) (K k)) (C := √2 * ‖K k‖ * ‖k‖ ^ 2 * G / 2) 2
    (fun t => ((((der0 T 0 (K k) t).sub_const _).sub ((hasDerivAt_id t).mul_const _)).sub
      (((hasDerivAt_pow 2 t).div_const 2).mul_const _)).congr_deriv (by simp)) (by simp)
    fun t ht => by
      rw [Real.norm_eq_abs, zero_add]
      exact (tay_one T (K k) G0 hG t ht).trans (le_of_eq (by ring))
  have := g 1 ⟨zero_le_one, le_rfl⟩
  simp only [zero_add, one_smul, one_mul, one_pow] at this
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_of_eq (by push_cast; ring))

end smooth

end RTS.NearGauss
