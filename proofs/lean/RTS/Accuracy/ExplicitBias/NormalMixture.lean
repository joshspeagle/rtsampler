import RTS.Accuracy.ExplicitBias.GaussianMeansSmooth

/-!
# A mixture of normal laws against one normal law (paper: `thm:explicit-bias`)

The noise step of the algorithm replaces a normal vector `u` by `K_b u + a_b` with a random batch `b`. For smooth test functions `Rem`
is what remains of the mean of `φ(K u + a)` for one batch after the terms of first and second order. `one_b` bounds it by terms of third
order when `K` is invertible, `one_c` is a crude bound without this condition, and `mix` sums over the batches. When `∑ p_b a_b = 0`, the difference between the mean of
`φ(K_b u + a_b)` and that of `φ(u)` consists of the part of second order, which contains only the mean
`N = ∑ p_b (a_b a_bᵀ - (1 - K_b²))`, and of remainders of third order in `|a_b|` and `R_b = (1 - K_b²)^{1/2}`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.NearMix

open NearGauss
open RateCut (hs hs_nonneg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integrability of functions of two normal vectors with polynomial growth. -/
theorem int_prod {f : E × E → ℝ} (cf : Continuous f) {C : ℝ} {j k : ℕ} (h : ∀ p : E × E, |f p| ≤ C * ((1 + ‖p.1‖) ^ j * (1 + ‖p.2‖) ^ k)) :
    Integrable f ((stdGaussian E).prod (stdGaussian E)) := by
  have a : ∀ k : ℕ, Integrable (fun u : E => (1 + ‖u‖) ^ k) (stdGaussian E) := fun k =>
    AvgGauss.integrable_poly (by fun_prop) (B := 1) (k := k) fun u => by rw [one_mul, abs_of_nonneg (by positivity)]
  exact (((a j).mul_prod (a k)).const_mul C).mono' cf.aestronglyMeasurable (.of_forall fun p => by rw [Real.norm_eq_abs]; exact h p)

/-- The damping `K` of one batch and the root `R` of `1 - K²`. -/
structure Rt (K R : E →L[ℝ] E) : Prop where
  sK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫
  sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫
  KR : ∀ x, ‖K x‖ ^ 2 + ‖R x‖ ^ 2 = ‖x‖ ^ 2

/-- The same with the inverse `T` of `K`, `|T| ≤ τ`. -/
structure Pc (K T R : E →L[ℝ] E) (τ : ℝ) : Prop extends Rt K R where
  KT : ∀ x, K (T x) = x
  T1 : ∀ x, ‖T x‖ ≤ τ * ‖x‖

variable {φ : E → ℝ} {K T R : E →L[ℝ] E} {Λ₀ Λ₁ τ : ℝ}

/-- The normal law as a mean over two normal vectors. -/
theorem law_int (P : Rt K R) {Ψ : E → ℝ} (cΨ : Continuous Ψ) {C : ℝ} {k : ℕ} (hΨ : ∀ y, |Ψ y| ≤ C * (1 + ‖y‖) ^ k) :
    Integrable (fun ξ => ∫ u, Ψ (K u + R ξ) ∂stdGaussian E) (stdGaussian E) ∧
      ∫ ξ, ∫ u, Ψ (K u + R ξ) ∂stdGaussian E ∂stdGaussian E = ∫ u, Ψ u ∂stdGaussian E := by
  have law := gauss_sum P.sR P.sK fun x => by rw [add_comm]; exact P.KR x
  have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (hΨ 0); simpa using this
  have i : Integrable (fun p : E × E => Ψ (K p.2 + R p.1)) ((stdGaussian E).prod (stdGaussian E)) := by
    refine int_prod (by fun_prop) (C := C * (1 + ‖K‖ + ‖R‖) ^ k) (j := k) (k := k) fun p => (hΨ _).trans ?_
    rw [mul_assoc, ← mul_pow, ← mul_pow]
    have b : ‖K p.2 + R p.1‖ ≤ ‖K‖ * ‖p.2‖ + ‖R‖ * ‖p.1‖ := (norm_add_le _ _).trans (add_le_add (K.le_opNorm _) (R.le_opNorm _))
    have h1 := norm_nonneg p.1
    have h2 := norm_nonneg p.2
    have h3 := norm_nonneg K
    have h4 := norm_nonneg R
    gcongr
    nlinarith [mul_nonneg h1 h2, mul_nonneg h3 h1, mul_nonneg h4 h2, mul_nonneg h3 (mul_nonneg h1 h2), mul_nonneg h4 (mul_nonneg h1 h2)]
  refine ⟨i.integral_prod_left, ?_⟩
  rw [← integral_prod _ i]
  nth_rewrite 3 [← law]
  rw [integral_map (by fun_prop) (by fun_prop)]
  exact integral_congr_ae (.of_forall fun p => by beta_reduce; rw [add_comm])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Tst.grow (T : Tst φ Λ₀ Λ₁) (y : E) : |φ y| ≤ (|φ 0| + Λ₀) * (1 + ‖y‖) ^ 1 := by
  have a := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := φ) (f' := fderiv ℝ φ) (C := Λ₀) (s := Set.univ)
    (fun z _ => (T.fd z).hasFDerivWithinAt) (fun z _ => T.d1 z) convex_univ (Set.mem_univ 0) (Set.mem_univ y)
  rw [sub_zero, Real.norm_eq_abs] at a
  have b := abs_sub_abs_le_abs_sub (φ y) (φ 0)
  have L0 : 0 ≤ Λ₀ := (norm_nonneg _).trans (T.d1 0)
  nlinarith [mul_nonneg (abs_nonneg (φ 0)) (norm_nonneg y)]

/-- An odd function has mean zero. -/
theorem odd_mean {f : E → ℝ} (h : ∀ ξ, f (-ξ) = -f ξ) : ∫ ξ, f ξ ∂stdGaussian E = 0 := by
  have := AvgGauss.integral_neg f
  simp only [h, integral_neg] at this
  linarith

/-- The mean of the second derivative over the random direction `R ξ`. -/
theorem trace_mean (P : Rt K R) (hφ : Tst φ Λ₀ Λ₁) : ∫ ξ, ∫ u, fderiv ℝ φ u (R ξ) * ⟪u, R ξ⟫ ∂stdGaussian E ∂stdGaussian E =
    ∫ u, fderiv ℝ φ u (R (R u)) ∂stdGaussian E := by
  have c := hφ.c1.continuous
  have L0 : 0 ≤ Λ₀ := (norm_nonneg _).trans (hφ.d1 0)
  have i : Integrable (Function.uncurry fun ξ u : E => fderiv ℝ φ u (R ξ) * ⟪u, R ξ⟫) ((stdGaussian E).prod (stdGaussian E)) := by
    refine int_prod (by simp only [Function.uncurry_def]; fun_prop) (C := Λ₀ * ‖R‖ ^ 2) (j := 2) (k := 1) fun p => ?_
    have a1 : |fderiv ℝ φ p.2 (R p.1)| ≤ Λ₀ * (‖R‖ * ‖p.1‖) :=
      (Real.norm_eq_abs _).symm.trans_le (((fderiv ℝ φ _).le_opNorm _).trans (mul_le_mul (hφ.d1 _) (R.le_opNorm _) (norm_nonneg _) L0))
    have a2 : |⟪p.2, R p.1⟫| ≤ ‖p.2‖ * (‖R‖ * ‖p.1‖) := (abs_real_inner_le_norm _ _).trans (by gcongr; exact R.le_opNorm _)
    simp only [Function.uncurry]
    rw [abs_mul]
    have h1 := norm_nonneg p.1
    have h2 := norm_nonneg p.2
    calc _ ≤ (Λ₀ * (‖R‖ * ‖p.1‖)) * (‖p.2‖ * (‖R‖ * ‖p.1‖)) := by gcongr
      _ = Λ₀ * ‖R‖ ^ 2 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 1) := by ring
      _ ≤ _ := by gcongr <;> linarith
  rw [integral_integral_swap i]
  refine integral_congr_ae (.of_forall fun u => ?_)
  obtain ⟨g, hg⟩ : ∃ g : E, ∀ v, fderiv ℝ φ u v = ⟪g, v⟫ := ⟨(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ u), fun v => by
    rw [InnerProductSpace.toDual_symm_apply]⟩
  beta_reduce
  have e : ∀ ξ, fderiv ℝ φ u (R ξ) * ⟪u, R ξ⟫ = ⟪ξ, R g⟫ * ⟪ξ, R u⟫ := fun ξ => by
    rw [hg, ← P.sR, ← P.sR, real_inner_comm, real_inner_comm (R u)]
  simp only [e]
  rw [AvgGauss.mean_pair, hg, P.sR]

/-- The remainder of the mean of `φ(K u + a)` after the terms of first and second order. -/
noncomputable def Rem (φ : E → ℝ) (K R : E →L[ℝ] E) (a : E) : ℝ :=
  m0 φ K a - ∫ u, φ u ∂stdGaussian E - ∫ u, fderiv ℝ φ u a ∂stdGaussian E -
    1 / 2 * (∫ u, fderiv ℝ φ u a * ⟪u, a⟫ ∂stdGaussian E - ∫ u, fderiv ℝ φ u (R (R u)) ∂stdGaussian E)

/-- **One batch.** The mean of `φ(K u + a)` to second order, with a remainder of third order. `G s` bounds the mean square of the gradient of
`φ` along the segment from `K u` to `K u + s`. -/
theorem one_b (P : Pc K T R τ) (τ0 : 0 ≤ τ) (hφ : Tst φ Λ₀ Λ₁) (a : E) {G : E → ℝ} (G0 : ∀ s, 0 ≤ G s)
    (hG : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∫ u, ‖fderiv ℝ φ (K u + t • s)‖ ^ 2 ∂stdGaussian E ≤ G s ^ 2)
    (i1 : Integrable (fun ξ => ‖R ξ‖ * G (R ξ)) (stdGaussian E)) (i2 : Integrable (fun ξ => ‖R ξ‖ ^ 2 * G (R ξ)) (stdGaussian E))
    (i3 : Integrable (fun ξ => ‖R ξ‖ ^ 3 * G (R ξ)) (stdGaussian E)) :
    |Rem φ K R a| ≤
      √2 * τ ^ 2 * (1 / 6 * (‖a‖ ^ 3 * G a) + 1 / 6 * ∫ ξ, ‖R ξ‖ ^ 3 * G (R ξ) ∂stdGaussian E +
        1 / 2 * (‖a‖ * ∫ ξ, ‖R ξ‖ ^ 2 * G (R ξ) ∂stdGaussian E) + 1 / 2 * (‖a‖ ^ 2 * ∫ ξ, ‖R ξ‖ * G (R ξ) ∂stdGaussian E) +
        1 / 2 * (hs R * ∫ ξ, ‖R ξ‖ * G (R ξ) ∂stdGaussian E)) := by
  unfold Rem
  have c1 := hφ.c1.continuous
  have c2 := hφ.cc
  have L0 : 0 ≤ Λ₀ := (norm_nonneg _).trans (hφ.d1 0)
  have L1 : 0 ≤ Λ₁ := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hφ.d2 0)
  have s2 : 0 ≤ √2 := sqrt_nonneg _
  have b1 : ∀ x v, |fderiv ℝ φ x v| ≤ Λ₀ * ‖v‖ := fun x v =>
    (Real.norm_eq_abs _).symm.trans_le (((fderiv ℝ φ _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hφ.d1 _) (norm_nonneg _)))
  have b2 : ∀ x v w, |fderiv ℝ (fderiv ℝ φ) x v w| ≤ Λ₁ * ‖v‖ * ‖w‖ := fun x v w =>
    (Real.norm_eq_abs _).symm.trans_le (((fderiv ℝ (fderiv ℝ φ) _).le_opNorm₂ _ _).trans (by gcongr; exact hφ.d2 _))
  have tr : ∀ ξ, ‖T (R ξ)‖ ≤ τ * ‖R ξ‖ := fun ξ => P.T1 _
  have hG' : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∫ u, ‖fderiv ℝ φ (K u + t • K (T s))‖ ^ 2 ∂stdGaussian E ≤ G s ^ 2 := fun s t ht => by
    rw [P.KT]; exact hG s t ht
  -- the law of the normal vector
  obtain ⟨j0, e0⟩ := law_int P.toRt hφ.c2.continuous (Tst.grow hφ)
  obtain ⟨j1, e1⟩ := law_int P.toRt (Ψ := fun y => fderiv ℝ φ y a) (by fun_prop) (C := Λ₀ * ‖a‖) (k := 0) fun y => by
    rw [pow_zero, mul_one]; exact b1 y a
  have E2 := fun e : E => law_int P.toRt (Ψ := fun y => fderiv ℝ (fderiv ℝ φ) y e e) (by fun_prop) (C := Λ₁ * ‖e‖ * ‖e‖) (k := 0) fun y => by
    rw [pow_zero, mul_one]; exact b2 y e e
  -- the terms that are linear or quadratic in the direction
  have k1 : Integrable (fun ξ => m1 φ K 0 (R ξ)) (stdGaussian E) := by
    have : Integrable (fun p : E × E => fderiv ℝ φ (K p.2 + 0) (R p.1)) ((stdGaussian E).prod (stdGaussian E)) :=
      int_prod (by fun_prop) (C := Λ₀ * ‖R‖) (j := 1) (k := 0) fun p => (b1 _ _).trans (by
        rw [pow_zero, mul_one, pow_one, mul_assoc]
        have := R.le_opNorm p.1
        have := mul_nonneg (norm_nonneg R) (norm_nonneg p.1)
        gcongr; linarith [norm_nonneg R])
    exact this.integral_prod_left
  have k2 : Integrable (fun ξ => m2 φ K 0 (R ξ) (R ξ)) (stdGaussian E) := by
    have : Integrable (fun p : E × E => fderiv ℝ (fderiv ℝ φ) (K p.2 + 0) (R p.1) (R p.1)) ((stdGaussian E).prod (stdGaussian E)) :=
      int_prod (by fun_prop) (C := Λ₁ * ‖R‖ ^ 2) (j := 2) (k := 0) fun p => (b2 _ _ _).trans (by
        have h := R.le_opNorm p.1
        have h0 := norm_nonneg p.1
        rw [pow_zero, mul_one]
        calc _ ≤ Λ₁ * (‖R‖ * ‖p.1‖) * (‖R‖ * ‖p.1‖) := by gcongr
          _ = Λ₁ * ‖R‖ ^ 2 * ‖p.1‖ ^ 2 := by ring
          _ ≤ _ := by gcongr; linarith)
    exact this.integral_prod_left
  have k3 : Integrable (fun ξ => m2 φ K 0 (R ξ) a) (stdGaussian E) := by
    have : Integrable (fun p : E × E => fderiv ℝ (fderiv ℝ φ) (K p.2 + 0) (R p.1) a) ((stdGaussian E).prod (stdGaussian E)) :=
      int_prod (by fun_prop) (C := Λ₁ * ‖R‖ * ‖a‖) (j := 1) (k := 0) fun p => (b2 _ _ _).trans (by
        have h := R.le_opNorm p.1
        have h0 := norm_nonneg p.1
        rw [pow_zero, mul_one, pow_one]
        calc _ ≤ Λ₁ * (‖R‖ * ‖p.1‖) * ‖a‖ := by gcongr
          _ = Λ₁ * ‖R‖ * ‖a‖ * ‖p.1‖ := by ring
          _ ≤ _ := by gcongr; linarith)
    exact this.integral_prod_left
  have z1 : ∫ ξ, m1 φ K 0 (R ξ) ∂stdGaussian E = 0 := odd_mean fun ξ => by simp only [m1, map_neg, integral_neg]
  have z3 : ∫ ξ, m2 φ K 0 (R ξ) a ∂stdGaussian E = 0 := odd_mean fun ξ => by
    simp only [m2, map_neg, _root_.neg_apply, integral_neg]
  -- the remainder at `a`
  have A := tay_two (K := K) hφ (k := T a) (G0 a) (hG' a)
  rw [P.KT] at A
  have A' : |m0 φ K a - m0 φ K 0 - m1 φ K 0 a - 1 / 2 * m2 φ K 0 a a| ≤ √2 * τ ^ 2 * (1 / 6 * (‖a‖ ^ 3 * G a)) := by
    refine A.trans ?_
    have h := G0 a
    calc _ ≤ √2 / 6 * ‖a‖ * (τ * ‖a‖) ^ 2 * G a := by gcongr; exact P.T1 a
      _ = _ := by ring
  -- the remainder at `R ξ`
  have ca : |∫ ξ, (m0 φ K (R ξ) - m0 φ K 0 - m1 φ K 0 (R ξ) - 1 / 2 * m2 φ K 0 (R ξ) (R ξ)) ∂stdGaussian E| ≤
      √2 * τ ^ 2 * (1 / 6 * ∫ ξ, ‖R ξ‖ ^ 3 * G (R ξ) ∂stdGaussian E) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (((j0.sub (integrable_const _)).sub k1).sub (k2.const_mul _)).abs
      ((i3.const_mul _).const_mul _) fun ξ => ?_)
    have B := tay_two (K := K) hφ (k := T (R ξ)) (G0 (R ξ)) (hG' (R ξ))
    rw [P.KT] at B
    refine B.trans ?_
    have h := G0 (R ξ)
    calc _ ≤ √2 / 6 * ‖R ξ‖ * (τ * ‖R ξ‖) ^ 2 * G (R ξ) := by gcongr; exact tr ξ
      _ = _ := by ring
  have cb : |∫ ξ, (m1 φ K (R ξ) a - m1 φ K 0 a - m2 φ K 0 (R ξ) a) ∂stdGaussian E| ≤
      √2 * τ ^ 2 * (1 / 2 * (‖a‖ * ∫ ξ, ‖R ξ‖ ^ 2 * G (R ξ) ∂stdGaussian E)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono ((j1.sub (integrable_const _)).sub k3).abs
      (((i2.const_mul _).const_mul _).const_mul _) fun ξ => ?_)
    have B := tay_one (K := K) hφ (k := T (R ξ)) a (G0 (R ξ)) (hG' (R ξ)) 1 ⟨zero_le_one, le_rfl⟩
    rw [P.KT, one_smul, one_mul] at B
    refine B.trans ?_
    have h := G0 (R ξ)
    calc _ ≤ √2 * ‖a‖ * (τ * ‖R ξ‖) ^ 2 * G (R ξ) * (1 ^ 2 / 2) := by gcongr; exact tr ξ
      _ = _ := by ring
  have cd : ∀ e : E, |∫ u, fderiv ℝ (fderiv ℝ φ) u e e ∂stdGaussian E - m2 φ K 0 e e| ≤
      √2 * τ ^ 2 * (‖e‖ ^ 2 * ∫ ξ, ‖R ξ‖ * G (R ξ) ∂stdGaussian E) := fun e => by
    obtain ⟨j2', e2⟩ := E2 e
    have j2 : Integrable (fun ξ => m2 φ K (R ξ) e e) (stdGaussian E) := j2'
    have : ∫ u, fderiv ℝ (fderiv ℝ φ) u e e ∂stdGaussian E - m2 φ K 0 e e = ∫ ξ, (m2 φ K (R ξ) e e - m2 φ K 0 e e) ∂stdGaussian E := by
      rw [integral_sub j2 (integrable_const _), integral_const, probReal_univ, one_smul, ← e2]; rfl
    rw [this, ← integral_const_mul, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (j2.sub (integrable_const _)).abs ((i1.const_mul _).const_mul _) fun ξ => ?_)
    have B := sec_lip (K := K) hφ (k := T e) (k' := T (R ξ)) e (G0 (R ξ)) (hG' (R ξ)) 1 ⟨zero_le_one, le_rfl⟩
    rw [P.KT, P.KT, one_smul] at B
    refine B.trans ?_
    have h := G0 (R ξ)
    calc _ ≤ √2 * ‖e‖ * (τ * ‖e‖) * (τ * ‖R ξ‖) * G (R ξ) * 1 := by gcongr; exacts [P.T1 e, tr ξ]
      _ = _ := by ring
  -- the second derivative in the random directions
  have ib : ∀ e, ∫ u, fderiv ℝ (fderiv ℝ φ) u e e ∂stdGaussian E = ∫ u, fderiv ℝ φ u e * ⟪u, e⟫ ∂stdGaussian E := fun e => by
    have := ibp_one (K := ContinuousLinearMap.id ℝ E) hφ 0 e e
    simpa only [m2, ContinuousLinearMap.id_apply, add_zero] using this
  have k4 : Integrable (fun ξ => ∫ u, fderiv ℝ (fderiv ℝ φ) u (R ξ) (R ξ) ∂stdGaussian E) (stdGaussian E) := by
    have : Integrable (fun p : E × E => fderiv ℝ (fderiv ℝ φ) p.2 (R p.1) (R p.1)) ((stdGaussian E).prod (stdGaussian E)) :=
      int_prod (by fun_prop) (C := Λ₁ * ‖R‖ ^ 2) (j := 2) (k := 0) fun p => (b2 _ _ _).trans (by
        have h := R.le_opNorm p.1
        have h0 := norm_nonneg p.1
        rw [pow_zero, mul_one]
        calc _ ≤ Λ₁ * (‖R‖ * ‖p.1‖) * (‖R‖ * ‖p.1‖) := by gcongr
          _ = Λ₁ * ‖R‖ ^ 2 * ‖p.1‖ ^ 2 := by ring
          _ ≤ _ := by gcongr; linarith)
    exact this.integral_prod_left
  have ce : |∫ u, fderiv ℝ φ u (R (R u)) ∂stdGaussian E - ∫ ξ, m2 φ K 0 (R ξ) (R ξ) ∂stdGaussian E| ≤
      √2 * τ ^ 2 * (hs R * ∫ ξ, ‖R ξ‖ * G (R ξ) ∂stdGaussian E) := by
    obtain ⟨l1, l2, -, -⟩ := lin_moments P.sR
    have t : ∫ u, fderiv ℝ φ u (R (R u)) ∂stdGaussian E = ∫ ξ, ∫ u, fderiv ℝ (fderiv ℝ φ) u (R ξ) (R ξ) ∂stdGaussian E ∂stdGaussian E := by
      rw [← trace_mean P.toRt hφ]; simp only [ib]
    rw [t, ← integral_sub k4 k2]
    refine (abs_integral_le_integral_abs).trans ((integral_mono (k4.sub k2).abs ((l1.mul_const _).const_mul _) fun ξ => cd (R ξ)).trans (le_of_eq ?_))
    rw [integral_const_mul, integral_mul_const, l2]
  have cd' := cd a
  rw [ib a] at cd'
  -- the sum
  have ea : ∫ ξ, (m0 φ K (R ξ) - m0 φ K 0 - m1 φ K 0 (R ξ) - 1 / 2 * m2 φ K 0 (R ξ) (R ξ)) ∂stdGaussian E =
      ∫ u, φ u ∂stdGaussian E - m0 φ K 0 - 1 / 2 * ∫ ξ, m2 φ K 0 (R ξ) (R ξ) ∂stdGaussian E := by
    have h0 : Integrable (fun ξ => m0 φ K (R ξ)) (stdGaussian E) := j0
    have q1 : Integrable (fun ξ => m0 φ K (R ξ) - m0 φ K 0) (stdGaussian E) := h0.sub (integrable_const _)
    have q2 : Integrable (fun ξ => m0 φ K (R ξ) - m0 φ K 0 - m1 φ K 0 (R ξ)) (stdGaussian E) := q1.sub k1
    rw [integral_sub q2 (k2.const_mul _), integral_sub q1 k1, integral_sub h0 (integrable_const _), z1, integral_const, probReal_univ, one_smul,
      integral_const_mul, ← e0, sub_zero]
    rfl
  have eb : ∫ ξ, (m1 φ K (R ξ) a - m1 φ K 0 a - m2 φ K 0 (R ξ) a) ∂stdGaussian E = ∫ u, fderiv ℝ φ u a ∂stdGaussian E - m1 φ K 0 a := by
    have h1 : Integrable (fun ξ => m1 φ K (R ξ) a) (stdGaussian E) := j1
    have q1 : Integrable (fun ξ => m1 φ K (R ξ) a - m1 φ K 0 a) (stdGaussian E) := h1.sub (integrable_const _)
    rw [integral_sub q1 k3, integral_sub h1 (integrable_const _), z3, integral_const, probReal_univ, one_smul, ← e1, sub_zero]
    rfl
  rw [ea] at ca
  rw [eb] at cb
  have a1 := abs_le.mp A'
  have a2 := abs_le.mp ca
  have a3 := abs_le.mp cb
  have a4 := abs_le.mp cd'
  have a5 := abs_le.mp ce
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]

/-- The mean of the gradient against a linear image of the normal vector. -/
theorem lin_cs (hφ : Tst φ Λ₀ Λ₁) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {Gs : ℝ} (Gs0 : 0 ≤ Gs)
    (hGs : ∫ u, ‖fderiv ℝ φ u‖ ^ 2 ∂stdGaussian E ≤ Gs ^ 2) :
    Integrable (fun u => fderiv ℝ φ u (A u)) (stdGaussian E) ∧ |∫ u, fderiv ℝ φ u (A u) ∂stdGaussian E| ≤ Gs * √(hs A) := by
  have c1 := hφ.c1.continuous
  have L0 : 0 ≤ Λ₀ := (norm_nonneg _).trans (hφ.d1 0)
  have lin : Integrable (fun u => fderiv ℝ φ u (A u)) (stdGaussian E) :=
    AvgGauss.integrable_poly (by fun_prop) (B := Λ₀ * ‖A‖) (k := 1) fun u => by
      refine ((Real.norm_eq_abs _).symm.trans_le (((fderiv ℝ φ _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hφ.d1 _) (norm_nonneg _)))).trans ?_
      rw [pow_one, mul_assoc]
      have := A.le_opNorm u
      gcongr; nlinarith [norm_nonneg A, norm_nonneg u]
  refine ⟨lin, ?_⟩
  obtain ⟨l1, l2, -, -⟩ := lin_moments sA
  have mn : MemLp (fun u => ‖fderiv ℝ φ u‖) 2 (stdGaussian E) :=
    MemLp.of_bound (by fun_prop : Continuous fun u => ‖fderiv ℝ φ u‖).aestronglyMeasurable Λ₀ (.of_forall fun u => by
      rw [norm_norm]; exact hφ.d1 _)
  have mN : MemLp (fun u : E => ‖A u‖) 2 (stdGaussian E) := (memLp_two_iff_integrable_sq (by fun_prop)).mpr l1
  have h := RateEss.cs2 mn mN
  rw [l2] at h
  have i4 : Integrable (fun u => ‖fderiv ℝ φ u‖ * ‖A u‖) (stdGaussian E) := (mN.integrable_mul mn).congr (.of_forall fun u => by
    simp only [Pi.mul_apply]; ring)
  refine (abs_integral_le_integral_abs).trans ((integral_mono lin.abs i4 fun u =>
    (Real.norm_eq_abs _).symm.trans_le ((fderiv ℝ φ u).le_opNorm _)).trans ?_)
  refine abs_le_of_sq_le_sq' (h.trans ?_) (by positivity) |>.2
  rw [mul_pow, sq_sqrt (hs_nonneg A)]
  exact mul_le_mul_of_nonneg_right hGs (hs_nonneg A)

/-- **The crude bound for one batch**, of first order in `a` and `R`. -/
theorem one_c (P : Rt K R) (hφ : Tst φ Λ₀ Λ₁) (a : E) {G : E → ℝ} (G0 : ∀ s, 0 ≤ G s)
    (hG : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∫ u, ‖fderiv ℝ φ (K u + t • s)‖ ^ 2 ∂stdGaussian E ≤ G s ^ 2) {Gs : ℝ} (Gs0 : 0 ≤ Gs)
    (hGs : ∫ u, ‖fderiv ℝ φ u‖ ^ 2 ∂stdGaussian E ≤ Gs ^ 2) (i1 : Integrable (fun ξ => ‖R ξ‖ * G (R ξ)) (stdGaussian E)) :
    |Rem φ K R a| ≤ ‖a‖ * G a + ‖a‖ * Gs + 1 / 2 * (‖a‖ ^ 2 * Gs) + ∫ ξ, ‖R ξ‖ * G (R ξ) ∂stdGaussian E + 1 / 2 * (hs R * Gs) := by
  unfold Rem
  have mv : ∀ s, |m0 φ K s - m0 φ K 0| ≤ ‖s‖ * G s := fun s => by
    have g := NearPath.grow (E := ℝ) (τ := 1) (f := fun t : ℝ => m0 φ K (0 + t • s) - m0 φ K 0) (f' := fun t => m1 φ K (0 + t • s) s)
      (C := ‖s‖ * G s) 0 (fun t => (der0 hφ 0 s t).sub_const _) (by simp) fun t ht => by
        rw [Real.norm_eq_abs, pow_zero, mul_one, zero_add]
        have := grad_cs (K := K) hφ (t • s) s (w := fun _ => 1) (memLp_const _) (G0 s) (N := 1) zero_le_one (hG s t ht) (by simp)
        simpa only [mul_one, m1] using this
    have := g 1 ⟨zero_le_one, le_rfl⟩
    simp only [zero_add, one_smul, one_pow] at this
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_of_eq (by norm_num))
  obtain ⟨j0, e0⟩ := law_int P hφ.c2.continuous (Tst.grow hφ)
  have j0' : Integrable (fun ξ => m0 φ K (R ξ)) (stdGaussian E) := j0
  have A : |∫ u, φ u ∂stdGaussian E - m0 φ K 0| ≤ ∫ ξ, ‖R ξ‖ * G (R ξ) ∂stdGaussian E := by
    have : ∫ u, φ u ∂stdGaussian E - m0 φ K 0 = ∫ ξ, (m0 φ K (R ξ) - m0 φ K 0) ∂stdGaussian E := by
      rw [integral_sub j0' (integrable_const _), integral_const, probReal_univ, one_smul, ← e0]; rfl
    rw [this]
    exact (abs_integral_le_integral_abs).trans (integral_mono (j0'.sub (integrable_const _)).abs i1 fun ξ => mv _)
  have hid : ∫ u, ‖fderiv ℝ φ ((ContinuousLinearMap.id ℝ E) u + 0)‖ ^ 2 ∂stdGaussian E ≤ Gs ^ 2 := by
    simpa only [ContinuousLinearMap.id_apply, add_zero] using hGs
  have B1 : |∫ u, fderiv ℝ φ u a ∂stdGaussian E| ≤ ‖a‖ * Gs := by
    have := grad_cs (K := ContinuousLinearMap.id ℝ E) hφ 0 a (w := fun _ => 1) (memLp_const _) Gs0 (N := 1) zero_le_one hid (by simp)
    simpa only [mul_one, ContinuousLinearMap.id_apply, add_zero] using this
  have B2 : |∫ u, fderiv ℝ φ u a * ⟪u, a⟫ ∂stdGaussian E| ≤ ‖a‖ ^ 2 * Gs := by
    have := grad_cs (K := ContinuousLinearMap.id ℝ E) hφ 0 a (w := fun u => ⟪u, a⟫)
      ((memLp_two_iff_integrable_sq (by fun_prop)).mpr (int_inner a 2)) Gs0 (N := ‖a‖) (norm_nonneg a) hid (le_of_eq (SphereMoments.gauss_sq a))
    simp only [ContinuousLinearMap.id_apply, add_zero] at this
    exact this.trans (le_of_eq (by ring))
  have B3 : |∫ u, fderiv ℝ φ u (R (R u)) ∂stdGaussian E| ≤ hs R * Gs := by
    have sRR : ∀ x y, ⟪(R.comp R) x, y⟫ = ⟪x, (R.comp R) y⟫ := fun x y => by
      simp only [ContinuousLinearMap.comp_apply]; rw [P.sR, P.sR]
    refine ((lin_cs hφ sRR Gs0 hGs).2).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hs_nonneg R, ?_⟩) Gs0
    calc hs (R.comp R) ≤ ∑ i, hs R * ‖R (stdOrthonormalBasis ℝ E i)‖ ^ 2 := sum_le_sum fun i _ => RateCut.le_hs P.sR _
      _ = hs R ^ 2 := by rw [← mul_sum, sq]; rfl
  have a1 := abs_le.mp (mv a)
  have a2 := abs_le.mp A
  have a3 := abs_le.mp B1
  have a4 := abs_le.mp B2
  have a5 := abs_le.mp B3
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]

variable {β : Type*} [Fintype β] {p : β → ℝ} {Kb Rb : β → E →L[ℝ] E} {a : β → E} {N : E →L[ℝ] E}

/-- **The mixture lemma for smooth test functions.** -/
theorem mix (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (P : ∀ b, Rt (Kb b) (Rb b)) (mean : ∑ b, p b • a b = 0)
    (hN : ∀ u, N u = ∑ b, p b • (⟪a b, u⟫ • a b - Rb b (Rb b u))) (hφ : Tst φ Λ₀ Λ₁) {Gs : ℝ} (Gs0 : 0 ≤ Gs)
    (hGs : ∫ u, ‖fderiv ℝ φ u‖ ^ 2 ∂stdGaussian E ≤ Gs ^ 2) {e : β → ℝ} (one : ∀ b, |Rem φ (Kb b) (Rb b) (a b)| ≤ e b) :
    |∑ b, p b * ∫ u, φ (Kb b u + a b) ∂stdGaussian E - ∫ u, φ u ∂stdGaussian E| ≤ 1 / 2 * (Gs * √(hs N)) + ∑ b, p b * e b := by
  have c1 := hφ.c1.continuous
  unfold Rem at one
  have b1 : ∀ x v, |fderiv ℝ φ x v| ≤ Λ₀ * ‖v‖ := fun x v =>
    (Real.norm_eq_abs _).symm.trans_le (((fderiv ℝ φ _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hφ.d1 _) (norm_nonneg _)))
  have L0 : 0 ≤ Λ₀ := (norm_nonneg _).trans (hφ.d1 0)
  have q1 : ∀ b, Integrable (fun u => fderiv ℝ φ u (a b)) (stdGaussian E) := fun b =>
    AvgGauss.integrable_poly (by fun_prop) (B := Λ₀ * ‖a b‖) (k := 0) fun u => by rw [pow_zero, mul_one]; exact b1 _ _
  have lin : ∀ A : E →L[ℝ] E, Integrable (fun u => fderiv ℝ φ u (A u)) (stdGaussian E) := fun A =>
    AvgGauss.integrable_poly (by fun_prop) (B := Λ₀ * ‖A‖) (k := 1) fun u => (b1 _ _).trans (by
      rw [pow_one, mul_assoc]
      have := A.le_opNorm u
      gcongr; nlinarith [norm_nonneg A, norm_nonneg u])
  have q2 : ∀ b, Integrable (fun u => fderiv ℝ φ u (a b) * ⟪u, a b⟫) (stdGaussian E) := fun b => by
    refine (lin ((innerSL ℝ (a b)).smulRight (a b))).congr (.of_forall fun u => ?_)
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul, smul_eq_mul]
    rw [real_inner_comm]; ring
  have q3 : ∀ b, Integrable (fun u => fderiv ℝ φ u (Rb b (Rb b u))) (stdGaussian E) := fun b => lin ((Rb b).comp (Rb b))
  have z1 : ∑ b, p b * ∫ u, fderiv ℝ φ u (a b) ∂stdGaussian E = 0 := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun b _ => (q1 b).const_mul _]
    have : ∀ u, ∑ b, p b * fderiv ℝ φ u (a b) = 0 := fun u => by
      have h := congrArg (fderiv ℝ φ u) mean
      simpa only [_root_.map_sum, map_smul, smul_eq_mul, map_zero] using h
    simp only [this, integral_zero]
  have z2 : ∑ b, p b * (∫ u, fderiv ℝ φ u (a b) * ⟪u, a b⟫ ∂stdGaussian E - ∫ u, fderiv ℝ φ u (Rb b (Rb b u)) ∂stdGaussian E) =
      ∫ u, fderiv ℝ φ u (N u) ∂stdGaussian E := by
    simp only [← integral_sub (q2 _) (q3 _), ← integral_const_mul]
    have q4 : ∀ b, Integrable (fun u => p b * (fderiv ℝ φ u (a b) * ⟪u, a b⟫ - fderiv ℝ φ u (Rb b (Rb b u)))) (stdGaussian E) := fun b =>
      ((q2 b).sub (q3 b)).const_mul _
    rw [← integral_finsetSum _ fun b _ => q4 b]
    refine integral_congr_ae (.of_forall fun u => ?_)
    beta_reduce
    rw [hN, _root_.map_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, real_inner_comm]; ring
  have sN : ∀ x y, ⟪N x, y⟫ = ⟪x, N y⟫ := fun x y => by
    rw [hN, hN, sum_inner, inner_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      (P b).sR, (P b).sR, real_inner_comm x (a b)]; ring
  have z3 := (lin_cs hφ sN Gs0 hGs).2
  have key : ∑ b, p b * ∫ u, φ (Kb b u + a b) ∂stdGaussian E - ∫ u, φ u ∂stdGaussian E =
      1 / 2 * ∫ u, fderiv ℝ φ u (N u) ∂stdGaussian E + ∑ b, p b * (m0 φ (Kb b) (a b) - ∫ u, φ u ∂stdGaussian E -
        ∫ u, fderiv ℝ φ u (a b) ∂stdGaussian E - 1 / 2 * (∫ u, fderiv ℝ φ u (a b) * ⟪u, a b⟫ ∂stdGaussian E -
          ∫ u, fderiv ℝ φ u (Rb b (Rb b u)) ∂stdGaussian E)) := by
    have : ∑ b, p b * (m0 φ (Kb b) (a b) - ∫ u, φ u ∂stdGaussian E -
        ∫ u, fderiv ℝ φ u (a b) ∂stdGaussian E - 1 / 2 * (∫ u, fderiv ℝ φ u (a b) * ⟪u, a b⟫ ∂stdGaussian E -
          ∫ u, fderiv ℝ φ u (Rb b (Rb b u)) ∂stdGaussian E)) = ∑ b, p b * m0 φ (Kb b) (a b) - (∑ b, p b) * ∫ u, φ u ∂stdGaussian E -
        ∑ b, p b * ∫ u, fderiv ℝ φ u (a b) ∂stdGaussian E - 1 / 2 * ∑ b, p b * (∫ u, fderiv ℝ φ u (a b) * ⟪u, a b⟫ ∂stdGaussian E -
          ∫ u, fderiv ℝ φ u (Rb b (Rb b u)) ∂stdGaussian E) := by
      rw [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by ring
    rw [this, z1, z2, p1]
    simp only [m0]; ring
  rw [key]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)))
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; gcongr
  · rw [abs_mul, abs_of_nonneg (p0 b)]
    exact mul_le_mul_of_nonneg_left (one b) (p0 b)

end RTS.NearMix
