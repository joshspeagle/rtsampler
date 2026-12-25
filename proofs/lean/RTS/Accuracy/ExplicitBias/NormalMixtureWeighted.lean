import RTS.Accuracy.ExplicitBias.NormalMixtureLipschitz
import RTS.Dynamics.PolarGaussian.GaussianNormMoments

/-!
# The mixture lemma for test functions with a Gaussian weight (paper: `thm:explicit-bias`)

The test functions of the paper are Lipschitz (`ϑ = 0`) or have a local Lipschitz constant that grows like `e^{ϑ |x|²/2}` with `ϑ D ≤ 1/36`.
`one_w` bounds the remainder of one batch by terms of third order in the noise, for every damping. `mix_w` is the mixture lemma.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.NearWgt

open NearGauss NearMix NearMol
open RateCut (hs hs_nonneg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **An exponential moment of the normal law.** -/
theorem gexp {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 4) : Integrable (fun u : E => exp (t * ‖u‖ ^ 2)) (stdGaussian E) ∧
    ∫ u : E, exp (t * ‖u‖ ^ 2) ∂stdGaussian E ≤ exp (2 * t * Module.finrank ℝ E) := by
  have l := NoiseMoments.lintegral_exp_sq (E := E) (t := t) (by linarith)
  have m : AEStronglyMeasurable (fun u : E => exp (t * ‖u‖ ^ 2)) (stdGaussian E) := (by fun_prop : Continuous _).aestronglyMeasurable
  have i : Integrable (fun u : E => exp (t * ‖u‖ ^ 2)) (stdGaussian E) :=
    ⟨m, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le)).mpr (by rw [l]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨i, ?_⟩
  have p : 0 < 1 - 2 * t := by linarith
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (exp_pos _).le) m, l, ENNReal.toReal_ofReal (rpow_nonneg p.le _), rpow_def_of_pos p]
  refine exp_le_exp.mpr ?_
  have h := one_sub_inv_le_log_of_pos p
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  have h2 : (1 - 2 * t)⁻¹ ≤ 1 + 4 * t := by
    rw [inv_le_iff_one_le_mul₀ p]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right (show -log (1 - 2 * t) ≤ 4 * t by linarith) D0]

section one

variable {K R : E →L[ℝ] E} {ϑ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem _root_.RTS.NearMix.Rt.Kle (P : Rt K R) (x : E) : ‖K x‖ ≤ ‖x‖ := abs_le_of_sq_le_sq' (by nlinarith [P.KR x, sq_nonneg ‖R x‖]) (norm_nonneg _) |>.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem _root_.RTS.NearMix.Rt.Rle (P : Rt K R) (x : E) : ‖R x‖ ≤ ‖x‖ := abs_le_of_sq_le_sq' (by nlinarith [P.KR x, sq_nonneg ‖K x‖]) (norm_nonneg _) |>.2

/-- The mean square of a function with a Gaussian weight along a segment. -/
theorem env (P : Rt K R) (θ0 : 0 ≤ ϑ) (θ1 : 16 * ϑ ≤ 1) {Λ : ℝ} (Λ0 : 0 ≤ Λ) {f : E → ℝ} (cf : Continuous f)
    (hf : ∀ x, |f x| ≤ Λ * exp (ϑ * ‖x‖ ^ 2)) (s : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∫ u, f (K u + t • s) ^ 2 ∂stdGaussian E ≤
      (Λ * exp (4 * ϑ * Module.finrank ℝ E) * exp (2 * ϑ * ‖s‖ ^ 2)) ^ 2 := by
  obtain ⟨i, b⟩ := gexp (E := E) (t := 4 * ϑ) (by linarith) (by linarith)
  have pt : ∀ u, f (K u + t • s) ^ 2 ≤ Λ ^ 2 * exp (4 * ϑ * ‖s‖ ^ 2) * exp (4 * ϑ * ‖u‖ ^ 2) := fun u => by
    have h1 : ‖K u + t • s‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖s‖ ^ 2 := by
      have a1 := P.Kle u
      have a2 : ‖t • s‖ ≤ ‖s‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have a3 := norm_add_le (K u) (t • s)
      have : ‖K u + t • s‖ ≤ ‖u‖ + ‖s‖ := by linarith
      nlinarith [norm_nonneg (K u + t • s), sq_nonneg (‖u‖ - ‖s‖), norm_nonneg u, norm_nonneg s]
    rw [← sq_abs]
    calc |f (K u + t • s)| ^ 2 ≤ (Λ * exp (ϑ * ‖K u + t • s‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf _) 2
      _ = Λ ^ 2 * exp (2 * ϑ * ‖K u + t • s‖ ^ 2) := by rw [mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring
      _ ≤ Λ ^ 2 * exp (4 * ϑ * ‖s‖ ^ 2 + 4 * ϑ * ‖u‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_left h1 θ0]
      _ = _ := by rw [exp_add]; ring
  refine (integral_mono_of_nonneg (.of_forall fun u => sq_nonneg _) (i.const_mul _) (.of_forall pt)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq ?_)
  have e1 : exp (4 * ϑ * Module.finrank ℝ E) ^ 2 = exp (2 * (4 * ϑ) * Module.finrank ℝ E) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have e2 : exp (2 * ϑ * ‖s‖ ^ 2) ^ 2 = exp (4 * ϑ * ‖s‖ ^ 2) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [← e1, ← e2]; ring

/-- The moments of `R ξ` with the weight `e^{2 ϑ |R ξ|²}`. -/
theorem wmom (P : Rt K R) (θ0 : 0 ≤ ϑ) (θ1 : 32 * ϑ ≤ 1) :
    (Integrable (fun ξ => ‖R ξ‖ * exp (2 * ϑ * ‖R ξ‖ ^ 2)) (stdGaussian E) ∧ Integrable (fun ξ => ‖R ξ‖ ^ 2 * exp (2 * ϑ * ‖R ξ‖ ^ 2)) (stdGaussian E) ∧
      Integrable (fun ξ => ‖R ξ‖ ^ 3 * exp (2 * ϑ * ‖R ξ‖ ^ 2)) (stdGaussian E)) ∧
    ∫ ξ, ‖R ξ‖ * exp (2 * ϑ * ‖R ξ‖ ^ 2) ∂stdGaussian E ≤ √(hs R) * exp (4 * ϑ * Module.finrank ℝ E) ∧
    ∫ ξ, ‖R ξ‖ ^ 2 * exp (2 * ϑ * ‖R ξ‖ ^ 2) ∂stdGaussian E ≤ 7 / 4 * √(hs R) ^ 2 * exp (4 * ϑ * Module.finrank ℝ E) ∧
    ∫ ξ, ‖R ξ‖ ^ 3 * exp (2 * ϑ * ‖R ξ‖ ^ 2) ∂stdGaussian E ≤ 7 / 3 * √(hs R) ^ 3 * exp (4 * ϑ * Module.finrank ℝ E) := by
  obtain ⟨i2, e2, i4, e4⟩ := lin_moments P.sR
  obtain ⟨j1, b1⟩ := gexp (E := E) (t := 4 * ϑ) (by linarith) (by linarith)
  obtain ⟨j2, b2⟩ := gexp (E := E) (t := 8 * ϑ) (by linarith) (by linarith)
  obtain ⟨ω, hω⟩ : ∃ ω : E → ℝ, ω = fun ξ => exp (2 * ϑ * ‖R ξ‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = exp (4 * ϑ * Module.finrank ℝ E) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = √(hs R) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; exact sqrt_nonneg _
  have hy2 : hs R = y ^ 2 := by rw [hy, sq_sqrt (hs_nonneg _)]
  have X0 : 0 < X := by rw [hX]; exact exp_pos _
  have cω : Continuous ω := by rw [hω]; fun_prop
  have w0 : ∀ ξ, 0 ≤ ω ξ := fun ξ => by rw [hω]; exact (exp_pos _).le
  have p2 : ∀ ξ, ω ξ ^ 2 ≤ exp (4 * ϑ * ‖ξ‖ ^ 2) := fun ξ => by
    rw [hω]; beta_reduce; rw [← exp_nat_mul]
    refine exp_le_exp.mpr ?_
    have := pow_le_pow_left₀ (norm_nonneg _) (P.Rle ξ) 2
    push_cast; nlinarith [mul_le_mul_of_nonneg_left this θ0]
  have p4 : ∀ ξ, (ω ξ ^ 2) ^ 2 ≤ exp (8 * ϑ * ‖ξ‖ ^ 2) := fun ξ => by
    refine (pow_le_pow_left₀ (sq_nonneg _) (p2 ξ) 2).trans (le_of_eq ?_)
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have mω : MemLp ω 2 (stdGaussian E) := (memLp_two_iff_integrable_sq cω.aestronglyMeasurable).mpr
    (j1.mono' (by fun_prop : Continuous fun ξ => ω ξ ^ 2).aestronglyMeasurable (.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact p2 ξ))
  have mω2 : MemLp (fun ξ => ω ξ ^ 2) 2 (stdGaussian E) := (memLp_two_iff_integrable_sq (by fun_prop : Continuous fun ξ => ω ξ ^ 2).aestronglyMeasurable).mpr
    (j2.mono' (by fun_prop : Continuous fun ξ => (ω ξ ^ 2) ^ 2).aestronglyMeasurable (.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact p4 ξ))
  have q2 : ∫ ξ, ω ξ ^ 2 ∂stdGaussian E ≤ X ^ 2 := (integral_mono mω.integrable_sq j1 p2).trans (b1.trans (le_of_eq (by
    rw [hX, ← exp_nat_mul]; congr 1; push_cast; ring)))
  have q4 : ∫ ξ, (ω ξ ^ 2) ^ 2 ∂stdGaussian E ≤ X ^ 4 := (integral_mono mω2.integrable_sq j2 p4).trans (b2.trans (le_of_eq (by
    rw [hX, ← exp_nat_mul]; congr 1; push_cast; ring)))
  have m1 : MemLp (fun ξ : E => ‖R ξ‖) 2 (stdGaussian E) := (memLp_two_iff_integrable_sq (by fun_prop)).mpr i2
  have m2 : MemLp (fun ξ : E => ‖R ξ‖ ^ 2) 2 (stdGaussian E) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (i4.congr (.of_forall fun u => by ring))
  have e4' : ∫ ξ : E, (‖R ξ‖ ^ 2) ^ 2 ∂stdGaussian E ≤ 3 * y ^ 4 := by
    calc _ = ∫ ξ : E, ‖R ξ‖ ^ 4 ∂stdGaussian E := integral_congr_ae (.of_forall fun u => by ring)
      _ ≤ _ := e4
      _ = _ := by rw [hy2]; ring
  -- `‖R ξ‖ ω` in mean square
  have c22 := RateEss.cs2 m2 mω2
  have i22 : Integrable (fun ξ => (‖R ξ‖ * ω ξ) ^ 2) (stdGaussian E) := (mω2.integrable_mul m2).congr (.of_forall fun u => by
    simp only [Pi.mul_apply]; ring)
  have m3 : MemLp (fun ξ => ‖R ξ‖ * ω ξ) 2 (stdGaussian E) := (memLp_two_iff_integrable_sq (by fun_prop)).mpr i22
  have s22 : ∫ ξ, (‖R ξ‖ * ω ξ) ^ 2 ∂stdGaussian E ≤ 7 / 4 * y ^ 2 * X ^ 2 := by
    have e : ∫ ξ, (‖R ξ‖ * ω ξ) ^ 2 ∂stdGaussian E = ∫ ξ, ‖R ξ‖ ^ 2 * ω ξ ^ 2 ∂stdGaussian E := integral_congr_ae (.of_forall fun u => by ring)
    rw [e]
    refine abs_le_of_sq_le_sq' (c22.trans ?_) (by positivity) |>.2
    calc _ ≤ (3 * y ^ 4) * X ^ 4 := mul_le_mul e4' q4 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg y0 4) (pow_nonneg X0.le 4)]
  have c1 := RateEss.cs2 m1 mω
  have c2 := RateEss.cs2 m2 mω
  have c3 := RateEss.cs2 m2 m3
  have e3 : ∀ ξ, ‖R ξ‖ ^ 2 * (‖R ξ‖ * ω ξ) = ‖R ξ‖ ^ 3 * ω ξ := fun ξ => by ring
  simp only [e3] at c3
  have hω' : ∀ ξ, exp (2 * ϑ * ‖R ξ‖ ^ 2) = ω ξ := fun ξ => by rw [hω]
  simp only [hω', ← hX, ← hy]
  refine ⟨⟨(mω.integrable_mul m1).congr (.of_forall fun u => by simp only [Pi.mul_apply]; ring),
    (mω.integrable_mul m2).congr (.of_forall fun u => by simp only [Pi.mul_apply]; ring),
    (m3.integrable_mul m2).congr (.of_forall fun u => by simp only [Pi.mul_apply]; ring)⟩, ?_, ?_, ?_⟩
  · refine abs_le_of_sq_le_sq' (c1.trans ?_) (by positivity) |>.2
    rw [e2, hy2, mul_pow]
    exact mul_le_mul_of_nonneg_left q2 (sq_nonneg _)
  · refine abs_le_of_sq_le_sq' (c2.trans ?_) (by positivity) |>.2
    calc _ ≤ (3 * y ^ 4) * X ^ 2 := mul_le_mul e4' q2 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg y0 4) (pow_nonneg X0.le 2)]
  · refine abs_le_of_sq_le_sq' (c3.trans ?_) (by positivity) |>.2
    calc _ ≤ (3 * y ^ 4) * (7 / 4 * y ^ 2 * X ^ 2) := mul_le_mul e4' s22 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg y0 6) (pow_nonneg X0.le 2)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] in
theorem poly {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) : x * y ^ 2 ≤ 1 / 3 * x ^ 3 + 2 / 3 * y ^ 3 ∧ x ^ 2 * y ≤ 2 / 3 * x ^ 3 + 1 / 3 * y ^ 3 := by
  constructor <;> nlinarith [mul_nonneg x0 (sq_nonneg (x - y)), mul_nonneg y0 (sq_nonneg (x - y)), mul_nonneg (add_nonneg x0 y0) (sq_nonneg (x - y))]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] in
/-- The numbers for a batch with a small damping. -/
theorem num_good {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) : √2 * 2 * (1 / 6 * x ^ 3 + 1 / 6 * (7 / 3 * y ^ 3) + 1 / 2 * (x * (7 / 4 * y ^ 2)) +
    1 / 2 * (x ^ 2 * y) + 1 / 2 * (y ^ 2 * y)) ≤ 9 / 4 * x ^ 3 + 45 / 8 * y ^ 3 := by
  obtain ⟨a, b⟩ := poly x0 y0
  have s : √2 ≤ 1.415 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have x3 := pow_nonneg x0 3
  have y3 := pow_nonneg y0 3
  have n : 0 ≤ 1 / 6 * x ^ 3 + 1 / 6 * (7 / 3 * y ^ 3) + 1 / 2 * (x * (7 / 4 * y ^ 2)) + 1 / 2 * (x ^ 2 * y) + 1 / 2 * (y ^ 2 * y) := by positivity
  nlinarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] in
/-- The numbers for a batch with a large damping. -/
theorem num_bad {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (hy : 1 ≤ 2 * y ^ 2) : 2 * x + 1 / 2 * x ^ 2 + y + 1 / 2 * y ^ 2 ≤ 9 / 4 * x ^ 3 + 45 / 8 * y ^ 3 := by
  obtain ⟨a, b⟩ := poly x0 y0
  have y1 : 1 ≤ 1.415 * y := by nlinarith
  have x3 := pow_nonneg x0 3
  have y3 := pow_nonneg y0 3
  have c1 : x ≤ 2 * (x * y ^ 2) := by nlinarith
  have c2 : x ^ 2 ≤ 1.415 * (x ^ 2 * y) := by nlinarith [mul_le_mul_of_nonneg_left y1 (sq_nonneg x)]
  have c3 : y ≤ 2 * y ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hy y0]
  have c4 : y ^ 2 ≤ 1.415 * y ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left y1 (sq_nonneg y)]
  nlinarith

/-- **The remainder of one batch** for a function with a gradient of at most `Λ e^{ϑ |x|²}`, for every damping. -/
theorem one_w (P : Rt K R) (θ0 : 0 ≤ ϑ) (θ1 : 32 * ϑ ≤ 1) {Λ : ℝ} (Λ0 : 0 ≤ Λ) {φ : E → ℝ} (hφ : ∃ Λ₀ Λ₁, Tst φ Λ₀ Λ₁)
    (hV : ∀ x, ‖fderiv ℝ φ x‖ ≤ Λ * exp (ϑ * ‖x‖ ^ 2)) (a : E) : |Rem φ K R a| ≤
      Λ * exp (8 * ϑ * Module.finrank ℝ E + 2 * ϑ * ‖a‖ ^ 2) * (9 / 4 * ‖a‖ ^ 3 + 45 / 8 * √(hs R) ^ 3) := by
  obtain ⟨Λ₀, Λ₁, hφ⟩ := hφ
  obtain ⟨X, hX⟩ : ∃ X, X = exp (4 * ϑ * Module.finrank ℝ E) := ⟨_, rfl⟩
  have X1 : 1 ≤ X := by rw [hX]; exact one_le_exp (by positivity)
  obtain ⟨y, hy⟩ : ∃ y, y = √(hs R) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; exact sqrt_nonneg _
  have hy2 : hs R = y ^ 2 := by rw [hy, sq_sqrt (hs_nonneg _)]
  obtain ⟨x, hx⟩ : ∃ x, x = ‖a‖ := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; exact norm_nonneg _
  obtain ⟨A, hA⟩ : ∃ A, A = exp (2 * ϑ * ‖a‖ ^ 2) := ⟨_, rfl⟩
  have A1 : 1 ≤ A := by rw [hA]; exact one_le_exp (by positivity)
  have hG : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∫ u, ‖fderiv ℝ φ (K u + t • s)‖ ^ 2 ∂stdGaussian E ≤ (Λ * X * exp (2 * ϑ * ‖s‖ ^ 2)) ^ 2 := fun s t ht => by
    rw [hX]
    exact env P θ0 (by linarith) Λ0 (f := fun x => ‖fderiv ℝ φ x‖) hφ.c1.continuous.norm (fun x => by rw [abs_of_nonneg (norm_nonneg _)]; exact hV x) s ht
  have hGs : ∫ u, ‖fderiv ℝ φ u‖ ^ 2 ∂stdGaussian E ≤ (Λ * X) ^ 2 := by
    have := env (K := ContinuousLinearMap.id ℝ E) (R := 0) ⟨fun _ _ => rfl, fun _ _ => by simp, fun _ => by simp⟩ θ0 (by linarith) Λ0
      (f := fun x => ‖fderiv ℝ φ x‖) hφ.c1.continuous.norm (fun x => by rw [abs_of_nonneg (norm_nonneg _)]; exact hV x) 0 (t := 0) ⟨le_rfl, zero_le_one⟩
    simpa [hX] using this
  obtain ⟨⟨i1, i2, i3⟩, m1, m2, m3⟩ := wmom P θ0 θ1
  rw [← hX, ← hy] at m1 m2 m3
  have G0 : ∀ s : E, 0 ≤ Λ * X * exp (2 * ϑ * ‖s‖ ^ 2) := fun s => by positivity
  have LX : 0 ≤ Λ * X := by positivity
  have pull : ∀ j : ℕ, (fun ξ => ‖R ξ‖ ^ j * (Λ * X * exp (2 * ϑ * ‖R ξ‖ ^ 2))) = fun ξ => Λ * X * (‖R ξ‖ ^ j * exp (2 * ϑ * ‖R ξ‖ ^ 2)) := fun j =>
    funext fun ξ => by ring
  have pull1 : (fun ξ => ‖R ξ‖ * (Λ * X * exp (2 * ϑ * ‖R ξ‖ ^ 2))) = fun ξ => Λ * X * (‖R ξ‖ * exp (2 * ϑ * ‖R ξ‖ ^ 2)) := funext fun ξ => by ring
  have k1 : Integrable (fun ξ => ‖R ξ‖ * (Λ * X * exp (2 * ϑ * ‖R ξ‖ ^ 2))) (stdGaussian E) := by rw [pull1]; exact i1.const_mul _
  have ex : exp (8 * ϑ * Module.finrank ℝ E + 2 * ϑ * ‖a‖ ^ 2) = X * X * A := by rw [hX, hA, ← exp_add, ← exp_add]; congr 1; ring
  rw [ex, ← hy, ← hx]
  have LXA : Λ * X * A ≤ Λ * (X * X * A) := by
    have := mul_le_mul_of_nonneg_left X1 (show 0 ≤ Λ * X * A by positivity)
    nlinarith
  have LXX : Λ * X * X ≤ Λ * (X * X * A) := by
    have := mul_le_mul_of_nonneg_left A1 (show 0 ≤ Λ * X * X by positivity)
    nlinarith
  have LX1 : Λ * X ≤ Λ * (X * X * A) := (le_mul_of_one_le_right LX X1).trans LXX
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Λ * (X * X * A) := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  rw [← hZ] at LXA LXX LX1
  rw [← hZ]
  have up : ∀ {u v w : ℝ}, 0 ≤ w → u ≤ v → w * u ≤ v * w := fun hw h => by
    rw [mul_comm _ (_ : ℝ)]; exact mul_le_mul_of_nonneg_right h hw
  by_cases c : 2 * hs R ≤ 1
  · -- the damping is invertible
    have lo : ∀ x, ‖x‖ ^ 2 ≤ 2 * ‖K x‖ ^ 2 := fun x => by
      have h1 := RateCut.le_hs P.sR x
      have h2 := P.KR x
      nlinarith [mul_le_mul_of_nonneg_right c (sq_nonneg ‖x‖)]
    have inj : Function.Injective (K : E →ₗ[ℝ] E) := (injective_iff_map_eq_zero _).mpr fun x hx => by
      have := lo x
      rw [show K x = 0 from hx, norm_zero] at this
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])
    obtain ⟨T, hT⟩ : ∃ T : E →L[ℝ] E, ∀ x, K (T x) = x :=
      ⟨LinearMap.toContinuousLinearMap (LinearEquiv.ofInjectiveEndo (K : E →ₗ[ℝ] E) inj).symm.toLinearMap, fun x =>
        (LinearEquiv.ofInjectiveEndo (K : E →ₗ[ℝ] E) inj).apply_symm_apply x⟩
    have Pc' : Pc K T R √2 := { P with
      KT := hT
      T1 := fun x => by
        have := lo (T x)
        rw [hT] at this
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [mul_pow, sq_sqrt (by norm_num)]; exact this }
    refine (one_b Pc' (sqrt_nonneg 2) hφ a G0 hG k1 (by rw [pull]; exact i2.const_mul _) (by rw [pull]; exact i3.const_mul _)).trans ?_
    rw [pull, pull, pull1, integral_const_mul, integral_const_mul, integral_const_mul, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← hA, ← hx, hy2]
    have t1 : x ^ 3 * (Λ * X * A) ≤ Z * x ^ 3 := up (pow_nonneg x0 3) LXA
    have t2 : Λ * X * ∫ ξ, ‖R ξ‖ ^ 3 * exp (2 * ϑ * ‖R ξ‖ ^ 2) ∂stdGaussian E ≤ Z * (7 / 3 * y ^ 3) :=
      (mul_le_mul_of_nonneg_left m3 LX).trans ((le_of_eq (by ring)).trans (up (show 0 ≤ 7 / 3 * y ^ 3 by positivity) LXX))
    have t3 : Λ * X * ∫ ξ, ‖R ξ‖ ^ 2 * exp (2 * ϑ * ‖R ξ‖ ^ 2) ∂stdGaussian E ≤ Z * (7 / 4 * y ^ 2) :=
      (mul_le_mul_of_nonneg_left m2 LX).trans ((le_of_eq (by ring)).trans (up (show 0 ≤ 7 / 4 * y ^ 2 by positivity) LXX))
    have t4 : Λ * X * ∫ ξ, ‖R ξ‖ * exp (2 * ϑ * ‖R ξ‖ ^ 2) ∂stdGaussian E ≤ Z * y :=
      (mul_le_mul_of_nonneg_left m1 LX).trans ((le_of_eq (by ring)).trans (up y0 LXX))
    have n := mul_le_mul_of_nonneg_left (num_good x0 y0) Z0
    refine le_trans (b := √2 * 2 * (1 / 6 * (Z * x ^ 3) + 1 / 6 * (Z * (7 / 3 * y ^ 3)) + 1 / 2 * (x * (Z * (7 / 4 * y ^ 2))) +
      1 / 2 * (x ^ 2 * (Z * y)) + 1 / 2 * (y ^ 2 * (Z * y)))) ?_ ((le_of_eq (by ring)).trans n)
    gcongr
  · -- the crude bound
    push Not at c
    rw [hy2] at c
    refine (one_c P hφ a G0 hG LX hGs k1).trans ?_
    rw [pull1, integral_const_mul, ← hA, ← hx, hy2]
    have t1 : x * (Λ * X * A) ≤ Z * x := up x0 LXA
    have t2 : x * (Λ * X) ≤ Z * x := up x0 LX1
    have t3 : x ^ 2 * (Λ * X) ≤ Z * x ^ 2 := up (sq_nonneg x) LX1
    have t4 : Λ * X * ∫ ξ, ‖R ξ‖ * exp (2 * ϑ * ‖R ξ‖ ^ 2) ∂stdGaussian E ≤ Z * y :=
      (mul_le_mul_of_nonneg_left m1 LX).trans ((le_of_eq (by ring)).trans (up y0 LXX))
    have t5 : y ^ 2 * (Λ * X) ≤ Z * y ^ 2 := up (sq_nonneg y) LX1
    have n := mul_le_mul_of_nonneg_left (num_bad x0 y0 c.le) Z0
    linarith

end one

variable {β : Type*} [Fintype β] {p : β → ℝ} {Kb Rb : β → E →L[ℝ] E} {a : β → E} {N : E →L[ℝ] E} {φ : E → ℝ} {B Λ ϑ ε : ℝ}

/-- **The mixture lemma.** `N` is the mean of `a aᵀ - (1 - K²)`. The case `ϑ = 0`, `ε = 0` is that of a Lipschitz function. -/
theorem mix_w (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (P : ∀ b, Rt (Kb b) (Rb b)) (mean : ∑ b, p b • a b = 0)
    (hN : ∀ u, N u = ∑ b, p b • (⟪a b, u⟫ • a b - Rb b (Rb b u))) (cφ : Continuous φ) (hB : ∀ x, |φ x| ≤ B) (Λ0 : 0 ≤ Λ) (θ0 : 0 ≤ ϑ)
    (θ1 : 32 * ϑ ≤ 1) (hW : ∀ y z, |φ y - φ z| ≤ ‖y - z‖ * (Λ * exp (ϑ / 2 * ‖z‖ ^ 2)))
    (hε : ∀ b, ϑ + (8 * ϑ * Module.finrank ℝ E + 2 * ϑ * ‖a b‖ ^ 2) ≤ ε) :
    |∑ b, p b * ∫ u, φ (Kb b u + a b) ∂stdGaussian E - ∫ u, φ u ∂stdGaussian E| ≤
      Λ * exp ε * (1 / 2 * √(hs N) + ∑ b, p b * (9 / 4 * ‖a b‖ ^ 3 + 45 / 8 * √(hs (Rb b)) ^ 3)) := by
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  obtain ⟨b₀⟩ : Nonempty β := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at p1
  have ε4 : ϑ + 4 * ϑ * Module.finrank ℝ E ≤ ε := by
    have := hε b₀
    nlinarith [mul_nonneg θ0 D0, mul_nonneg θ0 (sq_nonneg ‖a b₀‖)]
  have V2 : ∀ u : E, (Λ * exp ϑ * exp (ϑ * ‖u‖ ^ 2)) ^ 2 = (Λ * exp ϑ) ^ 2 * exp (2 * ϑ * ‖u‖ ^ 2) := fun u => by
    have e : exp (ϑ * ‖u‖ ^ 2) ^ 2 = exp (2 * ϑ * ‖u‖ ^ 2) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, e]
  obtain ⟨i, b⟩ := gexp (E := E) (t := 2 * ϑ) (by linarith) (by linarith)
  have h := mix_env (W := fun z => Λ * exp (ϑ / 2 * ‖z‖ ^ 2)) (V := fun z => Λ * exp ϑ * exp (ϑ * ‖z‖ ^ 2)) (Gs := Λ * exp ε)
    (e := fun b => Λ * exp ε * (9 / 4 * ‖a b‖ ^ 3 + 45 / 8 * √(hs (Rb b)) ^ 3)) p0 p1 P mean hN cφ hB hW one_pos (fun x => by positivity)
    (fun x t ht => by
      rw [mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) Λ0
      have h1 : ‖x - t‖ ≤ ‖x‖ + 1 := (norm_sub_le _ _).trans (by linarith)
      have h2 : ‖x - t‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 := by nlinarith [norm_nonneg (x - t), norm_nonneg x, sq_nonneg (‖x‖ - 1)]
      nlinarith [mul_le_mul_of_nonneg_left h2 θ0]) (by positivity) (by simp only [V2]; exact i.const_mul _)
    (by
      simp only [V2]
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
      rw [mul_pow, mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      refine exp_le_exp.mpr ?_
      push_cast; nlinarith)
    (fun ψ hT hψ b => by
      refine (one_w (P b) θ0 θ1 (by positivity) hT hψ (a b)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by have := hs_nonneg (Rb b); positivity)
      rw [mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hε b)) Λ0)
  refine h.trans (le_of_eq ?_)
  rw [mul_add, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun b _ => by ring

end RTS.NearWgt
