import RTS.Basics.Gaussian.ChiSquareAdaptiveRun
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc

/-!
# Bochner's theorem for a real even function (paper: `thm:omega-L`(ii))

The spectral measure is a limit of Fejér sums on intervals of growing length. Its second and fourth
moments follow from the behaviour of the autocorrelation at zero lag.
-/

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology ENNReal

namespace RTS.FlowBochner

/-- A real even positive definite function of time. -/
structure PosDef (C : ℝ → ℝ) : Prop where
  even : ∀ t, C (-t) = C t
  nonneg : ∀ (N : ℕ) (h : ℝ) (a : ℕ → ℝ),
    0 ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, a j * a k * C (((j : ℤ) - k : ℤ) * h)

theorem int_cos (m : ℤ) : ∫ θ in (-π)..π, cos (m * θ) = if m = 0 then 2 * π else 0 := by
  split_ifs with h
  · simp [h]; ring
  · have h' : (m : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) h', integral_cos]
    simp [mul_neg, sin_int_mul_pi]

theorem int_cos_mul (m : ℤ) (n : ℕ) : ∫ θ in (-π)..π, cos (m * θ) * cos (n * θ) =
    (if m = n then π else 0) + (if m = -n then π else 0) := by
  have e : ∀ θ : ℝ, cos (m * θ) * cos (n * θ) =
      1 / 2 * cos ((m - n : ℤ) * θ) + 1 / 2 * cos ((m + n : ℤ) * θ) := fun θ => by
    push_cast
    rw [sub_mul, add_mul, cos_sub, cos_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_cos, int_cos]
  have a : m - n = 0 ↔ m = n := by omega
  have b : m + n = 0 ↔ m = -n := by omega
  simp only [a, b]
  split_ifs <;> ring

/-- The Fejér sum. -/
noncomputable def fej (C : ℝ → ℝ) (h : ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
    C (((j : ℤ) - k : ℤ) * h) * cos (((j : ℤ) - k : ℤ) * θ)

variable {C : ℝ → ℝ} {h : ℝ} {N : ℕ}

theorem continuous_fej : Continuous (fej C h N) := by unfold fej; fun_prop

theorem fej_neg (θ : ℝ) : fej C h N (-θ) = fej C h N θ := by
  unfold fej; simp only [mul_neg, cos_neg]

theorem fej_nonneg (hC : PosDef C) (θ : ℝ) : 0 ≤ fej C h N θ := by
  refine mul_nonneg (by positivity) ?_
  have := add_nonneg (hC.nonneg N h fun j => cos (j * θ)) (hC.nonneg N h fun j => sin (j * θ))
  rw [← Finset.sum_add_distrib] at this
  refine this.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : cos ((((j : ℤ) - k : ℤ) : ℝ) * θ) = cos (j * θ) * cos (k * θ) + sin (j * θ) * sin (k * θ) := by
    push_cast; rw [sub_mul, cos_sub]
  rw [this]; ring

theorem count (N n : ℕ) : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
    (if ((j : ℤ) - k : ℤ) = n then (1 : ℝ) else 0) = (N - n : ℕ) := by
  rw [Finset.sum_comm]
  have : ∀ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (if ((j : ℤ) - k : ℤ) = n then (1 : ℝ) else 0) = if k + n < N then 1 else 0 := fun k _ => by
    have e : ∀ j : ℕ, ((j : ℤ) - k : ℤ) = n ↔ k + n = j := fun j => by omega
    simp only [e, Finset.sum_ite_eq, Finset.mem_range]
  rw [Finset.sum_congr rfl this, Finset.sum_boole]
  congr 1
  have : {k ∈ Finset.range N | k + n < N} = Finset.range (N - n) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

theorem count' (N n : ℕ) : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
    (if ((j : ℤ) - k : ℤ) = -n then (1 : ℝ) else 0) = (N - n : ℕ) := by
  rw [← count N n, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have : ((k : ℤ) - j : ℤ) = -n ↔ ((j : ℤ) - k : ℤ) = n := by omega
  simp only [this]

/-- The Fourier coefficients of the Fejér sum. -/
theorem fej_int (hC : PosDef C) (n : ℕ) :
    ∫ θ in (-π)..π, fej C h N θ * cos (n * θ) = 2 * π * ((N - n : ℕ) / N) * C (n * h) := by
  have e : ∀ θ, fej C h N θ * cos (n * θ) = (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      C (((j : ℤ) - k : ℤ) * h) * (cos (((j : ℤ) - k : ℤ) * θ) * cos (n * θ)) := fun θ => by
    unfold fej
    rw [mul_assoc, Finset.sum_mul]
    simp_rw [Finset.sum_mul, mul_assoc]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun j _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _]
  have e2 : ∀ j ∈ Finset.range N, ∫ θ in (-π)..π, ∑ k ∈ Finset.range N,
      C (((j : ℤ) - k : ℤ) * h) * (cos (((j : ℤ) - k : ℤ) * θ) * cos (n * θ)) =
      ∑ k ∈ Finset.range N, (π * C (n * h)) * ((if ((j : ℤ) - k : ℤ) = n then (1 : ℝ) else 0) +
        (if ((j : ℤ) - k : ℤ) = -n then (1 : ℝ) else 0)) := fun j _ => by
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, int_cos_mul]
    have h1 : ((j : ℤ) - k : ℤ) = n → C (((j : ℤ) - k : ℤ) * h) = C (n * h) := fun h => by
      rw [h]; push_cast; rfl
    have h2 : ((j : ℤ) - k : ℤ) = -n → C (((j : ℤ) - k : ℤ) * h) = C (n * h) := fun h => by
      rw [h]; push_cast; rw [neg_mul, hC.even]
    by_cases a : ((j : ℤ) - k : ℤ) = n
    · rw [h1 a]; split_ifs <;> ring
    · by_cases b : ((j : ℤ) - k : ℤ) = -n
      · rw [h2 b]; split_ifs <;> ring
      · simp [a, b]
  rw [Finset.sum_congr rfl e2]
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [count, count']
  ring

theorem fej_sin (x : ℝ) : ∫ θ in (-π)..π, fej C h N θ * sin (x * θ) = 0 := by
  have := intervalIntegral.integral_comp_neg (a := -π) (b := π) fun θ => fej C h N θ * sin (x * θ)
  simp only [fej_neg, mul_neg, sin_neg, neg_neg, intervalIntegral.integral_neg] at this
  linarith

/-- The probability measure with the Fejér density on `(-π, π]`. -/
noncomputable def fm (C : ℝ → ℝ) (h : ℝ) (N : ℕ) : Measure ℝ :=
  (volume.restrict (Ioc (-π) π)).withDensity fun θ => ENNReal.ofReal (fej C h N θ / (2 * π))

theorem fm_integral (hC : PosDef C) {g : ℝ → ℝ} :
    ∫ θ, g θ ∂fm C h N = (2 * π)⁻¹ * ∫ θ in (-π)..π, fej C h N θ * g θ := by
  rw [fm, integral_withDensity_eq_integral_toReal_smul
    (by have := continuous_fej (C := C) (h := h) (N := N); fun_prop) (by simp),
    intervalIntegral.integral_of_le (by linarith [pi_pos]), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (fej_nonneg hC θ) (by positivity))]
  ring

theorem fm_cos (hC : PosDef C) (n : ℕ) :
    ∫ θ, cos (n * θ) ∂fm C h N = ((N - n : ℕ) / N) * C (n * h) := by
  rw [fm_integral hC, fej_int hC]; field_simp

theorem fm_prob (hC : PosDef C) (h0 : C 0 = 1) (hN : 1 ≤ N) : IsProbabilityMeasure (fm C h N) := by
  constructor
  have i : IntegrableOn (fun θ => fej C h N θ / (2 * π)) (Ioc (-π) π) :=
    ((continuous_fej.div_const _).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  rw [fm, withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal i
    (.of_forall fun θ => div_nonneg (fej_nonneg hC θ) (by positivity)),
    ← intervalIntegral.integral_of_le (by linarith [pi_pos]), intervalIntegral.integral_div]
  have := fej_int (h := h) (N := N) hC 0
  simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one, h0, Nat.sub_zero] at this
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [this, div_self hN', mul_one, div_self (by positivity), ENNReal.ofReal_one]

theorem fm_supp : ∀ᵐ θ ∂fm C h N, |θ| ≤ π := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact abs_le.mpr ⟨hθ.1.le, hθ.2⟩

/-- Two frequencies at distance at most one give integrals that differ by at most a one-step term. -/
theorem fm_near (hC : PosDef C) (h0 : C 0 = 1) (hN : 1 ≤ N) {x y : ℝ} (hxy : |x - y| ≤ 1) :
    |∫ θ, cos (x * θ) ∂fm C h N - ∫ θ, cos (y * θ) ∂fm C h N| ≤
      √(2 * (1 - ((N - 1 : ℕ) / N) * C h)) := by
  haveI := fm_prob (h := h) hC h0 hN
  have ic : ∀ x : ℝ, Integrable (fun θ => cos (x * θ)) (fm C h N) := fun x =>
    Integrable.of_bound (C := 1) (by fun_prop) (.of_forall fun ω => abs_cos_le_one _)
  have m : MemLp (fun θ => 2 * sin (θ / 2)) 2 (fm C h N) :=
    MemLp.of_bound (by fun_prop) 2 (.of_forall fun θ => by
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_two]
      linarith [abs_sin_le_one (θ / 2)])
  have e : ∫ θ, (2 * sin (θ / 2)) ^ 2 ∂fm C h N = 2 * (1 - ((N - 1 : ℕ) / N) * C h) := by
    have e1 : ∀ θ : ℝ, (2 * sin (θ / 2)) ^ 2 = 2 - 2 * cos ((1 : ℕ) * θ) := fun θ => by
      have := cos_two_mul (θ / 2)
      have h2 := sin_sq_add_cos_sq (θ / 2)
      rw [mul_div_cancel₀ θ two_ne_zero] at this
      push_cast; rw [one_mul]; linear_combination 4 * h2 + 2 * this
    simp_rw [e1]
    rw [integral_sub (integrable_const _) ((ic _).const_mul 2), integral_const_mul, fm_cos hC]
    simp; ring
  rw [← e, ← integral_sub (ic x) (ic y)]
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (integral_abs_le_sqrt m))
  refine integral_mono_ae ((ic x).sub (ic y)).abs (m.integrable one_le_two).abs ?_
  filter_upwards [fm_supp] with θ hθ
  rw [cos_sub_cos, abs_mul, abs_mul, abs_mul, abs_neg, abs_two]
  have a : |(x * θ - y * θ) / 2| ≤ |θ / 2| := by
    rw [← sub_mul, mul_div_assoc, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hxy
  have b : |θ / 2| ≤ π / 2 := by rw [abs_div, abs_two]; linarith
  have c : |sin ((x * θ - y * θ) / 2)| ≤ |sin (θ / 2)| := by
    rw [abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos]),
      abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos])]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg ((x * θ - y * θ) / 2), pi_pos]) b a
  calc 2 * |sin ((x * θ + y * θ) / 2)| * |sin ((x * θ - y * θ) / 2)|
      ≤ 2 * 1 * |sin (θ / 2)| := by gcongr; exact abs_sin_le_one _
    _ = _ := by ring

/-- The characteristic function of a probability measure on the line in real form. -/
theorem charFun_real (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    charFun ν t = ((∫ ω, cos (t * ω) ∂ν : ℝ) : ℂ) + ((∫ ω, sin (t * ω) ∂ν : ℝ) : ℂ) * Complex.I := by
  have ic : Integrable (fun ω => cos (t * ω)) ν :=
    Integrable.of_bound (C := 1) (by fun_prop) (.of_forall fun ω => abs_cos_le_one _)
  have is : Integrable (fun ω => sin (t * ω)) ν :=
    Integrable.of_bound (C := 1) (by fun_prop) (.of_forall fun ω => abs_sin_le_one _)
  have key : ∀ ω : ℝ, Complex.exp (t * ω * Complex.I) =
      ((cos (t * ω) : ℝ) : ℂ) + ((sin (t * ω) : ℝ) : ℂ) * Complex.I := fun ω => by
    rw [Complex.exp_mul_I]; push_cast; rfl
  have ic' : Integrable (fun ω => ((cos (t * ω) : ℝ) : ℂ)) ν := ic.ofReal
  have is' : Integrable (fun ω => ((sin (t * ω) : ℝ) : ℂ) * Complex.I) ν := is.ofReal.mul_const _
  rw [charFun_apply_real]
  simp_rw [key]
  rw [integral_add ic' is', integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]

/-- The Fejér measure in the frequency variable `θ / h`. -/
noncomputable def nu (C : ℝ → ℝ) (h : ℝ) (N : ℕ) : Measure ℝ := (fm C h N).map fun θ => h⁻¹ * θ

theorem nu_charFun (hC : PosDef C) (h0 : C 0 = 1) (hN : 1 ≤ N) (t : ℝ) :
    charFun (nu C h N) t = ((∫ θ, cos (t * h⁻¹ * θ) ∂fm C h N : ℝ) : ℂ) := by
  haveI := fm_prob (h := h) hC h0 hN
  haveI : IsProbabilityMeasure (nu C h N) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [charFun_real, nu, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  have : ∫ θ, sin (t * (h⁻¹ * θ)) ∂fm C h N = 0 := by
    simp_rw [← mul_assoc]
    rw [fm_integral hC, fej_sin, mul_zero]
  rw [this]; simp only [mul_assoc, Complex.ofReal_zero, zero_mul, add_zero]

/-- The characteristic functions of the Fejér measures converge to `C`. -/
theorem nu_tendsto (hC : PosDef C) (h0 : C 0 = 1) (hc : Continuous C) (t : ℝ) :
    Tendsto (fun M : ℕ => charFun (nu C ((M : ℝ) + 1)⁻¹ ((M + 1) ^ 2)) t) atTop (𝓝 (C t : ℂ)) := by
  have hN : ∀ M : ℕ, 1 ≤ (M + 1) ^ 2 := fun M => Nat.one_le_pow _ _ (by omega)
  simp_rw [fun M : ℕ => nu_charFun (h := ((M : ℝ) + 1)⁻¹) hC h0 (hN M) t]
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  have e : ∀ M : ℕ, ∫ θ, cos (t * ((M : ℝ) + 1)⁻¹⁻¹ * θ) ∂fm C ((M : ℝ) + 1)⁻¹ ((M + 1) ^ 2) =
      ∫ θ, cos (|t| * ((M : ℝ) + 1) * θ) ∂fm C ((M : ℝ) + 1)⁻¹ ((M + 1) ^ 2) := fun M => by
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp only [inv_inv]
    rw [← cos_abs (t * _ * θ), ← cos_abs (|t| * _ * θ)]
    simp only [abs_mul, abs_abs]
  simp_rw [e]
  have eC : C t = C |t| := by
    rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    exact (hC.even t).symm
  have u : Tendsto (fun M : ℕ => ((M : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ui : Tendsto (fun M : ℕ => ((M : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp u
  have cast1 : ∀ n M : ℕ, 1 - (n : ℝ) / ((M : ℝ) + 1) ^ 2 ≤
      (((M + 1) ^ 2 - n : ℕ) : ℝ) / (((M + 1) ^ 2 : ℕ) : ℝ) ∧
      (((M + 1) ^ 2 - n : ℕ) : ℝ) / (((M + 1) ^ 2 : ℕ) : ℝ) ≤ 1 := fun n M => by
    have hp : (0 : ℝ) < (((M + 1) ^ 2 : ℕ) : ℝ) := by positivity
    constructor
    · rw [le_div_iff₀ hp]
      have : (((M + 1) ^ 2 : ℕ) : ℝ) ≤ (((M + 1) ^ 2 - n : ℕ) : ℝ) + n := by
        exact_mod_cast Nat.sub_le_iff_le_add.mp le_rfl
      have q : (((M + 1) ^ 2 : ℕ) : ℝ) = ((M : ℝ) + 1) ^ 2 := by push_cast; ring
      rw [q] at this ⊢
      have : (1 - (n : ℝ) / ((M : ℝ) + 1) ^ 2) * ((M : ℝ) + 1) ^ 2 = ((M : ℝ) + 1) ^ 2 - n := by
        field_simp
      linarith
    · rw [div_le_one hp]; exact_mod_cast Nat.sub_le _ _
  -- the Fourier coefficient at the integer below `|t| (M + 1)`
  have n1 : Tendsto (fun M : ℕ => (⌊|t| * ((M : ℝ) + 1)⌋₊ : ℝ) * ((M : ℝ) + 1)⁻¹) atTop (𝓝 |t|) := by
    have := (tendsto_nat_floor_mul_div_atTop (abs_nonneg t)).comp u
    exact this.congr fun M => by simp [div_eq_mul_inv]
  have n2 : Tendsto (fun M : ℕ => (((M + 1) ^ 2 - ⌊|t| * ((M : ℝ) + 1)⌋₊ : ℕ) : ℝ) /
      (((M + 1) ^ 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun M : ℕ => 1 - |t| * ((M : ℝ) + 1)⁻¹)
      (by simpa using tendsto_const_nhds.sub (ui.const_mul |t|)) tendsto_const_nhds
      (fun M => ?_) fun M => (cast1 _ M).2
    refine le_trans ?_ (cast1 _ M).1
    have : (⌊|t| * ((M : ℝ) + 1)⌋₊ : ℝ) ≤ |t| * ((M : ℝ) + 1) := Nat.floor_le (by positivity)
    have : (⌊|t| * ((M : ℝ) + 1)⌋₊ : ℝ) / ((M : ℝ) + 1) ^ 2 ≤ |t| * ((M : ℝ) + 1)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      refine this.trans_eq ?_
      field_simp
    linarith
  have n3 : Tendsto (fun M : ℕ => (((M + 1) ^ 2 - 1 : ℕ) : ℝ) / (((M + 1) ^ 2 : ℕ) : ℝ))
      atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun M : ℕ => 1 - (((M : ℝ) + 1)⁻¹) ^ 2)
      (by simpa using tendsto_const_nhds.sub (ui.pow 2)) tendsto_const_nhds
      (fun M => ?_) fun M => (cast1 _ M).2
    refine le_trans (le_of_eq ?_) (cast1 _ M).1
    simp [inv_pow]
  have lim : Tendsto (fun M : ℕ => ∫ θ, cos (⌊|t| * ((M : ℝ) + 1)⌋₊ * θ)
      ∂fm C ((M : ℝ) + 1)⁻¹ ((M + 1) ^ 2)) atTop (𝓝 (C |t|)) := by
    simp_rw [fun M : ℕ => fm_cos (h := ((M : ℝ) + 1)⁻¹) (N := (M + 1) ^ 2) hC
      ⌊|t| * ((M : ℝ) + 1)⌋₊]
    simpa using n2.mul ((hc.tendsto _).comp n1)
  have err : Tendsto (fun M : ℕ => √(2 * (1 - ((((M + 1) ^ 2 - 1 : ℕ) : ℝ) /
      (((M + 1) ^ 2 : ℕ) : ℝ)) * C ((M : ℝ) + 1)⁻¹))) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).sub (n3.mul ((hc.tendsto _).comp ui))).const_mul 2
    simpa [h0] using this.sqrt
  rw [eC]
  refine tendsto_of_tendsto_of_dist lim ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun M => ?_) err
  rw [dist_comm, Real.dist_eq]
  refine fm_near hC h0 (hN M) ?_
  have a := Nat.floor_le (by positivity : 0 ≤ |t| * ((M : ℝ) + 1))
  have b := Nat.lt_floor_add_one (|t| * ((M : ℝ) + 1))
  rw [abs_le]; constructor <;> linarith

/-- **Bochner's theorem** on the line for a real even function: a continuous positive definite `C`
with `C 0 = 1` is the characteristic function of a probability measure. -/
theorem bochner (hC : PosDef C) (h0 : C 0 = 1) (hc : Continuous C) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ t, charFun ν t = C t := by
  have hN : ∀ M : ℕ, 1 ≤ (M + 1) ^ 2 := fun M => Nat.one_le_pow _ _ (by omega)
  have hp : ∀ M : ℕ, IsProbabilityMeasure (nu C ((M : ℝ) + 1)⁻¹ ((M + 1) ^ 2)) := fun M => by
    haveI := fm_prob (h := ((M : ℝ) + 1)⁻¹) hC h0 (hN M)
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let μ : ℕ → ProbabilityMeasure ℝ := fun M => ⟨_, hp M⟩
  have lim : ∀ t, Tendsto (fun M => charFun (μ M : Measure ℝ) t) atTop (𝓝 (C t : ℂ)) :=
    nu_tendsto hC h0 hc
  have tight : IsTightMeasureSet (Set.range fun M => (μ M : Measure ℝ)) :=
    isTightMeasureSet_of_tendsto_charFun (f := fun t => (C t : ℂ))
      (Complex.continuous_ofReal.comp hc).continuousAt lim
  have cpt : IsCompact (closure (Set.range μ)) := isCompact_closure_of_isTightMeasureSet (by
    convert tight using 1
    ext x; simp)
  obtain ⟨ν, -, φ, hφ, hν⟩ := cpt.tendsto_subseq fun n => subset_closure (mem_range_self n)
  refine ⟨ν, inferInstance, fun t => tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hν t) ((lim t).comp hφ.tendsto_atTop)⟩

/-- The measure of `bochner` is symmetric and represents `C` as a cosine transform. -/
theorem spectral (hC : PosDef C) (h0 : C 0 = 1) (hc : Continuous C) :
    ∃! ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν.map (fun ω => -ω) = ν ∧
      ∀ t, ∫ ω, cos (ω * t) ∂ν = C t := by
  have real : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → (∀ t, charFun ν t = C t) →
      ∀ t, ∫ ω, cos (ω * t) ∂ν = C t := fun ν hν h t => by
    have := congrArg Complex.re (h t)
    rw [charFun_real] at this
    simpa [mul_comm] using this
  have symm : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν.map (fun ω => -ω) = ν →
      ∀ t, ∫ ω, sin (t * ω) ∂ν = 0 := fun ν hν h t => by
    have : ∫ ω, sin (t * ω) ∂ν = ∫ ω, sin (t * -ω) ∂ν := by
      conv_lhs => rw [← h]
      rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [mul_neg, sin_neg, integral_neg] at this
    linarith
  obtain ⟨ν, hν, e⟩ := bochner hC h0 hc
  refine ⟨ν, ⟨hν, ?_, real ν hν e⟩, fun ν' ⟨hν', s', c'⟩ => ?_⟩
  · haveI : IsProbabilityMeasure (ν.map fun ω => -ω) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have a := e (-t)
    rw [hC.even] at a
    rw [e, ← a, charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    simp
  · refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [e, charFun_real, symm ν' hν' s', ← c' t]
    simp [mul_comm]

/-- Increasing-limit argument for a moment: Fatou gives integrability, domination the value. -/
theorem moment_of_tendsto {ν : Measure ℝ} {g : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {m : ℝ}
    (hg : ∀ n, Integrable (g n) ν) (mG : Measurable G) (h0 : ∀ n ω, 0 ≤ g n ω)
    (hle : ∀ n ω, g n ω ≤ G ω) (hG : ∀ ω, Tendsto (fun n => g n ω) atTop (𝓝 (G ω)))
    (hm : Tendsto (fun n => ∫ ω, g n ω ∂ν) atTop (𝓝 m)) :
    Integrable G ν ∧ ∫ ω, G ω ∂ν = m := by
  have G0 : ∀ ω, 0 ≤ G ω := fun ω => (h0 0 ω).trans (hle 0 ω)
  have fat : ∫⁻ ω, ENNReal.ofReal (G ω) ∂ν ≤ ENNReal.ofReal m := by
    have e : ∀ ω, ENNReal.ofReal (G ω) = liminf (fun n => ENNReal.ofReal (g n ω)) atTop := fun ω =>
      ((ENNReal.continuous_ofReal.tendsto _).comp (hG ω)).liminf_eq.symm
    simp_rw [e]
    refine (lintegral_liminf_le' fun n => (hg n).aestronglyMeasurable.aemeasurable.ennreal_ofReal).trans
      (le_of_eq ?_)
    have e2 : ∀ n, ∫⁻ ω, ENNReal.ofReal (g n ω) ∂ν = ENNReal.ofReal (∫ ω, g n ω ∂ν) := fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hg n) (.of_forall (h0 n))).symm
    simp_rw [e2]
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hm).liminf_eq
  have iG : Integrable G ν := by
    refine ⟨mG.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall G0)]
    exact fat.trans_lt ENNReal.ofReal_lt_top
  refine ⟨iG, tendsto_nhds_unique (tendsto_integral_of_dominated_convergence G
    (fun n => (hg n).aestronglyMeasurable) iG (fun n => .of_forall fun ω => ?_) (.of_forall hG)) hm⟩
  rw [norm_eq_abs, abs_of_nonneg (h0 n ω)]; exact hle n ω

/-- The scaled sine `2 sin(ω t / 2) / t`. -/
theorem sinc_facts (t ω : ℝ) (ht : t ≠ 0) :
    (ω * sinc (ω * t / 2)) ^ 2 = 2 * (1 - cos (ω * t)) / t ^ 2 ∧
      (ω * sinc (ω * t / 2)) ^ 4 = (6 - 8 * cos (ω * t) + 2 * cos (ω * (2 * t))) / t ^ 4 := by
  have a : (ω * sinc (ω * t / 2)) ^ 2 = 2 * (1 - cos (ω * t)) / t ^ 2 := by
    rcases eq_or_ne ω 0 with rfl | h
    · simp
    · have h2 : ω * t / 2 ≠ 0 := by positivity
      rw [sinc_of_ne_zero h2]
      have := cos_two_mul (ω * t / 2)
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at this
      have h3 := sin_sq_add_cos_sq (ω * t / 2)
      field_simp
      linear_combination 2 * h3 + this
  refine ⟨a, ?_⟩
  have := cos_two_mul (ω * t)
  rw [show (ω * sinc (ω * t / 2)) ^ 4 = ((ω * sinc (ω * t / 2)) ^ 2) ^ 2 by ring, a,
    show ω * (2 * t) = 2 * (ω * t) by ring, this]
  field_simp; ring

theorem abs_scaled_le (t ω : ℝ) : |ω * sinc (ω * t / 2)| ≤ |ω| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_le_one _)

theorem tendsto_scaled (ω : ℝ) :
    Tendsto (fun n : ℕ => ω * sinc (ω * ((n : ℝ) + 1)⁻¹ / 2)) atTop (𝓝 ω) := by
  have u : Tendsto (fun M : ℕ => ((M : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have c : Continuous fun t : ℝ => ω * sinc (ω * t / 2) := by
    have := continuous_sinc; fun_prop
  have := (c.tendsto 0).comp u
  simp only [mul_zero, zero_div, sinc_zero, mul_one] at this
  exact this

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem integrable_cos_mul (t : ℝ) : Integrable (fun ω => cos (ω * t)) ν :=
  Integrable.of_bound (C := 1) (by fun_prop) (.of_forall fun ω => abs_cos_le_one _)

/-- The second moment from the curvature of the cosine transform at zero. -/
theorem second_moment (hν : ∀ t, ∫ ω, cos (ω * t) ∂ν = C t) {m : ℝ}
    (hm : Tendsto (fun n : ℕ => 2 * (1 - C ((n : ℝ) + 1)⁻¹) / (((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 m)) :
    Integrable (fun ω : ℝ => ω ^ 2) ν ∧ ∫ ω, ω ^ 2 ∂ν = m := by
  have ne : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≠ 0 := fun n => by positivity
  have e : ∀ n : ℕ, (fun ω => (ω * sinc (ω * ((n : ℝ) + 1)⁻¹ / 2)) ^ 2) =
      fun ω => 2 * (1 - cos (ω * ((n : ℝ) + 1)⁻¹)) / (((n : ℝ) + 1)⁻¹) ^ 2 := fun n =>
    funext fun ω => (sinc_facts _ ω (ne n)).1
  refine moment_of_tendsto (g := fun n ω => (ω * sinc (ω * ((n : ℝ) + 1)⁻¹ / 2)) ^ 2)
    (fun n => ?_) (by fun_prop) (fun n ω => sq_nonneg _) (fun n ω => sq_le_sq.mpr (abs_scaled_le _ ω))
    (fun ω => (tendsto_scaled ω).pow 2) (hm.congr fun n => ?_)
  · simp only [e]
    exact (((integrable_const _).sub (integrable_cos_mul _)).const_mul 2).div_const _
  · simp only [e]
    rw [integral_div, integral_const_mul, integral_sub (integrable_const _) (integrable_cos_mul _), hν]
    simp

/-- The fourth moment from the fourth difference of the cosine transform at zero. -/
theorem fourth_moment (hν : ∀ t, ∫ ω, cos (ω * t) ∂ν = C t) {m : ℝ}
    (hm : Tendsto (fun n : ℕ => (6 - 8 * C ((n : ℝ) + 1)⁻¹ + 2 * C (2 * ((n : ℝ) + 1)⁻¹)) /
      (((n : ℝ) + 1)⁻¹) ^ 4) atTop (𝓝 m)) :
    Integrable (fun ω : ℝ => ω ^ 4) ν ∧ ∫ ω, ω ^ 4 ∂ν = m := by
  have ne : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≠ 0 := fun n => by positivity
  have e : ∀ n : ℕ, (fun ω => (ω * sinc (ω * ((n : ℝ) + 1)⁻¹ / 2)) ^ 4) =
      fun ω => (6 - 8 * cos (ω * ((n : ℝ) + 1)⁻¹) + 2 * cos (ω * (2 * ((n : ℝ) + 1)⁻¹))) /
        (((n : ℝ) + 1)⁻¹) ^ 4 := fun n => funext fun ω => (sinc_facts _ ω (ne n)).2
  have i : ∀ t : ℝ, Integrable (fun ω => 6 - 8 * cos (ω * t)) ν := fun t =>
    (integrable_const _).sub ((integrable_cos_mul t).const_mul 8)
  refine moment_of_tendsto (g := fun n ω => (ω * sinc (ω * ((n : ℝ) + 1)⁻¹ / 2)) ^ 4)
    (fun n => ?_) (by fun_prop) (fun n ω => by positivity) (fun n ω => ?_)
    (fun ω => (tendsto_scaled ω).pow 4) (hm.congr fun n => ?_)
  · simp only [e]
    exact ((i _).add ((integrable_cos_mul _).const_mul 2)).div_const _
  · have := pow_le_pow_left₀ (abs_nonneg _) (abs_scaled_le ((n : ℝ) + 1)⁻¹ ω) 4
    rwa [Even.pow_abs (by decide), Even.pow_abs (by decide)] at this
  · simp only [e]
    rw [integral_div, integral_add (i _) ((integrable_cos_mul _).const_mul 2),
      integral_sub (integrable_const _) ((integrable_cos_mul _).const_mul 8), integral_const_mul,
      integral_const_mul, hν, hν]
    simp

end RTS.FlowBochner
