import RTS.Langevin.GeneralTargets.LipschitzScoreSize
import RTS.Langevin.GeneralTargets.KickThirdOrder
import RTS.Bias.AveragedStep.GaussianSecondDifferences
import RTS.Bias.ReferenceSamplers.ConstantFrictionMoments
/-!
# Means over one normal vector (paper: `thm:langevin-general`)

`ζ` is a standard normal vector in dimension `D` and `u` a unit vector. `zmom` bounds the moments of `|ζ|²/D` without the dimension. The
quadratic part `qua u ζ` of the kick has the mean `-(D-1)/2 u`, which is the friction of the ray tracer. `qc u ζ` is the centered part
(`qc_mean`), and its mean square is at most `7 D` (`hq_int`, `qc_le`), smaller by the factor `D` than the square of the mean. `odd_mean` removes
the parts of odd order.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelNoise
open Sampler AnisoKick GelKick
open ConstFrictionMoments (HI)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- An odd function has mean zero. -/
theorem odd_mean {f : E → ℝ} (h : ∀ ξ, f (-ξ) = -f ξ) : ∫ ξ, f ξ ∂stdGaussian E = 0 := by
  have := AvgGauss.integral_neg f
  simp only [h, integral_neg] at this
  linarith

/-- Moments of `|ζ|²/D` without the dimension. -/
theorem zmom (hD : 2 ≤ Module.finrank ℝ E) (k : ℕ) : Integrable (fun ζ : E => (‖ζ‖ ^ 2 / dd) ^ k) (stdGaussian E) ∧
    ∫ ζ : E, (‖ζ‖ ^ 2 / dd) ^ k ∂stdGaussian E ≤ 2 * (k ! * 2 ^ k) := by
  have i : Integrable (fun ζ : E => (‖ζ‖ ^ 2 / dd) ^ k) (stdGaussian E) := by
    refine ((ChiMoments.integrable_norm (E := E) (2 * k)).div_const (dd ^ k)).congr (.of_forall fun ζ => ?_)
    simp only [div_pow, ← pow_mul]
  refine ⟨i, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ζ => by positivity) i.1]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (GelScore.gauss_mom hD k)

theorem hi_const (c : ℝ) : HI (stdGaussian E) (fun _ => c) c := ⟨integrable_const _, by simp⟩

theorem hi_pair (a b : E) : HI (stdGaussian E) (fun ζ => ⟪ζ, a⟫ * ⟪ζ, b⟫) ⟪a, b⟫ := by
  refine ⟨AvgGauss.integrable_poly (by fun_prop) (B := ‖a‖ * ‖b‖) (k := 2) fun u => ?_, AvgGauss.mean_pair a b⟩
  rw [abs_mul]
  have h1 := abs_real_inner_le_norm u a
  have h2 := abs_real_inner_le_norm u b
  calc _ ≤ (‖u‖ * ‖a‖) * (‖u‖ * ‖b‖) := by gcongr
    _ = ‖a‖ * ‖b‖ * ‖u‖ ^ 2 := by ring
    _ ≤ _ := by gcongr; linarith

theorem hi_two (u : Dir E) : HI (stdGaussian E) (fun ζ => ⟪ζ, (u : E)⟫ ^ 2) 1 :=
  ⟨ChiMoments.integrable_inner_sq _, by rw [SphereMoments.gauss_sq, norm_dir, one_pow]⟩

theorem hi_four (u : Dir E) : HI (stdGaussian E) (fun ζ => ⟪ζ, (u : E)⟫ ^ 4) 3 := by
  refine ⟨AvgGauss.integrable_poly (by fun_prop) (B := 1) (k := 4) fun x => ?_, by rw [SphereMoments.gauss_fourth, norm_dir]; norm_num⟩
  have h := abs_real_inner_le_norm x (u : E)
  rw [norm_dir, mul_one] at h
  rw [abs_pow, one_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 4

theorem hi_norm : HI (stdGaussian E) (fun ζ => ‖ζ‖ ^ 2) dd := ⟨ChiMoments.integrable_norm 2, SphereMoments.norm_moments.1⟩

theorem hi_norm4 : HI (stdGaussian E) (fun ζ => ‖ζ‖ ^ 4) (dd * (dd + 2)) := ⟨ChiMoments.integrable_norm 4, SphereMoments.norm_moments.2⟩

theorem hi_mix [Nontrivial E] (u : Dir E) : HI (stdGaussian E) (fun ζ => ⟪ζ, (u : E)⟫ ^ 2 * ‖ζ‖ ^ 2) (dd + 2) := by
  refine ⟨AvgGauss.integrable_poly (by fun_prop) (B := 1) (k := 4) fun x => ?_, AvgGauss.mean_sq_norm u⟩
  have h := abs_real_inner_le_norm x (u : E)
  rw [norm_dir, mul_one] at h
  have h2 : ⟪x, (u : E)⟫ ^ 2 ≤ ‖x‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [abs_of_nonneg (by positivity), one_mul]
  calc _ ≤ ‖x‖ ^ 2 * ‖x‖ ^ 2 := by gcongr
    _ = ‖x‖ ^ 4 := by ring
    _ ≤ _ := by gcongr; linarith

/-- **The centered quadratic part of the kick.** -/
noncomputable def qc (u ζ : E) : E := qua u ζ + ((dd - 1) / 2) • u

/-- **The friction.** The quadratic part of the kick has the mean `-(D-1)/2 u`. -/
theorem qc_mean (u : Dir E) (w : E) : HI (stdGaussian E) (fun ζ => ⟪w, qc (u : E) ζ⟫) 0 := by
  have h := ((((hi_two u).sub ((hi_norm (E := E)).mul (1 / 2))).add (hi_const ((dd - 1) / 2))).mul ⟪w, (u : E)⟫).sub
    ((hi_pair (u : E) w).mul (1 / 2))
  refine h.congr (fun ζ => ?_) ?_
  · simp only [qc, qua, inner_add_right, inner_sub_right, real_inner_smul_right]
    rw [real_inner_comm ζ (u : E), real_inner_comm ζ w]; ring
  · rw [real_inner_comm w (u : E)]; ring

/-- The bound for `|qc u ζ|²`. -/
noncomputable def hq (u ζ : E) : ℝ := 4 * (⟪ζ, u⟫ ^ 2 - 1) ^ 2 + (‖ζ‖ ^ 2 - dd) ^ 2 + (1 - 2 * ⟪ζ, u⟫ ^ 2 + ⟪ζ, u⟫ ^ 2 * ‖ζ‖ ^ 2) / 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem qc_le (u : Dir E) (ζ : E) : ‖qc (u : E) ζ‖ ^ 2 ≤ hq (u : E) ζ := by
  have hu := norm_dir u
  have uu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  obtain ⟨X, hX⟩ : ∃ X, X = (⟪ζ, (u : E)⟫ ^ 2 - 1) - (‖ζ‖ ^ 2 - dd) / 2 := ⟨_, rfl⟩
  have e : qc (u : E) ζ = X • (u : E) + (1 / 2 : ℝ) • ((u : E) - ⟪ζ, (u : E)⟫ • ζ) := by
    rw [qc, qua, real_inner_comm ζ (u : E), hX]; module
  have n1 : ‖(u : E) - ⟪ζ, (u : E)⟫ • ζ‖ ^ 2 = 1 - 2 * ⟪ζ, (u : E)⟫ ^ 2 + ⟪ζ, (u : E)⟫ ^ 2 * ‖ζ‖ ^ 2 := by
    rw [norm_sub_sq_real, hu, real_inner_smul_right, real_inner_comm ζ (u : E), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have n2 : ‖X • (u : E)‖ = |X| := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
  have n3 : ‖(1 / 2 : ℝ) • ((u : E) - ⟪ζ, (u : E)⟫ • ζ)‖ = 1 / 2 * ‖(u : E) - ⟪ζ, (u : E)⟫ • ζ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have t := norm_add_le (X • (u : E)) ((1 / 2 : ℝ) • ((u : E) - ⟪ζ, (u : E)⟫ • ζ))
  rw [← e, n2, n3] at t
  have h1 : ‖qc (u : E) ζ‖ ^ 2 ≤ (|X| + 1 / 2 * ‖(u : E) - ⟪ζ, (u : E)⟫ • ζ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) t 2
  have h2 := sq_nonneg (|X| - 1 / 2 * ‖(u : E) - ⟪ζ, (u : E)⟫ • ζ‖)
  have h3 : X ^ 2 ≤ 2 * (⟪ζ, (u : E)⟫ ^ 2 - 1) ^ 2 + (‖ζ‖ ^ 2 - dd) ^ 2 / 2 := by
    rw [hX]; nlinarith [sq_nonneg ((⟪ζ, (u : E)⟫ ^ 2 - 1) + (‖ζ‖ ^ 2 - dd) / 2)]
  rw [hq, ← n1]
  nlinarith [sq_abs X]

theorem hq_int (hD : 2 ≤ Module.finrank ℝ E) (u : Dir E) : Integrable (hq (u : E)) (stdGaussian E) ∧ ∫ ζ, hq (u : E) ζ ∂stdGaussian E ≤ 7 * dd := by
  have d : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h := (((((hi_four u).mul 4).add ((hi_two u).mul (-9))).add (hi_norm4 (E := E))).add ((hi_norm (E := E)).mul (-(2 * dd)))).add
    (((hi_mix u).mul (1 / 2)).add (hi_const (4 + dd ^ 2 + 1 / 2)))
  have k : HI (stdGaussian E) (hq (u : E)) (8 + 2 * dd + (dd + 1) / 2) := h.congr (fun ζ => by rw [hq]; ring) (by ring)
  exact ⟨k.1, by rw [k.2]; linarith⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem hq_nonneg (u : Dir E) (ζ : E) : 0 ≤ hq (u : E) ζ := (sq_nonneg _).trans (qc_le u ζ)

end RTS.GelNoise
