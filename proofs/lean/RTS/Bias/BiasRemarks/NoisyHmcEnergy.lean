import RTS.Bias.AveragedStep.NoisyKickMeanContinued
import RTS.Bias.ReferenceSamplers.NoisyHmcSmallStep

/-!
# Noisy HMC: energy along a trajectory (paper: `sec:weak`)

* `energy_growth`: on the standard Gaussian the mean of `|x|² + χ² |p|²`, which the clean steps conserve, grows by `σ² h² D`
  per step.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace

namespace RTS.TextNoiseHmc

open Reference AvgMean AvgGauss

/-! ### Energy -/

section energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem m_lin (a : E) : HasMean (fun ζ : E => ⟪a, ζ⟫) 0 := by
  have i : Integrable (fun ζ : E => ⟪a, ζ⟫) (stdGaussian E) :=
    integrable_poly (by fun_prop) (B := ‖a‖) (k := 1) fun ζ => by
      have := abs_real_inner_le_norm a ζ
      nlinarith [norm_nonneg ζ, norm_nonneg a]
  refine ⟨i, ?_⟩
  have h := AvgGauss.integral_neg fun ζ : E => ⟪a, ζ⟫
  simp only [inner_neg_right, MeasureTheory.integral_neg] at h
  linarith

/-- Mean square of a shifted Gaussian vector. -/
theorem m_shift (a : E) (c : ℝ) : HasMean (fun ζ : E => ‖a + c • ζ‖ ^ 2) (‖a‖ ^ 2 + c ^ 2 * Module.finrank ℝ E) := by
  have h := (((m_lin a).mul (2 * c)).add ((m_norm (E := E)).mul (c ^ 2)))
  have k : HasMean (fun _ : E => ‖a‖ ^ 2) (‖a‖ ^ 2) := ⟨integrable_const _, by simp⟩
  refine (k.add h).congr (fun ζ => ?_) (by ring)
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring

theorem m_comb {n : ℕ} (a : E) (r : Fin n → ℝ) :
    Integrable (fun ζ : Fin n → E => ‖a + ∑ i, r i • ζ i‖ ^ 2) (Measure.pi fun _ => stdGaussian E) ∧
    ∫ ζ, ‖a + ∑ i, r i • ζ i‖ ^ 2 ∂(Measure.pi fun _ : Fin n => stdGaussian E) =
      ‖a‖ ^ 2 + (∑ i, r i ^ 2) * Module.finrank ℝ E := by
  have hc : √(∑ i, r i ^ 2) ^ 2 = ∑ i, r i ^ 2 := sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)
  have m1 : Measurable fun ζ : Fin n → E => ∑ i, r i • ζ i := by fun_prop
  have g := gauss_sum (E := E) r hc
  have m := m_shift a √(∑ i, r i ^ 2)
  have i2 : Integrable (fun y : E => ‖a + y‖ ^ 2) (gauss E √(∑ i, r i ^ 2)) := by
    rw [gauss, integrable_map_measure (by fun_prop) (by fun_prop)]; exact m.int
  constructor
  · rw [← g] at i2
    exact (integrable_map_measure (by fun_prop) m1.aemeasurable).mp i2
  · rw [← hc, ← m.eq]
    have h1 := integral_map (μ := Measure.pi fun _ : Fin n => stdGaussian E) m1.aemeasurable
      (f := fun y : E => ‖a + y‖ ^ 2) (by fun_prop)
    rw [← h1, g, gauss, integral_map (by fun_prop) (by fun_prop)]

variable {h φ χ : ℝ}

/-- **Linear energy growth** (`sec:weak`): along `K` noisy leapfrog steps on `N(0, I)` the mean of `|x|² + χ² |p|²`, `χ² = 1
- h²/4`, grows by `σ² h² D` per step. The clean steps conserve this quadratic form. -/
theorem energy_growth (hs : sin (φ / 2) = h / 2) (hc : cos (φ / 2) = χ) (σ : ℝ) (x p : E) (K : ℕ) :
    ∫ ζ, (‖(leap h σ x p (fun k => if hk : k < K then ζ ⟨k, hk⟩ else 0) K).1‖ ^ 2 +
        ‖χ • (leap h σ x p (fun k => if hk : k < K then ζ ⟨k, hk⟩ else 0) K).2‖ ^ 2)
          ∂(Measure.pi fun _ : Fin K => stdGaussian E) =
      ‖x‖ ^ 2 + ‖χ • p‖ ^ 2 + K * (σ ^ 2 * h ^ 2 * Module.finrank ℝ E) := by
  have e1 : ∀ ζ : Fin K → E, (leap h σ x p (fun k => if hk : k < K then ζ ⟨k, hk⟩ else 0) K).1 =
      (cos (K * φ) • x + (χ * sin (K * φ)) • p) + ∑ i : Fin K, (σ * h * sin ((K - (i : ℕ) - 1 / 2 : ℝ) * φ)) • ζ i := fun ζ => by
    rw [(leap_eq hs hc σ x p _ K).1, Finset.sum_range]; simp
  have e2 : ∀ ζ : Fin K → E, χ • (leap h σ x p (fun k => if hk : k < K then ζ ⟨k, hk⟩ else 0) K).2 =
      (-sin (K * φ) • x + (χ * cos (K * φ)) • p) +
        ∑ i : Fin K, (σ * h * cos ((K - (i : ℕ) - 1 / 2 : ℝ) * φ)) • ζ i := fun ζ => by
    rw [(leap_eq hs hc σ x p _ K).2, Finset.sum_range]; simp
  simp only [e1, e2]
  rw [integral_add (m_comb _ _).1 (m_comb _ _).1, (m_comb _ _).2, (m_comb _ _).2]
  have a : ‖cos (K * φ) • x + (χ * sin (K * φ)) • p‖ ^ 2 + ‖-sin (K * φ) • x + (χ * cos (K * φ)) • p‖ ^ 2 =
      ‖x‖ ^ 2 + ‖χ • p‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, norm_eq_abs, sq_abs, abs_neg]
    have := sin_sq_add_cos_sq (K * φ)
    linear_combination (‖x‖ ^ 2 + χ ^ 2 * ‖p‖ ^ 2) * this
  have b : ∑ i : Fin K, (σ * h * sin ((K - (i : ℕ) - 1 / 2 : ℝ) * φ)) ^ 2 +
      ∑ i : Fin K, (σ * h * cos ((K - (i : ℕ) - 1 / 2 : ℝ) * φ)) ^ 2 = K * (σ ^ 2 * h ^ 2) := by
    rw [← sum_add_distrib]
    have : ∀ i : Fin K, (σ * h * sin ((K - (i : ℕ) - 1 / 2 : ℝ) * φ)) ^ 2 +
        (σ * h * cos ((K - (i : ℕ) - 1 / 2 : ℝ) * φ)) ^ 2 = σ ^ 2 * h ^ 2 := fun i => by
      linear_combination σ ^ 2 * h ^ 2 * sin_sq_add_cos_sq ((K - (i : ℕ) - 1 / 2 : ℝ) * φ)
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination a + (Module.finrank ℝ E : ℝ) * b

end energy

end RTS.TextNoiseHmc
