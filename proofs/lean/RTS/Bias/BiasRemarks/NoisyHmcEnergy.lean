import RTS.Bias.AveragedStep.NoisyKickMeanContinued
import RTS.Bias.ReferenceSamplers.NoisyHmcSmallStep

/-!
# Noisy HMC: energy along a trajectory and the best trajectory length (paper: `sec:weak`, `app:cost-table`)

* `kick_energy`: a noisy kick adds `h² σ² D` to the mean of `|p|²`, for every score.
* `energy_growth`: on the standard Gaussian the mean of `|x|² + χ² |p|²`, which the clean steps conserve, grows by `σ² h² D`
  per step.
* `quarter_turn`: over the angles `0 < ϑ < π` the cost `ϑ 𝓗(ϑ) max {(1 + c)/(1 - c), (1 + c²)/(1 - c²)}`, `c = cos ϑ`, is
  smallest at `ϑ = π/2` only, with the value `π²/8`.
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

/-- A noisy kick adds `h² σ² D` to the mean of `|p|²`, whatever the score `s` is (`sec:weak`). -/
theorem kick_energy (h σ : ℝ) (p s : E) :
    ∫ ζ, ‖p + h • (s + σ • ζ)‖ ^ 2 ∂stdGaussian E = ‖p + h • s‖ ^ 2 + h ^ 2 * σ ^ 2 * Module.finrank ℝ E := by
  have e : ∀ ζ : E, p + h • (s + σ • ζ) = (p + h • s) + (h * σ) • ζ := fun ζ => by module
  simp only [e]
  rw [(m_shift _ _).eq, mul_pow]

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

/-! ### The best trajectory length -/

/-- A lower bound for the arc tangent that is sharp enough at `0` and at `1`. -/
theorem arctan_gt {t : ℝ} (ht : 0 < t) : t * (6 + 4 * t ^ 2 - t ^ 4) / (6 * (1 + t ^ 2)) < arctan t := by
  have d : ∀ t : ℝ, HasDerivAt (fun t => arctan t - t * (6 + 4 * t ^ 2 - t ^ 4) / (6 * (1 + t ^ 2)))
      ((t ^ 4 + 3 * t ^ 6) / (6 * (1 + t ^ 2) ^ 2)) t := fun t => by
    have p : 6 * (1 + t ^ 2) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => t * (6 + 4 * t ^ 2 - t ^ 4)) (6 + 12 * t ^ 2 - 5 * t ^ 4) t := by
      have := (hasDerivAt_id' t).mul ((((hasDerivAt_pow 2 t).const_mul 4).const_add 6).sub (hasDerivAt_pow 4 t))
      refine this.congr_deriv ?_
      simp; ring
    have h2 : HasDerivAt (fun t : ℝ => 6 * (1 + t ^ 2)) (12 * t) t := by
      have := ((hasDerivAt_pow 2 t).const_add 1).const_mul 6
      refine this.congr_deriv ?_
      simp; ring
    refine ((hasDerivAt_arctan t).sub (h1.div h2 p)).congr_deriv ?_
    field_simp; ring
  have m : StrictMonoOn (fun t => arctan t - t * (6 + 4 * t ^ 2 - t ^ 4) / (6 * (1 + t ^ 2))) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _ => (d t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(d t).deriv]; positivity
  have h := m (Set.mem_Ici.mpr le_rfl) ht.le ht
  simp at h
  linarith

/-- The cost factor as a function of `t = tan (ϑ/2)`. -/
noncomputable def H (t : ℝ) : ℝ := arctan t * (arctan t * (1 + t ^ 2) ^ 2 - t * (1 - t ^ 2)) / t ^ 4

theorem sign_neg {t φ : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (hφ : t * (6 + 4 * t ^ 2 - t ^ 4) / (6 * (1 + t ^ 2)) < φ) :
    0 < 4 * (φ * (1 + t ^ 2)) ^ 2 - φ * (1 + t ^ 2) * (t * (5 + t ^ 2)) + t ^ 2 * (1 - t ^ 2) := by
  have h2 : t * (6 + 4 * t ^ 2 - t ^ 4) / 6 < φ * (1 + t ^ 2) := by
    rw [div_lt_iff₀ (by positivity)] at hφ ⊢; linarith
  generalize φ * (1 + t ^ 2) = ψ at h2
  have t2 : t ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  obtain ⟨ψ0, e⟩ : ∃ ψ0, ψ0 = t * (6 + 4 * t ^ 2 - t ^ 4) / 6 := ⟨_, rfl⟩
  rw [← e] at h2
  have b : t * (5 + t ^ 2) < 8 * ψ0 := by
    have : 8 * ψ0 - t * (5 + t ^ 2) = t * (3 + 13 / 3 * t ^ 2 - 4 / 3 * (t ^ 2 * t ^ 2)) := by rw [e]; ring
    have h3 : 0 < 3 + 13 / 3 * t ^ 2 - 4 / 3 * (t ^ 2 * t ^ 2) := by nlinarith [sq_nonneg (t ^ 2), sq_nonneg t]
    nlinarith [mul_pos h0 h3]
  have c : 0 ≤ 4 * ψ0 ^ 2 - ψ0 * (t * (5 + t ^ 2)) + t ^ 2 * (1 - t ^ 2) := by
    have : 4 * ψ0 ^ 2 - ψ0 * (t * (5 + t ^ 2)) + t ^ 2 * (1 - t ^ 2) = t ^ 6 * ((1 - t ^ 2) * (11 - 2 * t ^ 2)) / 18 := by
      rw [e]; ring
    rw [this]
    have h3 : 0 ≤ 1 - t ^ 2 := by linarith
    have h4 : 0 ≤ 11 - 2 * t ^ 2 := by linarith
    positivity
  nlinarith [mul_pos (sub_pos.mpr h2) (by nlinarith : 0 < 4 * (ψ + ψ0) - t * (5 + t ^ 2))]

theorem H_anti : StrictAntiOn H (Set.Ioc 0 1) := by
  have d : ∀ t : ℝ, 0 < t → HasDerivAt H (-(4 * (arctan t * (1 + t ^ 2)) ^ 2 - arctan t * (1 + t ^ 2) * (t * (5 + t ^ 2)) +
      t ^ 2 * (1 - t ^ 2)) / ((1 + t ^ 2) * t ^ 5)) t := fun t ht => by
    have p : t ^ 4 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ 2) (4 * t * (1 + t ^ 2)) t := by
      refine (((hasDerivAt_pow 2 t).const_add 1).pow 2).congr_deriv ?_
      simp; ring
    have h2 : HasDerivAt (fun t : ℝ => t * (1 - t ^ 2)) (1 - 3 * t ^ 2) t := by
      refine ((hasDerivAt_id' t).mul ((hasDerivAt_pow 2 t).const_sub 1)).congr_deriv ?_
      simp; ring
    have ha := hasDerivAt_arctan t
    refine ((ha.mul ((ha.mul h1).sub h2)).div (hasDerivAt_pow 4 t) p).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    field_simp
    push_cast
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) (fun t ht => (d t ht.1).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ioc] at ht
  rw [(d t ht.1).deriv]
  have := sign_neg ht.1 ht.2.le (arctan_gt ht.1)
  have t0 := ht.1
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem H_one : H 1 = π ^ 2 / 4 := by rw [H, arctan_one]; ring

/-- Cost of noisy HMC in units of `σ₁²/ε` as a function of the trajectory angle (`app:cost-table`). -/
noncomputable def cost (ϑ : ℝ) : ℝ :=
  ϑ * HmcSmallStep.HH ϑ * max ((1 + cos ϑ) / (1 - cos ϑ)) ((1 + cos ϑ ^ 2) / (1 - cos ϑ ^ 2))

theorem cost_half {φ : ℝ} (h0 : 0 < φ) (h1 : φ ≤ π / 4) : H (tan φ) / 2 ≤ cost (2 * φ) := by
  have hπ := pi_pos
  have s0 : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have c0 : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sc := sin_sq_add_cos_sq φ
  have e : H (tan φ) / 2 = 2 * φ * HmcSmallStep.HH (2 * φ) * ((1 + cos (2 * φ)) / (1 - cos (2 * φ))) := by
    have a1 : 1 + cos (2 * φ) = 2 * cos φ ^ 2 := by rw [cos_two_mul]; ring
    have a2 : 1 - cos (2 * φ) = 2 * sin φ ^ 2 := by rw [cos_two_mul]; linarith
    have a3 : 1 + tan φ ^ 2 = 1 / cos φ ^ 2 := by rw [tan_eq_sin_div_cos]; field_simp; linarith
    rw [H, arctan_tan (by linarith) (by linarith), a1, a2, a3, HmcSmallStep.HH, sin_two_mul (2 * φ), sin_two_mul φ,
      cos_two_mul φ, tan_eq_sin_div_cos]
    have a4 : 2 * cos φ ^ 2 - 1 = cos φ ^ 2 - sin φ ^ 2 := by linarith
    rw [a4]
    generalize sin φ = s at *
    generalize cos φ = c at *
    field_simp
    ring
  rw [e, cost]
  have hH : 0 ≤ HmcSmallStep.HH (2 * φ) := by
    have : sin (2 * (2 * φ)) ≤ 2 * (2 * φ) := sin_le (by linarith)
    unfold HmcSmallStep.HH
    exact div_nonneg (by linarith) (by positivity)
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

/-- **The quarter turn is the best trajectory length of noisy HMC** in the comparison of `app:cost-table`. -/
theorem quarter_turn : cost (π / 2) = π ^ 2 / 8 ∧ ∀ ϑ, 0 < ϑ → ϑ < π → ϑ ≠ π / 2 → π ^ 2 / 8 < cost ϑ := by
  have hπ := pi_pos
  refine ⟨?_, fun ϑ h0 h1 hne => ?_⟩
  · rw [cost, HmcSmallStep.HH, cos_pi_div_two, sin_pi_div_two, show 2 * (π / 2) = π by ring, sin_pi]
    norm_num; ring
  rcases lt_or_gt_of_ne hne with h | h
  · have t0 : 0 < tan (ϑ / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
    have t1 : tan (ϑ / 2) < 1 := by
      rw [← tan_pi_div_four]
      exact tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
    have a := H_anti ⟨t0, t1.le⟩ ⟨one_pos, le_rfl⟩ t1
    have b := cost_half (φ := ϑ / 2) (by linarith) (by linarith)
    rw [show 2 * (ϑ / 2) = ϑ by ring] at b
    rw [H_one] at a
    linarith
  · have s0 : 0 < sin ϑ := sin_pos_of_pos_of_lt_pi h0 h1
    have c0 : cos ϑ < 0 := cos_neg_of_pi_div_two_lt_of_lt h (by linarith)
    have s1 : sin ϑ ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq ϑ, sq_nonneg (cos ϑ)]
    have s2 : 0 < sin ϑ ^ 2 := by positivity
    have a : π / 4 ≤ HmcSmallStep.HH ϑ := by
      have : sin (2 * ϑ) < 0 := by rw [sin_two_mul]; nlinarith [mul_pos_of_neg_of_neg c0 (neg_neg_of_pos s0)]
      rw [HmcSmallStep.HH, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have b : 1 ≤ max ((1 + cos ϑ) / (1 - cos ϑ)) ((1 + cos ϑ ^ 2) / (1 - cos ϑ ^ 2)) := by
      refine le_max_of_le_right ?_
      have : 0 < 1 - cos ϑ ^ 2 := by nlinarith [sin_sq_add_cos_sq ϑ]
      rw [le_div_iff₀ this]; nlinarith [sq_nonneg (cos ϑ)]
    have c : π / 4 * 1 ≤ HmcSmallStep.HH ϑ * max ((1 + cos ϑ) / (1 - cos ϑ)) ((1 + cos ϑ ^ 2) / (1 - cos ϑ ^ 2)) :=
      mul_le_mul a b zero_le_one (by linarith)
    rw [cost, mul_assoc]
    calc π ^ 2 / 8 = π / 2 * (π / 4 * 1) := by ring
      _ < ϑ * (π / 4 * 1) := by gcongr
      _ ≤ _ := by gcongr

end RTS.TextNoiseHmc
