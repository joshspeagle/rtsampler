import RTS.Dynamics.ProductTargets.ProductStartLaw
import RTS.Dynamics.PolarGaussian.GaussianDirectionMoments

/-!
# Moments of the uniform law on the sphere

The norm and the direction of a standard Gaussian vector are independent. The moments of the uniform direction are
therefore ratios of Gaussian moments.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set
open scoped ENNReal

local notation "⟪" x ", " y "⟫" => inner ℝ x y

namespace RTS.SphereMoments

open Sampler ProductStart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The norm and the direction of a standard Gaussian vector are independent, and the direction is uniform. -/
theorem polar [Nontrivial E] (e : Dir E) {f : Dir E → ℝ≥0∞} (hf : Measurable f) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, f (dir e x) * g ‖x‖ ∂stdGaussian E = (∫⁻ u, f u ∂unif E) * ∫⁻ x : E, g ‖x‖ ∂stdGaussian E := by
  have md := dir_meas e
  have key : ∀ (f : Dir E → ℝ≥0∞) (g : ℝ → ℝ≥0∞), Measurable f → Measurable g → ∫⁻ x, f (dir e x) * g ‖x‖ ∂stdGaussian E =
      (∫⁻ u, f u ∂(volume : Measure E).toSphere) * ∫⁻ r, ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ E / 2 : ℝ)) *
        exp (-(1 / 2) * r.1 ^ 2)) * g r.1 ∂volumeIoiPow (Module.finrank ℝ E - 1) := fun f g hf hg => by
    let γ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ E / 2 : ℝ)) * exp (-(1 / 2) * r ^ 2)) * g r
    have mγ : Measurable γ := by fun_prop
    have mL : Measurable fun x : E => ENNReal.ofReal (exp (-GaussianStart.L0 x)) := by
      have := GaussianStart.measurable_L0 (E := E); fun_prop
    have hfd : Measurable fun x => f (dir e x) * g ‖x‖ := (hf.comp md).mul (hg.comp measurable_norm)
    rw [← GaussianStart.withDensity_L0, lintegral_withDensity_eq_lintegral_mul _ mL hfd]
    have a : ∫⁻ x : E, ((fun x : E => ENNReal.ofReal (exp (-GaussianStart.L0 x))) * (fun x : E => f (dir e x) * g ‖x‖) : E → ℝ≥0∞) x =
        ∫⁻ x in ({0}ᶜ : Set E), γ ‖x‖ * f (dir e x) := by
      rw [restrict_compl_singleton]
      exact lintegral_congr fun x => by simp only [Pi.mul_apply, GaussianStart.exp_L0, γ]; ring
    refine a.trans ?_
    rw [← lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl]
    have H := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    have mh : Measurable fun p : Dir E × Ioi (0 : ℝ) => f p.1 * γ p.2.1 := by fun_prop
    have b := H.lintegral_comp mh
    rw [lintegral_prod_mul (f := f) (g := fun r : Ioi (0 : ℝ) => γ r.1) hf.aemeasurable (by fun_prop)] at b
    rw [← b]
    refine lintegral_congr fun x => ?_
    have x0 : (x : E) ≠ 0 := x.2
    have h1 : ((homeomorphUnitSphereProd E x).1 : Dir E) = dir e x := by
      ext; rw [dir_of e x0, homeomorphUnitSphereProd_apply_fst_coe]
    have h2 : (homeomorphUnitSphereProd E x).2.1 = ‖(x : E)‖ := by simp
    rw [h1, h2, mul_comm]
  have one := key (fun _ => 1) g measurable_const hg
  simp only [lintegral_const, one_mul] at one
  have s0 : (volume : Measure E).toSphere univ ≠ 0 := fun h => toSphere_ne_zero (volume : Measure E) (Measure.measure_univ_eq_zero.mp h)
  rw [key f g hf hg, one, unif, lintegral_smul_measure, smul_eq_mul]
  rw [mul_comm ((volume : Measure E).toSphere univ)⁻¹, mul_assoc, ← mul_assoc _⁻¹, ENNReal.inv_mul_cancel s0 (measure_ne_top _ _),
    one_mul]

theorem dir_nonempty [Nontrivial E] : Nonempty (Dir E) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype

theorem norm_smul_dir (e : Dir E) (x : E) : ‖x‖ • (dir e x : E) = x := by
  by_cases h : x = 0
  · simp [h]
  · rw [dir_of e h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

/-- Moments of the direction from Gaussian moments. -/
theorem moment [Nontrivial E] (a : E) (k : ℕ) : (∫ u : Dir E, ⟪(u : E), a⟫ ^ (2 * k) ∂unif E) * ∫ x : E, ‖x‖ ^ (2 * k) ∂stdGaussian E =
    ∫ x : E, ⟪x, a⟫ ^ (2 * k) ∂stdGaussian E := by
  obtain ⟨e⟩ := dir_nonempty (E := E)
  have ev : ∀ y : ℝ, 0 ≤ y ^ (2 * k) := fun y => by rw [pow_mul]; positivity
  have m1 : Measurable fun u : Dir E => ⟪(u : E), a⟫ ^ (2 * k) := by fun_prop
  have m2 : Measurable fun x : E => ‖x‖ ^ (2 * k) := by fun_prop
  have m3 : Measurable fun x : E => ⟪x, a⟫ ^ (2 * k) := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun u => ev _) m1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun u => ev _) m2.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun u => ev _) m3.aestronglyMeasurable, ← ENNReal.toReal_mul,
    ← polar e m1.ennreal_ofReal (g := fun r => ENNReal.ofReal (r ^ (2 * k))) (by fun_prop)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (ev _), ← mul_pow]
  congr 2
  nth_rewrite 3 [← norm_smul_dir e x]
  rw [real_inner_smul_left, mul_comm]

/-! ### Gaussian moments -/

theorem gauss_sq (a : E) : ∫ x : E, ⟪x, a⟫ ^ 2 ∂stdGaussian E = ‖a‖ ^ 2 := by
  have h := variance_dual_stdGaussian (innerSL ℝ a)
  rw [innerSL_apply_norm, variance_eq_integral (by fun_prop), integral_strongDual_stdGaussian] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change ⟪x, a⟫ ^ 2 = (⟪a, x⟫ - 0) ^ 2
  rw [real_inner_comm, sub_zero]

theorem unit_law {e : E} (he : ‖e‖ = 1) : HasLaw (fun x : E => ⟪x, e⟫) (gaussianReal 0 1) (stdGaussian E) := by
  refine ⟨by fun_prop, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_gaussianReal]
  have h := charFun_stdGaussian (E := E) (t • e)
  rw [charFun_apply] at h
  have e1 : ∀ x : E, Complex.exp (((inner ℝ (⟪x, e⟫ : ℝ) t : ℝ) : ℂ) * Complex.I) = Complex.exp ((⟪x, t • e⟫ : ℂ) * Complex.I) := fun x => by
    rw [real_inner_smul_right]; congr 3
  simp only [e1]
  rw [h, norm_smul, he, mul_one, Real.norm_eq_abs]
  have := sq_abs t
  congr 1
  rw [← Complex.ofReal_pow, this]; push_cast; ring

theorem gauss_fourth (a : E) : ∫ x : E, ⟪x, a⟫ ^ 4 ∂stdGaussian E = 3 * ‖a‖ ^ 4 := by
  by_cases h : a = 0
  · simp [h]
  have n0 := norm_ne_zero_iff.mpr h
  have he : ‖‖a‖⁻¹ • a‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  have h1 := (unit_law he).integral_comp (f := fun y : ℝ => y ^ 4) (by fun_prop)
  rw [EnergyLaw.gaussian_fourth] at h1
  have e : ∀ x : E, ⟪x, a⟫ ^ 4 = ‖a‖ ^ 4 * ((fun y : ℝ => y ^ 4) ∘ fun x : E => ⟪x, ‖a‖⁻¹ • a⟫) x := fun x => by
    simp only [Function.comp, real_inner_smul_right]; field_simp
  simp only [e]
  rw [integral_const_mul, h1]; ring

theorem norm_moments : ∫ x : E, ‖x‖ ^ 2 ∂stdGaussian E = Module.finrank ℝ E ∧
    ∫ x : E, ‖x‖ ^ 4 ∂stdGaussian E = Module.finrank ℝ E * (Module.finrank ℝ E + 2) := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) := ⟨stdOrthonormalBasis ℝ E⟩
  have hX : ∀ k, HasLaw (fun y : Fin (Module.finrank ℝ E) → ℝ => y k) (gaussianReal 0 1) (Measure.pi fun _ => gaussianReal 0 1) := fun k =>
    ⟨(measurable_pi_apply _).aemeasurable, (measurePreserving_eval (fun _ => gaussianReal 0 1) k).map_eq⟩
  have hi : iIndepFun (fun (k : Fin (Module.finrank ℝ E)) (y : Fin (Module.finrank ℝ E) → ℝ) => y k) (Measure.pi fun _ => gaussianReal 0 1) :=
    iIndepFun_pi (μ := fun _ => gaussianReal 0 1) (X := fun _ x => x) (fun _ => aemeasurable_id)
  obtain ⟨L, h1, h2⟩ := ChiMoments.sum_sq hX hi
  rw [Fintype.card_fin] at h1 h2
  have nb : ∀ y : Fin (Module.finrank ℝ E) → ℝ, ‖∑ i, y i • b i‖ ^ 2 = ∑ i, y i ^ 2 := fun y => by
    rw [← b.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]; simp
    · intro j _ hj; rw [real_inner_smul_right, b.inner_eq_zero hj.symm, mul_zero]
    · simp
  have mb : Measurable fun y : Fin (Module.finrank ℝ E) → ℝ => ∑ i, y i • b i := by fun_prop
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map mb.aemeasurable (by fun_prop), integral_map mb.aemeasurable (by fun_prop)]
  simp only [nb, show ∀ y : Fin (Module.finrank ℝ E) → ℝ, ‖∑ i, y i • b i‖ ^ 4 = (∑ i, y i ^ 2) ^ 2 from fun y => by rw [← nb]; ring]
  refine ⟨h1, ?_⟩
  have e : ∀ y : Fin (Module.finrank ℝ E) → ℝ, (∑ i, y i ^ 2) ^ 2 = (∑ i, y i ^ 2 - Module.finrank ℝ E) ^ 2 +
      (2 * Module.finrank ℝ E * ∑ i, y i ^ 2 - (Module.finrank ℝ E : ℝ) ^ 2) := fun y => by ring
  have i1 := L.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have i2 : Integrable (fun y : Fin (Module.finrank ℝ E) → ℝ => (∑ i, y i ^ 2 - Module.finrank ℝ E) ^ 2) (Measure.pi fun _ => gaussianReal 0 1) :=
    (L.sub (memLp_const _)).integrable_sq
  have i3 : Integrable (fun y : Fin (Module.finrank ℝ E) → ℝ => 2 * (Module.finrank ℝ E : ℝ) * ∑ i, y i ^ 2 - (Module.finrank ℝ E : ℝ) ^ 2)
      (Measure.pi fun _ => gaussianReal 0 1) := (i1.const_mul _).sub (integrable_const _)
  simp only [e]
  rw [integral_add i2 i3, h2, integral_sub (i1.const_mul _) (integrable_const _), integral_const_mul, h1]
  simp; ring

/-! ### Moments of the uniform direction -/

/-- `E (u·a)² = |a|² / D`. -/
theorem second [Nontrivial E] (a : E) : ∫ u : Dir E, ⟪(u : E), a⟫ ^ 2 ∂unif E = ‖a‖ ^ 2 / Module.finrank ℝ E := by
  have h := moment a 1
  rw [mul_one, norm_moments.1, gauss_sq] at h
  have : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  rw [eq_div_iff this.ne', h]

/-- `E (u·a)⁴ = 3 |a|⁴ / (D (D + 2))`. -/
theorem fourth [Nontrivial E] (a : E) : ∫ u : Dir E, ⟪(u : E), a⟫ ^ 4 ∂unif E =
    3 * ‖a‖ ^ 4 / (Module.finrank ℝ E * (Module.finrank ℝ E + 2)) := by
  have h := moment a 2
  rw [show 2 * 2 = 4 from rfl, norm_moments.2, gauss_fourth] at h
  have : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  rw [eq_div_iff (by positivity), h]

theorem integrable_dir [Nontrivial E] {f : Dir E → ℝ} (hf : Continuous f) : Integrable f (unif E) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (f := f) hf.continuousOn
  exact (integrable_const C).mono' hf.measurable.aestronglyMeasurable (.of_forall fun u => hC u (mem_univ u))

/-- `E (u·a)(u·b) = a·b / D`. -/
theorem second_pair [Nontrivial E] (a b : E) : ∫ u : Dir E, ⟪(u : E), a⟫ * ⟪(u : E), b⟫ ∂unif E = ⟪a, b⟫ / Module.finrank ℝ E := by
  have e : ∀ u : Dir E, ⟪(u : E), a⟫ * ⟪(u : E), b⟫ = 1 / 4 * (⟪(u : E), a + b⟫ ^ 2 - ⟪(u : E), a - b⟫ ^ 2) := fun u => by
    rw [inner_add_right, inner_sub_right]; ring
  simp only [e]
  rw [integral_const_mul, integral_sub (integrable_dir (by fun_prop)) (integrable_dir (by fun_prop)), second, second,
    norm_add_sq_real, norm_sub_sq_real]
  ring

/-- `E (u·a)² (u·b)² = (|a|² |b|² + 2 (a·b)²) / (D (D + 2))`. -/
theorem fourth_pair [Nontrivial E] (a b : E) : ∫ u : Dir E, ⟪(u : E), a⟫ ^ 2 * ⟪(u : E), b⟫ ^ 2 ∂unif E =
    (‖a‖ ^ 2 * ‖b‖ ^ 2 + 2 * ⟪a, b⟫ ^ 2) / (Module.finrank ℝ E * (Module.finrank ℝ E + 2)) := by
  have e : ∀ u : Dir E, ⟪(u : E), a⟫ ^ 2 * ⟪(u : E), b⟫ ^ 2 = 1 / 12 * ((⟪(u : E), a + b⟫ ^ 4 + ⟪(u : E), a - b⟫ ^ 4) -
      (2 * ⟪(u : E), a⟫ ^ 4 + 2 * ⟪(u : E), b⟫ ^ 4)) := fun u => by
    rw [inner_add_right, inner_sub_right]; ring
  simp only [e]
  rw [integral_const_mul, integral_sub (integrable_dir (by fun_prop)) (integrable_dir (by fun_prop)),
    integral_add (integrable_dir (by fun_prop)) (integrable_dir (by fun_prop)), integral_add (integrable_dir (by fun_prop)) (integrable_dir (by fun_prop)),
    integral_const_mul, integral_const_mul, fourth, fourth, fourth, fourth,
    show ‖a + b‖ ^ 4 = (‖a + b‖ ^ 2) ^ 2 by ring, show ‖a - b‖ ^ 4 = (‖a - b‖ ^ 2) ^ 2 by ring, norm_add_sq_real, norm_sub_sq_real]
  ring

end RTS.SphereMoments
