import RTS.Dynamics.PolarGaussian.GaussianDirectionMoments
import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Dynamics.Flow.FlowMap

/-!
# Claims of the introduction about noisy kicks (paper: Section 1)

`energy_injection`: a kick with the noisy score `s + σ ζ` adds `h² σ² D` to the expected squared momentum.
`noisy_length`: the noisy part `c h σ P_u ζ` of a kick has the expected squared norm `(D-1)(c h σ)²`, and the expected squared length of
`u + c h σ P_u ζ` is `1 + (D-1)(c h σ)²`.
-/

open MeasureTheory Measure ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.TextCleanIntro

open RTS.Sampler RTS.FlowMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section noise
variable [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ζ : Ω → E}

/-- Mean zero and covariance `I`. -/
structure Iso (P : Measure Ω) (ζ : Ω → E) : Prop where
  sq : ∀ a : E, Integrable (fun ω => ⟪ζ ω, a⟫ ^ 2) P
  int : ∀ a : E, Integrable (fun ω => ⟪ζ ω, a⟫) P
  mean : ∀ a : E, ∫ ω, ⟪ζ ω, a⟫ ∂P = 0
  cov : ∀ a : E, ∫ ω, ⟪ζ ω, a⟫ ^ 2 ∂P = ‖a‖ ^ 2

omit [IsProbabilityMeasure P] in
theorem Iso.norm_sq (h : Iso P ζ) : Integrable (fun ω => ‖ζ ω‖ ^ 2) P ∧ ∫ ω, ‖ζ ω‖ ^ 2 ∂P = Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have e : (fun ω => ‖ζ ω‖ ^ 2) = fun ω => ∑ i, ⟪ζ ω, b i⟫ ^ 2 := by
    funext ω
    have := b.sum_sq_norm_inner_left (ζ ω)
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => h.sq (b i), ?_⟩
  rw [integral_finsetSum _ fun i _ => h.sq (b i)]
  simp [h.cov]

/-- An isotropic noise `h σ ζ` in a momentum kick adds `h² σ² D` to the expected squared momentum, whatever the score. -/
theorem energy_injection (h : Iso P ζ) (p s : E) (η σ : ℝ) :
    ∫ ω, ‖p + η • (s + σ • ζ ω)‖ ^ 2 ∂P = ‖p + η • s‖ ^ 2 + η ^ 2 * σ ^ 2 * Module.finrank ℝ E := by
  obtain ⟨i2, m2⟩ := h.norm_sq
  have e : (fun ω => ‖p + η • (s + σ • ζ ω)‖ ^ 2) =
      fun ω => ‖p + η • s‖ ^ 2 + 2 * (η * σ) * ⟪ζ ω, p + η • s⟫ + (η * σ) ^ 2 * ‖ζ ω‖ ^ 2 := by
    funext ω
    have : p + η • (s + σ • ζ ω) = (p + η • s) + (η * σ) • ζ ω := by module
    rw [this, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm]; ring
  have i1 : Integrable (fun ω => ‖p + η • s‖ ^ 2 + 2 * (η * σ) * ⟪ζ ω, p + η • s⟫) P :=
    (integrable_const _).add ((h.int _).const_mul _)
  rw [e, integral_add i1 (i2.const_mul _), integral_add (integrable_const _) ((h.int _).const_mul _), integral_const_mul,
    integral_const_mul, h.mean, m2, integral_const, probReal_univ, one_smul]
  ring

omit [FiniteDimensional ℝ E] in
theorem norm_tang_sq (w : E) {u : E} (hu : ‖u‖ = 1) : ‖tang w u‖ ^ 2 = ‖w‖ ^ 2 - ⟪w, u⟫ ^ 2 := by
  rw [tang, norm_sub_sq_real, real_inner_smul_right, norm_smul, hu, Real.norm_eq_abs, mul_one, sq_abs, real_inner_comm]; ring

/-- The noisy part `a P_u ζ`, `a = c h σ`, of a kick has the expected squared norm `(D-1) a²`, and `u + a P_u ζ` has the expected squared
length `1 + (D-1) a²`, so its root mean square length is `√(1 + (D-1) a²)`. -/
theorem noisy_length (h : Iso P ζ) {u : E} (hu : ‖u‖ = 1) (a : ℝ) :
    ∫ ω, ‖a • tang (ζ ω) u‖ ^ 2 ∂P = ((Module.finrank ℝ E : ℝ) - 1) * a ^ 2 ∧
      ∫ ω, ‖u + a • tang (ζ ω) u‖ ^ 2 ∂P = 1 + ((Module.finrank ℝ E : ℝ) - 1) * a ^ 2 := by
  obtain ⟨i2, m2⟩ := h.norm_sq
  have it : Integrable (fun ω => ‖a • tang (ζ ω) u‖ ^ 2) P := by
    have : (fun ω => ‖a • tang (ζ ω) u‖ ^ 2) = fun ω => a ^ 2 * (‖ζ ω‖ ^ 2 - ⟪ζ ω, u⟫ ^ 2) := by
      funext ω; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_tang_sq _ hu]
    rw [this]; exact (i2.sub (h.sq u)).const_mul _
  have m : ∫ ω, ‖a • tang (ζ ω) u‖ ^ 2 ∂P = ((Module.finrank ℝ E : ℝ) - 1) * a ^ 2 := by
    have : (fun ω => ‖a • tang (ζ ω) u‖ ^ 2) = fun ω => a ^ 2 * (‖ζ ω‖ ^ 2 - ⟪ζ ω, u⟫ ^ 2) := by
      funext ω; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_tang_sq _ hu]
    rw [this, integral_const_mul, integral_sub i2 (h.sq u), m2, h.cov, hu]; ring
  refine ⟨m, ?_⟩
  have e : (fun ω => ‖u + a • tang (ζ ω) u‖ ^ 2) = fun ω => 1 + ‖a • tang (ζ ω) u‖ ^ 2 := by
    funext ω
    have : ⟪u, tang (ζ ω) u⟫ = 0 := by rw [inner_tang, hu]; ring
    rw [norm_add_sq_real, real_inner_smul_right, this, hu]; ring
  rw [e, integral_add (integrable_const _) it, m, integral_const, probReal_univ, one_smul]

end noise

end RTS.TextCleanIntro
