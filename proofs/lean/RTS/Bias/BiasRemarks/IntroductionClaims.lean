import RTS.Dynamics.PolarGaussian.GaussianDirectionMoments
import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Dynamics.Flow.FlowMap

/-!
# Claims of the introduction (paper: Section 1)

`band`, `band_tail`: `E (|x| - √D)² ≤ 2` under `N(0, I_D)` for every `D ≥ 1`, so almost all mass lies in a band of width `O(1)` around `|x| = √D`.
`hmc_ellipse`: a Hamiltonian trajectory on `N(0, I)` is a closed ellipse, `x_t = cos t x₀ + sin t p`.
`energy_injection`: a kick with the noisy score `s + σ ζ` adds `h² σ² D` to the expected squared momentum.
`noisy_length`: the noisy part `c h σ P_u ζ` of a kick has the expected squared norm `(D-1)(c h σ)²`, and the expected squared length of
`u + c h σ P_u ζ` is `1 + (D-1)(c h σ)²`.
`contraction`: the root mean square length `√(1 + y)` differs from `1 + y/2` by at most `y²/8`.
`quarter_turn`: the quarter turn `(π/2) √D` lies below `S₁ = π √((D-1)/3)` if and only if `D ≥ 5`.
`speed_sum`: `Σ v_i² = D` for `v = √D u`.
-/

open MeasureTheory Measure ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.TextCleanIntro

open RTS.Sampler RTS.FlowMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section gauss
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Under `N(0, I_D)` the radius has the mean squared distance at most `2` from `√D`, in every dimension. -/
theorem band [Nontrivial E] : Integrable (fun x : E => (‖x‖ - √(Module.finrank ℝ E)) ^ 2) (stdGaussian E) ∧
    ∫ x : E, (‖x‖ - √(Module.finrank ℝ E)) ^ 2 ∂stdGaussian E ≤ 2 := by
  set D : ℝ := (Module.finrank ℝ E : ℝ) with hD
  have D0 : 0 < D := by rw [hD]; exact_mod_cast Module.finrank_pos
  have i2 := ChiMoments.integrable_norm (E := E) 2
  have i4 := ChiMoments.integrable_norm (E := E) 4
  have ib : Integrable (fun x : E => (‖x‖ ^ 2 - D) ^ 2 / D) (stdGaussian E) := by
    have : (fun x : E => (‖x‖ ^ 2 - D) ^ 2 / D) = fun x => (‖x‖ ^ 4 - 2 * D * ‖x‖ ^ 2 + D ^ 2) / D := by
      funext x; ring
    rw [this]
    exact ((i4.sub (i2.const_mul _)).add (integrable_const _)).div_const _
  have le : ∀ x : E, (‖x‖ - √D) ^ 2 ≤ (‖x‖ ^ 2 - D) ^ 2 / D := fun x => by
    have hs : √D ^ 2 = D := sq_sqrt D0.le
    have h1 : (‖x‖ ^ 2 - D) ^ 2 = (‖x‖ - √D) ^ 2 * (‖x‖ + √D) ^ 2 := by rw [← hs]; rw [sqrt_sq (sqrt_nonneg _)]; ring
    rw [h1, le_div_iff₀ D0]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [norm_nonneg x, sqrt_nonneg D]
  have mi : Integrable (fun x : E => (‖x‖ - √D) ^ 2) (stdGaussian E) :=
    ib.mono' (by fun_prop) (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact le x)
  refine ⟨mi, (integral_mono mi ib le).trans ?_⟩
  obtain ⟨m2, m4⟩ := SphereMoments.norm_moments (E := E)
  have : (fun x : E => (‖x‖ ^ 2 - D) ^ 2 / D) = fun x => (‖x‖ ^ 4 - 2 * D * ‖x‖ ^ 2 + D ^ 2) / D := by
    funext x; ring
  have i5 : Integrable (fun x : E => ‖x‖ ^ 4 - 2 * D * ‖x‖ ^ 2) (stdGaussian E) := i4.sub (i2.const_mul _)
  rw [this, integral_div, integral_add i5 (integrable_const _), integral_sub i4 (i2.const_mul _),
    integral_const_mul, m2, m4, integral_const, probReal_univ, ← hD]
  have : (D * (D + 2) - 2 * D * D + (1 : ℝ) • D ^ 2) / D = 2 := by
    rw [smul_eq_mul]; field_simp; ring
  rw [this]

/-- The mass outside the band `| |x| - √D | < t` is at most `2/t²` in every dimension. -/
theorem band_tail [Nontrivial E] {t : ℝ} (ht : 0 < t) :
    stdGaussian E {x : E | t ≤ |‖x‖ - √(Module.finrank ℝ E)|} ≤ ENNReal.ofReal (2 / t ^ 2) := by
  obtain ⟨i, h⟩ := band (E := E)
  have m := mul_meas_ge_le_integral_of_nonneg (μ := stdGaussian E) (.of_forall fun x => sq_nonneg _) i (t ^ 2)
  have e : {x : E | t ^ 2 ≤ (‖x‖ - √(Module.finrank ℝ E)) ^ 2} = {x : E | t ≤ |‖x‖ - √(Module.finrank ℝ E)|} := by
    ext x
    simp only [mem_setOf_eq]
    rw [← sq_abs (‖x‖ - _), pow_le_pow_iff_left₀ ht.le (abs_nonneg _) two_ne_zero]
  rw [e] at m
  have h2 : (stdGaussian E).real {x : E | t ≤ |‖x‖ - √(Module.finrank ℝ E)|} ≤ 2 / t ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact m.trans h
  rw [← ENNReal.ofReal_toReal (measure_ne_top (stdGaussian E) _)]
  exact ENNReal.ofReal_le_ofReal h2

end gauss

/-- A unit-mass Hamiltonian trajectory on `N(0, I)`, `x' = p`, `p' = -x`, is the closed ellipse `cos t x₀ + sin t p₀`. -/
theorem hmc_ellipse {x p : ℝ → E} (dx : ∀ t, HasDerivAt x (p t) t) (dp : ∀ t, HasDerivAt p (-x t) t) (t : ℝ) :
    x t = cos t • x 0 + sin t • p 0 ∧ x (t + 2 * π) = x t := by
  have key : ∀ t, x t = cos t • x 0 + sin t • p 0 := by
    have a : ∀ t, HasDerivAt (fun t => cos t • x t - sin t • p t) 0 t := fun t => by
      refine (((hasDerivAt_cos t).smul (dx t)).sub ((hasDerivAt_sin t).smul (dp t))).congr_deriv ?_
      module
    have b : ∀ t, HasDerivAt (fun t => sin t • x t + cos t • p t) 0 t := fun t => by
      refine (((hasDerivAt_sin t).smul (dx t)).add ((hasDerivAt_cos t).smul (dp t))).congr_deriv ?_
      module
    intro t
    have a' := is_const_of_deriv_eq_zero (fun t => (a t).differentiableAt) (fun t => (a t).deriv) t 0
    have b' := is_const_of_deriv_eq_zero (fun t => (b t).differentiableAt) (fun t => (b t).deriv) t 0
    simp only [cos_zero, sin_zero, one_smul, zero_smul, sub_zero, zero_add] at a' b'
    rw [← a', ← b', smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have h := sin_sq_add_cos_sq t
    have : x t = (sin t ^ 2 + cos t ^ 2) • x t := by rw [h, one_smul]
    nth_rewrite 1 [this]
    module
  refine ⟨key t, ?_⟩
  rw [key, key t, cos_add_two_pi, sin_add_two_pi]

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

/-- The standard normal vector satisfies the assumption on the noise. -/
theorem iso_stdGaussian [MeasurableSpace E] [BorelSpace E] : Iso (stdGaussian E) (fun x : E => x) where
  sq a := by simpa using ChiMoments.integrable_inner_sq a
  int a := by
    have := (ChiMoments.integrable_norm (E := E) 1).const_mul ‖a‖
    refine this.mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, pow_one, mul_comm]; exact abs_real_inner_le_norm x a
  mean a := by
    have h1 := integral_map (μ := stdGaussian E) (φ := fun x : E => -x) (by fun_prop) (f := fun x : E => ⟪x, a⟫) (by fun_prop)
    rw [ChiMoments.neg_law] at h1
    simp only [inner_neg_left, integral_neg] at h1
    linarith
  cov a := SphereMoments.gauss_sq a

end noise

/-- `√(1 + y) = 1 + y/2 + O(y²)` with the constant `1/8`, for `y ≥ 0`. With `y = σ² h_⊥²` it gives the contraction `σ² h_⊥²/2` per step. -/
theorem contraction {y : ℝ} (hy : 0 ≤ y) : √(1 + y) ≤ 1 + y / 2 ∧ 1 + y / 2 - y ^ 2 / 8 ≤ √(1 + y) := by
  refine ⟨?_, ?_⟩
  · rw [sqrt_le_left (by linarith)]; nlinarith [sq_nonneg y]
  · rcases le_total (1 + y / 2 - y ^ 2 / 8) 0 with h | h
    · exact h.trans (sqrt_nonneg _)
    · refine le_sqrt_of_sq_le ?_
      have h8 : y ≤ 8 := by nlinarith
      nlinarith [pow_nonneg hy 3, mul_nonneg (pow_nonneg hy 3) (by linarith : (0 : ℝ) ≤ 8 - y)]

/-- Section 3.3: the quarter turn, the arc `(π/2) √D`, lies below the Sturm horizon `S₁ = π √((D-1)/3)` if and only if `D ≥ 5`. -/
theorem quarter_turn {D : ℕ} (hD : 1 ≤ D) : π / 2 * √D < π * √(((D : ℝ) - 1) / 3) ↔ 5 ≤ D := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have e : π / 2 * √D = π * √((D : ℝ) / 4) := by
    rw [show ((D : ℝ) / 4) = D / 2 ^ 2 by norm_num, sqrt_div' _ (by positivity), sqrt_sq (by norm_num)]; ring
  rw [e, mul_lt_mul_iff_right₀ pi_pos, sqrt_lt_sqrt_iff (by positivity)]
  constructor
  · intro h
    have : (4 : ℝ) < D := by linarith
    exact_mod_cast this
  · intro h
    have : (5 : ℝ) ≤ D := by exact_mod_cast h
    linarith

/-- `S₁/√D → π/√3`. -/
theorem horizon_limit : Tendsto (fun D : ℕ => π * √(((D : ℝ) - 1) / 3) / √D) atTop (𝓝 (π / √3)) := by
  have h1 : Tendsto (fun D : ℕ => π * √((1 - 1 / (D : ℝ)) / 3)) atTop (𝓝 (π * √((1 - 0) / 3))) :=
    (((tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat).div_const 3).sqrt).const_mul π
  have e : π * √((1 - 0) / 3) = π / √3 := by
    rw [sub_zero, sqrt_div (by norm_num), sqrt_one]; ring
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with D hD
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  rw [mul_div_assoc, ← sqrt_div' _ (by positivity)]
  congr 2
  field_simp

/-- `Σ_i v_i² = D` for the scaled velocity `v = √D u`, in every orthonormal basis. -/
theorem speed_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (u : Dir E) :
    ∑ i, ⟪√(Fintype.card ι) • (u : E), b i⟫ ^ 2 = Fintype.card ι := by
  have h := b.sum_sq_norm_inner_left (u : E)
  simp only [Real.norm_eq_abs, sq_abs, norm_dir, one_pow] at h
  simp only [real_inner_smul_left, mul_pow, sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum, h, mul_one]

end RTS.TextCleanIntro
