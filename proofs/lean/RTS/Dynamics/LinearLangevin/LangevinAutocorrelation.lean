import RTS.Dynamics.LinearLangevin.LangevinStationaryLaw
import RTS.Dynamics.LinearLangevin.SplittingConstants

/-!
# Autocorrelation times and cost in the Langevin limit (paper: `thm:limit`(iii), `prop:ceiling`, `prop:damping`)

In the stationary solution `corr (x₀, x_t) = C(t)` and `corr (x₀², x_t²) = C(t)²` with `C(t) = E(t)₁₁`. The integrated
autocorrelation times are `2 γ` and `(1 + γ²) / γ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

set_option linter.unusedSectionVars false

namespace RTS.Langevin

/-- `C(t)`, the first entry of the flow. -/
noncomputable def C (γ t : ℝ) : ℝ := flow γ t 0 0

/-- `S(t)`, the second entry of the flow. -/
noncomputable def S (γ t : ℝ) : ℝ := flow γ t 0 1

theorem hasDerivAt_C (γ t : ℝ) : HasDerivAt (C γ) (-S γ t) t := deriv_zero γ t 0

theorem hasDerivAt_S (γ t : ℝ) : HasDerivAt (S γ) (C γ t - γ * S γ t) t := deriv_one γ t 0

theorem C_zero (γ : ℝ) : C γ 0 = 1 := by simp [C, flow_zero]

theorem S_zero (γ : ℝ) : S γ 0 = 0 := by simp [S, flow_zero]

theorem continuous_C (γ : ℝ) : Continuous (C γ) := continuous_flow γ 0 0

theorem continuous_S (γ : ℝ) : Continuous (S γ) := continuous_flow γ 0 1

/-- `1 - C² - S² = 2 γ ∫₀ᵗ S²`. -/
theorem one_sub (γ t : ℝ) : 1 - C γ t ^ 2 - S γ t ^ 2 = 2 * γ * ∫ s in (0 : ℝ)..t, S γ s ^ 2 := by
  have h := cov_integral γ 0 0 t 0 0
  simp only [zero_add, flow_zero, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h
  have e : ∫ s in (0 : ℝ)..t, S γ s ^ 2 = ∫ s in (0 : ℝ)..t, flow γ s 0 1 * flow γ s 0 1 :=
    intervalIntegral.integral_congr fun s _ => sq (S γ s)
  rw [e, h]; simp [C, S]; ring

theorem sq_le_one {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) : C γ t ^ 2 + S γ t ^ 2 ≤ 1 := by
  have h := one_sub γ t
  have : 0 ≤ ∫ s in (0 : ℝ)..t, S γ s ^ 2 := intervalIntegral.integral_nonneg ht fun s _ => sq_nonneg _
  have : 0 ≤ 2 * γ * ∫ s in (0 : ℝ)..t, S γ s ^ 2 := by positivity
  linarith

theorem C_sq_le {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) : C γ t ^ 2 ≤ 1 := by
  have := sq_le_one hγ ht; nlinarith [sq_nonneg (S γ t)]

/-- `2 ∫₀^∞ C = 2 γ`. -/
theorem integral_C {γ : ℝ} (hγ : 0 < γ) : Tendsto (fun M => 2 * ∫ t in (0 : ℝ)..M, C γ t) atTop (𝓝 (2 * γ)) := by
  have dS : ∀ t, HasDerivAt (fun t => -S γ t) (-C γ t - γ * -S γ t) t := fun t =>
    (hasDerivAt_S γ t).fun_neg.congr_deriv (by ring)
  have l1 : Tendsto (fun t => -S γ t) atTop (𝓝 0) := by
    have h := (flow_tendsto hγ 0 1).neg
    rw [neg_zero] at h; exact h
  exact Schemes.integral_autocorrelation (hasDerivAt_C γ) dS (C_zero γ) (by simp [S_zero]) (flow_tendsto hγ 0 0) l1

/-- `2 ∫₀^∞ C² = (1 + γ²) / γ`. -/
theorem integral_C_sq {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun M => 2 * ∫ t in (0 : ℝ)..M, C γ t ^ 2) atTop (𝓝 ((1 + γ ^ 2) / γ)) := by
  let F : ℝ → ℝ := fun t => (γ + 1 / γ) / 2 * C γ t ^ 2 - C γ t * S γ t + 1 / (2 * γ) * S γ t ^ 2
  have dF : ∀ t, HasDerivAt F (-(C γ t ^ 2)) t := fun t => by
    have h := ((((hasDerivAt_C γ t).fun_pow 2).const_mul ((γ + 1 / γ) / 2)).fun_sub
      ((hasDerivAt_C γ t).fun_mul (hasDerivAt_S γ t))).fun_add (((hasDerivAt_S γ t).fun_pow 2).const_mul (1 / (2 * γ)))
    refine h.congr_deriv ?_
    field_simp; ring
  have cC := continuous_C γ
  have e : ∀ M, 2 * ∫ t in (0 : ℝ)..M, C γ t ^ 2 = (1 + γ ^ 2) / γ - 2 * F M := fun M => by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := M) (fun t _ => dF t)
      ((cC.pow 2).neg.intervalIntegrable _ _)
    rw [intervalIntegral.integral_neg] at h
    have h0 : F 0 = (γ + 1 / γ) / 2 := by simp [F, C_zero, S_zero]
    rw [h0] at h
    have : ∫ t in (0 : ℝ)..M, C γ t ^ 2 = (γ + 1 / γ) / 2 - F M := by linarith
    rw [this]; field_simp; ring
  simp only [e]
  have lC : Tendsto (C γ) atTop (𝓝 0) := flow_tendsto hγ 0 0
  have lS : Tendsto (S γ) atTop (𝓝 0) := flow_tendsto hγ 0 1
  have lF : Tendsto F atTop (𝓝 0) := by
    have h := (((lC.pow 2).const_mul ((γ + 1 / γ) / 2)).sub (lC.mul lS)).add ((lS.pow 2).const_mul (1 / (2 * γ)))
    rw [show (γ + 1 / γ) / 2 * (0 : ℝ) ^ 2 - 0 * 0 + 1 / (2 * γ) * 0 ^ 2 = 0 by ring] at h; exact h
  simpa using (lF.const_mul 2).const_sub ((1 + γ ^ 2) / γ)

/-! ### Correlations of the stationary solution -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

theorem cov_first (γ : ℝ) {t : ℝ} (ht : 0 ≤ t) : cov γ 0 t 0 0 = C γ t ∧ cov γ t 0 0 0 = C γ t := by
  constructor
  · rw [cov, min_eq_left ht, sub_zero, sub_zero, flow_zero, Matrix.one_mul, Matrix.transpose_apply, C]
  · rw [cov, min_eq_right ht, sub_zero, sub_zero, flow_zero, Matrix.transpose_one, Matrix.mul_one, C]

/-- Joint law of `x₀` and `x_t` in the stationary solution. -/
theorem pair_law {γ c T : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T) (hc : c ^ 2 = 2 * γ * T) (hB : IsBrownianReal B P)
    {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z) {t : ℝ} (ht : 0 ≤ t) :
    ((therm T).prod P).map (fun p => (Z p.1 p.2 0 0, Z p.1 p.2 t 0)) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        fun q => (√T * q.1, √T * (C γ t * q.1 + √(1 - C γ t ^ 2) * q.2)) := by
  have m0 := (measurable_pi_apply (0 : Fin 2)).comp_aemeasurable (aemeasurable_solution hB hZ (therm T) le_rfl)
  have mt := (measurable_pi_apply (0 : Fin 2)).comp_aemeasurable (aemeasurable_solution hB hZ (therm T) ht)
  have mp : AEMeasurable (fun p : (Fin 2 → ℝ) × Ω => (Z p.1 p.2 0 0, Z p.1 p.2 t 0)) ((therm T).prod P) := m0.prodMk mt
  haveI := (Measure.isProbabilityMeasure_map_iff mp).mpr inferInstance
  haveI : IsProbabilityMeasure (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    fun q : ℝ × ℝ => (√T * q.1, √T * (C γ t * q.1 + √(1 - C γ t ^ 2) * q.2))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  obtain ⟨a, b, hL⟩ : ∃ a b, ∀ z : ℝ × ℝ, L z = a * z.1 + b * z.2 := by
    refine ⟨L (1, 0), L (0, 1), fun z => ?_⟩
    have : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp [mul_comm]
  rw [charFunDual_apply, charFunDual_apply, integral_map mp (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [hL]
  have h := stationary_fdd hT hc hB hZ (ι := Fin 2) (τ := ![0, t]) (by intro k; fin_cases k <;> simp [ht]) ![![a, 0], ![b, 0]]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero] at h
  rw [h]
  have r : ∀ q : ℝ × ℝ, a * (√T * q.1) + b * (√T * (C γ t * q.1 + √(1 - C γ t ^ 2) * q.2)) =
      q.1 * (√T * (a + b * C γ t)) + q.2 * (√T * (b * √(1 - C γ t ^ 2))) := fun q => by ring
  have e : ∀ q : ℝ × ℝ, Complex.exp (((a * (√T * q.1) + b * (√T * (C γ t * q.1 + √(1 - C γ t ^ 2) * q.2)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((inner ℝ q.1 (√T * (a + b * C γ t)) : ℝ) * Complex.I) *
        Complex.exp ((inner ℝ q.2 (√T * (b * √(1 - C γ t ^ 2))) : ℝ) * Complex.I) := fun q => by
    rw [← Complex.exp_add, r]; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring_nf
  simp only [e]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((inner ℝ x (√T * (a + b * C γ t)) : ℝ) * Complex.I))
    (fun y : ℝ => Complex.exp ((inner ℝ y (√T * (b * √(1 - C γ t ^ 2))) : ℝ) * Complex.I)),
    ← charFun_apply, ← charFun_apply, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  have c1 := cov_first γ ht
  have c0 : cov γ 0 0 0 0 = 1 := by rw [cov_self]; simp
  have ct : cov γ t t 0 0 = 1 := by rw [cov_self]; simp
  rw [c0, ct, c1.1, c1.2]
  have h1 := Real.mul_self_sqrt hT
  have h2 := Real.mul_self_sqrt (sub_nonneg.mpr (C_sq_le hγ ht))
  have : -(T * (a * a * 1 + a * b * C γ t + (b * a * C γ t + b * b * 1))) / 2 =
      -((√T * (a + b * C γ t)) ^ 2) / 2 - (√T * (b * √(1 - C γ t ^ 2))) ^ 2 / 2 := by
    have : (√T * (a + b * C γ t)) ^ 2 + (√T * (b * √(1 - C γ t ^ 2))) ^ 2 =
        √T * √T * ((a + b * C γ t) ^ 2 + b ^ 2 * (√(1 - C γ t ^ 2) * √(1 - C γ t ^ 2))) := by ring
    rw [h1, h2] at this
    linear_combination (1 / 2 : ℝ) * this
  rw [this]; push_cast; simp; ring

/-- Correlation of two square-integrable quantities. -/
noncomputable def corr {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ) (X Y : Ξ → ℝ) : ℝ := cov[X, Y; Q] / √(Var[X; Q] * Var[Y; Q])

theorem mix_law {r : ℝ} (hr : r ^ 2 ≤ 1) :
    HasLaw (fun q : ℝ × ℝ => r * q.1 + √(1 - r ^ 2) * q.2) (gaussianReal 0 1) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  refine ⟨by fun_prop, ?_⟩
  haveI : IsProbabilityMeasure (((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun q : ℝ × ℝ => r * q.1 + √(1 - r ^ 2) * q.2) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun u => ?_)
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have e : ∀ q : ℝ × ℝ, Complex.exp ((inner ℝ (r * q.1 + √(1 - r ^ 2) * q.2) u : ℝ) * Complex.I) =
      Complex.exp ((inner ℝ q.1 (r * u) : ℝ) * Complex.I) * Complex.exp ((inner ℝ q.2 (√(1 - r ^ 2) * u) : ℝ) * Complex.I) := fun q => by
    rw [← Complex.exp_add]; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring_nf
  simp only [e]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((inner ℝ x (r * u) : ℝ) * Complex.I))
    (fun y : ℝ => Complex.exp ((inner ℝ y (√(1 - r ^ 2) * u) : ℝ) * Complex.I)),
    ← charFun_apply, ← charFun_apply, charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  have h := Real.sq_sqrt (sub_nonneg.mpr hr)
  have h' : ((√(1 - r ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (r : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, h]; push_cast; ring
  push_cast
  linear_combination (-(u : ℂ) ^ 2 / 2) * h'

/-- Correlations of a standard normal pair with correlation `r`, and of their squares. -/
theorem corr_mix {r : ℝ} (hr : r ^ 2 ≤ 1) :
    corr ((gaussianReal 0 1).prod (gaussianReal 0 1)) (fun q => q.1) (fun q => r * q.1 + √(1 - r ^ 2) * q.2) = r ∧
      corr ((gaussianReal 0 1).prod (gaussianReal 0 1)) (fun q => q.1 ^ 2) (fun q => (r * q.1 + √(1 - r ^ 2) * q.2) ^ 2) = r ^ 2 := by
  set Q := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hm := mix_law hr
  have h1 : HasLaw (fun q : ℝ × ℝ => q.1) (gaussianReal 0 1) Q := measurePreserving_fst.hasLaw
  have h2 : HasLaw (fun q : ℝ × ℝ => q.2) (gaussianReal 0 1) Q := measurePreserving_snd.hasLaw
  have lp : ∀ {X : ℝ × ℝ → ℝ}, HasLaw X (gaussianReal 0 1) Q → MemLp X 2 Q := fun {X} h => by
    have := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
    rw [← h.map_eq] at this
    exact (memLp_map_measure_iff (by fun_prop) h.aemeasurable).mp this
  have v1 : ∀ {X : ℝ × ℝ → ℝ}, HasLaw X (gaussianReal 0 1) Q → Var[X; Q] = 1 := fun {X} h => by
    rw [h.variance_eq, variance_id_gaussianReal]; simp
  have ind : IndepFun (fun q : ℝ × ℝ => q.1) (fun q : ℝ × ℝ => q.2) Q := indepFun_prod measurable_id measurable_id
  constructor
  · rw [corr, v1 h1, v1 hm, mul_one, Real.sqrt_one, div_one]
    have e : (fun q : ℝ × ℝ => r * q.1 + √(1 - r ^ 2) * q.2) = (fun q => r * q.1) + fun q => √(1 - r ^ 2) * q.2 := rfl
    rw [e, covariance_add_right (lp h1) ((lp h1).const_mul r) ((lp h2).const_mul _), covariance_const_mul_right, covariance_const_mul_right,
      ind.covariance_eq_zero (lp h1) (lp h2), covariance_self h1.aemeasurable, v1 h1]
    ring
  · have s1 := EnergyLaw.memLp_sq h1
    have s2 := EnergyLaw.memLp_sq h2
    rw [corr, EnergyLaw.var_sq h1, EnergyLaw.var_sq hm]
    have p1 : MemLp (fun q : ℝ × ℝ => q.1 * q.2) 2 Q := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      have := s1.integrable_mul s2
      exact this.congr (.of_forall fun q => by simp only [Pi.mul_apply]; ring)
    have e : (fun q : ℝ × ℝ => (r * q.1 + √(1 - r ^ 2) * q.2) ^ 2) =
        ((fun q => r ^ 2 * q.1 ^ 2) + fun q => (2 * r * √(1 - r ^ 2)) * (q.1 * q.2)) + fun q => (√(1 - r ^ 2)) ^ 2 * q.2 ^ 2 := by
      funext q; simp only [Pi.add_apply]; ring
    have c1 : cov[fun q : ℝ × ℝ => q.1 ^ 2, fun q => q.1 * q.2; Q] = 0 := by
      rw [covariance_eq_sub s1 p1]
      have i1 : ∫ q, ((fun q : ℝ × ℝ => q.1 ^ 2) * (fun q : ℝ × ℝ => q.1 * q.2)) q ∂Q = 0 := by
        have : ∀ q : ℝ × ℝ, ((fun q : ℝ × ℝ => q.1 ^ 2) * (fun q : ℝ × ℝ => q.1 * q.2)) q = q.1 ^ 3 * q.2 := fun q => by
          simp only [Pi.mul_apply]; ring
        simp only [this]
        rw [integral_prod_mul (fun x : ℝ => x ^ 3) (fun y : ℝ => y), integral_id_gaussianReal, mul_zero]
      have i2 : ∫ q : ℝ × ℝ, q.1 * q.2 ∂Q = 0 := by
        rw [integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y), integral_id_gaussianReal, mul_zero]
      rw [i1, i2, mul_zero, sub_zero]
    have c2 : cov[fun q : ℝ × ℝ => q.1 ^ 2, fun q => q.2 ^ 2; Q] = 0 :=
      (ind.comp (φ := fun x => x ^ 2) (ψ := fun x => x ^ 2) (by fun_prop) (by fun_prop)).covariance_eq_zero s1 s2
    rw [e, covariance_add_right s1 ((s1.const_mul _).add (p1.const_mul _)) (s2.const_mul _),
      covariance_add_right s1 (s1.const_mul _) (p1.const_mul _), covariance_const_mul_right, covariance_const_mul_right,
      covariance_const_mul_right, c1, c2, covariance_self s1.aemeasurable, EnergyLaw.var_sq h1,
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    ring

theorem corr_map {Ξ Ξ' : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ξ'] {Q : Measure Ξ} {Q' : Measure Ξ'} {X Y : Ξ → ℝ} {X' Y' : Ξ' → ℝ}
    (h1 : AEMeasurable (fun p => (X p, Y p)) Q) (h2 : AEMeasurable (fun p => (X' p, Y' p)) Q')
    (h : Q.map (fun p => (X p, Y p)) = Q'.map fun p => (X' p, Y' p)) {f : ℝ → ℝ} (hf : Measurable f) :
    corr Q (fun p => f (X p)) (fun p => f (Y p)) = corr Q' (fun p => f (X' p)) fun p => f (Y' p) := by
  have g1 : Measurable fun z : ℝ × ℝ => f z.1 := hf.comp measurable_fst
  have g2 : Measurable fun z : ℝ × ℝ => f z.2 := hf.comp measurable_snd
  have a : corr Q (fun p => f (X p)) (fun p => f (Y p)) = corr (Q.map fun p => (X p, Y p)) (fun z => f z.1) fun z => f z.2 := by
    rw [corr, corr, covariance_map g1.aestronglyMeasurable g2.aestronglyMeasurable h1, variance_map g1.aemeasurable h1,
      variance_map g2.aemeasurable h1]; rfl
  have b : corr Q' (fun p => f (X' p)) (fun p => f (Y' p)) = corr (Q'.map fun p => (X' p, Y' p)) (fun z => f z.1) fun z => f z.2 := by
    rw [corr, corr, covariance_map g1.aestronglyMeasurable g2.aestronglyMeasurable h2, variance_map g1.aemeasurable h2,
      variance_map g2.aemeasurable h2]; rfl
  rw [a, b, h]

/-- **Correlations of the stationary solution**: `C(t)` for `x` and `C(t)²` for `x²`. -/
theorem corr_solution {γ c T : ℝ} (hγ : 0 ≤ γ) (hT : 0 < T) (hc : c ^ 2 = 2 * γ * T) (hB : IsBrownianReal B P)
    {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z) {t : ℝ} (ht : 0 ≤ t) :
    corr ((therm T).prod P) (fun p => Z p.1 p.2 0 0) (fun p => Z p.1 p.2 t 0) = C γ t ∧
      corr ((therm T).prod P) (fun p => Z p.1 p.2 0 0 ^ 2) (fun p => Z p.1 p.2 t 0 ^ 2) = C γ t ^ 2 := by
  have m0 := (measurable_pi_apply (0 : Fin 2)).comp_aemeasurable (aemeasurable_solution hB hZ (therm T) le_rfl)
  have mt := (measurable_pi_apply (0 : Fin 2)).comp_aemeasurable (aemeasurable_solution hB hZ (therm T) ht)
  have mp : AEMeasurable (fun p : (Fin 2 → ℝ) × Ω => (Z p.1 p.2 0 0, Z p.1 p.2 t 0)) ((therm T).prod P) := m0.prodMk mt
  have hp := pair_law hγ hT.le hc hB hZ ht
  have hq := C_sq_le hγ ht
  obtain ⟨h1, h2⟩ := corr_mix hq
  have sT : 0 < √T := Real.sqrt_pos.mpr hT
  have a1 := corr_map (X := fun p : (Fin 2 → ℝ) × Ω => Z p.1 p.2 0 0) (Y := fun p => Z p.1 p.2 t 0) mp
    (X' := fun q : ℝ × ℝ => √T * q.1) (Y' := fun q : ℝ × ℝ => √T * (C γ t * q.1 + √(1 - C γ t ^ 2) * q.2)) (by fun_prop) hp (f := fun x => x) measurable_id
  have a2 := corr_map (X := fun p : (Fin 2 → ℝ) × Ω => Z p.1 p.2 0 0) (Y := fun p => Z p.1 p.2 t 0) mp
    (X' := fun q : ℝ × ℝ => √T * q.1) (Y' := fun q : ℝ × ℝ => √T * (C γ t * q.1 + √(1 - C γ t ^ 2) * q.2)) (by fun_prop) hp (f := fun x => x ^ 2)
    (by fun_prop)
  have sc : ∀ {a : ℝ}, 0 < a → ∀ {X Y : ℝ × ℝ → ℝ} {Q : Measure (ℝ × ℝ)}, corr Q (fun q => a * X q) (fun q => a * Y q) = corr Q X Y :=
    fun {a} ha {X Y Q} => by
      rw [corr, corr, covariance_const_mul_left, covariance_const_mul_right, variance_const_mul, variance_const_mul,
        show a ^ 2 * Var[X; Q] * (a ^ 2 * Var[Y; Q]) = (a * a) ^ 2 * (Var[X; Q] * Var[Y; Q]) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity), ← mul_assoc, mul_div_mul_left _ _ (by positivity)]
  constructor
  · rw [a1, sc sT, h1]
  · rw [a2]
    simp only [mul_pow]
    rw [sc (by positivity : 0 < √T ^ 2), h2]

/-- **`thm:limit`(iii)**: the integrated autocorrelation times of `x` and `x²` in the stationary solution of the kinetic
Langevin equation are `2 γ` and `(1 + γ²) / γ`. -/
theorem times {γ c T : ℝ} (hγ : 0 < γ) (hT : 0 < T) (hc : c ^ 2 = 2 * γ * T) (hB : IsBrownianReal B P)
    {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z) :
    Tendsto (fun M => 2 * ∫ t in (0 : ℝ)..M, corr ((therm T).prod P) (fun p => Z p.1 p.2 0 0) (fun p => Z p.1 p.2 t 0)) atTop (𝓝 (2 * γ)) ∧
      Tendsto (fun M => 2 * ∫ t in (0 : ℝ)..M, corr ((therm T).prod P) (fun p => Z p.1 p.2 0 0 ^ 2) (fun p => Z p.1 p.2 t 0 ^ 2)) atTop
        (𝓝 ((1 + γ ^ 2) / γ)) := by
  constructor
  · refine (integral_C hγ).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with M hM
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hM] at ht
    exact (corr_solution hγ.le hT hc hB hZ ht.1).1.symm
  · refine (integral_C_sq hγ).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with M hM
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hM] at ht
    exact (corr_solution hγ.le hT hc hB hZ ht.1).2.symm

/-- `prop:ceiling` and the cost formulas of `prop:damping`: with `τ₁ = 2 γ` and `τ₂ = (1 + γ²) / γ` the costs
`σ₁² τ / (2 γₙ)` are `(γ / γₙ) σ₁²` and `σ₁² (γ + γ⁻¹) / (2 γₙ)`. Without refresh the first is `σ₁²`. -/
theorem costs {σ2 γ γn : ℝ} (hγ : 0 < γ) (hn : 0 < γn) : σ2 * (2 * γ) / (2 * γn) = γ / γn * σ2 ∧
    σ2 * ((1 + γ ^ 2) / γ) / (2 * γn) = σ2 * (γ + γ⁻¹) / (2 * γn) ∧ (γ = γn → σ2 * (2 * γ) / (2 * γn) = σ2) := by
  refine ⟨by field_simp, ?_, fun h => by rw [h]; field_simp⟩
  congr 2; field_simp; ring

end RTS.Langevin
