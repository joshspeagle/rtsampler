import RTS.Cost.AdaptiveRuns.EquivariantSamplerBound
import RTS.Cost.CostLaw.EstimatedCovarianceExcess
import RTS.Adjusted.NoisyTests.NoisyTestChain
import RTS.Dynamics.ProductTargets.AcceptanceOfGaussian

/-!
# Examples for the cost bounds (paper: text around `prop:cramer-rao` and `prop:any-rule`)

`info_start` and `info_prior` compute the shift informations of normal laws. `attained` is an equivariant sampler with equality in
`prop:cramer-rao`(ii), and `bad_product` a sampler that uses its absolute position and violates that bound at one center.
    `bayes_start`
shows that every such sampler pays on average over the centers. `any_rule_terms` extends `prop:any-rule` to rules that see every
term of the batch.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.OracleExamples

open Oracle ShiftedNoise GaussianStart
open ConstFrictionMoments (HI)

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The shift information of normal laws -/

/-- `(e^{r t²} - 1) / t² → r`. -/
theorem slope_exp {r : ℝ} (hr : 0 ≤ r) : Tendsto (fun t : ℝ => ENNReal.ofReal (exp (r * t ^ 2) -
    1) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0)
    (𝓝 (ENNReal.ofReal r)) := by
  have h1 : HasDerivAt (fun s : ℝ => exp (r * s)) r 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul r).exp
    simpa using this
  have h2 := hasDerivAt_iff_tendsto_slope_zero.mp h1
  have h3 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_ne_zero 2 ht
  have h4 := (ENNReal.continuous_ofReal.tendsto r).comp (h2.comp h3)
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  have t2 : 0 < t ^ 2 := by positivity
  simp only [Function.comp_apply, zero_add, mul_zero, exp_zero, smul_eq_mul]
  rw [← ENNReal.ofReal_div_of_pos t2]
  congr 1; ring

theorem exp_inner (u : E) : HI (stdGaussian E) (fun y => exp ⟪y, u⟫) (exp (‖u‖ ^ 2 / 2)) := by
  have h := lintegral_exp_inner u
  have m : Measurable fun y : E => exp ⟪y, u⟫ := by fun_prop
  have i : Integrable (fun y : E => exp ⟪y, u⟫) (stdGaussian E) := by
    refine ⟨m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y => (exp_pos _).le), h]
    exact ENNReal.ofReal_lt_top
  refine ⟨i, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => (exp_pos _).le) m.aestronglyMeasurable, h,
    ENNReal.toReal_ofReal (exp_pos _).le]

/-- The density of `N(0, I)`. -/
noncomputable def p0 (y : E) : ℝ := exp (-L0 y)

theorem p0_pos (y : E) : 0 < p0 y := exp_pos _
theorem p0_meas : Measurable (p0 : E → ℝ) := by have := measurable_L0 (E := E); unfold p0; fun_prop
theorem law_p0 : lawOf (p0 : E → ℝ) = stdGaussian E := withDensity_L0
instance : IsProbabilityMeasure (lawOf (p0 : E → ℝ)) := by rw [law_p0]; infer_instance

/-- The chi-square distance of `N(u, I)` from `N(0, I)`. -/
theorem chi_p0 (u : E) : chi (p0 : E → ℝ) u = ENNReal.ofReal (exp (‖u‖ ^ 2) - 1) := by
  have e : ∀ y : E, (p0 (y - u) - p0 y) ^ 2 / p0 y = p0 y * (exp (⟪y, u⟫ - ‖u‖ ^ 2 / 2) - 1) ^ 2 := fun y => by
    have h : p0 (y - u) = p0 y * exp (⟪y, u⟫ - ‖u‖ ^ 2 / 2) := by
      unfold p0; rw [← exp_add]; congr 1; unfold L0; rw [norm_sub_sq_real]; ring
    have := (p0_pos y).ne'
    rw [h]; field_simp
  have mf : Measurable fun y : E => (exp (⟪y, u⟫ - ‖u‖ ^ 2 / 2) - 1) ^ 2 := by fun_prop
  have hi : HI (stdGaussian E) (fun y => (exp (⟪y, u⟫ - ‖u‖ ^ 2 / 2) - 1) ^ 2) (exp (‖u‖ ^ 2) - 1) := by
    have c : HI (stdGaussian E) (fun _ : E => (1 : ℝ)) 1 := ⟨integrable_const _, by simp⟩
    refine ((((exp_inner ((2 : ℝ) • u)).mul (exp (-‖u‖ ^ 2))).sub ((exp_inner u).mul (2 * exp (-‖u‖ ^ 2 / 2)))).add c).congr
      (fun y => ?_) ?_
    · have a1 : exp (-‖u‖ ^ 2) * exp ⟪y, (2 : ℝ) • u⟫ = exp (⟪y, u⟫ - ‖u‖ ^ 2 / 2) ^ 2 := by
        rw [← exp_natCast_mul, ← exp_add, real_inner_smul_right]; congr 1; push_cast; ring
      have a2 : exp (-‖u‖ ^ 2 / 2) * exp ⟪y, u⟫ = exp (⟪y, u⟫ - ‖u‖ ^ 2 / 2) := by rw [← exp_add]; congr 1; ring
      rw [a1, mul_assoc, a2]; ring
    · rw [mul_assoc, ← exp_add, ← exp_add, norm_smul]
      have b1 : -‖u‖ ^ 2 + (‖(2 : ℝ)‖ * ‖u‖) ^ 2 / 2 = ‖u‖ ^ 2 := by norm_num; ring
      have b2 : -‖u‖ ^ 2 / 2 + ‖u‖ ^ 2 / 2 = 0 := by ring
      rw [b1, b2, exp_zero]; ring
  rw [chi]
  simp only [e]
  have := lintegral_lawOf (p := (p0 : E → ℝ)) p0_meas mf.ennreal_ofReal
  simp only [ENNReal.ofReal_mul (p0_pos _).le]
  rw [← this, law_p0, ← ofReal_integral_eq_lintegral_ofReal hi.1 (.of_forall fun y => sq_nonneg _), hi.2]

/-- **`I₀ = 1` for the start `N(0, I)`.** -/
theorem info_start {e : E} (he : ‖e‖ = 1) :
    Tendsto (fun t : ℝ => chi (p0 : E → ℝ) (t • e) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal 1)) := by
  refine (slope_exp zero_le_one).congr fun t => ?_
  rw [chi_p0, norm_smul, he, mul_one, norm_eq_abs, sq_abs, one_mul]

/-- The chi-square distance of `N(-t, v)` from `N(0, v)`. -/
theorem chi_prior {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    ∫⁻ y, ENNReal.ofReal ((gaussianPDFReal 0 v (y + t) - gaussianPDFReal 0 v y) ^ 2 / gaussianPDFReal 0 v y) =
      ENNReal.ofReal (exp ((v : ℝ)⁻¹ * t ^ 2) - 1) := by
  have v0 : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have e : ∀ y, (gaussianPDFReal 0 v (y + t) - gaussianPDFReal 0 v y) ^ 2 / gaussianPDFReal 0 v y =
      gaussianPDFReal 0 v y * (exp (-(t / v) * y - t ^ 2 / (2 * v)) - 1) ^ 2 := fun y => by
    have h : gaussianPDFReal 0 v (y + t) = gaussianPDFReal 0 v y * exp (-(t / v) * y - t ^ 2 / (2 * v)) := by
      simp only [gaussianPDFReal]; rw [mul_assoc _ (exp _), ← exp_add]; congr 2; field_simp; ring
    have := (gaussianPDFReal_pos 0 v y hv).ne'
    rw [h]; field_simp
  have ex : ∀ s : ℝ, HI (gaussianReal 0 v) (fun y => exp (s * y)) (exp (v * s ^ 2 / 2)) := fun s => by
    refine ⟨integrable_exp_mul_gaussianReal s, ?_⟩
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) s
    simpa [mgf] using this
  have mf : Measurable fun y : ℝ => (exp (-(t / v) * y - t ^ 2 / (2 * v)) - 1) ^ 2 := by fun_prop
  have hi : HI (gaussianReal 0 v) (fun y => (exp (-(t / v) * y - t ^ 2 / (2 * v)) - 1) ^ 2) (exp ((v : ℝ)⁻¹ * t ^ 2) - 1) := by
    have c : HI (gaussianReal 0 v) (fun _ : ℝ => (1 : ℝ)) 1 := ⟨integrable_const _, by simp⟩
    refine ((((ex (-(2 * t / v))).mul (exp (-(t ^ 2 / v)))).sub ((ex (-(t / v))).mul (2 * exp (-(t ^ 2 / (2 * v)))))).add c).congr
      (fun y => ?_) ?_
    · have a1 : exp (-(t ^ 2 / v)) * exp (-(2 * t / v) * y) = exp (-(t / v) * y - t ^ 2 / (2 * v)) ^ 2 := by
        rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; field_simp; ring
      have a2 : exp (-(t ^ 2 / (2 * v))) * exp (-(t / v) * y) = exp (-(t / v) * y - t ^ 2 / (2 * v)) := by
        rw [← exp_add]; congr 1; ring
      rw [a1, mul_assoc, a2]; ring
    · rw [mul_assoc, ← exp_add, ← exp_add]
      have b1 : -(t ^ 2 / v) + v * (-(2 * t / v)) ^ 2 / 2 = (v : ℝ)⁻¹ * t ^ 2 := by field_simp; ring
      have b2 : -(t ^ 2 / (2 * v)) + v * (-(t / v)) ^ 2 / 2 = 0 := by field_simp; ring
      rw [b1, b2, exp_zero]; ring
  simp only [e, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v _)]
  rw [← hi.2, ofReal_integral_eq_lintegral_ofReal hi.1 (.of_forall fun y => sq_nonneg _), gaussianReal_of_var_ne_zero 0 hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 v) mf.ennreal_ofReal]
  rfl

/-- **`I_p = τ⁻²` for the prior `N(0, τ²)`.** -/
theorem info_prior {τ : ℝ} (hτ : 0 < τ) : Tendsto (fun t : ℝ => (∫⁻ y,
    ENNReal.ofReal ((gaussianPDFReal 0 (τ ^ 2).toNNReal (y + t) -
      gaussianPDFReal 0 (τ ^ 2).toNNReal y) ^ 2 / gaussianPDFReal 0 (τ ^ 2).toNNReal y)) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0)
    (𝓝 (ENNReal.ofReal (τ ^ 2)⁻¹)) := by
  have h2 : 0 < τ ^ 2 := by positivity
  refine (slope_exp (r := (τ ^ 2)⁻¹) (by positivity)).congr fun t => ?_
  rw [chi_prior (Real.toNNReal_pos.mpr h2).ne', Real.coe_toNNReal _ h2.le]

theorem law_prior {v : ℝ≥0} (hv : v ≠ 0) : lawOf (gaussianPDFReal 0 v) = gaussianReal 0 v := by
  rw [gaussianReal_of_var_ne_zero 0 hv]; rfl

/-! ### Priors on the center -/

section Prior

variable {W : Type*} [MeasurableSpace W]

/-- `prop:cramer-rao`(iii) with the prior `N(0, τ²)`. -/
theorem prior_bound (S : Sampler W E) {σ τ : ℝ} (σ0 : 0 < σ) (τ0 : 0 < τ) {ν : Measure W} [IsProbabilityMeasure ν] (c₀ :
    E) {e : E}
    (he : ‖e‖ = 1) (m : ℕ) {B : ℝ} (hB : ∀ c w ζ, grads S σ c m w ζ ≤ B) {T : W × (ℕ → E) → ℝ} (mT : Measurable T)
    (h2 : MemLp (fun ω : (ℝ × W) × (ℕ → E) => T (ω.1.2, run S σ (c₀ + ω.1.1 • e) ω.1.2 ω.2 m) - ω.1.1) 2
      (((gaussianReal 0 (τ ^ 2).toNNReal).prod ν).prod (PN E))) :
    σ ^ 2 ≤ (∫ ω : (ℝ × W) × (ℕ → E), (T (ω.1.2, run S σ (c₀ + ω.1.1 • e) ω.1.2 ω.2 m) - ω.1.1) ^ 2
        ∂((gaussianReal 0 (τ ^ 2).toNNReal).prod ν).prod (PN E)) * (σ ^ 2 * (τ ^ 2)⁻¹ +
      ∫ ω : (ℝ × W) × (ℕ → E), grads S σ (c₀ + ω.1.1 • e) m ω.1.2 ω.2 ∂((gaussianReal 0 (τ ^ 2).toNNReal).prod ν).prod
          (PN E)) := by
  have hv : (τ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have : IsProbabilityMeasure (lawOf (gaussianPDFReal 0 (τ ^ 2).toNNReal)) := by rw [law_prior hv]; infer_instance
  have h := cramer_rao_bayes S σ0 (measurable_gaussianPDFReal 0 _) (fun y => gaussianPDFReal_pos 0 _ y hv) (ν := ν) c₀ he m hB
    (by positivity) (info_prior τ0) mT (by rw [law_prior hv]; exact h2)
  rwa [law_prior hv] at h

/-- With a mean cost of at most `n` the mean squared error is at least `σ₁² / (n + σ₁² / τ²)`. -/
theorem prior_floor (S : Sampler W E) {σ τ : ℝ} (σ0 : 0 < σ) (τ0 : 0 < τ) {ν : Measure W} [IsProbabilityMeasure ν] (c₀ :
    E) {e : E}
    (he : ‖e‖ = 1) (m : ℕ) {B : ℝ} (hB : ∀ c w ζ, grads S σ c m w ζ ≤ B) {T : W × (ℕ → E) → ℝ} (mT : Measurable T)
    (h2 : MemLp (fun ω : (ℝ × W) × (ℕ → E) => T (ω.1.2, run S σ (c₀ + ω.1.1 • e) ω.1.2 ω.2 m) - ω.1.1) 2
      (((gaussianReal 0 (τ ^ 2).toNNReal).prod ν).prod (PN E))) {n : ℝ} (n0 : 0 < n)
    (hn : ∫ ω : (ℝ × W) × (ℕ → E), grads S σ (c₀ + ω.1.1 • e) m ω.1.2 ω.2 ∂((gaussianReal 0 (τ ^ 2).toNNReal).prod
        ν).prod (PN E) ≤ n) :
    σ ^ 2 / (n + σ ^ 2 / τ ^ 2) ≤ ∫ ω : (ℝ × W) × (ℕ → E), (T (ω.1.2, run S σ (c₀ + ω.1.1 • e) ω.1.2 ω.2 m) - ω.1.1) ^ 2
        ∂((gaussianReal 0 (τ ^ 2).toNNReal).prod ν).prod (PN E) := by
  have h := prior_bound S σ0 τ0 c₀ he m hB mT h2
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => sq_nonneg _))
  rw [div_eq_mul_inv]; linarith

theorem floor_tendsto {σ n : ℝ} (n0 : 0 < n) : Tendsto (fun τ : ℝ => σ ^ 2 / (n + σ ^ 2 / τ ^ 2)) atTop (𝓝 (σ ^ 2 / n)) := by
  have h1 : Tendsto (fun τ : ℝ => σ ^ 2 / τ ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h2 : Tendsto (fun τ : ℝ => σ ^ 2 / (n + σ ^ 2 / τ ^ 2)) atTop (𝓝 (σ ^ 2 / (n + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add h1) (by simpa using n0.ne')
  rwa [add_zero] at h2

end Prior

/-! ### Moments along measure-preserving maps -/

theorem HI_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {g : α → β}
    (hg : MeasurePreserving g μ ν) {f : β → ℝ} {v : ℝ} (h : HI ν f v) : HI μ (fun a => f (g a)) v := by
  refine ⟨hg.integrable_comp_of_integrable h.1, ?_⟩
  rw [← h.2, ← hg.map_eq, integral_map hg.measurable.aemeasurable (by rw [hg.map_eq]; exact h.1.aestronglyMeasurable)]

theorem HI_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → ℝ} {g : β → ℝ} {a b : ℝ} (h : HI μ f a) (h' : HI ν g b) : HI (μ.prod ν) (fun q => f q.1 * g q.2) (a * b) :=
  ⟨h.1.mul_prod h'.1, by rw [integral_prod_mul, h.2, h'.2]⟩

theorem HI_var {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {X : α → ℝ} {a b : ℝ} (mX : Measurable X)
    (h1 : HI μ X a) (h2 : HI μ (fun ω => X ω ^ 2) b) : MemLp X 2 μ ∧ Var[X; μ] = b - a ^ 2 := by
  have L : MemLp X 2 μ := (memLp_two_iff_integrable_sq mX.aestronglyMeasurable).mpr h2.1
  refine ⟨L, ?_⟩
  rw [variance_eq_sub L]
  simp only [Pi.pow_apply]
  rw [h2.2, h1.2]

theorem HI_one {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] : HI μ (fun _ => (1 : ℝ)) 1 :=
  ⟨integrable_const _, by simp⟩

/-- The start and the first noise vector are independent. -/
theorem first_two {V W : Type*} [MeasurableSpace V] [MeasurableSpace W] (μ : Measure V) [IsProbabilityMeasure μ] (ν : Measure W)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (fun ω : (V × W) × (ℕ → E) => (ω.1.1, ω.2 0)) ((μ.prod ν).prod (PN E)) (μ.prod (stdGaussian E)) := by
  have h : MeasurePreserving (fun ζ : ℕ → E => ζ 0) (PN E) (stdGaussian E) :=
    ⟨measurable_pi_apply 0, infinitePi_map_eval (fun _ : ℕ => stdGaussian E) 0⟩
  exact (measurePreserving_fst (μ := μ) (ν := ν)).prod h

/-! ### The equality case -/

/-- One query of size `B` at the initial state. -/
noncomputable def one (B : ℝ) (B0 : 0 ≤ B) : Equi Unit E where
  offset _ _ := 0
  batch k _ := if k = 0 then B else 0
  mo _ := measurable_const
  mb _ := measurable_const
  b0 k _ := by split_ifs; exacts [B0, le_rfl]

theorem run_one {B : ℝ} (B0 : 0 < B) (σ : ℝ) (c x : E) (w : Unit) (ζ : ℕ → E) :
    run (one B B0.le).toSampler σ c (x, w) ζ 1 0 = -(x - c) + (σ / √B) • ζ 0 := by
  rw [run_succ, Function.update_self]
  change (if (if (0:ℕ) = 0 then B else 0) = 0 then (0:E) else -(x + 0 - c) + (σ / √(if (0:ℕ) = 0 then B else 0)) • ζ 0) = _
  rw [if_pos rfl, if_neg B0.ne', add_zero]

/-- **Equality in `prop:cramer-rao`(ii)**, in every dimension: the start is `c + y₀` with `y₀ ~ N(0, I)`,
    the sampler makes one query
of size `B` and records `start + B / (σ₁² + B) a₁`. -/
theorem attained {σ B : ℝ} (σ0 : 0 < σ) (B0 : 0 < B) (c : E) {e : E} (he : ‖e‖ = 1) {xbar : (E × Unit) × (ℕ → E) → ℝ}
    (hx : ∀ ω, xbar ω = ((1 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin 1, ⟪c + ω.1.1 + (B / (σ ^ 2 + B)) •
      run (one B B0.le).toSampler σ c (c + ω.1.1, ω.1.2) ω.2 1 0, e⟫) (ν : Measure Unit) [IsProbabilityMeasure ν] :
    MemLp xbar 2 (((lawOf (p0 : E → ℝ)).prod ν).prod (PN E)) ∧
    Var[xbar; ((lawOf (p0 : E → ℝ)).prod ν).prod (PN E)] * (σ ^ 2 * 1 +
      ∫ ω : (E × Unit) × (ℕ → E), grads (one B B0.le).toSampler σ c 1 (c + ω.1.1, ω.1.2) ω.2
        ∂((lawOf (p0 : E → ℝ)).prod ν).prod (PN E)) = σ ^ 2 := by
  have sb : 0 < σ ^ 2 + B := by positivity
  have rB : √B ^ 2 = B := sq_sqrt B0.le
  have rB0 : √B ≠ 0 := (sqrt_pos.mpr B0).ne'
  obtain ⟨α, hα⟩ : ∃ α, α = σ ^ 2 / (σ ^ 2 + B) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = B / (σ ^ 2 + B) * (σ / √B) := ⟨_, rfl⟩
  have ex : ∀ ω, xbar ω = ⟪c, e⟫ + (α * ⟪ω.1.1, e⟫ + β * ⟪ω.2 0, e⟫) := fun ω => by
    rw [hx, run_one B0]
    simp only [univ_unique, sum_const, card_singleton, one_smul, Nat.cast_one, inv_one, one_mul, smul_add, smul_smul,
        add_sub_cancel_left]
    simp only [inner_add_left, real_inner_smul_left, smul_neg, inner_neg_left]
    rw [← hβ, hα]
    have : B / (σ ^ 2 + B) = 1 - σ ^ 2 / (σ ^ 2 + B) := by field_simp; ring
    rw [this]; ring
  have s1 : HI (stdGaussian E) (fun y => ⟪y, e⟫) 0 := (MidpointOrder.std_pow e 1).congr (fun _ => pow_one _) (by
    simp [ConstFrictionMoments.mom])
  have s2 : HI (stdGaussian E) (fun y => ⟪y, e⟫ ^ 2) 1 := (MidpointOrder.std_pow e 2).congr (fun _ => rfl) (by
    simp [ConstFrictionMoments.mom, he])
  have o : HI (stdGaussian E) (fun _ => (1 : ℝ)) 1 := HI_one
  have mp := first_two (E := E) (stdGaussian E) ν
  have a1 := HI_mp mp (HI_prod s1 o)
  have a2 := HI_mp mp (HI_prod o s1)
  have b1 := HI_mp mp (HI_prod s2 o)
  have b2 := HI_mp mp (HI_prod o s2)
  have b3 := HI_mp mp (HI_prod s1 s1)
  have c0 : HI (((stdGaussian E).prod ν).prod (PN E)) (fun _ => (1 : ℝ)) 1 := HI_one
  have m1 : HI (((stdGaussian E).prod ν).prod (PN E)) xbar ⟪c, e⟫ :=
    ((c0.mul ⟪c, e⟫).add ((a1.mul α).add (a2.mul β))).congr (fun ω => by rw [ex]; ring) (by ring)
  have m2 : HI (((stdGaussian E).prod ν).prod (PN E)) (fun ω => xbar ω ^ 2) (⟪c, e⟫ ^ 2 + (α ^ 2 + β ^ 2)) :=
    ((c0.mul (⟪c, e⟫ ^ 2)).add (((a1.mul (2 * ⟪c, e⟫ * α)).add (a2.mul (2 * ⟪c, e⟫ * β))).add
      (((b1.mul (α ^ 2)).add (b2.mul (β ^ 2))).add (b3.mul (2 * α * β))))).congr (fun ω => by rw [ex]; ring) (by ring)
  have mx : Measurable xbar := by
    have : xbar = fun ω => ⟪c, e⟫ + (α * ⟪ω.1.1, e⟫ + β * ⟪ω.2 0, e⟫) := funext ex
    rw [this]; fun_prop
  obtain ⟨L, hV⟩ := HI_var mx m1 m2
  rw [law_p0]
  refine ⟨L, ?_⟩
  have hg : ∀ ω : (E × Unit) × (ℕ → E), grads (one B B0.le).toSampler σ c 1 (c + ω.1.1, ω.1.2) ω.2 = B := fun ω => by
    rw [grads, sum_range_one]
    change (if (0:ℕ) = 0 then B else 0) = B
    exact if_pos rfl
  simp only [hg]
  rw [hV, hα, hβ, integral_const, probReal_univ, one_smul]
  have : B / (σ ^ 2 + B) * (σ / √B) = √B * σ / (σ ^ 2 + B) := by
    field_simp; rw [rB]
  rw [this, div_pow, div_pow, mul_pow, rB]
  field_simp; ring

/-! ### A rule that looks at its absolute position -/

/-- The factor of the standard normal density on `ℝ`. -/
noncomputable def kk : ℝ := (√(2 * π))⁻¹

theorem p0_real (y : ℝ) : p0 y = kk * exp (-(y ^ 2 / 2)) := by
  unfold p0 L0 kk
  rw [neg_add, exp_add, mul_comm, Module.finrank_self, norm_eq_abs, sq_abs]
  congr 1
  rw [sqrt_eq_rpow, ← rpow_neg (by positivity), rpow_def_of_pos (by positivity)]
  congr 1; push_cast; ring

/-- Moments of the truncated normal law as integrals over an interval. -/
theorem trunc {h : ℝ → ℝ} (mh : Measurable h) {a C : ℝ} (a0 : 0 ≤ a) (hb : ∀ y, |y| < a → |h y| ≤ C) :
    HI (lawOf (p0 : ℝ → ℝ)) (fun y => if |y| < a then h y else 0) (kk * ∫ y in (-a)..a, h y * exp (-(y ^ 2 / 2))) := by
  have ms : MeasurableSet {y : ℝ | |y| < a} := measurableSet_lt (by fun_prop) measurable_const
  refine ⟨Integrable.of_bound (C := max C 0) (Measurable.ite ms mh measurable_const).aestronglyMeasurable (.of_forall fun
      y => ?_), ?_⟩
  · split_ifs with hy
    · exact (hb y hy).trans (le_max_left _ _)
    · simp
  · rw [lawOf, integral_withDensity_eq_integral_toReal_smul p0_meas.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have e : ∀ y : ℝ, (ENNReal.ofReal (p0 y)).toReal • (if |y| < a then h y else 0) =
        (Set.Ioo (-a) a).indicator (fun y => kk * (h y * exp (-(y ^ 2 / 2)))) y := fun y => by
      rw [ENNReal.toReal_ofReal (p0_pos y).le, Set.indicator_apply]
      by_cases hy : |y| < a
      · rw [if_pos hy, if_pos (Set.mem_Ioo.mpr (abs_lt.mp hy)), p0_real, smul_eq_mul]; ring
      · rw [if_neg hy, if_neg (fun h => hy (abs_lt.mpr (Set.mem_Ioo.mp h))), smul_zero]
    simp only [e]
    rw [integral_indicator measurableSet_Ioo, integral_const_mul, intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo]

theorem kk_bounds : 0.39894 < kk ∧ kk < 0.39895 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have p : 0 < 2 * π := by positivity
  have k0 : 0 < kk := by unfold kk; positivity
  have k2 : kk ^ 2 * (2 * π) = 1 := by
    unfold kk; rw [inv_pow, sq_sqrt p.le]; exact inv_mul_cancel₀ p.ne'
  constructor
  · by_contra h
    have := pow_le_pow_left₀ k0.le (not_lt.mp h) 2
    nlinarith
  · by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 2
    nlinarith

/-- `e^{-y²/2}` against its Taylor polynomial on `|y| ≤ r`. -/
theorem taylor_gen {y r : ℝ} (hy : |y| ≤ r) (hr : r ^ 2 / 2 ≤ 1) : |exp (-(y ^ 2 / 2)) -
    (1 - y ^ 2 / 2 + y ^ 4 / 8 - y ^ 6 / 48 + y ^ 8 / 384 - y ^ 10 / 3840)| ≤ (r ^ 2 / 2) ^ 6 * (7 / 4320) := by
  have h2 : y ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have ha : |-(y ^ 2 / 2)| = y ^ 2 / 2 := by rw [abs_neg, abs_of_nonneg (by positivity)]
  have h := Real.exp_bound (x := -(y ^ 2 / 2)) (by rw [ha]; linarith) (n := 6) (by norm_num)
  rw [ha] at h
  have e : ∑ m ∈ range 6, (-(y ^ 2 / 2)) ^ m / (m.factorial : ℝ) =
      1 - y ^ 2 / 2 + y ^ 4 / 8 - y ^ 6 / 48 + y ^ 8 / 384 - y ^ 10 / 3840 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  rw [e] at h
  refine h.trans ?_
  have h6 : (y ^ 2 / 2) ^ 6 ≤ (r ^ 2 / 2) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
  refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans (le_of_eq ?_)
  norm_num [Nat.factorial]

theorem taylor {y : ℝ} (hy : |y| ≤ 0.85) : |exp (-(y ^ 2 / 2)) -
    (1 - y ^ 2 / 2 + y ^ 4 / 8 - y ^ 6 / 48 + y ^ 8 / 384 - y ^ 10 / 3840)| ≤ 4e-6 :=
  (taylor_gen hy (by norm_num)).trans (by norm_num)

/-- An interval integral against the Taylor polynomial. -/
theorem taylor_int {h H : ℝ → ℝ} (ch : Continuous h) (h0 : ∀ y, 0 ≤ h y) {c : ℝ} (hc : ∀ y, |y| ≤ 0.85 → h y ≤ c)
    (hH : ∀ y, HasDerivAt H (h y * (1 - y ^ 2 / 2 + y ^ 4 / 8 - y ^ 6 / 48 + y ^ 8 / 384 - y ^ 10 / 3840)) y) :
    |(∫ y in (-0.85:ℝ)..0.85, h y * exp (-(y ^ 2 / 2))) - (H 0.85 - H (-0.85))| ≤ 4e-6 * c * 1.7 := by
  have i1 : IntervalIntegrable (fun y => h y * exp (-(y ^ 2 / 2))) volume (-0.85) 0.85 :=
    (by fun_prop : Continuous fun y => h y * exp (-(y ^ 2 / 2))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y => h y * (1 - y ^ 2 / 2 + y ^ 4 / 8 - y ^ 6 / 48 + y ^ 8 / 384 -
      y ^ 10 / 3840)) volume (-0.85) 0.85 :=
    (by fun_prop : Continuous fun y =>
      h y * (1 - y ^ 2 / 2 + y ^ 4 / 8 - y ^ 6 / 48 + y ^ 8 / 384 - y ^ 10 / 3840)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hH y) i2, ← intervalIntegral.integral_sub i1 i2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-0.85:ℝ)) (b := 0.85) (C := 4e-6 * c)
    (f := fun y => h y * exp (-(y ^ 2 / 2)) - h y * (1 - y ^ 2 / 2 + y ^ 4 / 8 - y ^ 6 / 48 + y ^ 8 / 384 -
        y ^ 10 / 3840)) (fun y hy => by
      rw [Set.uIoc_of_le (by norm_num)] at hy
      have hy' : |y| ≤ 0.85 := abs_le.mpr ⟨hy.1.le, hy.2⟩
      rw [← mul_sub, norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (h0 y), mul_comm]
      exact mul_le_mul (taylor hy') (hc y hy') (h0 y) (by norm_num))
  rw [norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [abs_of_nonneg (by norm_num)]; norm_num

/-- `P(|y| < 0.85)` and `E[y²; |y| < 0.85]` for the standard normal law. -/
theorem masses : (0.60466 < kk * ∫ y in (-0.85:ℝ)..0.85, (1:ℝ) * exp (-(y ^ 2 / 2))) ∧
    (kk * ∫ y in (-0.85:ℝ)..0.85, (1:ℝ) * exp (-(y ^ 2 / 2))) < 0.6047 ∧
    (0.13209 < kk * ∫ y in (-0.85:ℝ)..0.85, y ^ 2 * exp (-(y ^ 2 / 2))) ∧
    (kk * ∫ y in (-0.85:ℝ)..0.85, y ^ 2 * exp (-(y ^ 2 / 2))) < 0.13211 := by
  obtain ⟨k1, k2⟩ := kk_bounds
  have d : ∀ (n : ℕ) (y : ℝ), HasDerivAt (fun y : ℝ => y ^ (n + 1) / (n + 1)) (y ^ n) y := fun n y => by
    have := (hasDerivAt_pow (n + 1) y).div_const (n + 1 : ℝ)
    refine this.congr_deriv ?_
    have : (n + 1 : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]; push_cast; field_simp
  have t0 := taylor_int (h := fun _ => 1) (c := 1) (H := fun y => y ^ (0 + 1) / ((0:ℕ) + 1) - y ^ (2 + 1) / ((2:ℕ) + 1) / 2 +
      y ^ (4 + 1) / ((4:ℕ) + 1) / 8 - y ^ (6 + 1) / ((6:ℕ) + 1) / 48 + y ^ (8 + 1) / ((8:ℕ) + 1) / 384 -
      y ^ (10 + 1) / ((10:ℕ) + 1) / 3840) continuous_const (fun _ => zero_le_one) (fun _ _ => le_rfl) (fun y =>
      (((((d 0 y).sub ((d 2 y).div_const 2)).add ((d 4 y).div_const 8)).sub ((d 6 y).div_const 48)).add
        ((d 8 y).div_const 384)).sub ((d 10 y).div_const 3840) |>.congr_deriv (by ring))
  have t2 := taylor_int (h := fun y => y ^ 2) (c := 0.7225) (H := fun y => y ^ (2 + 1) / ((2:ℕ) + 1) - y ^ (4 +
      1) / ((4:ℕ) + 1) / 2 +
      y ^ (6 + 1) / ((6:ℕ) + 1) / 8 - y ^ (8 + 1) / ((8:ℕ) + 1) / 48 + y ^ (10 + 1) / ((10:ℕ) + 1) / 384 -
      y ^ (12 + 1) / ((12:ℕ) + 1) / 3840) (by fun_prop) (fun _ => sq_nonneg _) (fun y hy => by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg y) hy 2).trans (by norm_num)) (fun y =>
      (((((d 2 y).sub ((d 4 y).div_const 2)).add ((d 6 y).div_const 8)).sub ((d 8 y).div_const 48)).add
        ((d 10 y).div_const 384)).sub ((d 12 y).div_const 3840) |>.congr_deriv (by ring))
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ y in (-0.85:ℝ)..0.85, (1:ℝ) * exp (-(y ^ 2 / 2)) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = ∫ y in (-0.85:ℝ)..0.85, y ^ 2 * exp (-(y ^ 2 / 2)) := ⟨_, rfl⟩
  rw [← hA] at t0 ⊢
  rw [← hA2] at t2 ⊢
  rw [abs_le] at t0 t2
  norm_num at t0 t2
  obtain ⟨a1, a2⟩ := t0
  obtain ⟨b1, b2⟩ := t2
  have A0 : (0:ℝ) < A := by linarith
  have A20 : (0:ℝ) < A2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The rule that stops at once when its start lies within `0.85` of zero. Otherwise it queries its start with `B = 3`. -/
noncomputable def peek : Sampler (ℝ × Unit) ℝ where
  query _ z := z.1.1
  batch k z := if k = 0 ∧ 0.85 ≤ |z.1.1| then 3 else 0
  mq _ := measurable_fst.fst
  mb k := by
    refine Measurable.ite ?_ measurable_const measurable_const
    by_cases h : k = 0
    · simp only [h, true_and]; exact measurableSet_le measurable_const (by fun_prop)
    · simp [h]
  b0 k _ := by split_ifs <;> norm_num

theorem peek_batch (z : (ℝ × Unit) × (ℕ → ℝ)) : peek.batch 0 z = if |z.1.1| < 0.85 then 0 else 3 := by
  change (if (0:ℕ) = 0 ∧ 0.85 ≤ |z.1.1| then (3:ℝ) else 0) = _
  by_cases h : |z.1.1| < 0.85
  · rw [if_pos h, if_neg (fun h' => absurd h'.2 (not_le.mpr h))]
  · rw [if_neg h, if_pos ⟨rfl, not_lt.mp h⟩]

theorem run_peek (c : ℝ) (q : ℝ × Unit) (ζ : ℕ → ℝ) :
    run peek 1 c q ζ 1 0 = if |q.1| < 0.85 then 0 else -(q.1 - c) + (√3)⁻¹ * ζ 0 := by
  rw [run_succ, Function.update_self, answer, peek_batch]
  by_cases h : |q.1| < 0.85
  · rw [if_pos h, if_pos h, if_pos rfl]
  · rw [if_neg h, if_neg h, if_neg (by norm_num), smul_eq_mul, one_div]; rfl

/-- Its batch size depends on the absolute position of the start, so it is not equivariant. -/
theorem peek_not_equi (S : Equi Unit ℝ) : S.toSampler ≠ peek := fun h => by
  have h1 := peek_batch ((0, ()), 0)
  have h2 := peek_batch ((1, ()), 0)
  rw [← h] at h1 h2
  have : S.toSampler.batch 0 ((0, ()), 0) = S.toSampler.batch 0 ((1, ()), 0) := rfl
  rw [h1, h2] at this
  norm_num at this

theorem std_real (j : ℕ) : HI (stdGaussian ℝ) (fun y => y ^ j) (ConstFrictionMoments.mom j 0 1) := by
  have h := MidpointOrder.std_pow (1 : ℝ) j
  simp only [norm_one, one_pow] at h
  exact h.congr (fun y => by simp) rfl

/-- **The product of the rule `peek` at the center `0`** is `0.577`, below the bound `σ₁² =
    1` for equivariant samplers. After a query the
rule records its start plus the answer. -/
theorem peek_product (ν : Measure Unit) [IsProbabilityMeasure ν] {xbar : (ℝ × Unit) × (ℕ → ℝ) → ℝ}
    (hx : ∀ ω, xbar ω = ω.1.1 + run peek 1 0 ω.1 ω.2 1 0) :
    MemLp xbar 2 (((lawOf (p0 : ℝ → ℝ)).prod ν).prod (PN ℝ)) ∧
    0.5767 < Var[xbar; ((lawOf (p0 : ℝ → ℝ)).prod ν).prod (PN ℝ)] *
      (1 ^ 2 * 1 + ∫ ω : (ℝ × Unit) × (ℕ → ℝ), grads peek 1 0 1 ω.1 ω.2 ∂((lawOf (p0 : ℝ → ℝ)).prod ν).prod (PN ℝ)) ∧
    Var[xbar; ((lawOf (p0 : ℝ → ℝ)).prod ν).prod (PN ℝ)] *
      (1 ^ 2 * 1 + ∫ ω : (ℝ × Unit) × (ℕ → ℝ), grads peek 1 0 1 ω.1 ω.2 ∂((lawOf (p0 : ℝ → ℝ)).prod ν).prod (PN ℝ)) < 0.5769 := by
  obtain ⟨m1, m2, m3, m4⟩ := masses
  have t0 := trunc (h := fun _ => (1:ℝ)) measurable_const (a := 0.85) (C := 1) (by norm_num) (fun y _ => by simp)
  have t2 := trunc (h := fun y => y ^ 2) (by fun_prop) (a := 0.85) (C := 0.7225) (by norm_num) (fun y hy => by
    rw [abs_of_nonneg (sq_nonneg y), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg y) hy.le 2).trans (by norm_num))
  have t1 := trunc (h := fun y => y) measurable_id (a := 0.85) (C := 0.85) (by norm_num) (fun y hy => hy.le)
  have o1 : ∫ y in (-0.85:ℝ)..0.85, y * exp (-(y ^ 2 / 2)) = 0 := by
    have d : ∀ y : ℝ, HasDerivAt (fun y : ℝ => -exp (-(y ^ 2 / 2))) (y * exp (-(y ^ 2 / 2))) y := fun y => by
      have := (((hasDerivAt_pow 2 y).div_const 2).neg.exp).neg
      refine this.congr_deriv ?_
      simp only [Pi.neg_apply]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y)
      ((by fun_prop : Continuous fun y : ℝ => y * exp (-(y ^ 2 / 2))).intervalIntegrable _ _)]
    norm_num
  rw [o1, mul_zero] at t1
  obtain ⟨J, hJ⟩ : ∃ J, J = kk * ∫ y in (-0.85:ℝ)..0.85, (1:ℝ) * exp (-(y ^ 2 / 2)) := ⟨_, rfl⟩
  obtain ⟨J2, hJ2⟩ : ∃ J2, J2 = kk * ∫ y in (-0.85:ℝ)..0.85, y ^ 2 * exp (-(y ^ 2 / 2)) := ⟨_, rfl⟩
  rw [← hJ] at m1 m2 t0
  rw [← hJ2] at m3 m4 t2
  have z1 : HI (stdGaussian ℝ) (fun y => y) 0 := (std_real 1).congr (fun _ => pow_one _) (by simp [ConstFrictionMoments.mom])
  have z2 : HI (stdGaussian ℝ) (fun y => y ^ 2) 1 := (std_real 2).congr (fun _ => rfl) (by simp [ConstFrictionMoments.mom])
  have o : HI (stdGaussian ℝ) (fun _ => (1 : ℝ)) 1 := HI_one
  have o' : HI (lawOf (p0 : ℝ → ℝ)) (fun _ => (1 : ℝ)) 1 := HI_one
  have mp := first_two (E := ℝ) (lawOf (p0 : ℝ → ℝ)) ν
  have q := o'.sub t0
  have s3 : ((√3)⁻¹) ^ 2 = (1 / 3 : ℝ) := by rw [inv_pow, sq_sqrt (by norm_num)]; norm_num
  have ex : ∀ ω, xbar ω = if |ω.1.1| < 0.85 then ω.1.1 else (√3)⁻¹ * ω.2 0 := fun ω => by
    rw [hx, run_peek]; split_ifs <;> ring
  have mx : Measurable xbar := by
    rw [funext ex]
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)
  have h1 : HI (((lawOf (p0 : ℝ → ℝ)).prod ν).prod (PN ℝ)) xbar 0 :=
    ((HI_mp mp (HI_prod t1 o)).add ((HI_mp mp (HI_prod q z1)).mul (√3)⁻¹)).congr
      (fun ω => by rw [ex]; split_ifs <;> ring) (by ring)
  have h2 : HI (((lawOf (p0 : ℝ → ℝ)).prod ν).prod (PN ℝ)) (fun ω => xbar ω ^ 2) (J2 + (1 - J) / 3) :=
    ((HI_mp mp (HI_prod t2 o)).add ((HI_mp mp (HI_prod q z2)).mul (1 / 3))).congr
      (fun ω => by
        rw [ex]
        split_ifs
        · ring
        · rw [mul_pow, s3]; ring) (by ring)
  have h3 : HI (((lawOf (p0 : ℝ → ℝ)).prod ν).prod (PN ℝ)) (fun ω => grads peek 1 0 1 ω.1 ω.2) (3 * (1 - J)) :=
    ((HI_mp mp (HI_prod q o)).mul 3).congr (fun ω => by
      rw [grads, sum_range_one, peek_batch]
      split_ifs <;> ring) (by ring)
  obtain ⟨L, hV⟩ := HI_var mx h1 h2
  refine ⟨L, ?_, ?_⟩ <;> rw [hV, h3.2] <;> nlinarith

/-! ### Averages over the center for a start `c + y₀` -/

section BayesStart

variable {W : Type*} [MeasurableSpace W]

theorem law_mul {p₁ : ℝ → ℝ} {p₂ : E → ℝ} (m1 : Measurable p₁) (m2 : Measurable p₂) (h1 : ∀ y, 0 < p₁ y)
    [IsProbabilityMeasure (lawOf p₂)] : lawOf (fun q : ℝ × E => p₁ q.1 * p₂ q.2) = (lawOf p₁).prod (lawOf p₂) := by
  have : SFinite ((volume : Measure E).withDensity fun y => ENNReal.ofReal (p₂ y)) :=
    inferInstanceAs (SFinite (lawOf p₂))
  unfold lawOf
  rw [Measure.volume_eq_prod, prod_withDensity m1.ennreal_ofReal m2.ennreal_ofReal]
  congr 1
  funext q
  exact ENNReal.ofReal_mul (h1 _).le

instance : (volume : Measure (ℝ × E)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddRightInvariant

/-- The chi-square distance as a mean of the squared ratio. -/
theorem chi_eq {V : Type*} [NormedAddCommGroup V] [MeasureSpace V] [BorelSpace V] [SecondCountableTopology V]
    [(volume : Measure V).IsAddRightInvariant] {p : V → ℝ} (mp : Measurable p) (h0 : ∀ y, 0 < p y) (u : V) :
    chi p u = ∫⁻ y, ENNReal.ofReal ((ratio p u y - 1) ^ 2) ∂lawOf p := by
  have mr := measurable_ratio mp u
  rw [lintegral_lawOf mp (by fun_prop), chi]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (h0 y).le, ratio]
  congr 1
  have := (h0 y).ne'
  field_simp

/-- The chi-square distance of a product density. -/
theorem chi_mul {p₁ : ℝ → ℝ} {p₂ : E → ℝ} (m1 : Measurable p₁) (m2 : Measurable p₂) (h1 : ∀ y, 0 < p₁ y) (h2 : ∀ y, 0 < p₂ y)
    [IsProbabilityMeasure (lawOf p₁)] [IsProbabilityMeasure (lawOf p₂)] {a : ℝ} {u : E} (f1 : chi p₁ a ≠ ∞) (f2 : chi p₂ u ≠ ∞) :
    chi (fun q : ℝ × E => p₁ q.1 * p₂ q.2) (a, u) =
      ENNReal.ofReal ((1 + (chi p₁ a).toReal) * (1 + (chi p₂ u).toReal) - 1) := by
  obtain ⟨L1, e1, s1⟩ := ratio_facts m1 h1 f1
  obtain ⟨L2, e2, s2⟩ := ratio_facts m2 h2 f2
  have er : ∀ q : ℝ × E, ratio (fun q : ℝ × E => p₁ q.1 * p₂ q.2) (a, u) q = ratio p₁ a q.1 * ratio p₂ u q.2 := fun q => by
    simp only [ratio, Prod.fst_sub, Prod.snd_sub]; exact (div_mul_div_comm _ _ _ _).symm
  rw [chi_eq (by fun_prop) (fun q => mul_pos (h1 _) (h2 _)), law_mul m1 m2 h1]
  simp only [er]
  have A1 : HI (lawOf p₁) (fun y => ratio p₁ a y) 1 := ⟨L1.integrable one_le_two, e1⟩
  have A2 : HI (lawOf p₂) (fun y => ratio p₂ u y) 1 := ⟨L2.integrable one_le_two, e2⟩
  have B1 : HI (lawOf p₁) (fun y => ratio p₁ a y ^ 2) (1 + (chi p₁ a).toReal) := ⟨L1.integrable_sq, by linarith⟩
  have B2 : HI (lawOf p₂) (fun y => ratio p₂ u y ^ 2) (1 + (chi p₂ u).toReal) := ⟨L2.integrable_sq, by linarith⟩
  have C : HI ((lawOf p₁).prod (lawOf p₂)) (fun q => (ratio p₁ a q.1 * ratio p₂ u q.2 - 1) ^ 2)
      ((1 + (chi p₁ a).toReal) * (1 + (chi p₂ u).toReal) - 1) :=
    (((HI_prod B1 B2).sub ((HI_prod A1 A2).mul 2)).add HI_one).congr (fun q => by ring) (by ring)
  rw [← ofReal_integral_eq_lintegral_ofReal C.1 (.of_forall fun q => sq_nonneg _), C.2]

/-- The shift informations of independent coordinates add up. -/
theorem info_mul {p₁ : ℝ → ℝ} {p₂ : E → ℝ} (m1 : Measurable p₁) (m2 : Measurable p₂) (h1 : ∀ y, 0 < p₁ y) (h2 : ∀ y, 0 < p₂ y)
    [IsProbabilityMeasure (lawOf p₁)] [IsProbabilityMeasure (lawOf p₂)] {a : ℝ → ℝ} {u : ℝ → E} {I₁ I₂ : ℝ} (hI1 : 0 ≤
        I₁) (hI2 : 0 ≤ I₂)
    (t1 : Tendsto (fun t : ℝ => chi p₁ (a t) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal I₁)))
    (t2 : Tendsto (fun t : ℝ => chi p₂ (u t) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal I₂))) :
    Tendsto (fun t : ℝ => chi (fun q : ℝ × E => p₁ q.1 * p₂ q.2) (a t, u t) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0)
      (𝓝 (ENNReal.ofReal (I₁ + I₂))) := by
  have fin : ∀ {c : ℝ → ℝ≥0∞} {I : ℝ}, Tendsto (fun t : ℝ => c t / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal I)) →
      ∀ᶠ t in 𝓝[≠] (0:ℝ), c t ≠ ∞ := fun {c I} hI => by
    filter_upwards [hI.eventually (gt_mem_nhds ENNReal.ofReal_lt_top)] with t ht h
    rw [h, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at ht
    exact lt_irrefl _ ht
  have r1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp t1
  have r2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp t2
  rw [ENNReal.toReal_ofReal hI1] at r1
  rw [ENNReal.toReal_ofReal hI2] at r2
  have sq0 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have r := (r1.add r2).add ((r1.mul r2).mul sq0)
  rw [mul_zero, add_zero] at r
  refine ((ENNReal.continuous_ofReal.tendsto _).comp r).congr' ?_
  filter_upwards [fin t1, fin t2, self_mem_nhdsWithin] with t f1 f2 ht
  have ht : t ≠ 0 := ht
  have t20 : 0 < t ^ 2 := by positivity
  simp only [Function.comp_apply]
  rw [chi_mul m1 m2 h1 h2 f1 f2, ← ENNReal.ofReal_div_of_pos t20, ENNReal.toReal_div, ENNReal.toReal_div,
      ENNReal.toReal_ofReal t20.le]
  congr 1
  field_simp; ring

/-- **`prop:cramer-rao`(iii) for a start `c + y₀`.** The sampler may use the absolute position of its start,
    whose density around the
center is `p₀`. The start then counts as one more observation, with the information `I₀`. -/
theorem bayes_start (S : Sampler (E × W) E) {σ : ℝ} (σ0 : 0 < σ) {p : ℝ → ℝ} (mp : Measurable p) (hp : ∀ y, 0 < p y)
    [IsProbabilityMeasure (lawOf p)] {p₀ : E → ℝ} (mp0 : Measurable p₀) (hp0 : ∀ y, 0 < p₀ y) [IsProbabilityMeasure (lawOf p₀)]
    {ν : Measure W} [IsProbabilityMeasure ν] (c₀ : E) {e : E} (he : ‖e‖ = 1) (m : ℕ) {B : ℝ}
    (hB : ∀ c w ζ, grads S σ c m w ζ ≤ B) {Ip I₀ : ℝ} (hI : 0 ≤ Ip) (hI0 : 0 ≤ I₀)
    (tp : Tendsto (fun t : ℝ => (∫⁻ y, ENNReal.ofReal ((p (y + t) - p y) ^ 2 / p y)) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0)
      (𝓝 (ENNReal.ofReal Ip)))
    (t0 : Tendsto (fun t : ℝ => chi p₀ (t • e) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal I₀)))
    {T : (E × W) × (ℕ → E) → ℝ} (mT : Measurable T)
    (h2 : MemLp (fun ω : ((ℝ × E) × W) × (ℕ → E) =>
      T ((c₀ + ω.1.1.1 • e + ω.1.1.2, ω.1.2), run S σ (c₀ + ω.1.1.1 • e) (c₀ + ω.1.1.1 • e + ω.1.1.2, ω.1.2) ω.2 m) - ω.1.1.1) 2
      ((((lawOf p).prod (lawOf p₀)).prod ν).prod (PN E))) :
    σ ^ 2 ≤ (∫ ω : ((ℝ × E) × W) × (ℕ → E),
        (T ((c₀ + ω.1.1.1 • e + ω.1.1.2, ω.1.2), run S σ (c₀ + ω.1.1.1 • e) (c₀ + ω.1.1.1 • e + ω.1.1.2, ω.1.2) ω.2 m) -
            ω.1.1.1) ^ 2
          ∂(((lawOf p).prod (lawOf p₀)).prod ν).prod (PN E)) * (σ ^ 2 * (Ip + I₀) +
      ∫ ω : ((ℝ × E) × W) × (ℕ → E), grads S σ (c₀ + ω.1.1.1 • e) m (c₀ + ω.1.1.1 • e + ω.1.1.2, ω.1.2) ω.2
        ∂(((lawOf p).prod (lawOf p₀)).prod ν).prod (PN E)) := by
  have hg : Measurable fun q : (ℝ × E) × W => (c₀ + q.1.1 • e + q.1.2, q.2) := by fun_prop
  have pr : IsProbabilityMeasure (lawOf fun q : ℝ × E => p q.1 * p₀ q.2) := by rw [law_mul mp mp0 hp]; infer_instance
  rw [← law_mul mp mp0 hp] at h2 ⊢
  have := gain_bound (S := S.comap hg) (C := fun q => c₀ + q.1.1 • e) (u := fun t => (-t, t • e))
    (T := fun q => T ((c₀ + q.1.1.1 • e + q.1.1.2, q.1.2), q.2) - q.1.1.1) (ν :=
        ν) σ0 (by fun_prop) (fun q => mul_pos (hp _) (hp0 _))
    (by fun_prop) he m (B := B) (fun w ζ => by rw [grads_comap]; exact hB _ _ _) (add_nonneg hI hI0)
    (info_mul mp mp0 hp hp0 hI hI0 (by simpa only [chi, sub_neg_eq_add] using tp) t0)
    ((mT.comp (by fun_prop)).sub (by fun_prop))
    (by simpa only [run_comap] using h2) (fun t y w ζ => by
      simp only [run_comap, Prod.fst_add, Prod.snd_add]
      rw [show c₀ + (y.1 + -t) • e + t • e = c₀ + y.1 • e by module,
        show c₀ + (y.1 + -t) • e + (y.2 + t • e) = c₀ + y.1 • e + y.2 by module]; ring)
  simp only [grads_comap, run_comap] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [variance_eq_sub h2]
    simp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ ω : ((ℝ × E) × W) × (ℕ → E),
      (T ((c₀ + ω.1.1.1 • e + ω.1.1.2, ω.1.2), run S σ (c₀ + ω.1.1.1 • e) (c₀ + ω.1.1.1 • e + ω.1.1.2, ω.1.2) ω.2 m) - ω.1.1.1)
      ∂((lawOf fun q : ℝ × E => p q.1 * p₀ q.2).prod ν).prod (PN E))]
  · exact add_nonneg (by positivity) (integral_nonneg fun ω => sum_nonneg fun k _ => S.b0 _ _)

/-- Normal start and normal prior: the average over the centers of the squared error is at least `σ₁² / (σ₁² (1 + τ⁻²) + E N)`. -/
theorem average_gauss (S : Sampler (E × W) E) {σ τ : ℝ} (σ0 : 0 < σ) (τ0 : 0 < τ) {ν : Measure W} [IsProbabilityMeasure
    ν] (c₀ : E)
    {e : E} (he : ‖e‖ = 1) (m : ℕ) {B : ℝ} (hB : ∀ c w ζ, grads S σ c m w ζ ≤ B) {T : (E × W) × (ℕ → E) → ℝ} (mT : Measurable T)
    (h2 : MemLp (fun ω : ((ℝ × E) × W) × (ℕ → E) =>
      T ((c₀ + ω.1.1.1 • e + ω.1.1.2, ω.1.2), run S σ (c₀ + ω.1.1.1 • e) (c₀ + ω.1.1.1 • e + ω.1.1.2, ω.1.2) ω.2 m) - ω.1.1.1) 2
      ((((gaussianReal 0 (τ ^ 2).toNNReal).prod (stdGaussian E)).prod ν).prod (PN E))) :
    σ ^ 2 ≤ (∫ ω : ((ℝ × E) × W) × (ℕ → E),
        (T ((c₀ + ω.1.1.1 • e + ω.1.1.2, ω.1.2), run S σ (c₀ + ω.1.1.1 • e) (c₀ + ω.1.1.1 • e + ω.1.1.2, ω.1.2) ω.2 m) -
            ω.1.1.1) ^ 2
          ∂(((gaussianReal 0 (τ ^ 2).toNNReal).prod (stdGaussian E)).prod ν).prod (PN E)) * (σ ^ 2 * ((τ ^ 2)⁻¹ + 1) +
      ∫ ω : ((ℝ × E) × W) × (ℕ → E), grads S σ (c₀ + ω.1.1.1 • e) m (c₀ + ω.1.1.1 • e + ω.1.1.2, ω.1.2) ω.2
        ∂(((gaussianReal 0 (τ ^ 2).toNNReal).prod (stdGaussian E)).prod ν).prod (PN E)) := by
  have hv : (τ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have : IsProbabilityMeasure (lawOf (gaussianPDFReal 0 (τ ^ 2).toNNReal)) := by rw [law_prior hv]; infer_instance
  have h := bayes_start S σ0 (measurable_gaussianPDFReal 0 _) (fun y => gaussianPDFReal_pos 0 _ y hv) p0_meas p0_pos (ν
      := ν) c₀ he m hB
    (by positivity) zero_le_one (info_prior τ0) (info_start he) mT (by rw [law_prior hv, law_p0]; exact h2)
  rwa [law_prior hv, law_p0] at h

/-- **The gain of the rule `peek` at the center `0` is paid for at other centers.** Averaged over centers from `N(0,
    τ²)`, its mean
squared error satisfies the bound with the information `1 + τ⁻²` of start and prior. -/
theorem peek_average {τ : ℝ} (τ0 : 0 < τ) (ν : Measure Unit) [IsProbabilityMeasure ν] :
    1 ≤ (∫ ω : ((ℝ × ℝ) × Unit) × (ℕ → ℝ),
        (ω.1.1.1 + ω.1.1.2 + run peek 1 ω.1.1.1 (ω.1.1.1 + ω.1.1.2, ω.1.2) ω.2 1 0 - ω.1.1.1) ^ 2
          ∂(((gaussianReal 0 (τ ^ 2).toNNReal).prod (stdGaussian ℝ)).prod ν).prod (PN ℝ)) * ((τ ^ 2)⁻¹ + 1 +
      ∫ ω : ((ℝ × ℝ) × Unit) × (ℕ → ℝ), grads peek 1 ω.1.1.1 1 (ω.1.1.1 + ω.1.1.2, ω.1.2) ω.2
        ∂(((gaussianReal 0 (τ ^ 2).toNNReal).prod (stdGaussian ℝ)).prod ν).prod (PN ℝ)) := by
  have hB : ∀ (c : ℝ) (w : ℝ × Unit) (ζ : ℕ → ℝ), grads peek 1 c 1 w ζ ≤ 3 := fun c w ζ => by
    rw [grads, sum_range_one, peek_batch]; split_ifs <;> norm_num
  have ex : ∀ ω : ((ℝ × ℝ) × Unit) × (ℕ → ℝ), ω.1.1.1 + ω.1.1.2 + run peek 1 ω.1.1.1 (ω.1.1.1 + ω.1.1.2, ω.1.2) ω.2 1 0 -
      ω.1.1.1 =
      if |ω.1.1.1 + ω.1.1.2| < 0.85 then ω.1.1.2 else (√3)⁻¹ * ω.2 0 := fun ω => by
    rw [run_peek]; split_ifs <;> ring
  have z2 : HI (stdGaussian ℝ) (fun y => y ^ 2) 1 := (std_real 2).congr (fun _ => rfl) (by simp [ConstFrictionMoments.mom])
  have L0 : MemLp (fun y : ℝ => y) 2 (stdGaussian ℝ) := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr z2.1
  have p1 : MeasurePreserving (fun ω : ((ℝ × ℝ) × Unit) × (ℕ → ℝ) => ω.1.1.2)
      ((((gaussianReal 0 (τ ^ 2).toNNReal).prod (stdGaussian ℝ)).prod ν).prod (PN ℝ)) (stdGaussian ℝ) :=
    measurePreserving_snd.comp (measurePreserving_fst.comp measurePreserving_fst)
  have p2 : MeasurePreserving (fun ω : ((ℝ × ℝ) × Unit) × (ℕ → ℝ) => ω.2 0)
      ((((gaussianReal 0 (τ ^ 2).toNNReal).prod (stdGaussian ℝ)).prod ν).prod (PN ℝ)) (stdGaussian ℝ) :=
    (⟨measurable_pi_apply 0, infinitePi_map_eval (fun _ : ℕ => stdGaussian ℝ) 0⟩ :
      MeasurePreserving (fun ζ : ℕ → ℝ => ζ 0) (PN ℝ) (stdGaussian ℝ)).comp measurePreserving_snd
  have L : MemLp (fun ω : ((ℝ × ℝ) × Unit) × (ℕ → ℝ) => if |ω.1.1.1 + ω.1.1.2| < 0.85 then ω.1.1.2 else (√3)⁻¹ * ω.2 0) 2
      ((((gaussianReal 0 (τ ^ 2).toNNReal).prod (stdGaussian ℝ)).prod ν).prod (PN ℝ)) := by
    have l1 := (L0.comp_measurePreserving p1).norm.add ((L0.comp_measurePreserving p2).const_mul (√3)⁻¹).norm
    refine l1.mono (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop)
      (by fun_prop)).aestronglyMeasurable (.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Function.comp_apply]
    rw [norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have h := average_gauss (E := ℝ) (W := Unit) peek (σ := 1) one_pos τ0 (ν := ν) 0 (e := 1) (by simp) 1 (B := 3) hB
    (T := fun q => q.1.1 + q.2 0) (by fun_prop) (by simpa only [smul_eq_mul, mul_one, zero_add, ex] using L)
  simpa only [smul_eq_mul, mul_one, zero_add, one_pow, one_mul] using h

end BayesStart

section PriorAttained

/-- One query of size `B` at the origin. -/
noncomputable def origin (B : ℝ) (B0 : 0 ≤ B) : Sampler Unit E where
  query _ _ := 0
  batch k _ := if k = 0 then B else 0
  mq _ := measurable_const
  mb _ := measurable_const
  b0 k _ := by split_ifs; exacts [B0, le_rfl]

/-- The bound for the prior `N(0, τ²)` is attained by one query and the posterior mean, at every `τ`. -/
theorem prior_attained {σ τ B : ℝ} (σ0 : 0 < σ) (τ0 : 0 < τ) (B0 : 0 < B) {e : E} (he : ‖e‖ = 1) (ν : Measure Unit)
    [IsProbabilityMeasure ν] :
    MemLp (fun ω : (ℝ × Unit) × (ℕ → E) =>
      B / (B + σ ^ 2 / τ ^ 2) * ⟪run (origin B B0.le) σ (0 + ω.1.1 • e) ω.1.2 ω.2 1 0, e⟫ - ω.1.1) 2
      (((gaussianReal 0 (τ ^ 2).toNNReal).prod ν).prod (PN E)) ∧
    (∫ ω : (ℝ × Unit) × (ℕ → E),
      (B / (B + σ ^ 2 / τ ^ 2) * ⟪run (origin B B0.le) σ (0 + ω.1.1 • e) ω.1.2 ω.2 1 0, e⟫ - ω.1.1) ^ 2
        ∂((gaussianReal 0 (τ ^ 2).toNNReal).prod ν).prod (PN E)) * (σ ^ 2 * (τ ^ 2)⁻¹ +
      ∫ ω : (ℝ × Unit) × (ℕ → E), grads (origin B B0.le) σ (0 + ω.1.1 • e) 1 ω.1.2 ω.2
        ∂((gaussianReal 0 (τ ^ 2).toNNReal).prod ν).prod (PN E)) = σ ^ 2 := by
  have rB : √B ^ 2 = B := sq_sqrt B0.le
  have rB0 : √B ≠ 0 := (sqrt_pos.mpr B0).ne'
  have t2 : 0 < τ ^ 2 := by positivity
  have sb : 0 < B + σ ^ 2 / τ ^ 2 := by positivity
  obtain ⟨β, hβ⟩ : ∃ β, β = B / (B + σ ^ 2 / τ ^ 2) := ⟨_, rfl⟩
  have ex : ∀ ω : (ℝ × Unit) × (ℕ → E),
      B / (B + σ ^ 2 / τ ^ 2) * ⟪run (origin B B0.le) σ (0 + ω.1.1 • e) ω.1.2 ω.2 1 0, e⟫ - ω.1.1 =
      (β - 1) * ω.1.1 + β * (σ / √B) * ⟪ω.2 0, e⟫ := fun ω => by
    have r : run (origin B B0.le) σ (0 + ω.1.1 • e) ω.1.2 ω.2 1 0 = ω.1.1 • e + (σ / √B) • ω.2 0 := by
      rw [run_succ, Function.update_self]
      change (if (if (0:ℕ) = 0 then B else 0) = 0 then (0:E) else
        -(0 - (0 + ω.1.1 • e)) + (σ / √(if (0:ℕ) = 0 then B else 0)) • ω.2 0) = _
      rw [if_pos rfl, if_neg B0.ne']; module
    rw [r, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, hβ]; ring
  have s1 : HI (stdGaussian E) (fun y => ⟪y, e⟫) 0 := (MidpointOrder.std_pow e 1).congr (fun _ => pow_one _) (by
    simp [ConstFrictionMoments.mom])
  have s2 : HI (stdGaussian E) (fun y => ⟪y, e⟫ ^ 2) 1 := (MidpointOrder.std_pow e 2).congr (fun _ => rfl) (by
    simp [ConstFrictionMoments.mom, he])
  have g1 : HI (gaussianReal 0 (τ ^ 2).toNNReal) (fun y => y) 0 :=
    ⟨(memLp_id_gaussianReal 1).integrable le_rfl, integral_id_gaussianReal⟩
  have g2 : HI (gaussianReal 0 (τ ^ 2).toNNReal) (fun y => y ^ 2) (τ ^ 2) := by
    have L : MemLp id 2 (gaussianReal 0 (τ ^ 2).toNNReal) := memLp_id_gaussianReal 2
    refine ⟨L.integrable_sq, ?_⟩
    have h := variance_eq_sub L
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ t2.le] at h
    simp only [Pi.pow_apply, id, integral_id_gaussianReal] at h
    linarith
  have o : HI (stdGaussian E) (fun _ => (1 : ℝ)) 1 := HI_one
  have o' : HI (gaussianReal 0 (τ ^ 2).toNNReal) (fun _ => (1 : ℝ)) 1 := HI_one
  have mp := first_two (E := E) (gaussianReal 0 (τ ^ 2).toNNReal) ν
  have m2 : HI (((gaussianReal 0 (τ ^ 2).toNNReal).prod ν).prod (PN E)) (fun ω =>
      (B / (B + σ ^ 2 / τ ^ 2) * ⟪run (origin B B0.le) σ (0 + ω.1.1 • e) ω.1.2 ω.2 1 0, e⟫ - ω.1.1) ^ 2)
      ((β - 1) ^ 2 * τ ^ 2 + (β * (σ / √B)) ^ 2) :=
    ((((HI_mp mp (HI_prod g2 o)).mul ((β - 1) ^ 2)).add ((HI_mp mp (HI_prod o' s2)).mul ((β * (σ / √B)) ^ 2))).add
      ((HI_mp mp (HI_prod g1 s1)).mul (2 * (β - 1) * (β * (σ / √B))))).congr (fun ω => by rw [ex]; ring) (by ring)
  have mx : Measurable fun ω : (ℝ × Unit) × (ℕ → E) =>
      B / (B + σ ^ 2 / τ ^ 2) * ⟪run (origin B B0.le) σ (0 + ω.1.1 • e) ω.1.2 ω.2 1 0, e⟫ - ω.1.1 := by
    rw [funext ex]; fun_prop
  refine ⟨(memLp_two_iff_integrable_sq mx.aestronglyMeasurable).mpr m2.1, ?_⟩
  have hg : ∀ ω : (ℝ × Unit) × (ℕ → E), grads (origin B B0.le) σ (0 + ω.1.1 • e) 1 ω.1.2 ω.2 = B := fun ω => by
    rw [grads, sum_range_one]
    change (if (0:ℕ) = 0 then B else 0) = B
    exact if_pos rfl
  simp only [hg]
  rw [m2.2, integral_const, probReal_univ, one_smul, mul_pow, div_pow, rB, hβ]
  field_simp; ring

end PriorAttained

/-! ### Rules that see every term of a batch -/

section Rules

open TestChain MidpointOrder

theorem std_eq : stdGaussian ℝ = gaussianReal 0 1 := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_stdGaussian, charFun_gaussianReal]
  congr 1
  rw [norm_eq_abs]
  push_cast
  rw [← Complex.ofReal_pow, sq_abs]
  push_cast; ring

theorem gs_one : Gs (stdGaussian ℝ) (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) :=
  ⟨GaussOp.isN_std.congr rfl fun t => (real_inner_self_eq_norm_sq t).symm, fun _ _ => rfl, fun _ => rfl⟩

/-- Mean acceptance probability at the log ratio `w` of a rule that sees every term `w + t ζ_j` of a batch. -/
noncomputable def accT {n : ℕ} (A : (Fin n → ℝ) → ℝ) (t : ℝ≥0) (w : ℝ) : ℝ :=
  ∫ ζ, A (fun j => w + t * ζ j) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)

/-- The rule on the mean of the terms: the residuals are drawn afresh. -/
noncomputable def red {n : ℕ} [NeZero n] (A : (Fin n → ℝ) → ℝ) (t : ℝ≥0) (y : ℝ) : ℝ :=
  ∫ ζ, A (fun j => y + t * (ζ j - av ζ)) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)

variable {n : ℕ} [NeZero n] {A : (Fin n → ℝ) → ℝ}

theorem red_facts (mA : Measurable A) (A0 : ∀ y, 0 ≤ A y) (A1 : ∀ y, A y ≤ 1) (t : ℝ≥0) :
    Measurable (red A t) ∧ (∀ y, 0 ≤ red A t y) ∧ ∀ y, red A t y ≤ 1 := by
  have ma := av_meas (J := Fin n) (E := ℝ)
  have m : Measurable fun q : ℝ × (Fin n → ℝ) => A fun j => q.1 + t * (q.2 j - av q.2) :=
    mA.comp (measurable_pi_iff.mpr fun j => by fun_prop)
  refine ⟨(m.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : Fin n => gaussianReal 0 1)).measurable,
    fun y => integral_nonneg fun ζ => A0 _, fun y => ?_⟩
  have i : Integrable (fun ζ : Fin n → ℝ => A fun j => y + t * (ζ j - av ζ)) (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
    Integrable.of_bound (C := 1) (m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun ζ => by rw [norm_of_nonneg (A0 _)]; exact A1 _)
  have := integral_mono i (integrable_const (1:ℝ)) fun ζ => A1 _
  simpa [red] using this

/-- The mean `w + t ζ̄` of the terms has the law `N(w, t²/n)`. -/
theorem law_av (t : ℝ≥0) (w : ℝ) : (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun ζ => w + t * av ζ) =
    gaussianReal w (t ^ 2 / n) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ma := av_meas (J := Fin n) (E := ℝ)
  have h := law_mean (J := Fin n) gs_one
  rw [std_eq, Fintype.card_fin] at h
  have e : (fun ζ : Fin n → ℝ => w + t * av ζ) = ((w + ·) ∘ ((t / √n : ℝ) * ·)) ∘ fun ζ => √(n:ℝ) • av ζ := by
    funext ζ
    have : √(n:ℝ) ≠ 0 := (sqrt_pos.mpr n0).ne'
    simp only [Function.comp_apply, smul_eq_mul]; field_simp
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), h, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · simp
  · ext; push_cast; rw [mul_one]; change (t / √(n:ℝ) : ℝ) ^ 2 = _; rw [div_pow, sq_sqrt n0.le]

/-- **The mean is sufficient**: a rule on all terms accepts as often as the rule `red A t` on their mean, at every log ratio. -/
theorem reduce (mA : Measurable A) (A0 : ∀ y, 0 ≤ A y) (A1 : ∀ y, A y ≤ 1) (t : ℝ≥0) (w : ℝ) :
    accT A t w = AnyRule.acc (red A t) (t ^ 2 / n) w := by
  have ma := av_meas (J := Fin n) (E := ℝ)
  have L := law_shift (J := Fin n) gs_one
  rw [std_eq] at L
  have m1 : Measurable fun ζ : Fin n → ℝ => A fun j => w + t * ζ j := mA.comp (measurable_pi_iff.mpr fun j => by fun_prop)
  have m2 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => A fun j => w + t * sh p j := m1.comp sh_meas
  have i2 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => A fun j => w + t * sh p j)
      ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) :=
    Integrable.of_bound (C := 1) m2.aestronglyMeasurable (.of_forall fun ζ => by rw [norm_of_nonneg (A0 _)]; exact A1 _)
  rw [AnyRule.acc, ← law_av (n := n) t w, integral_map (by fun_prop) (red_facts mA A0 A1 t).1.aestronglyMeasurable, accT]
  conv_lhs => rw [← L]
  rw [integral_map sh_meas.aemeasurable m1.aestronglyMeasurable, integral_prod_symm _ i2]
  refine integral_congr_ae (.of_forall fun p2 => ?_)
  simp only [red]
  refine integral_congr_ae (.of_forall fun p1 => ?_)
  simp only [sh]
  congr 1; funext j; ring

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- The bound of `prop:any-rule` from its pointwise form: the mean acceptance `α` of the pair may depend on anything that
    is symmetric
in the pair. -/
theorem of_pointwise {q : Kernel Eu Eu} [IsMarkovKernel q] {μ : Measure Eu} [IsProbabilityMeasure μ] {Λ : Eu × Eu → ℝ}
    (hΛ : FlipSymmetric (μ ⊗ₘ q) Prod.swap Λ) (hx : ∀ i, MemLp (fun x : Eu => x i) 2 μ) {v : Eu × Eu → ℝ≥0}
    (hv : Measurable v) (hvw : ∀ z, v z.swap = v z) {B : Eu × Eu → ℝ} (B0 : ∀ z, 0 ≤ B z)
    (iB : Integrable B (μ ⊗ₘ q)) {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (v z : ℝ) * B z)
    {α : Eu × Eu → ℝ} (mα : Measurable α) (α0 : ∀ z, 0 ≤ α z) (α1 : ∀ z, α z ≤ 1) (hdb : ∀ z, α z.swap * exp (-Λ z) = α z)
    (hle : ∀ z, v z ≠ 0 → α z ≤ exp (-Λ z / 2 - v z / 8)) {i : Fin D}
    (hmin : ∀ j, jump (mh q _ mα.ennreal_ofReal) μ i ≤ jump (mh q _ mα.ennreal_ofReal) μ j) :
    jump (mh q _ mα.ennreal_ofReal) μ i ≤ 8 / exp 1 * (∫ z, B z ∂(μ ⊗ₘ q)) / (D * σ2) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu} (_ : ReversibleChain.Chain Q ℱ (mh q _ mα.ennreal_ofReal) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      exp 1 / 2 * (D * σ2) - (∫ z, B z ∂(μ ⊗ₘ q)) ≤ avar * (∫ z, B z ∂(μ ⊗ₘ q))) := by
  have κ0 : 0 < 8 / exp 1 := by positivity
  have r0 : ∀ z, v z = 0 → ‖z.2 - z.1‖ ^ 2 = 0 := fun z h => by
    have h0 := hn z
    rw [h, NNReal.coe_zero, zero_mul] at h0
    exact le_antisymm (by nlinarith [sq_nonneg ‖z.2 - z.1‖]) (sq_nonneg _)
  have T := TestChain.cost (hA := mα.ennreal_ofReal) (EB := ∫ z, B z ∂(μ ⊗ₘ q)) hΛ (fun z => ENNReal.ofReal_le_one.mpr (α1 z))
    (fun z => by rw [← ENNReal.ofReal_mul (α0 _), hdb]) hx σ0 κ0 (integral_nonneg B0) ?_ hmin
  · refine ⟨T.1, fun h1 Ω m0 Q _ ℱ x C avar hl => ?_⟩
    obtain ⟨c1, c2⟩ := T.2 h1 C hl
    have : 4 / (8 / exp 1) = exp 1 / 2 := by field_simp; norm_num
    rw [this] at c2
    exact c2.trans c1
  · have mr : Measurable fun z : Eu × Eu => ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) := by fun_prop
    have mg : Measurable fun z : Eu × Eu => ENNReal.ofReal (exp (-(v z : ℝ) / 8)) := by fun_prop
    have pair : ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * ENNReal.ofReal (α z) ∂(μ ⊗ₘ q) ≤
        ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * ENNReal.ofReal (exp (-(v z : ℝ) / 8)) ∂(μ ⊗ₘ q) :=
      Penalty.lintegral_le_of_paired (f := fun z => ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * ENNReal.ofReal (α z))
        (g := fun z => ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * ENNReal.ofReal (exp (-(v z : ℝ) / 8))) hΛ
        (mr.mul mα.ennreal_ofReal) (mr.mul mg) (fun z => by
      change ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * ENNReal.ofReal (α z) +
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) * ENNReal.ofReal (α z.swap) * ENNReal.ofReal (exp (-Λ z)) ≤
        ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * ENNReal.ofReal (exp (-(v z : ℝ) / 8)) +
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) * ENNReal.ofReal (exp (-(v z.swap : ℝ) / 8)) * ENNReal.ofReal (exp (-Λ z))
      rw [norm_sub_rev z.1 z.2, hvw, mul_assoc, ← ENNReal.ofReal_mul (α0 _), hdb, ← mul_add,
        mul_assoc _ _ (ENNReal.ofReal (exp (-Λ z))), ← mul_add, ← ENNReal.ofReal_add (α0 _) (α0 _),
            ← ENNReal.ofReal_mul (exp_pos _).le,
        ← ENNReal.ofReal_add (exp_pos _).le (by positivity)]
      by_cases h : v z = 0
      · rw [r0 z h]; simp
      · refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
        have h1 := hle z h
        have e1 : exp (-Λ z / 2 - v z / 8) = exp (-(v z : ℝ) / 8) * exp (-Λ z / 2) := by rw [← exp_add]; congr 1; ring
        have e2 : exp (-Λ z) = exp (-Λ z / 2) ^ 2 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
        rw [e1] at h1
        rw [e2]
        nlinarith [mul_nonneg (exp_pos (-(v z : ℝ) / 8)).le (sq_nonneg (1 - exp (-Λ z / 2)))])
    refine (mul_le_mul' le_rfl pair).trans ?_
    have mg' : Measurable fun z : Eu × Eu => ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * ENNReal.ofReal (exp (-(v z : ℝ) / 8)) := mr.mul mg
    rw [← lintegral_const_mul _ mg', ← ENNReal.ofReal_mul κ0.le, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (iB.const_mul _) (.of_forall fun z => mul_nonneg κ0.le (B0 z))]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul σ0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc σ2 * (‖z.2 - z.1‖ ^ 2 * exp (-(v z : ℝ) / 8)) = σ2 * ‖z.2 - z.1‖ ^ 2 * exp (-(v z : ℝ) / 8) := by ring
      _ ≤ v z * B z * exp (-(v z : ℝ) / 8) := mul_le_mul_of_nonneg_right (hn z) (exp_pos _).le
      _ = v z * exp (-(v z : ℝ) / 8) * B z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (AnyRule.kappa _) (B0 z)

/-- **`prop:any-rule` for rules that see every term.** The batch at the pair `z` has `b z ≥ 1` terms `Λ z +
    t z ζ_j` with independent
standard normal `ζ_j`, and the variance `t z ^ 2` of a term is at least `σ₁² |x' -
    x|²`. The rule `A n s` is any measurable function of the
`n` terms with values in `[0, 1]` that satisfies detailed balance at every log ratio. -/
theorem any_rule_terms {q : Kernel Eu Eu} [IsMarkovKernel q] {μ : Measure Eu} [IsProbabilityMeasure μ] {Λ : Eu × Eu → ℝ}
    (hΛ : FlipSymmetric (μ ⊗ₘ q) Prod.swap Λ) (hx : ∀ i, MemLp (fun x : Eu => x i) 2 μ) {t : Eu × Eu → ℝ≥0}
    (ht : Measurable t) (htw : ∀ z, t z.swap = t z) {b : Eu × Eu → ℕ} (mb : Measurable b) (b1 : ∀ z, b z ≠ 0) (hbw : ∀ z,
        b z.swap = b z)
    (ib : Integrable (fun z => (b z : ℝ)) (μ ⊗ₘ q)) {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (t z : ℝ) ^ 2)
    {A : ∀ n : ℕ, ℝ≥0 → (Fin n → ℝ) → ℝ} (mA : ∀ n s, Measurable (A n s)) (A0 : ∀ n s y, 0 ≤ A n s y) (A1 : ∀ n s y, A n s y ≤ 1)
    (hdb : ∀ n s, n ≠ 0 → s ≠ 0 → ∀ w, accT (A n s) s w = exp (-w) * accT (A n s) s (-w))
    (hA : Measurable fun z => accT (A (b z) (t z)) (t z) (Λ z)) {i : Fin D}
    (hmin : ∀ j, jump (mh q _ hA.ennreal_ofReal) μ i ≤ jump (mh q _ hA.ennreal_ofReal) μ j) :
    jump (mh q _ hA.ennreal_ofReal) μ i ≤ 8 / exp 1 * (∫ z, (b z : ℝ) ∂(μ ⊗ₘ q)) / (D * σ2) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu} (_ : ReversibleChain.Chain Q ℱ (mh q _ hA.ennreal_ofReal) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      exp 1 / 2 * (D * σ2) - (∫ z, (b z : ℝ) ∂(μ ⊗ₘ q)) ≤ avar * (∫ z, (b z : ℝ) ∂(μ ⊗ₘ q))) := by
  have b0 : ∀ z, (0:ℝ) < b z := fun z => by exact_mod_cast Nat.pos_of_ne_zero (b1 z)
  have N : ∀ (n : ℕ) (s : ℝ≥0) (w : ℝ), 0 ≤ accT (A n s) s w ∧ accT (A n s) s w ≤ 1 := fun n s w => by
    have m1 : Measurable fun ζ : Fin n → ℝ => A n s fun j => w + s * ζ j := (mA n s).comp (measurable_pi_iff.mpr fun j =>
        by fun_prop)
    have i1 : Integrable (fun ζ : Fin n → ℝ => A n s fun j => w + s * ζ j) (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
      Integrable.of_bound (C := 1) m1.aestronglyMeasurable (.of_forall fun ζ => by rw [norm_of_nonneg (A0 _ _ _)]; exact A1 _ _ _)
    refine ⟨integral_nonneg fun ζ => A0 _ _ _, ?_⟩
    have := integral_mono i1 (integrable_const (1:ℝ)) fun ζ => A1 _ _ _
    simpa [accT] using this
  refine of_pointwise (v := fun z => t z ^ 2 / b z) hΛ hx (by fun_prop) (fun z => by rw [htw, hbw]) (fun z => (b0 z).le) ib σ0
    (fun z => ?_) hA (fun z => (N _ _ _).1) (fun z => (N _ _ _).2) (fun z => ?_) (fun z hz => ?_) hmin
  · push_cast; rw [div_mul_cancel₀ _ (b0 z).ne']; exact hn z
  · rw [hbw, htw, hΛ.odd]
    rcases eq_or_ne (t z) 0 with e | e
    · have h0 := hn z
      rw [e, NNReal.coe_zero, zero_pow two_ne_zero] at h0
      have h1 : ‖z.2 - z.1‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖z.2 - z.1‖]) (sq_nonneg _)
      have h2 : z.2 = z.1 := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1))
      have h3 : Λ z = 0 := by
        have := hΛ.odd z
        rw [show z.swap = z from Prod.ext h2 h2.symm] at this; linarith
      rw [h3]; simp
    · rw [hdb _ _ (b1 z) e (Λ z)]; ring
  · have : NeZero (b z) := ⟨b1 z⟩
    have t0 : t z ≠ 0 := fun h => hz (by simp [h])
    obtain ⟨f1, f2, f3⟩ := red_facts (mA (b z) (t z)) (A0 _ _) (A1 _ _) (t z)
    have R := reduce (mA (b z) (t z)) (A0 _ _) (A1 _ _) (t z)
    have := AnyRule.acc_le f1 f2 f3 hz (AnyRule.le_exp_neg f1 f2 f3 fun w => by rw [← R, ← R]; exact hdb _ _ (b1 z) t0 w) (Λ z)
    rw [R]; exact this

/-- The penalty test on the mean of the terms, as a rule on all terms. -/
noncomputable def pen (n : ℕ) (s : ℝ≥0) (T : Fin n → ℝ) : ℝ := min 1 (exp (-((n : ℝ)⁻¹ * ∑ j, T j) - s ^ 2 / (2 * n)))

/-- It satisfies the hypotheses of `any_rule_terms`. -/
theorem pen_rule (n : ℕ) (s : ℝ≥0) : Measurable (pen n s) ∧ (∀ T, 0 ≤ pen n s T) ∧ (∀ T, pen n s T ≤ 1) ∧
    (n ≠ 0 → s ≠ 0 → ∀ w, accT (pen n s) s w = exp (-w) * accT (pen n s) s (-w)) := by
  refine ⟨by unfold pen; fun_prop, fun T => le_min zero_le_one (exp_pos _).le, fun T => min_le_left _ _, fun n1 _ w => ?_⟩
  have : NeZero n := ⟨n1⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero n1
  have ma := av_meas (J := Fin n) (E := ℝ)
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, v = s ^ 2 / n := ⟨_, rfl⟩
  have hv' : (v : ℝ) = s ^ 2 / n := by rw [hv]; push_cast; rfl
  have key : ∀ w, ENNReal.ofReal (accT (pen n s) s w) = Penalty.accN (NNReal.sqrt v) w := fun w => by
    have e : ∀ ζ : Fin n → ℝ, pen n s (fun j => w + s * ζ j) = min 1 (exp (-(w + s * av ζ) - v / 2)) := fun ζ => by
      unfold pen
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, av_eq, Fintype.card_fin,
          smul_eq_mul, hv']
      congr 2; field_simp
    have m : Measurable fun y : ℝ => min 1 (exp (-y - v / 2)) := by fun_prop
    have i : Integrable (fun y : ℝ => min 1 (exp (-y - v / 2))) (gaussianReal w v) :=
      Integrable.of_bound (C := 1) m.aestronglyMeasurable (.of_forall fun y => by
        rw [norm_of_nonneg (le_min zero_le_one (exp_pos _).le)]; exact min_le_left _ _)
    have h1 : accT (pen n s) s w = ∫ y, min 1 (exp (-y - v / 2)) ∂gaussianReal w v := by
      rw [accT, hv, ← law_av (n := n) s w, integral_map (by fun_prop) (by rw [← hv]; exact m.aestronglyMeasurable), ← hv]
      simp only [e]
    have h2 : gaussianReal w v = (gaussianReal ((v : ℝ) / 2) v).map ((w - v / 2) + ·) := by
      rw [gaussianReal_map_const_add]; congr 1; ring
    rw [h1, ofReal_integral_eq_lintegral_ofReal i (.of_forall fun y => le_min zero_le_one (exp_pos _).le), h2,
      lintegral_map m.ennreal_ofReal (by fun_prop), Penalty.accN_eq, NNReal.sq_sqrt, ← NNReal.coe_pow, NNReal.sq_sqrt]
    refine lintegral_congr fun y => ?_
    rw [Penalty.m]; congr 3; ring
  have p0 : ∀ w, 0 ≤ accT (pen n s) s w := fun w => integral_nonneg fun ζ => le_min zero_le_one (exp_pos _).le
  have := accN_balance (NNReal.sqrt v) w
  rw [← key, ← key, ← ENNReal.ofReal_mul (p0 _)] at this
  have := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (p0 _) (exp_pos _).le) (p0 _)).mp this
  rw [← this]; ring

end Rules

/-! ### The penalty test against the bound for every rule -/

section Constants

open Tuning

theorem Phi_zero : Phi 0 = 1 / 2 := by
  have h : ENNReal.ofReal (Phi 0) = gaussianReal 0 1 (Set.Iic 0) := ofReal_cdf _ _
  rw [FluctAll.half] at h
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (Phi_pos 0).le] at this
  rw [this]; simp

theorem phi_kk (x : ℝ) : phi x = kk * exp (-(x ^ 2 / 2)) := by rw [phi_eq, kk]; congr 2; ring

theorem hasDerivAt_tail (x : ℝ) : HasDerivAt (fun x => Phi (-x)) (-phi x) x := by
  have := (hasDerivAt_Phi (-x)).comp x (hasDerivAt_neg x)
  rw [phi_neg] at this
  exact this.congr_deriv (by ring)

theorem tail_tendsto : Tendsto (fun x => Phi (-x)) atTop (𝓝 0) := (tendsto_cdf_atBot _).comp tendsto_neg_atTop_atBot

theorem gauss_tendsto : Tendsto (fun x : ℝ => exp (-(x ^ 2 / 2))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)

theorem hasDerivAt_gauss (x : ℝ) : HasDerivAt (fun x : ℝ => exp (-(x ^ 2 / 2))) (-x * exp (-(x ^ 2 / 2))) x := by
  have := ((hasDerivAt_pow 2 x).div_const 2).neg.exp
  refine this.congr_deriv ?_
  simp only [Pi.neg_apply]; push_cast; ring

/-- `2Φ(-s/2) ≤ e^{-s²/8}`. -/
theorem cap_le {s : ℝ} (hs : 0 ≤ s) : 2 * Phi (-s / 2) ≤ exp (-s ^ 2 / 8) := by
  have k0 : 0 < kk := by linarith [kk_bounds.1]
  have d : ∀ x, HasDerivAt (fun x => exp (-(x ^ 2 / 2)) - 2 * Phi (-x)) (exp (-(x ^ 2 / 2)) * (2 * kk - x)) x := fun x =>
    ((hasDerivAt_gauss x).sub ((hasDerivAt_tail x).const_mul 2)).congr_deriv (by rw [phi_kk]; ring)
  have c : Continuous fun x => exp (-(x ^ 2 / 2)) - 2 * Phi (-x) := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have key : ∀ x : ℝ, 0 ≤ x → 0 ≤ exp (-(x ^ 2 / 2)) - 2 * Phi (-x) := fun x hx => by
    rcases le_total x (2 * kk) with h | h
    · have m : MonotoneOn (fun x => exp (-(x ^ 2 / 2)) - 2 * Phi (-x)) (Set.Icc 0 (2 * kk)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _) c.continuousOn (fun x _ => (d x).differentiableAt.differentiableWithinAt)
          fun x hx => by
            rw [interior_Icc] at hx
            rw [(d x).deriv]; exact mul_nonneg (exp_pos _).le (by linarith [hx.2])
      have := m ⟨le_rfl, by positivity⟩ ⟨hx, h⟩ hx
      simp only [neg_zero, Phi_zero] at this
      norm_num at this
      linarith
    · have m : AntitoneOn (fun x => exp (-(x ^ 2 / 2)) - 2 * Phi (-x)) (Set.Ici (2 * kk)) :=
        antitoneOn_of_deriv_nonpos (convex_Ici _) c.continuousOn (fun x _ => (d x).differentiableAt.differentiableWithinAt)
          fun x hx => by
            rw [interior_Ici] at hx
            rw [(d x).deriv]; exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [Set.mem_Ioi.mp hx])
      have l := gauss_tendsto.sub (tail_tendsto.const_mul 2)
      rw [mul_zero, sub_zero] at l
      refine le_of_tendsto l ?_
      filter_upwards [eventually_ge_atTop x] with y hy
      exact m h (h.trans hy) hy
  have := key (s / 2) (by positivity)
  rw [show -s / 2 = -(s / 2) by ring, show -s ^ 2 / 8 = -((s / 2) ^ 2 / 2) by ring]
  linarith

/-- Mills' lower bound for the normal tail. -/
theorem mills (x : ℝ) : x / (1 + x ^ 2) * phi x ≤ Phi (-x) := by
  have d : ∀ x, HasDerivAt (fun x => Phi (-x) - x / (1 + x ^ 2) * phi x) (-(2 * phi x / (1 + x ^ 2) ^ 2)) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).const_add 1
    have h0 : 1 + x ^ 2 ≠ 0 := by positivity
    refine ((hasDerivAt_tail x).sub (((hasDerivAt_id' x).div h1 h0).mul (hasDerivAt_phi x))).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp; ring
  have m : Antitone fun x => Phi (-x) - x / (1 + x ^ 2) * phi x :=
    antitone_of_deriv_nonpos (fun x => (d x).differentiableAt) fun x => by
      rw [(d x).deriv]
      have := phi_pos x
      exact neg_nonpos.mpr (by positivity)
  have l1 : Tendsto (fun x => x / (1 + x ^ 2) * phi x) atTop (𝓝 0) := by
    have l2 : Tendsto phi atTop (𝓝 0) := by
      have := gauss_tendsto.const_mul kk
      rw [mul_zero] at this
      exact this.congr fun x => (phi_kk x).symm
    refine squeeze_zero' ?_ ?_ l2
    · filter_upwards [eventually_ge_atTop 0] with y hy
      have := phi_pos y
      positivity
    · filter_upwards [eventually_ge_atTop 0] with y hy
      refine mul_le_of_le_one_left (phi_pos y).le ?_
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (y - 1)]
  have l := tail_tendsto.sub l1
  rw [sub_zero] at l
  exact sub_nonneg.mp (m.le_of_tendsto l x)

/-- **The penalty test and the bound for every rule decay with the same exponent.** -/
theorem same_exponent : Tendsto (fun s => log (2 * Phi (-s / 2)) / (s ^ 2 / 8)) atTop (𝓝 (-1)) := by
  have k0 : 0 < kk := by linarith [kk_bounds.1]
  have up : ∀ s : ℝ, 2 ≤ s → log (2 * Phi (-s / 2)) / (s ^ 2 / 8) ≤ -1 := fun s hs => by
    have h := log_le_log (by have := Phi_pos (-s / 2); positivity) (cap_le (by linarith : 0 ≤ s))
    rw [log_exp] at h
    rw [div_le_iff₀ (by positivity)]; linarith
  have lo : ∀ s : ℝ, 2 ≤ s → -1 + (log (2 * kk) * (8 / s ^ 2) - 8 / s) ≤ log (2 * Phi (-s / 2)) / (s ^ 2 / 8) := fun s hs => by
    have s0 : 0 < s := by linarith
    have h1 := mills (s / 2)
    rw [phi_kk, show -(s / 2) = -s / 2 by ring] at h1
    have h2 : 2 * kk / s * exp (-((s / 2) ^ 2 / 2)) ≤ 2 * Phi (-s / 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 two_pos.le)
      have h3 : 1 / s ≤ s / 2 / (1 + (s / 2) ^ 2) := by
        rw [div_le_div_iff₀ s0 (by positivity)]; nlinarith
      calc 2 * kk / s * exp (-((s / 2) ^ 2 / 2)) = 2 * (1 / s * (kk * exp (-((s / 2) ^ 2 / 2)))) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity)) two_pos.le
    have h4 := log_le_log (by positivity) h2
    rw [log_mul (by positivity) (exp_pos _).ne', log_div (by positivity) s0.ne', log_exp] at h4
    have h5 : log s ≤ s := (log_le_sub_one_of_pos s0).trans (by linarith)
    rw [le_div_iff₀ (by positivity)]
    calc (-1 + (log (2 * kk) * (8 / s ^ 2) - 8 / s)) * (s ^ 2 / 8) = -(s ^ 2 / 8) + log (2 * kk) - s := by field_simp; ring
      _ ≤ _ := by linarith [show (s / 2) ^ 2 / 2 = s ^ 2 / 8 by ring]
  have l : Tendsto (fun s : ℝ => -1 + (log (2 * kk) * (8 / s ^ 2) - 8 / s)) atTop (𝓝 (-1)) := by
    have a1 : Tendsto (fun s : ℝ => 8 / s ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have a2 : Tendsto (fun s : ℝ => 8 / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have := (tendsto_const_nhds (x := (-1:ℝ))).add ((a1.const_mul (log (2 * kk))).sub a2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with s hs using lo s hs
  · filter_upwards [eventually_ge_atTop 2] with s hs using up s hs

theorem tail_12 : 0.1146 ≤ Phi (-1.2) := by
  obtain ⟨k1, k2⟩ := kk_bounds
  have k0 : 0 < kk := by linarith
  have dp : ∀ (n : ℕ) (y : ℝ), HasDerivAt (fun y : ℝ => y ^ (n + 1) / (n + 1)) (y ^ n) y := fun n y => by
    have := (hasDerivAt_pow (n + 1) y).div_const (n + 1 : ℝ)
    refine this.congr_deriv ?_
    have : (n + 1 : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]; push_cast; field_simp
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun y => Phi (-y) + kk * (y ^ (0 + 1) / ((0:ℕ) + 1) - y ^ (2 + 1) / ((2:ℕ) + 1) / 2 +
      y ^ (4 + 1) / ((4:ℕ) + 1) / 8 - y ^ (6 + 1) / ((6:ℕ) + 1) / 48 + y ^ (8 + 1) / ((8:ℕ) + 1) / 384 -
      y ^ (10 + 1) / ((10:ℕ) + 1) / 3840 + y * 2.3e-4) := ⟨_, rfl⟩
  have d : ∀ y, HasDerivAt F (-phi y + kk * (1 - y ^ 2 / 2 + y ^ 4 / 8 - y ^ 6 / 48 + y ^ 8 / 384 - y ^ 10 / 3840 + 2.3e-4)) y :=
    fun y => by
      rw [hF]
      refine ((hasDerivAt_tail y).add ((((((((dp 0 y).sub ((dp 2 y).div_const 2)).add ((dp 4 y).div_const 8)).sub
        ((dp 6 y).div_const 48)).add ((dp 8 y).div_const 384)).sub ((dp 10 y).div_const 3840)).add
        ((hasDerivAt_id' y).mul_const 2.3e-4)).const_mul kk)).congr_deriv ?_
      ring
  have m : MonotoneOn F (Set.Icc 0 1.2) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y _ => (d y).continuousAt.continuousWithinAt)
      (fun y _ => (d y).differentiableAt.differentiableWithinAt) fun y hy => by
        rw [interior_Icc] at hy
        have hy' : |y| ≤ 1.2 := abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
        have t := (abs_le.mp ((taylor_gen hy' (by norm_num)).trans (by norm_num : _ ≤ (2.3e-4 : ℝ)))).2
        rw [(d y).deriv, phi_kk]
        nlinarith
  have h := m ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0:ℝ) ≤ 1.2)
  rw [hF] at h
  norm_num [Phi_zero] at h
  norm_num
  linarith

/-- **At most a constant factor**: the constant `κ` of `prop:penalty` and the constant `8/e` of `prop:any-rule` satisfy
`κ ≤ 8/e ≤ 2.23 κ`. -/
theorem constant_factor : ∃ w : ℝ, 0 < w ∧ 4 * Phi (-w / 2) = w * phi (w / 2) ∧
    (∀ t, 0 ≤ t → 2 * t ^ 2 * Phi (-t / 2) ≤ 2 * w ^ 2 * Phi (-w / 2)) ∧
    2 * w ^ 2 * Phi (-w / 2) ≤ 8 / exp 1 ∧ 8 / exp 1 ≤ 2.23 * (2 * w ^ 2 * Phi (-w / 2)) := by
  obtain ⟨w, w0, hw, hmax⟩ := exists_unique_max (p := 2) two_pos
  have hm : ∀ t, 0 ≤ t → 2 * t ^ 2 * Phi (-t / 2) ≤ 2 * w ^ 2 * Phi (-w / 2) := fun t ht => by
    by_cases h : t = w
    · rw [h]
    · have := hmax t ht h
      rw [rpow_two, rpow_two] at this
      linarith
  refine ⟨w, w0, by linarith, hm, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (cap_le w0.le) (sq_nonneg w)
    have h2 := AnyRule.kappa (w ^ 2)
    rw [show -(w ^ 2) / 8 = -w ^ 2 / 8 by ring] at h2
    linarith
  · have h := hm 2.4 (by norm_num)
    rw [show (-2.4 : ℝ) / 2 = -1.2 by norm_num] at h
    have t := tail_12
    have e := Real.exp_one_gt_d9
    rw [div_le_iff₀ (exp_pos 1)]
    nlinarith

end Constants

end RTS.OracleExamples
