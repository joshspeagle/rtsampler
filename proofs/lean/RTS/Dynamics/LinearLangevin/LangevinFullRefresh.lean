import RTS.Dynamics.LinearLangevin.LangevinAutocorrelation
import RTS.Basics.Gaussian.ReferenceSamplerLaws
import RTS.Dynamics.LinearLangevin.OscillatorFirstZero

/-!
# Full refreshes in the Langevin limit (paper: `ass:F`, `thm:records`, `prop:temperatures`(iii), `prop:damping`(iii))

Between refreshes a coordinate follows `x' = v`, `v' = -x - γ v + √(2 C γ) W'` from a fresh `v ~ N(0, 1)`. The endpoint of
a trajectory of length `ϑ` is `C(ϑ) x + c ξ` with `c² = S(ϑ)² + C (1 - C(ϑ)² - S(ϑ)²)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

set_option linter.unusedSectionVars false

namespace RTS.Langevin

/-! ### The first row of the flow -/

/-- The first row of the flow is the only solution of `y₀' = -y₁`, `y₁' = y₀ - γ y₁` with its initial value. -/
theorem row_unique {γ : ℝ} {y z : ℝ → ℝ} (hy : ∀ t, HasDerivAt y (-z t) t) (hz : ∀ t, HasDerivAt z (y t - γ * z t) t)
    (h0 : y 0 = 1) (h1 : z 0 = 0) (t : ℝ) : y t = C γ t ∧ z t = S γ t := by
  let a : ℝ → ℝ := fun s => y s - C γ s
  let b : ℝ → ℝ := fun s => z s - S γ s
  have da : ∀ s, HasDerivAt a (-b s) s := fun s => ((hy s).fun_sub (hasDerivAt_C γ s)).congr_deriv (by simp only [b]; ring)
  have db : ∀ s, HasDerivAt b (a s - γ * b s) s := fun s => ((hz s).fun_sub (hasDerivAt_S γ s)).congr_deriv (by simp only [a, b]; ring)
  -- `e^{-K s} (a² + b²)` does not increase and `e^{K s} (a² + b²)` does not decrease, with `K = 2 |γ|`
  let K : ℝ := 2 * |γ|
  let u : ℝ → ℝ := fun s => a s ^ 2 + b s ^ 2
  have du : ∀ s, HasDerivAt u (-(2 * γ * b s ^ 2)) s := fun s =>
    (((da s).fun_pow 2).fun_add ((db s).fun_pow 2)).congr_deriv (by push_cast; ring)
  have u0 : u 0 = 0 := by simp [u, a, b, h0, h1, C_zero, S_zero]
  have bd : ∀ s, |2 * γ * b s ^ 2| ≤ K * u s := fun s => by
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (b s))]
    exact mul_le_mul_of_nonneg_left (by simp only [u]; nlinarith [sq_nonneg (a s)]) (by positivity)
  have un : ∀ s, 0 ≤ u s := fun s => by simp only [u]; positivity
  have d1 : ∀ s, HasDerivAt (fun s => Real.exp (-(K * s)) * u s) (-(Real.exp (-(K * s)) * (K * u s + 2 * γ * b s ^ 2))) s := fun s => by
    have h : HasDerivAt (fun s => -(K * s)) (-K) s := by simpa using ((hasDerivAt_id s).const_mul K).fun_neg
    exact (h.exp.fun_mul (du s)).congr_deriv (by ring)
  have d2 : ∀ s, HasDerivAt (fun s => Real.exp (K * s) * u s) (Real.exp (K * s) * (K * u s - 2 * γ * b s ^ 2)) s := fun s => by
    have h : HasDerivAt (fun s => K * s) K s := by simpa using (hasDerivAt_id s).const_mul K
    exact (h.exp.fun_mul (du s)).congr_deriv (by ring)
  have m1 : Antitone fun s => Real.exp (-(K * s)) * u s := by
    refine antitone_of_deriv_nonpos (fun s => (d1 s).differentiableAt) fun s => ?_
    rw [(d1 s).deriv]
    have := mul_nonneg (Real.exp_pos (-(K * s))).le (by linarith [(abs_le.mp (bd s)).1] : 0 ≤ K * u s + 2 * γ * b s ^ 2)
    linarith
  have m2 : Monotone fun s => Real.exp (K * s) * u s := by
    refine monotone_of_deriv_nonneg (fun s => (d2 s).differentiableAt) fun s => ?_
    rw [(d2 s).deriv]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (bd s)).2])
  have hu : u t = 0 := by
    refine le_antisymm ?_ (un t)
    rcases le_total 0 t with ht | ht
    · have h := m1 ht
      simp only [u0, mul_zero] at h
      exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)
    · have h := m2 ht
      simp only [u0, mul_zero] at h
      exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)
  have ha : a t = 0 := by have := un t; simp only [u] at hu; nlinarith [sq_nonneg (a t), sq_nonneg (b t)]
  have hb : b t = 0 := by simp only [u] at hu; nlinarith [sq_nonneg (a t), sq_nonneg (b t)]
  exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩

/-- Without friction the flow is the rotation. -/
theorem no_friction (t : ℝ) : C 0 t = Real.cos t ∧ S 0 t = Real.sin t := by
  have h := row_unique (γ := 0) (y := Real.cos) (z := Real.sin) Real.hasDerivAt_cos
    (fun t => (Real.hasDerivAt_sin t).congr_deriv (by ring)) Real.cos_zero Real.sin_zero t
  exact ⟨h.1.symm, h.2.symm⟩

/-- For friction `2 sin α < 2` the entry `C` is the explicit damped cosine whose first zero is `(π/2 + α) / cos α`. -/
theorem explicit {α : ℝ} (hα : Real.cos α ≠ 0) (t : ℝ) : C (2 * Real.sin α) t = FirstZero.C α t := by
  obtain ⟨i1, i2⟩ := FirstZero.initial hα
  refine ((row_unique (γ := 2 * Real.sin α) (y := FirstZero.C α) (z := fun t => -FirstZero.C' α t)
    (fun t => (FirstZero.hasDerivAt_C hα t).congr_deriv (by ring)) (fun t => ?_) i1 (by simp [i2]) t).1).symm
  exact (FirstZero.hasDerivAt_C' hα t).fun_neg.congr_deriv (by ring)

/-- `|C(t)| < 1` at every positive time when there is friction. -/
theorem C_sq_lt {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) : C γ t ^ 2 < 1 := by
  have h := one_sub γ t
  have c : Continuous fun s => S γ s ^ 2 := (continuous_S γ).pow 2
  have pos : 0 < ∫ s in (0 : ℝ)..t, S γ s ^ 2 := by
    -- `S` is not identically zero near `0`, because `S'(0) = 1`
    have hd := (hasDerivAt_S γ 0)
    rw [C_zero, S_zero, mul_zero, sub_zero] at hd
    have hne : ∀ᶠ s in 𝓝[>] (0 : ℝ), S γ s ≠ 0 := by
      have := hd.eventually_ne (c := 0) one_ne_zero
      exact this.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
    obtain ⟨s, hs, hs2⟩ := (hne.and (Ioo_mem_nhdsGT ht)).exists
    refine intervalIntegral.integral_pos ht c.continuousOn (fun r _ => sq_nonneg _) ⟨s, ⟨hs2.1.le, hs2.2.le⟩, by positivity⟩
  have : 0 < 2 * γ * ∫ s in (0 : ℝ)..t, S γ s ^ 2 := by positivity
  nlinarith [sq_nonneg (S γ t)]

/-! ### Endpoint laws -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- A position with law `μ` and an independent fresh velocity. -/
noncomputable def fresh (μ : Measure ℝ) : Measure (Fin 2 → ℝ) := (μ.prod (gaussianReal 0 1)).map fun q => ![q.1, q.2]

theorem measurable_pair : Measurable fun q : ℝ × ℝ => (![q.1, q.2] : Fin 2 → ℝ) :=
  measurable_pi_iff.mpr fun i => by fin_cases i <;> simp <;> fun_prop

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (fresh μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_pair.aemeasurable).mpr inferInstance

/-- Variance that a trajectory of length `t` adds. -/
noncomputable def added (γ T t : ℝ) : ℝ := S γ t ^ 2 + T * (1 - C γ t ^ 2 - S γ t ^ 2)

theorem added_nonneg {γ T t : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T) (ht : 0 ≤ t) : 0 ≤ added γ T t := by
  have := sq_le_one hγ ht
  exact add_nonneg (sq_nonneg _) (mul_nonneg hT (by linarith))

/-- **Endpoint of a trajectory with a fresh velocity**: `x' = C(ϑ) x + c ξ`. -/
theorem endpoint {γ c T : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T) (hc : c ^ 2 = 2 * γ * T) (hB : IsBrownianReal B P)
    {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z) {t : ℝ} (ht : 0 ≤ t) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ((fresh μ).prod P).map (fun p => Z p.1 p.2 t 0) = Reference.arStep (C γ t) (√(added γ T t)) μ := by
  have mz : AEMeasurable (fun p : (Fin 2 → ℝ) × Ω => Z p.1 p.2 t 0) ((fresh μ).prod P) :=
    (measurable_pi_apply (0 : Fin 2)).comp_aemeasurable (aemeasurable_solution hB hZ (fresh μ) ht)
  haveI : IsProbabilityMeasure (((fresh μ).prod P).map fun p => Z p.1 p.2 t 0) := (Measure.isProbabilityMeasure_map_iff mz).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun u => ?_)
  rw [Reference.charFun_arStep, Reference.charFun_gauss, charFun_apply, integral_map mz (by fun_prop)]
  have h := fdd hc hB hZ (fresh μ) (ι := Unit) (τ := fun _ => t) (fun _ => ht) (fun _ => ![u, 0])
  simp only [Finset.univ_unique, Finset.sum_singleton, cov_self, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
    mul_zero, add_zero] at h
  have e1 : ∀ p : (Fin 2 → ℝ) × Ω, (inner ℝ (Z p.1 p.2 t 0) u : ℝ) = u * Z p.1 p.2 t 0 := fun p => by
    simp only [RCLike.inner_apply, conj_trivial]
  simp only [e1]
  rw [h]
  have e2 : ∫ z, Complex.exp (((u * (flow γ t *ᵥ z) 0 : ℝ) : ℂ) * Complex.I) ∂fresh μ =
      charFun μ (C γ t * u) * Complex.exp ((-(S γ t ^ 2 * u ^ 2) / 2 : ℝ)) := by
    rw [fresh, integral_map measurable_pair.aemeasurable (by
      refine Continuous.aestronglyMeasurable ?_
      simp only [Matrix.mulVec, dotProduct]; fun_prop)]
    have e3 : ∀ q : ℝ × ℝ, Complex.exp (((u * (flow γ t *ᵥ ![q.1, q.2]) 0 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((inner ℝ q.1 (C γ t * u) : ℝ) * Complex.I) * Complex.exp ((inner ℝ q.2 (S γ t * u) : ℝ) * Complex.I) := fun q => by
      rw [← Complex.exp_add]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, C, S]
      push_cast; ring_nf
    simp only [e3]
    rw [integral_prod_mul (fun x : ℝ => Complex.exp ((inner ℝ x (C γ t * u) : ℝ) * Complex.I))
      (fun y : ℝ => Complex.exp ((inner ℝ y (S γ t * u) : ℝ) * Complex.I)), ← charFun_apply, ← charFun_apply, charFun_gaussianReal]
    congr 2
    push_cast; simp; ring
  rw [e2, mul_assoc, ← Complex.exp_add, smul_eq_mul]
  congr 2
  have e4 : (1 - flow γ t * (flow γ t)ᵀ) 0 0 = 1 - C γ t ^ 2 - S γ t ^ 2 := by
    simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, C, S]; ring
  rw [e4, Real.sq_sqrt (added_nonneg hγ hT ht), added, Real.norm_eq_abs, sq_abs]
  push_cast; ring

/-- `prop:temperatures`(iii), the factor `Υ`. -/
noncomputable def dilution (γ t : ℝ) : ℝ := (1 - C γ t ^ 2 - S γ t ^ 2) / (1 - C γ t ^ 2)

/-- **`prop:temperatures`(iii)**: under full refreshes at a fixed angle the only stationary endpoint law is `N(0, 1 + α Υ)`,
with `α = T - 1` for noise temperature `T = C_ii`. -/
theorem full_refresh {γ c T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T) (hc : c ^ 2 = 2 * γ * T) (hB : IsBrownianReal B P)
    {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z) {t : ℝ} (ht : 0 < t) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ((fresh μ).prod P).map (fun p => Z p.1 p.2 t 0) = μ ↔ μ = Reference.gauss ℝ (√(1 + (T - 1) * dilution γ t)) := by
  rw [endpoint hγ.le hT hc hB hZ ht.le μ]
  have h1 := C_sq_lt hγ ht
  have h2 := sq_le_one hγ.le ht.le
  have h3 : 0 < 1 - C γ t ^ 2 := by linarith
  have e : (1 - C γ t ^ 2) * (1 + (T - 1) * dilution γ t) = added γ T t := by
    rw [dilution, added]; field_simp; ring
  have pos : 0 ≤ 1 + (T - 1) * dilution γ t := by
    have := added_nonneg hγ.le hT ht.le
    rw [← e] at this
    exact nonneg_of_mul_nonneg_right this h3
  refine Reference.arStep_eq_iff (abs_lt_of_sq_lt_sq' (by simpa using h1) zero_le_one |> abs_lt.mpr) ?_ μ
  rw [Real.sq_sqrt pos, Real.sq_sqrt (added_nonneg hγ.le hT ht.le), e]

/-- With `T = 1` the stationary endpoint law is `N(0, 1)`. -/
theorem full_refresh_one {γ c : ℝ} (hγ : 0 < γ) (hc : c ^ 2 = 2 * γ) (hB : IsBrownianReal B P)
    {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z) {t : ℝ} (ht : 0 < t) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ((fresh μ).prod P).map (fun p => Z p.1 p.2 t 0) = μ ↔ μ = Reference.gauss ℝ 1 := by
  have h := full_refresh hγ zero_le_one (by rw [hc, mul_one]) hB hZ ht μ
  simpa using h

/-! ### Small friction -/

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
theorem continuous_friction (t : ℝ) (i j : Fin 2) : Continuous fun γ => flow γ t i j := by
  haveI : CompleteSpace (Matrix (Fin 2) (Fin 2) ℝ) := FiniteDimensional.complete ℝ _
  have h1 : Continuous fun γ : ℝ => t • drift γ := by
    refine Continuous.const_smul (continuous_matrix fun a b => ?_) t
    fin_cases a <;> fin_cases b <;> simp [drift] <;> fun_prop
  have h2 : Continuous fun γ => flow γ t := NormedSpace.exp_continuous.comp h1
  exact (continuous_apply_apply i j).comp h2

/-- **`Υ ~ 2 γ 𝓗(ϑ)`** as the friction goes to zero, `𝓗(ϑ) = (2 ϑ - sin 2ϑ) / (4 sin² ϑ)`. -/
theorem dilution_small {t : ℝ} (ht : 0 < t) (hs : Real.sin t ≠ 0) :
    Tendsto (fun γ => dilution γ t / γ) (𝓝[>] 0) (𝓝 (2 * ((2 * t - Real.sin (2 * t)) / (4 * Real.sin t ^ 2)))) := by
  have l1 : Tendsto (fun γ => 1 - C γ t ^ 2) (𝓝[>] 0) (𝓝 (Real.sin t ^ 2)) := by
    have h : Tendsto (fun γ => 1 - C γ t ^ 2) (𝓝 0) (𝓝 (1 - C 0 t ^ 2)) :=
      (((continuous_friction t 0 0).tendsto 0).pow 2).const_sub 1
    rw [(no_friction t).1, show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by have := Real.sin_sq_add_cos_sq t; linarith] at h
    exact h.mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun γ => ∫ s in (0 : ℝ)..t, S γ s ^ 2) (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, Real.sin s ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (by simp) ?_
    · exact .of_forall fun γ => ((continuous_S γ).pow 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      refine .of_forall fun s hs => ?_
      rw [Set.uIoc_of_le ht.le] at hs
      have := sq_le_one (le_of_lt hγ) hs.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (C γ s)]
    · refine .of_forall fun s _ => ?_
      have h : Tendsto (fun γ => S γ s ^ 2) (𝓝 0) (𝓝 (S 0 s ^ 2)) := ((continuous_friction s 0 1).tendsto 0).pow 2
      rw [(no_friction s).2] at h
      exact h.mono_left nhdsWithin_le_nhds
  have l3 := (l2.const_mul 2).div l1 (pow_ne_zero 2 hs)
  have e : 2 * (∫ s in (0 : ℝ)..t, Real.sin s ^ 2) / Real.sin t ^ 2 = 2 * ((2 * t - Real.sin (2 * t)) / (4 * Real.sin t ^ 2)) := by
    rw [integral_sin_sq, Real.sin_two_mul, Real.sin_zero]; field_simp; ring
  rw [← e]
  refine l3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hγ' : γ ≠ 0 := ne_of_gt hγ
  rw [dilution, one_sub, Pi.div_apply]
  field_simp

/-! ### `thm:records` -/

/-- Expected value of `f` at the next endpoint from position `x`: a length `θ ~ Λ`, a fresh velocity and a new path. -/
noncomputable def transfer (P : Measure Ω) (Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ) (Λ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ θ, ∫ p, f (Z p.1 p.2 θ 0) ∂((fresh (Measure.dirac x)).prod P) ∂Λ

theorem stdGaussian_line : stdGaussian ℝ = gaussianReal 0 1 := by
  refine Measure.ext_of_charFun (funext fun u => ?_)
  rw [charFun_stdGaussian, charFun_gaussianReal, Real.norm_eq_abs]
  congr 1
  have : ((|u| : ℝ) : ℂ) ^ 2 = (u : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, sq_abs]; push_cast; rfl
  rw [this]; push_cast; ring

/-- From position `x` the endpoint is `C(θ) x + √(1 - C(θ)²) ξ` when `T = 1`. -/
theorem endpoint_from {γ c : ℝ} (hγ : 0 ≤ γ) (hc : c ^ 2 = 2 * γ) (hB : IsBrownianReal B P)
    {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ p, f (Z p.1 p.2 t 0) ∂((fresh (Measure.dirac x)).prod P) = ∫ ξ, f (C γ t * x + √(1 - C γ t ^ 2) * ξ) ∂gaussianReal 0 1 := by
  have mz : AEMeasurable (fun p : (Fin 2 → ℝ) × Ω => Z p.1 p.2 t 0) ((fresh (Measure.dirac x)).prod P) :=
    (measurable_pi_apply (0 : Fin 2)).comp_aemeasurable (aemeasurable_solution hB hZ _ ht)
  rw [← integral_map (φ := fun p : (Fin 2 → ℝ) × Ω => Z p.1 p.2 t 0) (f := f) mz hf.aestronglyMeasurable,
    endpoint hγ zero_le_one (by rw [hc, mul_one]) hB hZ ht, Reference.arStep, stdGaussian_line, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) hf.aestronglyMeasurable]
  have : added γ 1 t = 1 - C γ t ^ 2 := by rw [added]; ring
  rw [this]; rfl

/-- **`thm:records`**: the endpoints of `x₁` and `x₁²` under full refreshes at random lengths `θ ~ Λ` are first-order
autoregressions with coefficients `E C(θ)` and `E C(θ)²`, and their lag-`k` autocovariances are geometric. -/
theorem records {γ c : ℝ} (hγ : 0 ≤ γ) (hc : c ^ 2 = 2 * γ) (hB : IsBrownianReal B P)
    {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z) (Λ : Measure ℝ) [IsProbabilityMeasure Λ]
    (hΛ : ∀ᵐ θ ∂Λ, 0 ≤ θ) :
    transfer P Z Λ (fun x => x) = (fun x => (∫ θ, C γ θ ∂Λ) * x) ∧
    transfer P Z Λ (fun x => x ^ 2 - 1) = (fun x => (∫ θ, C γ θ ^ 2 ∂Λ) * (x ^ 2 - 1)) ∧
    ∀ (k : ℕ) (μ : Measure ℝ), ∫ x, x * ((transfer P Z Λ)^[k] fun x => x) x ∂μ = (∫ θ, C γ θ ∂Λ) ^ k * ∫ x, x ^ 2 ∂μ ∧
      ∫ x, (x ^ 2 - 1) * ((transfer P Z Λ)^[k] fun x => x ^ 2 - 1) x ∂μ = (∫ θ, C γ θ ^ 2 ∂Λ) ^ k * ∫ x, (x ^ 2 - 1) ^ 2 ∂μ := by
  let a : ℝ → ℝ := fun θ => C γ (max θ 0)
  have ha : ∀ θ, a θ ^ 2 ≤ 1 := fun θ => C_sq_le hγ (le_max_right _ _)
  have ea : ∀ᵐ θ ∂Λ, a θ = C γ θ := by filter_upwards [hΛ] with θ h; simp only [a, max_eq_left h]
  have e1 : ∫ θ, C γ θ ∂Λ = ∫ θ, a θ ∂Λ := integral_congr_ae (by filter_upwards [ea] with θ h using h.symm)
  have e2 : ∫ θ, C γ θ ^ 2 ∂Λ = ∫ θ, a θ ^ 2 ∂Λ := integral_congr_ae (by filter_upwards [ea] with θ h; rw [h])
  have tr : ∀ {f : ℝ → ℝ}, Measurable f → transfer P Z Λ f = Schemes.T Λ a f := fun {f} hf => by
    funext x
    refine integral_congr_ae ?_
    filter_upwards [hΛ, ea] with θ h h'
    simp only [endpoint_from hγ hc hB hZ h x hf, h']
  have t1 : transfer P Z Λ (fun x => x) = fun x => (∫ θ, C γ θ ∂Λ) * x := by
    rw [tr (f := fun x => x) measurable_id, Schemes.T_id, e1]
  have t2 : transfer P Z Λ (fun x => x ^ 2 - 1) = fun x => (∫ θ, C γ θ ^ 2 ∂Λ) * (x ^ 2 - 1) := by
    rw [tr (by fun_prop), Schemes.T_sq ha, e2]
  have cm : ∀ (r : ℝ) (f : ℝ → ℝ), transfer P Z Λ (fun x => r * f x) = fun x => r * transfer P Z Λ f x := fun r f => by
    funext x; simp only [transfer, integral_const_mul]
  have it : ∀ {f : ℝ → ℝ} {r : ℝ}, transfer P Z Λ f = (fun x => r * f x) → ∀ k, (transfer P Z Λ)^[k] f = fun x => r ^ k * f x :=
    fun {f r} h k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ih, cm, h]; funext x; ring
  refine ⟨t1, t2, fun k μ => ⟨?_, ?_⟩⟩
  · rw [it t1, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)
  · rw [it t2, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)

/-- `prop:damping`(iii): for friction `γ = 2 sin α < 2` a trajectory that ends at the first zero `θ₀` of `C` gives
independent endpoints: from every position the endpoint law is `N(0, 1)`. A trajectory of length `θ₀` costs `θ₀ σ₁² / (2 γ)`
datum gradients, which is below the cost `σ₁² / γ` of (ii) exactly when `θ₀ < 2`. -/
theorem first_zero_endpoint {α c : ℝ} (h0 : 0 ≤ α) (h1 : α < Real.pi / 2) (hc : c ^ 2 = 2 * (2 * Real.sin α)) (hB : IsBrownianReal B P)
    {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution (2 * Real.sin α) c B P Z) (x : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ p, f (Z p.1 p.2 (FirstZero.zero α) 0) ∂((fresh (Measure.dirac x)).prod P) = ∫ ξ, f ξ ∂gaussianReal 0 1 := by
  have hp : 0 < Real.cos α := FirstZero.cos_pos' h0 h1
  have hz := (FirstZero.first_zero h0 h1)
  have hs : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have ht : 0 ≤ FirstZero.zero α := by rw [FirstZero.zero]; positivity
  have e : C (2 * Real.sin α) (FirstZero.zero α) = 0 := by rw [explicit hp.ne']; exact hz.1
  rw [endpoint_from (by positivity) hc hB hZ ht x hf, e]
  simp

theorem first_zero_cost {σ2 θ γ : ℝ} (hσ : 0 < σ2) (hγ : 0 < γ) : σ2 * θ / (2 * γ) = 1 / 2 * θ * σ2 / γ ∧
    (σ2 * θ / (2 * γ) < σ2 / γ ↔ θ < 2) := by
  refine ⟨by field_simp, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) hγ]
  constructor
  · intro h; have : 0 < σ2 * γ := by positivity
    nlinarith
  · intro h; have : 0 < σ2 * γ := by positivity
    nlinarith

end RTS.Langevin
