import RTS.Langevin.RadialOscillator.RadialChainToOscillator

/-!
# Autocorrelation time of the damped oscillator (paper: `res:radial`)

For the stationary solution of `ϱ' = 2 w`, `w' = -ϱ - γ w + √(2 γ) B'` with the start law `N(0, diag (2, 1))`:

* `osc_corr`: the autocorrelation of `ϱ` at lag `t` is `C(√2 t)`, where `C` is that of the Langevin equation with friction
  `γ/√2`.
* `osc_time`: its integral over the whole line is `γ`.
-/

open MeasureTheory Measure ProbabilityTheory Filter Topology Matrix Real
open scoped NNReal

namespace RTS.RadiusOscTimes

open RadiusOscEq RadiusOscFdd
open Langevin (therm corr C corr_solution integral_C aemeasurable_solution)

theorem corr_scale {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} {X Y : Ξ → ℝ} {a : ℝ} (ha : 0 < a) :
    corr Q (fun ω => a * X ω) (fun ω => a * Y ω) = corr Q X Y := by
  rw [corr, corr, covariance_const_mul_left, covariance_const_mul_right, variance_const_mul, variance_const_mul]
  have e : √(a ^ 2 * Var[X; Q] * (a ^ 2 * Var[Y; Q])) = a * a * √(Var[X; Q] * Var[Y; Q]) := by
    have : a ^ 2 * Var[X; Q] * (a ^ 2 * Var[Y; Q]) = (a * a) ^ 2 * (Var[X; Q] * Var[Y; Q]) := by ring
    rw [this, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  rw [e, ← mul_assoc]
  exact mul_div_mul_left _ _ (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {γ : ℝ}
  {Y : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ}

theorem amp_sq (hγ : 0 ≤ γ) : √(√2 * γ) ^ 2 = 2 * (γ / √2) * 1 := by
  have h0 := r0.ne'
  rw [sq_sqrt (by have := r0; positivity)]
  field_simp
  linear_combination γ * r2

/-- **The autocorrelation of the radial variable** in the stationary oscillator. -/
theorem osc_corr (hγ : 0 ≤ γ) (hB : IsBrownianReal B P) (hY : IsOsc γ B P Y) {t : ℝ} (ht : 0 ≤ t) :
    corr (oscStart.prod P) (fun p => Y p.1 p.2 0 0) (fun p => Y p.1 p.2 t 0) = C (γ / √2) (√2 * t) := by
  have h0 := r0.ne'
  have hZ := isOsc_solution hγ hY
  have hB' := BB_brownian hB
  have ht' : 0 ≤ √2 * t := mul_nonneg r0.le ht
  have c0 := (corr_solution (γ := γ / √2) (div_nonneg hγ r0.le) one_pos (amp_sq hγ) hB' hZ ht').1
  have m1 := aemeasurable_solution hB' hZ (therm 1) le_rfl
  have m2 := aemeasurable_solution hB' hZ (therm 1) ht'
  have m : AEMeasurable (fun p : (Fin 2 → ℝ) × Ω => (toL Y p.1 p.2 0 0, toL Y p.1 p.2 (√2 * t) 0)) ((therm 1).prod P) :=
    ((measurable_pi_apply 0).comp_aemeasurable m1).prodMk ((measurable_pi_apply 0).comp_aemeasurable m2)
  obtain ⟨F, hF⟩ : ∃ F : (Fin 2 → ℝ) × Ω → ℝ × ℝ, F = fun p => ((√2)⁻¹ * Y p.1 p.2 0 0, (√2)⁻¹ * Y p.1 p.2 t 0) := ⟨_, rfl⟩
  have e : (fun p : (Fin 2 → ℝ) × Ω => (toL Y p.1 p.2 0 0, toL Y p.1 p.2 (√2 * t) 0)) = F ∘ Prod.map sc id := by
    funext p
    rw [hF]
    simp [toL, sc, div_eq_inv_mul, h0]
  have em := (scE.prodCongr (MeasurableEquiv.refl Ω)).measurableEmbedding
  have k : AEMeasurable F (((therm 1).prod P).map (Prod.map sc id)) := by
    refine (em.aemeasurable_map_iff (μ := (therm 1).prod P)).mpr ?_
    rw [e] at m; exact m
  have l : oscStart.prod P = ((therm 1).prod P).map (Prod.map sc id) := by
    rw [← Measure.map_prod_map _ _ sc_meas measurable_id, Measure.map_id, ← oscStart_eq]
  have k' : AEMeasurable F (oscStart.prod P) := by rw [l]; exact k
  have law : ((therm 1).prod P).map (fun p => (toL Y p.1 p.2 0 0, toL Y p.1 p.2 (√2 * t) 0)) = (oscStart.prod P).map F := by
    rw [e, ← AEMeasurable.map_map_of_aemeasurable k (sc_meas.prodMap measurable_id).aemeasurable, ← l]
  rw [hF] at k' law
  have c1 := Langevin.corr_map m k' law measurable_id
  simp only [id] at c1
  rw [← c0, c1, corr_scale (inv_pos.mpr r0)]

/-- **The autocorrelation time** `∫ Corr(ϱ(0), ϱ(t)) dt` of the radial variable is `γ`. -/
theorem osc_time (hγ : 0 < γ) (hB : IsBrownianReal B P) (hY : IsOsc γ B P Y) :
    Tendsto (fun M => 2 * ∫ t in (0 : ℝ)..M, corr (oscStart.prod P) (fun p => Y p.1 p.2 0 0) (fun p => Y p.1 p.2 t 0)) atTop
        (𝓝 γ) := by
  have h0 := r0.ne'
  have l := ((integral_C (div_pos hγ r0)).comp (tendsto_id.const_mul_atTop r0)).const_mul (√2)⁻¹
  have e : (√2)⁻¹ * (2 * (γ / √2)) = γ := by
    field_simp
    linear_combination -r2
  rw [e] at l
  refine l.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with M hM
  have i1 : ∫ t in (0 : ℝ)..M, corr (oscStart.prod P) (fun p => Y p.1 p.2 0 0) (fun p => Y p.1 p.2 t 0) =
      ∫ t in (0 : ℝ)..M, C (γ / √2) (√2 * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hM] at ht
    exact osc_corr hγ.le hB hY ht.1
  have i2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := M) (C (γ / √2)) h0
  rw [mul_zero, smul_eq_mul] at i2
  rw [i1, i2]
  simp only [Function.comp_apply, id]
  ring

end RTS.RadiusOscTimes
