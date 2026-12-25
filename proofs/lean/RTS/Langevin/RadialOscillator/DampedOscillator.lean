import RTS.Dynamics.LinearLangevin.LinearChainToLangevin
import RTS.Langevin.RadialOscillator.RadialLimitSmallSteps

/-!
# The damped oscillator of the radial fluctuations (paper: `res:radial`)

* `Osc γ b ϱ w`: the equation `ϱ' = 2 w`, `w' = -ϱ - γ w + √(2 γ) b'` along a path `b`: natural frequency `√2`, velocity
  damping `γ`.
* `osc_solves`, `solves_osc`: with `ϱ(t) = √2 x(√2 t)`, `w(t) = v(√2 t)` it is the kinetic Langevin equation for `(x, v)` with
  friction `γ/√2` at temperature one, along the path `√√2 b(t/√2)`.
* `exists_isOsc`: solutions exist for every Brownian path and every start.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Real
open scoped NNReal

namespace RTS.RadiusOscEq

open Langevin
open WienerIntegral (path)

/-- The damped oscillator with natural frequency `√2` and velocity damping `γ`, driven by the path `b`. -/
structure Osc (γ : ℝ) (b ϱ w : ℝ → ℝ) : Prop where
  c1 : Continuous ϱ
  c2 : Continuous w
  h1 : ∀ t, 0 ≤ t → ϱ t = ϱ 0 + ∫ s in (0 : ℝ)..t, 2 * w s
  h2 : ∀ t, 0 ≤ t → w t = w 0 - (∫ s in (0 : ℝ)..t, (ϱ s + γ * w s)) + √(2 * γ) * b t

theorem r0 : (0 : ℝ) < √2 := by positivity

theorem r2 : √2 * √2 = (2 : ℝ) := mul_self_sqrt (by norm_num)

theorem amp {γ : ℝ} (hγ : 0 ≤ γ) : √(√2 * γ) * √√2 = √(2 * γ) := by
  rw [← sqrt_mul (by positivity)]
  congr 1
  linear_combination γ * r2

variable {γ : ℝ} {b ϱ w x v : ℝ → ℝ}

theorem osc_solves (hγ : 0 ≤ γ) (h : Osc γ b ϱ w) :
    Solves (γ / √2) (√(√2 * γ)) (fun s => √√2 * b (s / √2)) (fun s => ϱ (s / √2) / √2) fun s => w (s / √2) where
  cx := (h.c1.comp (continuous_id.div_const _)).div_const _
  cv := h.c2.comp (continuous_id.div_const _)
  hx t ht := by
    have i1 := intervalIntegral.integral_comp_div (a := 0) (b := t) w r0.ne'
    rw [zero_div, smul_eq_mul] at i1
    rw [i1, zero_div, h.h1 (t / √2) (by positivity), intervalIntegral.integral_const_mul]
    have := r0.ne'
    field_simp
    linear_combination -(∫ s in (0 : ℝ)..t / √2, w s) * r2
  hv t ht := by
    have i1 := intervalIntegral.integral_comp_div (a := 0) (b := t) (fun y => (ϱ y + γ * w y) / √2) r0.ne'
    have i3 : ∫ y in (0 : ℝ)..t / √2, (ϱ y + γ * w y) / √2 = (∫ y in (0 : ℝ)..t / √2, (ϱ y + γ * w y)) / √2 :=
      intervalIntegral.integral_div _ _
    rw [zero_div, smul_eq_mul, i3, mul_div_cancel₀ _ r0.ne'] at i1
    have i2 : ∫ s in (0 : ℝ)..t, (ϱ (s / √2) / √2 + γ / √2 * w (s / √2)) = ∫ s in (0 : ℝ)..t / √2, (ϱ s + γ * w s) := by
      rw [← i1]; congr 1; funext s; ring
    rw [i2, zero_div, h.h2 (t / √2) (by positivity), ← mul_assoc, amp hγ]

theorem solves_osc (hγ : 0 ≤ γ) (h : Solves (γ / √2) (√(√2 * γ)) (fun s => √√2 * b (s / √2)) x v) :
    Osc γ b (fun t => √2 * x (√2 * t)) fun t => v (√2 * t) where
  c1 := continuous_const.mul (h.cx.comp (continuous_const.mul continuous_id))
  c2 := h.cv.comp (continuous_const.mul continuous_id)
  h1 t ht := by
    have i1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) v r0.ne'
    rw [mul_zero, smul_eq_mul] at i1
    rw [intervalIntegral.integral_const_mul, i1, mul_zero, h.hx (√2 * t) (by positivity)]
    have := r0.ne'
    field_simp
    linear_combination (∫ s in (0 : ℝ)..√2 * t, v s) * r2
  h2 t ht := by
    have i1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) (fun y => √2 * (x y + γ / √2 * v y)) r0.ne'
    rw [mul_zero, smul_eq_mul, intervalIntegral.integral_const_mul (√2) (fun y => x y + γ / √2 * v y),
        inv_mul_cancel_left₀ r0.ne'] at i1
    have i2 : ∫ s in (0 : ℝ)..t, (√2 * x (√2 * s) + γ * v (√2 * s)) = ∫ s in (0 : ℝ)..√2 * t, (x s + γ / √2 * v s) := by
      rw [← i1]; congr 1; funext s
      have := r0.ne'
      field_simp
    rw [i2, mul_zero, h.hv (√2 * t) (by positivity), mul_div_cancel_left₀ _ r0.ne', ← mul_assoc, amp hγ]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- `Y z ω` solves the oscillator equation along the path of `B` and starts at `z`, for almost every `ω` and all `z`. -/
def IsOsc (γ : ℝ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (Y : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ z, Osc γ (path B ω) (fun t => Y z ω t 0) (fun t => Y z ω t 1) ∧ Y z ω 0 = z

/-- The number `1/√2`. -/
noncomputable def cc : ℝ≥0 := ⟨(√2)⁻¹, by positivity⟩

theorem cc_coe : (cc : ℝ) = (√2)⁻¹ := rfl

theorem cc_ne : cc ≠ 0 := by
  rw [← NNReal.coe_ne_zero, cc_coe]
  exact inv_ne_zero r0.ne'

/-- The Brownian motion `√√2 B(t/√2)`. -/
noncomputable def BB (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := (√cc)⁻¹ * B (cc * t) ω

theorem BB_brownian (hB : IsBrownianReal B P) : IsBrownianReal (BB B) P := hB.smul cc_ne

theorem BB_path (ω : Ω) : path (BB B) ω = fun s => √√2 * path B ω (s / √2) := by
  funext s
  have e1 : (√cc)⁻¹ = √√2 := by rw [cc_coe, sqrt_inv, inv_inv]
  have e2 : cc * s.toNNReal = (s / √2).toNNReal := by
    rw [div_eq_inv_mul, Real.toNNReal_mul (by positivity)]
    congr 1
    refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ (by positivity), cc_coe]
  rw [path, BB, e1, e2]; rfl

/-- The change of variables from the oscillator to the Langevin equation. -/
noncomputable def toL (Y : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ) (z : Fin 2 → ℝ) (ω : Ω) (t : ℝ) : Fin 2 → ℝ :=
  ![Y ![√2 * z 0, z 1] ω (t / √2) 0 / √2, Y ![√2 * z 0, z 1] ω (t / √2) 1]

theorem isOsc_solution (hγ : 0 ≤ γ) {Y : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (h : IsOsc γ B P Y) :
    IsSolution (γ / √2) (√(√2 * γ)) (BB B) P (toL Y) := by
  filter_upwards [h] with ω hω z
  obtain ⟨h1, h2⟩ := hω ![√2 * z 0, z 1]
  refine ⟨?_, ?_⟩
  · rw [BB_path]; exact osc_solves hγ h1
  · funext i
    fin_cases i
    · simp [toL, h2, r0.ne']
    · simp [toL, h2]

/-- **Solutions exist.** -/
theorem exists_isOsc (hγ : 0 ≤ γ) (hB : IsBrownianReal B P) : ∃ Y, IsOsc γ B P Y := by
  obtain ⟨Z, hZ⟩ := exists_isSolution (γ / √2) (√(√2 * γ)) (BB_brownian hB)
  refine ⟨fun z ω t => ![√2 * Z ![z 0 / √2, z 1] ω (√2 * t) 0, Z ![z 0 / √2, z 1] ω (√2 * t) 1], ?_⟩
  filter_upwards [hZ] with ω hω z
  obtain ⟨h1, h2⟩ := hω ![z 0 / √2, z 1]
  rw [BB_path] at h1
  refine ⟨solves_osc hγ h1, ?_⟩
  funext i
  have := r0.ne'
  fin_cases i
  · simp [h2]; field_simp
  · simp [h2]

end RTS.RadiusOscEq
