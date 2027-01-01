import RTS.Concentration.FixedStep.ConcentrationStatement

/-!
# A joint limit for the noisy chain (paper: `thm:concentration`, corollary)

For every step `h` there is a dimension from which every stationary law is within `C h` of the unit orbit, with one constant `C`
for all `h`. Along `h → 0` with `D` above that dimension the limit is therefore joint. How that dimension grows with `1 / h` is not
stated.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RTS.JointLimit

open Sampler NoisyStep StepMoments StepDrift Existence

theorem joint {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) {p : ℕ} (hp : p ≠ 0) :
    ∃ h0, 0 < h0 ∧ ∃ C, 0 ≤ C ∧ ∀ h σ T : ℝ, 0 < h → h ≤ h0 → 0 < σ → σ ^ 2 * h = 2 * γn → 0 ≤ T →
      1 / √(1 + T) = 1 - γr * h → ∃ Ds, 0 < Ds ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → Ds ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ 1 / Ds →
          ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
            ∫⁻ s, ENNReal.ofReal (dist (obs s) (1, 0) ^ p) ∂μ ≤ ENNReal.ofReal (C * h ^ p) := by
  obtain ⟨h0, h00, C₀, C00, H⟩ := ConcentrationTheorem.concentration hγ hr
  refine ⟨h0, h00, 2 ^ p * (1 + C₀ ^ p), by positivity, fun h σ T hh hh0 hσ hσγ hT hTγ => ?_⟩
  obtain ⟨Rs, -, R1, -, -, -, L, -⟩ := H h σ T hh hh0 hσ hσγ hT (.of_eq hTγ)
  obtain ⟨Cp, C0, D₀, hL⟩ := L p hp
  obtain ⟨c, hc⟩ : ∃ c, c = max 1 Cp := ⟨_, rfl⟩
  have c1 : 1 ≤ c := hc ▸ le_max_left _ _
  have c2 : Cp ≤ c := hc ▸ le_max_right _ _
  have D1 : 0 < 2 * c / h := by positivity
  refine ⟨max D₀ (2 * c / h), lt_max_of_lt_right D1, fun E _ _ _ _ _ d κ ν P hd hν μ _ hμ => ?_⟩
  have d1 : 2 * c / h ≤ d := (le_max_right _ _).trans hd
  have e1 : 1 / d + |ν ^ 2 * d ^ 2 - T| ≤ h / c := by
    have a : 1 / d ≤ 1 / (2 * c / h) := one_div_le_one_div_of_le D1 d1
    have b : 1 / max D₀ (2 * c / h) ≤ 1 / (2 * c / h) := one_div_le_one_div_of_le D1 (le_max_right _ _)
    have e : 1 / (2 * c / h) + 1 / (2 * c / h) = h / c := by field_simp; ring
    linarith
  have d0 : 0 < d := D1.trans_le d1
  have e2 : Cp * (1 / d + |ν ^ 2 * d ^ 2 - T|) ^ p ≤ h ^ p := by
    calc _ ≤ c * (h / c) ^ p := by gcongr
      _ ≤ c ^ p * (h / c) ^ p := by gcongr; exact le_self_pow₀ c1 hp
      _ = _ := by rw [← mul_pow]; congr 1; field_simp
  have R2 : dist ((Rs, 0) : ℝ × ℝ) (1, 0) ≤ C₀ * h := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_le R1 (by positivity)
  have key := (hL E d κ ν P ((le_max_left _ _).trans hd) μ inferInstance hμ).trans (ENNReal.ofReal_le_ofReal e2)
  have pt : ∀ s : E × Dir E, ENNReal.ofReal (dist (obs s) (1, 0) ^ p) ≤
      ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (dist (obs s) (Rs, 0) ^ p) + ENNReal.ofReal (2 ^ p * (C₀ * h) ^ p) := fun s => by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨x, hx⟩ : ∃ x, x = dist (obs s) (Rs, 0) := ⟨_, rfl⟩
    have x0 : 0 ≤ x := hx ▸ dist_nonneg
    have y0 : 0 ≤ C₀ * h := by positivity
    have t : dist (obs s) (1, 0) ≤ x + C₀ * h := by rw [hx]; exact (dist_triangle _ (Rs, 0) _).trans (by linarith)
    rw [← hx]
    calc _ ≤ (x + C₀ * h) ^ p := by gcongr
      _ ≤ (2 * max x (C₀ * h)) ^ p := by
          gcongr
          linarith [le_max_left x (C₀ * h), le_max_right x (C₀ * h)]
      _ = 2 ^ p * max x (C₀ * h) ^ p := mul_pow _ _ _
      _ ≤ _ := by
          rcases max_cases x (C₀ * h) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
          · have : 0 ≤ 2 ^ p * (C₀ * h) ^ p := by positivity
            linarith
          · have : 0 ≤ 2 ^ p * x ^ p := by positivity
            linarith
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul_right key _) le_rfl).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end RTS.JointLimit
