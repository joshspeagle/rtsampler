import RTS.Langevin.GaussianLangevin.LangevinLimitStatement
import RTS.Basics.LinearChains.IndependentNoiseExists

/-!
# The hypotheses of the Langevin limit can hold (paper: `thm:limit`)

For every noise friction and every refresh friction there are step sizes, noise levels, refreshes, radii, a normal noise, a Brownian
motion and a solution of the kinetic Langevin equation that satisfy all hypotheses of `LimitTheorem.limit_linear_chain`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open RTS.LangevinLimit RTS.NoisyStep RTS.Langevin
open scoped NNReal

namespace RTS.LimitInstance

/-- **All hypotheses of `thm:limit`(ii),(iii) hold together** along steps that go to zero. -/
theorem hypotheses_hold {γn γr : ℝ} (hn : 0 < γn) (hr : 0 ≤ γr) :
    ∃ (h σ T R : ℕ → ℝ) (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω') (P : Measure Ω) (P' : Measure Ω')
      (w : ℕ × Fin 2 → Ω → ℝ) (B : ℝ≥0 → Ω' → ℝ) (Z : (Fin 2 → ℝ) → Ω' → ℝ → Fin 2 → ℝ),
      LimitLinear.Regime γn γr h σ T R ∧ (∀ j, LimitLinear.rf (T j) = 1 - γr * h j) ∧
        (∀ j, Fl (h j) (σ j) (T j) (R j, 0) = (R j, 0)) ∧ IsProbabilityMeasure P ∧
        IsProbabilityMeasure P' ∧ LinChain.Noise w P ∧ IsBrownianReal B P' ∧
          IsSolution (γn + γr) √(2 * (γn + γr)) B P' Z := by
  obtain ⟨h0, h0p, key⟩ := exists_regime hn hr
  have pos : ∀ j : ℕ, (0 : ℝ) < j + 1 := fun j => by positivity
  obtain ⟨σ, T, R, H, hr, hF⟩ := key (fun j => h0 / (j + 1)) (fun j => div_pos h0p (pos j))
    (fun j => div_le_self h0p.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
    (tendsto_const_div_atTop_nhds_zero_nat h0 |>.comp (tendsto_add_atTop_nat 1) |>.congr fun j => by simp)
  obtain ⟨Ω, _, P, w, hP, hw⟩ := NoiseExists.exists_noise 2
  obtain ⟨Ω', _, P', B, hP', hB⟩ := BrownianExists.exists_brownian
  obtain ⟨Z, hZ⟩ := exists_isSolution (γn + γr) √(2 * (γn + γr)) hB
  exact ⟨_, σ, T, R, Ω, Ω', _, _, P, P', w, B, Z, H, hr, hF, hP, hP', hw, hB, hZ⟩

end RTS.LimitInstance
