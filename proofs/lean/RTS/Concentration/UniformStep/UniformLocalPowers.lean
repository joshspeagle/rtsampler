import RTS.Concentration.UniformStep.UniformObservables
import RTS.Concentration.UniformStep.UniformQuadraticForm

/-!
# The refresh rate, and Young's inequality for powers (`lem:unif-local`, used for `thm:uniform`)
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.DstarLocal

open Sampler NoisyStep DstarNear StepMoments LyapunovStep DstarState DstarObs DstarQuad

theorem Reg.refresh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γn Γ h σ d κ ν : ℝ}
    (P : Reg E γn Γ h σ d κ ν) : ∃ g, 0 ≤ g ∧ g ≤ Γ ∧ 1 / √(1 + ν ^ 2 * d ^ 2) = 1 - g * h := by
  have h0 := P.par.h0
  have r := P.rho.2
  have H := P.href
  refine ⟨(1 - 1 / √(1 + ν ^ 2 * d ^ 2)) / h, div_nonneg (by linarith) h0.le, ?_, by field_simp; ring⟩
  rw [div_le_iff₀ h0]; linarith

theorem young {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) (k : ℕ) :
    a ^ k * b ≤ δ * a ^ (k + 1) + b ^ (k + 1) / δ ^ k := by
  have h1 : 0 ≤ δ * a ^ (k + 1) := by positivity
  have h2 : 0 ≤ b ^ (k + 1) / δ ^ k := by positivity
  rcases le_total b (δ * a) with h | h
  · have : a ^ k * b ≤ a ^ k * (δ * a) := by gcongr
    have e : a ^ k * (δ * a) = δ * a ^ (k + 1) := by ring
    linarith
  · have h3 : a ≤ b / δ := by rw [le_div_iff₀ hδ]; linarith
    have : a ^ k * b ≤ (b / δ) ^ k * b := by gcongr
    have e : (b / δ) ^ k * b = b ^ (k + 1) / δ ^ k := by rw [div_pow, pow_succ]; ring
    linarith

end RTS.DstarLocal
