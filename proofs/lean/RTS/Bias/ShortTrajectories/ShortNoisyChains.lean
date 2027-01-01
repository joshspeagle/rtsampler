import RTS.Bias.ShortTrajectories.ShortNoisyTrajectories
import RTS.Bias.ShortTrajectories.ShortNoisyDoeblin
import RTS.Bias.ShortTrajectories.ShortErgodicity
import RTS.Bias.NoisyChain.TemperingEveryRecord

/-!
# Noise vectors and noise levels of a trajectory (used for `res:tempering`(i), `res:state-noise`, `thm:gauss`, `prop:detemper`)

* `good_noise`: the mean size of the noise vectors of a trajectory is bounded with probability at least one half, uniformly in the number of steps.
* `lev_const`, `lev_mul`: bounded constants, and bounded multiples of a bounded Lipschitz noise level, are bounded Lipschitz noise levels.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapNoise

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity ShadowGauss BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift BiasRadial
  BiasGauss BiasNoise BiasOne BiasExp GaussianStart GapNoisePath GapNoiseDoeblin GapErg

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

local notation "nn" => (cod E : ℝ)

variable (E) in
/-- The mean size of the noise vectors is bounded with probability at least one half. -/
theorem good_noise : ∃ N : ℝ, 0 ≤ N ∧ ∀ K : ℕ, 0 < K → ∃ Gd : Set (Fin K → E), MeasurableSet Gd ∧ ENNReal.ofReal (1 / 2) ≤ noise E K Gd ∧
    ∀ ω ∈ Gd, ∑ k, ‖ω k‖ ≤ N * K := by
  obtain ⟨Q, Q0, H⟩ := noise_small (E := E) (u := 0) (v := 1) one_pos (show (0:ℝ) < 1 / 2 by norm_num)
  refine ⟨(1 + Q) / 2, by positivity, fun K hK => ?_⟩
  have K0 : (0:ℝ) < K := by exact_mod_cast hK
  have mB : MeasurableSet {ω : Fin K → E | Q < 1 / K * ∑ k, (0 + 1 * ‖ω k‖) ^ 2} := measurableSet_lt measurable_const (by fun_prop)
  refine ⟨{ω : Fin K → E | Q < 1 / K * ∑ k, (0 + 1 * ‖ω k‖) ^ 2}ᶜ, mB.compl, ?_, fun ω hω => ?_⟩
  · rw [prob_compl_eq_one_sub mB]
    refine le_trans (le_of_eq ?_) (tsub_le_tsub_left (H K hK) 1)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  · have h1 : 1 / K * ∑ k, (0 + 1 * ‖ω k‖) ^ 2 ≤ Q := not_lt.mp hω
    simp only [zero_add, one_mul] at h1
    rw [one_div, inv_mul_le_iff₀ K0] at h1
    have h2 : ∑ k, ‖ω k‖ ≤ ∑ k : Fin K, (1 + ‖ω k‖ ^ 2) / 2 := Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (‖ω k‖ - 1)]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    linarith

/-! ### Noise levels -/

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem lev_const {Sg σ : ℝ} (hσ : |σ| ≤ Sg) : Lev (fun _ : E => σ) Sg 0 := ⟨measurable_const, fun _ => hσ, fun _ _ => by simp⟩

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem lev_mul {g : E → ℝ} {sb Ls Sg σ : ℝ} (hg : Lev g sb Ls) (hσ : |σ| ≤ Sg) : Lev (fun x => σ * g x) (Sg * sb) (Sg * Ls) := by
  have Sg0 : 0 ≤ Sg := (abs_nonneg _).trans hσ
  refine ⟨hg.meas.const_mul σ, fun x => ?_, fun x y => ?_⟩
  · rw [abs_mul]; exact mul_le_mul hσ (hg.bd x) (abs_nonneg _) Sg0
  · rw [← mul_sub, abs_mul, mul_assoc]; exact mul_le_mul hσ (hg.lip x y) (abs_nonneg _) Sg0

end RTS.GapNoise
