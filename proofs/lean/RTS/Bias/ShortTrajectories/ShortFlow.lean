import RTS.Bias.ShortTrajectories.ShortNoisyTrajectories
import RTS.Bias.ShortTrajectories.ShortTrajectoryBounds

/-!
# The flow inherits the properties of the short discrete trajectories (paper: `prop:short`)

The three bounds `GapSteer.Short` for the discrete trajectories hold with constants that do not depend on the number of steps (`GapNoisePath.noisy_short`).
They pass to the limit, so the flow satisfies them for all short lengths with the same constants up to a factor in the size of the caps (`flow_short`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapFlow

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasPath BiasDrift BiasErgodic BiasRadial BiasGauss GapSteer GapNoisePath
  GapInward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The clean discrete trajectories have the properties `Short` with constants that do not depend on the number of steps, and with the gain `μ S` in the length. -/
theorem word_short (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Pos l) (hd : dsum l = 1) {κ : ℝ} (κ0 : 0 < κ) :
    ∃ S₀ μ δ : ℝ, 0 < S₀ ∧ S₀ ≤ 1 ∧ 0 < μ ∧ 0 < δ ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ K : ℕ, 0 < K → ∀ r : ℝ, Short (fun x u => cF L l S K (x, u)) S κ r (μ * S) δ := by
  obtain ⟨S₀, μ, δ, a1, a2, a3, a4, H⟩ := noisy_short h hD hl hd (sb := 0) (Ls := 0) (N := 0) le_rfl le_rfl le_rfl κ0
  refine ⟨S₀, μ, δ, a1, a2, a3, a4, fun S S0 S1 K hK r => ?_⟩
  have s := H S S0 S1 K hK (fun _ => 0) lev_zero 1 (by norm_num) (by norm_num) (fun _ => 0) (by simp) r
  have e : (fun (x : E) (u : Dir E) => nF (scr L) (fun _ => 0) 1 l S K (x, (u, fun _ => 0))) = fun x u => cF L l S K (x, u) := by
    funext x u; exact nF_clean L l S K x (u, fun _ => 0)
  rwa [e] at s

/-- **The flow has the properties `Short` for all short lengths**, with the gain `μ S` in the length and with `μ` and the size of the caps independent of the length. -/
theorem flow_short (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (κ0 : 0 < κ) :
    ∃ S₀ μ δ : ℝ, 0 < S₀ ∧ S₀ ≤ 1 ∧ 0 < μ ∧ 0 < δ ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ r : ℝ, Short (fun x u => (fl L S (x, u)).1) S κ r (μ * S) δ := by
  obtain ⟨S₀, μ, δ, a1, a2, a3, a4, H⟩ := word_short h hD (l := DKD 1) pos_DKD DKD_sums.1 κ0
  refine ⟨S₀, μ, δ / 2, a1, a2, a3, by positivity, fun S S0 S1 r => ?_⟩
  have lim : ∀ (x : E) (u : Dir E), Tendsto (fun K : ℕ => cF L (DKD 1) S (K + 1) (x, u)) atTop (𝓝 (fl L S (x, u)).1) := fun x u => by
    rw [Metric.tendsto_atTop]
    intro ϵ ϵ0
    obtain ⟨K₀, -, hK⟩ := unif_close h hD DKD_sums.1 DKD_sums.2 S0 (S1.trans a2) (norm_nonneg x) (half_pos ϵ0)
    refine ⟨K₀, fun K hk => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hK (K + 1) (by omega) x u le_rfl) (by linarith)
  have T : ∀ K : ℕ, Short (fun x u => cF L (DKD 1) S (K + 1) (x, u)) S κ r (μ * S) δ := fun K => H S S0 S1 (K + 1) (Nat.succ_pos K) r
  refine ⟨(meas_fend h S), fun x u hx => ?_, fun x x' u u' hx hx' => ?_, fun x hx => ?_⟩
  · exact le_of_tendsto (((lim x u).sub_const x).sub_const (S • (u : E))).norm (.of_forall fun K => (T K).pos x u hx)
  · exact le_of_tendsto ((((lim x u).sub (lim x' u')).sub_const (x - x')).sub_const (S • ((u : E) - u'))).norm (.of_forall fun K => (T K).dif x x' u u' hx hx')
  · choose v hv using fun K => (T K).inw x hx
    obtain ⟨u₀, -, φ, hφ, lu⟩ := (isCompact_univ (X := Dir E)).tendsto_subseq (x := v) (fun n => mem_univ (v n))
    refine ⟨u₀, fun u hu => ?_⟩
    have ev : ∀ᶠ n in atTop, ‖(u : E) - v (φ n)‖ ≤ δ := by
      filter_upwards [(Metric.tendsto_nhds.mp lu) (δ / 2) (by positivity)] with n hn
      have : ‖(v (φ n) : E) - u₀‖ < δ / 2 := by simpa only [Function.comp_apply, Subtype.dist_eq, dist_eq_norm] using hn
      calc ‖(u : E) - v (φ n)‖ = ‖((u : E) - u₀) - ((v (φ n) : E) - u₀)‖ := by congr 1; abel
        _ ≤ ‖(u : E) - u₀‖ + ‖(v (φ n) : E) - u₀‖ := norm_sub_le _ _
        _ ≤ δ := by linarith
    exact le_of_tendsto (((lim x u).comp hφ.tendsto_atTop).norm) (ev.mono fun n hn => hv (φ n) u hn)

end RTS.GapFlow
