import RTS.Concentration.UTurn.UTurnFirstZeros
import RTS.Concentration.UTurn.SquaredCoordinateFlow
import RTS.Dynamics.GaussianEnergy.MartsEnergyError

/-!
# The limits of the flow in high dimension (paper: `prop:uturn-shift`)

The mean square distance of `(x_t, √D u_t)` to the rotated start is bounded in the dimension. The two means
converge to `cos ϑ` and `sin ϑ`, and the correlation of a squared coordinate converges to `cos² ϑ`.
-/

open MeasureTheory Measure Real Set Metric ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeShift

open Sampler FlowMap FlowVarW GaussianStart LargeFlow LargeTurn LargeUturn LargeSquare MartsLimit

/-- The pair `(x_t, √D u_t)` stays within a bounded mean square distance of the rotation of its start. -/
theorem pair_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hD : 2 ≤ Module.finrank ℝ E) {Θ : ℝ} (hΘ : 0 ≤ Θ) {ϑ : ℝ}
    (hϑ : ϑ ∈ Icc 0 Θ) :
    ∫⁻ z, ENNReal.ofReal (‖(flow (G E) (√(dm E) * ϑ) z).1 - (cos ϑ • z.1 + sin ϑ • √(dm E) • (z.2 : E))‖ ^ 2 +
      ‖√(dm E) • ((flow (G E) (√(dm E) * ϑ) z).2 : E) - (cos ϑ • √(dm E) • (z.2 : E) - sin ϑ • z.1)‖ ^ 2)
        ∂rho (L0 : E → ℝ) ≤ ENNReal.ofReal (3 * CC Θ) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨is, ms⟩ := mean_st (E := E)
  have ib : Integrable (fun z : Phase E => CC Θ * (1 + st z)) (rho L0) :=
    ((integrable_const 1).add is).const_mul _
  have eb : ∫ z, CC Θ * (1 + st z) ∂rho (L0 : E → ℝ) = 3 * CC Θ := by
    have s1 := integral_add (integrable_const (μ := rho (L0 : E → ℝ)) (1 : ℝ)) is
    rw [integral_const_mul, s1, integral_const, probReal_univ, ms]
    simp; ring
  rw [← eb, ofReal_integral_eq_lintegral_ofReal ib (.of_forall fun z =>
    mul_nonneg (CC_pos hΘ).le (by linarith [st_nonneg z]))]
  refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
  have := (scaled hD z).near (two_le_dm hD) hΘ hϑ
  rwa [st_eq, dev, (start_eq z).1, (start_eq z).2] at this

theorem dm_Sp (n : ℕ) : dm (Sp n) = (n : ℝ) + 1 := by simp [dm]

theorem rate_zero (C : ℝ) : Tendsto (fun n : ℕ => C / √(dm (Sp n))) atTop (𝓝 0) := by
  simp only [dm_Sp]
  refine Tendsto.div_atTop tendsto_const_nhds (tendsto_sqrt_atTop.comp ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- `prop:uturn-shift`: the limits at a fixed orbital angle. -/
theorem uturn_shift {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    Tendsto (fun n => meanVel (Sp n) ϑ) atTop (𝓝 (cos ϑ)) ∧
    Tendsto (fun n => meanDisp (Sp n) ϑ) atTop (𝓝 (sin ϑ)) ∧
    ∀ e : ∀ n, Sp n, (∀ n, ‖e n‖ = 1) → Tendsto (fun n => corrSq (e n) ϑ) atTop (𝓝 (cos ϑ ^ 2)) := by
  have h2 : ∀ᶠ n : ℕ in atTop, 2 ≤ Module.finrank ℝ (Sp n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp; omega
  have mem : ϑ ∈ Icc 0 ϑ := ⟨hϑ, le_rfl⟩
  refine ⟨?_, ?_, fun e he => ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_
      (rate_zero (3 * LargeUturn.KK ϑ)))
    filter_upwards [h2] with n hn using vel_rate hn hϑ mem
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_
      (rate_zero (ϑ * (3 * LargeUturn.KK ϑ))))
    filter_upwards [h2] with n hn
    exact (disp_rate hn hϑ mem).trans_eq (by ring)
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_
      (rate_zero ((3 * CC ϑ + 8 * C6 + 12) / 4)))
    filter_upwards [h2] with n hn
    exact (corr_rate hn (he n) hϑ mem).trans_eq (by rw [div_div])

/-- `prop:uturn-shift`: at the half turn the squared coordinate returns to its start. -/
theorem half_turn (e : ∀ n, Sp n) (he : ∀ n, ‖e n‖ = 1) :
    Tendsto (fun n => corrSq (e n) π) atTop (𝓝 1) := by
  have := (uturn_shift pi_pos.le).2.2 e he
  simpa using this

end RTS.LargeShift
