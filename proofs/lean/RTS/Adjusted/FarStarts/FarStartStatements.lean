import RTS.Adjusted.FarStarts.FarAdjustedChain

/-!
# Starts far from the mode, fixed lists of steps (paper: `prop:f-far`)

`far_end`: a trajectory with a first KDK step ends near `x + K h s(x)/‖s(x)‖`, in probability as `‖x‖ → ∞`. `grad` collects the
acceptance rates for potentials with a Lipschitz gradient. `gauss_grow`: the score of the standard normal target grows without bound.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FarMain

open Sampler FarStep FarWord FarRun FarRate FarChain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {s : E → E} {M h τ : ℝ}

/-- **The end of a trajectory with a first KDK step** is close to the point at distance `K h` along the score. -/
theorem far_end (hF : Far L s M h τ) (hs : Tendsto (fun x => ‖s x‖) (cocompact E) atTop) (hD : 2 ≤ Module.finrank ℝ E)
    (l : List Bool) {ε : ℝ} (ε0 : 0 < ε) : Tendsto (fun x => unif E {u : Dir E |
      ε < ‖(Sampler.run (fd s) (wd h (false :: l)) (x, u)).1 - x - ((l.length + 1) * h) • sh s x‖}) (cocompact E) (𝓝 0) := by
  haveI := nontriv hD
  refine ENNReal.tendsto_nhds_zero.mpr fun δ δ0 => ?_
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ δ := by
    rcases eq_or_ne δ ⊤ with rfl | he
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨δ.toReal, ENNReal.toReal_pos δ0.ne' he, by rw [ENNReal.ofReal_toReal he]⟩
  obtain ⟨η, η0, hη⟩ := caps hD r0
  have ev := (word_pos hF (cod_pos hD) l η0).eventually (Metric.closedBall_mem_nhds 0 ε0)
  obtain ⟨R, hR⟩ := unpack ev
  filter_upwards [hs.eventually_ge_atTop (max R 1)] with x hx
  have p : 0 < ‖s x‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hx)
  refine ((measure_mono fun u hu => ?_).trans (hη _ (sh_norm p))).trans hr
  by_contra hc
  have a := (abs_le.mp (off_cap p hc)).1
  have := hR (x, u) ((le_max_left _ _).trans hx) (show (-1 + η) * ‖s x‖ ≤ ⟪(u : E), s x⟫ by linarith)
  rw [dist_zero_right] at this
  exact absurd (show ε < _ from hu) (not_lt.mpr this)

section grad

variable (gr : ∀ x, HasFDerivAt L (-(innerSL ℝ (s x))) x) (hl : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) (M0 : 0 ≤ M) (h0 : 0 < h)
  (hs : Tendsto (fun x => ‖s x‖) (cocompact E) atTop) (hD : 2 ≤ Module.finrank ℝ E) (l : List Bool)
include gr hl M0 h0 hs hD

/-- **Fixed lists of steps**, for every potential with an `M`-Lipschitz gradient that grows without bound. The sharper lower
bound of `prop:f-far` is `FarMix.limits_grad`. -/
theorem grad : Tendsto (rate L s h (true :: l)) (cocompact E) (𝓝 0) ∧
    (∀ c < exp (-((l.length + 1) * (M * h ^ 2 / 4))), ∀ᶠ x in cocompact E, ENNReal.ofReal c ≤ rate L s h (false :: l) x) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun x => unif E {u : Dir E |
      ε < ‖(Sampler.run (fd s) (wd h (false :: l)) (x, u)).1 - x - ((l.length + 1) * h) • sh s x‖}) (cocompact E) (𝓝 0) :=
  have hF := Far.of_grad gr hl M0 h0
  ⟨far_dkd hF hs hD l, fun _ hc => far_kdk hF hs hD l hc, fun _ ε0 => far_end hF hs hD l ε0⟩

end grad

/-! ### The standard normal target -/

/-- The score of the standard normal target grows without bound. -/
theorem gauss_grow : Tendsto (fun x : E => ‖-x‖) (cocompact E) atTop := by
  simpa only [norm_neg] using tendsto_norm_cocompact_atTop (E := E)

end RTS.FarMain
