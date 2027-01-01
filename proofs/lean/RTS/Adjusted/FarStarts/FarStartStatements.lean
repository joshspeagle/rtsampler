import RTS.Adjusted.FarStarts.FarAdjustedChain

/-!
# Starts far from the mode, main statements (paper: `prop:f-far`)

`far_end`: a trajectory with a first KDK step ends near `x + K h s(x)/‖s(x)‖`, in probability as `‖x‖ → ∞`. `not_geometric_target`:
the adjusted chain with a first DKD step is not geometrically ergodic for the target `e^{-L}`. `grad` collects the acceptance
rates for potentials with a Lipschitz gradient, and `gauss` everything for the standard normal target.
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

/-- **No geometric rate for the target `e^{-L}`** if the trajectories begin with a DKD step. -/
theorem not_geometric_target (ms : Measurable s) (mL : Measurable L) (hF : Far L s M h τ)
    (hs : Tendsto (fun x => ‖s x‖) (cocompact E) atTop) (hD : 2 ≤ Module.finrank ℝ E) (l : List Bool) :
    ¬∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ C : E → ℝ, ∀ᵐ x ∂(volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x)),
      ∀ (n : ℕ) (A : Set E), MeasurableSet A → |((posK ms mL h (true :: l) ^ n) x).real A -
        ((volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x))).real A| ≤ C x * ρ ^ n := by
  haveI := nontriv hD
  have md : Measurable fun x => ENNReal.ofReal (exp (-L x)) := by fun_prop
  refine not_geometric ms mL hF hs hD l (withDensity_absolutelyContinuous' md.aemeasurable (.of_forall fun x => ?_)) fun x => ?_
  · exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  · exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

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

/-- No geometric rate for these targets. -/
theorem grad_rate (ms : Measurable s) (mL : Measurable L) :
    ¬∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ C : E → ℝ, ∀ᵐ x ∂(volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x)),
      ∀ (n : ℕ) (A : Set E), MeasurableSet A → |((posK ms mL h (true :: l) ^ n) x).real A -
        ((volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x))).real A| ≤ C x * ρ ^ n :=
  not_geometric_target ms mL (Far.of_grad gr hl M0 h0) hs hD l

end grad

/-! ### The standard normal target -/

/-- The score of the standard normal target grows without bound. -/
theorem gauss_grow : Tendsto (fun x : E => ‖-x‖) (cocompact E) atTop := by
  simpa only [norm_neg] using tendsto_norm_cocompact_atTop (E := E)

/-- **The standard normal target**: from far away trajectories with a first DKD step are rejected, and those with a first KDK step
are accepted. -/
theorem gauss (hD : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (l : List Bool) :
    Tendsto (rate (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) h (true :: l)) (cocompact E) (𝓝 0) ∧
      Tendsto (rate (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) h (false :: l)) (cocompact E) (𝓝 1) :=
  ⟨far_dkd (Far.gauss h0) gauss_grow hD l, far_one (Far.gauss h0) gauss_grow hD rfl l⟩

/-- For random choices of the steps the limit is the probability that the first step is KDK. -/
theorem gauss_mix (hD : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞) (hp : ∀ i, p i ≠ ⊤)
    (b : ι → Bool) (W : ι → List Bool) :
    Tendsto (fun x : E => ∑ i, p i * rate (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) h (b i :: W i) x) (cocompact E)
      (𝓝 (∑ i, if b i then 0 else p i)) := far_mix (Far.gauss h0) gauss_grow hD rfl p hp b W

/-- RDKD, where every step is DKD or KDK with probability `1/2`: the acceptance rate tends to `1/2`. -/
theorem gauss_rdkd (hD : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (k : ℕ) :
    Tendsto (fun x : E => ∑ w : Bool × (Fin k → Bool), (2⁻¹ : ℝ≥0∞) ^ (k + 1) *
      rate (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) h (w.1 :: List.ofFn w.2) x) (cocompact E) (𝓝 2⁻¹) := by
  have := gauss_mix (E := E) hD h0 (fun _ : Bool × (Fin k → Bool) => (2⁻¹ : ℝ≥0∞) ^ (k + 1))
    (fun _ => ENNReal.pow_ne_top (by simp)) Prod.fst fun w => List.ofFn w.2
  convert this using 2
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Finset.sum_const_zero, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [pow_succ, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

/-- The adjusted DKD chain on the standard normal target is not geometrically ergodic. -/
theorem gauss_rate (hD : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (l : List Bool) :
    ¬∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ C : E → ℝ, ∀ᵐ x ∂stdGaussian E, ∀ (n : ℕ) (A : Set E), MeasurableSet A →
      |((posK (s := fun x : E => -x) (L := fun x : E => ‖x‖ ^ 2 / 2) measurable_neg (by fun_prop) h (true :: l) ^ n) x).real A -
        (stdGaussian E).real A| ≤ C x * ρ ^ n := by
  haveI := nontriv hD
  refine not_geometric measurable_neg (by fun_prop) (Far.gauss h0) gauss_grow hD l ?_ fun x => ?_
  · rw [← GaussianStart.withDensity_L0 (E := E)]
    refine withDensity_absolutelyContinuous' (by have := GaussianStart.measurable_L0 (E := E); fun_prop) (.of_forall fun x => ?_)
    exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  · have := Existence.gauss_point x
    rw [ae_iff] at this
    simpa using this

end RTS.FarMain
