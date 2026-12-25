import RTS.Adjusted.FarStarts.FarListRuns
import RTS.Dynamics.GaussianPlane.RefreshedCosineLaw
import RTS.Concentration.UTurn.SquaredCoordinateFlow
import RTS.Adjusted.RadialLimit.AdjustedLimitChain

/-!
# Acceptance rates far from the mode (paper: `prop:far-start`)

`rate l x` is the probability that the trajectory with the steps `l`, a fresh uniform direction and the start `x` is accepted.
`far_dkd`: if the first step is DKD, it tends to zero as `‖x‖ → ∞`. `far_kdk`: if the first step is KDK, every number below
`e^{-Kτ}` is a lower bound for it at large `‖x‖`. `not_geometric`: the adjusted chain with a first DKD step is not geometrically
ergodic.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FarRate

open Sampler FarStep FarWord FarRun

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem nontriv (hD : 2 ≤ Module.finrank ℝ E) : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)

theorem cod_pos (hD : 2 ≤ Module.finrank ℝ E) : 0 < (cod E : ℝ) := by
  have : 0 < cod E := by unfold cod; omega
  exact_mod_cast this

/-- Directions that are nearly parallel to a unit vector are rare, uniformly over the unit vectors. -/
theorem caps (hD : 2 ≤ Module.finrank ℝ E) {ε : ℝ} (ε0 : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ e : E, ‖e‖ = 1 →
    unif E {u : Dir E | 1 - η < |⟪(u : E), e⟫|} ≤ ENNReal.ofReal ε := by
  haveI := nontriv hD
  obtain ⟨e₀⟩ := SphereMoments.dir_nonempty (E := E)
  have mc : ∀ (η : ℝ) (e : E), MeasurableSet {u : Dir E | 1 - η < |⟪(u : E), e⟫|} := fun η e =>
    measurableSet_lt measurable_const (by fun_prop)
  let T : ℕ → Set (Dir E) := fun m => {u : Dir E | 1 - 1 / ((m : ℝ) + 1) < |⟪(u : E), (e₀ : E)⟫|}
  have anti : Antitone T := fun m k hmk u hu => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact lt_of_le_of_lt (sub_le_sub_left this 1) (show 1 - 1 / ((k : ℝ) + 1) < _ from hu)
  have lim := tendsto_measure_iInter_atTop (μ := unif E) (fun m => (mc _ _).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  have z : unif E (⋂ m, T m) = 0 := by
    refine measure_mono_null (fun u hu => ?_) (RadialLaw.ae_cosine hD (norm_dir e₀))
    intro hc
    have h1 : |⟪(u : E), (e₀ : E)⟫| < 1 := abs_lt.mpr ⟨hc.1, hc.2⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr h1)
    have := mem_iInter.mp hu m
    have h2 : 1 - 1 / ((m : ℝ) + 1) < |⟪(u : E), (e₀ : E)⟫| := this
    linarith
  rw [z] at lim
  obtain ⟨m, hm⟩ := (lim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr ε0))).exists
  refine ⟨1 / ((m : ℝ) + 1), by positivity, fun e he => le_trans (le_of_eq ?_) hm⟩
  obtain ⟨g, hg⟩ := LargeSquare.exists_rot (show ‖(e₀ : E)‖ = ‖e‖ by rw [norm_dir, he])
  have mr : Measurable (Existence.rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  conv_lhs => rw [← LargeSquare.unif_rot g, Measure.map_apply mr (mc _ e)]
  congr 1
  ext u
  have : ⟪((Existence.rotD g u : Dir E) : E), e⟫ = ⟪(u : E), (e₀ : E)⟫ := by
    rw [← hg]; exact g.inner_map_map _ _
  simp only [mem_preimage, mem_setOf_eq, this, T]

variable (L : E → ℝ) (s : E → E) (h : ℝ)

/-- The acceptance probability of a trajectory. -/
noncomputable def ac (l : List Bool) (p : Phase E) : ℝ≥0∞ := ENNReal.ofReal (min 1 (exp (-energy L (fd s) (wd h l) p)))

/-- The acceptance rate from the position `x` with a uniform direction. -/
noncomputable def rate (l : List Bool) (x : E) : ℝ≥0∞ := ∫⁻ u, ac L s h l (x, u) ∂unif E

variable {L s h} {M τ : ℝ}

theorem ac_le (l : List Bool) (p : Phase E) : ac L s h l p ≤ 1 := by
  rw [ac, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

theorem rate_le (hD : 2 ≤ Module.finrank ℝ E) (l : List Bool) (x : E) : rate L s h l x ≤ 1 := by
  haveI := nontriv hD
  calc rate L s h l x ≤ ∫⁻ _, 1 ∂unif E := lintegral_mono fun u => ac_le l _
    _ = 1 := by simp

/-- The meaning of the filters. -/
theorem unpack {p : Phase E → Prop} {T : Set (Phase E)} (hp : ∀ᶠ z in Big s ⊓ 𝓟 T, p z) :
    ∃ R : ℝ, ∀ z : Phase E, R ≤ ‖s z.1‖ → z ∈ T → p z := by
  rw [eventually_inf_principal, Big, eventually_comap] at hp
  obtain ⟨R, hR⟩ := eventually_atTop.mp hp
  exact ⟨R, fun z hz hT => hR _ hz z rfl hT⟩

/-- Outside of the cap around the axis of the score the cosine is bounded away from `±1`. -/
theorem off_cap {x : E} {η : ℝ} (hx : 0 < ‖s x‖) {u : Dir E} (hu : ¬1 - η < |⟪(u : E), sh s x⟫|) :
    |⟪(u : E), s x⟫| ≤ (1 - η) * ‖s x‖ := by
  rw [sh, inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hx), not_lt, inv_mul_le_iff₀ hx] at hu
  linarith

theorem sh_norm {x : E} (hx : 0 < ‖s x‖) : ‖sh s x‖ = 1 := by
  rw [sh, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']

/-- **A first DKD step**: the acceptance rate is small where the score is large. -/
theorem rate_dkd (hF : Far L s M h τ) (hD : 2 ≤ Module.finrank ℝ E) (l : List Bool) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ R : ℝ, ∀ x : E, R ≤ ‖s x‖ → rate L s h (true :: l) x ≤ ENNReal.ofReal ε := by
  haveI := nontriv hD
  obtain ⟨η, η0, hη⟩ := caps hD (half_pos ε0)
  obtain ⟨R, hR⟩ := unpack ((word_dkd hF (cod_pos hD) l η0).eventually_ge_atTop (-log (ε / 2)))
  refine ⟨max R 1, fun x hx => ?_⟩
  have p : 0 < ‖s x‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hx)
  have mb : MeasurableSet {u : Dir E | 1 - η < |⟪(u : E), sh s x⟫|} := measurableSet_lt measurable_const (by fun_prop)
  have pt : ∀ u : Dir E, ac L s h (true :: l) (x, u) ≤
      {u : Dir E | 1 - η < |⟪(u : E), sh s x⟫|}.indicator 1 u + ENNReal.ofReal (ε / 2) := fun u => by
    by_cases hu : 1 - η < |⟪(u : E), sh s x⟫|
    · rw [indicator_of_mem (by exact hu)]; exact (ac_le _ _).trans le_self_add
    · rw [indicator_of_notMem (by exact hu), zero_add]
      refine ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans ?_)
      have := hR (x, u) ((le_max_left _ _).trans hx) (off_cap p hu)
      calc exp (-energy L (fd s) (wd h (true :: l)) (x, u)) ≤ exp (log (ε / 2)) := exp_le_exp.mpr (by linarith)
        _ = ε / 2 := exp_log (half_pos ε0)
  calc rate L s h (true :: l) x ≤ ∫⁻ u, ({u : Dir E | 1 - η < |⟪(u : E), sh s x⟫|}.indicator 1 u + ENNReal.ofReal (ε / 2)) ∂unif E :=
      lintegral_mono pt
    _ = unif E {u : Dir E | 1 - η < |⟪(u : E), sh s x⟫|} + ENNReal.ofReal (ε / 2) := by
      rw [lintegral_add_right _ measurable_const, lintegral_indicator_one mb]; simp
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by gcongr; exact hη _ (sh_norm p)
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

theorem tau_nonneg (hF : Far L s M h τ) (hD : 2 ≤ Module.finrank ℝ E) : 0 ≤ τ := by
  haveI := nontriv hD
  obtain ⟨u⟩ := SphereMoments.dir_nonempty (E := E)
  exact (abs_nonneg _).trans (hF.trap 0 u)

/-- **A first KDK step**: the acceptance rate has a lower bound where the score is large. -/
theorem rate_kdk (hF : Far L s M h τ) (hD : 2 ≤ Module.finrank ℝ E) (l : List Bool) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ R : ℝ, ∀ x : E, R ≤ ‖s x‖ → ENNReal.ofReal (exp (-((l.length + 1) * τ)) - ε) ≤ rate L s h (false :: l) x := by
  haveI := nontriv hD
  have τ0 := tau_nonneg hF hD
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (l.length + 1) * τ := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have q1 : exp (-K) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [← hK]
  rcases le_or_gt 1 ε with h1 | h1
  · exact ⟨0, fun x _ => by rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le⟩
  obtain ⟨η, η0, hη⟩ := caps hD (half_pos ε0)
  obtain ⟨R, hR⟩ := unpack (word_kdk hF (cod_pos hD) l η0 (half_pos ε0))
  refine ⟨max R 1, fun x hx => ?_⟩
  have p : 0 < ‖s x‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hx)
  have mb : MeasurableSet {u : Dir E | 1 - η < |⟪(u : E), sh s x⟫|} := measurableSet_lt measurable_const (by fun_prop)
  have pt : ∀ u : Dir E, {u : Dir E | 1 - η < |⟪(u : E), sh s x⟫|}ᶜ.indicator (fun _ => ENNReal.ofReal (exp (-(K + ε / 2)))) u ≤
      ac L s h (false :: l) (x, u) := fun u => by
    by_cases hu : 1 - η < |⟪(u : E), sh s x⟫|
    · rw [indicator_of_notMem (by simpa using hu)]; exact zero_le
    · rw [indicator_of_mem (by simpa using hu)]
      refine ENNReal.ofReal_le_ofReal (le_min (exp_le_one_iff.mpr (by linarith)) (exp_le_exp.mpr ?_))
      have a := (abs_le.mp (off_cap p hu)).1
      have := hR (x, u) ((le_max_left _ _).trans hx) (show (-1 + η) * ‖s x‖ ≤ ⟪(u : E), s x⟫ by linarith)
      rw [← hK] at this; linarith
  have cm : 1 - ENNReal.ofReal (ε / 2) ≤ unif E {u : Dir E | 1 - η < |⟪(u : E), sh s x⟫|}ᶜ := by
    rw [prob_compl_eq_one_sub mb]; exact tsub_le_tsub_left (hη _ (sh_norm p)) _
  calc ENNReal.ofReal (exp (-K) - ε) ≤ ENNReal.ofReal (exp (-(K + ε / 2)) * (1 - ε / 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : exp (-(K + ε / 2)) = exp (-K) * exp (-(ε / 2)) := by rw [← exp_add]; congr 1; ring
        have e2 : 1 - ε / 2 ≤ exp (-(ε / 2)) := by linarith [add_one_le_exp (-(ε / 2))]
        rw [e1]
        have p1 := exp_pos (-K)
        nlinarith [mul_le_mul_of_nonneg_left e2 (mul_nonneg p1.le (by linarith : (0 : ℝ) ≤ 1 - ε / 2)), sq_nonneg ε,
          mul_nonneg p1.le (sq_nonneg ε)]
    _ = ENNReal.ofReal (exp (-(K + ε / 2))) * (1 - ENNReal.ofReal (ε / 2)) := by
        rw [ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (exp (-(K + ε / 2))) * unif E {u : Dir E | 1 - η < |⟪(u : E), sh s x⟫|}ᶜ := by gcongr
    _ = ∫⁻ u, {u : Dir E | 1 - η < |⟪(u : E), sh s x⟫|}ᶜ.indicator (fun _ => ENNReal.ofReal (exp (-(K + ε / 2)))) u ∂unif E := by
        rw [lintegral_indicator_const mb.compl]
    _ ≤ rate L s h (false :: l) x := lintegral_mono pt

/-! ### As `‖x‖ → ∞` -/

section limits
variable (hF : Far L s M h τ) (hs : Tendsto (fun x => ‖s x‖) (cocompact E) atTop) (hD : 2 ≤ Module.finrank ℝ E)
include hF hs hD

/-- **`prop:far-start`(i)**: the acceptance rate of trajectories that begin with a DKD step tends to zero. -/
theorem far_dkd (l : List Bool) : Tendsto (rate L s h (true :: l)) (cocompact E) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε ε0 => ?_
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | he
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos ε0.ne' he, by rw [ENNReal.ofReal_toReal he]⟩
  obtain ⟨R, hR⟩ := rate_dkd hF hD l r0
  filter_upwards [hs.eventually_ge_atTop R] with x hx
  exact (hR x hx).trans hr

/-- **`prop:far-start`(ii)**: the acceptance rate of trajectories that begin with a KDK step stays above every number below
`e^{-Kτ}`. -/
theorem far_kdk (l : List Bool) {c : ℝ} (hc : c < exp (-((l.length + 1) * τ))) :
    ∀ᶠ x in cocompact E, ENNReal.ofReal c ≤ rate L s h (false :: l) x := by
  obtain ⟨R, hR⟩ := rate_kdk hF hD l (sub_pos.mpr hc)
  filter_upwards [hs.eventually_ge_atTop R] with x hx
  have := hR x hx
  rwa [sub_sub_cancel] at this

/-- If the quadrature errors vanish, the acceptance rate tends to one. -/
theorem far_one (hτ : τ = 0) (l : List Bool) : Tendsto (rate L s h (false :: l)) (cocompact E) (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => .of_forall fun x => (rate_le hD _ x).trans_lt ha⟩
  have a' : a ≠ ⊤ := ne_top_of_lt ha
  have a1 : a.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal a' ENNReal.one_ne_top).mpr ha
    simpa using this
  have := far_kdk hF hs hD l (c := (a.toReal + 1) / 2) (by rw [hτ, mul_zero, neg_zero, exp_zero]; linarith)
  filter_upwards [this] with x hx
  refine lt_of_lt_of_le ?_ hx
  rw [ENNReal.lt_ofReal_iff_toReal_lt a']; linarith

/-- **Random schemes**: if the trajectories have the steps `W i` with probability `p i`, the limit of the acceptance rate is the
probability that the first step is KDK. -/
theorem far_mix (hτ : τ = 0) {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞) (hp : ∀ i, p i ≠ ⊤) (b : ι → Bool) (W : ι → List Bool) :
    Tendsto (fun x => ∑ i, p i * rate L s h (b i :: W i) x) (cocompact E) (𝓝 (∑ i, if b i then 0 else p i)) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  rcases hb : b i with _ | _
  · simpa using ENNReal.Tendsto.const_mul (far_one hF hs hD hτ (W i)) (.inr (hp i))
  · simpa using ENNReal.Tendsto.const_mul (far_dkd hF hs hD (W i)) (.inr (hp i))

/-- The lower bound for random schemes with `K` steps on general targets. -/
theorem far_mix_low {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞) (b : ι → Bool) (W : ι → List Bool) {k : ℕ}
    (hW : ∀ i, (W i).length = k) {c : ℝ} (hc : c < exp (-((k + 1) * τ))) :
    ∀ᶠ x in cocompact E, ENNReal.ofReal c * ∑ i, (if b i then 0 else p i) ≤ ∑ i, p i * rate L s h (b i :: W i) x := by
  have : ∀ i, ∀ᶠ x in cocompact E, ENNReal.ofReal c * (if b i then 0 else p i) ≤ p i * rate L s h (b i :: W i) x := fun i => by
    rcases hb : b i with _ | _
    · filter_upwards [far_kdk hF hs hD (W i) (c := c) (by rw [hW i]; exact hc)] with x hx
      simp only [Bool.false_eq_true, if_false]; rw [mul_comm]; gcongr
    · exact .of_forall fun x => by simp
  filter_upwards [eventually_all.mpr this] with x hx
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hx i

end limits

end RTS.FarRate
