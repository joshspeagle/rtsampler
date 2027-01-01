import RTS.Adjusted.FarStarts.FarListRuns
import RTS.Dynamics.GaussianPlane.RefreshedCosineLaw
import RTS.Concentration.UTurn.SquaredCoordinateFlow
import RTS.Adjusted.RadialLimit.AdjustedLimitChain

/-!
# Acceptance rates far from the mode (paper: `prop:f-far`)

`rate l x` is the probability that the trajectory with the steps `l`, a fresh uniform direction and the start `x` is accepted.
`far_dkd`: if the first step is DKD, it tends to zero as `‖x‖ → ∞`.

`share e κ` is the mean of `min {1, e^{-κ} (2/(1+α))^{D-1}}`, where `α` is the cosine between a uniform direction and the unit
vector `e`. `rate_kdk`: if the first step is KDK and there are `K` steps, the acceptance rate is at least `share e (Kτ) - ε`
where the score is large. `share_ge`: `share e κ` is at least `1 - (4κ/(D-1))^{(D-1)/2}`. `far_kdk`: every number below
`e^{-Kτ}` is a lower bound for the acceptance rate at large `‖x‖`.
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

/-! ### The mean over the first direction -/

/-- The mean of `min {1, e^{-κ} (2/(1+α))^{D-1}}`, where `α` is the component along `e` of a uniform direction. -/
noncomputable def share (e : E) (κ : ℝ) : ℝ≥0∞ :=
  ∫⁻ u : Dir E, ENNReal.ofReal (min 1 (exp (-κ) * (2 / (1 + ⟪(u : E), e⟫)) ^ cod E)) ∂unif E

section share

variable (hD : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1)
include hD he

/-- The mean is the same for all unit vectors. -/
theorem share_rot {e' : E} (he' : ‖e'‖ = 1) (κ : ℝ) : share e κ = share e' κ := by
  have := nontriv hD
  obtain ⟨g, rfl⟩ := LargeSquare.exists_rot (he.trans he'.symm)
  have mr : Measurable (Existence.rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtypeVal).measurable.subtype_mk
  conv_rhs => rw [share, ← LargeSquare.unif_rot g, lintegral_map (by fun_prop) mr]
  refine lintegral_congr fun u => ?_
  rw [show ⟪((Existence.rotD g u : Dir E) : E), g e⟫ = ⟪(u : E), e⟫ from g.inner_map_map _ _]

/-- The mean is at least `e^{-κ}`, because `2/(1+α) ≥ 1`. -/
theorem exp_le_share {κ : ℝ} (κ0 : 0 ≤ κ) : ENNReal.ofReal (exp (-κ)) ≤ share e κ := by
  have := nontriv hD
  calc _ = ∫⁻ _ : Dir E, ENNReal.ofReal (exp (-κ)) ∂unif E := by simp
    _ ≤ _ := lintegral_mono_ae ((RadialLaw.ae_cosine hD he).mono fun u hu => ENNReal.ofReal_le_ofReal
      (le_min (exp_le_one_iff.mpr (by linarith)) (le_mul_of_one_le_right (exp_pos _).le
        (one_le_pow₀ ((one_le_div (by linarith [hu.1])).mpr (by linarith [hu.2]))))))

/-- **The mean is close to one in high dimension**: it is at least `1 - (4 κ/(D-1))^{(D-1)/2}`. -/
theorem share_ge {κ : ℝ} (κ0 : 0 ≤ κ) : 1 - ENNReal.ofReal (√(4 * κ / cod E) ^ cod E) ≤ share e κ := by
  have := nontriv hD
  have n0 := cod_pos hD
  obtain ⟨c, hc⟩ : ∃ c, c = κ / cod E := ⟨_, rfl⟩
  have c0 : 0 ≤ c := hc ▸ by positivity
  rw [show 4 * κ / cod E = 4 * c by rw [hc]; ring]
  rcases le_or_gt (1 / 2) c with c1 | c1
  · have : 1 ≤ √(4 * c) ^ cod E := one_le_pow₀ (one_le_sqrt.mpr (by linarith))
    rw [tsub_eq_zero_of_le (ENNReal.one_le_ofReal.mpr this)]; exact zero_le
  have one : ∀ u : Dir E, ⟪(u : E), e⟫ ∈ Ioo (-1 : ℝ) 1 → ⟪(u : E), e⟫ ≤ 1 - 2 * c →
      1 ≤ ENNReal.ofReal (min 1 (exp (-κ) * (2 / (1 + ⟪(u : E), e⟫)) ^ cod E)) := fun u hu hk => by
    refine ENNReal.one_le_ofReal.mpr (le_min le_rfl ?_)
    have : exp (-κ) = exp (-c) ^ cod E := by rw [← exp_natCast_mul, hc]; congr 1; field_simp
    rw [this, ← mul_pow, ← mul_div_assoc]
    refine one_le_pow₀ ((one_le_div (by linarith [hu.1])).mpr ?_)
    linarith [add_one_le_exp (-c)]
  rcases c0.eq_or_lt with c2 | c2
  · calc _ ≤ (1 : ℝ≥0∞) := tsub_le_self
      _ = ∫⁻ _ : Dir E, 1 ∂unif E := by simp
      _ ≤ _ := lintegral_mono_ae ((RadialLaw.ae_cosine hD he).mono fun u hu => one u hu (by linarith [hu.2]))
  obtain ⟨k, hk⟩ : ∃ k, k = 1 - 2 * c := ⟨_, rfl⟩
  have kI : k ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have r0 : 0 < 1 - k ^ 2 := by nlinarith [kI.1, kI.2]
  have s0 := sqrt_pos.mpr r0
  have jac := lintegral_KK (E := E) (-artanh k • e) (f := fun _ => 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ] at jac
  have mZ : Measurable fun u : Dir E => ZK (-artanh k • e) u := by
    simp only [RadialLaw.ZK_axis he]; fun_prop
  have pt : ∀ᵐ u : Dir E ∂unif E, 1 ≤ ENNReal.ofReal (min 1 (exp (-κ) * (2 / (1 + ⟪(u : E), e⟫)) ^ cod E)) +
      ENNReal.ofReal (√(4 * c) ^ cod E) * ENNReal.ofReal (exp (-(cod E * log (ZK (-artanh k • e) u)))) := by
    filter_upwards [RadialLaw.ae_cosine hD he] with u hu
    rcases le_or_gt ⟪(u : E), e⟫ k with h1 | h1
    · exact (one u hu (hk ▸ h1)).trans le_self_add
    refine le_add_left ?_
    have zp := ZK_pos (-artanh k • e) u
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal, exp_neg, ← log_pow, exp_log (pow_pos zp _), ← inv_pow,
      ← mul_pow, ← div_eq_mul_inv]
    refine one_le_pow₀ ((one_le_div zp).mpr ?_)
    rw [RadialLaw.ZK_axis he, cosh_neg, sinh_neg, cosh_artanh kI, sinh_artanh kI]
    refine le_trans ?_ (sqrt_le_sqrt (show 1 - k ^ 2 ≤ 4 * c by nlinarith))
    have : 1 / √(1 - k ^ 2) + ⟪(u : E), e⟫ * -(k / √(1 - k ^ 2)) = (1 - ⟪(u : E), e⟫ * k) / √(1 - k ^ 2) := by ring
    rw [this, div_le_iff₀ s0, mul_self_sqrt r0.le]
    nlinarith
  refine tsub_le_iff_right.mpr ?_
  calc (1 : ℝ≥0∞) = ∫⁻ _ : Dir E, 1 ∂unif E := by simp
    _ ≤ _ := lintegral_mono_ae pt
    _ = _ := by rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), jac, mul_one]; rfl

end share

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

/-- **A first KDK step**: where the score is large, the acceptance rate is at least `share e (K τ) - ε`. -/
theorem rate_kdk (hF : Far L s M h τ) (hD : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) (l : List Bool) {ε : ℝ}
    (ε0 : 0 < ε) : ∃ R : ℝ, ∀ x : E, R ≤ ‖s x‖ →
      share e ((l.length + 1) * τ) ≤ rate L s h (false :: l) x + ENNReal.ofReal ε := by
  have := nontriv hD
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (l.length + 1) * τ := ⟨_, rfl⟩
  have ε2 := half_pos ε0
  obtain ⟨η, η0, hη⟩ := caps hD ε2
  obtain ⟨R, hR⟩ := unpack (word_kdk hF (cod_pos hD) l η0 ε2)
  refine ⟨max R 1, fun x hx => ?_⟩
  have p : 0 < ‖s x‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hx)
  have mb : MeasurableSet {u : Dir E | 1 - η < |⟪(u : E), sh s x⟫|} := measurableSet_lt measurable_const (by fun_prop)
  have pt : ∀ u : Dir E, ENNReal.ofReal (min 1 (exp (-κ) * (2 / (1 + ⟪(u : E), sh s x⟫)) ^ cod E)) ≤
      ac L s h (false :: l) (x, u) + ({u : Dir E | 1 - η < |⟪(u : E), sh s x⟫|}.indicator 1 u + ENNReal.ofReal (ε / 2)) := by
    intro u
    by_cases hu : 1 - η < |⟪(u : E), sh s x⟫|
    · rw [indicator_of_mem (by exact hu)]
      exact (ENNReal.ofReal_le_one.mpr (min_le_left _ _)).trans (le_self_add.trans le_add_self)
    rw [indicator_of_notMem (by exact hu), zero_add, ac, ← ENNReal.ofReal_add (by positivity) ε2.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have b := hR (x, u) ((le_max_left _ _).trans hx) (show (-1 + η) * ‖s x‖ ≤ ⟪(u : E), s x⟫ by
      linarith [(abs_le.mp (off_cap p hu)).1])
    have q0 : 0 < (1 + ⟪(u : E), sh s x⟫) / 2 := by linarith [(abs_le.mp (not_lt.mp hu)).1]
    obtain ⟨y, hy⟩ : ∃ y, y = exp (-κ) * (2 / (1 + ⟪(u : E), sh s x⟫)) ^ cod E := ⟨_, rfl⟩
    have b2 : y * exp (-(ε / 2)) ≤ exp (-energy L (fd s) (wd h (false :: l)) (x, u)) := by
      refine le_trans (le_of_eq ?_) (exp_le_exp.mpr (neg_le_neg b))
      rw [hy, ← hκ, neg_add, neg_add, exp_add, exp_add, exp_neg (cod E * _), ← log_pow, exp_log (pow_pos q0 _),
        ← inv_pow, inv_div]
    have y0 : 0 ≤ y := by
      have : 0 < 1 + ⟪(u : E), sh s x⟫ := by linarith
      rw [hy]; positivity
    have m0 : 0 ≤ min 1 y := le_min zero_le_one y0
    have b3 : min 1 y - ε / 2 ≤ min 1 y * exp (-(ε / 2)) := by nlinarith [add_one_le_exp (-(ε / 2)), min_le_left 1 y]
    rw [← hy, ← _root_.sub_le_iff_le_add]
    exact le_min (by linarith [min_le_left 1 y]) (b3.trans (le_trans (by gcongr; exact min_le_right _ _) b2))
  rw [← hκ, share_rot hD he (sh_norm p)]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_right _ ((measurable_one.indicator mb).add_const _), lintegral_add_right _ measurable_const,
    lintegral_indicator_one mb, lintegral_const, measure_univ, mul_one]
  refine add_le_add le_rfl ((add_le_add_left (hη _ (sh_norm p)) _).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add ε2.le ε2.le, add_halves]

/-! ### As `‖x‖ → ∞` -/

section limits
variable (hF : Far L s M h τ) (hs : Tendsto (fun x => ‖s x‖) (cocompact E) atTop) (hD : 2 ≤ Module.finrank ℝ E)
include hF hs hD

/-- **`prop:f-far`, a first DKD step**: the acceptance rate of trajectories that begin with a DKD step tends to zero. -/
theorem far_dkd (l : List Bool) : Tendsto (rate L s h (true :: l)) (cocompact E) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε ε0 => ?_
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | he
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos ε0.ne' he, by rw [ENNReal.ofReal_toReal he]⟩
  obtain ⟨R, hR⟩ := rate_dkd hF hD l r0
  filter_upwards [hs.eventually_ge_atTop R] with x hx
  exact (hR x hx).trans hr

/-- **A weaker form of `prop:f-far` for a first KDK step**: the acceptance rate stays above every number below `e^{-Kτ}`. -/
theorem far_kdk (l : List Bool) {c : ℝ} (hc : c < exp (-((l.length + 1) * τ))) :
    ∀ᶠ x in cocompact E, ENNReal.ofReal c ≤ rate L s h (false :: l) x := by
  have := nontriv hD
  have τ0 := tau_nonneg hF hD
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  obtain ⟨R, hR⟩ := rate_kdk hF hD (norm_dir e) l (sub_pos.mpr hc)
  filter_upwards [hs.eventually_ge_atTop R] with x hx
  have := (exp_le_share hD (norm_dir e) (by positivity)).trans (hR x hx)
  rw [← tsub_le_iff_right, ← ENNReal.ofReal_sub _ (sub_pos.mpr hc).le, sub_sub_cancel] at this
  exact this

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

end limits

end RTS.FarRate
