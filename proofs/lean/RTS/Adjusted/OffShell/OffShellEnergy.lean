import RTS.Adjusted.OffShell.OffShellPlane
import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Adjusted.FarStarts.FarAcceptanceRates
import RTS.Bias.BiasRemarks.OneStepDefect

/-!
# The energy error off the shell in high dimension (paper: `prop:off-shell`(i))

Let `T` be a list of drifts and exact kicks, on the standard normal target. If `|x|/√D → r` and `h/√D → t`, then with a uniform
velocity `W/(D-1)` tends in probability to `w2 T r t`, the energy error of the same list in the plane with the step `t`, started
at a point of norm `r` with a velocity orthogonal to it (`limit`). So the acceptance rate tends to zero if `w2 T r t > 0`
(`reject`) and to one if `w2 T r t < 0` (`accept`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelLim

open Sampler FlowSteps ShadowThm ShadowDensity ShadowGauss MixtWord ShelPlane
open GaussianStart (L0)

/-! ### The plane -/

abbrev P2 := EuclideanSpace ℝ (Fin 2)

theorem cod_P2 : cod P2 = 1 := by simp [cod]

noncomputable def e0 : P2 := EuclideanSpace.single 0 1
noncomputable def e1 : P2 := EuclideanSpace.single 1 1

theorem ons : ⟪e0, e0⟫ = (1 : ℝ) ∧ ⟪e0, e1⟫ = (0 : ℝ) ∧ ⟪e1, e1⟫ = (1 : ℝ) := by
  refine ⟨by simp [e0], ?_, by simp [e1]⟩
  rw [e0, e1, EuclideanSpace.inner_single_left]; simp

theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

/-- The unit vector with the first coordinate `q`. -/
noncomputable def dirq (q : ℝ) : Dir P2 := ⟨cos (arccos q) • e0 + sin (arccos q) • e1, by
  obtain ⟨a, b, c⟩ := ons
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, a, b, c, real_inner_comm e0 e1]
  nlinarith [sin_sq_add_cos_sq (arccos q)]⟩

/-- The state with `|x| = ρ` whose velocity has the cosine `q` with the first axis. -/
noncomputable def ps (ρ q : ℝ) : Phase P2 := (ρ • e0, dirq q)

theorem ps_norm (ρ q : ℝ) : ‖(ps ρ q).1‖ ^ 2 = ρ ^ 2 := by
  rw [ps, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, sq_abs]

theorem ps_inner (ρ : ℝ) {q : ℝ} (h : |q| ≤ 1) : ⟪(ps ρ q).1, ((ps ρ q).2 : P2)⟫ = ρ * q := by
  obtain ⟨a, b, -⟩ := ons
  have := abs_le.mp h
  change ⟪ρ • e0, cos (arccos q) • e0 + sin (arccos q) • e1⟫ = _
  rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right, a, b, cos_arccos this.1 this.2]
  ring

theorem cont_ps : Continuous fun p : ℝ × ℝ => ps p.1 p.2 := by
  have h : Continuous fun p : ℝ × ℝ => cos (arccos p.2) • e0 + sin (arccos p.2) • e1 := by fun_prop
  have h2 : Continuous fun p : ℝ × ℝ => p.1 • e0 := by fun_prop
  exact h2.prodMk (h.subtype_mk _)

/-! ### Continuity of the energy error -/

section cont

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]

theorem cont_word (T : List Sub) {t : Y → ℝ} (ht : Continuous t) {z : Y → Phase E} (hz : Continuous z) :
    Continuous (fun y => st (fld (scr (L0 : E → ℝ))) (T.map (scale (t y))) (z y)) ∧
      Continuous fun y => lt (fld (scr (L0 : E → ℝ))) (T.map (scale (t y))) (z y) := by
  have cf : Continuous (fld (scr (L0 : E → ℝ))) := by
    unfold fld; rw [scr_L0]; fun_prop
  induction T generalizing z with
  | nil => exact ⟨hz, continuous_const⟩
  | cons m T ih =>
    have h1 := continuous_fst.comp hz
    have h2 := continuous_snd.comp hz
    cases m with
    | drift a =>
      have c : Continuous fun y => ((z y).1 + (t y * a) • ((z y).2 : E), (z y).2) :=
        (h1.add ((ht.mul continuous_const).smul (continuous_subtype_val.comp h2))).prodMk h2
      obtain ⟨i1, i2⟩ := ih c
      refine ⟨i1, ?_⟩
      have : (fun y => lt (fld (scr (L0 : E → ℝ))) ((Sub.drift a :: T).map (scale (t y))) (z y)) =
          fun y => 0 + lt (fld (scr (L0 : E → ℝ))) (T.map (scale (t y))) ((z y).1 + (t y * a) • ((z y).2 : E), (z y).2) := rfl
      rw [this]
      exact continuous_const.add i2
    | kick a =>
      have cw : Continuous fun y => (t y * a) • fld (scr (L0 : E → ℝ)) (z y).1 := (ht.mul continuous_const).smul (cf.comp h1)
      have c : Continuous fun y => ((z y).1, KK ((t y * a) • fld (scr (L0 : E → ℝ)) (z y).1) (z y).2) :=
        h1.prodMk (ShadowDensity.continuous_KK cw h2)
      obtain ⟨i1, i2⟩ := ih c
      refine ⟨i1, ?_⟩
      have : (fun y => lt (fld (scr (L0 : E → ℝ))) ((Sub.kick a :: T).map (scale (t y))) (z y)) =
          fun y => log (ZK ((t y * a) • fld (scr (L0 : E → ℝ)) (z y).1) (z y).2) +
            lt (fld (scr (L0 : E → ℝ))) (T.map (scale (t y))) ((z y).1, KK ((t y * a) • fld (scr (L0 : E → ℝ)) (z y).1) (z y).2) := rfl
      rw [this]
      exact ((TextCleanDefect.continuous_ZK cw h2).log fun y => (ZK_pos _ _).ne').add i2

theorem cont_en (T : List Sub) {t : Y → ℝ} (ht : Continuous t) {z : Y → Phase E} (hz : Continuous z) :
    Continuous fun y => en (L0 : E → ℝ) (T.map (scale (t y))) (z y) := by
  obtain ⟨h1, h2⟩ := cont_word (E := E) T ht hz
  have c : Continuous (L0 : E → ℝ) := by unfold L0; fun_prop
  unfold en
  exact ((c.comp (continuous_fst.comp h1)).sub (c.comp (continuous_fst.comp hz))).add (continuous_const.mul h2)

end cont

/-- The energy error in the plane from a point of norm `r` with a velocity orthogonal to it. -/
noncomputable def w2 (T : List Sub) (r t : ℝ) : ℝ := en (L0 : P2 → ℝ) (T.map (scale t)) (ps r 0)

/-! ### High dimension -/

/-- `P(|u·e| ≥ δ) ≤ 1/(D δ²)`. -/
theorem cheb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {e : E} (he : ‖e‖ = 1) {δ : ℝ} (δ0 : 0 < δ) :
    unif E {u : Dir E | δ ≤ |⟪(u : E), e⟫|} ≤ ENNReal.ofReal (1 / (Module.finrank ℝ E * δ ^ 2)) := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have hi : Integrable (fun u : Dir E => ⟪(u : E), e⟫ ^ 2) (unif E) := SphereMoments.integrable_dir (by fun_prop)
  have := mul_meas_ge_le_integral_of_nonneg (.of_forall fun u : Dir E => sq_nonneg ⟪(u : E), e⟫) hi (δ ^ 2)
  rw [SphereMoments.second, he] at this
  have s : {u : Dir E | δ ≤ |⟪(u : E), e⟫|} = {u : Dir E | δ ^ 2 ≤ ⟪(u : E), e⟫ ^ 2} := by
    ext u
    simp only [mem_setOf_eq]
    rw [← sq_abs ⟪(u : E), e⟫, sq_le_sq₀ δ0.le (abs_nonneg _)]
  rw [s, ← ENNReal.ofReal_toReal (measure_ne_top (unif E) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity)]
  have h2 : δ ^ 2 * (unif E).real {u : Dir E | δ ^ 2 ≤ ⟪(u : E), e⟫ ^ 2} * Module.finrank ℝ E ≤ 1 := by
    have := mul_le_mul_of_nonneg_right this D0.le
    rwa [div_mul_cancel₀ _ D0.ne', one_pow] at this
  calc _ = δ ^ 2 * (unif E).real {u : Dir E | δ ^ 2 ≤ ⟪(u : E), e⟫ ^ 2} * Module.finrank ℝ E := by rw [Measure.real]; ring
    _ ≤ 1 := h2

/-- `√(D/(D-1)) → 1`. -/
theorem ratio : Tendsto (fun D : ℕ => √(D : ℝ) / √((D - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun D : ℕ => ((D : ℝ) + 1) / D) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))).add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with D hD
    have : (0 : ℝ) < D := by exact_mod_cast hD
    field_simp
  have h2 := (h.sqrt).comp (tendsto_sub_atTop_nat 1)
  rw [sqrt_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  have e : ((D - 1 : ℕ) : ℝ) + 1 = D := by exact_mod_cast Nat.sub_add_cancel hD
  simp only [Function.comp_apply]
  rw [e, sqrt_div (by positivity)]

/-- **The limit.** Let `T` be a list of drifts and exact kicks. If `|x|/√D` is close to `r`, `h/√D` close to `t` and `D` large,
then `W/(D-1)` is close to the energy error `w2 T r t` in the plane, for all velocities outside of a set of small measure. -/
theorem limit (T : List Sub) (r t : ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (x : E) (h : ℝ), |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ η →
        |h / √(Module.finrank ℝ E : ℝ) - t| ≤ η →
          unif E {u : Dir E | ε ≤ |en L0 (T.map (scale h)) (x, u) / (cod E : ℝ) - w2 T r t|} ≤ ENNReal.ofReal ε := by
  have cG : Continuous fun p : ℝ × ℝ × ℝ => en (L0 : P2 → ℝ) (T.map (scale p.2.2)) (ps p.1 p.2.1) :=
    cont_en T (by fun_prop) (cont_ps.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp (cG.continuousAt (x := (r, 0, t))) ε ε0
  have dl : 0 < min δ 1 := lt_min δ0 one_pos
  obtain ⟨d, hd⟩ : ∃ d, d = min δ 1 := ⟨_, rfl⟩
  rw [← hd] at dl
  have B0 : 0 < |r| + |t| + 1 := by positivity
  have ev1 := ratio.eventually (Metric.ball_mem_nhds 1 (show 0 < min 1 (d / (4 * (|r| + |t| + 1))) by positivity))
  have ev2 : ∀ᶠ D : ℕ in atTop, 1 / (d ^ 2 * ε) ≤ (D : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp (ev1.and ev2)
  refine ⟨d / 8, by positivity, max D₀ 2, le_max_right _ _, ?_⟩
  intro E _ _ _ _ _ hD x h hx hh
  have hD2 : 2 ≤ Module.finrank ℝ E := (le_max_right _ _).trans hD
  haveI := FarRate.nontriv hD2
  have n0 := FarRate.cod_pos hD2
  obtain ⟨q1, q2⟩ := hD₀ _ ((le_max_left _ _).trans hD)
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = √(Module.finrank ℝ E : ℝ) / √(cod E : ℝ) := ⟨_, rfl⟩
  have q1' : |κ - 1| < min 1 (d / (4 * (|r| + |t| + 1))) := by rw [hκ]; exact q1
  have k1 : |κ - 1| < 1 := q1'.trans_le (min_le_left _ _)
  have k2 : |κ - 1| * (|r| + |t| + 1) < d / 4 := by
    have := q1'.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have sD : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
  have sn : 0 < √(cod E : ℝ) := sqrt_pos.mpr n0
  -- a quantity that is close to `a` after the division by `√D` is close to `a` after the division by `√(D-1)`
  have cl : ∀ a b : ℝ, |a| ≤ |r| + |t| → |b / √(Module.finrank ℝ E : ℝ) - a| ≤ d / 8 → |b / √(cod E : ℝ) - a| < d := by
    intro a b ha hb
    have e : b / √(cod E : ℝ) - a = (b / √(Module.finrank ℝ E : ℝ) - a) * κ + a * (κ - 1) := by rw [hκ]; field_simp; ring
    have k3 : |κ| ≤ 2 := by have := abs_lt.mp k1; rw [abs_le]; constructor <;> linarith
    rw [e]
    calc _ ≤ |(b / √(Module.finrank ℝ E : ℝ) - a) * κ| + |a * (κ - 1)| := abs_add_le _ _
      _ ≤ d / 8 * 2 + (|r| + |t| + 1) * |κ - 1| := by
        rw [abs_mul, abs_mul]
        gcongr
        linarith
      _ < d := by linarith
  have c1 := cl r ‖x‖ (by linarith [abs_nonneg t]) hx
  have c2 := cl t h (by linarith [abs_nonneg r]) hh
  have dδ : d ≤ δ := by rw [hd]; exact min_le_left _ _
  have d1 : d ≤ 1 := by rw [hd]; exact min_le_right _ _
  -- the comparison with the plane
  have key : ∀ (u : Dir E) (q : ℝ), |q| < d → ⟪x, (u : E)⟫ = ‖x‖ * q →
      |en L0 (T.map (scale h)) (x, u) / (cod E : ℝ) - w2 T r t| < ε := by
    intro u q hq hxu
    have p := plane n0 cod_P2 T h (x, u) (ps (‖x‖ / √(cod E : ℝ)) q)
      (by rw [ps_norm, div_pow, sq_sqrt n0.le]) (by rw [ps_inner _ (hq.le.trans d1), hxu]; ring)
    rw [p, mul_div_cancel_left₀ _ n0.ne']
    have := hδ (x := (‖x‖ / √(cod E : ℝ), q, h / √(cod E : ℝ))) (by
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [Real.dist_eq]; exact c1.trans_le dδ
      · rw [Real.dist_eq, sub_zero]; exact hq.trans_le dδ
      · rw [Real.dist_eq]; exact c2.trans_le dδ)
    rwa [Real.dist_eq] at this
  rcases eq_or_ne x 0 with rfl | hx0
  · have : {u : Dir E | ε ≤ |en L0 (T.map (scale h)) ((0 : E), u) / (cod E : ℝ) - w2 T r t|} = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      exact absurd (key u 0 (by simpa using dl) (by simp)) (not_lt.mpr hu)
    rw [this, measure_empty]; exact zero_le
  · have xp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have he : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ xp.ne']
    refine le_trans (measure_mono fun u hu => ?_) ((cheb he dl).trans (ENNReal.ofReal_le_ofReal ?_))
    · by_contra hc
      have hc' : |⟪(u : E), ‖x‖⁻¹ • x⟫| < d := not_le.mp hc
      refine absurd (key u ⟪(u : E), ‖x‖⁻¹ • x⟫ hc' ?_) (not_lt.mpr hu)
      rw [real_inner_smul_right, real_inner_comm, mul_inv_cancel_left₀ xp.ne']
    · rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at q2
      linarith

/-! ### The acceptance rate -/

section rate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `W` is the energy error of `prop:step`. -/
theorem en_energy (T : List Sub) (z : Phase E) :
    en (L0 : E → ℝ) T z = energy L0 (fun _ : Unit => fld (scr (L0 : E → ℝ))) (T.map fun m => (m, ())) z := rfl

/-- The acceptance probability of the trajectory with the list `T`. -/
noncomputable def acc (T : List Sub) (z : Phase E) : ℝ≥0∞ := ENNReal.ofReal (min 1 (exp (-en L0 T z)))

/-- The acceptance rate from the position `x`, with a uniform velocity. -/
noncomputable def rate (T : List Sub) (x : E) : ℝ≥0∞ := ∫⁻ u, acc T (x, u) ∂unif E

omit [MeasurableSpace E] [BorelSpace E] in
theorem acc_le (T : List Sub) (z : Phase E) : acc T z ≤ 1 := by
  rw [acc, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

theorem rate_le [Nontrivial E] (T : List Sub) (x : E) : rate T x ≤ 1 := by
  calc rate T x ≤ ∫⁻ _, 1 ∂unif E := lintegral_mono fun u => acc_le T _
    _ = 1 := by simp

theorem meas_en (T : List Sub) (h : ℝ) (x : E) : Measurable fun u : Dir E => en L0 (T.map (scale h)) (x, u) :=
  (cont_en T continuous_const (continuous_const.prodMk continuous_id)).measurable

end rate

/-- **Rejection.** If the energy error in the plane is positive, the acceptance rate tends to zero. -/
theorem reject (T : List Sub) {r t : ℝ} (hw : 0 < w2 T r t) {ε : ℝ} (ε0 : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (x : E) (h : ℝ), |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ η →
        |h / √(Module.finrank ℝ E : ℝ) - t| ≤ η → rate (T.map (scale h)) x ≤ ENNReal.ofReal ε := by
  obtain ⟨η, η0, D₀, hD₀, H⟩ := limit T r t (show 0 < min (ε / 2) (w2 T r t / 2) by positivity)
  have ev : ∀ᶠ D : ℕ in atTop, -log (ε / 2) / (w2 T r t / 2) ≤ (D : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp ev
  refine ⟨η, η0, max D₀ (D₁ + 1), hD₀.trans (le_max_left _ _), ?_⟩
  intro E _ _ _ _ _ hD x h hx hh
  have hD2 : 2 ≤ Module.finrank ℝ E := hD₀.trans ((le_max_left _ _).trans hD)
  haveI := FarRate.nontriv hD2
  have n0 := FarRate.cod_pos hD2
  have h1 := H E ((le_max_left _ _).trans hD) x h hx hh
  have h2 : -log (ε / 2) / (w2 T r t / 2) ≤ (cod E : ℝ) := hD₁ _ (by
    have := (le_max_right _ _).trans hD
    unfold cod; omega)
  rw [div_le_iff₀ (by positivity)] at h2
  obtain ⟨B, hB⟩ : ∃ B : Set (Dir E), B = {u : Dir E | min (ε / 2) (w2 T r t / 2) ≤
    |en L0 (T.map (scale h)) (x, u) / (cod E : ℝ) - w2 T r t|} := ⟨_, rfl⟩
  have mB : MeasurableSet B := by
    rw [hB]; exact measurableSet_le measurable_const (((meas_en T h x).div_const _).sub_const _).abs
  rw [← hB] at h1
  have pt : ∀ u : Dir E, acc (T.map (scale h)) (x, u) ≤ B.indicator 1 u + ENNReal.ofReal (ε / 2) := fun u => by
    by_cases hu : u ∈ B
    · rw [indicator_of_mem hu]; exact (acc_le _ _).trans le_self_add
    · rw [indicator_of_notMem hu, zero_add]
      refine ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans ?_)
      rw [hB, mem_setOf_eq, not_le] at hu
      have a := (abs_lt.mp (hu.trans_le (min_le_right _ _))).1
      have b : w2 T r t / 2 < en L0 (T.map (scale h)) (x, u) / (cod E : ℝ) := by linarith
      rw [lt_div_iff₀ n0] at b
      calc exp (-en L0 (T.map (scale h)) (x, u)) ≤ exp (log (ε / 2)) := exp_le_exp.mpr (by nlinarith)
        _ = ε / 2 := exp_log (by positivity)
  calc rate (T.map (scale h)) x ≤ ∫⁻ u, (B.indicator 1 u + ENNReal.ofReal (ε / 2)) ∂unif E := lintegral_mono pt
    _ = unif E B + ENNReal.ofReal (ε / 2) := by
      rw [lintegral_add_right _ measurable_const, lintegral_indicator_one mB]; simp
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
      gcongr; exact h1.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **Acceptance.** If the energy error in the plane is negative, the acceptance rate tends to one. -/
theorem accept (T : List Sub) {r t : ℝ} (hw : w2 T r t < 0) {ε : ℝ} (ε0 : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (x : E) (h : ℝ), |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ η →
        |h / √(Module.finrank ℝ E : ℝ) - t| ≤ η → 1 - ENNReal.ofReal ε ≤ rate (T.map (scale h)) x := by
  obtain ⟨η, η0, D₀, hD₀, H⟩ := limit T r t (show 0 < min ε (-w2 T r t) from lt_min ε0 (neg_pos.mpr hw))
  refine ⟨η, η0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD x h hx hh
  have hD2 : 2 ≤ Module.finrank ℝ E := hD₀.trans hD
  haveI := FarRate.nontriv hD2
  have n0 := FarRate.cod_pos hD2
  have h1 := H E hD x h hx hh
  obtain ⟨B, hB⟩ : ∃ B : Set (Dir E), B = {u : Dir E | min ε (-w2 T r t) ≤
    |en L0 (T.map (scale h)) (x, u) / (cod E : ℝ) - w2 T r t|} := ⟨_, rfl⟩
  have mB : MeasurableSet B := by
    rw [hB]; exact measurableSet_le measurable_const (((meas_en T h x).div_const _).sub_const _).abs
  rw [← hB] at h1
  have pt : ∀ u : Dir E, Bᶜ.indicator 1 u ≤ acc (T.map (scale h)) (x, u) := fun u => by
    by_cases hu : u ∈ B
    · rw [indicator_of_notMem (by simpa using hu)]; exact zero_le
    · rw [indicator_of_mem (by simpa using hu), Pi.one_apply, acc]
      rw [hB, mem_setOf_eq, not_le] at hu
      have a := (abs_lt.mp (hu.trans_le (min_le_right _ _))).2
      have b : en L0 (T.map (scale h)) (x, u) / (cod E : ℝ) < 0 := by linarith
      rw [div_lt_iff₀ n0, zero_mul] at b
      have c : 1 ≤ exp (-en L0 (T.map (scale h)) (x, u)) := one_le_exp (by linarith)
      rw [min_eq_left c, ENNReal.ofReal_one]
  calc 1 - ENNReal.ofReal ε ≤ 1 - unif E B := tsub_le_tsub_left (h1.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) _
    _ = unif E Bᶜ := by rw [prob_compl_eq_one_sub mB]
    _ = ∫⁻ u, Bᶜ.indicator 1 u ∂unif E := (lintegral_indicator_one mB.compl).symm
    _ ≤ rate (T.map (scale h)) x := lintegral_mono pt

end RTS.ShelLim
