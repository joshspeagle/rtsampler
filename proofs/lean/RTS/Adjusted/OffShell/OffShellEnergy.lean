import RTS.Adjusted.OffShell.OffShellPlane
import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Adjusted.FarStarts.FarAcceptanceRates
import RTS.Bias.BiasRemarks.OneStepDefect

/-!
# The energy error in the plane, and the acceptance rate (paper: `prop:off-shell`(i))

Let `T` be a list of drifts and exact kicks, on the standard normal target. `w2 T r t` is the energy error of this list in the
plane with the step `t`, started at a point of norm `r` with a velocity orthogonal to it. `rate T x` is the acceptance rate from
the position `x` with a uniform velocity.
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

/-! ### The acceptance rate -/

section rate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The acceptance probability of the trajectory with the list `T`. -/
noncomputable def acc (T : List Sub) (z : Phase E) : ℝ≥0∞ := ENNReal.ofReal (min 1 (exp (-en L0 T z)))

/-- The acceptance rate from the position `x`, with a uniform velocity. -/
noncomputable def rate (T : List Sub) (x : E) : ℝ≥0∞ := ∫⁻ u, acc T (x, u) ∂unif E

omit [MeasurableSpace E] [BorelSpace E] in
theorem acc_le (T : List Sub) (z : Phase E) : acc T z ≤ 1 := by
  rw [acc, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

theorem meas_en (T : List Sub) (h : ℝ) (x : E) : Measurable fun u : Dir E => en L0 (T.map (scale h)) (x, u) :=
  (cont_en T continuous_const (continuous_const.prodMk continuous_id)).measurable

end rate

end RTS.ShelLim
