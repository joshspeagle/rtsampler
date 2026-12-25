import RTS.Paper.RayTracer.OrbitAttracts
import RTS.Concentration.Coordinates.CoordinatesToLangevin
import RTS.Langevin.RadialOscillator.RadialLimitSmallSteps

/-!
# The limit chains for small steps, for the refresh of the paper

This file contains steps of the proofs of Proposition 5(ii), Proposition 6 and Proposition 8, and a reader of the statements can skip it.

For `D → ∞` the coordinates of the ray tracer and the fluctuations of `|x|²` follow linear chains. The archive proves the limits of these chains for
`h → 0` if the refresh multiplies the velocity by exactly `1 - γ_r h`. The refresh of the paper has the factor `(1 + 2 γ_r h)^{-1/2} = 1 - γ_r h + O(h²)`.
Here the same limits are proved for every factor `1 - γ_r h + o(h)` (`Regime`), with the proofs of the archive (`LimitChainLinear`, `LimitChainToLangevin`,
`RadialLimitSmallSteps` and `CoordinatesToLangevin`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

set_option linter.unusedSectionVars false

namespace RTS.Paper.RayTracer.PaperRefresh

/-! ### The parameters -/

section parameters

open LimitLinear NoisyStep

/-- The parameters of the paper in the units of the archive: `σ² h = 2 γ_n`, and `T` is `ν² D = 2 γ_r h`. -/
structure Scaled (γn γr h σ T : ℝ) : Prop where
  h0 : 0 < h
  hσ : 0 < σ
  noise : σ ^ 2 * h = 2 * γn
  hT : 0 ≤ T
  refresh : T = 2 * γr * h

/-- Steps `h → 0` at fixed friction rates, with a refresh that multiplies the velocity by `1 - γ_r h + o(h)`. -/
structure Regime (γn γr : ℝ) (h σ T R : ℕ → ℝ) : Prop where
  h_pos : ∀ j, 0 < h j
  h_lim : Tendsto h atTop (𝓝 0)
  s_pos : ∀ j, 0 < σ j
  noise : ∀ j, σ j ^ 2 * h j = 2 * γn
  T_nonneg : ∀ j, 0 ≤ T j
  refresh : Tendsto (fun j => (1 - rf (T j)) / h j) atTop (𝓝 γr)
  R_pos : ∀ j, 0 < R j
  R_lim : Tendsto R atTop (𝓝 1)

variable {γn γr : ℝ} {h σ T R : ℕ → ℝ}

/-- The parameters of the paper are of this kind. -/
theorem regime_of (hr : 0 ≤ γr) (S : ∀ j, Scaled γn γr (h j) (σ j) (T j)) (hl : Tendsto h atTop (𝓝 0)) (R0 : ∀ j, 0 < R j)
    (Rl : Tendsto R atTop (𝓝 1)) : Regime γn γr h σ T R := by
  refine ⟨fun j => (S j).h0, hl, fun j => (S j).hσ, fun j => (S j).noise, fun j => (S j).hT, ?_, R0, Rl⟩
  have b : Tendsto (fun j => 3 / 2 * γr ^ 2 * h j) atTop (𝓝 0) := by simpa using hl.const_mul (3 / 2 * γr ^ 2)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) b)
  obtain ⟨g, g0, g1, g2, e⟩ := rate_of hr (S j).h0 (S j).refresh
  have : (1 - rf (T j)) / h j = g := by
    rw [rf, e, sub_sub_cancel, mul_div_cancel_right₀ _ (S j).h0.ne']
  rw [this, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
  exact g2

/-- Without the refresh, the parameters are those of the archive. -/
theorem Regime.plain (H : Regime γn γr h σ T R) : LimitLinear.Regime γn 0 h σ (fun _ => 0) R :=
  ⟨H.h_pos, H.h_lim, H.s_pos, H.noise, fun _ => le_rfl, fun j => by simp [rf], H.R_pos, H.R_lim⟩

theorem rf_lim (H : Regime γn γr h σ T R) : Tendsto (fun j => rf (T j)) atTop (𝓝 1) := by
  have := (H.refresh.mul H.h_lim).const_sub 1
  rw [mul_zero, sub_zero] at this
  refine this.congr fun j => ?_
  rw [div_mul_cancel₀ _ (H.h_pos j).ne', sub_sub_cancel]

end parameters

/-! ### The chain of a coordinate -/

section coordinate

open LimitLinear NoisyStep Real

variable {γn γr : ℝ} {h σ T R : ℕ → ℝ}

/-- `M = 1 + h Γ_γ + o(h)` with `γ = γₙ + γᵣ`. -/
theorem matrix_limit (H : Regime γn γr h σ T R) :
    Tendsto (fun j => (h j)⁻¹ • (M (h j) (σ j) (T j) (R j) - 1)) atTop (𝓝 (Langevin.drift (γn + γr))) := by
  obtain ⟨l1, l2, l3, l4⟩ := limits H.plain
  have hl := H.h_lim
  have lr := rf_lim H
  have hp : ∀ j, h j ≠ 0 := fun j => (H.h_pos j).ne'
  refine tendsto_two ?_ ?_ ?_ ?_
  · have := (l4.div_const 2).neg
    rw [zero_div, neg_zero] at this
    refine conv this (by simp [Langevin.drift]) fun j => ?_
    have := hp j
    simp [M]; field_simp
  · have := ((l3.const_add 1).sub (l4.mul (hl.div_const 2))).div_const 2
    rw [zero_mul, sub_zero, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at this
    refine conv this (by simp [Langevin.drift]) fun j => ?_
    have := hp j
    simp [M]; field_simp
  · have := (lr.mul l2).neg
    rw [one_mul] at this
    refine conv this (by simp [Langevin.drift]) fun j => ?_
    have := hp j
    simp [M]; field_simp
  · have := ((H.refresh.neg.mul l3).add l1).sub ((lr.mul l4).div_const 2)
    rw [mul_one, mul_zero, zero_div, sub_zero, show -γr + -γn = -(γn + γr) by ring] at this
    refine conv this (by simp [Langevin.drift]) fun j => ?_
    have := hp j
    simp only [M, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring

/-- `N Nᵀ = h diag (0, 2 (c² γₙ + γᵣ)) + o(h)`. -/
theorem noise_limit (H : Regime γn γr h σ T R) (c : ℝ) :
    Tendsto (fun j => (h j)⁻¹ • (N (h j) (σ j) (T j) (R j) c * (N (h j) (σ j) (T j) (R j) c)ᵀ)) atTop (𝓝 !![0, 0; 0, 2 * (c ^ 2 * γn + γr)]) := by
  obtain ⟨-, l2, -, -⟩ := limits H.plain
  have hl := H.h_lim
  have lr := rf_lim H
  have hp : ∀ j, h j ≠ 0 := fun j => (H.h_pos j).ne'
  -- `β² σ² c² / h = (β / h)² 2 γₙ c²`
  have lq : Tendsto (fun j => (bv (h j) (σ j) (R j) / h j) ^ 2 * (2 * γn * c ^ 2)) atTop (𝓝 (2 * γn * c ^ 2)) := by
    simpa using (l2.pow 2).mul_const (2 * γn * c ^ 2)
  have eq : ∀ j, (bv (h j) (σ j) (R j) / h j) ^ 2 * (2 * γn * c ^ 2) = (h j)⁻¹ * (bv (h j) (σ j) (R j) * σ j * c) ^ 2 := fun j => by
    have := hp j
    rw [← H.noise j]; field_simp
  have en : ∀ j, N (h j) (σ j) (T j) (R j) c * (N (h j) (σ j) (T j) (R j) c)ᵀ =
      !![(h j / 2) ^ 2 * (bv (h j) (σ j) (R j) * σ j * c) ^ 2, h j / 2 * rf (T j) * (bv (h j) (σ j) (R j) * σ j * c) ^ 2;
         h j / 2 * rf (T j) * (bv (h j) (σ j) (R j) * σ j * c) ^ 2, rf (T j) ^ 2 * (bv (h j) (σ j) (R j) * σ j * c) ^ 2 + (1 - rf (T j) ^ 2)] :=
    fun j => by
      have := Real.mul_self_sqrt (sub_nonneg.mpr (rf_sq (T j) (H.T_nonneg j)))
      rw [N, transpose_two, Matrix.mul_fin_two]
      ext a b
      fin_cases a <;> fin_cases b
      · simp; ring
      · simp; ring
      · simp; ring
      · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linear_combination this
  simp only [en]
  refine tendsto_two ?_ ?_ ?_ ?_
  · have := ((hl.div_const 2).pow 2).mul lq
    rw [zero_div, zero_pow two_ne_zero, zero_mul] at this
    refine conv this (by simp) fun j => ?_
    rw [eq]; simp; ring
  · have := ((hl.div_const 2).mul lr).mul lq
    rw [zero_div, zero_mul, zero_mul] at this
    refine conv this (by simp) fun j => ?_
    rw [eq]; simp; ring
  · have := ((hl.div_const 2).mul lr).mul lq
    rw [zero_div, zero_mul, zero_mul] at this
    refine conv this (by simp) fun j => ?_
    rw [eq]; simp; ring
  · have := ((lr.pow 2).mul lq).add (H.refresh.mul (lr.const_add 1))
    rw [one_pow, one_mul, show 2 * γn * c ^ 2 + γr * (1 + 1) = 2 * (c ^ 2 * γn + γr) by ring] at this
    refine conv this (by simp) fun j => ?_
    have h1 := hp j
    rw [eq]; simp
    field_simp
    ring

end coordinate

/-! ### Its limit is the kinetic Langevin equation -/

section langevin

open Finset LinChain Langevin LinChainLimit LimitLinear NoisyStep LangevinLimit

variable {γn γr c : ℝ} {h σ T R : ℕ → ℝ}

theorem step_form (H : Regime γn γr h σ T R) (j : ℕ) :
    M (h j) (σ j) (T j) (R j) = 1 + h j • ((h j)⁻¹ • (M (h j) (σ j) (T j) (R j) - 1)) := by
  rw [smul_smul, mul_inv_cancel₀ (H.h_pos j).ne', one_smul]; abel

/-- The limit chain is stable for small steps. -/
theorem stable (H : Regime γn γr h σ T R) (hγ : 0 < γn + γr) :
    ∀ᶠ j in atTop, ∀ z ∈ spectrum ℂ ((M (h j) (σ j) (T j) (R j)).map ((↑) : ℝ → ℂ)), ‖z‖ < 1 := by
  have := LinChainLimit.stable H.h_pos H.h_lim (matrix_limit H) (by rw [drift_trace]; linarith) (by rw [drift_det]; norm_num)
  simpa only [← step_form H] using this

/-- The stationary covariance tends to `𝒯 I₂`. -/
theorem covariance_limit (H : Regime γn γr h σ T R) (hγ : 0 < γn + γr) {r : ℕ → ℕ} {s : ∀ j, Matrix (Fin 2) (Fin (r j)) ℝ}
    (st : ∀ j, M (h j) (σ j) (T j) (R j) * (s j * (s j)ᵀ) * (M (h j) (σ j) (T j) (R j))ᵀ +
      N (h j) (σ j) (T j) (R j) c * (N (h j) (σ j) (T j) (R j) c)ᵀ = s j * (s j)ᵀ) :
    Tendsto (fun j => s j * (s j)ᵀ) atTop (𝓝 (temp γn γr c • 1)) := by
  refine lyapunov_limit H.h_pos H.h_lim (matrix_limit H) (noise_limit H c) (by rw [drift_trace, drift_det]; linarith)
    (.of_forall fun j => by rw [Matrix.transpose_mul, Matrix.transpose_transpose]) (.of_forall fun j => ?_) (by simp) ?_
  · rw [← step_form H, smul_smul, mul_inv_cancel₀ (H.h_pos j).ne', one_smul]
    nth_rewrite 1 [← st j]; abel
  · have dT : (drift (γn + γr))ᵀ = !![0, -1; 1, -(γn + γr)] := by ext i l; fin_cases i <;> fin_cases l <;> rfl
    have := hγ.ne'
    rw [dT, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, drift, temp]
    ext i l; fin_cases i <;> fin_cases l <;> simp; field_simp; ring

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {B : ℝ≥0 → Ω' → ℝ} {w : ℕ × Fin 2 → Ω → ℝ}

/-- For a coordinate with noise factor `c`. The chain `k ↦ next … (z_k) (w_k)` in its stationary distribution, read
at the steps `⌊τ / h⌋`, converges in finite-dimensional distributions to the stationary Langevin solution at temperature `𝒯`. -/
theorem limit (H : Regime γn γr h σ T R) (hn : 0 ≤ γn) (hr : 0 ≤ γr) (hγ : 0 < γn + γr) {σL : ℝ}
    (hσ : σL ^ 2 = 2 * (γn + γr) * temp γn γr c) (hB : IsBrownianReal B P') {Z : (Fin 2 → ℝ) → Ω' → ℝ → Fin 2 → ℝ}
    (hZ : IsSolution (γn + γr) σL B P' Z) (hw : Noise w P) {r : ℕ → ℕ} {s : ∀ j, Matrix (Fin 2) (Fin (r j)) ℝ}
    (st : ∀ j, M (h j) (σ j) (T j) (R j) * (s j * (s j)ᵀ) * (M (h j) (σ j) (T j) (R j))ᵀ +
      N (h j) (σ j) (T j) (R j) c * (N (h j) (σ j) (T j) (R j) c)ᵀ = s j * (s j)ᵀ) {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 ≤ τ k) :
    TendstoInDistribution (fun j (p : (Fin 2 → ℝ) × Ω) => WithLp.toLp 2 fun q : ι × Fin 2 =>
        run (M (h j) (σ j) (T j) (R j)) (N (h j) (σ j) (T j) (R j) c) w p.1 p.2 ⌊τ q.1 / h j⌋₊ q.2) atTop
      (fun p : (Fin 2 → ℝ) × Ω' => WithLp.toLp 2 fun q : ι × Fin 2 => Z p.1 p.2 (τ q.1) q.2)
      (fun j => (LinearLaw.block ℝ (s j)).prod P) ((therm (temp γn γr c)).prod P') :=
  LinChainFdd.fdd_limit (by unfold temp; positivity) hσ hB hZ hw H.h_pos H.h_lim (matrix_limit H) st (covariance_limit H hγ st) hτ

/-- Stationary distribution `N(0, diag (R_σ, 1))` at the orbit. -/
theorem orbit_stationary (H : Regime γn γr h σ T R) (hF : ∀ j, Fl (h j) (σ j) (T j) (R j, 0) = (R j, 0)) (j : ℕ) :
    M (h j) (σ j) (T j) (R j) * (root (R j) * (root (R j))ᵀ) * (M (h j) (σ j) (T j) (R j))ᵀ +
      N (h j) (σ j) (T j) (R j) 1 * (N (h j) (σ j) (T j) (R j) 1)ᵀ = root (R j) * (root (R j))ᵀ := by
  rw [root_sq (H.R_pos j)]
  exact LimitLinear.stationary (H.h_pos j) (H.R_pos j) (H.s_pos j) (H.T_nonneg j) (hF j)

/-- `h` times the integrated autocorrelation times of `x` and `x²` in the limit chain
converge to `2 γ` and `(1 + γ²) / γ`. The series converge absolutely for small steps. -/
theorem discrete_times (H : Regime γn γr h σ T R) (hγ : 0 < γn + γr) (hF : ∀ j, Fl (h j) (σ j) (T j) (R j, 0) = (R j, 0)) (hw : Noise w P) :
    (∀ᶠ j in atTop, Summable (acf P w (h j) (σ j) (T j) (R j) fun x => x) ∧ Summable (acf P w (h j) (σ j) (T j) (R j) fun x => x ^ 2)) ∧
      Tendsto (fun j => h j * iat (acf P w (h j) (σ j) (T j) (R j) fun x => x)) atTop (𝓝 (2 * (γn + γr))) ∧
      Tendsto (fun j => h j * iat (acf P w (h j) (σ j) (T j) (R j) fun x => x ^ 2)) atTop (𝓝 ((1 + (γn + γr) ^ 2) / (γn + γr))) := by
  have ac : ∀ j k, acf P w (h j) (σ j) (T j) (R j) (fun x => x) k = (M (h j) (σ j) (T j) (R j) ^ k) 0 0 ∧
      acf P w (h j) (σ j) (T j) (R j) (fun x => x ^ 2) k = ((M (h j) (σ j) (T j) (R j) ^ k) 0 0) ^ 2 := fun j k =>
    LinChainCorr.corr_chain hw (H.R_pos j) zero_le_one (root_sq (H.R_pos j)) (orbit_stationary H hF j) k
  have e1 : ∀ j, acf P w (h j) (σ j) (T j) (R j) (fun x => x) = fun k => (M (h j) (σ j) (T j) (R j) ^ k) 0 0 := fun j => funext fun k => (ac j k).1
  have e2 : ∀ j, acf P w (h j) (σ j) (T j) (R j) (fun x => x ^ 2) = fun k => ((M (h j) (σ j) (T j) (R j) ^ k) 0 0) ^ 2 := fun j =>
    funext fun k => (ac j k).2
  obtain ⟨l1, l2⟩ := LinChainCorr.times_limit hγ H.h_pos H.h_lim (matrix_limit H)
  have st := stable H hγ
  have s1 : ∀ᶠ j in atTop, Summable (fun k => (M (h j) (σ j) (T j) (R j) ^ k) 0 0) ∧ Summable (fun k => ((M (h j) (σ j) (T j) (R j) ^ k) 0 0) ^ 2) := by
    filter_upwards [st] with j hj
    refine ⟨LinChainCorr.summable_entry hj 0 0, ?_⟩
    simpa only [sq] using LinChainCorr.summable_mul hj 0 0 0 0
  simp only [e1, e2]
  refine ⟨s1, l1.congr' ?_, l2.congr' ?_⟩
  · filter_upwards [s1] with j hj
    rw [iat, hj.1.tsum_eq_zero_add, pow_zero, Matrix.one_apply_eq]; ring
  · filter_upwards [s1] with j hj
    rw [iat, hj.2.tsum_eq_zero_add, pow_zero, Matrix.one_apply_eq]; ring

end langevin

section law

open MeasureTheory.Measure Real
open Sampler NoisyStep StepMoments StepDrift CoordNoise CoordPath CoordDrift LimitLinear CoordStable CoordStep CoordChain CoordNoisy Langevin CoordLangevin

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {γn γr : ℝ} {h σ T R : ℕ → ℝ}

/-- The limit `h → 0` for one coordinate. -/
theorem lawAt_limit (H : Regime γn γr h σ T R) (hn : 0 ≤ γn) (hr : 0 ≤ γr) (hγ : 0 < γn + γr) {c σL : ℝ}
    (hσ : σL ^ 2 = 2 * (γn + γr) * LangevinLimit.temp γn γr c) (hB : IsBrownianReal B P) {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ}
    (hZ : IsSolution (γn + γr) σL B P Z) {r : ℕ → ℕ} {b : ∀ j, Matrix (Fin 2) (Fin (r j)) ℝ}
    (st : ∀ j, M (h j) (σ j) (T j) (R j) * (b j * (b j)ᵀ) * (M (h j) (σ j) (T j) (R j))ᵀ +
      N (h j) (σ j) (T j) (R j) c * (N (h j) (σ j) (T j) (R j) c)ᵀ = b j * (b j)ᵀ) {m : ℕ} {τ : Fin m → ℝ} (hτ : ∀ q, 0 ≤ τ q) :
    Tendsto (fun j => lawAt (nx (h j) (σ j) (T j) (R j) c) γ2 (LinearLaw.block ℝ (b j)) fun q => ⌊τ q / h j⌋₊) atTop
      (𝓝 (solAt Z P (therm (LangevinLimit.temp γn γr c)) τ)) := by
  have L := PaperRefresh.limit H hn hr hγ hσ hB hZ noise_seq st hτ
  let f : WithLp 2 (Fin m × Fin 2 → ℝ) → Fin m → Fin 2 → ℝ := fun x q a => x.ofLp (q, a)
  have cf : Continuous f := continuous_pi fun q => continuous_pi fun a => (continuous_apply (q, a)).comp
    (PiLp.continuous_ofLp 2 _)
  have L2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ L.tendsto cf
  have e2 : solAt Z P (therm (LangevinLimit.temp γn γr c)) τ = ((((therm (LangevinLimit.temp γn γr c)).prod P).map
      fun p : (Fin 2 → ℝ) × Ω => WithLp.toLp 2 fun q : Fin m × Fin 2 => Z p.1 p.2 (τ q.1) q.2).toProbabilityMeasure).map f := by
    refine Subtype.ext ?_
    change _ = (((therm (LangevinLimit.temp γn γr c)).prod P).map
      fun p : (Fin 2 → ℝ) × Ω => WithLp.toLp 2 fun q : Fin m × Fin 2 => Z p.1 p.2 (τ q.1) q.2).map f
    rw [AEMeasurable.map_map_of_aemeasurable cf.measurable.aemeasurable L.aemeasurable_limit]
    rfl
  rw [e2]
  refine L2.congr fun j => ?_
  refine Subtype.ext ?_
  change ((((LinearLaw.block ℝ (b j)).prod (seqL γ2)).map fun p => WithLp.toLp 2 fun q : Fin m × Fin 2 =>
    LinChain.run (M (h j) (σ j) (T j) (R j)) (N (h j) (σ j) (T j) (R j) c) wseq p.1 p.2 ⌊τ q.1 / h j⌋₊ q.2).map f) = _
  rw [AEMeasurable.map_map_of_aemeasurable cf.measurable.aemeasurable (L.forall_aemeasurable j)]
  change ((LinearLaw.block ℝ (b j)).prod (seqL γ2)).map _ = ((LinearLaw.block ℝ (b j)).prod (seqL γ2)).map _
  congr 1
  funext p q a
  exact congrFun (run_lin (h j) (σ j) (T j) (R j) c p.1 p.2 ⌊τ q / h j⌋₊) a

end law

/-! ### The chain of the fluctuations of the squared radius -/

section radius

open Real Finset
open LimitLinear RadiusKick RadiusOscLaw RadiusLinPath LinChainLimit LinChainCorr RadiusOscSmall

variable {γn γr : ℝ} {h σ T R : ℕ → ℝ}

/-- `J = 1 + h A_* + o(h)`. -/
theorem J_lim (H : Regime γn γr h σ T R) :
    Tendsto (fun j => (h j)⁻¹ • (JJ (h j) (σ j) (T j) (R j) - 1)) atTop (𝓝 (AA (γn + γr))) := by
  obtain ⟨l1, l2, -, -, -⟩ := coeff_limits H.plain
  have hl := H.h_lim
  have lr := rf_lim H
  have hp : ∀ j, h j ≠ 0 := fun j => (H.h_pos j).ne'
  refine tendsto_two ?_ ?_ ?_ ?_
  · have := l1.mul hl
    refine conv this (by simp [AA]) fun j => ?_
    have := hp j
    simp [JJ]; field_simp
  · have := (cQ_lim H.plain).const_add 1
    refine conv this (by simp [AA]; norm_num) fun j => ?_
    have := hp j
    simp [JJ]; field_simp
  · have := lr.mul l1
    refine conv this (by simp [AA]) fun j => ?_
    have := hp j
    simp [JJ]; field_simp
  · have := (lr.mul l2).sub H.refresh
    refine conv this (by simp [AA]; ring) fun j => ?_
    have := hp j
    simp [JJ]
    field_simp; ring

/-- `N Nᵀ = h diag (0, 2 γ) + o(h)`. -/
theorem N_lim (H : Regime γn γr h σ T R) : Tendsto (fun j => (h j)⁻¹ • (NN (h j) (σ j) (T j) (R j) *
    (NN (h j) (σ j) (T j) (R j))ᵀ)) atTop (𝓝 !![0, 0; 0, 2 * (γn + γr)]) := by
  obtain ⟨-, -, l3, l4, l5⟩ := coeff_limits H.plain
  have hl := H.h_lim
  have lr := rf_lim H
  have hp : ∀ j, h j ≠ 0 := fun j => (H.h_pos j).ne'
  have ls : Tendsto (fun j => (ca (h j) (σ j) (R j) ^ 2 + cb (h j) (σ j) (R j) ^ 2 + 2 * ct (h j) (σ j) (R j) ^ 2) / h j) atTop
      (𝓝 (2 * γn)) := by
    have := (l3.add l4).add (l5.const_mul 2)
    refine conv this (by ring) fun j => ?_
    ring
  simp only [fun j => NN_sq (h j) (σ j) (T j) (R j) (H.T_nonneg j) (H.R_pos j).le]
  refine tendsto_two ?_ ?_ ?_ ?_
  · have := (hl.mul hl).mul ls
    refine conv this (by simp) fun j => ?_
    have := hp j
    simp; field_simp
  · have := (hl.mul lr).mul ls
    refine conv this (by simp) fun j => ?_
    have := hp j
    simp; field_simp
  · have := (hl.mul lr).mul ls
    refine conv this (by simp) fun j => ?_
    have := hp j
    simp; field_simp
  · have := ((lr.pow 2).mul ls).add ((H.refresh.mul (lr.const_add 1)).mul H.R_lim)
    refine conv this (by simp; ring) fun j => ?_
    have := hp j
    simp
    field_simp; ring

/-- The chain is stable for small steps. -/
theorem stable_small (H : Regime γn γr h σ T R) (hγ : 0 < γn + γr) :
    ∀ᶠ j in atTop, ∀ z ∈ spectrum ℂ ((JJ (h j) (σ j) (T j) (R j)).map ((↑) : ℝ → ℂ)), ‖z‖ < 1 := by
  have st := LinChainLimit.stable H.h_pos H.h_lim (J_lim H) (by rw [AA_tr]; linarith) (by rw [AA_det]; norm_num)
  simp only [← JJ_eq H.h_pos] at st
  exact st

/-- **The stationary covariance** tends to `diag (2, 1)`. -/
theorem S_lim (H : Regime γn γr h σ T R) (hγ : 0 < γn + γr) {S : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (sy : ∀ j, (S j)ᵀ = S j)
    (st : ∀ j, JJ (h j) (σ j) (T j) (R j) * S j * (JJ (h j) (σ j) (T j) (R j))ᵀ + NN (h j) (σ j) (T j) (R j) *
      (NN (h j) (σ j) (T j) (R j))ᵀ = S j) : Tendsto S atTop (𝓝 !![2, 0; 0, 1]) := by
  refine lyapunov_limit H.h_pos H.h_lim (J_lim H) (N_lim H) (by rw [AA_tr, AA_det]; linarith) (.of_forall sy)
      (.of_forall fun j => ?_) ?_ ?_
  · rw [← JJ_eq H.h_pos, smul_smul, mul_inv_cancel₀ (H.h_pos j).ne', one_smul]
    nth_rewrite 1 [← st j]; abel
  · ext i l; fin_cases i <;> fin_cases l <;> simp
  · have dT : (AA (γn + γr))ᵀ = !![0, -1; 2, -(γn + γr)] := by ext i l; fin_cases i <;> fin_cases l <;> rfl
    rw [dT, AA, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i l; fin_cases i <;> fin_cases l <;> simp; ring

/-- `h ∑ₖ A^k → -A_*⁻¹`, first row. -/
theorem sum_lim (H : Regime γn γr h σ T R) (hγ : 0 < γn + γr) :
    Tendsto (fun j => h j * ∑' k, (JJ (h j) (σ j) (T j) (R j) ^ k) 0 0) atTop (𝓝 ((γn + γr) / 2)) ∧
      Tendsto (fun j => h j * ∑' k, (JJ (h j) (σ j) (T j) (R j) ^ k) 0 1) atTop (𝓝 1) := by
  have st := stable_small H hγ
  have col : ∀ (l : Fin 2) (x₀ : Fin 2 → ℝ), AA (γn + γr) *ᵥ x₀ = (fun i => -(1 : Matrix (Fin 2) (Fin 2) ℝ) i l) →
      Tendsto (fun j => fun i => h j * ∑' k, (JJ (h j) (σ j) (T j) (R j) ^ k) i l) atTop (𝓝 x₀) := fun l x₀ hx => by
    refine solve_limit (J_lim H) (by rw [AA_det]; norm_num) (y := fun _ i => -(1 : Matrix (Fin 2) (Fin 2) ℝ) i l)
        tendsto_const_nhds ?_ hx
    filter_upwards [st] with j hj
    obtain ⟨A, hA⟩ : ∃ A, A = JJ (h j) (σ j) (T j) (R j) := ⟨_, rfl⟩
    rw [← hA] at hj ⊢
    have h1 := tsum_pow hj
    have h2 : (A - 1) * (Matrix.of fun i l => ∑' k, (A ^ k) i l) = -1 := by
      rw [sub_mul, one_mul]; nth_rewrite 2 [h1]; abel
    funext i
    have h3 := congrFun (congrFun h2 i) l
    rw [Matrix.mul_apply] at h3
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at h3 ⊢
    have h4 : ∑ x, (h j)⁻¹ * (A - 1) i x * (h j * ∑' k, (A ^ k) x l) = ∑ x, (A - 1) i x * ∑' k, (A ^ k) x l :=
      sum_congr rfl fun x _ => by have := (H.h_pos j).ne'; field_simp
    rw [h4, h3, Matrix.neg_apply]
  constructor
  · have := tendsto_pi_nhds.mp (col 0 ![(γn + γr) / 2, -1 / 2] (by
      funext i; revert i; rw [Fin.forall_fin_two]
      constructor <;> simp [AA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring)) 0
    simpa using this
  · have := tendsto_pi_nhds.mp (col 1 ![1, 0] (by
      funext i; revert i; rw [Fin.forall_fin_two]
      constructor <;> simp [AA, Matrix.mulVec, dotProduct, Fin.sum_univ_two])) 0
    simpa using this

/-- **The autocorrelation time of the squared radius** in orbital time tends to `γ`. -/
theorem time_lim (H : Regime γn γr h σ T R) (hγ : 0 < γn + γr) {S : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (sy : ∀ j, (S j)ᵀ = S j)
    (st : ∀ j, JJ (h j) (σ j) (T j) (R j) * S j * (JJ (h j) (σ j) (T j) (R j))ᵀ + NN (h j) (σ j) (T j) (R j) *
      (NN (h j) (σ j) (T j) (R j))ᵀ = S j) :
    Tendsto (fun j => h j * (2 * ∑' n, rho (JJ (h j) (σ j) (T j) (R j)) (S j) n - 1)) atTop (𝓝 (γn + γr)) := by
  have lS := S_lim H hγ sy st
  have s0 : Tendsto (fun j => S j 0 0) atTop (𝓝 2) := by simpa using entry lS 0 0
  have s1 : Tendsto (fun j => S j 1 0) atTop (𝓝 0) := by simpa using entry lS 1 0
  obtain ⟨p0, p1⟩ := sum_lim H hγ
  have l := ((p0.const_mul 2).add ((p1.mul (s1.div s0 two_ne_zero)).const_mul 2)).sub H.h_lim
  have e : 2 * ((γn + γr) / 2) + 2 * (1 * (0 / 2)) - 0 = γn + γr := by ring
  rw [e] at l
  refine l.congr' ?_
  filter_upwards [stable_small H hγ, s0.eventually_ne two_ne_zero] with j hj h0
  have q : ∀ n, rho (JJ (h j) (σ j) (T j) (R j)) (S j) n = (JJ (h j) (σ j) (T j) (R j) ^ n) 0 0 +
      (JJ (h j) (σ j) (T j) (R j) ^ n) 0 1 * (S j 1 0 / S j 0 0) := fun n => by
    rw [rho, Matrix.mul_apply, Fin.sum_univ_two]; field_simp
  simp only [q, Pi.div_apply]
  rw [(summable_entry hj 0 0).tsum_add ((summable_entry hj 0 1).mul_right _), tsum_mul_right]
  ring

end radius

end RTS.Paper.RayTracer.PaperRefresh
