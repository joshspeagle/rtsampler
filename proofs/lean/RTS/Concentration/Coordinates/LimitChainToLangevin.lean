import RTS.Concentration.Coordinates.LimitChainLinear
import RTS.Dynamics.LinearLangevin.LinearChainCorrelations

/-!
# The kinetic Langevin limit of the limit chain (paper: `thm:limit`(ii),(iii), `def:limit`, `prop:temperatures`)

Along steps `h → 0` at fixed friction rates, the stationary limit chain read at the steps `⌊τ / h⌋` converges in finite-dimensional
distributions to the stationary solution of `x' = v, v' = -x - γ v + √(2 γ 𝒯) W'` with `γ = γₙ + γᵣ`. A coordinate whose noise
is `c` times larger has the temperature `𝒯 = (c² γₙ + γᵣ) / (γₙ + γᵣ)`, which is `1` for `c = 1`. The integrated autocorrelation
times of `x` and `x²` in the chain, multiplied by `h`, converge to `2 γ` and `(1 + γ²) / γ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped NNReal

set_option linter.unusedSectionVars false

namespace RTS.LangevinLimit

open LinChain Langevin LinChainLimit LimitLinear NoisyStep

variable {γn γr c : ℝ} {h σ T R : ℕ → ℝ}

/-- Temperature of a coordinate whose gradient noise is `c` times larger. -/
noncomputable def temp (γn γr c : ℝ) : ℝ := (c ^ 2 * γn + γr) / (γn + γr)

theorem temp_one (hγ : 0 < γn + γr) : temp γn γr 1 = 1 := by rw [temp, one_pow, one_mul, div_self hγ.ne']

theorem drift_trace (γ : ℝ) : (drift γ).trace = -γ := by simp [drift, Matrix.trace_fin_two]

theorem drift_det (γ : ℝ) : (drift γ).det = 1 := by simp [drift, Matrix.det_fin_two]

theorem step_form (H : LimitLinear.Regime γn γr h σ T R) (j : ℕ) :
    M (h j) (σ j) (T j) (R j) = 1 + h j • ((h j)⁻¹ • (M (h j) (σ j) (T j) (R j) - 1)) := by
  rw [smul_smul, mul_inv_cancel₀ (H.h_pos j).ne', one_smul]; abel

/-- The limit chain is stable for small steps. -/
theorem stable (H : LimitLinear.Regime γn γr h σ T R) (hγ : 0 < γn + γr) :
    ∀ᶠ j in atTop, ∀ z ∈ spectrum ℂ ((M (h j) (σ j) (T j) (R j)).map ((↑) : ℝ → ℂ)), ‖z‖ < 1 := by
  have := LinChainLimit.stable H.h_pos H.h_lim (matrix_limit H) (by rw [drift_trace]; linarith) (by rw [drift_det]; norm_num)
  simpa only [← step_form H] using this

/-- For small steps there is exactly one stationary law. -/
theorem exists_unique_stationary (H : LimitLinear.Regime γn γr h σ T R) (hγ : 0 < γn + γr) (c : ℝ) :
    ∀ᶠ j in atTop, ∃ (r : ℕ) (s : Matrix (Fin 2) (Fin r) ℝ),
      M (h j) (σ j) (T j) (R j) * (s * sᵀ) * (M (h j) (σ j) (T j) (R j))ᵀ + N (h j) (σ j) (T j) (R j) c * (N (h j) (σ j) (T j) (R j) c)ᵀ =
        s * sᵀ ∧ ∀ (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ],
          LinearLaw.step (LinearLaw.act (M (h j) (σ j) (T j) (R j))) (LinearLaw.block ℝ (N (h j) (σ j) (T j) (R j) c)) μ = μ ↔
            μ = LinearLaw.block ℝ s := by
  filter_upwards [stable H hγ] with j hj
  obtain ⟨r, s, hs⟩ := exists_stationary hj (N (h j) (σ j) (T j) (R j) c)
  exact ⟨r, s, hs, fun μ _ => LinearLaw.stationary_iff hj hs μ⟩

/-- The stationary covariance tends to `𝒯 I₂`. -/
theorem covariance_limit (H : LimitLinear.Regime γn γr h σ T R) (hγ : 0 < γn + γr) {r : ℕ → ℕ} {s : ∀ j, Matrix (Fin 2) (Fin (r j)) ℝ}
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
    ext i l; fin_cases i <;> fin_cases l <;> simp <;> field_simp <;> ring

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {B : ℝ≥0 → Ω' → ℝ} {w : ℕ × Fin 2 → Ω → ℝ}

/-- **`thm:limit`(ii)**, for a coordinate with noise factor `c`. The chain `k ↦ next … (z_k) (w_k)` in its stationary law, read
at the steps `⌊τ / h⌋`, converges in finite-dimensional distributions to the stationary Langevin solution at temperature `𝒯`. -/
theorem limit (H : LimitLinear.Regime γn γr h σ T R) (hn : 0 ≤ γn) (hr : 0 ≤ γr) (hγ : 0 < γn + γr) {σL : ℝ}
    (hσ : σL ^ 2 = 2 * (γn + γr) * temp γn γr c) (hB : IsBrownianReal B P') {Z : (Fin 2 → ℝ) → Ω' → ℝ → Fin 2 → ℝ}
    (hZ : IsSolution (γn + γr) σL B P' Z) (hw : Noise w P) {r : ℕ → ℕ} {s : ∀ j, Matrix (Fin 2) (Fin (r j)) ℝ}
    (st : ∀ j, M (h j) (σ j) (T j) (R j) * (s j * (s j)ᵀ) * (M (h j) (σ j) (T j) (R j))ᵀ +
      N (h j) (σ j) (T j) (R j) c * (N (h j) (σ j) (T j) (R j) c)ᵀ = s j * (s j)ᵀ) {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 ≤ τ k) :
    TendstoInDistribution (fun j (p : (Fin 2 → ℝ) × Ω) => WithLp.toLp 2 fun q : ι × Fin 2 =>
        run (M (h j) (σ j) (T j) (R j)) (N (h j) (σ j) (T j) (R j) c) w p.1 p.2 ⌊τ q.1 / h j⌋₊ q.2) atTop
      (fun p : (Fin 2 → ℝ) × Ω' => WithLp.toLp 2 fun q : ι × Fin 2 => Z p.1 p.2 (τ q.1) q.2)
      (fun j => (LinearLaw.block ℝ (s j)).prod P) ((therm (temp γn γr c)).prod P') :=
  LinChainFdd.fdd_limit (by unfold temp; positivity) hσ hB hZ hw H.h_pos H.h_lim (matrix_limit H) st (covariance_limit H hγ st) hτ

/-- The chain in `limit` applies `next` in each step. -/
theorem run_next (h σ T R c : ℝ) (z : Fin 2 → ℝ) (ω : Ω) (k : ℕ) :
    run (M h σ T R) (N h σ T R c) w z ω (k + 1) = next h σ T R c (run (M h σ T R) (N h σ T R c) w z ω k) fun a => w (k, a) ω := by
  rw [next_eq]; rfl

/-! ### At the orbit `(R_σ, 0)` -/

/-- A square root of `diag (R, 1)`. -/
noncomputable def root (R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![√R, 0; 0, 1]

theorem root_sq {R : ℝ} (hR : 0 < R) : root R * (root R)ᵀ = !![R, 0; 0, 1] := by
  rw [root, transpose_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.mul_self_sqrt hR.le]

/-- Stationary law `N(0, diag (R_σ, 1))` at the orbit. -/
theorem orbit_stationary (H : LimitLinear.Regime γn γr h σ T R) (hF : ∀ j, Fl (h j) (σ j) (T j) (R j, 0) = (R j, 0)) (j : ℕ) :
    M (h j) (σ j) (T j) (R j) * (root (R j) * (root (R j))ᵀ) * (M (h j) (σ j) (T j) (R j))ᵀ +
      N (h j) (σ j) (T j) (R j) 1 * (N (h j) (σ j) (T j) (R j) 1)ᵀ = root (R j) * (root (R j))ᵀ := by
  rw [root_sq (H.R_pos j)]
  exact LimitLinear.stationary (H.h_pos j) (H.R_pos j) (H.s_pos j) (H.T_nonneg j) (hF j)

/-- Autocorrelation of `f x` at lag `k` in the stationary limit chain on the orbit. -/
noncomputable def acf (P : Measure Ω) (w : ℕ × Fin 2 → Ω → ℝ) (h σ T R : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  corr ((LinearLaw.block ℝ (root R)).prod P) (fun p => f (run (M h σ T R) (N h σ T R 1) w p.1 p.2 0 0))
    fun p => f (run (M h σ T R) (N h σ T R 1) w p.1 p.2 k 0)

/-- Integrated autocorrelation time `1 + 2 ∑_{k ≥ 1} ρ_k` in steps. -/
noncomputable def iat (ρ : ℕ → ℝ) : ℝ := 1 + 2 * ∑' k, ρ (k + 1)

/-- **`thm:limit`(iii), second half**: `h` times the integrated autocorrelation times of `x` and `x²` in the limit chain
converge to `2 γ` and `(1 + γ²) / γ`. The series converge absolutely for small steps. -/
theorem discrete_times (H : LimitLinear.Regime γn γr h σ T R) (hγ : 0 < γn + γr) (hF : ∀ j, Fl (h j) (σ j) (T j) (R j, 0) = (R j, 0)) (hw : Noise w P) :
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

/-! ### The regime is not empty -/

/-- Along every sequence of small steps, the parameters of `thm:concentration` satisfy `Regime` and the fixed-point equation, with the refresh factor
`1 - γᵣ h`. -/
theorem exists_regime (hn : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ h : ℕ → ℝ, (∀ j, 0 < h j) → (∀ j, h j ≤ h0) → Tendsto h atTop (𝓝 0) →
    ∃ σ T R : ℕ → ℝ, LimitLinear.Regime γn γr h σ T R ∧ (∀ j, rf (T j) = 1 - γr * h j) ∧ ∀ j, Fl (h j) (σ j) (T j) (R j, 0) = (R j, 0) := by
  obtain ⟨h1, h1p, C, hC, key⟩ := AdaptedDistance.halving hn hr
  refine ⟨min h1 (1 / (2 * (γr + 1))), by positivity, fun h hp hle hl => ?_⟩
  have small : ∀ j, γr * h j ≤ 1 / 2 := fun j => by
    have a := (hle j).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at a
    nlinarith [hp j]
  have rp : ∀ j, 0 < 1 - γr * h j := fun j => by linarith [small j]
  have r1 : ∀ j, 1 - γr * h j ≤ 1 := fun j => by have := mul_nonneg hr (hp j).le; linarith
  let σ : ℕ → ℝ := fun j => √(2 * γn / h j)
  let T : ℕ → ℝ := fun j => 1 / (1 - γr * h j) ^ 2 - 1
  have σp : ∀ j, 0 < σ j := fun j => Real.sqrt_pos.mpr (div_pos (by positivity) (hp j))
  have σh : ∀ j, σ j ^ 2 * h j = 2 * γn := fun j => by
    rw [Real.sq_sqrt (div_pos (by positivity) (hp j)).le, div_mul_cancel₀ _ (hp j).ne']
  have T0 : ∀ j, 0 ≤ T j := fun j => by
    have : 1 ≤ 1 / (1 - γr * h j) ^ 2 := by
      rw [le_div_iff₀ (pow_pos (rp j) 2), one_mul]; exact pow_le_one₀ (rp j).le (r1 j)
    simp only [T]; linarith
  have Tr : ∀ j, 1 / √(1 + T j) = 1 - γr * h j := fun j => by
    simp only [T]
    rw [add_sub_cancel, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (rp j).le, one_div_one_div]
  choose R hR using fun j => key (h j) (σ j) (T j) (hp j) ((hle j).trans (min_le_left _ _)) (σp j) (σh j) (T0 j) (.of_eq (Tr j))
  refine ⟨σ, T, R, ⟨hp, hl, σp, σh, T0, RefreshFactor.Near.tendsto hp hl fun j => .of_eq (Tr j), fun j => (hR j).1, ?_⟩, Tr, fun j => (hR j).2.2.1⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun j => (hR j).2.1) ?_)
  simpa using hl.const_mul C

end RTS.LangevinLimit
