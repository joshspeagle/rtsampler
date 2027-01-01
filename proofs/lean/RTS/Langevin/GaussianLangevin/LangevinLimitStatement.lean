import RTS.Concentration.Coordinates.LimitChainToLangevin
import RTS.Basics.LinearChains.LinearChainLaw

/-!
# The Langevin limit of the limit chain in one statement (paper: `thm:limit`(ii),(iii))

On the noisy circular orbit the limit linear chain has the stationary law `N(0, diag (R_σ, 1))`, for small steps it has no
other one, the stationary chain read at the steps `⌊τ / h⌋` converges to the stationary solution of the kinetic Langevin
equation, and `h` times its autocorrelation times converge to `2 γ` and `(1 + γ²) / γ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open RTS.LimitLinear RTS.LinChain RTS.LangevinLimit RTS.NoisyStep RTS.Langevin
open scoped NNReal

namespace RTS.LimitTheorem

variable {γn γr : ℝ} {h σ T R : ℕ → ℝ}

/-- `N(0, diag (R, 1))` is stationary, and for small steps nothing else is. -/
theorem stationary_unique (H : LimitLinear.Regime γn γr h σ T R) (hγ : 0 < γn + γr)
    (hF : ∀ j, Fl (h j) (σ j) (T j) (R j, 0) = (R j, 0)) :
    (∀ j, LinearLaw.step (LinearLaw.act (M (h j) (σ j) (T j) (R j))) (LinearLaw.block ℝ (N (h j) (σ j) (T j) (R j) 1))
      (LinearLaw.block ℝ (root (R j))) = LinearLaw.block ℝ (root (R j))) ∧
    ∀ᶠ j in atTop, ∀ (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ],
      LinearLaw.step (LinearLaw.act (M (h j) (σ j) (T j) (R j))) (LinearLaw.block ℝ (N (h j) (σ j) (T j) (R j) 1)) μ = μ ↔
        μ = LinearLaw.block ℝ (root (R j)) :=
  ⟨fun j => LinearLaw.step_block (orbit_stationary H hF j),
    (stable H hγ).mono fun j hj μ _ => LinearLaw.stationary_iff hj (orbit_stationary H hF j) μ⟩

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
  [IsProbabilityMeasure P'] {w : ℕ × Fin 2 → Ω → ℝ} {B : ℝ≥0 → Ω' → ℝ}

/-- **`thm:limit`(ii) and (iii)**. `R j` is the squared radius `R_σ` of the noisy circular orbit at the step `h j`, `σ j` the
noise with `σ² h / 2 = γₙ`, and `T j` the refresh, whose factor `(1 + T)^(-1/2)` is `1 - γᵣ h` up to `(3/2) (γᵣ h)²`. The chain is `e:limitchain`
(`LangevinLimit.run_next`), and `Z` is the solution of the kinetic Langevin equation with friction `γₙ + γᵣ`. -/
theorem limit_linear_chain (hn : 0 < γn) (hr : 0 ≤ γr) (H : LimitLinear.Regime γn γr h σ T R)
    (hF : ∀ j, Fl (h j) (σ j) (T j) (R j, 0) = (R j, 0)) (hw : Noise w P) (hB : IsBrownianReal B P')
    {Z : (Fin 2 → ℝ) → Ω' → ℝ → Fin 2 → ℝ} (hZ : IsSolution (γn + γr) √(2 * (γn + γr)) B P' Z) :
    -- (ii) the stationary law of the chain
    ((∀ j, LinearLaw.step (LinearLaw.act (M (h j) (σ j) (T j) (R j))) (LinearLaw.block ℝ (N (h j) (σ j) (T j) (R j) 1))
        (LinearLaw.block ℝ (root (R j))) = LinearLaw.block ℝ (root (R j))) ∧
      ∀ᶠ j in atTop, ∀ (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ],
        LinearLaw.step (LinearLaw.act (M (h j) (σ j) (T j) (R j))) (LinearLaw.block ℝ (N (h j) (σ j) (T j) (R j) 1)) μ = μ ↔
          μ = LinearLaw.block ℝ (root (R j))) ∧
    -- (ii) the finite-dimensional distributions
    (∀ (n : ℕ) (τ : Fin n → ℝ), (∀ k, 0 ≤ τ k) →
      TendstoInDistribution
        (fun j (p : (Fin 2 → ℝ) × Ω) => WithLp.toLp 2 fun q : Fin n × Fin 2 =>
          run (M (h j) (σ j) (T j) (R j)) (N (h j) (σ j) (T j) (R j) 1) w p.1 p.2 ⌊τ q.1 / h j⌋₊ q.2) atTop
        (fun p : (Fin 2 → ℝ) × Ω' => WithLp.toLp 2 fun q : Fin n × Fin 2 => Z p.1 p.2 (τ q.1) q.2)
        (fun j => (LinearLaw.block ℝ (root (R j))).prod P) ((therm 1).prod P')) ∧
    -- (iii) the autocorrelation times of the solution
    (Tendsto (fun L => 2 * ∫ t in (0 : ℝ)..L, corr ((therm 1).prod P') (fun p => Z p.1 p.2 0 0) fun p => Z p.1 p.2 t 0) atTop
        (𝓝 (2 * (γn + γr))) ∧
      Tendsto (fun L => 2 * ∫ t in (0 : ℝ)..L, corr ((therm 1).prod P') (fun p => Z p.1 p.2 0 0 ^ 2) fun p => Z p.1 p.2 t 0 ^ 2)
        atTop (𝓝 ((1 + (γn + γr) ^ 2) / (γn + γr)))) ∧
    -- (iii) the autocorrelation times of the chain
    ((∀ᶠ j in atTop, Summable (acf P w (h j) (σ j) (T j) (R j) fun x => x) ∧
        Summable (acf P w (h j) (σ j) (T j) (R j) fun x => x ^ 2)) ∧
      Tendsto (fun j => h j * iat (acf P w (h j) (σ j) (T j) (R j) fun x => x)) atTop (𝓝 (2 * (γn + γr))) ∧
      Tendsto (fun j => h j * iat (acf P w (h j) (σ j) (T j) (R j) fun x => x ^ 2)) atTop
        (𝓝 ((1 + (γn + γr) ^ 2) / (γn + γr)))) := by
  have hγ : 0 < γn + γr := by linarith
  have s2 : √(2 * (γn + γr)) ^ 2 = 2 * (γn + γr) := Real.sq_sqrt (by positivity)
  refine ⟨stationary_unique H hγ hF, fun n τ hτ => ?_, times hγ one_pos (by rw [s2, mul_one]) hB hZ, discrete_times H hγ hF hw⟩
  have l := limit (c := 1) H hn.le hr hγ (by rw [s2, temp_one hγ, mul_one]) hB hZ hw (orbit_stationary H hF) hτ
  rwa [temp_one hγ] at l

end RTS.LimitTheorem
