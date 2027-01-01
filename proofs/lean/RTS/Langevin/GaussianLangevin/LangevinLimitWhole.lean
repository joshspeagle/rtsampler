import RTS.Concentration.Coordinates.CoordinatesToLangevin
import RTS.Langevin.GaussianLangevin.LangevinLimitInstance

/-!
# The Langevin limit in one statement (paper: `thm:limit`)

The hypotheses are those of `thm:concentration`: `σ² h = 2 γₙ`, `(1 + T)^(-1/2)` is `1 - γᵣ h` up to `(3/2) (γᵣ h)²` for the limit `T` of `ν² D`, and
`h ≤ h₀(γₙ, γᵣ)`.
Part (i) is the limit `D → ∞` at a fixed step, for every stationary law of the sampler on `N(0, I_D)`. Parts (ii) and (iii) are the limit
`h → 0` of the limit chain.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open RTS.Sampler RTS.NoisyStep RTS.LimitLinear RTS.LinChain RTS.LangevinLimit RTS.Langevin
open RTS.StepMoments RTS.CoordNoise RTS.CoordProb RTS.CoordPath RTS.CoordInput RTS.CoordMoment RTS.CoordStep RTS.CoordDrift RTS.CoordConcentration RTS.CoordChain RTS.CoordNoisy
open scoped NNReal

namespace RTS.LimitWhole

variable {γn γr : ℝ}

/-- `N(0, diag (R, 1))` is the only stationary law of the limit linear chain at a stable fixed point `(R, 0)`. -/
theorem stationary_iff {h σ T R : ℝ} (S : Scaled γn γr h σ T) (R0 : 0 < R) (fix : Fl h σ T (R, 0) = (R, 0))
    (l : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure l] : Stat (nx h σ T R 1) γ2 l ↔ l = LinearLaw.block ℝ (root R) := by
  refine stat_nx_iff (CoordStable.stable S.h0 R0 S.hσ S.hT fix) ?_ l
  rw [root_sq R0]
  exact LimitLinear.stationary S.h0 R0 S.hσ S.hT fix

/-- **`thm:limit`**. -/
theorem limit (hn : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∃ C₀, 0 ≤ C₀ ∧
    (∀ h σ T, Scaled γn γr h σ T → h ≤ h0 → ∃ R, 0 < R ∧ Fl h σ T (R, 0) = (R, 0) ∧
      (∀ R', 0 ≤ R' → Fl h σ T (R', 0) = (R', 0) → R' = R) ∧ |R - 1| ≤ C₀ * h ∧
      -- the stationary law of the limit linear chain
      (∀ (l : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure l], Stat (nx h σ T R 1) γ2 l ↔ l = LinearLaw.block ℝ (root R)) ∧
      -- (i) the coordinates of the sampler
      ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
        [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i)))
        [∀ i, IsProbabilityMeasure (μ i)], Chains h σ T 1 E d κ ν (fun i => ContinuousLinearMap.id ℝ (E i)) μ →
        ∀ (k : ℕ) (e : ∀ i, Fin k → E i), (∀ i, Orthonormal ℝ (e i)) → ∀ (m : ℕ) (n : Fin m → ℕ),
          Tendsto (fun i => jointAt (stepK h σ (d i) (κ i) (ν i) (ContinuousLinearMap.id ℝ (E i))) (fun j => co (d i) (e i j))
            (NL (E i)) (μ i) n) atTop (𝓝 (ProbabilityMeasure.pi fun _ => lawAt (nx h σ T R 1) γ2 (LinearLaw.block ℝ (root R)) n))) ∧
    ∀ h σ T R : ℕ → ℝ, (∀ j, Scaled γn γr (h j) (σ j) (T j)) → Tendsto h atTop (𝓝 0) → (∀ j, 0 < R j) →
      (∀ j, Fl (h j) (σ j) (T j) (R j, 0) = (R j, 0)) →
      ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
        [IsProbabilityMeasure P'] {w : ℕ × Fin 2 → Ω → ℝ} {B : ℝ≥0 → Ω' → ℝ} {Z : (Fin 2 → ℝ) → Ω' → ℝ → Fin 2 → ℝ}, Noise w P →
        IsBrownianReal B P' → IsSolution (γn + γr) √(2 * (γn + γr)) B P' Z →
      -- (ii) the finite-dimensional distributions
      (∀ (n : ℕ) (τ : Fin n → ℝ), (∀ k, 0 ≤ τ k) →
        TendstoInDistribution
          (fun j (p : (Fin 2 → ℝ) × Ω) => WithLp.toLp 2 fun q : Fin n × Fin 2 =>
            LinChain.run (M (h j) (σ j) (T j) (R j)) (N (h j) (σ j) (T j) (R j) 1) w p.1 p.2 ⌊τ q.1 / h j⌋₊ q.2) atTop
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
  obtain ⟨h1, h10, C₀, C00, H⟩ := concentrates hn hr
  obtain ⟨h2, h20, U⟩ := orbit_unique hn hr
  obtain ⟨h3, h30, K⟩ := coordinates hn hr
  refine ⟨min h1 (min h2 h3), lt_min h10 (lt_min h20 h30), C₀, C00, fun h σ T S hh => ?_, ?_⟩
  · have hh1 := hh.trans (min_le_left _ _)
    have hh2 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh3 := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨⟨R, R0, fix⟩, G⟩ := H h σ T S hh1
    refine ⟨R, R0, fix, fun R' R0' fix' => U h σ T S hh2 R' R R0' R0.le fix' fix, (G R R0 fix).1, fun l _ => stationary_iff S R0 fix l, ?_⟩
    intro E _ _ _ _ _ d κ ν μ _ C k e he m n
    refine K h σ T S hh3 R R0 fix 1 E d κ ν _ μ C k e e he he (fun _ _ => 1) (fun _ => 1) (fun i j => ?_) (fun j => tendsto_const_nhds)
      (fun _ => LinearLaw.block ℝ (root R)) (fun j => (stationary_iff S R0 fix _).mpr rfl) m n
    simp
  · intro h σ T R S hl R0 fix Ω Ω' _ _ P P' _ _ w B Z hw hB hZ
    have ev : ∀ᶠ j in atTop, |R j - 1| ≤ C₀ * h j := by
      filter_upwards [hl.eventually (gt_mem_nhds h10)] with j hj
      exact ((H (h j) (σ j) (T j) (S j) hj.le).2 (R j) (R0 j) (fix j)).1
    have Rl : Tendsto R atTop (𝓝 1) := by
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (by simpa [Real.dist_eq] using ev) ?_)
      simpa using hl.const_mul C₀
    have G : LimitLinear.Regime γn γr h σ T R := ⟨fun j => (S j).h0, hl, fun j => (S j).hσ, fun j => (S j).noise, fun j => (S j).hT,
      RefreshFactor.Near.tendsto (fun j => (S j).h0) hl fun j => (S j).refresh, R0, Rl⟩
    exact (LimitTheorem.limit_linear_chain hn hr G fix hw hB hZ).2

end RTS.LimitWhole
