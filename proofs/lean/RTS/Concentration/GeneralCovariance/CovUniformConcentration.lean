import RTS.Concentration.GeneralCovariance.CycleMomentsUniform
import RTS.Concentration.GeneralCovariance.CovMeans
import RTS.Concentration.UniformStep.UniformConcentration
import RTS.Concentration.Coordinates.CoordinatesToLangevin

/-!
# Concentration onto the noisy circular orbit with constants that do not depend on the step, for noise with a general covariance

`uniformK` collects the results for the chain without full refreshes: one `h₀(γₙ, Γ)`, one `D₀(γₙ, Γ, c)` and constants that
depend on the frictions and the norm bound `c` only, for existence, for every moment of the distance to the noisy circular
orbit, for the mean, and for the distance to the unit orbit. `uniform_one` is `thm:uniform`, the case `K = 1`.
`diag_langevin` and `diag_refreshed` apply the theorems to diagonal covariances, so their hypotheses can hold. -/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.StepUUniform

open Sampler NoisyStep StepMoments StepDrift LyapunovStep LocalContraction DstarState DstarJoint Existence CoordDrift CoordPath
  CoordCycleChain
open CoordNoise (Nrm nrm_one)

/-- **Concentration uniformly in the step for noise `K ζ`** with `tr K Kᵀ = D` and `|K|² ≤ c`. -/
theorem uniformK {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ (h₀ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 ≤ C₀ ∧
    (∀ h, 0 < h → h ≤ h₀ → |Rs h - 1| ≤ C₀ * h ∧ ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧
    ∀ c : ℝ, ∃ D₀ : ℝ,
      -- existence
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Nrm K c → h ≤ h₀ → D₀ ≤ d ^ 2 →
          ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stat (stepK h σ d κ ν K) (NL E) μ ∧ (K = 1 → Inv μ)) ∧
      -- moments
      (∀ p : ℝ, 0 < p → ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Nrm K c → h ≤ h₀ →
        D₀ ≤ d ^ 2 → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stat (stepK h σ d κ ν K) (NL E) μ →
          ∫⁻ s, ENNReal.ofReal (rad (Rs h) (obs s) ^ p) ∂μ ≤ ENNReal.ofReal (C * (1 / d) ^ p) ∧
          ∫⁻ s, ENNReal.ofReal (rad 1 (obs s) ^ p) ∂μ ≤ ENNReal.ofReal (C * (h + 1 / d) ^ p)) ∧
      -- means
      ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Nrm K c → h ≤ h₀ →
        D₀ ≤ d ^ 2 → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stat (stepK h σ d κ ν K) (NL E) μ →
          Integrable (fun s => ‖s.1‖ ^ 2) μ ∧
          |∫ s, ‖s.1‖ ^ 2 ∂μ - Rs h| ≤ C / d ^ 2 ∧ |∫ s, ⟪s.1, (s.2 : E)⟫ ∂μ| ≤ C / d ^ 2 := by
  obtain ⟨h₂, C₀, Rs, h20, h21, C00, HR, HP⟩ := StepUMain.moments hγ hΓ
  obtain ⟨h₄, h40, HM⟩ := StepUMean.mean_auxK hγ hΓ C00
  obtain ⟨h₀, e₀⟩ : ∃ h₀, h₀ = min h₂ h₄ := ⟨_, rfl⟩
  have l2 : h₀ ≤ h₂ := by rw [e₀]; exact min_le_left _ _
  have l4 : h₀ ≤ h₄ := by rw [e₀]; exact min_le_right _ _
  refine ⟨h₀, C₀, Rs, by rw [e₀]; positivity, l2.trans h21, C00, fun h h0 hh => HR h h0 (hh.trans l2), fun c => ?_⟩
  obtain ⟨D₂, HE, HP⟩ := HP c
  obtain ⟨C₁, C10, HM⟩ := HM c
  refine ⟨max D₂ (StepUNoise.Dc c), ?_, ?_, ?_⟩
  · intro E _ _ _ _ _ K h σ d κ ν P hK hh hD
    exact HE E K h σ d κ ν P hK (hh.trans l2) ((le_max_left _ _).trans hD)
  · intro p hp
    obtain ⟨C, C0, H⟩ := HP p hp
    refine ⟨C, C0, ?_⟩
    intro E _ _ _ _ _ K h σ d κ ν P hK hh hD
    exact H E K h σ d κ ν P hK (hh.trans l2) ((le_max_left _ _).trans hD)
  · obtain ⟨C, C0, H⟩ := HP 2 (by norm_num)
    refine ⟨C₁ * (1 + C), by positivity, ?_⟩
    intro E _ _ _ _ _ K h σ d κ ν P hK hh hD μ hμ St
    have h0 := P.par.h0
    have d0 := P.dpos
    have M := (H E K h σ d κ ν P hK (hh.trans l2) ((le_max_left _ _).trans hD) μ hμ St).1
    obtain ⟨r1, r2⟩ := HR h h0 (hh.trans l2)
    have hKK : LocalContraction.KK γn h (Rs h) 0 = 1 := by
      have e := congrArg Prod.fst (r2 σ 0 P.hs)
      simp only [Fl] at e
      rw [P.s_eq, F1_eq] at e
      have h2 : 0 < h ^ 2 := by positivity
      have : h ^ 2 * (1 - LocalContraction.KK γn h (Rs h) 0) = 0 := by linarith
      rcases mul_eq_zero.mp this with h3 | h3 <;> linarith
    have mo := measurable_obs (E := E)
    have mq : Measurable fun s : E × Dir E => ((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2 := by fun_prop
    have e1 : ∀ s : E × Dir E, rad (Rs h) (obs s) ^ (2 : ℝ) = ((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2 := fun s => by
      rw [rpow_two, rad_sq]
    simp only [e1] at M
    have e2 : C * (1 / d) ^ (2 : ℝ) = C / d ^ 2 := by rw [rpow_two, one_div, inv_pow]; rfl
    rw [e2] at M
    have n0 : ∀ s : E × Dir E, 0 ≤ ((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2 := fun s => by positivity
    have iq : Integrable (fun s : E × Dir E => ((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) μ := by
      refine ⟨mq.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall n0)]
      exact M.trans_lt ENNReal.ofReal_lt_top
    have m2 : ∫ s, (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ∂μ ≤ C / d ^ 2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal iq (.of_forall n0)] at M
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp M
    have NS : StepUNoise.Ns K c d := StepUNoise.Ns.of_le hK d0.le P.par.hD ((le_max_right _ _).trans hD)
    obtain ⟨b0, b1, b2⟩ := HM E K h σ d κ ν P NS (hh.trans l4) (Rs h) r1 hKK μ hμ St iq
    have b3 : C₁ * (1 / d ^ 2 + ∫ s, (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ∂μ) ≤ C₁ * (1 + C) / d ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right m2 (1 / d ^ 2)) C10
      refine this.trans (le_of_eq ?_)
      ring
    exact ⟨b0, b1.trans b3, b2.trans b3⟩

/-- **`thm:uniform`**, the case `K = 1` of `uniformK`. -/
theorem uniform_one {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ (h₀ D₀ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 ≤ C₀ ∧
    (∀ h, 0 < h → h ≤ h₀ → |Rs h - 1| ≤ C₀ * h ∧ ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧
    -- existence
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₀ → D₀ ≤ d ^ 2 →
        ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stationary h σ d κ ν μ ∧ Inv μ) ∧
    -- moments
    (∀ p : ℝ, 0 < p → ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₀ → D₀ ≤ d ^ 2 →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
        ∫⁻ s, ENNReal.ofReal (rad (Rs h) (obs s) ^ p) ∂μ ≤ ENNReal.ofReal (C * (1 / d) ^ p) ∧
        ∫⁻ s, ENNReal.ofReal (rad 1 (obs s) ^ p) ∂μ ≤ ENNReal.ofReal (C * (h + 1 / d) ^ p)) ∧
    -- means
    ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₀ → D₀ ≤ d ^ 2 →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ → Integrable (fun s => ‖s.1‖ ^ 2) μ ∧
        |∫ s, ‖s.1‖ ^ 2 ∂μ - Rs h| ≤ C / d ^ 2 ∧ |∫ s, ⟪s.1, (s.2 : E)⟫ ∂μ| ≤ C / d ^ 2 := by
  obtain ⟨h₀, C₀, Rs, h00, h01, C00, HR, H⟩ := uniformK hγ hΓ
  obtain ⟨D₀, HE, HP, C, C0, HM⟩ := H 1
  refine ⟨h₀, D₀, C₀, Rs, h00, h01, C00, HR, ?_, fun p hp => ?_, C, C0, ?_⟩
  · intro E _ _ _ _ _ h σ d κ ν P hh hD
    obtain ⟨μ, pμ, St, iμ⟩ := HE E 1 h σ d κ ν P nrm_one hh hD
    exact ⟨μ, pμ, St, iμ rfl⟩
  · obtain ⟨C, C0, H⟩ := HP p hp
    refine ⟨C, C0, ?_⟩
    intro E _ _ _ _ _ h σ d κ ν P hh hD μ hμ St
    exact H E 1 h σ d κ ν P nrm_one hh hD μ hμ St
  · intro E _ _ _ _ _ h σ d κ ν P hh hD μ hμ St
    exact HM E 1 h σ d κ ν P nrm_one hh hD μ hμ St

/-! ### Applications to diagonal covariances -/

/-- The parameters of a chain without partial refresh in dimension `N ≥ 16`. -/
theorem exists_par {γn h : ℝ} (hγ : 0 < γn) (h0 : 0 < h) {N : ℕ} (hN : 16 ≤ N) :
    Par (EuclideanSpace ℝ (Fin N)) h √(2 * γn / h) 0 √(N : ℝ) (√(N : ℝ) ^ 2 / (√(N : ℝ) ^ 2 - 1)) 0 ∧
      √(2 * γn / h) ^ 2 * h = 2 * γn := by
  have f : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  constructor
  · refine ⟨h0, sqrt_pos.mpr (by positivity), le_rfl, sqrt_nonneg _, ?_, by rw [f]; exact hN, rfl, le_rfl, by simp⟩
    rw [f, sq_sqrt N0.le]
  · rw [sq_sqrt (by positivity)]; field_simp

/-- **Diagonal noise covariances without full refreshes.** For every covariance `diag(C_i)` with `0 ≤ C_i ≤ c` and mean one,
every step `h ≤ h₀` and every dimension `N ≥ D₀` a stationary law exists, and its mean radius is within `C/N` of `R_σ`. -/
theorem diag_langevin {γn c : ℝ} (hγ : 0 < γn) (c0 : 0 ≤ c) : ∃ (h₀ C : ℝ) (Rs : ℝ → ℝ) (N₀ : ℕ), 0 < h₀ ∧
    ∀ (h : ℝ) (N : ℕ) (C' : Fin N → ℝ), 0 < h → h ≤ h₀ → N₀ ≤ N → (∀ i, 0 ≤ C' i) → (∀ i, C' i ≤ c) → ∑ i, C' i = N →
      ∃ μ : Measure (EuclideanSpace ℝ (Fin N) × Dir (EuclideanSpace ℝ (Fin N))), IsProbabilityMeasure μ ∧
        Stat (stepK h √(2 * γn / h) √(N : ℝ) (√(N : ℝ) ^ 2 / (√(N : ℝ) ^ 2 - 1)) 0 (CoordLangevin.dg fun i => √(C' i)))
          (NL (EuclideanSpace ℝ (Fin N))) μ ∧ |∫ s, ‖s.1‖ ^ 2 ∂μ - Rs h| ≤ C / N := by
  obtain ⟨h₀, C₀, Rs, h00, h01, -, -, H⟩ := uniformK hγ le_rfl
  obtain ⟨D₀, HE, -, C, C0, HM⟩ := H c
  obtain ⟨M, hM⟩ := exists_nat_ge D₀
  refine ⟨h₀, C, Rs, max 16 M, h00, fun h N C' h0 hh hN p0 p1 p2 => ?_⟩
  obtain ⟨P, hs⟩ := exists_par hγ h0 ((le_max_left _ _).trans hN)
  have R : Reg (EuclideanSpace ℝ (Fin N)) γn 0 h √(2 * γn / h) √(N : ℝ) (√(N : ℝ) ^ 2 / (√(N : ℝ) ^ 2 - 1)) 0 :=
    ⟨by simpa using P, hs, by simp⟩
  have e : √(N : ℝ) ^ 2 = N := sq_sqrt N.cast_nonneg
  have hD : D₀ ≤ √(N : ℝ) ^ 2 := by
    rw [e]; exact hM.trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hK := (CoordLangevin.diag_noise p0 p1 p2 c0).1
  obtain ⟨μ, pμ, St, -⟩ := HE _ _ _ _ _ _ _ R hK hh hD
  refine ⟨μ, pμ, St, ?_⟩
  have := (HM _ _ _ _ _ _ _ R hK hh hD μ pμ St).2.1
  rwa [e] at this

/-- **Diagonal noise covariances with full refreshes** after `⌈a/h⌉` steps. For every covariance `diag(C_i)` with
`0 ≤ C_i ≤ c` and mean one, every step `h ≤ h₀` and every dimension `N ≥ D₀` a stationary law of the ends exists, and the
ends are within `C (h + N^{-1/2})` of the unit sphere in mean square. -/
theorem diag_refreshed {γn a c : ℝ} (hγ : 0 < γn) (ha : 0 < a) (c0 : 0 ≤ c) : ∃ (h₀ C : ℝ) (N₀ : ℕ), 0 < h₀ ∧
    ∀ (h : ℝ) (N : ℕ) (C' : Fin N → ℝ), 0 < h → h ≤ h₀ → N₀ ≤ N → (∀ i, 0 ≤ C' i) → (∀ i, C' i ≤ c) → ∑ i, C' i = N →
      ∃ μ : Measure (EuclideanSpace ℝ (Fin N)), IsProbabilityMeasure μ ∧
        Stat (cycK h √(2 * γn / h) √(N : ℝ) (√(N : ℝ) ^ 2 / (√(N : ℝ) ^ 2 - 1)) (CoordLangevin.dg fun i => √(C' i))
          fun _ : Unit => ⌈a / h⌉₊) (cycN (Measure.dirac ()) (EuclideanSpace ℝ (Fin N))) μ ∧
        ∫⁻ X, ENNReal.ofReal (|‖X‖ ^ 2 - 1| ^ (2 : ℝ)) ∂μ ≤ ENNReal.ofReal (C * (h + 1 / √(N : ℝ)) ^ (2 : ℝ)) := by
  obtain ⟨h₀, C₀, Rs, h00, h01, -, -, H⟩ := StepUCycle.refreshed hγ ha
  obtain ⟨D₀, HE, HP⟩ := H c
  obtain ⟨C, C0, HP⟩ := HP 2 (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_ge D₀
  refine ⟨h₀, C, max 16 M, h00, fun h N C' h0 hh hN p0 p1 p2 => ?_⟩
  obtain ⟨P, hs⟩ := exists_par hγ h0 ((le_max_left _ _).trans hN)
  have hD : D₀ ≤ √(N : ℝ) ^ 2 := by
    rw [sq_sqrt N.cast_nonneg]; exact hM.trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hK := (CoordLangevin.diag_noise p0 p1 p2 c0).1
  have hk : ∀ _ : Unit, a ≤ (⌈a / h⌉₊ : ℕ) * h := fun _ => by
    have := Nat.le_ceil (a / h); rwa [div_le_iff₀ h0] at this
  obtain ⟨μ, pμ, St⟩ := HE _ _ _ _ _ _ P hs hK hh hD Unit (fun _ => ⌈a / h⌉₊) hk (Measure.dirac ())
  exact ⟨μ, pμ, St, (HP _ _ _ _ _ _ P hs hK hh hD Unit (fun _ => ⌈a / h⌉₊) hk (Measure.dirac ()) μ pμ St).1.2⟩

end RTS.StepUUniform
