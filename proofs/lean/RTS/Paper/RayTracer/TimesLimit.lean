import RTS.Paper.RayTracer.CoordinateLimit
import RTS.Langevin.SquareTimes.EveryStationaryLawTimes

/-!
# The autocorrelation times for `D → ∞` and then `h → 0`, for the refresh of the paper

This file contains steps of the proofs of Proposition 5(ii) and Proposition 6, and a reader of the statements can skip it.

These are the theorems of the archive on the autocorrelation times of `x₁`, `x₁²` and `|x|²` (`FixedLagCovariances`, `RadialLangevinLimit`,
`SquareAutocorrelationLimits`, `SquareAutocorrelationTimes`, `EveryStationaryLawTimes` and `SquareObservableCost`) for the refresh of the paper. The proofs are
those of the archive. They use the refresh only through `halving` (file `OrbitAttracts.lean`), through the limit of the coordinates (file
`CoordinateLimit.lean`) and through the limits `h → 0` (file `SmallStepLimit.lean`). The last theorem, `all_times`, collects the result.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace RTS.Paper.RayTracer.PaperRefresh

/-! ### The facts about one step size -/

section white

open Sampler NoisyStep StepMoments StepDrift Existence ConcentrationTheorem

/-- **Concentration for errors with the covariance `σ² I`.** One `D₀` and one constant serve every dimension and every stationary distribution. -/
theorem concentration_white {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) :
    ∃ h0, 0 < h0 ∧ ∃ C₀, 0 ≤ C₀ ∧ ∀ h σ T : ℝ, 0 < h → h ≤ h0 → 0 < σ → σ ^ 2 * h = 2 * γn → 0 ≤ T →
      T = 2 * γr * h → ∃ Rs, 0 < Rs ∧ |Rs - 1| ≤ C₀ * h ∧ Fl h σ T (Rs, 0) = (Rs, 0) ∧
      -- (i)
      (∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d →
          ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stationary h σ d κ ν μ ∧ Inv μ) ∧
      -- (iii)
      (∀ t : ℝ, 0 < t → ∃ B D₀ : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν →
          D₀ ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
            ∫⁻ s, ENNReal.ofReal (exp (t * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal B) ∧
      -- (iv), `L^p`
      (∀ p : ℕ, p ≠ 0 → ∃ Cp, 0 ≤ Cp ∧ ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E]
        [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
          Stationary h σ d κ ν μ → ∫⁻ s, ENNReal.ofReal (dist (obs s) (Rs, 0) ^ p) ∂μ ≤
            ENNReal.ofReal (Cp * (1 / d + |ν ^ 2 * d ^ 2 - T|) ^ p)) ∧
      -- (iv), mean
      (∃ C, 0 ≤ C ∧ ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν →
          D₀ ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
            |∫ s, ‖s.1‖ ^ 2 ∂μ - Rs| ≤ C * (1 / d ^ 2 + |ν ^ 2 * d ^ 2 - T|)) := by
  obtain ⟨h0, h00, C₀, C00, H⟩ := PaperRefresh.halving hγ hr
  refine ⟨h0, h00, C₀, C00, fun h σ T hh hh0 hσ hσγ hT hTγ => ?_⟩
  obtain ⟨Rs, R0, R1, fix, hc⟩ := H h σ T hh hh0 hσ hσγ hT hTγ
  refine ⟨Rs, R0, R1, fix, exists_stationary hh hσ hT, fun t ht => ?_,
    fun p hp => ConcentrationRate.rate hh hσ hT hc hp, ?_⟩
  · obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / (20 * (T + 1)) := ⟨_, rfl⟩
    have θ0 : 0 < θ := by rw [hθ]; positivity
    have θ1 : (T + 1) * θ ≤ 1 / 20 := by rw [hθ]; exact le_of_eq (by field_simp)
    obtain ⟨rs, -, EM⟩ := Concentration.exp_moment (T := T) hh hσ θ
    have q1 : exp (-(t * h / 10)) < 1 := exp_lt_one_iff.mpr (by have := mul_pos ht hh; linarith)
    obtain ⟨q, hq, hq1⟩ := exists_between q1
    have lim : Tendsto (fun d : ℝ => exp (-(t * h / 10)) + 24 * exp 4 * exp (2 * t * h - θ * d)) atTop
        (𝓝 (exp (-(t * h / 10)) + 24 * exp 4 * 0)) := by
      refine tendsto_const_nhds.add (Tendsto.const_mul _ (tendsto_exp_atBot.comp ?_))
      exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop θ0))
    rw [mul_zero, add_zero] at lim
    obtain ⟨D₀, hD⟩ := eventually_atTop.mp (lim.eventually_lt_const hq)
    refine ⟨exp (t * rs) / (1 - q), D₀, ?_⟩
    intro E _ _ _ _ _ d κ ν P hd μ _ hμ
    exact EM E d κ ν P θ0 θ1 t q ht.le hq1 (hD d hd).le μ inferInstance hμ
  · obtain ⟨C, C0, D₀, HM⟩ := MeanRate.mean_rate hh hσ hT (c := (Rs, 0)) (by simpa using R0) fix hc
    refine ⟨C, C0, D₀, ?_⟩
    intro E _ _ _ _ _ d κ ν P hd μ _ hμ
    obtain ⟨io, k⟩ := HM E d κ ν P hd μ inferInstance hμ
    refine le_trans ?_ k
    have e : (∫ s, obs s ∂μ).1 = ∫ s : E × Dir E, ‖s.1‖ ^ 2 ∂μ := fst_integral io
    have := norm_fst_le (∫ s, obs s ∂μ - (Rs, (0 : ℝ)))
    rwa [Prod.fst_sub, e, norm_eq_abs] at this

end white

section setup

open Matrix
open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift Existence CoordNoise CoordPath CoordExist AdaptedDistance
  LimitLinear LimitMap CoordStable CoordStep CoordMoment CoordNoisy IatPath IatNear IatSpan IatDecay IatLag

/-- **For small steps all of this holds**, and `R` is close to one. -/
theorem setup {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∃ C, 0 ≤ C ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 →
    ∃ R, Setup h σ T R ∧ |R - 1| ≤ C * h := by
  obtain ⟨h1, h10, H1⟩ := PaperRefresh.orbit_unique hγ hr
  obtain ⟨h2, h20, C2, C20, H2⟩ := PaperRefresh.halving hγ hr
  obtain ⟨h3, h30, C3, C30, H3⟩ := PaperRefresh.concentration_white hγ hr
  refine ⟨min h1 (min h2 h3), lt_min h10 (lt_min h20 h30), C2, C20, fun h σ T S hh => ?_⟩
  have l1 := hh.trans (min_le_left _ _)
  have l2 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l3 := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨R, R0, R1, F, HF⟩ := H2 h σ T S.h0 l2 S.hσ S.noise S.hT S.refresh
  obtain ⟨R', R'0, -, F', ex, ep, co, -⟩ := H3 h σ T S.h0 l3 S.hσ S.noise S.hT S.refresh
  obtain rfl : R' = R := H1 h σ T S l1 R' R R'0.le R0.le F' F
  exact ⟨R', ⟨S.h0, S.hσ, S.hT, R0, F, HF, ex, ep, co⟩, R1⟩

end setup

section kick

open LyapunovStep PlanarStep NoisyStep LimitLinear RadiusKick CoordStep CoordStable

/-- **The radial noise coefficient does not vanish** for small steps. -/
theorem cb_ne {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (C : ℝ) : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h σ T R : ℝ, Scaled γn γr h σ T → h ≤ h₁ → 0 < R →
    |R - 1| ≤ C * h → cb h σ R ≠ 0 := by
  by_contra hc
  push Not at hc
  have c : ∀ j : ℕ, ∃ h σ T R, Scaled γn γr h σ T ∧ h ≤ 1 / ((j : ℝ) + 1) ∧ 0 < R ∧ |R - 1| ≤ C * h ∧ cb h σ R = 0 :=
    fun j => hc _ (by positivity)
  choose h σ T R a b c e f using c
  have l : Tendsto h atTop (𝓝 0) := squeeze_zero (fun j => (a j).h0.le) b tendsto_one_div_add_atTop_nhds_zero_nat
  have Rl : Tendsto R atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun j => norm_nonneg _) e ?_)
    simpa using l.const_mul C
  have H : Regime γn γr h σ T R := regime_of hr a l c Rl
  have t := (coeff_limits H.plain).2.2.2.1
  have z : (fun j => cb (h j) (σ j) (R j) ^ 2 / h j) = fun _ => (0 : ℝ) := funext fun j => by rw [f j]; simp
  rw [z] at t
  have := tendsto_nhds_unique t tendsto_const_nhds
  linarith

end kick

/-! ### The fluctuations of the squared radius -/

section radius

open Matrix
open Sampler NoisyStep StepMoments StepDrift LimitLinear RadiusOscLaw RadiusLinPath RadiusOscDim RadiusOscSmall RadiusOscEq
  RadiusOscFdd RadiusRadial
open NfxConc (Seq)

variable {γn γr : ℝ}

/-- Sequences of the parameters of the paper with `h → 0`. -/
theorem regime {Rs : ℝ → ℝ} {C₀ h₁ : ℝ} (hr : 0 ≤ γr) (hR : ∀ h, 0 < h → h ≤ h₁ → 0 < Rs h ∧ |Rs h - 1| ≤ C₀ * h) {h σ T : ℕ → ℝ}
    (a : ∀ j, Scaled γn γr (h j) (σ j) (T j)) (hh : ∀ j, h j ≤ h₁) (l : Tendsto h atTop (𝓝 0)) : Regime γn γr h σ T fun j => Rs (h j) := by
  refine regime_of hr a l (fun j => (hR _ (a j).h0 (hh j)).1) ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun j => norm_nonneg _) (fun j => (hR _ (a j).h0 (hh j)).2) ?_)
  simpa using l.const_mul C₀

/-- For small steps the limit chain is stable and has a stationary distribution with a nondegenerate first component. -/
theorem fixed_ok (hr : 0 ≤ γr) (hγ : 0 < γn + γr) {Rs : ℝ → ℝ} {C₀ h₁ : ℝ} (h10 : 0 < h₁)
    (hR : ∀ h, 0 < h → h ≤ h₁ → 0 < Rs h ∧ |Rs h - 1| ≤ C₀ * h) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ h₁ ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h₀ →
      (∀ i j, Tendsto (fun k => (JJ h σ T (Rs h) ^ k) i j) atTop (𝓝 0)) ∧
        ∃ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), St h σ T (Rs h) b ∧ 0 < (b * bᵀ) 0 0 := by
  obtain ⟨h₂, h20, H2⟩ := small_of_seq (A := fun h σ T => Scaled γn γr h σ T ∧ h ≤ h₁)
    (P := fun h σ T => ∀ z ∈ spectrum ℂ ((JJ h σ T (Rs h)).map ((↑) : ℝ → ℂ)), ‖z‖ < 1) (fun h σ T a => a.1.h0)
    fun h σ T a l => stable_small (regime hr hR (fun j => (a j).1) (fun j => (a j).2) l) hγ
  obtain ⟨h₃, h30, H3⟩ := small_of_seq (A := fun h σ T => Scaled γn γr h σ T ∧ h ≤ min h₁ h₂)
    (P := fun h σ T => ∃ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), St h σ T (Rs h) b ∧ 0 < (b * bᵀ) 0 0) (fun h σ T a => a.1.h0)
    fun h σ T a l => by
      have a1 := fun j => (a j).1
      have e1 : ∀ j, h j ≤ h₁ := fun j => (a j).2.trans (min_le_left _ _)
      have ex : ∀ j, ∃ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), St (h j) (σ j) (T j) (Rs (h j)) b := fun j =>
        LinChainLimit.exists_stationary (H2 _ _ _ ⟨a1 j, e1 j⟩ ((a j).2.trans (min_le_right _ _))) _
      choose r b hb using ex
      have lS := S_lim (regime hr hR a1 e1 l) hγ (S := fun j => b j * (b j)ᵀ)
          (fun j => by rw [transpose_mul, transpose_transpose]) hb
      have l0 : Tendsto (fun j => (b j * (b j)ᵀ) 0 0) atTop (𝓝 2) := by simpa using LinChainLimit.entry lS 0 0
      exact (l0.eventually_const_lt two_pos).mono fun j hj => ⟨r j, b j, hb j, hj⟩
  refine ⟨min h₃ (min h₁ h₂), by positivity, (min_le_right _ _).trans (min_le_left _ _), fun h σ T a hh => ?_⟩
  have e3 : h ≤ h₃ := hh.trans (min_le_left _ _)
  have e12 : h ≤ min h₁ h₂ := hh.trans (min_le_right _ _)
  exact ⟨LinChainLimit.pow_entry (H2 h σ T ⟨a, e12.trans (min_le_left _ _)⟩ (e12.trans (min_le_right _ _))),
      H3 h σ T ⟨a, e12⟩ e3⟩

/-- The concentration theorem gives the hypotheses of the fixed step limit, from some index on. -/
theorem core (hn : 0 < γn) (hr : 0 ≤ γr) : ∃ (h₁ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₁ ∧
    (∀ h, 0 < h → h ≤ h₁ → 0 < Rs h ∧ |Rs h - 1| ≤ C₀ * h) ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h₁ →
      ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
        [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i)))
        [∀ i, IsProbabilityMeasure (μ i)], Seq h σ T E ν μ → ∃ N,
            HDim h σ T (Rs h) (fun i => E (i + N)) (fun i => dm (E (i + N)))
          (fun i => kp (E (i + N))) (fun i => ν (i + N)) fun i => μ (i + N) := by
  obtain ⟨h₀, D₀, C₀, Rs, h00, h01, C00, HR, -, HP, C, C1, HM⟩ := DstarUniform.uniform hn (Γ := γr + 1) (by linarith)
  obtain ⟨C4, C40, H4⟩ := HP 4 (by norm_num)
  refine ⟨min h₀ (1 / (2 * (C₀ + 1))), C₀, Rs, by positivity, fun h a b => ?_, ?_⟩
  · have e := (HR h a (b.trans (min_le_left _ _))).1
    have k : C₀ * h ≤ 1 / 2 := by
      calc C₀ * h ≤ (C₀ + 1) * (1 / (2 * (C₀ + 1))) := by
            gcongr
            · linarith
            · exact b.trans (min_le_right _ _)
        _ = 1 / 2 := by field_simp
    exact ⟨by linarith [(abs_le.mp e).1], e⟩
  · intro h σ T a hh E _ _ _ _ _ ν μ _ S
    have hh0 : h ≤ h₀ := hh.trans (min_le_left _ _)
    have fin : Tendsto (fun i => (Module.finrank ℝ (E i) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp S.dim
    have l1 : Tendsto (fun i => 1 / √(1 + ν i ^ 2 * (Module.finrank ℝ (E i) : ℝ))) atTop (𝓝 (1 / √(1 + T))) := by
      have h1 : √(1 + T) ≠ 0 := (sqrt_pos.mpr (by linarith [a.hT])).ne'
      have a1 : ContinuousAt (fun x : ℝ => √(1 + x)) T := by fun_prop
      have c : ContinuousAt (fun x : ℝ => 1 / √(1 + x)) T := continuousAt_const.div a1 h1
      exact c.tendsto.comp S.refr
    have lt1 : 1 - (γr + 1) * h < 1 / √(1 + T) := by
      obtain ⟨g, -, g1, -, e⟩ := rate_of hr a.h0 a.refresh
      rw [e]
      nlinarith [a.h0, mul_le_mul_of_nonneg_right g1 a.h0.le]
    have ev : ∀ᶠ i in atTop, 16 ≤ Module.finrank ℝ (E i) ∧ |ν i ^ 2 * (Module.finrank ℝ (E i) : ℝ) - T| ≤ 1 ∧
        1 - (γr + 1) * h ≤ 1 / √(1 + ν i ^ 2 * (Module.finrank ℝ (E i) : ℝ)) ∧ D₀ ≤ (Module.finrank ℝ (E i) : ℝ) ∧
        Stationary h σ (dm (E i)) (kp (E i)) (ν i) (μ i) := by
      filter_upwards [S.dim.eventually_ge_atTop 16, Metric.tendsto_nhds.mp S.refr 1 one_pos,
        l1.eventually_const_lt lt1, fin.eventually_ge_atTop D₀, S.law]
        with i h1 h2 h3 h4 h5
      exact ⟨h1, by rw [← Real.dist_eq]; exact h2.le, h3.le, h4, h5.2⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp ev
    have g := fun i => hN (i + N) (Nat.le_add_left N i)
    have P := fun i => NfxConc.par (E := E (i + N)) a.h0 a.hσ a.hT (g i).1 (S.nonneg (i + N)) (g i).2.1
    have Rg : ∀ i, DstarState.Reg (E (i + N)) γn (γr + 1) h σ (dm (E (i + N))) (kp (E (i + N))) (ν (i + N)) := fun i => by
      have p := P i
      exact ⟨⟨p.h0, p.hσ, by positivity, p.hd, p.hD, p.h16, p.hκ, p.hν, by simp⟩, a.noise, by rw [dm_sq]; exact (g i).2.2.1⟩
    have dD : ∀ i, D₀ ≤ dm (E (i + N)) ^ 2 := fun i => by rw [dm_sq]; exact (g i).2.2.2.1
    have sh := tendsto_add_atTop_nat N
    have k0 : 0 < Rs h := by
      have e := (HR h a.h0 hh0).1
      have k : C₀ * h ≤ 1 / 2 := by
        calc C₀ * h ≤ (C₀ + 1) * (1 / (2 * (C₀ + 1))) := by
              gcongr
              · exact a.h0.le
              · linarith
              · exact hh.trans (min_le_right _ _)
          _ = 1 / 2 := by field_simp
      linarith [(abs_le.mp e).1]
    exact ⟨N, {
      R0 := k0
      fix := (HR h a.h0 hh0).2 σ T a.noise
      par := P
      dim := (tendsto_sqrt_atTop.comp fin).comp sh
      refr := by simp only [dm_sq]; exact S.refr.comp sh
      stat := fun i => (g i).2.2.2.2
      mom := ⟨C4, C40, .of_forall fun i => by
        have k := (H4 (E (i + N)) h σ _ _ _ (Rg i) hh0 (dD i) (μ (i + N)) inferInstance (g i).2.2.2.2).1
        simpa only [Real.rpow_ofNat] using k⟩
      int := .of_forall fun i => (HM (E (i + N)) h σ _ _ _ (Rg i) hh0 (dD i) (μ (i + N)) inferInstance (g i).2.2.2.2).1
      mean := ⟨C, C1, .of_forall fun i => (HM (E (i + N)) h σ _ _ _ (Rg i) hh0 (dD i) (μ (i + N)) inferInstance
          (g i).2.2.2.2).2.1⟩ }⟩

end radius

/-! ### The autocorrelations for `D → ∞` at a fixed step -/

section squares

open Matrix
open Sampler NoisyStep StepMoments StepDrift LimitLinear CoordPath CoordNoisy IatNear IatLag LangevinLimit RadiusCorr ObsState ObsErg ObsTimes
  RadiusOscLaw RadiusLinPath RadiusOscDim RadiusRadial ObsLim
open RadiusOsc (zR zR_meas)
open RadiusProcess (G G_meas)
open CoordChain (nx γ2)
open CoordLangevin (wseq)
open Langevin (corr)

/-- `N(0, diag (R, 1))` is the only stationary distribution of the limit chain at a fixed point `(R, 0)`. -/
theorem stationary_iff {γn γr h σ T R : ℝ} (S : Scaled γn γr h σ T) (R0 : 0 < R) (fix : Fl h σ T (R, 0) = (R, 0))
    (l : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure l] : CoordPath.Stat (nx h σ T R 1) γ2 l ↔ l = LinearLaw.block ℝ (root R) := by
  refine CoordChain.stat_nx_iff (CoordStable.stable S.h0 R0 S.hσ S.hT fix) ?_ l
  rw [root_sq R0]
  exact LimitLinear.stationary S.h0 R0 S.hσ S.hT fix

/-- **`(x·e)²` at two times.** -/
theorem pair_e {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 → ∀ R, 0 < R →
    Fl h σ T (R, 0) = (R, 0) →
    ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
      [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i)))
      [∀ i, IsProbabilityMeasure (μ i)] (e : ∀ i, E i), Sq h σ T E d κ ν μ e → ∀ k : ℕ,
        Tendsto (fun i => pairL ((μ i).prod (seqL (NL (E i)))) (ob h σ R (d i) (κ i) (ν i) sq_e (e i) 0)
          (ob h σ R (d i) (κ i) (ν i) sq_e (e i) k)) atTop
          (𝓝 (pairL ((LinearLaw.block ℝ (root R)).prod (seqL γ2))
            (fun p => LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 0 0 ^ 2)
            fun p => LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 k 0 ^ 2)) := by
  obtain ⟨h0, h00, H⟩ := PaperRefresh.coordinates hγ hr
  refine ⟨h0, h00, fun h σ T S hh R R0 fix E _ _ _ _ _ d κ ν μ _ e s k => ?_⟩
  have orth : ∀ i, Orthonormal ℝ fun _ : Fin 1 => e i := fun i => ⟨fun _ => s.unit i, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
  have t := H h σ T S hh R R0 fix 1 E d κ ν (fun i => 1) μ ⟨s.prob, s.par, fun i => CoordNoise.nrm_one, s.dim, s.refr, s.stat⟩ 1
    (fun i _ => e i) (fun i _ => e i) orth orth (fun _ _ => 1) (fun _ => 1) (fun i j => by simp [ContinuousLinearMap.one_def])
    (fun j => tendsto_const_nhds) (fun _ => LinearLaw.block ℝ (root R)) (fun _ => (stationary_iff S R0 fix _).mpr rfl) 2 ![0, k]
  let g' : (Fin 2 → Fin 2 → ℝ) → ℝ × ℝ := fun x => (x 0 0 ^ 2, x 1 0 ^ 2)
  have cg' : Continuous g' := by fun_prop
  let g : (Fin 1 → Fin 2 → Fin 2 → ℝ) → ℝ × ℝ := fun x => g' (x 0)
  have cg : Continuous g := by fun_prop
  have t' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t cg
  have mr : ∀ i, Measurable fun (p : (E i × Dir (E i)) × (ℕ → E i × E i)) (_ : Fin 1) (q : Fin 2) =>
      CoordStep.co (d i) (e i) (run (Φ h σ (d i) (κ i) (ν i)) p.1 p.2 (![0, k] q)) := fun i =>
    measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun q => CoordMoment.measurable_co.comp (measurable_run measurable_Φ _)
  have e0 : ∀ i, (jointAt (CoordDrift.stepK h σ (d i) (κ i) (ν i) 1) (fun _ : Fin 1 => CoordStep.co (d i) (e i)) (NL (E i)) (μ i) ![0, k]).map g =
      pairL ((μ i).prod (seqL (NL (E i)))) (ob h σ R (d i) (κ i) (ν i) sq_e (e i) 0) (ob h σ R (d i) (κ i) (ν i) sq_e (e i) k) := fun i =>
    ProbabilityMeasure.toMeasure_injective (Measure.map_map cg.measurable (mr i))
  have mn : Measurable fun (p : (Fin 2 → ℝ) × (ℕ → Fin 2 → ℝ)) (q : Fin 2) => run (nx h σ T R 1) p.1 p.2 (![0, k] q) :=
    measurable_pi_iff.mpr fun q => measurable_run CoordChain.measurable_nx _
  have e1 : (ProbabilityMeasure.pi fun _ : Fin 1 => lawAt (nx h σ T R 1) γ2 (LinearLaw.block ℝ (root R)) ![0, k]).map g =
      pairL ((LinearLaw.block ℝ (root R)).prod (seqL γ2)) (fun p => LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 0 0 ^ 2)
        fun p => LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 k 0 ^ 2 := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    change (Measure.pi fun _ : Fin 1 => (lawAt (nx h σ T R 1) γ2 (LinearLaw.block ℝ (root R)) ![0, k] :
      Measure (Fin 2 → Fin 2 → ℝ))).map (g' ∘ Function.eval 0) = _
    rw [← Measure.map_map cg'.measurable (measurable_pi_apply 0), (measurePreserving_eval (fun _ : Fin 1 =>
      (lawAt (nx h σ T R 1) γ2 (LinearLaw.block ℝ (root R)) ![0, k] : Measure (Fin 2 → Fin 2 → ℝ))) 0).map_eq]
    change (((LinearLaw.block ℝ (root R)).prod (seqL γ2)).map fun p (q : Fin 2) => run (nx h σ T R 1) p.1 p.2 (![0, k] q)).map g' =
      ((LinearLaw.block ℝ (root R)).prod (seqL γ2)).map _
    rw [Measure.map_map cg'.measurable mn]
    congr 1
    funext p
    simp only [Function.comp_apply, g', CoordLangevin.run_lin]
    rfl
  rw [e1] at t'
  exact t'.congr e0

/-- **The limits along sequences.** For small steps there is one radius `Rs h` with which all statements on the chain hold: the setup, the
stationary distribution of the limit chain of the radius, and the limits of the autocorrelations of `(x·e)²` and `|x|²` at every fixed lag. -/
theorem seq_limits {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ (h0 C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h0 ∧ 0 ≤ C₀ ∧
    ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 → Setup h σ T (Rs h) ∧ |Rs h - 1| ≤ C₀ * h ∧
      (∀ R', 0 ≤ R' → Fl h σ T (R', 0) = (R', 0) → R' = Rs h) ∧
      ∃ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), St h σ T (Rs h) b ∧ 0 < (b * bᵀ) 0 0 ∧
        (Common h σ T (Rs h) → ∃ V₁ V₂ : ℝ, 0 < V₁ ∧ 0 < V₂ ∧
          ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
            [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i))) (e : ∀ i, E i),
            Sq h σ T E d κ ν μ e → ∀ k,
              (Tendsto (fun i => ac h σ (Rs h) (d i) (κ i) (ν i) sq_e (μ i) (e i) k) atTop
                  (𝓝 (acf (seqL γ2) wseq h σ T (Rs h) (fun x => x ^ 2) k)) ∧
                Tendsto (fun i => Var[ob h σ (Rs h) (d i) (κ i) (ν i) sq_e (e i) 0; (μ i).prod (seqL (NL (E i)))]) atTop (𝓝 V₁)) ∧
              Tendsto (fun i => ac h σ (Rs h) (d i) (κ i) (ν i) sq_r (μ i) (e i) k) atTop (𝓝 (RadiusLinPath.rho (JJ h σ T (Rs h)) (b * bᵀ) k)) ∧
                Tendsto (fun i => Var[ob h σ (Rs h) (d i) (κ i) (ν i) sq_r (e i) 0; (μ i).prod (seqL (NL (E i)))]) atTop (𝓝 V₂)) := by
  obtain ⟨h1, h10, C₀, C₀0, HS⟩ := PaperRefresh.setup hγ hr
  obtain ⟨h2, C₁, Rs, h20, HR, HC⟩ := PaperRefresh.core hγ hr
  obtain ⟨h3, h30, h32, HF⟩ := PaperRefresh.fixed_ok hr (by linarith : 0 < γn + γr) h20 HR
  obtain ⟨h4, h40, HU⟩ := PaperRefresh.orbit_unique hγ hr
  obtain ⟨h5, h50, HP⟩ := PaperRefresh.pair_e hγ hr
  refine ⟨min h1 (min h3 (min h4 h5)), C₀, Rs, by positivity, C₀0, fun h σ T S hh => ?_⟩
  simp only [le_min_iff] at hh
  obtain ⟨hh1, hh3, hh4, hh5⟩ := hh
  have hh2 := hh3.trans h32
  obtain ⟨R, SR, R1⟩ := HS h σ T S hh1
  -- the two radii agree
  have eR : R = Rs h := by
    obtain ⟨N, ν, μ, pμ, sq, -⟩ := RadiusRadial.exists_chains S.h0 S.hσ S.hT
    obtain ⟨N', c⟩ := HC h σ T S hh2 _ ν μ sq
    exact HU h σ T S hh4 _ _ SR.hR.le c.R0.le SR.fix c.fix
  subst eR
  obtain ⟨hJ, r, b, st, hS⟩ := HF h σ T S hh3
  refine ⟨SR, R1, fun R' h1 h2 => HU h σ T S hh4 _ _ h1 SR.hR.le h2 SR.fix, r, b, st, hS, fun CM => ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℕ → (Fin 2 → ℝ) × (ℕ → Fin 2 → ℝ) → ℝ, X = fun k p =>
    LinChain.run (M h σ T (Rs h)) (N h σ T (Rs h) 1) wseq p.1 p.2 k 0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → F2 × (ℕ → F2) → ℝ, Y = fun k p => run (G (opL (JJ h σ T (Rs h)))) p.1 p.2 k 0 := ⟨_, rfl⟩
  have mX : ∀ k, Measurable (X k) := fun k => by
    rw [hX]; simp only [CoordLangevin.run_lin]
    exact ((measurable_pi_apply 0).comp (measurable_run CoordChain.measurable_nx k)).pow_const 2
  have mz : Measurable fun z : F2 => z 0 := by fun_prop
  have mY : ∀ k, Measurable (Y k) := fun k => by rw [hY]; exact mz.comp (measurable_run (G_meas _) k)
  have cX : ∀ k, corr ((LinearLaw.block ℝ (root (Rs h))).prod (seqL γ2)) (X 0) (X k) =
      acf (seqL γ2) wseq h σ T (Rs h) (fun x => x ^ 2) k := fun k => by rw [hX]; rfl
  have cY : ∀ k, corr ((gk b).prod (seqL (gk (NN h σ T (Rs h))))) (Y 0) (Y k) = RadiusLinPath.rho (JJ h σ T (Rs h)) (b * bᵀ) k := fun k => by
    rw [hY]; exact corr_lin st hS k
  have x1 : Var[X 0; (LinearLaw.block ℝ (root (Rs h))).prod (seqL γ2)] ≠ 0 := var_ne (by
    have rs := root_sq SR.hR
    have st := LimitLinear.stationary SR.h0 SR.hR SR.hσ SR.hT SR.fix
    rw [← rs] at st
    rw [hX, (LinChainCorr.corr_chain CoordLangevin.noise_seq SR.hR zero_le_one rs st 0).2]; simp)
  have y1 : Var[Y 0; (gk b).prod (seqL (gk (NN h σ T (Rs h))))] ≠ 0 := var_ne (by
    rw [cY, RadiusLinPath.rho, pow_zero, one_mul, div_self hS.ne'])
  refine ⟨_, _, lt_of_le_of_ne (variance_nonneg _ _) x1.symm, lt_of_le_of_ne (variance_nonneg _ _) y1.symm, ?_⟩
  intro E _ _ _ _ _ d κ ν μ e s k
  have := s.prob
  constructor
  · rw [← cX]
    refine conv SR CM sq_e_meas sq_e_le sq_e_four mX x1 s k ?_
    rw [hX]
    exact HP h σ T S hh5 (Rs h) SR.hR SR.fix E d κ ν μ e s k
  · rw [← cY]
    refine conv SR CM sq_r_meas sq_r_le sq_r_four mY y1 s k ?_
    have fin : ∀ i, ((Module.finrank ℝ (E i) : ℕ) : ℝ) = d i ^ 2 := fun i => (s.par i).hD.symm
    have de : ∀ i, d i = dm (E i) := fun i => by rw [dm, fin, sqrt_sq (s.par i).hd]
    have ke : ∀ i, κ i = kp (E i) := fun i => by rw [kp, fin, (s.par i).hκ]
    have sq : NfxConc.Seq h σ T E ν μ := by
      refine ⟨?_, fun i => (s.par i).hν, ?_, .of_forall fun i => ⟨s.prob i, ?_⟩⟩
      · refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
        simp only [fin]
        exact (tendsto_pow_atTop two_ne_zero).comp s.dim
      · simp only [fin]; exact s.refr
      · have := s.stat i
        rw [ke i] at this
        change Stationary h σ (dm (E i)) (kp (E i)) (ν i) (μ i)
        rw [← de i]; exact this
    obtain ⟨N, c⟩ := HC h σ T S hh2 E ν μ sq
    refine (tendsto_add_atTop_iff_nat N).mp ?_
    rw [hY]
    refine (pair_dim c hJ st k).congr fun i => ?_
    rw [← de, ← ke]
    have z : ∀ x : E (i + N) × Dir (E (i + N)), zR (d (i + N)) (Rs h) x = sq_r (yy (d (i + N)) (Rs h) (e (i + N)) x) := fun x => by
      change _ = 2 * (d (i + N) * (‖x.1‖ ^ 2 - Rs h) / 2)
      rw [zR]; ring
    simp only [z]
    rfl

end squares

/-! ### The autocorrelation times at a fixed step -/

section times

open Matrix
open Sampler NoisyStep StepMoments StepDrift Existence CoordPath CoordNoisy LangevinLimit IatPath IatNear IatLag ObsState ObsErg ObsTimes
  ObsLim ObsCommon RadiusOscLaw RadiusRadial ObsMain
open CoordChain (γ2)
open CoordLangevin (wseq)
open Langevin (corr)

variable {γn γr : ℝ}

/-- **The autocorrelation times of `x₁²` and `|x|²` at a fixed step** converge to those of the limit chains. -/
theorem observable_times (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ (h₀ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ 0 ≤ C₀ ∧
    ∀ h σ T, Scaled γn γr h σ T → h ≤ h₀ → Setup h σ T (Rs h) ∧ |Rs h - 1| ≤ C₀ * h ∧
      (∀ R', 0 ≤ R' → Fl h σ T (R', 0) = (R', 0) → R' = Rs h) ∧
      -- (i)
      (∀ p : ℕ, p ≠ 0 → Erg h σ T (Rs h) p) ∧
      -- (ii)
      Times h σ T (fun E _ _ => fE (E := E)) (fun _ => 1) (acf (seqL γ2) wseq h σ T (Rs h) fun x => x ^ 2) ∧
      ∃ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), St h σ T (Rs h) b ∧ 0 < (b * bᵀ) 0 0 ∧
        Times h σ T (fun E _ _ => fR (E := E)) (fun d => d ^ 2) (RadiusLinPath.rho (JJ h σ T (Rs h)) (b * bᵀ)) := by
  obtain ⟨h1, C₀, Rs, h10, C00, H⟩ := PaperRefresh.seq_limits hγ hr
  obtain ⟨h2, h20, Hc⟩ := PaperRefresh.cb_ne hγ hr C₀
  refine ⟨min h1 h2, C₀, Rs, lt_min h10 h20, C00, fun h σ T S hh => ?_⟩
  obtain ⟨SR, hR, uni, r, b, st, pos, L⟩ := H h σ T S (hh.trans (min_le_left _ _))
  have HC : Common h σ T (Rs h) := common_all SR (Hc h σ T (Rs h) S (hh.trans (min_le_right _ _)) SR.hR hR)
  obtain ⟨V₁, V₂, V10, V20, K⟩ := L HC
  refine ⟨SR, hR, uni, fun p hp => erg_of SR HC hp, ?_, r, b, st, pos, ?_⟩
  · have := times_of SR HC sq_e_meas sq_e_le V10 (fun E _ _ _ _ _ d κ ν μ e s k => (K E d κ ν μ e s k).1)
      (g := fun E _ _ => fE (E := E)) (a := fun _ => 1) (b := fun _ => 0) (fun _ _ => one_pos) (fun E _ _ d e s => by
        rw [one_mul, add_zero]; rfl)
    simpa only [one_pow] using this
  · exact times_of SR HC sq_r_meas sq_r_le V20 (fun E _ _ _ _ _ d κ ν μ e s k => (K E d κ ν μ e s k).2)
      (g := fun E _ _ => fR (E := E)) (a := fun d => d) (b := fun d => -(d * Rs h)) (fun _ hd => hd) (fun E _ _ d e s => by
        change 2 * (d * (‖s.1‖ ^ 2 - Rs h) / 2) = d * ‖s.1‖ ^ 2 + -(d * Rs h); ring)

end times

section coordinate

open Matrix
open Sampler NoisyStep StepMoments StepDrift LimitLinear CoordPath CoordNoisy IatPath IatNear IatLag LangevinLimit RadiusCorr ObsState ObsErg
  ObsTimes ObsLim ObsCommon ObsMain ObsCost ObsAll
open CoordChain (nx γ2)
open CoordLangevin (wseq)
open Langevin (corr)

variable {γn γr : ℝ}

/-- **`x·e` at two times.** -/
theorem pair_x (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 → ∀ R, 0 < R →
    Fl h σ T (R, 0) = (R, 0) →
    ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
      [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i)))
      [∀ i, IsProbabilityMeasure (μ i)] (e : ∀ i, E i), Sq h σ T E d κ ν μ e → ∀ k : ℕ,
        Tendsto (fun i => pairL ((μ i).prod (seqL (NL (E i)))) (ob h σ R (d i) (κ i) (ν i) co_e (e i) 0)
          (ob h σ R (d i) (κ i) (ν i) co_e (e i) k)) atTop
          (𝓝 (pairL ((LinearLaw.block ℝ (root R)).prod (seqL γ2))
            (fun p => LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 0 0)
            fun p => LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 k 0)) := by
  obtain ⟨h0, h00, H⟩ := PaperRefresh.coordinates hγ hr
  refine ⟨h0, h00, fun h σ T S hh R R0 fix E _ _ _ _ _ d κ ν μ _ e s k => ?_⟩
  have orth : ∀ i, Orthonormal ℝ fun _ : Fin 1 => e i := fun i => ⟨fun _ => s.unit i, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
  have t := H h σ T S hh R R0 fix 1 E d κ ν (fun i => 1) μ ⟨s.prob, s.par, fun i => CoordNoise.nrm_one, s.dim, s.refr, s.stat⟩ 1
    (fun i _ => e i) (fun i _ => e i) orth orth (fun _ _ => 1) (fun _ => 1) (fun i j => by simp [ContinuousLinearMap.one_def])
    (fun j => tendsto_const_nhds) (fun _ => LinearLaw.block ℝ (root R)) (fun _ => (stationary_iff S R0 fix _).mpr rfl) 2 ![0, k]
  let g' : (Fin 2 → Fin 2 → ℝ) → ℝ × ℝ := fun x => (x 0 0, x 1 0)
  have cg' : Continuous g' := by fun_prop
  let g : (Fin 1 → Fin 2 → Fin 2 → ℝ) → ℝ × ℝ := fun x => g' (x 0)
  have cg : Continuous g := by fun_prop
  have t' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t cg
  have mr : ∀ i, Measurable fun (p : (E i × Dir (E i)) × (ℕ → E i × E i)) (_ : Fin 1) (q : Fin 2) =>
      CoordStep.co (d i) (e i) (run (Φ h σ (d i) (κ i) (ν i)) p.1 p.2 (![0, k] q)) := fun i =>
    measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun q => CoordMoment.measurable_co.comp (measurable_run measurable_Φ _)
  have e0 : ∀ i, (jointAt (CoordDrift.stepK h σ (d i) (κ i) (ν i) 1) (fun _ : Fin 1 => CoordStep.co (d i) (e i)) (NL (E i)) (μ i) ![0, k]).map g =
      pairL ((μ i).prod (seqL (NL (E i)))) (ob h σ R (d i) (κ i) (ν i) co_e (e i) 0) (ob h σ R (d i) (κ i) (ν i) co_e (e i) k) := fun i =>
    ProbabilityMeasure.toMeasure_injective (Measure.map_map cg.measurable (mr i))
  have mn : Measurable fun (p : (Fin 2 → ℝ) × (ℕ → Fin 2 → ℝ)) (q : Fin 2) => run (nx h σ T R 1) p.1 p.2 (![0, k] q) :=
    measurable_pi_iff.mpr fun q => measurable_run CoordChain.measurable_nx _
  have e1 : (ProbabilityMeasure.pi fun _ : Fin 1 => lawAt (nx h σ T R 1) γ2 (LinearLaw.block ℝ (root R)) ![0, k]).map g =
      pairL ((LinearLaw.block ℝ (root R)).prod (seqL γ2)) (fun p => LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 0 0)
        fun p => LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 k 0 := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    change (Measure.pi fun _ : Fin 1 => (lawAt (nx h σ T R 1) γ2 (LinearLaw.block ℝ (root R)) ![0, k] :
      Measure (Fin 2 → Fin 2 → ℝ))).map (g' ∘ Function.eval 0) = _
    rw [← Measure.map_map cg'.measurable (measurable_pi_apply 0), (measurePreserving_eval (fun _ : Fin 1 =>
      (lawAt (nx h σ T R 1) γ2 (LinearLaw.block ℝ (root R)) ![0, k] : Measure (Fin 2 → Fin 2 → ℝ))) 0).map_eq]
    change (((LinearLaw.block ℝ (root R)).prod (seqL γ2)).map fun p (q : Fin 2) => run (nx h σ T R 1) p.1 p.2 (![0, k] q)).map g' =
      ((LinearLaw.block ℝ (root R)).prod (seqL γ2)).map _
    rw [Measure.map_map cg'.measurable mn]
    congr 1
    funext p
    simp only [Function.comp_apply, g', CoordLangevin.run_lin]
    rfl
  rw [e1] at t'
  exact t'.congr e0

/-- **The autocorrelation time of `x₁` at a fixed step.** -/
theorem coordinate_times (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ (h₀ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ 0 ≤ C₀ ∧
    ∀ h σ T, Scaled γn γr h σ T → h ≤ h₀ → Setup h σ T (Rs h) ∧ |Rs h - 1| ≤ C₀ * h ∧
      Times h σ T (fun E _ _ => fX (E := E)) (fun _ => 1) (acf (seqL γ2) wseq h σ T (Rs h) fun x => x) := by
  obtain ⟨h1, C₀, Rs, h10, C00, H⟩ := PaperRefresh.observable_times hγ hr
  obtain ⟨h2, h20, Hc⟩ := PaperRefresh.cb_ne hγ hr C₀
  obtain ⟨h3, h30, HP⟩ := PaperRefresh.pair_x hγ hr
  refine ⟨min h1 (min h2 h3), C₀, Rs, lt_min h10 (lt_min h20 h30), C00, fun h σ T S hh => ?_⟩
  simp only [le_min_iff] at hh
  obtain ⟨hh1, hh2, hh3⟩ := hh
  obtain ⟨SR, hR, -⟩ := H h σ T S hh1
  have HC : Common h σ T (Rs h) := common_all SR (Hc h σ T (Rs h) S hh2 SR.hR hR)
  refine ⟨SR, hR, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℕ → (Fin 2 → ℝ) × (ℕ → Fin 2 → ℝ) → ℝ, X = fun k p =>
    LinChain.run (M h σ T (Rs h)) (N h σ T (Rs h) 1) wseq p.1 p.2 k 0 := ⟨_, rfl⟩
  have mX : ∀ k, Measurable (X k) := fun k => by
    rw [hX]; simp only [CoordLangevin.run_lin]
    exact (measurable_pi_apply 0).comp (measurable_run CoordChain.measurable_nx k)
  have cX : ∀ k, corr ((LinearLaw.block ℝ (root (Rs h))).prod (seqL γ2)) (X 0) (X k) =
      acf (seqL γ2) wseq h σ T (Rs h) (fun x => x) k := fun k => by rw [hX]; rfl
  have x1 : Var[X 0; (LinearLaw.block ℝ (root (Rs h))).prod (seqL γ2)] ≠ 0 := var_ne (by
    have rs := root_sq SR.hR
    have st := LimitLinear.stationary SR.h0 SR.hR SR.hσ SR.hT SR.fix
    rw [← rs] at st
    rw [hX, (LinChainCorr.corr_chain CoordLangevin.noise_seq SR.hR zero_le_one rs st 0).1]; simp)
  have K : ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
      [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i))) (e : ∀ i, E i),
      Sq h σ T E d κ ν μ e → ∀ k,
        Tendsto (fun i => ac h σ (Rs h) (d i) (κ i) (ν i) co_e (μ i) (e i) k) atTop (𝓝 (acf (seqL γ2) wseq h σ T (Rs h) (fun x => x) k)) ∧
          Tendsto (fun i => Var[ob h σ (Rs h) (d i) (κ i) (ν i) co_e (e i) 0; (μ i).prod (seqL (NL (E i)))]) atTop
            (𝓝 Var[X 0; (LinearLaw.block ℝ (root (Rs h))).prod (seqL γ2)]) := by
    intro E _ _ _ _ _ d κ ν μ e s k
    have := s.prob
    rw [← cX]
    refine conv SR HC co_e_meas co_e_le co_e_four mX x1 s k ?_
    rw [hX]
    exact HP h σ T S hh3 (Rs h) SR.hR SR.fix E d κ ν μ e s k
  have := times_of SR HC co_e_meas co_e_le (lt_of_le_of_ne (variance_nonneg _ _) x1.symm) K
    (g := fun E _ _ => fX (E := E)) (a := fun _ => 1) (b := fun _ => 0) (fun _ _ => one_pos) (fun E _ _ d e s => by
      rw [one_mul, add_zero]; rfl)
  simpa only [one_pow] using this

theorem lim_x (hγ : 0 < γn) (hr : 0 ≤ γr) (C₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ T R, Scaled γn γr h σ T → h ≤ h1 →
    0 < R → |R - 1| ≤ C₀ * h → Fl h σ T (R, 0) = (R, 0) →
      |h * iat (acf (seqL γ2) wseq h σ T R fun x => x) - 2 * (γn + γr)| ≤ ε := by
  by_contra hc
  push Not at hc
  choose h σ T R S hh R0 R1 F big using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  have hl : Tendsto h atTop (𝓝 0) :=
    squeeze_zero (fun n => (S n).h0.le) hh tendsto_one_div_add_atTop_nhds_zero_nat
  have Rl : Tendsto R atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => R1 n) ?_)
    simpa using hl.const_mul C₀
  have Rg : Regime γn γr h σ T R := regime_of hr S hl R0 Rl
  have lim := (PaperRefresh.discrete_times Rg (by linarith) F CoordLangevin.noise_seq).2.1
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp lim) ε hε
  have := hn n le_rfl
  rw [Real.dist_eq] at this
  exact absurd (big n) (not_lt.mpr this.le)

end coordinate

/-! ### The limits `h → 0` -/

section small

open Matrix
open Sampler NoisyStep StepMoments StepDrift Existence CoordPath CoordNoisy LangevinLimit IatPath IatNear IatLag ObsState ObsErg ObsTimes
  ObsLim ObsMain RadiusOscLaw RadiusRadial ObsAll
open CoordChain (γ2)
open CoordLangevin (wseq)

variable {γn γr : ℝ}

theorem lim_e (hγ : 0 < γn) (hr : 0 ≤ γr) (C₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ T R, Scaled γn γr h σ T → h ≤ h1 →
    0 < R → |R - 1| ≤ C₀ * h → Fl h σ T (R, 0) = (R, 0) →
      |h * iat (acf (seqL γ2) wseq h σ T R fun x => x ^ 2) - (1 + (γn + γr) ^ 2) / (γn + γr)| ≤ ε := by
  by_contra hc
  push Not at hc
  choose h σ T R S hh R0 R1 F big using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  have hl : Tendsto h atTop (𝓝 0) :=
    squeeze_zero (fun n => (S n).h0.le) hh tendsto_one_div_add_atTop_nhds_zero_nat
  have Rl : Tendsto R atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => R1 n) ?_)
    simpa using hl.const_mul C₀
  have Rg : Regime γn γr h σ T R := regime_of hr S hl R0 Rl
  have lim := (PaperRefresh.discrete_times Rg (by linarith) F CoordLangevin.noise_seq).2.2
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp lim) ε hε
  have := hn n le_rfl
  rw [Real.dist_eq] at this
  exact absurd (big n) (not_lt.mpr this.le)

theorem lim_r (hγ : 0 < γn) (hr : 0 ≤ γr) (C₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ T R, Scaled γn γr h σ T → h ≤ h1 →
    0 < R → |R - 1| ≤ C₀ * h → ∀ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), St h σ T R b → 0 < (b * bᵀ) 0 0 →
      Summable (RadiusLinPath.rho (JJ h σ T R) (b * bᵀ)) →
        |h * iat (RadiusLinPath.rho (JJ h σ T R) (b * bᵀ)) - (γn + γr)| ≤ ε := by
  by_contra hc
  push Not at hc
  choose h σ T R S hh R0 R1 r b st pos sm big using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  have hl : Tendsto h atTop (𝓝 0) :=
    squeeze_zero (fun n => (S n).h0.le) hh tendsto_one_div_add_atTop_nhds_zero_nat
  have Rl : Tendsto R atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => R1 n) ?_)
    simpa using hl.const_mul C₀
  have Rg : Regime γn γr h σ T R := regime_of hr S hl R0 Rl
  have lim := PaperRefresh.time_lim Rg (by linarith) (S := fun j => b j * (b j)ᵀ)
    (fun j => by rw [transpose_mul, transpose_transpose]) st
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp lim) ε hε
  have := hn n le_rfl
  rw [Real.dist_eq] at this
  have e : iat (RadiusLinPath.rho (JJ (h n) (σ n) (T n) (R n)) (b n * (b n)ᵀ)) =
      2 * ∑' k, RadiusLinPath.rho (JJ (h n) (σ n) (T n) (R n)) (b n * (b n)ᵀ) k - 1 := by
    rw [(sm n).tsum_eq_zero_add]
    have : RadiusLinPath.rho (JJ (h n) (σ n) (T n) (R n)) (b n * (b n)ᵀ) 0 = 1 := by
      rw [RadiusLinPath.rho, pow_zero, one_mul, div_self (pos n).ne']
    rw [this, iat]; ring
  have b := big n
  rw [e] at b
  exact absurd b (not_lt.mpr this.le)

/-- From an autocorrelation time in steps to the time `n h`. -/
theorem in_time {h t t₀ L ε : ℝ} (h0 : 0 < h) (h1 : |t - t₀| ≤ ε / 2 / h) (h2 : |h * t₀ - L| ≤ ε / 2) : |h * t - L| ≤ ε := by
  have b1 : |h * (t - t₀)| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos h0]
    calc h * |t - t₀| ≤ h * (ε / 2 / h) := mul_le_mul_of_nonneg_left h1 h0.le
      _ = ε / 2 := by field_simp
  have e : h * t - L = h * (t - t₀) + (h * t₀ - L) := by ring
  rw [e]
  linarith [abs_add_le (h * (t - t₀)) (h * t₀ - L)]

/-- **The autocorrelation times for `D → ∞` and then `h → 0`**, under every stationary distribution. The autocorrelations are absolutely summable, and with
`γ = γ_n + γ_r` the integrated autocorrelation times in the time `n h` are close to `2 γ` for `x₁`, to `(1 + γ²)/γ` for `x₁²` and to `γ` for `|x|²`. -/
theorem all_times (hγ : 0 < γn) (hr : 0 ≤ γr) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h1 →
    ∃ D₀ : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → ν ^ 2 * d ^ 2 = T → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
        Stationary h σ d κ ν μ → ∀ e : E, ‖e‖ = 1 →
          (Summable (fun k => |cor h σ d κ ν μ (fX d e) k|) ∧ |h * iat (cor h σ d κ ν μ (fX d e)) - 2 * (γn + γr)| ≤ ε) ∧
          (Summable (fun k => |cor h σ d κ ν μ (fE d e) k|) ∧
            |h * iat (cor h σ d κ ν μ (fE d e)) - (1 + (γn + γr) ^ 2) / (γn + γr)| ≤ ε) ∧
          Summable (fun k => |cor h σ d κ ν μ (fR d e) k|) ∧ |h * iat (cor h σ d κ ν μ (fR d e)) - (γn + γr)| ≤ ε := by
  have e2 := half_pos hε
  obtain ⟨h₀, C₀, Rs, h00, C00, H⟩ := PaperRefresh.observable_times hγ hr
  obtain ⟨h₀', C₀', Rs', h00', C00', H'⟩ := PaperRefresh.coordinate_times hγ hr
  obtain ⟨h1, h10, Hx⟩ := PaperRefresh.lim_x hγ hr C₀' e2
  obtain ⟨h2, h20, He⟩ := PaperRefresh.lim_e hγ hr C₀ e2
  obtain ⟨h3, h30, Hr⟩ := PaperRefresh.lim_r hγ hr C₀ e2
  refine ⟨min (min h₀ h₀') (min h1 (min h2 h3)), by positivity, fun h σ T S hh => ?_⟩
  simp only [le_min_iff] at hh
  obtain ⟨⟨a0, a0'⟩, a1, a2, a3⟩ := hh
  obtain ⟨SR, hR, -, -, ⟨C₁, θ₁, D₁, δ₁, _, -, θ10, θ11, δ10, -, -, B1, T1⟩, r, b, st, pos, ⟨C₂, θ₂, D₂, δ₂, _, -, θ20, θ21, δ20, -, rb, B2, T2⟩⟩ :=
    H h σ T S a0
  obtain ⟨SR', hR', ⟨C₃, θ₃, D₃, δ₃, _, -, θ30, θ31, δ30, -, -, B3, T3⟩⟩ := H' h σ T S a0'
  have sm : Summable (RadiusLinPath.rho (JJ h σ T (Rs h)) (b * bᵀ)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one θ20.le θ21).mul_left C₂) rb
  have l3 := Hx h σ T (Rs' h) S a1 SR'.hR hR' SR'.fix
  have l1 := He h σ T (Rs h) S a2 SR.hR hR SR.fix
  have l2 := Hr h σ T (Rs h) S a3 SR.hR hR r b st pos sm
  have pp : 0 < ε / 2 / h := div_pos e2 S.h0
  obtain ⟨E₁, η₁, η10, K1⟩ := T1 _ pp
  obtain ⟨E₂, η₂, η20, K2⟩ := T2 _ pp
  obtain ⟨E₃, η₃, η30, K3⟩ := T3 _ pp
  refine ⟨max (max D₁ E₁) (max (max D₂ E₂) (max D₃ E₃)), ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hν μ pμ hμ e he
  simp only [max_le_iff] at hd
  obtain ⟨⟨d1, d1'⟩, ⟨d2, d2'⟩, d3, d3'⟩ := hd
  have z : ∀ {δ : ℝ}, 0 < δ → |ν ^ 2 * d ^ 2 - T| ≤ δ := fun hδ => by rw [hν, sub_self, abs_zero]; exact hδ.le
  have sums : ∀ {ρ : ℕ → ℝ} {C θ : ℝ}, 0 < θ → θ < 1 → (∀ k, |ρ k| ≤ C * θ ^ k) → Summable fun k => |ρ k| := fun h0 h1 hb =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb ((summable_geometric_of_lt_one h0.le h1).mul_left _)
  exact ⟨⟨sums θ30 θ31 (B3 E d κ ν P d3 (z δ30) μ pμ hμ e he).2.2.1, in_time S.h0 (K3 E d κ ν P d3' (z η30) μ pμ hμ e he) l3⟩,
    ⟨sums θ10 θ11 (B1 E d κ ν P d1 (z δ10) μ pμ hμ e he).2.2.1, in_time S.h0 (K1 E d κ ν P d1' (z η10) μ pμ hμ e he) l1⟩,
    sums θ20 θ21 (B2 E d κ ν P d2 (z δ20) μ pμ hμ e he).2.2.1, in_time S.h0 (K2 E d κ ν P d2' (z η20) μ pμ hμ e he) l2⟩

end small

end RTS.Paper.RayTracer.PaperRefresh
