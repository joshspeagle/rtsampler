import RTS.Paper.RayTracer.SmallStepLimit

/-!
# The coordinates for `D → ∞`, for the refresh of the paper

This file contains steps of the proofs of Proposition 5(ii), Proposition 6 and Proposition 8, and a reader of the statements can skip it.

These are the theorems of the archive on the concentration of the stationary distributions and on the limits of the coordinates (`AnisotropicConcentration`,
`CoordinatesNoFullRefresh` and `CoordinatesToLangevin`) for the refresh of the paper. The proofs are those of the archive. They use the refresh only through
`halving` (file `OrbitAttracts.lean`) and through the limits `h → 0` (file `SmallStepLimit.lean`).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace RTS.Paper.RayTracer.PaperRefresh

/-! ### Concentration of the stationary distributions -/

section concentration

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift AdaptedDistance LimitMap CoordNoise CoordPath CoordDrift CoordConcentration

/-- **Concentration for anisotropic noise** (`ass:C`(iii), scalars). One `h₀` and one limit `R_σ` serve every `K`, and for each
bound `c` on `‖K‖²` one set of constants serves every dimension, every `K` and every stationary distribution. -/
theorem concentration {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) :
    ∃ h0, 0 < h0 ∧ ∃ C₀, 0 ≤ C₀ ∧ ∀ h σ T : ℝ, 0 < h → h ≤ h0 → 0 < σ → σ ^ 2 * h = 2 * γn → 0 ≤ T →
      T = 2 * γr * h → ∃ Rs, 0 < Rs ∧ |Rs - 1| ≤ C₀ * h ∧ Fl h σ T (Rs, 0) = (Rs, 0) ∧ ∀ c : ℝ,
      -- a stationary distribution exists
      (∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → D₀ ≤ d →
          ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stat (stepK h σ d κ ν K) (NL E) μ) ∧
      -- exponential moments of `|x|/√D`
      (∀ t : ℝ, 0 < t → ∃ B D₀ : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν →
          Nrm K c → D₀ ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stat (stepK h σ d κ ν K) (NL E) μ →
            ∫⁻ s, ENNReal.ofReal (exp (t * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal B) ∧
      -- the rate in `L^p`
      (∀ p : ℕ, p ≠ 0 → ∃ Cp, 0 ≤ Cp ∧ ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E]
        [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → D₀ ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
          Stat (stepK h σ d κ ν K) (NL E) μ → ∫⁻ s, ENNReal.ofReal (dist (obs s) (Rs, 0) ^ p) ∂μ ≤
            ENNReal.ofReal (Cp * (1 / d + |ν ^ 2 * d ^ 2 - T|) ^ p)) ∧
      -- the probability of a fixed deviation
      (∀ p : ℕ, p ≠ 0 → ∀ η : ℝ, 0 < η → ∃ Cp, 0 ≤ Cp ∧ ∃ D₀, ∃ δ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E]
        [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ →
          ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stat (stepK h σ d κ ν K) (NL E) μ →
            μ {s | η ≤ dist (obs s) (Rs, 0)} ≤ ENNReal.ofReal (Cp * (1 / d) ^ p)) := by
  obtain ⟨h0, h00, C₀, C00, H⟩ := PaperRefresh.halving hγ hr
  refine ⟨h0, h00, C₀, C00, fun h σ T hh hh0 hσ hσγ hT hTγ => ?_⟩
  obtain ⟨Rs, R0, R1, fix, hc⟩ := H h σ T hh hh0 hσ hσγ hT hTγ
  refine ⟨Rs, R0, R1, fix, fun c => ⟨exists_stationary hh hσ hT c, fun t ht => ?_, fun p hp => ?_, fun p hp η hη => ?_⟩⟩
  · obtain ⟨rs, -, EM⟩ := exp_moment hh hσ hT c
    have p := θT_pos hT
    refine ⟨3 * exp (t * rs), max (D1 T c) (t / (θT T / (4 * h))), ?_⟩
    intro E _ _ _ _ _ d κ ν K P hK hd μ _ hμ
    refine fixed_moment ht.le ?_ (EM E d κ ν K P hK ((le_max_left _ _).trans hd) μ inferInstance hμ)
    have := (le_max_right _ _).trans hd
    rwa [div_le_iff₀' (by positivity)] at this
  · obtain ⟨Cp, Cp0, D₀, HR⟩ := rate hh hσ hT hc c hp
    refine ⟨2 ^ p * (Cp + Cp ^ p), by positivity, D₀, ?_⟩
    intro E _ _ _ _ _ d κ ν K P hK hd μ _ hμ
    exact moment_of_excess (fun s => dist_nonneg) Cp0 (by linarith [P.d4]) (abs_nonneg _) p
      (HR E d κ ν K P hK hd μ inferInstance hμ)
  · obtain ⟨Cp, Cp0, D₀, HR⟩ := rate hh hσ hT hc c hp
    refine ⟨Cp * (2 / η) ^ p, by positivity, D₀, η / (2 * (Cp + 1)), by positivity, ?_⟩
    intro E _ _ _ _ _ d κ ν K P hK hd hδ μ _ hμ
    refine prob_of_excess (measurable_obs.dist measurable_const) Cp0 (by linarith [P.d4]) hη ?_ p
      (HR E d κ ν K P hK hd μ inferInstance hμ)
    calc Cp * |ν ^ 2 * d ^ 2 - T| ≤ (Cp + 1) * (η / (2 * (Cp + 1))) := by gcongr; linarith
      _ = η / 2 := by field_simp

end concentration

/-! ### The coordinates for `D → ∞` at a fixed step -/

section coordinates

open Matrix
open Sampler NoisyStep StepMoments StepDrift CoordNoise CoordProb CoordPath CoordWeak CoordInput CoordDrift CoordConcentration
  LimitLinear CoordStable CoordStep CoordMoment CoordChain CoordNoisy

variable {γn γr : ℝ}

/-- The limit map has one fixed point on `Q = 0`, the noisy circular orbit. -/
theorem orbit_unique (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 → ∀ R R' : ℝ, 0 ≤ R →
    0 ≤ R' →
    Fl h σ T (R, 0) = (R, 0) → Fl h σ T (R', 0) = (R', 0) → R = R' := by
  obtain ⟨h0, h00, C, -, H⟩ := PaperRefresh.halving hγ hr
  refine ⟨h0, h00, fun h σ T S hh R R' R0 R0' hR hR' => ?_⟩
  obtain ⟨Rs, -, -, -, hc⟩ := H h σ T S.h0 hh S.hσ S.noise S.hT S.refresh
  have key : ∀ R : ℝ, 0 ≤ R → Fl h σ T (R, 0) = (R, 0) → R = Rs := fun R R0 hR => by
    obtain ⟨n, -, hn⟩ := hc R
    have k := hn (R, 0) ⟨by simpa using R0, le_rfl⟩
    rw [Function.iterate_fixed hR] at k
    have : dist ((R, 0) : ℝ × ℝ) (Rs, 0) = 0 := le_antisymm (by linarith) dist_nonneg
    exact congrArg Prod.fst (dist_eq_zero.mp this)
  rw [key R R0 hR, key R' R0' hR']

/-- **Concentration**, with the rate, existence and stability statements around it, for `0 < h ≤ h₀(γₙ, γᵣ)`. One set of constants
serves all dimensions, all noise matrices with `tr K Kᵀ = D` and `‖K‖² ≤ c`, all stationary distributions and all directions `e`. -/
theorem concentrates (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∃ C₀, 0 ≤ C₀ ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 →
    (∃ R, 0 < R ∧ Fl h σ T (R, 0) = (R, 0)) ∧ ∀ R, 0 < R → Fl h σ T (R, 0) = (R, 0) → |R - 1| ≤ C₀ * h ∧
      -- the limit linear chain is stable
      (∀ z ∈ spectrum ℂ ((M h σ T R).map ((↑) : ℝ → ℂ)), ‖z‖ < 1) ∧ ∀ c : ℝ,
      -- a stationary distribution exists
      (∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
        [BorelSpace E]
        (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → D₀ ≤ d →
          ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stat (stepK h σ d κ ν K) (NL E) μ) ∧
      -- the midpoint scalars concentrate at `(R + h²/4, h/2)`
      (∀ p : ℕ, p ≠ 0 → ∃ Cp, 0 ≤ Cp ∧ ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → D₀ ≤ d →
          ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stat (stepK h σ d κ ν K) (NL E) μ →
            ∫⁻ s, ENNReal.ofReal (dist (mobs h s) (R + h ^ 2 / 4, h / 2) ^ p) ∂μ ≤
              ENNReal.ofReal (Cp * (1 / d + |ν ^ 2 * d ^ 2 - T|) ^ p)) ∧
      -- second moments of the coordinates
      (∃ B, 0 ≤ B ∧ ∃ D₀, ∃ δ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → D₀ ≤ d →
          |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stat (stepK h σ d κ ν K) (NL E) μ →
            ∀ e : E, ‖e‖ = 1 → ∫⁻ s, ENNReal.ofReal (‖co d e s‖ ^ 2) ∂μ ≤ ENNReal.ofReal B) ∧
      -- the form used for sequences
      (∃ B, 0 ≤ B ∧ ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
        [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ)
        (K : ∀ i, E i →L[ℝ] E i) (μ : ∀ i, Measure (E i × Dir (E i))), Chains h σ T c E d κ ν K μ → Conc R B d μ) := by
  obtain ⟨h1, h10, C₀, C00, H⟩ := PaperRefresh.concentration hγ hr
  obtain ⟨h2, h20, U⟩ := PaperRefresh.orbit_unique hγ hr
  refine ⟨min h1 h2, lt_min h10 h20, C₀, C00, fun h σ T S hh => ?_⟩
  obtain ⟨Rs, R0, R1, fix, H⟩ := H h σ T S.h0 (hh.trans (min_le_left _ _)) S.hσ S.noise S.hT S.refresh
  refine ⟨⟨Rs, R0, fix⟩, fun R hR hF => ?_⟩
  obtain rfl : R = Rs := U h σ T S (hh.trans (min_le_right _ _)) R Rs hR.le R0.le hF fix
  refine ⟨R1, CoordStable.stable S.h0 R0 S.hσ S.hT fix, fun c => ?_⟩
  obtain ⟨ex, mom, rat, dev⟩ := H c
  obtain ⟨B1, D1, hB1⟩ := mom 1 one_pos
  obtain ⟨B, hB⟩ : ∃ B, B = 24 * exp 1 * max B1 0 := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have four : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E]
      (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → D1 ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
        Stat (stepK h σ d κ ν K) (NL E) μ → ∫⁻ s, ENNReal.ofReal ((1 + ‖s.1‖) ^ 4) ∂μ ≤ ENNReal.ofReal B := by
    intro E _ _ _ _ _ d κ ν K P hK hd μ hμ hs
    refine le_trans (lintegral_mono (g := fun s : E × Dir E => ENNReal.ofReal (24 * exp 1) * ENNReal.ofReal (exp (1 * ‖s.1‖)))
      fun s => ?_) ?_
    · beta_reduce
      rw [← ENNReal.ofReal_mul (by positivity), one_mul]
      exact ENNReal.ofReal_le_ofReal (four_le_exp (norm_nonneg _))
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hB, ENNReal.ofReal_mul (p := 24 * exp 1) (by positivity)]
      exact mul_le_mul_right ((hB1 E d κ ν K P hK hd μ hμ hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
  refine ⟨ex, fun p hp => ?_, ?_, B, B0, ?_⟩
  · obtain ⟨Cp, C0, D₀, hL⟩ := rat p hp
    refine ⟨(1 + h) ^ p * Cp, mul_nonneg (pow_nonneg (by linarith [S.h0]) _) C0, D₀, ?_⟩
    intro E _ _ _ _ _ d κ ν K P hK hd μ hμ hs
    have h1 : (0 : ℝ) ≤ 1 + h := by linarith [S.h0]
    refine le_trans (lintegral_mono (g := fun s : E × Dir E => ENNReal.ofReal ((1 + h) ^ p) *
      ENNReal.ofReal (dist (obs s) (R, 0) ^ p)) fun s => ?_) ?_
    · beta_reduce
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      have k := mobs_dist S.h0.le s R 0
      rw [mul_zero, add_zero, zero_add] at k
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg k p)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right (hL E d κ ν K P hK hd μ hμ hs) _
  · obtain ⟨η, η0, B₂, B20, H2⟩ := second_moment S.h0 S.hσ S.hT R0 fix c B0
    obtain ⟨C₁, C10, D2, δ, δ0, hdev⟩ := dev 6 (by norm_num) η η0
    obtain ⟨D3, H2⟩ := H2 C₁ C10
    refine ⟨B₂, B20, max D1 (max D2 D3), min η δ, lt_min η0 δ0, ?_⟩
    intro E _ _ _ _ _ d κ ν K P hK hd hν μ hμ hs e he
    have d1 := (le_max_left _ _).trans hd
    have d2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
    have d3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
    exact H2 E d κ ν K P hK d3 (hν.trans (min_le_left _ _)) μ hμ hs (four E d κ ν K P hK d1 μ hμ hs)
      (hdev E d κ ν K P hK d2 (hν.trans (min_le_right _ _)) μ hμ hs) e he
  · intro E _ _ _ _ _ d κ ν K μ C
    refine ⟨?_, fun η η0 => ?_⟩
    · filter_upwards [C.dim.eventually_ge_atTop D1] with i hi
      exact four (E i) (d i) (κ i) (ν i) (K i) (C.par i) (C.nrm i) hi (μ i) (C.prob i) (C.stat i)
    · obtain ⟨C₁, C10, D2, δ, δ0, hdev⟩ := dev 6 (by norm_num) η η0
      refine ⟨C₁, C10, ?_⟩
      filter_upwards [C.dim.eventually_ge_atTop D2, (Metric.tendsto_nhds.mp C.refresh) δ δ0] with i hi hν
      rw [Real.dist_eq] at hν
      exact hdev (E i) (d i) (κ i) (ν i) (K i) (C.par i) (C.nrm i) hi hν.le (μ i) (C.prob i) (C.stat i)

/-- **The coordinates for `D → ∞`.** Let `e i 0, …, e i (k-1)` be orthonormal with `Kᵀ e_j = s_j f_j` for an
orthonormal family `f` (for `K = C^(1/2)` with diagonal `C`, coordinate directions with `f = e` and `s_j² = C_jj`), and let
`s_j → s₀ j`. Then the joint distribution of the `k` coordinates `(x·e_j, √D u·e_j)` at any finitely many steps of the stationary chain
converges weakly, as `D → ∞`, to the distribution of independent stationary chains `e:limitchain` with noise factors `s₀ j`. -/
theorem coordinates (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 → ∀ R, 0 < R →
    Fl h σ T (R, 0) = (R, 0) → ∀ (c : ℝ) (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
      [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ)
      (K : ∀ i, E i →L[ℝ] E i) (μ : ∀ i, Measure (E i × Dir (E i))) [∀ i, IsProbabilityMeasure (μ i)],
        Chains h σ T c E d κ ν K μ →
      ∀ (k : ℕ) (e f : ∀ i, Fin k → E i), (∀ i, Orthonormal ℝ (e i)) → (∀ i, Orthonormal ℝ (f i)) →
      ∀ (s : ℕ → Fin k → ℝ) (s₀ : Fin k → ℝ), (∀ i j, (K i).adjoint (e i j) = s i j • f i j) →
      (∀ j, Tendsto (fun i => s i j) atTop (𝓝 (s₀ j))) →
      ∀ (l : Fin k → Measure (Fin 2 → ℝ)) [∀ j, IsProbabilityMeasure (l j)], (∀ j, Stat (nx h σ T R (s₀ j)) γ2 (l j)) →
      ∀ (m : ℕ) (n : Fin m → ℕ),
        Tendsto (fun i => jointAt (stepK h σ (d i) (κ i) (ν i) (K i)) (fun j => co (d i) (e i j)) (NL (E i)) (μ i) n) atTop
          (𝓝 (ProbabilityMeasure.pi fun j => lawAt (nx h σ T R (s₀ j)) γ2 (l j) n)) := by
  obtain ⟨h0, h00, C₀, -, H⟩ := PaperRefresh.concentrates hγ hr
  refine ⟨h0, h00, fun h σ T S hh R R0 fix c E _ _ _ _ _ d κ ν K μ _ C k e f he hf s s₀ hs hs₀ l _ hl m n => ?_⟩
  obtain ⟨-, H⟩ := H h σ T S hh
  obtain ⟨-, -, H⟩ := H R R0 fix
  obtain ⟨-, -, -, B, B0, HC⟩ := H c
  have L := limit_of S.h0 S.hσ S.hT R0 fix B0 C.par C.nrm C.dim C.refresh (HC E d κ ν K μ C) C.stat he hf hs hs₀ hl (∑ q, n q)
  have hn : ∀ q, n q ≤ ∑ q, n q := fun q => Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  have cp : Continuous (pick (k := k) (F := Fin 2 → ℝ) n hn) := continuous_pi fun j => continuous_pi fun q =>
    (continuous_apply _).comp (continuous_apply j)
  have L2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ L cp
  rw [indepAt_eq fun j => measurable_nx] at L2
  refine L2.congr fun i => ?_
  exact (jointAt_eq measurable_stepK (fun j => measurable_co) _ _ n hn).symm

end coordinates

/-! ### The coordinates for `D → ∞` and then `h → 0` -/

section temperatures

open Matrix
open Sampler NoisyStep StepMoments StepDrift CoordNoise CoordPath CoordDrift LimitLinear CoordStable CoordStep CoordChain CoordNoisy Langevin CoordLangevin

section equation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {γn γr : ℝ}

/-- **The coordinates for `D → ∞` and then `h → 0`** are independent stationary solutions of the Langevin equations. -/
theorem langevin (hγ : 0 < γn) (hr : 0 ≤ γr) (hB : IsBrownianReal B P) : ∃ h0, 0 < h0 ∧ ∀ (h σ T R : ℕ → ℝ),
    (∀ j, Scaled γn γr (h j) (σ j) (T j)) → Regime γn γr h σ T R → (∀ j, h j ≤ h0) → (∀ j, Fl (h j) (σ j) (T j) (R j, 0) = (R j, 0)) →
    ∀ (k : ℕ) (s₀ : Fin k → ℝ) (Z : Fin k → (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ),
      (∀ a, IsSolution (γn + γr) √(2 * (s₀ a ^ 2 * γn + γr)) B P (Z a)) → ∀ (m : ℕ) (τ : Fin m → ℝ), (∀ q, 0 ≤ τ q) →
      ∃ ρ : ℕ → ProbabilityMeasure (Fin k → Fin m → Fin 2 → ℝ), (∀ j, HighDim (h j) (σ j) (T j) s₀ (fun q => ⌊τ q / h j⌋₊)
        (ρ j)) ∧
        Tendsto ρ atTop (𝓝 (ProbabilityMeasure.pi fun a => solAt (Z a) P (therm (LangevinLimit.temp γn γr (s₀ a))) τ)) := by
  obtain ⟨h0, h00, H⟩ := PaperRefresh.coordinates hγ hr
  refine ⟨h0, h00, fun h σ T R S G hh fix k s₀ Z hZ m τ hτ => ?_⟩
  have ex := fun j a => exists_stat_nx (CoordStable.stable (G.h_pos j) (G.R_pos j) (G.s_pos j) (G.T_nonneg j) (fix j)) (s₀ a)
  choose r b hb hl using ex
  refine ⟨fun j => ProbabilityMeasure.pi fun a => lawAt (nx (h j) (σ j) (T j) (R j) (s₀ a)) γ2 (LinearLaw.block ℝ (b j a))
    fun q => ⌊τ q / h j⌋₊, fun j => ?_, ?_⟩
  · intro c E _ _ _ _ _ d κ ν K μ _ C e f he hf s hs hs₀
    exact H (h j) (σ j) (T j) (S j) (hh j) (R j) (G.R_pos j) (fix j) c E d κ ν K μ C k e f he hf s s₀ hs hs₀
      (fun a => LinearLaw.block ℝ (b j a)) (hl j) m fun q => ⌊τ q / h j⌋₊
  · refine (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.mpr fun a => ?_)
    have g0 : 0 < γn + γr := by linarith
    refine PaperRefresh.lawAt_limit G hγ.le hr g0 ?_ hB (hZ a) (fun j => hb j a) hτ
    rw [Real.sq_sqrt (by positivity), LangevinLimit.temp]
    field_simp

end equation

/-- **The temperatures of the coordinates**: as `D → ∞` and then `h → 0`, `k` coordinates `(x·e_a, √D u·e_a)` of the stationary chain
with noise factors `s₀ a ^ 2 = C_aa` become independent with distributions `N(0, T_a I₂)`, `T_a = (C_aa γₙ + γᵣ)/(γₙ + γᵣ)`. -/
theorem temperatures {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ (h σ T R : ℕ → ℝ),
    (∀ j, Scaled γn γr (h j) (σ j) (T j)) → Regime γn γr h σ T R → (∀ j, h j ≤ h0) → (∀ j, Fl (h j) (σ j) (T j) (R j, 0) = (R j, 0)) → ∀ (k : ℕ)
      (s₀ : Fin k → ℝ),
      ∃ ρ : ℕ → ProbabilityMeasure (Fin k → Fin 1 → Fin 2 → ℝ), (∀ j, HighDim (h j) (σ j) (T j) s₀ (fun _ => 0) (ρ j)) ∧
        Tendsto ρ atTop (𝓝 (ProbabilityMeasure.pi fun a =>
          ⟨(therm ((s₀ a ^ 2 * γn + γr) / (γn + γr))).map fun z _ => z, inferInstance⟩)) := by
  obtain ⟨Ω, _, P, B, _, hB⟩ := BrownianExists.exists_brownian
  obtain ⟨h0, h00, H⟩ := PaperRefresh.langevin hγ hr hB
  refine ⟨h0, h00, fun h σ T R S G hh fix k s₀ => ?_⟩
  have ex := fun a : Fin k => exists_isSolution (γn + γr) √(2 * (s₀ a ^ 2 * γn + γr)) hB
  choose Z hZ using ex
  obtain ⟨ρ, h1, h2⟩ := H h σ T R S G hh fix k s₀ Z hZ 1 (fun _ => 0) fun _ => le_rfl
  refine ⟨ρ, fun j => ?_, ?_⟩
  · simpa using h1 j
  · have e : ∀ a, solAt (Z a) P (therm (LangevinLimit.temp γn γr (s₀ a))) (fun _ : Fin 1 => (0 : ℝ)) =
        ⟨(therm ((s₀ a ^ 2 * γn + γr) / (γn + γr))).map fun z _ => z, inferInstance⟩ := fun a => by
      refine Subtype.ext ?_
      change ((therm (LangevinLimit.temp γn γr (s₀ a))).prod P).map (fun p (_ : Fin 1) => Z a p.1 p.2 0) =
        (therm ((s₀ a ^ 2 * γn + γr) / (γn + γr))).map fun z _ => z
      have s := solAt_zero hB (hZ a) (therm (LangevinLimit.temp γn γr (s₀ a)))
      have mz : Measurable fun (z : Fin 2 → ℝ) (_ : Fin 1) => z := measurable_pi_iff.mpr fun _ => measurable_id
      have am : AEMeasurable (fun p : (Fin 2 → ℝ) × Ω => Z a p.1 p.2 0) ((therm (LangevinLimit.temp γn γr (s₀ a))).prod P) :=
        aemeasurable_solution hB (hZ a) _ le_rfl
      refine Eq.trans ?_ (congrArg (fun μ : Measure (Fin 2 → ℝ) => μ.map fun z (_ : Fin 1) => z) s)
      rw [AEMeasurable.map_map_of_aemeasurable mz.aemeasurable am]
      rfl
    simp only [e] at h2
    exact h2

/-- **The hypotheses can hold.** For every bound `c` there is a dimension `N` from which on every sequence of diagonal covariance
matrices with entries in `[0, c]` and `tr C = D` has a sequence of stationary chains as in `Chains`. -/
theorem exists_chains {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 → ∀ c : ℝ,
    0 ≤ c →
    ∃ N : ℕ, 16 ≤ N ∧ ∀ C : ∀ i : ℕ, Fin (N + i) → ℝ, (∀ i j, 0 ≤ C i j ∧ C i j ≤ c) → (∀ i, ∑ j, C i j = ((N + i : ℕ) : ℝ)) →
      ∃ μ, Chains h σ T c (fun i => EuclideanSpace ℝ (Fin (N + i))) (fun i => √((N + i : ℕ) : ℝ))
        (fun i => ((N + i : ℕ) : ℝ) / (((N + i : ℕ) : ℝ) - 1)) (fun i => √(T / ((N + i : ℕ) : ℝ))) (fun i => dg fun j =>
          √(C i j)) μ := by
  obtain ⟨h0, h00, C₀, -, H⟩ := PaperRefresh.concentrates hγ hr
  refine ⟨h0, h00, fun h σ T S hh c c0 => ?_⟩
  obtain ⟨⟨R, R0, fix⟩, H⟩ := H h σ T S hh
  obtain ⟨-, -, H⟩ := H R R0 fix
  obtain ⟨⟨D₀, ex⟩, -⟩ := H c
  obtain ⟨N, hN⟩ : ∃ N, N = max 16 ⌈D₀ ^ 2⌉₊ := ⟨_, rfl⟩
  have n16 : 16 ≤ N := by rw [hN]; exact le_max_left _ _
  have nD : D₀ ^ 2 ≤ (N : ℝ) := by rw [hN]; exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨N, n16, fun C hC hs => ?_⟩
  have pos : ∀ i : ℕ, (0 : ℝ) < ((N + i : ℕ) : ℝ) := fun i => by exact_mod_cast (by omega : 0 < N + i)
  have par : ∀ i : ℕ, Par (EuclideanSpace ℝ (Fin (N + i))) h σ T √((N + i : ℕ) : ℝ) (((N + i : ℕ) : ℝ) / (((N + i : ℕ) : ℝ) - 1))
      √(T / ((N + i : ℕ) : ℝ)) := fun i => by
    have s1 : √((N + i : ℕ) : ℝ) ^ 2 = ((N + i : ℕ) : ℝ) := Real.sq_sqrt (pos i).le
    have s2 : √(T / ((N + i : ℕ) : ℝ)) ^ 2 = T / ((N + i : ℕ) : ℝ) := Real.sq_sqrt (div_nonneg S.hT (pos i).le)
    refine ⟨S.h0, S.hσ, S.hT, Real.sqrt_nonneg _, ?_, ?_, ?_, Real.sqrt_nonneg _, ?_⟩
    · rw [s1, finrank_euclideanSpace_fin]
    · rw [finrank_euclideanSpace_fin]; omega
    · rw [s1]
    · rw [s1, s2, div_mul_cancel₀ _ (pos i).ne', sub_self, abs_zero]; exact zero_le_one
  have nrm : ∀ i, Nrm (dg fun j => √(C i j)) c := fun i => (diag_noise (fun j => (hC i j).1) (fun j => (hC i j).2) (hs i) c0).1
  have big : ∀ i : ℕ, D₀ ≤ √((N + i : ℕ) : ℝ) := fun i => by
    refine Real.le_sqrt_of_sq_le (nD.trans ?_)
    exact_mod_cast Nat.le_add_right N i
  have e := fun i => ex (EuclideanSpace ℝ (Fin (N + i))) _ _ _ _ (par i) (nrm i) (big i)
  choose μ p hμ using e
  refine ⟨μ, p, par, nrm, ?_, ?_, hμ⟩
  · refine Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id
  · refine tendsto_const_nhds.congr fun i => ?_
    rw [Real.sq_sqrt (pos i).le, Real.sq_sqrt (div_nonneg S.hT (pos i).le), div_mul_cancel₀ _ (pos i).ne']

end temperatures

end RTS.Paper.RayTracer.PaperRefresh
