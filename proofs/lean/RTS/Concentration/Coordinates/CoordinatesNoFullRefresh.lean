import RTS.Concentration.Coordinates.CoordinatesHighDim
import RTS.Concentration.Coordinates.LimitChainToLangevin

/-!
# The noisy chain without full refreshes, for anisotropic noise (paper: `ass:C`(iii), `thm:limit`(i), `prop:temperatures`)

The target is `N(0, I_D)` and the gradient noise is `σ K ζ` with `K Kᵀ = C`, `tr C = D` and `‖C‖ ≤ c`. States are `(x / √D, u)`.

* `sampler_step`: the chain is the DKD step of the sampler followed by the partial refresh.
* `scalars`: existence of a stationary law, concentration of the midpoint scalars with a rate, bounded second moments of the
  coordinates, and stability of the limit chain.
* `coordinates`: as `D → ∞`, finitely many coordinates over finitely many steps converge in law to independent stationary copies
  of `e:limitchain`, each with its own noise factor.
* `langevin`: as `h → 0` afterwards, the copies converge to stationary Langevin equations at the temperatures `T_i`.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordNoisy

open Sampler NoisyStep StepMoments StepDrift CoordNoise CoordProb CoordPath CoordWeak CoordInput CoordDrift CoordConcentration
  LimitLinear CoordStable CoordStep CoordMoment CoordChain

section sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h σ d κ ν : ℝ}

/-- **The chain is the sampler.** One DKD step of arc `h √D` on `N(0, I_D)` with the noisy gradient `-y + σ K ζ`, in the
variables `(x / √D, u)`, followed by the partial refresh `u ↦ (u + ν ξ)/|u + ν ξ|`, is `stepK`. Here `d = √D`. -/
theorem sampler_step (hd : 1 < d) (hκ : κ = d ^ 2 / (d ^ 2 - 1)) (K : E →L[ℝ] E) (X : E) (u : Dir E) (ζ ξ : E) :
    let z := Sampler.run (fun (ζ : E) (y : E) => (d ^ 2 - 1)⁻¹ • (-y + σ • K ζ)) ((DKD (h * d)).map fun m => (m, ζ)) (d • X, u)
    stepK h σ d κ ν K ((X, u), (ζ, ξ)) = (d⁻¹ • z.1, nrm z.2 ((z.2 : E) + ν • ξ)) := by
  have d0 : d ≠ 0 := by positivity
  have d1 : d ^ 2 - 1 ≠ 0 := by nlinarith
  have e1 : d • X + (h * d / 2) • (u : E) = d • mid h X u := by
    rw [mid, smul_add, smul_smul]; congr 2; ring
  have e2 : (h * d) • ((d ^ 2 - 1)⁻¹ • (-(d • mid h X u) + σ • K ζ)) = (κ * h) • (-mid h X u + (σ / d) • K ζ) := by
    rw [hκ]
    simp only [smul_add, smul_neg, smul_smul]
    congr 2
    · congr 1; field_simp
    · field_simp
  have e3 : KK ((h * d) • ((d ^ 2 - 1)⁻¹ • (-(d • mid h X u) + σ • K ζ))) u = dirK h σ d κ X u (K ζ) := by rw [e2, dirK]
  simp only [DKD, List.map_cons, List.map_nil, Sampler.run, act, e1, e3]
  rw [stepK, step]
  refine Prod.ext ?_ rfl
  change mid h X u + (h / 2) • (dirK h σ d κ X u (K ζ) : E) = d⁻¹ • (d • mid h X u + (h * d / 2) • (dirK h σ d κ X u (K ζ) : E))
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ d0, one_smul]
  congr 2
  field_simp

end sampler

/-! ### Statements for all large dimensions -/

/-- Friction scaling: `σ² h = 2 γₙ`, and the refresh factor `(1 + T)^(-1/2)` is `1 - γᵣ h` up to `(3/2) (γᵣ h)²`, where `T` stands for the limit of
`ν² D`. This holds for `(1 + T)^(-1/2) = 1 - γᵣ h` (`RefreshFactor.Near.of_eq`) and for the refresh `T = 2 γᵣ h` of the paper (`Scaled.of_level`). -/
structure Scaled (γn γr h σ T : ℝ) : Prop where
  h0 : 0 < h
  hσ : 0 < σ
  noise : σ ^ 2 * h = 2 * γn
  hT : 0 ≤ T
  refresh : RefreshFactor.Near γr h T

theorem Scaled.of_level {γn γr h σ T : ℝ} (hr : 0 ≤ γr) (h0 : 0 < h) (hσ : 0 < σ) (n : σ ^ 2 * h = 2 * γn) (hT : T = 2 * γr * h) :
    Scaled γn γr h σ T := ⟨h0, hσ, n, by rw [hT]; positivity, .of_level hr h0 hT⟩

/-- Sequences of such parameters with `h → 0` and `R = 1 + O(h)` are in the regime of the limit chain. -/
theorem Scaled.regime {γn γr C : ℝ} {h σ T R : ℕ → ℝ} (S : ∀ j, Scaled γn γr (h j) (σ j) (T j)) (hl : Tendsto h atTop (𝓝 0)) (R0 : ∀ j, 0 < R j)
    (R1 : ∀ j, |R j - 1| ≤ C * h j) : LimitLinear.Regime γn γr h σ T R := by
  refine ⟨fun j => (S j).h0, hl, fun j => (S j).hσ, fun j => (S j).noise, fun j => (S j).hT, RefreshFactor.Near.tendsto (fun j => (S j).h0) hl fun j => (S j).refresh, R0, ?_⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) R1 ?_)
  simpa using hl.const_mul C

/-- A sequence of stationary chains on `N(0, I_D)` with `D → ∞`, step `h √D`, gradient noise `σ K ζ` and refresh `ν² D → T`. -/
structure Chains (h σ T c : ℝ) (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ)
      (K : ∀ i, E i →L[ℝ] E i)
    (μ : ∀ i, Measure (E i × Dir (E i))) : Prop where
  prob : ∀ i, IsProbabilityMeasure (μ i)
  par : ∀ i, Par (E i) h σ T (d i) (κ i) (ν i)
  nrm : ∀ i, Nrm (K i) c
  dim : Tendsto d atTop atTop
  refresh : Tendsto (fun i => ν i ^ 2 * d i ^ 2) atTop (𝓝 T)
  stat : ∀ i, Stat (stepK h σ (d i) (κ i) (ν i) (K i)) (NL (E i)) (μ i)

variable {γn γr : ℝ}

/-- The limit map has one fixed point on `Q = 0`, the noisy circular orbit. -/
theorem orbit_unique (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 → ∀ R R' : ℝ, 0 ≤ R →
    0 ≤ R' →
    Fl h σ T (R, 0) = (R, 0) → Fl h σ T (R', 0) = (R', 0) → R = R' := by
  obtain ⟨h0, h00, C, -, H⟩ := AdaptedDistance.halving hγ hr
  refine ⟨h0, h00, fun h σ T S hh R R' R0 R0' hR hR' => ?_⟩
  obtain ⟨Rs, -, -, -, hc⟩ := H h σ T S.h0 hh S.hσ S.noise S.hT S.refresh
  have key : ∀ R : ℝ, 0 ≤ R → Fl h σ T (R, 0) = (R, 0) → R = Rs := fun R R0 hR => by
    obtain ⟨n, -, hn⟩ := hc R
    have k := hn (R, 0) ⟨by simpa using R0, le_rfl⟩
    rw [Function.iterate_fixed hR] at k
    have : dist ((R, 0) : ℝ × ℝ) (Rs, 0) = 0 := le_antisymm (by linarith) dist_nonneg
    exact congrArg Prod.fst (dist_eq_zero.mp this)
  rw [key R R0 hR, key R' R0' hR']

theorem four_le_exp {x : ℝ} (hx : 0 ≤ x) : (1 + x) ^ 4 ≤ 24 * exp 1 * exp x := by
  have := Real.pow_div_factorial_le_exp (1 + x) (by linarith) 4
  rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial], div_le_iff₀ (by norm_num), exp_add] at this
  linarith

/-- **`ass:C`(iii)** and the rate, existence and stability statements around it, for `0 < h ≤ h₀(γₙ, γᵣ)`. One set of constants
serves all dimensions, all noise matrices with `tr K Kᵀ = D` and `‖K‖² ≤ c`, all stationary laws and all directions `e`. -/
theorem concentrates (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∃ C₀, 0 ≤ C₀ ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 →
    (∃ R, 0 < R ∧ Fl h σ T (R, 0) = (R, 0)) ∧ ∀ R, 0 < R → Fl h σ T (R, 0) = (R, 0) → |R - 1| ≤ C₀ * h ∧
      -- the limit linear chain is stable
      (∀ z ∈ spectrum ℂ ((M h σ T R).map ((↑) : ℝ → ℂ)), ‖z‖ < 1) ∧ ∀ c : ℝ,
      -- a stationary law exists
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
  obtain ⟨h1, h10, C₀, C00, H⟩ := CoordConcentration.concentration hγ hr
  obtain ⟨h2, h20, U⟩ := orbit_unique hγ hr
  refine ⟨min h1 h2, lt_min h10 h20, C₀, C00, fun h σ T S hh => ?_⟩
  obtain ⟨Rs, R0, R1, fix, H⟩ := H h σ T S.h0 (hh.trans (min_le_left _ _)) S.hσ S.noise S.hT S.refresh
  refine ⟨⟨Rs, R0, fix⟩, fun R hR hF => ?_⟩
  obtain rfl : R = Rs := U h σ T S (hh.trans (min_le_right _ _)) R Rs hR.le R0.le hF fix
  refine ⟨R1, stable S.h0 R0 S.hσ S.hT fix, fun c => ?_⟩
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

/-! ### Coordinates as `D → ∞` -/

section seq

variable {k : ℕ} {S Ω F Θ : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace Θ]

/-- The joint law of `k` observables at the steps `n 0, …, n (m-1)` of a chain that starts from `μ`. -/
noncomputable def jointAt (Φ : S × Ω → S) (a : Fin k → S → F) (N : Measure Ω) (μ : Measure S) [IsProbabilityMeasure N]
    [IsProbabilityMeasure μ] {m : ℕ} (n : Fin m → ℕ) : ProbabilityMeasure (Fin k → Fin m → F) :=
  ⟨(μ.prod (seqL N)).map fun p j q => a j (run Φ p.1 p.2 (n q)), inferInstance⟩

/-- The law of one chain, started from `l`, at the steps `n`. -/
noncomputable def lawAt (g : F × Θ → F) (κ : Measure Θ) (l : Measure F) [IsProbabilityMeasure κ] [IsProbabilityMeasure l]
    {m : ℕ} (n : Fin m → ℕ) : ProbabilityMeasure (Fin m → F) :=
  ⟨(l.prod (seqL κ)).map fun p q => run g p.1 p.2 (n q), inferInstance⟩

/-- Reading a path at chosen steps. -/
def pick {N m : ℕ} (n : Fin m → ℕ) (hn : ∀ q, n q ≤ N) (x : Fin k → Fin (N + 1) → F) (j : Fin k) (q : Fin m) : F :=
  x j ⟨n q, Nat.lt_succ_of_le (hn q)⟩

theorem measurable_pick {N m : ℕ} (n : Fin m → ℕ) (hn : ∀ q, n q ≤ N) : Measurable (pick (k := k) (F := F) n hn) :=
  measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun q => by
    have h : Measurable fun x : Fin k → Fin (N + 1) → F => x j := measurable_pi_apply j
    exact (measurable_pi_apply _).comp h

theorem jointAt_eq {Φ : S × Ω → S} (hΦ : Measurable Φ) {a : Fin k → S → F} (ma : ∀ j, Measurable (a j)) (N : Measure Ω)
    (μ : Measure S) [IsProbabilityMeasure N] [IsProbabilityMeasure μ] {m M : ℕ} (n : Fin m → ℕ) (hn : ∀ q, n q ≤ M) :
    jointAt Φ a N μ n = (joint Φ a N μ M).map (pick n hn) := by
  refine Subtype.ext ?_
  change _ = ((μ.prod (seqL N)).map fun p j (r : Fin (M + 1)) => a j (run Φ p.1 p.2 r)).map (pick n hn)
  have mj : Measurable fun (p : S × (ℕ → Ω)) (j : Fin k) (r : Fin (M + 1)) => a j (run Φ p.1 p.2 r) :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun r => (ma j).comp (measurable_run hΦ _)
  rw [Measure.map_map (measurable_pick n hn) mj]
  rfl

theorem indepAt_eq {g : Fin k → F × Θ → F} (mg : ∀ j, Measurable (g j)) (κ : Measure Θ) (l : Fin k → Measure F)
    [IsProbabilityMeasure κ]
    [∀ j, IsProbabilityMeasure (l j)] {m M : ℕ} (n : Fin m → ℕ) (hn : ∀ q, n q ≤ M) :
    (indep g κ l M).map (pick n hn) = ProbabilityMeasure.pi fun j => lawAt (g j) κ (l j) n := by
  refine Subtype.ext ?_
  change (Measure.pi fun j => ((l j).prod (seqL κ)).map (path (g j) id M)).map (pick n hn) =
    Measure.pi fun j => ((l j).prod (seqL κ)).map fun p q => run (g j) p.1 p.2 (n q)
  have mP : ∀ j, Measurable (path (g j) id M) := fun j => measurable_path (mg j) measurable_id M
  let f : (Fin (M + 1) → F) → Fin m → F := fun x q => x ⟨n q, Nat.lt_succ_of_le (hn q)⟩
  have mf : Measurable f := measurable_pi_iff.mpr fun q => measurable_pi_apply _
  haveI : ∀ j, IsProbabilityMeasure (((l j).prod (seqL κ)).map (path (g j) id M)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (mP j).aemeasurable).mpr inferInstance
  haveI : ∀ j, SigmaFinite ((((l j).prod (seqL κ)).map (path (g j) id M)).map f) := fun j => by
    haveI : IsProbabilityMeasure ((((l j).prod (seqL κ)).map (path (g j) id M)).map f) :=
      (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
    infer_instance
  have e : (pick n hn : (Fin k → Fin (M + 1) → F) → Fin k → Fin m → F) = fun x j => f (x j) := rfl
  rw [e, Measure.pi_map_pi (μ := fun j => ((l j).prod (seqL κ)).map (path (g j) id M)) (f := fun _ => f) fun j =>
    mf.aemeasurable]
  congr 1
  funext j
  rw [Measure.map_map mf (mP j)]
  rfl

end seq

/-- **`thm:limit`(i)**, also for anisotropic noise. Let `e i 0, …, e i (k-1)` be orthonormal with `Kᵀ e_j = s_j f_j` for an
orthonormal family `f` (for `K = C^(1/2)` with diagonal `C`, coordinate directions with `f = e` and `s_j² = C_jj`), and let
`s_j → s₀ j`. Then the joint law of the `k` coordinates `(x·e_j, √D u·e_j)` at any finitely many steps of the stationary chain
converges weakly, as `D → ∞`, to the law of independent stationary chains `e:limitchain` with noise factors `s₀ j`. -/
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
  obtain ⟨h0, h00, C₀, -, H⟩ := concentrates hγ hr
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

end RTS.CoordNoisy
