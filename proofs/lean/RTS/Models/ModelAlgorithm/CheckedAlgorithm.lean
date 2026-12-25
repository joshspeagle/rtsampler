import RTS.Models.ModelAlgorithm.CheckedAverages
import RTS.Models.ModelAlgorithm.CheckedAgainstUnchecked

/-!
# The algorithm with a check on general models (paper: `thm:models`)

`Works` is the statement of the theorem for the algorithm with the check `M(x) + |v|² ≤ l h`: the stationary law, its bias, the error
of averages, and the comparison with the algorithm without the check. `works` proves it for every gauge `M` and every level `l` that
satisfies `MdlRunRegion.Check`, if the Poisson equation of the model can be solved. `MdlRun` removes this hypothesis and has the
explicit check.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunMain

open MdlDefs StepExpansion StepBias ChainGenerator RandomStep BatchVar CutSharp GrowData GrowRuns MdlRunLevel MdlRunReset
  MdlRunRegion MdlRunChain MdlRunDrift MdlRunWeight MdlRunFall MdlRunLaw MdlRunKit MdlRunAve MdlRunBatch MdlRunSame
open MinibatchInstances (Solvable)
open MinibatchBias (T0)
open BiasFormula (noiseTerm)
open NfxBias (Order2)

/-- The law of the random numbers of a run: independent draws from `ρ`. -/
local notation "draws" => CostSequential.draws

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]

/-- **The coefficient of `h²` in the bias**, for the solution `φ` of the Poisson equation. It is the formula of `thm:minibatch`: the
term of the full-gradient step and the term of the batch noise. -/
noncomputable def coeff (L : E → ℝ) (w : ι → ℝ) (g : ι → E → E) (ν : Measure ((J → ι) × (J → ι))) (γ : ℝ) (φ : E × E → ℝ) : ℝ :=
  -∫ z, T0 (ms w g) γ φ z ∂(volume.tilted fun x => -L x).prod (stdGaussian E) -
    ∫ z, noiseTerm (ms w g) (nB (er w g)) (SB (er w g)) ν φ z ∂(volume.tilted fun x => -L x).prod (stdGaussian E)

/-- **The statement of the theorem.** The target has the density `e^{-L}`, `g i` is the score computed from the data point `i`, `ν` is
the law of the two halves of the batch, `γ` the friction, `κ` the cut, and `N = L(x) + |v|²`. A step of the algorithm with the check
is `checked M l z₀ h γ κ g`: a state with `M(x) + |v|² > l h` is first replaced by `z₀`. There is `h₁ > 0` such that for all steps
`h ≤ h₁`

* the algorithm with the check has exactly one stationary law `μ`, `∫ e^{N / 128} dμ` is bounded uniformly in `h`, and `μ` gives the
  states on which the check acts at most the mass `C h^q`, for every `q`,
* for every `f` whose derivatives grow more slowly than `e^{θ N}` for all `θ > 0`, the Poisson equation has a solution `φ` of the same
  kind, the stationary mean of `f(x)` is `E f + h² b + O(h³)` with `b = coeff L w g ν γ φ` (`NfxBias.Order2`), and the averages along
  runs have the error of `thm:averages` (`MdlRunAve.Averages`),
* the first `n` steps with the check and without it, from the same state `z` and with the same random numbers, are equal outside an
  event of probability at most `C n h^q e^{θ N(z)}`, for every `q` and every `θ > 0`. -/
def Works (L M : E → ℝ) (w : ι → ℝ) (g : ι → E → E) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (γ κ : ℝ)
    (l : ℝ → ℝ) (z₀ : E × E) : Prop :=
  ∃ (h₁ : ℝ) (k : ℝ → Kernel (E × E) (E × E)), 0 < h₁ ∧
    (∀ h z, k h z = (ν.prod (stdGaussian E)).map (checked M l z₀ h γ κ g z)) ∧
    (∃ B, 0 ≤ B ∧ ∀ h, 0 < h → h ≤ h₁ → ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Stat {0} (k h) μ ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Stat {0} (k h) μ' → μ' = μ) ∧
      ∫⁻ z, ENNReal.ofReal (exp (1 / 128 * Nm L z)) ∂μ ≤ ENNReal.ofReal B) ∧
    (∀ q : ℕ, ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat {0} (k h) μ →
      μ.real {z | l h < Nm M z} ≤ C * h ^ q) ∧
    (∀ f : E → ℝ, Test (Nm L) {0} (fun z : E × E => f z.1) →
      (∃ φ, Test (Nm L) {0} φ ∧ (∀ z, gen (ms w g) γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -L x) ∧
        ∫ z, φ z ∂(volume.tilted fun x => -L x).prod (stdGaussian E) = 0) ∧
      ∀ φ, Test (Nm L) {0} φ → (∀ z, gen (ms w g) γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -L x) →
        Order2 {0} (volume.tilted fun x => -L x) k h₁ f (coeff L w g ν γ φ) ∧
          Averages.{w} (Nm L) (volume.tilted fun x => -L x) γ k h₁ f φ (coeff L w g ν γ φ)) ∧
    ∀ (q : ℕ) (θ : ℝ), 0 < θ → ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ (z : E × E) (n : ℕ),
      (draws (ν.prod (stdGaussian E))).real
        {u | ∃ k ≤ n, run (move h γ κ g) z u k ≠ run (checked M l z₀ h γ κ g) z u k} ≤ C * n * h ^ q * exp (θ * Nm L z)

variable [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {L M : E → ℝ} {F : E → E} {w : ι → ℝ} {g : ι → E → E} {κ γ : ℝ} {l : ℝ → ℝ}

/-- **The theorem for a general check**, with the Poisson equation as a hypothesis. -/
theorem works (P : Split L F w g) (U : Gauge L M) (κ0 : 0 < κ) (γ0 : 0 < γ) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b)
    (T : Check L M F (ms w g) (nB (J := J) (er w g)) (SB (er w g)) (fun x => ∑ i, ‖er w g i x‖ ^ 2) l) (z₀ : E × E)
    (hS : Solvable (Nm L) {0} (volume.tilted fun x => -L x) (ms w g) γ) : Works.{w} L M w g ν γ κ l z₀ := by
  have D := data P U hN hν κ0
  obtain ⟨ℓ, C₀, α, a, W⟩ := wgt P.model γ0
  have B0 : 0 < Big E γ ℓ α a := by
    have a0 := W.a0
    have l0 := W.l0
    have α0 := W.α0
    have d0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    have C10 : 0 ≤ Cst γ ℓ a := by unfold Cst; positivity
    unfold Big; positivity
  obtain ⟨ε, ε0, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 100 ∧ ε * Big E γ ℓ α a ≤ 1 :=
    ⟨min (1 / 100) (1 / Big E γ ℓ α a), by positivity, min_le_left _ _, (le_div_iff₀ B0).mp (min_le_right _ _)⟩
  obtain ⟨h₂, X₂⟩ := lev D T z₀ ε0
  obtain ⟨h₃, X₃⟩ := lev D T z₀ (by norm_num : (0 : ℝ) < 1 / 100)
  have p := lt_min X₂.h0 X₃.h0
  have X := X₂.mono p (min_le_left _ _)
  have X' := X₃.mono p (min_le_right _ _)
  obtain ⟨B, η, B', b0, -, -, H⟩ := law D W γ0 e1 e2 X X'
  refine ⟨min h₂ h₃, Pr (ms w g) (nB (er w g)) ν (KB κ fun _ => er w g) U.smooth.continuous l z₀ γ, p,
    fun h z => trans2 P U.smooth.continuous hN l z₀ h γ κ z, ⟨B, b0, fun h h0 h1 => ?_⟩, fun q => ?_, fun f hf =>
    ⟨solve_zero P.model P.mean P.cm hS hf, fun φ t e => ?_⟩, fun q θ θ0 => same P U hN hν κ0 W γ0 e1 e2 X q θ0⟩
  · obtain ⟨μ, pμ, st, uq, m, -⟩ := H h h0 h1
    exact ⟨μ, pμ, st, uq, m⟩
  · -- the check acts rarely in equilibrium
    obtain ⟨C, C0, hC⟩ := out D X.top q (θ := 1 / 128) (by norm_num)
    refine ⟨C * B, by positivity, fun h h0 h1 μ pμ st => ?_⟩
    obtain ⟨μ', pμ', st', uq, m, -⟩ := H h h0 h1
    rw [uq μ pμ st]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    have mS : MeasurableSet {z : E × E | l h < Nm M z} :=
      measurableSet_lt measurable_const (vel_Nm' U.smooth.continuous).measurable
    calc μ' {z | l h < Nm M z} = ∫⁻ z in {z | l h < Nm M z}, 1 ∂μ' := by simp
      _ ≤ ∫⁻ z in {z | l h < Nm M z}, ENNReal.ofReal (C * h ^ q) * ENNReal.ofReal (exp (1 / 128 * Nm L z)) ∂μ' := by
          refine setLIntegral_mono' mS fun z hz => ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hC h h0 (h1.trans X.h1) z hz)
      _ ≤ ∫⁻ z, ENNReal.ofReal (C * h ^ q) * ENNReal.ofReal (exp (1 / 128 * Nm L z)) ∂μ' := setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal (C * h ^ q) * ENNReal.ofReal B := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · have O := order2 D W γ0 e1 e2 X X' P.cm hS hf t e
    exact ⟨O, averages D W γ0 e1 e2 X X' P.cm hS t e O⟩

end RTS.MdlRunMain
