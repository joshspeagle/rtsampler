import RTS.Optimality.StrongBatchNoise.StrongNoiseCost
import RTS.Optimality.PositionCovariance.IsotropicErrors
import RTS.Accuracy.TwoSided.TwoSidedValue

/-!
# The cost of Algorithm 2 on every target when the batch noise supplies the friction (paper: `thm:optimal`)

One datum gives a score whose error has the covariance `σ₁² I` with `σ₁² = 2 B γn / h`, and `V(f)` is `DuoValue.value U f`, the
supremum of `Cov_π (f, u)² / E_π |∇u|²`. The number of gradients of single data points times the mean squared error of an average is
at most `σ₁² ((1 + γr / γn) (V(f) + (Var f - η V(f)) / γ²) + ε)` with `γ = γr + γn` (`cost_value`). Without a refresh it is at most
`σ₁² (V(f) + ε)` for every large friction `γn` (`optimal`). `InfoMain.information_bound` with `InfoValue.Target.V_iso` says that no
method whose points follow the target can have a smaller factor than `σ₁² V(f)` if the errors are normal.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.OptMain

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds MinibatchBias MinibatchTheorem MinibatchInstances
  ExplGrad TavgAlgo CutSharp BatchVar GrowData GrowKernel GrowRuns GrowBatch GrowScores StrnAlgo
open ExplThird (tri)
open HypoSize (Target)
open DuoValue (value value_two value_nonneg)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]
variable [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
variable {κ γr γn : ℝ} {s : E → E} {ξ : ι → E → E} {j : ℕ}

/-- The variance of `f` under the target `∝ exp (-U)`. -/
noncomputable def var (U f : E → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x

/-- **The cost of Algorithm 2 on every target of the class.** `n = k B` is the number of gradients of single data points of a run,
`σ₁² = 2 B γn / h` the variance of the error of one of them in every direction, and `γ = γr + γn`. For a small step `h`, a long time
`T = k h` and a small `T h ^ j`, the product of `n` and the mean squared error is at most
`σ₁² ((γ / γn) (V(f) + (Var f - η V(f)) / γ²) + ε)`. The order is `j = 1`, and `j = 2` if the third moments of the errors vanish. -/
theorem cost_value {w' : ι → ℝ} {U : E → ℝ} {η lam : ℝ} (T : Target U s η lam) (g1 : 0 ≤ γr) (g2 : 0 < γn) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w' i • ξ i x = 0)
    (iso : ∀ x e, ∑ i, w' i • ⟪ξ i x, e⟫ • ξ i x = e) (hν : ∀ b, ν.real {b} = pp (pr w') b)
    (hj : j = 1 ∨ j = 2 ∧ ∀ x e u, tri w' (fun i => ξ i x) e u = 0) {f : E → ℝ}
    (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1)) {p : ℕ} {A : ℝ} (hA : ∀ x, |f x| ≤ A * (1 + ‖x‖ ^ 2) ^ p)
    (z₀ : E × E) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ k : ℕ, 0 < k → 1 ≤ δ * (k * h) → k * h * h ^ j ≤ δ →
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0)
        (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        Run Q ℱ (fun i y => s y + loud J γn ξ h i y) ν h γr κ (dirac z₀) u z →
        k * (2 * Fintype.card J) *
            ∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂Q ≤
          2 * (2 * Fintype.card J) * γn / h *
            ((γr + γn) / γn * (value U f + (var U f - η * value U f) / (γr + γn) ^ 2) + ε) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  have H : StrongRun.{w} (J := J) ν κ γr γn s ξ (volume.tilted fun x => -U x) j :=
    CovaInst.iso_run g1 g2 T.smooth T.grad hs α0 inw κ0 hN w0 w1 hξ m0 iso hν hj
  obtain ⟨φ, t, e⟩ := (H f hf p A hA).1
  have g0 : 0 < γr + γn := by linarith
  have b := (value_two T g0 t e hf).2
  obtain ⟨δ, δ0, c⟩ := StrnCost.cost H g1 g2 hf hA t e z₀ ε0
  refine ⟨δ, δ0, fun h h0 hh k hk c1 c2 {Ω m0} Q _ ℱ u z hR => (c h h0 hh k hk c1 c2 Q ℱ u z hR).trans ?_⟩
  have : 0 ≤ (γr + γn) / γn := by positivity
  unfold var
  gcongr

/-- **Without a refresh the cost tends to `σ₁² V(f)`.** For every `ε > 0` and every friction `γn ≥ Γ` supplied by the batch noise, the
number of gradients of single data points times the mean squared error is at most `σ₁² (V(f) + ε)` for a small step `h`, a long time
`T = k h` and a small `T h ^ j`. -/
theorem optimal {w' : ι → ℝ} {U : E → ℝ} {η lam : ℝ} (T : Target U s η lam) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w' i • ξ i x = 0)
    (iso : ∀ x e, ∑ i, w' i • ⟪ξ i x, e⟫ • ξ i x = e) (hν : ∀ b, ν.real {b} = pp (pr w') b)
    (hj : j = 1 ∨ j = 2 ∧ ∀ x e u, tri w' (fun i => ξ i x) e u = 0) {f : E → ℝ}
    (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1)) {p : ℕ} {A : ℝ} (hA : ∀ x, |f x| ≤ A * (1 + ‖x‖ ^ 2) ^ p)
    (z₀ : E × E) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∀ γn : ℝ, Γ ≤ γn → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ k : ℕ, 0 < k → 1 ≤ δ * (k * h) →
      k * h * h ^ j ≤ δ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0)
        (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        Run Q ℱ (fun i y => s y + loud J γn ξ h i y) ν h 0 κ (dirac z₀) u z →
        k * (2 * Fintype.card J) *
            ∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂Q ≤
          2 * (2 * Fintype.card J) * γn / h * (value U f + ε) := by
  obtain ⟨W, hW⟩ : ∃ W, W = |var U f - η * value U f| := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; exact abs_nonneg _
  refine ⟨√(2 * W / ε) + 1, by positivity, fun γn hγ => ?_⟩
  have G0 : 0 < γn := lt_of_lt_of_le (by positivity) hγ
  have G2 : 2 * W / ε ≤ γn ^ 2 := by
    have a : √(2 * W / ε) ≤ γn := by linarith
    calc 2 * W / ε = √(2 * W / ε) ^ 2 := (sq_sqrt (by positivity)).symm
      _ ≤ γn ^ 2 := by gcongr
  have b : (var U f - η * value U f) / γn ^ 2 ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * W ≤ γn ^ 2 * ε := (div_le_iff₀ ε0).mp G2
    have := le_abs_self (var U f - η * value U f)
    nlinarith
  obtain ⟨δ, δ0, c⟩ := cost_value (γr := 0) T le_rfl G0 κ0 hN w0 w1 hξ m0 iso hν hj hf hA z₀ (half_pos ε0)
  refine ⟨δ, δ0, fun h h0 hh k hk c1 c2 {Ω m0} Q _ ℱ u z hR => (c h h0 hh k hk c1 c2 Q ℱ u z hR).trans ?_⟩
  rw [zero_add, div_self G0.ne', one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end RTS.OptMain
