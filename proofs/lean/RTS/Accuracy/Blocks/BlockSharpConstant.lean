import RTS.Accuracy.Blocks.BlockOwnErrors
import RTS.Accuracy.Blocks.BlockAverages
import RTS.Accuracy.BiasSize.PoissonGradientBetter

/-!
# Functions of one block with the constant of `prop:bias-size` (paper: `cor:blocks`)

`BlkSize`, `BlkOwn` and `BlkAvg` prove the bounds for functions of a block with every constant that satisfies `GradC` and `MomC`.
`const_sharp` shows that `DuoConst.Cd`, the constant `C_γ` of the paper, satisfies both. The other theorems insert it.
* `size` and `size_low`: the bias of Algorithm 2, for `Hess U₁ ≥ η` with a Poincaré constant `lam` and for `Hess U₁ ≥ m > 0`.
* `own`: the same if the errors of the block are functions of the block and uncorrelated with the errors outside.
* `averages` and `averages_low`: the error of averages.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkSharp

open StepExpansion MinibatchBias BatchVar ExplAlgo ExplFull AlgoTwo AnisoCollapse HypoSize BlkGeom BlkField BlkAlgo BlkSize BlkOwn BlkAvg DuoConst
open ChainBounds (Force)
open CutSharp (nv Rb pp Kx BD)

universe w

section constants
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The constant `C_γ` of `prop:bias-size`** for a target with `Hess U ≥ η` and the Poincaré constant `lam`. -/
theorem const_sharp {U : E → ℝ} {s : E → E} {γ η lam : ℝ} (T : Target U s η lam) (γ0 : 0 < γ) :
    GradC U s γ (Cd η lam γ) ∧ MomC U s γ (Cd η lam γ) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  exact ⟨⟨Cd_pos T.pos γ0, fun φ f c t e => (space_grad T.smooth T.grad hs α0 inw T.hess T.pos T.poinc γ0 t e).1⟩,
    fun φ f c t e => (space_grad T.smooth T.grad hs α0 inw T.hess T.pos T.poinc γ0 t e).2⟩

end constants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {K : Submodule ℝ E} {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {U₁ : K → ℝ} {s₁ : K → K} {U₂ : Kᗮ → ℝ} {s₂ : Kᗮ → Kᗮ} {p : ι → ℝ} {ξ : ι → E → E} {γ κ η lam : ℝ}

/-- **The bias of Algorithm 2 for a function of one block of a product target**, at every friction. -/
theorem size (T₁ : Target U₁ s₁ η lam) (T₂ : Pot U₂ s₂) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ p i)
    (w1 : ∑ i, p i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, p i • ξ i x = 0) (hν : ∀ b, ν.real {b} = pp (pr p) b) :
    BlockSize K (join K U₁ U₂) (score K s₁ s₂) U₁ s₁ p ξ ν κ γ (Cd η lam γ) :=
  block_size (Pot.of T₁) (const_sharp T₁ γ0).1 T₂ γ0 κ0 hN w0 w1 hξ mz hν

/-- **The same for a block with `Hess U₁ ≥ m > 0`**, with the constant `max (1 / γ) (1 / √m)`. -/
theorem size_low {S : ℕ → ℝ} {m : ℝ} (hU : ContDiff ℝ ∞ U₁) (gr : ∀ x w, fderiv ℝ U₁ x w = -⟪s₁ x, w⟫) (hs : Force s₁ S) (m0 : 0 < m)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s₁ x w, w⟫) (T₂ : Pot U₂ s₂) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    (w0 : ∀ i, 0 ≤ p i) (w1 : ∑ i, p i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, p i • ξ i x = 0)
    (hν : ∀ b, ν.real {b} = pp (pr p) b) :
    BlockSize K (join K U₁ U₂) (score K s₁ s₂) U₁ s₁ p ξ ν κ γ (max (1 / γ) (1 / √m)) := by
  rw [← Cd_low m0 γ0]; exact size (target_low hU gr hs m0 lo) T₂ γ0 κ0 hN w0 w1 hξ mz hν

/-- **The bounds contain quantities of the block alone** if the errors of the block are functions of the block and uncorrelated with the
errors outside. -/
theorem own {ζ : ι → K → K} (T₁ : Target U₁ s₁ η lam) (T₂ : Pot U₂ s₂) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    (w0 : ∀ i, 0 ≤ p i) (w1 : ∑ i, p i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, p i • ξ i x = 0) (o : Own p ξ ζ)
    (hν : ∀ b, ν.real {b} = pp (pr p) b) :
    OwnSize K (join K U₁ U₂) (score K s₁ s₂) U₁ s₁ ξ p ζ ν κ γ (Cd η lam γ) :=
  own_size (Pot.of T₁) (const_sharp T₁ γ0).1 T₂ γ0 κ0 hN w0 w1 hξ mz o hν

/-- **The error of averages for a function of one block of a product target**, at every friction. -/
theorem averages (T₁ : Target U₁ s₁ η lam) (T₂ : Pot U₂ s₂) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ p i)
    (w1 : ∑ i, p i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, p i • ξ i x = 0) (hν : ∀ b, ν.real {b} = pp (pr p) b) :
    BlockExplicit.{w} (J := J) K ν κ γ p (join K U₁ U₂) (score K s₁ s₂) ξ U₁ s₁ (Cd η lam γ) :=
  block_explicit (Pot.of T₁) (const_sharp T₁ γ0).1 (const_sharp T₁ γ0).2 T₂ γ0 κ0 hN w0 w1 hξ mz hν

/-- **The same for a block with `Hess U₁ ≥ m > 0`.** By `DuoAvg.tau_low` the time per independent draw is `max (2 / γ) (2 γ / m)`. -/
theorem averages_low {S : ℕ → ℝ} {m : ℝ} (hU : ContDiff ℝ ∞ U₁) (gr : ∀ x w, fderiv ℝ U₁ x w = -⟪s₁ x, w⟫) (hs : Force s₁ S)
    (m0 : 0 < m) (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s₁ x w, w⟫) (T₂ : Pot U₂ s₂) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ p i) (w1 : ∑ i, p i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, p i • ξ i x = 0)
    (hν : ∀ b, ν.real {b} = pp (pr p) b) :
    BlockExplicit.{w} (J := J) K ν κ γ p (join K U₁ U₂) (score K s₁ s₂) ξ U₁ s₁ (max (1 / γ) (1 / √m)) := by
  rw [← Cd_low m0 γ0]; exact averages (target_low hU gr hs m0 lo) T₂ γ0 κ0 hN w0 w1 hξ mz hν

end RTS.BlkSharp
