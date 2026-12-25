import RTS.Accuracy.Blocks.DelocalizedBias
import RTS.Accuracy.Blocks.BlockBiasSize

/-!
# Averages in terms of the blocks (paper: `thm:delocal`)

The numbers `a j` of `BlkDeloc.Loc` bound the statistical error as well: `E |∇_v φ|² ≤ ∑ a j²`. If the Hessian of the target is at least
`μ > 0`, then the second term of `thm:averages` has a bound without the number of blocks, too.
* `weak_low`: for weakly interacting blocks `μ = m - r` is allowed.
* `delocal_avg`: the error of the averages of `f` for runs of Algorithm 2, from the stationary law and from a fixed start.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.BlkDelocAvg

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds BiasFormula MinibatchBias ExplGrad ExplAlgo
  ExplBound TavgChain TavgRun TavgSpace TavgAlgo TavgCor CutSharp AlgoTwo BatchVar GrowData GrowKernel GrowRuns HypoGrad HypoSize
  BlkGeom BlkAlgo BlkSize BlkWeight BlkDeloc
open NfxBias (One Order2 Order2.unique)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {α : Type*} [Fintype α] [DecidableEq α] {P : α → E →L[ℝ] E} {U : E → ℝ} {s : E → E} {γ m M r c₀ : ℝ} {Ω : α → α → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Weak interactions give a lower bound of the Hessian**, `m - r`. -/
theorem weak_low (p : Pot U s) (B : Split P) (W : Weak P s m M r Ω) (x w : E) : (m - r) * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫ :=
  W.low B (pot_sym p) x w


variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {κ : ℝ} {ξ : ι → E → E} {w' : ι → ℝ}

/-- **The error of averages in terms of the blocks.** The Hessian is at least `c₀ > 0`, and the numbers `a j` bound the velocity gradient of
the solutions for `f` in the blocks. The leading term of the error over `k` steps of size `h` is at most `(2 γ ∑ a j² / (k h))^(1/2)`. The
second term for the stationary start contains `C = max (√2 / γ) (1 / √c₀)` and the variance of `f`. The number `h² |b|` is the size of the
leading bias. -/
theorem delocal_avg (p : Pot U s) (B : Split P) (h0 : 0 < c₀) (lo : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (γ0 : 0 < γ)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i))
    (mz : ∀ x, ∑ i, w' i • ξ i x = 0) (hν : ∀ b, ν.real {b} = pp (pr w') b) :
    ∃ h₂, 0 < h₂ ∧ (∀ h, 0 < h → h ≤ h₂ → One {0} (Pk s (nB ξ) ν (KB κ fun _ => ξ) γ h)) ∧
    ∀ (f : E → ℝ) (a : α → ℝ), Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) → Loc P s γ f a → ∃ b, Order2 {0} (volume.tilted fun x => -U x) (Pk s (nB ξ) ν (KB κ fun _ => ξ) γ) h₂ f b ∧
        |b| ≤ ∑ j, a j * √(∫ x, W2 (P j) s w' ξ (2 * Fintype.card J) x ∂volume.tilted fun x => -U x) ∧
        (∃ C', 0 ≤ C' ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {O : Type w} {m0 : MeasurableSpace O} (Q : Measure O) [IsProbabilityMeasure Q]
          (ℱ : Filtration ℕ m0) (μ : Measure (E × E)) (u : ℕ → O → ((J → ι) × (J → ι)) × E) (z : ℕ → O → E × E),
          IsProbabilityMeasure μ → Stat {0} (Pk s (nB ξ) ν (KB κ fun _ => ξ) γ h) μ →
          Run Q ℱ (fun i y => s y + ξ i y) ν h γ κ μ u z → ∀ k : ℕ, 0 < k →
          MemLp (fun o => (∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -U x) 2 Q ∧
          √(∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂Q) ≤
            √(2 * γ * (∑ j, a j ^ 2) / (k * h)) + 2 / (k * h) * √((1 + γ ^ 2 * max (√2 / γ) (1 / √c₀) ^ 2) *
              max (√2 / γ) (1 / √c₀) ^ 2 *
                ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x) +
              h ^ 2 * |b| + C' * (h / √(k * h) + h / (k * h) + h ^ 3)) ∧
        ∀ θ, 0 < θ → ∃ C', 0 ≤ C' ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {O : Type w} {m0 : MeasurableSpace O} (Q : Measure O)
          [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (z₀ : E × E) (u : ℕ → O → ((J → ι) × (J → ι)) × E) (z : ℕ → O → E × E),
          Run Q ℱ (fun i y => s y + ξ i y) ν h γ κ (dirac z₀) u z → ∀ k : ℕ, 0 < k →
          MemLp (fun o => (∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -U x) 2 Q ∧
          √(∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂Q) ≤
            √(2 * γ * (∑ j, a j ^ 2) / (k * h)) + h ^ 2 * |b| +
              C' * exp (θ * ‖z₀‖ ^ 2) * (1 / (k * h) + h / √(k * h) + h ^ 3) := by
  obtain ⟨S, hs⟩ := p.force
  have cT := const_target (target_low p.smooth p.grad hs h0 lo) γ0
  rw [Cg_low h0 γ0] at cT
  obtain ⟨q, ζ, q0, inw⟩ := p.inward
  have PP := GrowTheorem.prd_space one_pos p.smooth p.grad hs q0 inw
  have := PP.prob
  obtain ⟨h₂, h20, O, A⟩ := TavgAlgo.algo2.{w} γ0 p.smooth p.grad hs q0 inw κ0 hN w0 w1 hξ mz hν
  obtain ⟨h₁, h10, -, F⟩ := delocal p B γ0 κ0 hN w0 w1 hξ mz hν
  have hm : 0 < min h₁ h₂ := lt_min h10 h20
  refine ⟨min h₁ h₂, hm, fun h k0 k1 => O h k0 (k1.trans (min_le_right _ _)), fun f a hf ha => ?_⟩
  obtain ⟨-, b', -, o', -, k2⟩ := F f a hf ha
  obtain ⟨⟨φ, t, e, mφ⟩, A⟩ := A f hf
  obtain ⟨b, -, O2, ⟨C', C0, H⟩, D⟩ := A φ t e
  -- the two theorems speak about the same coefficient
  have eb : b' = b := Order2.unique hm (fun h k0 k1 => (O h k0 (k1.trans (min_le_right _ _))).1) (o'.mono (min_le_left _ _))
    (O2.mono (min_le_right _ _))
  rw [eb] at k2
  have g1 : ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤ ∑ j, a j ^ 2 := by
    refine (integral_mono (PP.int _ (SC_normsq ExplSize.quadN.nonneg (SC_gv ExplSize.quadN.nonneg t.1))) (integrable_const _)
      (ha.all B t e)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have g2 := cT.2 φ f _ t e mφ
  refine ⟨b, O2.mono (min_le_right _ _), k2, ⟨C', C0, fun h k0 k1 {Ω m0} Q _ ℱ μ u z hμ sμ hR k hk => ?_⟩, fun θ θ0 => ?_⟩
  · obtain ⟨i1, i2⟩ := H h k0 (k1.trans (min_le_right _ _)) Q ℱ μ u z hμ sμ hR k hk
    have T0 : 0 < (k : ℝ) * h := mul_pos (by exact_mod_cast hk) k0
    exact ⟨i1, i2.trans (by gcongr)⟩
  · obtain ⟨C', C0, H⟩ := D θ θ0
    refine ⟨C', C0, fun h k0 k1 {Ω m0} Q _ ℱ z₀ u z hR k hk => ?_⟩
    obtain ⟨i1, i2⟩ := H h k0 (k1.trans (min_le_right _ _)) Q ℱ z₀ u z hR k hk
    have T0 : 0 < (k : ℝ) * h := mul_pos (by exact_mod_cast hk) k0
    exact ⟨i1, i2.trans (by gcongr)⟩

end RTS.BlkDelocAvg
