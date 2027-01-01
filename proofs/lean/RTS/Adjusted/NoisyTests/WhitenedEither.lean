import RTS.Adjusted.NoisyTests.PenaltyEveryProposal
import RTS.Adjusted.NoisyTests.NoisyTreesFloor
import RTS.Adjusted.NoisyTests.SequentialGaussian

/-!
# Either a transition or an effective sample is expensive (paper: `prop:f-batch-tests`, part (ii))

If only the coordinate that moves least has variance one, the bounds read `c D σ₁² - E B ≤ avar · E B`. The larger one of `E B`, the cost of a transition, and
`avar · E B`, the cost of an effective sample, is therefore at least `(c/2) D σ₁²`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.WhiteEither

/-- Two numbers with the sum `≥ c x` are not both below `(c/2) x`. -/
theorem either {c x E a : ℝ} (h : c * x - E ≤ a * E) : c / 2 * x ≤ max E (a * E) := by
  have h1 := le_max_left E (a * E)
  have h2 := le_max_right E (a * E)
  linarith

/-! ### Windows and doubling trees -/

section Paths

open Sampler TextAdjFloor TreeAlgorithm

variable {D : ℕ} {W Bt : Type*} [MeasurableSpace W] [MeasurableSpace Bt] {m : Measure (Ed D)} {U : Measure W} {Ξ : Measure Bt}
  [IsProbabilityMeasure m] [IsProbabilityMeasure U] [IsProbabilityMeasure Ξ]
  {Ψ : Bt → Ed D × W → Ed D × W} {R : Ed D × W → Ed D × W} {ιB : Bt → Bt} {V : Bt → Ed D × W → ℝ}

/-- Multinomial windows (text of `sec:f-batch-tests`): a transition or an effective sample costs at least `D σ₁²/8`. -/
theorem window (h : Paired (m.prod U) Ξ Ψ R ιB V) {K : ℕ} {σ2 : ℝ} (σ0 : 0 < σ2)
    {s B : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ} (E : Levels h K σ2 s B)
    (hx : ∀ i, MemLp (fun x : Ed D => x i) 2 m) {EB : ℝ} (EB0 : 0 ≤ EB)
    (hEB : (Fintype.card (Fin (K + 1)) : ℝ≥0∞)⁻¹ * ∑ i : Fin (K + 1), ∫⁻ z, ENNReal.ofReal (∑ r ∈ range K,
      B r ((TN (fun i : Fin (K + 1) => iter (pathStep h) (i : ℕ)) E.ms (fun i => (i : ℕ)) i).symm z).1)
        ∂(((m.prod U).prod (Measure.infinitePi fun _ : ℤ => Ξ)).prod NN) ≤ ENNReal.ofReal EB) :
    let Q : Kernel (Ed D) (Ed D) :=
      posK (sel (TN (fun i : Fin (K + 1) => iter (pathStep h) (i : ℕ)) E.ms fun i => (i : ℕ)) (winA_meas h K E.ms)) (att U Ξ)
        (X := fun z => z.1.1.1) (by fun_prop)
    ∀ i, (∀ j, TextAdjFloor.jump Q m i ≤ TextAdjFloor.jump Q m j) → Var[fun x : Ed D => x i; m] = 1 →
      ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → (Ed D)} (_ : ReversibleChain.Chain Pr ℱ Q m x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Pr] / n) atTop (𝓝 avar)),
      1 / 8 * (D * σ2) ≤ max EB (avar * EB) := by
  intro Q i hmin hv Ω m0 Pr _ ℱ x C avar hl
  obtain ⟨h1, h2⟩ := ((window_floor h σ0 E hx EB0 hEB).2 i hmin).2 hv C hl
  rw [show (1 : ℝ) / 8 = 1 / 4 / 2 by norm_num]
  exact either (h2.trans h1)

/-- Doubling trees (text of `sec:f-batch-tests`): a transition or an effective sample costs at least `D σ₁²/8`. -/
theorem tree (h : Paired (m.prod U) Ξ Ψ R ιB V) {n : ℕ} {σ2 : ℝ} (σ0 : 0 < σ2)
    {s B : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ} (E : Levels h (2 ^ n - 1) σ2 s B)
    {f : (Ed D × W) × (ℤ → Bt) → Flags n} (hf : MeasFlags n f)
    (hx : ∀ i, MemLp (fun x : Ed D => x i) 2 m) {EB : ℝ} (EB0 : 0 ≤ EB)
    (hEB : (Fintype.card (Leaf n) : ℝ≥0∞)⁻¹ * ∑ i : Leaf n, ∫⁻ z, ENNReal.ofReal
      ((fun (i : Leaf n) q => treeC n (fun r => B r q) (TreeAlgorithm.openF n (f q)) i) i
        ((TN (fun i : Leaf n => iter (pathStep h) (Leaf.pos n i)) E.ms (Leaf.pos n) i).symm z).1)
        ∂(((m.prod U).prod (Measure.infinitePi fun _ : ℤ => Ξ)).prod NN) ≤ ENNReal.ofReal EB) :
    let Q : Kernel (Ed D) (Ed D) :=
      posK (sel (TN (fun i : Leaf n => iter (pathStep h) (Leaf.pos n i)) E.ms (Leaf.pos n)) (treeA_meas h n E.ms hf)) (att U Ξ)
        (X := fun z => z.1.1.1) (by fun_prop)
    ∀ i, (∀ j, TextAdjFloor.jump Q m i ≤ TextAdjFloor.jump Q m j) → Var[fun x : Ed D => x i; m] = 1 →
      ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → (Ed D)} (_ : ReversibleChain.Chain Pr ℱ Q m x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Pr] / n) atTop (𝓝 avar)),
      1 / 8 * (D * σ2) ≤ max EB (avar * EB) := by
  intro Q i hmin hv Ω m0 Pr _ ℱ x C avar hl
  obtain ⟨h1, h2⟩ := ((tree_floor h σ0 E hf hx EB0 hEB).2 i hmin).2 hv C hl
  rw [show (1 : ℝ) / 8 = 1 / 4 / 2 by norm_num]
  exact either (h2.trans h1)

end Paths

end RTS.WhiteEither
