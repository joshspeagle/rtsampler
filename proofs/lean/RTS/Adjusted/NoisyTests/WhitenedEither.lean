import RTS.Adjusted.NoisyTests.PenaltyEveryProposal
import RTS.Adjusted.NoisyTests.NoisyTreesFloor
import RTS.Adjusted.NoisyTests.SequentialGaussian

/-!
# Either a transition or an effective sample is expensive (paper: text after `prop:penalty-white`)

If only the coordinate that moves least has variance one, the bounds of `prop:penalty`, `prop:any-rule`, `prop:sequential`
and `prop:orbit-floor` read `c D σ₁² - E B ≤ avar · E B`. The larger one of `E B`, the cost of a transition, and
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

section Tests

open TestChain AnyProposal

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

variable {q : Kernel (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D))} [IsMarkovKernel q]
  {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
  {T : Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))} {Λ : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ}

/-- `prop:penalty`: a transition or an effective sample costs at least `(2/κ) D σ₁²`. -/
theorem penalty (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T)
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {s : Eu × Eu → ℝ≥0} (hs : Measurable s)
    (hsw : ∀ z, s z.swap = s z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q))
    {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (s z : ℝ) ^ 2 * B z) :
    ∃ w κ : ℝ, 0 < w ∧ 4 * Tuning.Phi (-w / 2) = w * Tuning.phi (w / 2) ∧ κ = 2 * w ^ 2 * Tuning.Phi (-w / 2) ∧ 0 < κ ∧
    ∀ i, (∀ j, ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i ≤ ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ j) →
    Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
      (_ : ReversibleChain.Chain Q ℱ (mh q _ (measurable_pen hT hs hΛ.measW)) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      2 / κ * (D * σ2) ≤ max (∫ z, B z ∂(μ ⊗ₘ q)) (avar * ∫ z, B z ∂(μ ⊗ₘ q)) := by
  obtain ⟨w, κ, w0, hw, hκ, κ0, -, H⟩ := AnyProposal.penalty hT hTs hΛ hs hsw mB B0 iB σ0 hn
  refine ⟨w, κ, w0, hw, hκ, κ0, fun i hmin hv Ω m0 Q _ ℱ x C avar hl => ?_⟩
  obtain ⟨-, h1, h2⟩ := (H i hmin).2 hv C hl
  rw [show 2 / κ = 4 / κ / 2 by ring]
  exact either (h2.trans h1)

/-- `prop:any-rule`: a transition or an effective sample costs at least `(e/4) D σ₁²`. -/
theorem any_rule (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T)
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {v : Eu × Eu → ℝ≥0} (hv : Measurable v)
    (hvw : ∀ z, v z.swap = v z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q))
    {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (v z : ℝ) * B z)
    {a : ℝ≥0 → ℝ → ℝ} (ha : Measurable (Function.uncurry a)) (a0 : ∀ s y, 0 ≤ a s y) (a1 : ∀ s y, a s y ≤ 1)
    (hdb : ∀ s, s ≠ 0 → ∀ w, AnyRule.acc (a s) s w = exp (-w) * AnyRule.acc (a s) s (-w)) {i : Fin D}
    (hmin : ∀ j, ejump (mh q _ (measurable_rul hT ha hv hΛ.measW)) μ i ≤ ejump (mh q _ (measurable_rul hT ha hv hΛ.measW)) μ j)
    (hv1 : Var[fun x : Eu => x i; μ] = 1) {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
    (C : ReversibleChain.Chain Q ℱ (mh q _ (measurable_rul hT ha hv hΛ.measW)) μ x) {avar : ℝ}
    (hl : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)) :
    exp 1 / 4 * (D * σ2) ≤ max (∫ z, B z ∂(μ ⊗ₘ q)) (avar * ∫ z, B z ∂(μ ⊗ₘ q)) := by
  have h := (AnyProposal.any_rule hT hTs hΛ hv hvw mB B0 iB σ0 hn ha a0 a1 hdb hmin).2.2 hv1 C hl
  rw [show exp 1 / 4 = exp 1 / 2 / 2 by ring]
  exact either h

open SeqRule SeqPair SeqChain SeqGauss in
/-- `prop:sequential`: a transition or an effective sample costs at least `(1/2) D σ₁²`. -/
theorem sequential {U : Type*} [MeasurableSpace U] {ν : Measure U} [IsProbabilityMeasure ν]
    (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T)
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {v : Eu × Eu → ℝ≥0} (hv : Measurable v) (hvs : ∀ z, v z.swap = v z)
    {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ v z) {R : Eu × Eu → Rule U ℝ} (hR : Joint R)
    (hRs : ∀ z, R z.swap = R z) (hb : ∀ z, v z ≠ 0 → ∀ w, Balanced (R z) ν (normal v z) w)
    (iN : meanTerms μ q T ν R (normal v) Λ ≠ ∞) :
    ∃ hA : Measurable (SeqChain.acc T ν R (normal v) Λ), ∀ i, (∀ j, ejump (mh q _ hA) μ i ≤ ejump (mh q _ hA) μ j) →
    Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu} (_ : ReversibleChain.Chain Q ℱ (mh q _ hA) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      1 / 2 * (D * σ2) ≤ max (meanTerms μ q T ν R (normal v) Λ).toReal (avar * (meanTerms μ q T ν R (normal v) Λ).toReal) := by
  obtain ⟨hA, -, -, H⟩ := SeqGauss.sequential hT hTs hΛ hv hvs σ0 hn hR hRs hb iN
  refine ⟨hA, fun i hmin hv1 Ω m0 Q _ ℱ x C avar hl => ?_⟩
  obtain ⟨-, h1, h2⟩ := (H i hmin).2 hv1 C hl
  exact either (by rw [one_mul]; exact h2.trans h1)

end Tests

/-! ### Windows and doubling trees -/

section Paths

open Sampler TextAdjFloor TreeAlgorithm

variable {D : ℕ} {W Bt : Type*} [MeasurableSpace W] [MeasurableSpace Bt] {m : Measure (Ed D)} {U : Measure W} {Ξ : Measure Bt}
  [IsProbabilityMeasure m] [IsProbabilityMeasure U] [IsProbabilityMeasure Ξ]
  {Ψ : Bt → Ed D × W → Ed D × W} {R : Ed D × W → Ed D × W} {ιB : Bt → Bt} {V : Bt → Ed D × W → ℝ}

/-- `prop:orbit-floor` for multinomial windows: a transition or an effective sample costs at least `D σ₁²/8`. -/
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

/-- `prop:orbit-floor` for doubling trees: a transition or an effective sample costs at least `D σ₁²/8`. -/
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
