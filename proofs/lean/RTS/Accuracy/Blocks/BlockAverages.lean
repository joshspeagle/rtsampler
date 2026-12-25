import RTS.Accuracy.Blocks.BlockBiasSize

/-!
# Averages of a function of one block (paper: `cor:blocks`)

`BlockExplicit` is the statement of `TavgCor.Explicit` for a function `f (P x)` of the block `K` of a product target: runs of
Algorithm 2 with the friction `γ`, and a constant `C` for which `2 γ C²` is the time per independent draw. `block_explicit` proves it
for every constant `C` of the block that satisfies `GradC` and `MomC`. `block_explicit_target` is the case `Hess U₁ ≥ η` with a Poincaré
constant `lam`, and `block_explicit_low` the case `Hess U₁ ≥ m > 0`, where `TavgCor.tau_low` gives `2 γ C² = max (4 / γ) (2 γ / m)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.BlkAvg

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds BiasFormula MinibatchBias ExplGrad ExplAlgo
  ExplBound TavgChain TavgRun TavgSpace TavgAlgo TavgCor CutSharp AlgoTwo BatchVar GrowData GrowKernel GrowRuns HypoGrad HypoSize
  AnisoCollapse BlkGeom BlkField BlkAlgo BlkSize
open NfxBias (One Order2 Order2.unique)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {K : Submodule ℝ E}
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]

variable (K) in
/-- **The explicit statement for a function of the block** and runs of the algorithm with the target `π ∝ exp (-U)`, whose block has the
target `exp (-U₁)`. The scores are `s y + ξ i y` with the probabilities `w' i`. The number `h² |b|` is the size of the leading bias, and
`2 γ C²` is the time per independent draw. -/
def BlockExplicit (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (κ γ : ℝ) (w' : ι → ℝ) (U : E → ℝ) (s : E → E)
    (ξ : ι → E → E) (U₁ : K → ℝ) (s₁ : K → K) (C : ℝ) : Prop :=
  ∃ h₂, 0 < h₂ ∧ (∀ h, 0 < h → h ≤ h₂ → One {0} (Pk s (nB ξ) ν (KB κ fun _ => ξ) γ h)) ∧
    ∀ f : K → ℝ, Test (fun z : K × K => ‖z‖ ^ 2) {0} (fun z : K × K => f z.1) → ∃ b,
      Order2 {0} (volume.tilted fun x => -U x) (Pk s (nB ξ) ν (KB κ fun _ => ξ) γ) h₂ (fun x => f (K.orthogonalProjectionOnto x)) b ∧
      |b| ≤ C * √(∫ y, (f y - ∫ y, f y ∂volume.tilted fun y => -U₁ y) ^ 2 ∂volume.tilted fun y => -U₁ y) *
        √(∫ x, (‖dK s₁ s w' ξ (2 * Fintype.card J) x‖ ^ 2 +
          2 * G3 s₁ w' (fun i _ => K.orthogonalProjectionOnto (ξ i x)) (2 * Fintype.card J) (K.orthogonalProjectionOnto x))
            ∂volume.tilted fun x => -U x) ∧
      (∃ C', 0 ≤ C' ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
        (ℱ : Filtration ℕ m0) (μ : Measure (E × E)) (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        IsProbabilityMeasure μ → Stat {0} (Pk s (nB ξ) ν (KB κ fun _ => ξ) γ h) μ →
        Run Q ℱ (fun i y => s y + ξ i y) ν h γ κ μ u z → ∀ k : ℕ, 0 < k →
        MemLp (fun o => (∑ i ∈ range k, f (K.orthogonalProjectionOnto (z (i + 1) o).1)) / k -
          ∫ y, f y ∂volume.tilted fun y => -U₁ y) 2 Q ∧
        √(∫ o, ((∑ i ∈ range k, f (K.orthogonalProjectionOnto (z (i + 1) o).1)) / k -
            ∫ y, f y ∂volume.tilted fun y => -U₁ y) ^ 2 ∂Q) ≤
          √(2 * γ * C ^ 2 * (∫ y, (f y - ∫ y, f y ∂volume.tilted fun y => -U₁ y) ^ 2 ∂volume.tilted fun y => -U₁ y) / (k * h)) *
            (1 + √(2 * (1 + γ ^ 2 * C ^ 2) / (γ * (k * h)))) + h ^ 2 * |b| + C' * (h / √(k * h) + h / (k * h) + h ^ 3)) ∧
      ∀ θ, 0 < θ → ∃ C', 0 ≤ C' ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
        [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (z₀ : E × E) (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        Run Q ℱ (fun i y => s y + ξ i y) ν h γ κ (dirac z₀) u z → ∀ k : ℕ, 0 < k →
        MemLp (fun o => (∑ i ∈ range k, f (K.orthogonalProjectionOnto (z (i + 1) o).1)) / k -
          ∫ y, f y ∂volume.tilted fun y => -U₁ y) 2 Q ∧
        √(∫ o, ((∑ i ∈ range k, f (K.orthogonalProjectionOnto (z (i + 1) o).1)) / k -
            ∫ y, f y ∂volume.tilted fun y => -U₁ y) ^ 2 ∂Q) ≤
          √(2 * γ * C ^ 2 * (∫ y, (f y - ∫ y, f y ∂volume.tilted fun y => -U₁ y) ^ 2 ∂volume.tilted fun y => -U₁ y) / (k * h)) +
            h ^ 2 * |b| + C' * exp (θ * ‖z₀‖ ^ 2) * (1 / (k * h) + h / √(k * h) + h ^ 3)

variable [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {κ γ η lam C : ℝ} {ξ : ι → E → E} {w' : ι → ℝ} {U₁ : K → ℝ} {s₁ : K → K} {U₂ : Kᗮ → ℝ} {s₂ : Kᗮ → Kᗮ}

omit [MeasurableSpace (J → ι)] [Fintype J] [DecidableEq J] [Fintype ι] [MeasurableSingletonClass ((J → ι) × (J → ι))] in
/-- The two moments of a solution of the Poisson equation of the block, on the whole space. -/
theorem sol_moments (T₁ : Pot U₁ s₁) (g : GradC U₁ s₁ γ C) (g' : MomC U₁ s₁ γ C) (T₂ : Pot U₂ s₂) {f : K → ℝ} {φ : K × K → ℝ}
    (t : Test (fun z : K × K => ‖z‖ ^ 2) {0} φ) {c : ℝ} (e : ∀ z, gen s₁ γ φ z = f z.1 - c)
    (m : ∫ z, φ z ∂(volume.tilted fun y => -U₁ y).prod (stdGaussian K) = 0) :
    ∫ z, ‖gv (fun z => φ (PP K z)) z‖ ^ 2 ∂(volume.tilted fun x : E => -join K U₁ U₂ x).prod (stdGaussian E) ≤
        C ^ 2 * ∫ y, (f y - ∫ y, f y ∂volume.tilted fun y => -U₁ y) ^ 2 ∂(volume.tilted fun y => -U₁ y) ∧
      ∫ z : E × E, φ (PP K z) ^ 2 ∂(volume.tilted fun x : E => -join K U₁ U₂ x).prod (stdGaussian E) ≤
        (1 + γ ^ 2 * C ^ 2) * C ^ 2 *
          ∫ y, (f y - ∫ y, f y ∂volume.tilted fun y => -U₁ y) ^ 2 ∂(volume.tilted fun y => -U₁ y) := by
  have g1 := g.2 φ f c t e
  have g2 := g' φ f c t e
  have law := law_joint (law_join T₁ T₂)
  have cg : Continuous fun z => ‖gv φ z‖ ^ 2 := ((SC_gv ExplSize.quadN.nonneg t.1).1.continuous.norm.pow 2)
  have cp : Continuous fun z => φ z ^ 2 := t.1.1.continuous.pow 2
  have mP := (PP K).continuous.measurable.aemeasurable (μ := (volume.tilted fun x : E => -join K U₁ U₂ x).prod (stdGaussian E))
  constructor
  · refine le_trans (le_of_eq ?_) g1
    rw [← law, integral_map mP cg.aestronglyMeasurable]
    simp only [gv_lift t.1.1, Submodule.norm_coe]
  · refine le_trans (le_of_eq ?_) (g2 m)
    rw [← law, integral_map mP cp.aestronglyMeasurable]

/-- **The explicit error of averages for a function of one block of a product target**, at every friction. The constant `C` is a constant
of the block, and the time per independent draw is `2 γ C²`. -/
theorem block_explicit (T₁ : Pot U₁ s₁) (g : GradC U₁ s₁ γ C) (g' : MomC U₁ s₁ γ C) (T₂ : Pot U₂ s₂) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w' i • ξ i x = 0)
    (hν : ∀ b, ν.real {b} = pp (pr w') b) :
    BlockExplicit.{w} (J := J) K ν κ γ w' (join K U₁ U₂) (score K s₁ s₂) ξ U₁ s₁ C := by
  have p := T₁.join T₂
  obtain ⟨S, hs⟩ := p.force
  obtain ⟨α, ζ, α0, inw⟩ := p.inward
  obtain ⟨M', h₀, R, B⟩ := batch_ok (Γ := ({0} : Set E)) (S := fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a)
      (v := fun a x => av (fun i => ξ i x) a)
    (fun x => half_batch (h := 1) w0 w1 (mz x) hN) κ0 (fun a => bd_av hξ a) (fun a => bd_Rb hξ a)
    (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
        (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hν
  have K0 : 0 < C := g.1
  obtain ⟨h₂, h20, O, A⟩ := TavgAlgo.algo2.{w} γ0 p.smooth p.grad hs α0 inw κ0 hN w0 w1 hξ mz hν
  refine ⟨h₂, h20, O, fun f hf => ?_⟩
  obtain ⟨φ, t, e, m, t', e'⟩ := lift_sol T₁ T₂ γ0 hf
  obtain ⟨b, hb, O2, ⟨C', C0, H⟩, D⟩ := (A (fun x => f (K.orthogonalProjectionOnto x)) (test_lift hf)).2 _ t' e'
  obtain ⟨g1, g2⟩ := sol_moments T₁ g g' T₂ t e m
  have k2 := (sol_bound T₁ g T₂ γ0 hN w1 hξ mz hν (Sh := SB ξ) rfl B t e).2
  rw [mean_join T₁ T₂ (cont_pos hf)] at H D
  refine ⟨b, O2, ?_, ⟨C', C0, fun h k0 k1 {Ω m0} Q _ ℱ μ u z hμ sμ hR k hk => ?_⟩, fun θ θ0 => ?_⟩
  · rw [hb, ← neg_add', abs_neg]; exact k2
  · obtain ⟨i1, i2⟩ := H h k0 k1 Q ℱ μ u z hμ sμ hR k hk
    have T0 : 0 < (k : ℝ) * h := mul_pos (by exact_mod_cast hk) k0
    exact ⟨i1, i2.trans (by gcongr; exact lead γ0 K0 T0 g1 g2)⟩
  · obtain ⟨C', C0, H⟩ := D θ θ0
    refine ⟨C', C0, fun h k0 k1 {Ω m0} Q _ ℱ z₀ u z hR k hk => ?_⟩
    obtain ⟨i1, i2⟩ := H h k0 k1 Q ℱ z₀ u z hR k hk
    have T0 : 0 < (k : ℝ) * h := mul_pos (by exact_mod_cast hk) k0
    refine ⟨i1, i2.trans ?_⟩
    have : 2 * γ * (∫ z, ‖gv (fun z => φ (PP K z)) z‖ ^ 2 ∂(volume.tilted fun x : E => -join K U₁ U₂ x).prod (stdGaussian E)) ≤
        2 * γ * C ^ 2 * (∫ y, (f y - ∫ y, f y ∂volume.tilted fun y => -U₁ y) ^ 2 ∂volume.tilted fun y => -U₁ y) := by
      rw [mul_assoc (2 * γ)]; gcongr
    gcongr

/-- **The same with the constant of `prop:bias-size` for the block**: `Hess U₁ ≥ η`, and `lam` is the Poincaré constant of the block. -/
theorem block_explicit_target (T₁ : Target U₁ s₁ η lam) (T₂ : Pot U₂ s₂) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w' i • ξ i x = 0)
    (hν : ∀ b, ν.real {b} = pp (pr w') b) :
    BlockExplicit.{w} (J := J) K ν κ γ w' (join K U₁ U₂) (score K s₁ s₂) ξ U₁ s₁ (Cg η lam γ) :=
  block_explicit (Pot.of T₁) (const_target T₁ γ0).1 (const_target T₁ γ0).2 T₂ γ0 κ0 hN w0 w1 hξ mz hν

/-- **The same for a block with `Hess U₁ ≥ m > 0`.** By `TavgCor.tau_low` the time per independent draw is `max (4 / γ) (2 γ / m)`. -/
theorem block_explicit_low {S : ℕ → ℝ} {m : ℝ} (hU : ContDiff ℝ ∞ U₁) (gr : ∀ x w, fderiv ℝ U₁ x w = -⟪s₁ x, w⟫) (hs : Force s₁ S)
    (m0 : 0 < m) (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s₁ x w, w⟫) (T₂ : Pot U₂ s₂) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w' i • ξ i x = 0)
    (hν : ∀ b, ν.real {b} = pp (pr w') b) :
    BlockExplicit.{w} (J := J) K ν κ γ w' (join K U₁ U₂) (score K s₁ s₂) ξ U₁ s₁ (max (√2 / γ) (1 / √m)) := by
  rw [← Cg_low m0 γ0]; exact block_explicit_target (target_low hU gr hs m0 lo) T₂ γ0 κ0 hN w0 w1 hξ mz hν

end RTS.BlkAvg
