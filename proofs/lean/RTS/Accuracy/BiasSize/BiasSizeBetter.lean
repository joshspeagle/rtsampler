import RTS.Accuracy.BiasSize.PoissonGradientBetter
import RTS.Accuracy.ErrorOfAverages.AverageConstants

/-!
# The size of the bias coefficient with the better constant (paper: `prop:bias-size`)

The bounds of the module `HypoSize` hold with the constant `C = Cd η lam γ` of the module `DuoConst`,
`C² = (1 + max (γ² - η) 0 / lam) / γ²`. For `Hess U ≥ m > 0` it is `max (1 / γ) (1 / √m)`.
* `target_grad`: the bounds for `E |∇_v φ|²` and `E φ²` for a target that satisfies `HypoSize.Target`, and `root` for the square root.
* `space_size`, `space_size_low`: the bias coefficients of every batch of `thm:minibatch` on the whole space.
* `algo_size`, `algo_size_low`: the bias coefficients of Algorithm 2.
* `bounded_size`, `logistic_size`: bounded scores with a Gaussian prior, and logistic regression.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.DuoSize

open KineticRefresh StepExpansion StepSplitting SplitStep BiasFormula MinibatchBias BatchVar ExplGrad ExplNoise ExplThird ExplAlgo
  ExplFull ExplBound MinibatchTheorem MinibatchInstances NfxBias AlgoTwo TargetLaw HypoGrad HypoSize DuoConst
open ChainBounds (Force)
open ChainStep (Pk)
open CutSharp (nv Rb pp BatchP noiseP Kx half_batch batch_ok bd_av bd_Rb law_batch BD)
open LogisticBias (err score loss)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section space
variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν]
  {Kh : ℝ → β → E → E →L[ℝ] E} {M' : ℕ → ℝ} {h₀ R γ η lam m : ℝ} {U : E → ℝ} {s : E → E} {S : ℕ → ℝ}

/-- **The velocity gradient and the norm of every solution** for a target with `Hess U ≥ η` and the Poincaré constant `lam`. -/
theorem target_grad (T : Target U s η lam) (γ0 : 0 < γ) {φ : E × E → ℝ} (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {f : E → ℝ}
    {c : ℝ} (e : ∀ z, ChainGenerator.gen s γ φ z = f z.1 - c) :
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
        Cd η lam γ ^ 2 * ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) ∧
      (∫ z, φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = 0 →
        ∫ z, φ z ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤ (1 + γ ^ 2 * Cd η lam γ ^ 2) * Cd η lam γ ^ 2 *
          ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x)) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  exact DuoConst.space_grad T.smooth T.grad hs α0 inw T.hess T.pos T.poinc γ0 h e

/-- The velocity gradient of every solution, for the square root. -/
theorem root (T : Target U s η lam) (γ0 : 0 < γ) {φ : E × E → ℝ} (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {f : E → ℝ}
    {c : ℝ} (e : ∀ z, ChainGenerator.gen s γ φ z = f z.1 - c) :
    √(∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) ≤
      Cd η lam γ * √(∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x) := by
  refine (sqrt_le_sqrt (target_grad T γ0 h e).1).trans_eq ?_
  rw [sqrt_mul (sq_nonneg _), sqrt_sq (Cd_pos T.pos γ0).le]

/-- **The size of the bias coefficient** on the whole space, for every batch and every friction. -/
theorem space_size (T : Target U s η lam) (γ0 : 0 < γ) (B : BatchP ({0} : Set E) n Sh ν Kh M' h₀ R) :
    SizeB U s n Sh ν Kh γ (Cd η lam γ) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨h₁, h10, O, F⟩ := NfxBias.space γ0 T.smooth T.grad hs α0 inw B
  obtain ⟨c, G⟩ := good_space γ0 T.smooth T.grad hs α0 inw
  refine ⟨h₁, h10, O, fun f hf => ?_⟩
  obtain ⟨⟨φ, t, e⟩, b₀, o₀, A⟩ := F f hf
  obtain ⟨q, o, -⟩ := A φ t e
  have k := good_bound G B (T.smooth.add contDiff_const) (fun x w => by rw [fderiv_add_const, T.grad]) hs.smooth t
    (A := Cd η lam γ * √(∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x))
    (by rw [tilt_const]; exact root T γ0 t e)
  rw [tilt_const] at k
  refine ⟨b₀, _, o₀, o, ?_, ?_⟩
  · rw [sub_sub_cancel_left, abs_neg]; exact k.1
  · rw [q, ← neg_add', abs_neg]; exact k.2

/-- **The size of the bias coefficient for `Hess U ≥ m > 0`**, for every batch and every friction. -/
theorem space_size_low (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (m0 : 0 < m)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (γ0 : 0 < γ) (B : BatchP ({0} : Set E) n Sh ν Kh M' h₀ R) :
    SizeB U s n Sh ν Kh γ (max (1 / γ) (1 / √m)) := by
  rw [← Cd_low m0 γ0]; exact space_size (target_low hU gr hs m0 lo) γ0 B

end space

section algorithm
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

/-- **The size of the bias coefficient of Algorithm 2** at every friction. -/
theorem algo_size {w : ι → ℝ} {ξ : ι → E → E} {U : E → ℝ} {s : E → E} {γ κ η lam : ℝ} (T : Target U s η lam) (γ0 : 0 < γ)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i))
    (mz : ∀ x, ∑ i, w i • ξ i x = 0) [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
    {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    Size U s w ξ ν κ γ (Cd η lam γ) := by
  obtain ⟨M', h₀, R, B⟩ := batch_ok (Γ := ({0} : Set E)) (S := fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a)
      (v := fun a x => av (fun i => ξ i x) a)
    (fun x => half_batch (h := 1) w0 w1 (mz x) hN) κ0 (fun a => bd_av hξ a) (fun a => bd_Rb hξ a)
    (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
        (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hν
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨h₁, h10, O, F⟩ := space_size T γ0 B
  refine ⟨h₁, h10, O, fun f hf => ?_⟩
  obtain ⟨b₀, b, o₀, o, k1, k2⟩ := F f hf
  refine ⟨b₀, b, o₀, o, ?_, ?_⟩
  · simp only [X_fiber ExplSize.quadN w1 mz hN hν] at k1; exact k1
  · simp only [W_fiber ExplSize.quadN hs.smooth (hess_sym T.smooth T.grad hs.smooth) w1 mz hN hν] at k2; exact k2

/-- **The size of the bias coefficient of Algorithm 2 for `Hess U ≥ m > 0`** at every friction. -/
theorem algo_size_low {w : ι → ℝ} {ξ : ι → E → E} {U : E → ℝ} {s : E → E} {S : ℕ → ℝ} {γ κ m : ℝ} (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (m0 : 0 < m) (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫)
    (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i))
    (mz : ∀ x, ∑ i, w i • ξ i x = 0) [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
    {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    Size U s w ξ ν κ γ (max (1 / γ) (1 / √m)) := by
  rw [← Cd_low m0 γ0]; exact algo_size (target_low hU gr hs m0 lo) γ0 κ0 hN w0 w1 hξ mz hν

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The errors of the per-datum scores, drawn with equal probabilities, satisfy the hypotheses on a batch. -/
theorem err_ok [Nonempty ι] {r : ι → E → E} (hr : ∀ i, BD (r i)) : (∀ _ : ι, 0 ≤ (Fintype.card ι : ℝ)⁻¹) ∧
    ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ = 1 ∧ (∀ i, BD (err r i)) ∧ ∀ x, ∑ i, (Fintype.card ι : ℝ)⁻¹ • err r i x = 0 := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun _ => by positivity, by simp [N0], fun i => ((hr i).smul _).sub (BD.sum fun i _ => hr i), fun x => ?_⟩
  simp only [err, ← smul_sum, smul_sub, sum_sub_distrib, sum_const, card_univ]
  rw [smul_smul, inv_mul_cancel₀ N0, one_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ N0, one_smul, sub_self]

/-- **Bounded per-datum scores and a Gaussian prior** with precision `lam`, at every friction. The posterior has `Hess ≥ η` and
the Poincaré constant `p`. -/
theorem bounded_size [Nonempty ι] {l : ι → E → ℝ} {r : ι → E → E} (hr : ∀ i, BD (r i)) {lam γ κ η p : ℝ}
    (T : Target (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (LogisticBias.full r lam) η p) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      Size (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (LogisticBias.full r lam) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
        (fun i x => err r i x) ν κ γ (Cd η p γ) := by
  obtain ⟨ν, hν, h, -⟩ := HypoSize.bounded_size (J := J) hr T γ0 κ0 hN
  obtain ⟨w0, w1, bξ, mz⟩ := err_ok hr
  exact ⟨ν, hν, h, algo_size T γ0 κ0 hN w0 w1 bξ mz h⟩

/-- **Logistic regression with a Gaussian prior** of precision `lam`, at every friction `γ > 0`. The constant is
`max (1 / γ) (1 / √lam)`, whatever the data. -/
theorem logistic_size [Nonempty ι] (a : ι → E) (y : ι → ℝ) {lam γ κ : ℝ} (l0 : 0 < lam) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      Size (fun x => ∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2)
        (LogisticBias.full (fun i => score (a i) (y i)) lam) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
        (fun i x => err (fun i => score (a i) (y i)) i x) ν κ γ (max (1 / γ) (1 / √lam)) := by
  rw [← Cd_low l0 γ0]
  exact bounded_size (l := fun i => loss (a i) (y i)) (fun i => LogisticBias.score_bd _ _) (concave_target
    (fun i => LogisticBias.loss_smooth _ _) (fun i => LogisticBias.score_bd _ _) (fun i => LogisticBias.loss_grad _ _)
    (fun i x w => TavgCor.logistic_concave _ _ x w) l0) γ0 κ0 hN

end algorithm

end RTS.DuoSize
