import RTS.Accuracy.BiasSize.BiasSizeBetter
import RTS.Accuracy.TwoSided.TwoSidedValue
import RTS.Accuracy.BiasSize.PerturbedPoincare

/-!
# A target that is not log-concave (paper: `prop:two-sided`, `prop:bias-size` and the text after it)

The target is the posterior of a logistic regression with a Gaussian prior of precision `lam`, in which each of the `N` labels is replaced
with probability `ε` by the result of a fair coin toss. `HypoFlip.flip_target` gives the lower bound `lam - Λ / 4` of the Hessian, which
can be negative (`HypoFlip.flip_neg`), and the Poincaré constant `lam (ε / (2 - ε))^N`.
* `flip_size`: the size of the bias coefficient of Algorithm 2 with the constant `DuoConst.Cd`.
* `flip_two`: both Poisson equations have solutions for every `f` whose derivatives grow at most exponentially, and
  `V(f) ≤ E |∇_v φ|² ≤ V(f) + (Var f - η V(f)) / γ²` holds with `η = lam - Λ / 4`. So the hypotheses of `DuoValue.value_two` and
  `DuoValue.value_eq` hold for a target that is neither Gaussian nor log-concave.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.DuoFlip

open StepExpansion ExplGrad HypoBoch HypoSize HypoFlip DuoConst DuoSpace DuoValue
open CutSharp (pp)
open BatchVar (pr)
open LogisticBias (err)
open OverDeriv (Cx)
open ChainGenerator (gen)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι]

/-- **The size of the bias coefficient for logistic regression with label noise**, at every friction. -/
theorem flip_size {J : Type*} [Fintype J] [DecidableEq J] [Nonempty ι] (a : ι → E) (y : ι → ℝ) {lam Λ ε γ κ : ℝ} (l0 : 0 < lam)
    (h0 : 0 < ε) (h1 : ε < 1) (hΛ : ∀ v, ∑ i, ⟪y i • a i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      Size (fun x => ∑ i, fl (log (2 / ε - 1)) (a i) (y i) x + lam / 2 * ‖x‖ ^ 2)
        (LogisticBias.full (fun i => fs (log (2 / ε - 1)) (a i) (y i)) lam) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
        (fun i x => err (fun i => fs (log (2 / ε - 1)) (a i) (y i)) i x) ν κ γ
        (Cd (lam - Λ / 4) (lam * (ε / (2 - ε)) ^ Fintype.card ι) γ) :=
  DuoSize.bounded_size (fun i => fs_bd _ _ _) (flip_target a y l0 h0 h1 hΛ) γ0 κ0 hN

/-- **The two-sided bound for a target** as in `HypoSize.Target`, together with solutions of both Poisson equations. The only assumption on
`f` is that its derivatives grow at most exponentially. -/
theorem two_exist {U : E → ℝ} {s : E → E} {η p γ : ℝ} (T : Target U s η p) (γ0 : 0 < γ) {f : E → ℝ} (hf : Cx f) :
    ∃ (φ : E × E → ℝ) (ψ : E → ℝ), Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧
      (∀ z, gen s γ φ z = f z.1 - ∫ y, f y ∂(volume.tilted fun x => -U x)) ∧
      Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => ψ z.1) ∧
      (∀ x, OverStep.gen s ψ x = f x - ∫ y, f y ∂(volume.tilted fun x => -U x)) ∧
      value U f = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) ∧
      value U f ≤ ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ∧
      ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤ value U f +
        (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) - η * value U f) / γ ^ 2 := by
  obtain ⟨P, scs, ps, -⟩ := setting T
  have V0 := (ExplSize.quadN (E := E)).nonneg
  obtain ⟨⟨φ, h, e⟩, ψ, t, l⟩ := both_exist T γ0 hf
  have tf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1 := by
    refine ⟨?_, fun g hg z => by rw [Set.mem_singleton_iff.mp hg]; simp⟩
    have := (test_L ExplSize.quadN scs ps t).1.add (SC.const V0 (∫ y, f y ∂(volume.tilted fun x => -U x)))
    refine cast (congrArg (SC _) (funext fun z => ?_)) this
    rw [l]; ring
  exact ⟨φ, ψ, h, e, t, l, value_eq T tf t l, value_two T γ0 h e tf⟩

/-- **Logistic regression with label noise.** The two-sided bound with explicit numbers `η` and `λ_π`. -/
theorem flip_two (a : ι → E) (y : ι → ℝ) {lam Λ ε γ : ℝ} (l0 : 0 < lam) (h0 : 0 < ε) (h1 : ε < 1)
    (hΛ : ∀ v, ∑ i, ⟪y i • a i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (γ0 : 0 < γ) {f : E → ℝ} (hf : Cx f) :
    ∃ (φ : E × E → ℝ) (ψ : E → ℝ), Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧
      (∀ z, gen (LogisticBias.full (fun i => fs (log (2 / ε - 1)) (a i) (y i)) lam) γ φ z = f z.1 -
        ∫ y', f y' ∂(volume.tilted fun x => -(∑ i, fl (log (2 / ε - 1)) (a i) (y i) x + lam / 2 * ‖x‖ ^ 2))) ∧
      Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => ψ z.1) ∧
      (∀ x, OverStep.gen (LogisticBias.full (fun i => fs (log (2 / ε - 1)) (a i) (y i)) lam) ψ x = f x -
        ∫ y', f y' ∂(volume.tilted fun x => -(∑ i, fl (log (2 / ε - 1)) (a i) (y i) x + lam / 2 * ‖x‖ ^ 2))) ∧
      value (fun x => ∑ i, fl (log (2 / ε - 1)) (a i) (y i) x + lam / 2 * ‖x‖ ^ 2) f =
        ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -(∑ i, fl (log (2 / ε - 1)) (a i) (y i) x + lam / 2 * ‖x‖ ^ 2)) ∧
      value (fun x => ∑ i, fl (log (2 / ε - 1)) (a i) (y i) x + lam / 2 * ‖x‖ ^ 2) f ≤
        ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x =>
          -(∑ i, fl (log (2 / ε - 1)) (a i) (y i) x + lam / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) ∧
      ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x =>
          -(∑ i, fl (log (2 / ε - 1)) (a i) (y i) x + lam / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) ≤
        value (fun x => ∑ i, fl (log (2 / ε - 1)) (a i) (y i) x + lam / 2 * ‖x‖ ^ 2) f +
          (∫ x, (f x - ∫ y', f y' ∂volume.tilted fun x =>
              -(∑ i, fl (log (2 / ε - 1)) (a i) (y i) x + lam / 2 * ‖x‖ ^ 2)) ^ 2
              ∂(volume.tilted fun x => -(∑ i, fl (log (2 / ε - 1)) (a i) (y i) x + lam / 2 * ‖x‖ ^ 2)) -
            (lam - Λ / 4) * value (fun x => ∑ i, fl (log (2 / ε - 1)) (a i) (y i) x + lam / 2 * ‖x‖ ^ 2) f) / γ ^ 2 :=
  two_exist (flip_target a y l0 h0 h1 hΛ) γ0 hf

end RTS.DuoFlip
