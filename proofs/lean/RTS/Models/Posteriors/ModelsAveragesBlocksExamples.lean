import RTS.Models.ModelAlgorithm.UncheckedAverages
import RTS.Models.Posteriors.PosteriorAlgorithm
import RTS.Accuracy.ErrorOfAverages.AverageErrorLowerOrder
import RTS.Accuracy.TwoSided.TwoSidedValue
import RTS.Accuracy.BiasSize.BiasSizeBetter
import RTS.Accuracy.Blocks.BlockOwnErrors
import RTS.Accuracy.Blocks.BlockExample
import RTS.Accuracy.Blocks.DelocalizedBias

/-!
# Networks with the Poisson likelihood (paper: `cor:models`)

* `counts_split`, `counts_tail`: `cor:models` for networks with the Poisson likelihood and the logarithmic link. Their
  scores can grow faster than every `e^{c |x|}`, so `thm:models` with its explicit check does not cover them.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RvBEx

universe v w

section counts

open MdlDefs MdlNet MdlNetAct MdlNetLoss MdlNetMore StepExpansion ChainGenerator CutSharp BatchVar MdlRunCor

variable {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {l : ℕ} {S : Type*} [Fintype S] (x : S → ι 0 → ℝ) (o : S → ι (l + 1)) (n : S → ℕ) {lam : ℝ}

/-- The loss of the count `n s` with the Poisson likelihood. The logarithm of its mean is the output `o s` of the network for the input `x s`. -/
noncomputable def closs (s : S) (θ : EuclideanSpace ℝ (Wts ι l)) : ℝ :=
  exp (net softplus θ (x s) (o s)) - n s * net softplus θ (x s) (o s) + log (n s).factorial

/-- The potential of the posterior with weight decay. -/
noncomputable def cpot (lam : ℝ) (θ : EuclideanSpace ℝ (Wts ι l)) : ℝ := 1 + ∑ s, closs x o n s θ + lam / 2 * ‖θ‖ ^ 2

/-- The hypotheses of `cor:models` hold for these networks, with any numbers of layers and units. -/
theorem counts_split (l0 : 0 < lam) {p : S → ℝ} (p0 : ∀ s, 0 < p s) (p1 : ∑ s, p s = 1) :
    ∃ F, MdlRunBatch.Split (cpot x o n lam) F p (MdlRunGrow.score (fun θ => lam / 2 * ‖θ‖ ^ 2) (closs x o n) p) := by
  obtain ⟨⟨ε, ε0, hM⟩, sm⟩ := MdlNet.model (l := l) act_softplus x (ℓ := fun s f => exp (f (o s)) - n s * f (o s) + log (n s).factorial)
    (fun s => unit (poisson (n s)) (o s)) (fun _ => 0) (v := fun _ => 1 / lam) (fun _ => by positivity) le_rfl
  have H := hM ε ε0 le_rfl
  simp only [decay] at H sm
  exact ⟨_, MdlRunGrow.split (c := 1) H (fun _ => rfl) sm p0 p1⟩

variable {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace (I → S)] [MeasurableSingletonClass ((I → S) × (I → S))]
  {ν : Measure ((I → S) × (I → S))} [IsProbabilityMeasure ν] {p : S → ℝ} {γ κ : ℝ}

/-- **The probability of a large error of an average** for these networks, for Algorithm 2 without a check. -/
theorem counts_tail (l0 : 0 < lam) (p0 : ∀ s, 0 < p s) (p1 : ∑ s, p s = 1) (hN : 2 ≤ Fintype.card I)
    (hν : ∀ b, ν.real {b} = pp (pr p) b) (γ0 : 0 < γ) (κ0 : 0 < κ) :
    ∃ h₁, 0 < h₁ ∧ ∀ (f : EuclideanSpace ℝ (Wts ι l) → ℝ) (φ : EuclideanSpace ℝ (Wts ι l) × EuclideanSpace ℝ (Wts ι l) → ℝ),
      Test (Nm (cpot x o n lam)) {0} (fun z => f z.1) → Test (Nm (cpot x o n lam)) {0} φ →
      (∀ z, gen (MdlRunBatch.ms p (MdlRunGrow.score (fun θ => lam / 2 * ‖θ‖ ^ 2) (closs x o n) p)) γ φ z =
        f z.1 - ∫ θ, f θ ∂volume.tilted fun θ => -cpot x o n lam θ) → ∀ (q : ℕ) (θ : ℝ), 0 < θ →
      ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ (z : EuclideanSpace ℝ (Wts ι l) × EuclideanSpace ℝ (Wts ι l)) (m : ℕ), 0 < m → ∀ δ, 0 < δ →
        (CostSequential.draws (ν.prod (stdGaussian (EuclideanSpace ℝ (Wts ι l))))).real
          {u | δ ≤ |avg h γ κ (MdlRunGrow.score (fun θ => lam / 2 * ‖θ‖ ^ 2) (closs x o n) p) f z m u -
            ∫ θ, f θ ∂volume.tilted fun θ => -cpot x o n lam θ|} ≤
          C * m * h ^ q * exp (θ * Nm (cpot x o n lam) z) +
            (err (cpot x o n lam) p (MdlRunGrow.score (fun θ => lam / 2 * ‖θ‖ ^ 2) (closs x o n) p) ν γ φ
              (C * exp (θ * Nm (cpot x o n lam) z)) h m / δ) ^ 2 := by
  obtain ⟨F, P⟩ := counts_split x o n l0 p0 p1
  exact MdlRunCor.tail P hN hν γ0 κ0

end counts

end RTS.RvBEx
