import RTS.Models.ModelAlgorithm.UncheckedAverages
import RTS.Models.Posteriors.PosteriorAlgorithm
import RTS.Accuracy.ErrorOfAverages.AverageConstantsBetter
import RTS.Accuracy.ErrorOfAverages.AverageErrorTwoSided
import RTS.Accuracy.BiasSize.BiasSizeBetter
import RTS.Accuracy.Blocks.BlockSharpConstant
import RTS.Accuracy.Blocks.BlockExample
import RTS.Accuracy.Blocks.DelocalizedAverages

/-!
# Examples for the present form of three statements (paper: `cor:models`, `thm:averages`, `cor:blocks`)

* `counts_split`, `counts_tail`, `counts_consistent`: `cor:models` for networks with the Poisson likelihood and the logarithmic link. Their
  scores can grow faster than every `e^{c |x|}`, so `thm:models` with its explicit check does not cover them.
* `logistic_two`: both directions of part (ii) of `thm:averages` for logistic regression with a Gaussian prior.
* `groups`, `logistic_groups`, `logistic_pairs`: `cor:blocks` for two groups of parameters, with the constant `max (1 / γ) (1 / √lam)`.
* `lead_le`: the leading term in both parts of `thm:averages` is at most `(2 γ ∑ β_j² / T)^(1/2)` with the numbers `β_j` of `thm:delocal`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RvBEx

universe v w

section counts

open MdlDefs MdlNet MdlNetAct MdlNetLoss MdlNetMore MdlNetConvex StepExpansion ChainGenerator CutSharp BatchVar MdlRunCor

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

/-- **The averages of Algorithm 2 without a check converge in probability** for these networks. -/
theorem counts_consistent (l0 : 0 < lam) (p0 : ∀ s, 0 < p s) (p1 : ∑ s, p s = 1) (hN : 2 ≤ Fintype.card I)
    (hν : ∀ b, ν.real {b} = pp (pr p) b) (γ0 : 0 < γ) (κ0 : 0 < κ) {f : EuclideanSpace ℝ (Wts ι l) → ℝ}
    (hf : Test (Nm (cpot x o n lam)) {0} fun z : EuclideanSpace ℝ (Wts ι l) × EuclideanSpace ℝ (Wts ι l) => f z.1)
    (z : EuclideanSpace ℝ (Wts ι l) × EuclideanSpace ℝ (Wts ι l)) {h : ℕ → ℝ} {m : ℕ → ℕ} (h0 : ∀ j, 0 < h j)
    (h1 : Tendsto h atTop (𝓝 0)) (hT : Tendsto (fun j => m j * h j) atTop atTop) {q : ℕ} (hq : ∀ j, m j * h j ^ q ≤ 1) {δ : ℝ}
    (δ0 : 0 < δ) : Tendsto (fun j => (CostSequential.draws (ν.prod (stdGaussian (EuclideanSpace ℝ (Wts ι l))))).real
      {u | δ ≤ |avg (h j) γ κ (MdlRunGrow.score (fun θ => lam / 2 * ‖θ‖ ^ 2) (closs x o n) p) f z (m j) u -
        ∫ θ, f θ ∂volume.tilted fun θ => -cpot x o n lam θ|}) atTop (𝓝 0) := by
  obtain ⟨F, P⟩ := counts_split x o n l0 p0 p1
  exact MdlRunCor.consistent P hN hν γ0 κ0 hf z h0 h1 hT hq δ0

end counts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section averages

open DuoLower TavgAlgo CutSharp AlgoTwo BatchVar GrowData GrowKernel GrowRuns HypoSize
open LogisticBias (err)

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {κ γ : ℝ}

/-- **Logistic regression with a Gaussian prior** of precision `lam`: the error of an average differs from its leading term by at most the
bias and terms of lower order, for a stationary start and for every start. -/
theorem logistic_two [Nonempty ι] (a : ι → E) (y : ι → ℝ) {lam : ℝ} (l0 : 0 < lam) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → ι) × (J → ι))) (_ : IsProbabilityMeasure ν),
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      TwoSided.{w} (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2))
        (LogisticBias.full (fun i => LogisticBias.score (a i) (y i)) lam) (nB (J := J) (err fun i => LogisticBias.score (a i) (y i)))
        (SB (err fun i => LogisticBias.score (a i) (y i))) ν (KB κ fun _ => err fun i => LogisticBias.score (a i) (y i)) γ := by
  obtain ⟨ν, hν, h, -⟩ := DuoAvg.logistic.{w} (J := J) a y l0 γ0 κ0 hN
  have T := concave_target (l := fun i => LogisticBias.loss (a i) (y i)) (fun _ => LogisticBias.loss_smooth _ _)
    (fun _ => LogisticBias.score_bd _ _) (fun _ => LogisticBias.loss_grad _ _) (fun _ x w => TavgCor.logistic_concave _ _ x w) l0
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨w0, w1, bξ, mz⟩ := DuoSize.err_ok (r := fun i => LogisticBias.score (a i) (y i)) fun _ => LogisticBias.score_bd _ _
  exact ⟨ν, hν, h, (algo_two.{w} γ0 T.smooth T.grad hs α0 inw κ0 hN w0 w1 bξ mz h).1⟩

end averages

section blocks

open StepExpansion CutSharp BatchVar HypoSize DuoConst BlkGeom BlkSize BlkAvg BlkOwn BlkEx
open LogisticBias (err full)

variable {K : Submodule ℝ E} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {J : Type*} [Fintype J] [DecidableEq J]

/-- **Two groups of parameters with their own data**, one datum from all data in each draw. The bias and the error of averages for functions
of the first group have the constant `max (1 / γ) (1 / √lam)` of `cor:blocks`. -/
theorem groups [MeasurableSpace (J → ι₁ ⊕ ι₂)] [MeasurableSingletonClass ((J → ι₁ ⊕ ι₂) × (J → ι₁ ⊕ ι₂))] {γ κ lam : ℝ}
    [Nonempty (ι₁ ⊕ ι₂)] {l₁ : ι₁ → K → ℝ} {r₁ : ι₁ → K → K} (hl₁ : ∀ i, ContDiff ℝ ∞ (l₁ i)) (hr₁ : ∀ i, BD (r₁ i))
    (gr₁ : ∀ i x w, fderiv ℝ (l₁ i) x w = -⟪r₁ i x, w⟫) (cc₁ : ∀ i x w, 0 ≤ -⟪fderiv ℝ (r₁ i) x w, w⟫)
    {l₂ : ι₂ → Kᗮ → ℝ} {r₂ : ι₂ → Kᗮ → Kᗮ} (hl₂ : ∀ j, ContDiff ℝ ∞ (l₂ j)) (hr₂ : ∀ j, BD (r₂ j))
    (gr₂ : ∀ j x w, fderiv ℝ (l₂ j) x w = -⟪r₂ j x, w⟫) (l0 : 0 < lam) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → ι₁ ⊕ ι₂) × (J → ι₁ ⊕ ι₂))) (_ : IsProbabilityMeasure ν),
      (∀ b, ν.real {b} = pp (pr fun _ : ι₁ ⊕ ι₂ => (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹) b) ∧
      BlockSize K (join K (fun x => ∑ i, l₁ i x + lam / 2 * ‖x‖ ^ 2) fun x => ∑ j, l₂ j x + lam / 2 * ‖x‖ ^ 2)
        (AnisoCollapse.score K (full r₁ lam) (full r₂ lam)) (fun x => ∑ i, l₁ i x + lam / 2 * ‖x‖ ^ 2) (full r₁ lam)
        (fun _ => (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹) (err (two r₁ r₂)) ν κ γ (max (1 / γ) (1 / √lam)) ∧
      BlockExplicit.{w} (J := J) K ν κ γ (fun _ => (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹)
        (join K (fun x => ∑ i, l₁ i x + lam / 2 * ‖x‖ ^ 2) fun x => ∑ j, l₂ j x + lam / 2 * ‖x‖ ^ 2)
        (AnisoCollapse.score K (full r₁ lam) (full r₂ lam)) (err (two r₁ r₂))
        (fun x => ∑ i, l₁ i x + lam / 2 * ‖x‖ ^ 2) (full r₁ lam) (max (1 / γ) (1 / √lam)) := by
  obtain ⟨ν, hν, h, -, -⟩ := BlkEx.groups.{w} (K := K) (J := J) hl₁ hr₁ gr₁ cc₁ hl₂ hr₂ gr₂ l0 γ0 κ0 hN
  have T := concave_target hl₁ hr₁ gr₁ cc₁ l0
  have P := pot_bounded hl₂ hr₂ gr₂ l0
  obtain ⟨w0, w1, bξ, mz⟩ := DuoSize.err_ok (bd_two hr₁ hr₂)
  rw [← Cd_low l0 γ0]
  exact ⟨ν, hν, h, BlkSharp.size T P γ0 κ0 hN w0 w1 bξ mz h, BlkSharp.averages T P γ0 κ0 hN w0 w1 bξ mz h⟩

/-- **Logistic regression in both groups**, one datum from all data in each draw. By `DuoAvg.tau_low` the time per independent draw for a
function of the first group is at most `max (2 / γ) (2 γ / lam)`, whatever the data and the number of the other parameters. -/
theorem logistic_groups [MeasurableSpace (J → ι₁ ⊕ ι₂)] [MeasurableSingletonClass ((J → ι₁ ⊕ ι₂) × (J → ι₁ ⊕ ι₂))] {γ κ lam : ℝ}
    [Nonempty (ι₁ ⊕ ι₂)] (a₁ : ι₁ → K) (y₁ : ι₁ → ℝ) (a₂ : ι₂ → Kᗮ) (y₂ : ι₂ → ℝ) (l0 : 0 < lam) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → ι₁ ⊕ ι₂) × (J → ι₁ ⊕ ι₂))) (_ : IsProbabilityMeasure ν),
      (∀ b, ν.real {b} = pp (pr fun _ : ι₁ ⊕ ι₂ => (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹) b) ∧
      BlockSize K (join K (fun x => ∑ i, log (1 + exp (-(y₁ i * ⟪a₁ i, x⟫))) + lam / 2 * ‖x‖ ^ 2)
          fun x => ∑ j, log (1 + exp (-(y₂ j * ⟪a₂ j, x⟫))) + lam / 2 * ‖x‖ ^ 2)
        (AnisoCollapse.score K (full (fun i => LogisticBias.score (a₁ i) (y₁ i)) lam) (full (fun j => LogisticBias.score (a₂ j) (y₂ j)) lam))
        (fun x => ∑ i, log (1 + exp (-(y₁ i * ⟪a₁ i, x⟫))) + lam / 2 * ‖x‖ ^ 2) (full (fun i => LogisticBias.score (a₁ i) (y₁ i)) lam)
        (fun _ => (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹)
        (err (two (fun i => LogisticBias.score (a₁ i) (y₁ i)) fun j => LogisticBias.score (a₂ j) (y₂ j))) ν κ γ (max (1 / γ) (1 / √lam)) ∧
      BlockExplicit.{w} (J := J) K ν κ γ (fun _ => (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹)
        (join K (fun x => ∑ i, log (1 + exp (-(y₁ i * ⟪a₁ i, x⟫))) + lam / 2 * ‖x‖ ^ 2)
          fun x => ∑ j, log (1 + exp (-(y₂ j * ⟪a₂ j, x⟫))) + lam / 2 * ‖x‖ ^ 2)
        (AnisoCollapse.score K (full (fun i => LogisticBias.score (a₁ i) (y₁ i)) lam) (full (fun j => LogisticBias.score (a₂ j) (y₂ j)) lam))
        (err (two (fun i => LogisticBias.score (a₁ i) (y₁ i)) fun j => LogisticBias.score (a₂ j) (y₂ j)))
        (fun x => ∑ i, log (1 + exp (-(y₁ i * ⟪a₁ i, x⟫))) + lam / 2 * ‖x‖ ^ 2) (full (fun i => LogisticBias.score (a₁ i) (y₁ i)) lam)
        (max (1 / γ) (1 / √lam)) :=
  groups.{w} (K := K) (J := J) (l₁ := fun i => LogisticBias.loss (a₁ i) (y₁ i)) (l₂ := fun j => LogisticBias.loss (a₂ j) (y₂ j))
    (fun _ => LogisticBias.loss_smooth _ _) (fun _ => LogisticBias.score_bd _ _) (fun _ => LogisticBias.loss_grad _ _)
    (fun _ x w => TavgCor.logistic_concave _ _ x w) (fun _ => LogisticBias.loss_smooth _ _) (fun _ => LogisticBias.score_bd _ _)
    (fun _ => LogisticBias.loss_grad _ _) l0 γ0 κ0 hN

/-- **Logistic regression in both groups with pairs of data.** The bias for a function of the first group has the bounds of the logistic
regression of this group alone, with the constant `max (1 / γ) (1 / √lam)`. -/
theorem logistic_pairs [MeasurableSpace (J → ι₁ × ι₂)] [MeasurableSingletonClass ((J → ι₁ × ι₂) × (J → ι₁ × ι₂))] {γ κ lam : ℝ}
    [Nonempty ι₁] [Nonempty ι₂] (a₁ : ι₁ → K) (y₁ : ι₁ → ℝ) (a₂ : ι₂ → Kᗮ) (y₂ : ι₂ → ℝ) (l0 : 0 < lam) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → ι₁ × ι₂) × (J → ι₁ × ι₂))) (_ : IsProbabilityMeasure ν),
      OwnSize (J := J) K (join K (fun x => ∑ i, log (1 + exp (-(y₁ i * ⟪a₁ i, x⟫))) + lam / 2 * ‖x‖ ^ 2)
          fun x => ∑ j, log (1 + exp (-(y₂ j * ⟪a₂ j, x⟫))) + lam / 2 * ‖x‖ ^ 2)
        (AnisoCollapse.score K (full (fun i => LogisticBias.score (a₁ i) (y₁ i)) lam) (full (fun j => LogisticBias.score (a₂ j) (y₂ j)) lam))
        (fun x => ∑ i, log (1 + exp (-(y₁ i * ⟪a₁ i, x⟫))) + lam / 2 * ‖x‖ ^ 2) (full (fun i => LogisticBias.score (a₁ i) (y₁ i)) lam)
        (pairs (err fun i => LogisticBias.score (a₁ i) (y₁ i)) (err fun j => LogisticBias.score (a₂ j) (y₂ j)))
        (fun _ => (Fintype.card ι₁ : ℝ)⁻¹) (err fun i => LogisticBias.score (a₁ i) (y₁ i)) ν κ γ (max (1 / γ) (1 / √lam)) := by
  have T := concave_target (l := fun i => LogisticBias.loss (a₁ i) (y₁ i)) (fun _ => LogisticBias.loss_smooth _ _)
    (fun _ => LogisticBias.score_bd _ _) (fun _ => LogisticBias.loss_grad _ _) (fun _ x w => TavgCor.logistic_concave _ _ x w) l0
  have P := pot_bounded (l := fun j => LogisticBias.loss (a₂ j) (y₂ j)) (fun _ => LogisticBias.loss_smooth _ _)
    (fun _ => LogisticBias.score_bd _ _) (fun _ => LogisticBias.loss_grad _ _) l0
  obtain ⟨u1, u2, u3⟩ := uniform_err (r := fun i => LogisticBias.score (a₁ i) (y₁ i)) fun _ => LogisticBias.score_bd _ _
  obtain ⟨v1, v2, v3⟩ := uniform_err (r := fun j => LogisticBias.score (a₂ j) (y₂ j)) fun _ => LogisticBias.score_bd _ _
  obtain ⟨ν, hν, -, h⟩ := pairs_size (J := J) (Pot.of T) (BlkSharp.const_sharp T γ0).1 P γ0 κ0 hN (fun _ => by positivity) u1
    (fun _ => by positivity) v1 u2 v2 u3 v3
  rw [Cd_low l0 γ0] at h
  exact ⟨ν, hν, h⟩

end blocks

section delocal

open StepExpansion ExplGrad ChainGenerator

variable {α : Type*} [Fintype α] [DecidableEq α] {P : α → E →L[ℝ] E} {U : E → ℝ} {s : E → E} {γ : ℝ}

/-- **The leading term of the error of averages in terms of the blocks** (`thm:delocal`(iii)). The numbers `a j` bound the velocity gradient
in the blocks for every solution of the Poisson equation for `f`. -/
theorem lead_le (p : BlkGeom.Pot U s) (B : BlkWeight.Split P) (γ0 : 0 < γ) {f : E → ℝ} {a : α → ℝ} (ha : BlkDeloc.Loc P s γ f a)
    {φ : E × E → ℝ} {c : ℝ} (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (e : ∀ z, gen s γ φ z = f z.1 - c) {T : ℝ} (T0 : 0 < T) :
    √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) / T) ≤ √(2 * γ * (∑ j, a j ^ 2) / T) := by
  obtain ⟨S, hs⟩ := p.force
  obtain ⟨q, ζ, q0, inw⟩ := p.inward
  have PP := GrowTheorem.prd_space one_pos p.smooth p.grad hs q0 inw
  have := PP.prob
  have g1 : ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤ ∑ j, a j ^ 2 := by
    refine (integral_mono (PP.int _ (SC_normsq ExplSize.quadN.nonneg (SC_gv ExplSize.quadN.nonneg t.1))) (integrable_const _)
      (ha.all B t e)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  gcongr

end delocal

end RTS.RvBEx
