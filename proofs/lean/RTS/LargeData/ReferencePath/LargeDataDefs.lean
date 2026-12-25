import RTS.LargeData.GaussianRates.GaussianRate
import RTS.Accuracy.GrowingNoise.SmallBatchRuns

/-!
# Large data sets with a fixed batch size: definitions (paper: `thm:large-data`)

For `N` data the algorithm takes steps `h = β / N`, and the batch size does not grow with `N`. The noise of one kick then has the size of the velocity, and `T N`
steps are of the order of `T` relaxation times of the posterior, whose width is of the order `N ^ (-1/2)`. The theorem compares a run with the chain of
`thm:step-rule` for the Gaussian target `N(m, (N H)⁻¹)`. Its errors are those of the scores at one point `q₀` near the mode `m`, and it uses the same batches
and refresh vectors.

* `Cmp`: what the comparison uses about the scores, the errors and the damping of a chain. The small number `e` is `N ^ (-1/2)`.
* `F1`, `F0`: one step of the chain and of its reference chain, as functions of the state and of the random numbers.
* `Data`: what is assumed of a data set. Nothing is assumed outside the ball of radius `r` around the mode.
* `score`, `err`, `unif`: the score of the posterior, the errors of the estimates from single data, and the uniform weights.
* `alg`, `ref`: one step of the algorithm and of its reference chain.
* `paths`: the joint law of the start, the batches and the refresh vectors.

The modules `BigPair*` and `BigMom*` prove the comparison under `Cmp`, `BigData*` and `BigAlgo` derive `Cmp` from `Data`, `BigWin` and `BigWarm` treat the stationary
law of the reference chain and the warm-up, and `BigPost`, `BigLogit` the posterior of convex losses and logistic regression.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigDefs

open RateEnergy GrowRuns
open ChainStep (mid)
open BatchVar (pr)
open CutSharp (pp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **What the comparison uses.** The batches `b` have the probabilities `p b`. The chain has the score `s`, the errors `n b` and the damping matrices `K b`, the
step `h` and the factor `c` of the refresh. The reference chain has the score `-H (y - m)`, the errors `n b q₀` and the damping `K b q₀`. All bounds are
stated for the kicks `h • s` and `h • n b`, whose size does not depend on `e`. -/
structure Cmp {B : Type*} [Fintype B] (p : B → ℝ) (H : E →L[ℝ] E) (s : E → E) (n : B → E → E) (K : B → E → E →L[ℝ] E) (m q₀ : E)
    (h c σ e C α : ℝ) : Prop where
  p0 : ∀ b, 0 ≤ p b
  p1 : ∑ b, p b = 1
  cs : Continuous s
  cn : ∀ b, Continuous (n b)
  cK : ∀ b, Continuous (K b)
  e0 : 0 < e
  e1 : e ≤ 1
  C1 : 1 ≤ C
  α0 : 0 < α
  α1 : α ≤ 1
  h0 : 0 < h
  hh : h ≤ C * e ^ 2
  c0 : 1 / 2 ≤ c
  c1 : c ≤ 1
  hc : 1 - c ≤ C * e ^ 2
  σ0 : 0 ≤ σ
  hσ : σ ^ 2 = 1 - c ^ 2
  hq : ‖q₀ - m‖ ≤ C * e
  mean : ∀ y, ∑ b, p b • n b y = 0
  firm : ∀ b y v, ‖K b y v‖ ^ 2 ≤ ⟪K b y v, v⟫
  gap : ∀ y v, α * ‖v‖ ^ 2 ≤ ⟪v - ∑ b, p b • K b y v, v⟫
  lipK : ∀ x y v, ∑ b, p b * ‖K b x v - K b y v‖ ^ 2 ≤ (C * ‖v‖ * ‖x - y‖) ^ 2
  lipn : ∀ x y, ∑ b, p b * (h * ‖n b x - n b y‖) ^ 2 ≤ (C * ‖x - y‖) ^ 2
  bdn : ∀ b y, h * ‖n b y‖ ≤ C
  bds : ∀ y, h * ‖s y‖ ≤ C
  lips : ∀ x y, h * ‖s x - s y‖ ≤ C * ‖x - y‖
  lin : ∀ y, h * ‖s y + H (y - m)‖ ≤ C * ‖y - m‖ ^ 2
  nH : ∀ x, h * ‖H x‖ ≤ C * ‖x‖

/-- One step of the chain. The random numbers `w` are the batch and the refresh vector. -/
noncomputable def F1 {B : Type*} (s : E → E) (n : B → E → E) (K : B → E → E →L[ℝ] E) (h c σ : ℝ) (z : E × E) (w : B × E) : E × E :=
  Fs s n K h c σ (z, w)

/-- One step of the reference chain, with the linear score `-H (y - m)` and with the errors and the damping at the point `q₀`. -/
noncomputable def F0 {B : Type*} (H : E →L[ℝ] E) (n : B → E → E) (K : B → E → E →L[ℝ] E) (m q₀ : E) (h c σ : ℝ) (z : E × E) (w : B × E) : E × E :=
  Fs (fun y => -H (y - m)) (fun b _ => n b q₀) (fun b _ => K b q₀) h c σ (z, w)

section data

variable {ι : Type*} [Fintype ι]

/-- **A data set.** `g i` is the gradient of the loss of datum `i`, with its share of the prior, `m` is a mode of the posterior and `H` the mean of the Hessians at the
mode. The gradients are bounded at the mode and have bounded first and second derivatives in the ball of radius `r` around it, in integrated form. The matrices
`H` and `N⁻¹ ∑ g_i(m) g_i(m)ᵀ` have the lower bounds `l` and `ς`. Outside the ball the gradients are only continuous. -/
structure Data (g : ι → E → E) (m : E) (H : E →L[ℝ] E) (κ l ς r : ℝ) : Prop where
  κ1 : 1 ≤ κ
  l0 : 0 < l
  ς0 : 0 < ς
  r0 : 0 < r
  cg : ∀ i, Continuous (g i)
  mode : ∑ i, g i m = 0
  size : ∀ i, ‖g i m‖ ≤ κ
  lip : ∀ i x y, ‖x - m‖ ≤ r → ‖y - m‖ ≤ r → ‖g i x - g i y‖ ≤ κ * ‖x - y‖
  lin : ∀ x, ‖x - m‖ ≤ r → ‖∑ i, g i x - (Fintype.card ι : ℝ) • H (x - m)‖ ≤ Fintype.card ι * (κ * ‖x - m‖ ^ 2)
  symm : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫
  low : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫
  top : ∀ x, ‖H x‖ ≤ κ * ‖x‖
  fisher : ∀ x, Fintype.card ι * (ς * ‖x‖ ^ 2) ≤ ∑ i, ⟪g i m, x⟫ ^ 2

/-- The score of the posterior. -/
noncomputable def score (g : ι → E → E) (y : E) : E := -∑ i, g i y

/-- The error of the estimate `-N g i` of the score from the datum `i`. -/
noncomputable def err (g : ι → E → E) (i : ι) (y : E) : E := -(Fintype.card ι : ℝ) • g i y - score g y

variable (ι) in
/-- The uniform weights of the data. -/
noncomputable def unif : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹

variable [FiniteDimensional ℝ E] {J : Type*} [Fintype J]

/-- **One step of Algorithm 2**: two halves of `|J|` uniform draws each, the scores `-N g i` of single data, the cut `3/2`, the refresh at the rate `γ`. The random
numbers `w` are the two halves and the refresh vector. -/
noncomputable def alg (g : ι → E → E) (h γ : ℝ) (z : E × E) (w : ((J → ι) × (J → ι)) × E) : E × E :=
  move h γ (3 / 2) (fun i y => -(Fintype.card ι : ℝ) • g i y) z w

/-- **One step of the reference chain**: the Gaussian target `N(m, (N H)⁻¹)` and the errors of the scores at the point `q₀`. -/
noncomputable def ref (g : ι → E → E) (H : E →L[ℝ] E) (m q₀ : E) (h γ : ℝ) (z : E × E) (w : ((J → ι) × (J → ι)) × E) : E × E :=
  RateAlgo.step (fun y => -((Fintype.card ι : ℝ) • H) (y - m)) (fun i _ => err g i q₀) h γ (z, w)

omit [FiniteDimensional ℝ E] in
theorem score_add_err (g : ι → E → E) (i : ι) (y : E) : score g y + err g i y = -(Fintype.card ι : ℝ) • g i y := by
  unfold err; abel

/-- The step of the algorithm in terms of the score and of the errors. -/
theorem alg_eq (g : ι → E → E) (h γ : ℝ) (z : E × E) (w : ((J → ι) × (J → ι)) × E) :
    alg g h γ z w = RateAlgo.step (score g) (err g) h γ (z, w) := by
  unfold alg move RateAlgo.step
  simp only [score_add_err]

/-- The step of the algorithm is `F1`. -/
theorem alg_F1 (hN : 2 ≤ Fintype.card J) (g : ι → E → E) (h γ : ℝ) :
    alg (J := J) g h γ = F1 (score g) (RateAlgo.nb (err g)) (RateAlgo.Kb (err g) h) h (RefreshExpansion.ca γ h) (RefreshExpansion.cs γ h) := by
  funext z w
  rw [alg_eq, F1, RateAlgo.step_eq hN]

/-- The step of the reference chain is `F0`. -/
theorem ref_F0 (hN : 2 ≤ Fintype.card J) (g : ι → E → E) (H : E →L[ℝ] E) (m q₀ : E) (h γ : ℝ) :
    ref (J := J) g H m q₀ h γ = F0 ((Fintype.card ι : ℝ) • H) (RateAlgo.nb (err g)) (RateAlgo.Kb (err g) h) m q₀ h (RefreshExpansion.ca γ h)
      (RefreshExpansion.cs γ h) := by
  funext z w
  rw [ref, F0, RateAlgo.step_eq hN]
  rfl

end data

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The random numbers of a run**: the start with the law `μ`, and in every step a batch with the law `ν` and a standard normal refresh vector, all independent. -/
noncomputable def paths {B : Type*} [MeasurableSpace B] (μ : Measure (E × E)) (ν : Measure B) [IsProbabilityMeasure ν] : Measure ((E × E) × (ℕ → B × E)) :=
  μ.prod (CostSequential.draws (ν.prod (stdGaussian E)))

instance {B : Type*} [MeasurableSpace B] (μ : Measure (E × E)) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (paths μ ν) := by unfold paths; infer_instance

end RTS.BigDefs
