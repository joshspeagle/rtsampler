import RTS.Optimality.PositionCovariance.PositionCovInstances
import RTS.Optimality.PositionCovariance.PositionCovUnique
import RTS.Optimality.PositionCovariance.PositionCovBias
import RTS.Optimality.FrictionMatrix.FrictionPoissonTheorem

/-!
# Friction from the batches: the final statements (paper: `thm:strong-general`, `cor:strong-cost`)

The covariance `Σ(x) = cov w ξ x` of the errors of the scores may depend on the position and on the direction. The friction matrix of
Algorithm 2 is `Γ(x) = fric w ξ γr γn x = γr I + γn Σ(x)`. The modules before this one take the Poisson equation for `Γ` as a hypothesis.
Here it is proved (`poisson`, from `FripMain`), and the theorems are stated without it. The only condition on `Γ` is a uniform
lower bound `g₀ > 0`. For `γr > 0` it holds with `g₀ = γr` for all errors (`CovaAlgo.low_refresh`).

* `algo`: the error of averages from every start and the bias of every stationary law, of order `√h`, or `h` if the third moments vanish.
* `bias`: the term of order `√h` in the bias.
* `field`: a bound for the main term by a field `X` with `∇ · X + s · X = f - E_π f`.
* `cost`, `optimal`: the number of gradients of single data points times the mean squared error, in general and without a refresh.
* `logistic`, `logistic_mean`, `wave_run`, `wave_mean`: instances, with no hypothesis left.
* `few_data`: the errors of at most `D` data do not act in every direction, so `γr = 0` is excluded for them.

A stationary law exists by `CovaStat.exists_law`, and for `γr > 0` there is exactly one by `CovaUniq.unique_law`.

The modules in the order of the proof: `CovaEnergy` (one energy for all friction matrices between two bounds), `CovaStep` (one step),
`CovaKick` (size and mean of the kick), `CovaDrift` (the weight contracts), `CovaKit` (the theorem for a general batch), `CovaAlgo` (the
batch of the algorithm), `CovaStat`, `CovaUniq`, `CovaBias`, `CovaCost`, `CovaInst`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.CovaMain

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds MinibatchBias MinibatchTheorem MinibatchInstances ExplGrad TavgAlgo
open CutSharp BatchVar GrowData GrowKernel GrowExpand DuoForm DuoMatrix StrnAlgo StrnCase CovaAlgo CovaInst
open HypoSize (Target)
open LogisticBias (score err full)
open ExplThird (tri)
open FricDefs (Solv)

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type v} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {s : E → E} {ξ : ι → E → E} {w' : ι → ℝ}
variable {U : E → ℝ} {S : ℕ → ℝ} {α ζ g₀ κ γr γn : ℝ} {j : ℕ}

/-- **The Poisson equation for the friction matrix of the algorithm.** For every function `g` of slow growth the equation
`genM s Γ φ = g - ∫ g` has a solution of slow growth. -/
theorem poisson (g1 : 0 ≤ γr) (g2 : 0 ≤ γn) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S)
    (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (w0 : ∀ i, 0 ≤ w' i) (hξ : ∀ i, BD (ξ i))
    (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, fric w' ξ γr γn x a⟫) :
    Solv s (fric w' ξ γr γn) (volume.tilted fun x => -U x) :=
  FripMain.fields hU gr hs α0 inw hξ w0 g1 g2 (fric_apply w' ξ γr γn) g0 lo

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Without a refresh the friction matrix is `γn Σ(x)`. -/
theorem low_batch (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, cov w' ξ x a⟫) (g2 : 0 ≤ γn) (x a : E) :
    γn * g₀ * ‖a‖ ^ 2 ≤ ⟪a, fric w' ξ 0 γn x a⟫ := by
  have e : fric w' ξ 0 γn x a = γn • cov w' ξ x a := by rw [fric_apply, cov_apply, zero_smul, zero_add]
  rw [e, inner_smul_right, mul_assoc]; exact mul_le_mul_of_nonneg_left (lo x a) g2

/-- The Poisson equation without a refresh, if the covariance has the lower bound `g₀`. This is the hypothesis `hS` of `CovaCost.optimal`. -/
theorem poisson_batch (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (w0 : ∀ i, 0 ≤ w' i) (hξ : ∀ i, BD (ξ i)) (g0 : 0 < g₀)
    (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, cov w' ξ x a⟫) (γn : ℝ) (g2 : 0 < γn) :
    Solv s (fric w' ξ 0 γn) (volume.tilted fun x => -U x) :=
  poisson le_rfl g2.le hU gr hs α0 inw w0 hξ (mul_pos g2 g0) (low_batch lo g2.le)

section algorithm

variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- **The theorem for Algorithm 2 when the batches supply friction.** The target is `exp (-U)`, with a score `s` whose derivatives are bounded
and which points inward. The errors `ξ i` have mean zero and are bounded together with all their derivatives, and `Γ(x) = γr I + γn Σ(x)` has a
uniform lower bound. The refresh friction `γr` may be zero. `StrongRunM` has the statement: the Poisson equation for a function `f` of the position has a solution
`φ`. For every solution, every small step `h`, every start `z₀` and every number `k` of steps the root of the mean squared error of the average
of `f` is at most `√(2 E[∇_v φ · Γ ∇_v φ] / (k h)) + C exp (θ |z₀|²) (1 / (k h) + √h ^ j)`, and the bias of every stationary law is at most
`C √h ^ j`. The order is `j = 1`, and `j = 2` if the third moments of the errors vanish. -/
theorem algo (g1 : 0 ≤ γr) (g2 : 0 < γn) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1)
    (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w' i • ξ i x = 0) (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, fric w' ξ γr γn x a⟫)
    (hν : ∀ b, ν.real {b} = pp (pr w') b) (hj : j = 1 ∨ j = 2 ∧ ∀ x e u, tri w' (fun i => ξ i x) e u = 0) :
    StrongRunM.{w} (J := J) ν κ γr γn s ξ (fric w' ξ γr γn) (volume.tilted fun x => -U x) j :=
  CovaAlgo.algo.{w} g1 g2 hU gr hs α0 inw κ0 hN w0 w1 hξ m0 g0 lo hν (poisson g1 g2.le hU gr hs α0 inw w0 hξ g0 lo) hj

/-- **The term of order `√h` in the bias** of every stationary law. The mean of `cub w' ξ φ` is that of the third derivatives of `φ` in the
velocity, contracted with the third moments of the errors. -/
theorem bias (g1 : 0 ≤ γr) (g2 : 0 < γn) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1)
    (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w' i • ξ i x = 0) (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, fric w' ξ γr γn x a⟫)
    (hν : ∀ b, ν.real {b} = pp (pr w') b) {f : E → ℝ} (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1)) {p : ℕ} {D : ℝ}
    (hD : ∀ x, |f x| ≤ D * (1 + ‖x‖ ^ 2) ^ p) {φ : E × E → ℝ} (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (e : ∀ z, genM s (fric w' ξ γr γn) φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -U x) :
    ∃ h₂, 0 < h₂ ∧ ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      Stat {0} (Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h) μ →
      |∫ z, f z.1 ∂μ - ∫ x, f x ∂(volume.tilted fun x => -U x) - √h * (2 * γn * √(2 * γn) / (3 * √(2 * Fintype.card J)) *
        ∫ z, StrnThird.cub w' ξ φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E))| ≤ C * h :=
  CovaBias.algo_lead g1 g2 hU gr hs α0 inw κ0 hN w0 w1 hξ m0 g0 lo hν (poisson g1 g2.le hU gr hs α0 inw w0 hξ g0 lo) hf hD t e

/-- **The cost.** The number `k (2 |J|)` of gradients of single data points times the mean squared error is at most
`(2 B / h) (E [∇_v φ · Γ ∇_v φ] + ε)`, for a small step `h`, a long time `T = k h` and a small `T h ^ j`. -/
theorem cost (g1 : 0 ≤ γr) (g2 : 0 < γn) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1)
    (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w' i • ξ i x = 0) (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, fric w' ξ γr γn x a⟫)
    (hν : ∀ b, ν.real {b} = pp (pr w') b) (hj : j = 1 ∨ j = 2 ∧ ∀ x e u, tri w' (fun i => ξ i x) e u = 0) {f : E → ℝ}
    (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1)) {p : ℕ} {A : ℝ} (hA : ∀ x, |f x| ≤ A * (1 + ‖x‖ ^ 2) ^ p)
    {φ : E × E → ℝ} (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (e : ∀ z, genM s (fric w' ξ γr γn) φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -U x) (z₀ : E × E) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ k : ℕ, 0 < k → 1 ≤ δ * (k * h) → k * h * h ^ j ≤ δ →
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0)
        (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        Run Q ℱ (fun i y => s y + loud J γn ξ h i y) ν h γr κ (dirac z₀) u z →
        k * (2 * Fintype.card J) * ∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂Q ≤
          2 * (2 * Fintype.card J) / h *
            ((∫ z, ⟪gv φ z, fric w' ξ γr γn z.1 (gv φ z)⟫ ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) + ε) :=
  CovaCost.cost (algo.{u, v, w} g1 g2 hU gr hs α0 inw κ0 hN w0 w1 hξ m0 g0 lo hν hj) (fun x a => le_trans (by positivity) (lo x a)) hf hA t e
    z₀ ε0

/-- **The cost without a refresh**, if the covariance `Σ(x)` of the errors has a uniform lower bound. For every field `X` with
`∇ · X + s · X = f - E_π f` and every `ε > 0` there is `Γ` such that for every friction parameter `γn ≥ Γ` the number `k (2 |J|)` of gradients
of single data points times the mean squared error is at most `(2 B γn / h) (E_π [X · Σ X] + ε)`, for a small step `h`, a long time `T = k h`
and a small `T h ^ j`. -/
theorem optimal (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1)
    (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w' i • ξ i x = 0) (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, cov w' ξ x a⟫)
    (hν : ∀ b, ν.real {b} = pp (pr w') b) (hj : j = 1 ∨ j = 2 ∧ ∀ x e u, tri w' (fun i => ξ i x) e u = 0) {f : E → ℝ}
    (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1)) {p : ℕ} {A : ℝ} (hA : ∀ x, |f x| ≤ A * (1 + ‖x‖ ^ 2) ^ p)
    {X : E → E} (sX : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => X z.1)
    (l : ∀ x, pdiv s X x = f x - ∫ y, f y ∂volume.tilted fun x => -U x) (z₀ : E × E) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∀ γn : ℝ, Γ ≤ γn → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ k : ℕ, 0 < k → 1 ≤ δ * (k * h) →
      k * h * h ^ j ≤ δ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0)
        (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        Run Q ℱ (fun i y => s y + loud J γn ξ h i y) ν h 0 κ (dirac z₀) u z →
        k * (2 * Fintype.card J) *
            ∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂Q ≤
          2 * (2 * Fintype.card J) * γn / h * ((∫ x, ⟪X x, cov w' ξ x (X x)⟫ ∂volume.tilted fun x => -U x) + ε) :=
  CovaCost.optimal hU gr hs α0 inw κ0 hN w0 w1 hξ m0 g0 lo hν (poisson_batch hU gr hs α0 inw w0 hξ g0 lo) hj hf hA sX l z₀ ε0

end algorithm

/-- **A bound for the main term** by a field `X` with `∇ · X + s · X = f - E_π f`, for the friction matrix `Γ(x)` of the algorithm with the lower
bound `g₀`: `E [∇_v φ · Γ ∇_v φ] ≤ E_π [X · Γ X] + g₀⁻¹ E_π |∇X|²`. -/
theorem field (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hξ : ∀ i, BD (ξ i)) (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, fric w' ξ γr γn x a⟫)
    {f : E → ℝ} (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1)) {φ : E × E → ℝ} (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    {c : ℝ} (e : ∀ z, genM s (fric w' ξ γr γn) φ z = f z.1 - c) {X : E → E} (sX : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => X z.1)
    (l : ∀ x, pdiv s X x = f x - c) :
    ∫ z, ⟪gv φ z, fric w' ξ γr γn z.1 (gv φ z)⟫ ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
      ∫ x, ⟪X x, fric w' ξ γr γn x (X x)⟫ ∂(volume.tilted fun x => -U x) +
        g₀⁻¹ * ∫ x, ∑ i, ‖fderiv ℝ X x (stdOrthonormalBasis ℝ E i)‖ ^ 2 ∂volume.tilted fun x => -U x := by
  have fe : ∀ x a, fric w' ξ γr γn x a = γr • a + γn • cov w' ξ x a := fun x a => by rw [fric_apply, cov_apply]
  have bG : BD (fric w' ξ γr γn) := (BD.const _).add ((bd_cov hξ).smul γn)
  exact CovaCost.high (ExplSize.quadN (E := E)) (GrowTheorem.prd_space one_pos hU gr hs α0 inw) (HypoBoch.scs_space hs)
    (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) (CovaCost.SC_bd (ExplSize.quadN (E := E)).nonneg bG)
    (fun x a b => by rw [fe, fe, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      cov_symm, real_inner_comm]) g0 lo t e hf.1 sX (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) l

omit [MeasurableSpace E] [BorelSpace E] in
/-- **A limit of the case without a refresh.** The errors of `N ≤ D` data have mean zero, so there is a direction in which none of them acts, and
the covariance has no positive lower bound. -/
theorem few_data (x : E) (hw : ∃ i, w' i ≠ 0) (m0 : ∑ i, w' i • ξ i x = 0) (hι : Fintype.card ι ≤ Module.finrank ℝ E) :
    (∃ a : E, a ≠ 0 ∧ cov w' ξ x a = 0) ∧ ¬ ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, cov w' ξ x a⟫ := by
  have dep : ¬ LinearIndependent ℝ fun i => ξ i x := Fintype.not_linearIndependent_iff.mpr ⟨w', m0, hw⟩
  have lt : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => ξ i x)) < Fintype.card ι :=
    lt_of_le_of_ne (finrank_range_le_card _) fun h => dep (linearIndependent_iff_card_eq_finrank_span.mpr h.symm)
  have ne : Submodule.span ℝ (Set.range fun i => ξ i x) ≠ ⊤ := fun h => by
    rw [h, finrank_top] at lt; omega
  have ob : (Submodule.span ℝ (Set.range fun i => ξ i x))ᗮ ≠ ⊥ := fun h => ne (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨a, ha, a0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ob
  have z : cov w' ξ x a = 0 := by
    rw [cov_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [(Submodule.mem_orthogonal _ a).mp ha _ (Submodule.subset_span ⟨i, rfl⟩), zero_smul, smul_zero]
  refine ⟨⟨a, a0, z⟩, fun ⟨g, g0, lo⟩ => ?_⟩
  have := lo a
  rw [z, inner_zero_right] at this
  have : 0 < g * ‖a‖ ^ 2 := by have := norm_pos_iff.mpr a0; positivity
  linarith

section instances

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A linear function has derivatives of at most exponential growth. -/
theorem cx_mean (e : E) : OverDeriv.Cx fun x : E => ⟪e, x⟫ := by
  refine ⟨(innerSL ℝ e).contDiff, fun i => ⟨‖e‖, 1, norm_nonneg _, zero_le_one, fun z => ?_⟩⟩
  refine (DerivNorm.dn_linear (innerSL ℝ e) i z).trans ?_
  rw [innerSL_apply_norm, one_mul]
  gcongr
  have := add_one_le_exp ‖z‖
  have := exp_le_exp.mpr (OverDrift.norm_le_V z)
  linarith

/-- **Logistic regression with the errors of its own scores**, for every data set `(a i, y i)`, a Gaussian prior of precision `lam` and a positive
refresh friction. A batch consists of independent uniform draws from the data, and the errors at the step `h` are `√(2 B γn / h)` times the errors
of the scores. No hypothesis is left. -/
theorem logistic {I : Type*} [Fintype I] [Nonempty I] (a : I → E) (y : I → ℝ) {lam : ℝ} (l0 : 0 < lam) (g1 : 0 < γr) (g2 : 0 < γn)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) [MeasurableSpace (J → I)] [MeasurableSingletonClass ((J → I) × (J → I))] :
    ∃ (ν : Measure ((J → I) × (J → I))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr fun _ => (Fintype.card I : ℝ)⁻¹) b) ∧
      StrongRunM.{w} (J := J) ν κ γr γn (full (fun i => score (a i) (y i)) lam) (err fun i => score (a i) (y i))
        (fric (fun _ => (Fintype.card I : ℝ)⁻¹) (err fun i => score (a i) (y i)) γr γn)
        (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2)) 1 := by
  have T := logistic_target (E := E) a y l0
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨w0, w1, bξ, m0⟩ := DuoSize.err_ok fun i => LogisticBias.score_bd (a i) (y i)
  exact CovaInst.logistic.{u, v, w} a y l0 g1 g2 κ0 hN (poisson g1.le g2.le T.smooth T.grad hs α0 inw w0 bξ g1 (low_refresh w0 g2.le))

/-- **The posterior mean in logistic regression**, in the direction `e`, with the errors of its own scores. For every field `X` with
`∇ · X + s · X = e · x - E_π (e · x)`, every small step `h` and every long time `k h` with a small `k h²` there is a run from `z₀`, and the number
`k (2 |J|)` of gradients of single data points times its mean squared error is at most
`(2 B / h) (E_π [X · Γ X] + γr⁻¹ E_π |∇X|² + ε)`. -/
theorem logistic_mean {I : Type w} [Fintype I] [Nonempty I] (a : I → E) (y : I → ℝ) {lam : ℝ} (l0 : 0 < lam) (g1 : 0 < γr) (g2 : 0 < γn)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) [MeasurableSpace (J → I)] [MeasurableSingletonClass ((J → I) × (J → I))] (e : E) (z₀ : E × E)
    {X : E → E} (sX : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => X z.1)
    (l : ∀ x, pdiv (full (fun i => score (a i) (y i)) lam) X x =
      ⟪e, x⟫ - ∫ x, ⟪e, x⟫ ∂volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2)) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ (ν : Measure ((J → I) × (J → I))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr fun _ => (Fintype.card I : ℝ)⁻¹) b) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ k : ℕ, 0 < k → 1 ≤ δ * (k * h) → k * h * h ^ 1 ≤ δ →
        ∃ (Q : Measure ((E × E) × (ℕ → ((J → I) × (J → I)) × E))) (ℱ : Filtration ℕ inferInstance) (u : _) (z : _), IsProbabilityMeasure Q ∧
          Run Q ℱ (fun i x => full (fun i => score (a i) (y i)) lam x + loud J γn (err fun i => score (a i) (y i)) h i x) ν h γr κ
            (dirac z₀) u z ∧
          k * (2 * Fintype.card J) * ∫ o, ((∑ i ∈ range k, ⟪e, (z (i + 1) o).1⟫) / k -
              ∫ x, ⟪e, x⟫ ∂volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2)) ^ 2 ∂Q ≤
            2 * (2 * Fintype.card J) / h *
              ((∫ x, ⟪X x, fric (fun _ => (Fintype.card I : ℝ)⁻¹) (err fun i => score (a i) (y i)) γr γn x (X x)⟫
                  ∂volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2)) +
                γr⁻¹ * (∫ x, ∑ i, ‖fderiv ℝ X x (stdOrthonormalBasis ℝ E i)‖ ^ 2
                  ∂volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2)) + ε) := by
  have T := logistic_target (E := E) a y l0
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨w0, w1, bξ, m0⟩ := DuoSize.err_ok fun i => LogisticBias.score_bd (a i) (y i)
  have gr : ∀ x : E, |⟪e, x⟫| ≤ ‖e‖ * (1 + ‖x‖ ^ 2) ^ 1 := fun x => by
    refine (abs_real_inner_le_norm e x).trans ?_
    gcongr
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  obtain ⟨ν, hν, hb, H⟩ := logistic.{u, v, max u v w} (J := J) (κ := κ) a y l0 g1 g2 κ0 hN
  have hf := (ExplSize.mean_fn (E := E) e).1
  obtain ⟨φ, t, eφ⟩ := (H (fun x => ⟪e, x⟫) hf 1 ‖e‖ gr).1
  have lo := low_refresh (E := E) (ξ := err fun i => score (a i) (y i)) (γr := γr) (γn := γn) w0 g2.le
  have hi := field T.smooth T.grad hs α0 inw bξ g1 lo hf t eφ sX l
  obtain ⟨δ, δ0, D⟩ := CovaCost.cost H (fun x b => le_trans (by positivity) (lo x b)) hf gr t eφ z₀ ε0
  refine ⟨ν, hν, hb, δ, δ0, fun h h0 h1 k hk c1 c2 => ?_⟩
  obtain ⟨Q, ℱ, u, z, hQ, R⟩ := run_exists (J := J) (ν := ν)
    (fun i x => full (fun i => score (a i) (y i)) lam x + loud J γn (err fun i => score (a i) (y i)) h i x) h γr κ (dirac z₀)
  refine ⟨Q, ℱ, u, z, hQ, R, (D h h0 h1 k hk c1 c2 Q ℱ u z R).trans ?_⟩
  gcongr

variable [Nontrivial E] {η lam : ℝ}

/-- **Errors whose covariance depends on the position**: `± √D (1 + σ(e_j · x)) e_j` with the logistic function `σ`. The refresh friction may be
zero, and the order of the error is `h`. No hypothesis is left. -/
theorem wave_run (T : Target U s η lam) (g1 : 0 ≤ γr) (g2 : 0 < γn) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → Ix E) × (J → Ix E))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (wx E)) b) ∧
      StrongRunM.{w} (J := J) ν κ γr γn s wave (fric (wx E) wave γr γn) (volume.tilted fun x => -U x) 2 := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  refine CovaInst.wave_run.{u, v, w} T g1 g2 κ0 hN (poisson (g₀ := γn) g1 g2.le T.smooth T.grad hs α0 inw wx_pos wave_bd g2 fun x a => ?_)
  have e : fric (wx E) wave γr γn x a = γr • a + γn • cov (wx E) wave x a := by rw [fric_apply, cov_apply]
  rw [e, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have := mul_le_mul_of_nonneg_left (wave_low x a) g2.le
  nlinarith [mul_nonneg g1 (sq_nonneg ‖a‖)]

/-- **The cost of the posterior mean without a refresh** for these errors, in the direction `e`. There is a field `X` of the class with
`∇ · X + s · X = e · x - E_π (e · x)`. For every such field and every large friction parameter `γn` there is a run from `z₀` for every small step
and every long time, and `k (2 |J|)` times its mean squared error is at most `(2 B γn / h) (E_π [X · Σ X] + ε)`. -/
theorem wave_mean (T : Target U s η lam) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (e : E) (z₀ : E × E) :
    (∃ X : E → E, SC (fun z : E × E => ‖z‖ ^ 2) (fun z : E × E => X z.1) ∧
      ∀ x, pdiv s X x = ⟪e, x⟫ - ∫ y, ⟪e, y⟫ ∂volume.tilted fun x => -U x) ∧
    ∀ X : E → E, SC (fun z : E × E => ‖z‖ ^ 2) (fun z : E × E => X z.1) →
      (∀ x, pdiv s X x = ⟪e, x⟫ - ∫ y, ⟪e, y⟫ ∂volume.tilted fun x => -U x) → ∀ ε : ℝ, 0 < ε →
    ∃ (ν : Measure ((J → Ix E) × (J → Ix E))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (wx E)) b) ∧
      ∃ Γ : ℝ, 0 < Γ ∧ ∀ γn, Γ ≤ γn → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ k : ℕ, 0 < k → 1 ≤ δ * (k * h) →
        k * h * h ^ 2 ≤ δ → ∃ (Q : Measure ((E × E) × (ℕ → ((J → Ix E) × (J → Ix E)) × E))) (ℱ : Filtration ℕ inferInstance) (u : _) (z : _),
          IsProbabilityMeasure Q ∧ Run Q ℱ (fun i x => s x + loud J γn wave h i x) ν h 0 κ (dirac z₀) u z ∧
          k * (2 * Fintype.card J) *
              ∫ o, ((∑ i ∈ range k, ⟪e, (z (i + 1) o).1⟫) / k - ∫ x, ⟪e, x⟫ ∂volume.tilted fun x => -U x) ^ 2 ∂Q ≤
            2 * (2 * Fintype.card J) * γn / h * ((∫ x, ⟪X x, cov (wx E) wave x (X x)⟫ ∂volume.tilted fun x => -U x) + ε) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  exact ⟨exists_field T (cx_mean e), fun X sX l ε ε0 => CovaInst.wave_mean T κ0 hN
    (poisson_batch T.smooth T.grad hs α0 inw wx_pos wave_bd one_pos wave_low) e z₀ sX l ε0⟩

end instances

end RTS.CovaMain
