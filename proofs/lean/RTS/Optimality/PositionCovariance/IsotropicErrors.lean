import RTS.Optimality.PositionCovariance.PositionCovAlgorithm

/-!
# Errors with the covariance `I` (paper: `thm:strong-general`, `cor:strong-cost`)

If the errors of the scores have the covariance `I` at every position, the friction matrix `fric w ξ γr γn` is `(γr + γn) I` (`fric_iso`) and its
Poisson equation is that of the constant friction `γr + γn` (`solv_iso`, `gen_iso`). `iso_run` is the theorem for the algorithm in terms of this
friction, as a case of `CovaAlgo.algo`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.CovaInst

open StepExpansion StepBias ChainStep ChainGenerator ChainBounds MinibatchTheorem MinibatchInstances CutSharp BatchVar GrowData DuoMatrix
  StrnAlgo CovaAlgo
open ExplThird (tri)
open FricDefs (Solv)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {ι : Type*} [Fintype ι] {w' : ι → ℝ} {ξ : ι → E → E} {γr γn : ℝ}

omit [FiniteDimensional ℝ E] in
theorem fric_iso (iso : ∀ x e, ∑ i, w' i • ⟪ξ i x, e⟫ • ξ i x = e) (γr γn : ℝ) :
    fric w' ξ γr γn = fun _ => (γr + γn) • ContinuousLinearMap.id ℝ E := by
  funext x; ext a
  rw [fric_apply, iso, ← add_smul]; rfl

omit [FiniteDimensional ℝ E] in
/-- The quadratic form of the friction matrix. -/
theorem quad_iso (iso : ∀ x e, ∑ i, w' i • ⟪ξ i x, e⟫ • ξ i x = e) (x a : E) : ⟪a, fric w' ξ γr γn x a⟫ = (γr + γn) * ‖a‖ ^ 2 := by
  rw [fric_iso iso]; simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]

/-- The generator is that of the constant friction. -/
theorem gen_iso {s : E → E} (iso : ∀ x e, ∑ i, w' i • ⟪ξ i x, e⟫ • ξ i x = e) {φ : E × E → ℝ}
    (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (z : E × E) : genM s (fric w' ξ γr γn) φ z = gen s (γr + γn) φ z := by
  rw [fric_iso iso, genM_one (fun z => sq_nonneg _) t.1]

variable [MeasurableSpace E] [BorelSpace E] {s : E → E} {U : E → ℝ} {S : ℕ → ℝ} {α ζ : ℝ}

/-- **The Poisson equation for isotropic errors** is that of the constant friction `γr + γn`. -/
theorem solv_iso (g : 0 < γr + γn) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (iso : ∀ x e, ∑ i, w' i • ⟪ξ i x, e⟫ • ξ i x = e) :
    Solv s (fric w' ξ γr γn) (volume.tilted fun x => -U x) := fun q hq => by
  obtain ⟨φ, t, e⟩ := poisson_space g hU gr hs α0 inw q hq
  exact ⟨φ, t, fun z => by rw [gen_iso iso t, e]⟩

variable {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
  {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {κ : ℝ} {j : ℕ}

/-- **The theorem for the algorithm** on the whole space, with the hypotheses of `NfxBias.algo2` and the covariance `I` of the errors `ξ i x` at
every `x`. The refresh friction may be zero. The order is `j = 1`, and `j = 2` if the third moments vanish. -/
theorem iso_run (g1 : 0 ≤ γr) (g2 : 0 < γn) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S)
    (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i)
    (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w' i • ξ i x = 0)
    (iso : ∀ x e, ∑ i, w' i • ⟪ξ i x, e⟫ • ξ i x = e) (hν : ∀ b, ν.real {b} = pp (pr w') b)
    (hj : j = 1 ∨ j = 2 ∧ ∀ x e u, tri w' (fun i => ξ i x) e u = 0) :
    StrongRun.{w} (J := J) ν κ γr γn s ξ (volume.tilted fun x => -U x) j := by
  have g : 0 < γr + γn := by linarith
  have H := CovaAlgo.algo.{w} g1 g2 hU gr hs α0 inw κ0 hN w0 w1 hξ m0 g (fun x a => (quad_iso iso x a).ge) hν
    (solv_iso g hU gr hs α0 inw iso) hj
  intro f hf p A hA
  obtain ⟨⟨φ, t, e⟩, K⟩ := H f hf p A hA
  refine ⟨⟨φ, t, fun z => by rw [← gen_iso iso t, e]⟩, fun φ t e θ θ0 => ?_⟩
  have := K φ t (fun z => by rw [gen_iso iso t, e]) θ θ0
  simpa only [quad_iso iso, integral_const_mul, ← mul_assoc] using this

end RTS.CovaInst
