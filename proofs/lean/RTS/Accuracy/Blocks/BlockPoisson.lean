import RTS.Accuracy.Blocks.BlockGeometry

/-!
# The bias coefficient and the velocity gradient (paper: `cor:blocks`)

`coef_in`: both terms of the bias coefficient are means of `⟨∇_v φ, W⟩`, for every solution `φ` of the Poisson equation.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkAlgo

open KineticRefresh StepExpansion StepSplitting SplitStep BiasFormula MinibatchBias BatchVar ExplGrad ExplNoise ExplThird ExplAlgo
  ExplFull ExplBound MinibatchTheorem MinibatchInstances NfxBias AlgoTwo TargetLaw HypoGrad HypoSize AnisoCollapse BlkGeom
open ChainBounds (Force)
open ChainStep (Pk)
open CutSharp (nv Rb pp BatchP noiseP Kx half_batch batch_ok bd_av bd_Rb BD)
open StepLyap (Vq Vq_nonneg)
open ExplSize (quadN)
open ChainGenerator (gauss_second)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Submodule ℝ E}

section general
variable [MeasurableSpace E] [BorelSpace E] {β : Type*} [Fintype β] [MeasurableSpace β] {N : E × E → ℝ} {Γ : Set E}
  {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν]
  {Kh : ℝ → β → E → E →L[ℝ] E} {M' : ℕ → ℝ} {h₀ R γ : ℝ} {r : E → E} {μ : Measure E} {U : E → ℝ} {s : E → E}

/-- **Both terms of the bias coefficient** are means of inner products with the velocity gradient, for every batch. -/
theorem coef_in (G : Good N Γ r μ U s γ) (B : BatchP Γ n Sh ν Kh M' h₀ R) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : ContDiff ℝ ∞ s) {φ : E × E → ℝ} (h : Test N Γ φ) :
    SC N (X s n Sh ν) ∧ SC N (fun z => W0 s z + X s n Sh ν z) ∧
      ∫ z, noiseTerm s n Sh ν φ z ∂(μ.tilted fun x => -U x).prod (stdGaussian E) =
        ∫ z, ⟪gv φ z, X s n Sh ν z⟫ ∂(μ.tilted fun x => -U x).prod (stdGaussian E) ∧
      ∫ z, T0 s γ φ z ∂(μ.tilted fun x => -U x).prod (stdGaussian E) +
          ∫ z, noiseTerm s n Sh ν φ z ∂(μ.tilted fun x => -U x).prod (stdGaussian E) =
        ∫ z, ⟪gv φ z, W0 s z + X s n Sh ν z⟫ ∂(μ.tilted fun x => -U x).prod (stdGaussian E) := by
  obtain ⟨g', W, S, a, κ, K, L, C, c', T, hc, q1, q2⟩ := G
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨θ, θ0, iV⟩ := T.iV
  have Q := quad_of_sys Y
  have P : Prd (Vq a W) Γ s (μ.tilted fun x => -U x) := prd Q T.base T.smooth T.grad T.pU T.iU (scs T) θ0 iV
  obtain ⟨R', l, H, Li, hl⟩ := noiseP T B
  have t := test_swap hc q2 h
  have sym := hess_sym hU gr hs
  have sX := SC_X (.of_quad Q) H.alg
  have sW := SC_W0 (.of_quad Q) (scs T) hs
  have sWX := sW.add sX
  refine ⟨⟨sX.1, fun k => slow_swap hc q1 (sX.2 k)⟩, ⟨sWX.1, fun k => slow_swap hc q1 (sWX.2 k)⟩, noise_ibp (.of_quad Q) P H.alg t.1, ?_⟩
  rw [full_ibp (.of_quad Q) P H.alg hs sym t γ, noise_ibp (.of_quad Q) P H.alg t.1,
    ← integral_add (P.int _ (SC_inner Q.nonneg (SC_gv Q.nonneg t.1) sW)) (P.int _ (SC_inner Q.nonneg (SC_gv Q.nonneg t.1) sX))]
  simp only [← inner_add_right]

end general

section algebra
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E} {s : E → E} {s₁ : K → K}

omit [FiniteDimensional ℝ E] in
/-- Bounded smooth fields are slow. -/
theorem SC_bd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} (h : BD f) :
    SC (fun z : E × E => ‖z‖ ^ 2) fun z => f z.1 := by
  choose S hS using h.2
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun z => sq_nonneg _
  refine MinibatchTheorem.SC_pos V0 h.1 ?_ fun i _ x => hS i x
  refine (Slow.const V0 (S 0)).mono fun z => ?_
  have := hS 0 z.1
  rw [norm_iteratedFDeriv_zero] at this
  rw [abs_of_nonneg (norm_nonneg _)]
  exact this.trans (le_abs_self _)

end algebra

end RTS.BlkAlgo
