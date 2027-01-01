import RTS.Accuracy.BiasSize.AlgorithmNoiseField
import RTS.Accuracy.BiasSize.FullGradientTermGradient
import RTS.Accuracy.Contraction.StronglyLogConcave

/-!
# The second moment of the field of the bias coefficient (paper: `prop:bias-size`)

`W_fiber`: the second moment over the velocity of the whole field `W = W₀ + X` for two halves of `N` draws, `B = 2 N`:
`|d|² + 2 |G|²` with `d = -Ds s / 4 - Δs / 8 + Σ₁ s / (4 B)` and the third-order tensor `G = D³L / 24 - T₃ / (3 B²)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.ExplBound

open KineticRefresh StepExpansion StepSplitting SplitStep BiasFormula MinibatchBias BatchVar ExplGrad ExplNoise ExplThird
  ExplAlgo ExplFull TargetLaw MinibatchTheorem MinibatchInstances
open CutSharp (nv Rb pp BatchP noiseP)
open ChainGenerator (gen)
open StepLyap (Vq Vq_nonneg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section symmetry
variable {U : E → ℝ} {s : E → E}

/-- The derivative of a score is symmetric. -/
theorem hess_sym (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : ContDiff ℝ ∞ s) (x a c : E) :
    ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫ := by
  have e : fderiv ℝ U = fun y => -(innerSL ℝ (s y)) := by
    funext y; ext w; rw [gr]; rfl
  have h : ∀ a c, fderiv ℝ (fderiv ℝ U) x a c = -⟪fderiv ℝ s x a, c⟫ := fun a c => by
    have h1 : HasFDerivAt (fun y => -(innerSL ℝ (s y))) (-((innerSL ℝ).comp (fderiv ℝ s x))) x :=
      (((innerSL ℝ).hasFDerivAt).comp x ((hs.differentiable (by simp)).differentiableAt.hasFDerivAt)).neg
    rw [e, h1.fderiv]; rfl
  have k := (hU.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)).eq a c
  rw [h, h, neg_inj] at k
  rw [k, real_inner_comm]

/-- The second derivative of a smooth map is symmetric. -/
theorem second_swap (hs : ContDiff ℝ ∞ s) (x a c : E) : fderiv ℝ (fderiv ℝ s) x a c = fderiv ℝ (fderiv ℝ s) x c a :=
  (hs.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)).eq a c

theorem third_sym (hs : ContDiff ℝ ∞ s) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) (x k a c : E) :
    ⟪fderiv ℝ (fderiv ℝ s) x k a, c⟫ = ⟪a, fderiv ℝ (fderiv ℝ s) x k c⟫ := by
  have d := (((hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt.hasFDerivAt (x := x))
  have h1 : HasFDerivAt (fun y => ⟪fderiv ℝ s y a, c⟫) _ x :=
    (d.clm_apply (hasFDerivAt_const a x)).inner ℝ (hasFDerivAt_const c x)
  have h2 : HasFDerivAt (fun y => ⟪a, fderiv ℝ s y c⟫) _ x :=
    (hasFDerivAt_const a x).inner ℝ (d.clm_apply (hasFDerivAt_const c x))
  have e : (fun y => ⟪fderiv ℝ s y a, c⟫) = fun y => ⟪a, fderiv ℝ s y c⟫ := funext fun y => sym y a c
  rw [e] at h1
  have := congrArg (fun L : E →L[ℝ] ℝ => L k) (h1.unique h2)
  simpa using this

/-- The second derivative on the diagonal as a quadratic form of a symmetric operator. -/
theorem second_form (hs : ContDiff ℝ ∞ s) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) (x u v : E) :
    ⟪fderiv ℝ (fderiv ℝ s) x v v, u⟫ = ⟪v, fderiv ℝ (fderiv ℝ s) x u v⟫ := by
  rw [third_sym hs sym, second_swap hs x v u]

theorem second_trace (hs : ContDiff ℝ ∞ s) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) (x u : E) :
    trc (fderiv ℝ (fderiv ℝ s) x u) = ⟪lapS s x, u⟫ := by
  rw [trc, lapS, sum_inner]; exact sum_congr rfl fun i _ => (second_form hs sym x u _).symm

end symmetry

section fiber
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] {w : ι → ℝ} {ξ : ι → E → E} {s : E → E}
  [MeasurableSpace (J → ι)] {ν : Measure ((J → ι) × (J → ι))}

omit [FiniteDimensional ℝ E] in
theorem qf_add [FiniteDimensional ℝ E] (A C : E →L[ℝ] E) (v : E) : qf (A + C) v = qf A v + qf C v := by
  simp only [qf, trc, _root_.add_apply, inner_add_right, sum_add_distrib]; ring

/-- The part of the field that does not depend on the velocity. -/
noncomputable def dd (s : E → E) (w : ι → ℝ) (ξ : ι → E → E) (B : ℝ) (x : E) : E :=
  (-(1 / 4) : ℝ) • fderiv ℝ s x (s x) - (1 / 8 : ℝ) • lapS s x + (4 * B)⁻¹ • Cv w (fun i => ξ i x) (s x)

/-- The sum of the squares of the entries of the third-order tensor `D³L / 24 - T₃ / (3 B²)`, where `s = -∇L`. -/
noncomputable def G3 (s : E → E) (w : ι → ℝ) (ξ : ι → E → E) (B : ℝ) (x : E) : ℝ :=
  ∑ a, ∑ b, ∑ c, (1 / 24 * -⟪fderiv ℝ (fderiv ℝ s) x (stdOrthonormalBasis ℝ E a) (stdOrthonormalBasis ℝ E b),
      stdOrthonormalBasis ℝ E c⟫ -
    (3 * B ^ 2)⁻¹ * ∑ i, w i * (⟪ξ i x, stdOrthonormalBasis ℝ E a⟫ * ⟪ξ i x, stdOrthonormalBasis ℝ E b⟫ *
      ⟪ξ i x, stdOrthonormalBasis ℝ E c⟫)) ^ 2

/-- The whole field for two halves of `N` independent draws, `B = 2 N`. -/
theorem W_in (hs : ContDiff ℝ ∞ s) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) (w1 : ∑ i, w i = 1)
    (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (x v u : E) :
    ⟪W0 s (x, v) + X s (fun b x => nv (av fun i => ξ i x) b)
        (fun (b : (J → ι) × (J → ι)) x => (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) ν (x, v), u⟫ =
      ⟪dd s w ξ (2 * Fintype.card J) x, u⟫ + qf ((-(1 / 24) : ℝ) • fderiv ℝ (fderiv ℝ s) x u +
        -(3 * (2 * Fintype.card J : ℝ) ^ 2)⁻¹ • Tk w (fun i => ξ i x) u) v := by
  have k : qf (fderiv ℝ (fderiv ℝ s) x u) v = ⟪fderiv ℝ (fderiv ℝ s) x v v, u⟫ - ⟪lapS s x, u⟫ := by
    rw [qf, second_trace hs sym, ← second_form hs sym]
  rw [inner_add_left, X_in w1 m0 hN hν, qf_add, qf_smul (-(1 / 24)), k, W0, dd]
  simp only [inner_add_left, inner_sub_left, inner_smul_left, conj_trivial]
  ring

variable [MeasurableSpace E] [BorelSpace E] {V : E × E → ℝ} {Cv' : ℝ}

/-- **The second moment of the whole field over the velocity.** -/
theorem W_fiber (Q : Quad V Cv') (hs : ContDiff ℝ ∞ s) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫)
    (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (x : E) :
    ∫ v, ‖W0 s (x, v) + X s (fun b x => nv (av fun i => ξ i x) b) (fun (b : (J → ι) × (J → ι)) x =>
        (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) ν (x, v)‖ ^ 2 ∂stdGaussian E =
      ‖dd s w ξ (2 * Fintype.card J) x‖ ^ 2 + 2 * G3 s w ξ (2 * Fintype.card J) x := by
  rw [quad_moment Q (dd s w ξ (2 * Fintype.card J) x)
    (fun k => (-(1 / 24) : ℝ) • fderiv ℝ (fderiv ℝ s) x (stdOrthonormalBasis ℝ E k) +
      -(3 * (2 * Fintype.card J : ℝ) ^ 2)⁻¹ • Tk w (fun i => ξ i x) (stdOrthonormalBasis ℝ E k))
    (fun v k => W_in hs sym w1 m0 hN hν x v _)
    (fun k u v => by
      simp only [_root_.add_apply, _root_.smul_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, third_sym hs sym, Tk_sym])]
  congr 2
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [normsq_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [_root_.add_apply, _root_.smul_apply, inner_add_left, inner_smul_left, conj_trivial, Tk_in]
  ring

end fiber

end RTS.ExplBound
