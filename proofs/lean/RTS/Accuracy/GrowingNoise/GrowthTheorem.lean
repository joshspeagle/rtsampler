import RTS.Accuracy.GrowingNoise.PolynomialMomentBias
import RTS.Directional.MiniBatchBias.MiniBatchTorusSpace

/-!
# The mini-batch bias for score noise of linear growth (paper: `thm:minibatch`)

`main`: a family of chains that satisfies the energy conditions `Fam` and agrees with smooth fields near the origin (`Near`)
has for every small step one stationary law. Its polynomial moments are bounded uniformly in the step, and the mean of a
function of polynomial growth has the expansion of `thm:minibatch` with the same coefficient of `h²`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.GrowTheorem

open StepExpansion StepBias GrowWeight GrowKernel GrowLaw GrowExpand GrowTerm GrowBias StepSplitting SplitStep BiasTerm
    BiasFormula
  MinibatchBias MinibatchTheorem MinibatchInstances ChainGenerator ChainBounds
open ChainStep (Pk)

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- **The statement**, for the transition probabilities `T h` of a chain with step size `h`. For steps `h ≤ h₁` there is exactly
one stationary law `μ h`. It integrates the weight `(1 + h |z|²) ^ (θ / h)` with a bound that does not depend on `h`, so that
every moment is bounded for small steps and the mass of `|z|² > d / h` is exponentially small in `1 / h`. The mean of every test
function of polynomial growth is `E f + h² b_f + O(h³)`. The number `b_f` belongs to the score `s₀`, the batch noise `n₀` and the
estimate `S` of its covariance. It is computed from a solution `φ` of the Poisson equation, which exists, and every solution can
be used. -/
def Bias (T : ℝ → E × E → Measure (E × E)) (pr : Measure E) (s₀ : E → E) (n₀ : β → E → E) (S : β → E → E →L[ℝ] E)
    (ν : Measure β)
    (γ : ℝ) : Prop :=
  ∃ θ h₁ B : ℝ, 0 < θ ∧ 0 < h₁ ∧ 0 ≤ B ∧ ∃ μ : ℝ → Measure (E × E),
    (∀ h, 0 < h → h ≤ h₁ → IsProbabilityMeasure (μ h) ∧ (μ h).bind (T h) = μ h ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → μ'.bind (T h) = μ' → μ' = μ h) ∧
      ∫⁻ z, ENNReal.ofReal ((1 + h * ‖z‖ ^ 2) ^ (θ / h)) ∂μ h ≤ ENNReal.ofReal B) ∧
    (∀ k : ℕ, ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → h * (k + 1) ≤ θ →
      Integrable (fun z => (1 + ‖z‖ ^ 2) ^ (k + 1)) (μ h) ∧ ∫ z, (1 + ‖z‖ ^ 2) ^ (k + 1) ∂μ h ≤ C) ∧
    (∀ d, d ≤ 1 → ∀ h, 0 < h → h ≤ h₁ → (μ h).real {z | ‖z‖ ^ 2 ≤ d / h}ᶜ ≤ B * exp (-(θ / 2 * d / h))) ∧
    ∀ f : E → ℝ, Test Nz {0} (fun z : E × E => f z.1) → (∃ (k : ℕ) (C : ℝ), ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2) ^ k) →
      (∃ φ, Test Nz {0} φ ∧ ∀ z, gen s₀ γ φ z = f z.1 - ∫ x, f x ∂pr) ∧
      ∀ φ, Test Nz {0} φ → (∀ z, gen s₀ γ φ z = f z.1 - ∫ x, f x ∂pr) →
      ∃ h₂, 0 < h₂ ∧ ∃ D, 0 ≤ D ∧ ∀ h, 0 < h → h ≤ h₂ → Integrable (fun z => f z.1) (μ h) ∧
        |∫ z, f z.1 ∂μ h - (∫ x, f x ∂pr + h ^ 2 * (-∫ z, T0 s₀ γ φ z ∂pr.prod (stdGaussian E) -
          ∫ z, noiseTerm s₀ n₀ S ν φ z ∂pr.prod (stdGaussian E)))| ≤ D * h ^ 3

omit [MeasurableSingletonClass β] in
/-- Only the transition probabilities at small steps matter. -/
theorem Bias.congr {T T' : ℝ → E × E → Measure (E × E)} {pr : Measure E} {s₀ : E → E} {n₀ : β → E → E} {S : β → E → E →L[ℝ] E}
    {ν : Measure β} {γ h₀ : ℝ} (H : Bias T pr s₀ n₀ S ν γ) (h00 : 0 < h₀) (e : ∀ h, 0 < h → h ≤ h₀ → T' h = T h) :
    Bias T' pr s₀ n₀ S ν γ := by
  obtain ⟨θ, h₁, B, θ0, h10, B0, μ, a, b, c, d⟩ := H
  refine ⟨θ, min h₀ h₁, B, θ0, by positivity, B0, μ, fun h h0 hh => ?_, fun k => ?_, fun q q1 h h0 hh =>
      c q q1 h h0 (hh.trans (min_le_right _ _)), d⟩
  · rw [e h h0 (hh.trans (min_le_left _ _))]; exact a h h0 (hh.trans (min_le_right _ _))
  · obtain ⟨C, C0, i⟩ := b k
    exact ⟨C, C0, fun h h0 hh => i h h0 (hh.trans (min_le_right _ _))⟩

/-- The reference law on the whole space, in the class of functions that grow more slowly than `exp (θ |z|²)`. -/
theorem prd_space {γ : ℝ} (hγ : 0 < γ) {U : E → ℝ} {s : E → E} (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    {S : ℕ → ℝ} (hs : Force s S) {α ζ : ℝ} (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) :
    Prd (Nz : E × E → ℝ) {0} s (volume.tilted fun x => -U x) := by
  obtain ⟨c, G⟩ := good_space hγ hU gr hs α0 inw
  obtain ⟨g', W, S', a, κ, K, L, C, c', T, hc, h1, h2⟩ := G
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨θ, θ0, iV⟩ := T.iV
  have P := TargetLaw.prd (quad_of_sys Y) T.base T.smooth T.grad T.pU T.iU (scs T) θ0 iV
  rw [tilt_const] at P
  exact ⟨P.prob, fun f hf => P.int f ⟨hf.1, fun k => slow_swap hc h2 (hf.2 k)⟩, fun φ hφ => P.score φ (test_swap hc h2 hφ)⟩

variable {ν : Measure β} [IsProbabilityMeasure ν]

/-- **The mini-batch bias for score noise of linear growth.** The constant `ρ₀` bounds the noise far out
(`GrowEnergy.Model.small`) and depends on the drift of the force and on the damping only. -/
theorem main {δ α Λ cU CY γ : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1) (α0 : 0 < α) (Λ0 : 0 ≤ Λ) (cU0 : 0 < cU) (CY0 : 0 ≤ CY) (hγ : 0 < γ)
    :
    ∃ ρ₀, 0 < ρ₀ ∧ ∀ {β : Type u} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] (ν : Measure β)
      [IsProbabilityMeasure ν] (ζ CU Cn h₀ R r : ℝ), 0 ≤ ζ → 0 ≤ CU → 0 ≤ Cn → 0 < h₀ →
      ∀ (U : ℝ → E → ℝ) (s : ℝ → E → E) (n : ℝ → β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E),
        Fam U s n Kh ν h₀ δ α ζ Λ cU CU CY Cn ρ₀ →
        ∀ (U₀ : E → ℝ) (s₀ : E → E) (n₀ : β → E → E) (S : β → E → E →L[ℝ] E) (S₀ : ℕ → ℝ) (α₀ ζ₀ : ℝ),
          ContDiff ℝ ∞ U₀ → (∀ x w, fderiv ℝ U₀ x w = -⟪s₀ x, w⟫) → Force s₀ S₀ → 0 < α₀ →
          (∀ x, ⟪x, s₀ x⟫ ≤ -α₀ * ‖x‖ ^ 2 + ζ₀) → Alg Nz {0} s₀ n₀ S ν → Near s₀ n₀ S s n Kh h₀ R r →
          Bias (fun h => Pk (s h) (n h) ν Kh γ h) (volume.tilted fun x => -U₀ x) s₀ n₀ S ν γ := by
  obtain ⟨ρ₀, ρ0, L⟩ := law.{u} (E := E) δ0 δ1 α0 Λ0 cU0 CY0 hγ
  refine ⟨ρ₀, ρ0, fun {β} _ _ _ ν hν ζ CU Cn h₀ R r z0 CU0 Cn0 h00 U s n Kh F U₀ s₀ n₀ S S₀ α₀ ζ₀ hU gr hs α₀0 inw A H => ?_⟩
  obtain ⟨θ, θ0, h₁, h10, hle, h11, B, B0, W⟩ := L ν ζ CU Cn h₀ z0 CU0 Cn0 h00 U s n Kh F
  have Q := quadN (E := E)
  have mV := Q.cont.measurable
  have V0 := Q.nonneg
  have P := prd_space hγ hU gr hs α₀0 inw
  have sol := poisson_space hγ hU gr hs α₀0 inw
  have pp := P.prob
  have mk : ∀ h, IsMarkovKernel (Qk (s h) (n h) ν Kh γ h) := fun h => Qk_markov (H.msr h) γ
  have ex := expands_congr (Q_expands H A hγ) fun φ hφ => (step_coeffs (γ := γ) Q A ⟨φ, hφ⟩).1
  choose! μ hμ using W
  refine ⟨θ, h₁, B, θ0, h10, B0, μ, fun h h0 hh => ?_, fun k => ?_, fun d d1 h h0 hh => ?_, fun f hf hp => ?_⟩
  · obtain ⟨p1, p2, p3, p4, -⟩ := hμ h h0 hh
    exact ⟨p1, p2, p3, p4⟩
  · obtain ⟨C, C0, hC⟩ := moments (E := E) mV V0 θ0 B0 k
    refine ⟨C, C0, fun h h0 hh hk => ?_⟩
    obtain ⟨p1, p2, p3, p4, -⟩ := hμ h h0 hh
    exact hC h h0 hk (μ h) p1 p4
  · obtain ⟨p1, p2, p3, p4, -⟩ := hμ h h0 hh
    exact far_mass mV V0 θ0.le B0 d1 h0 p4
  · obtain ⟨k, C, hC⟩ := hp
    have C0 : 0 ≤ C := by
      have := (abs_nonneg _).trans (hC 0)
      simpa using this
    have ef : ∫ y : E × E, f y.1 ∂(volume.tilted fun x => -U₀ x).prod (stdGaussian E) = ∫ x, f x ∂volume.tilted fun x =>
        -U₀ x := by
      rw [integral_fun_fst]; simp
    refine ⟨?_, fun φ t e' => ?_⟩
    · obtain ⟨φ, t, e⟩ := sol _ hf
      exact ⟨φ, t, fun z => by rw [e, ef]⟩
    have e : ∀ z, gen s₀ γ φ z = f z.1 - ∫ y : E × E, f y.1 ∂(volume.tilted fun x => -U₀ x).prod (stdGaussian E) := fun z => by
      rw [ef]; exact e' z
    obtain ⟨h₂, h20, D, D0, hD⟩ := bias (Q := fun h => Qk (s h) (n h) ν Kh γ h) mV V0 H.h1 ex P.int sol
      (fun φ hφ => second_mean Q P A γ hφ) θ0 B0 hf t e (k := k) (Cg := C) (fun z => (hC z.1).trans (by
        have := fst_le z; gcongr))
    refine ⟨min h₁ h₂, by positivity, D, D0, fun h h0 hh => ?_⟩
    have a1 := hh.trans (min_le_left _ _)
    obtain ⟨p1, p2, p3, p4, μ', q1, q2, q3, q4⟩ := hμ h h0 a1
    obtain ⟨i, b⟩ := hD h h0 (hh.trans (min_le_right _ _)) (a1.trans hle) μ' q1 q2 q3
    have em : μ'.map Prod.fst = (μ h).map Prod.fst := Measure.ext_of_lintegral _ fun g mg => by
      rw [lintegral_map mg measurable_fst, lintegral_map mg measurable_fst]; exact q4 g mg
    have mf : Measurable f := by
      have : f = fun x => (fun z : E × E => f z.1) (x, 0) := rfl
      rw [this]; exact hf.1.1.continuous.measurable.comp (by fun_prop)
    have i' : Integrable (fun z : E × E => f z.1) (μ h) := by
      refine (integrable_map_measure mf.aestronglyMeasurable measurable_fst.aemeasurable).mp ?_
      rw [← em]
      exact (integrable_map_measure mf.aestronglyMeasurable measurable_fst.aemeasurable).mpr i
    have I : ∫ z, f z.1 ∂μ h = ∫ z, f z.1 ∂μ' := by
      rw [← integral_map (φ := Prod.fst) measurable_fst.aemeasurable mf.aestronglyMeasurable, ← em,
        integral_map measurable_fst.aemeasurable mf.aestronglyMeasurable]
    refine ⟨i', ?_⟩
    rw [I]
    rw [third_mean Q P A γ t, ef] at b
    refine le_trans (le_of_eq ?_) b
    congr 1
    simp only [T0]; ring

end RTS.GrowTheorem
