import RTS.Dynamics.Step.RayTracer

/-!
# Random numbers of steps (paper: `prop:jitter`(i))

A number of steps `K ~ Λ` that is drawn independently of the state gives a mixture of the adjusted kernels, one for each `K`.
Each of them preserves `ρ`, and so does the mixture.
-/

open MeasureTheory Measure Real
open scoped ENNReal RealInnerProductSpace

namespace RTS.JitterMixture

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]

/-- The mixture over `K ~ Λ` of adjusted kernels that satisfy (M), (Pair) and (N) preserves `ρ`. -/
theorem mixture_invariant {B : ℕ → Type*} [∀ K, MeasurableSpace (B K)] {Ξ : ∀ K, Measure (B K)} [∀ K, IsProbabilityMeasure (Ξ K)]
    {Ψ : ∀ K, B K → Z → Z} {R : Z → Z} {ι : ∀ K, B K → B K} {V : ∀ K, B K → Z → ℝ}
    (h : ∀ K, Paired ρ (Ξ K) (Ψ K) R (ι K) (V K)) (Λ : Measure ℕ) [IsProbabilityMeasure Λ] {g : Z → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ K, ∫⁻ p, (acc (fun p : Z × B K => V K p.2 p.1) p * g (Ψ K p.2 p.1) +
      (1 - acc (fun p : Z × B K => V K p.2 p.1) p) * g (R p.1)) ∂(ρ.prod (Ξ K)) ∂Λ = ∫⁻ z, g z ∂ρ := by
  simp only [fun K => batch_chain_invariant (h K) hg]
  simp

open Sampler in
/-- `prop:jitter`(i) for the ray tracer: `K ~ Λ` DKD steps with independent batches, tested with the energy error and with a flip
after a rejection, preserve `ρ₀`. -/
theorem jitter_invariant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] {B : Type*} [MeasurableSpace B] {g : B → E → E} (hg : Measurable fun p : E × B => g p.2 p.1)
    {L : E → ℝ} (hL : Measurable L) [IsProbabilityMeasure ((volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x)))]
    (h : ℝ) (P : Measure B) [IsProbabilityMeasure P] (Λ : Measure ℕ) [IsProbabilityMeasure Λ] {f : Phase E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ K, ∫⁻ p, (acc (fun p : Phase E × (Fin K → B) => energy L g (moves (DKD h) p.2) p.1) p * f (run g (moves (DKD h) p.2) p.1) +
      (1 - acc (fun p : Phase E × (Fin K → B) => energy L g (moves (DKD h) p.2) p.1) p) * f (flip p.1))
        ∂((rho L).prod (Measure.pi fun _ => P)) ∂Λ = ∫⁻ z, f z ∂rho L := by
  have : IsProbabilityMeasure (rho L) := by unfold rho; infer_instance
  exact mixture_invariant (fun K => paired hg hL (T := DKD h) rfl (iid_rev K P)) Λ hf

end RTS.JitterMixture
