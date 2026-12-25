import RTS.Adjusted.GeneralAcceptance.WarmStartRayTracer

/-!
# Partial refreshes inside a trajectory, noisy gradients, and an example
(paper: `prop:rejections`, `cor:acceptance-warm`)

`rounds O K` is the trajectory of `thm:refresh`(ii) with `K` rounds of a refresh `O`, a DKD step and a refresh `O`. `partial_warm` states the results of
`AccTeleChain` for the partial refresh of the paper. `gauss_warm` applies them to the standard normal target, with a start from the stationary law
restricted to a set. So the hypotheses can hold. `noisy` is `AccTelePath.rej_le` for a trajectory with a fresh mini-batch in every step.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.AccTeleEx

open Sampler GelScore AccDefs AccTelePath TestedPath Refreshes AccTele AccTeleWarm AccTeleFree AccTeleChain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {M : ℝ}

/-- `K` rounds of refresh, step, refresh. -/
noncomputable def rounds (O : Kernel (Dir E) (Dir E)) (K : ℕ) : List (Option (Kernel (Dir E) (Dir E))) := (List.replicate K [some O, none, some O]).flatten

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem rounds_rev (O : Kernel (Dir E) (Dir E)) (K : ℕ) : (rounds O K).reverse = rounds O K := by simp [rounds, List.reverse_flatten]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem rounds_count (O : Kernel (Dir E) (Dir E)) (K : ℕ) : (rounds O K).countP Option.isNone = K := by
  induction K with
  | zero => simp [rounds]
  | succ K ih => unfold rounds at ih ⊢; rw [List.replicate_succ, List.flatten_cons, List.countP_append, ih]; simp [add_comm]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem rounds_mem {O O' : Kernel (Dir E) (Dir E)} {K : ℕ} (h : some O' ∈ rounds O K) : O' = O := by
  simp only [rounds, List.mem_flatten, List.mem_replicate] at h
  obtain ⟨a, ⟨-, rfl⟩, ha⟩ := h
  simpa using ha

variable [Nontrivial E] {β : ℝ≥0∞} {μ₀ : Measure (Phase E)} [IsProbabilityMeasure μ₀]

/-- **Partial refreshes inside the trajectories, and a warm start.** Each iteration draws a new direction, runs `K` rounds of a partial refresh of strength
`ν`, a DKD step of arc `h` and a partial refresh, and tests the end once. The bounds are the ones for `K` steps without refreshes. -/
theorem partial_warm (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (K : ℕ) {ν : ℝ} (hν : ν ≠ 0) (h₀ : μ₀ ≤ β • stat U) (n : ℕ) :
    Warm (stat U) μ₀ (lift (Kernel.const (Dir E) (unif E))) ((rounds (partialO E ν) K).map (part U s h)) (paired T h 1).flipρ.measurable β
      (K * ENNReal.ofReal (1 - pacc U s h 1)) n := by
  haveI : IsMarkovKernel (lift (Kernel.const (Dir E) (unif E))) := by unfold lift; infer_instance
  have w := warm_refreshed (β := β) T hD h (w := rounds (partialO E ν) K)
    (fun O hO => by rw [rounds_mem hO]; exact ⟨isMarkov_partialO hν, partial_isRefresh hν⟩) (rounds_rev _ K)
    (AccTeleChain.refresh_invariant T hD full_isRefresh) h₀ n
  rwa [rounds_count] at w

/-- **Example.** The standard normal target in any dimension `D ≥ 2`, and the start from the stationary law restricted to a set `A` of positive
probability. The bound for the density is `β = 1 / P(A)`. -/
theorem gauss_warm (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (K : ℕ) {ν : ℝ} (hν : ν ≠ 0) {A : Set (Phase E)} (hA : stat (fun x : E => ‖x‖ ^ 2 / 2) A ≠ 0) (n : ℕ) :
    Warm (stat fun x : E => ‖x‖ ^ 2 / 2) (ProbabilityTheory.cond (stat fun x : E => ‖x‖ ^ 2 / 2) A) (lift (Kernel.const (Dir E) (unif E)))
      ((rounds (partialO E ν) K).map (part (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) h)) (paired (gauss_tar (E := E)) h 1).flipρ.measurable
      (stat (fun x : E => ‖x‖ ^ 2 / 2) A)⁻¹ (K * ENNReal.ofReal (1 - pacc (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) h 1)) n := by
  haveI := prob (gauss_tar (E := E)) hD
  haveI := ProbabilityTheory.cond_isProbabilityMeasure hA
  exact partial_warm gauss_tar hD h K hν (start_cond A) n

/-! ### Noisy gradients -/

/-- A path that repeats one step of a reversal-paired family `K` times, each time with fresh randomness. -/
theorem replicate {Z B : Type*} [MeasurableSpace Z] [MeasurableSpace B] {ρ : Measure Z} [IsProbabilityMeasure ρ] {Ξ : Measure B} [IsProbabilityMeasure Ξ]
    {Ψ : B → Z → Z} {R : Z → Z} {ι : B → B} {V : B → Z → ℝ} (h : Paired ρ Ξ Ψ R ι V) (K : ℕ) :
    rej ρ (List.replicate K (batchK Ξ Ψ V)) ≤ K * ∫⁻ p, (1 - acc (fun p : Z × B => V p.2 p.1) p) ∂(ρ.prod Ξ) := by
  refine (rej_le (R := R) fun κ hκ => by rw [List.eq_of_mem_replicate hκ]; exact segment_step h).trans (le_of_eq ?_)
  rw [List.map_replicate, List.sum_replicate, rej_batch h.measΨ h.measW, nsmul_eq_mul]

/-- **Noisy gradients.** A trajectory of `K` DKD steps with an independent mini-batch in every step is rejected at most `K` times as often as one step with a
mini-batch, in the stationary law. The kick may use any measurable field `g`, so nothing is assumed about the noise or the bias of the gradients. -/
theorem noisy {B : Type*} [MeasurableSpace B] {L : E → ℝ} (hL : Measurable L) [IsProbabilityMeasure (rho L)] {g : B → E → E}
    (hg : Measurable fun p : E × B => g p.2 p.1) (Ξ : Measure (Fin 1 → B)) [IsProbabilityMeasure Ξ] (h : ℝ) (K : ℕ) :
    rej (rho L) (List.replicate K (batchK Ξ (fun ω => Sampler.run g (moves (DKD h) ω)) fun ω => energy L g (moves (DKD h) ω))) ≤
      K * ∫⁻ p, (1 - acc (fun p : Phase E × (Fin 1 → B) => energy L g (moves (DKD h) p.2) p.1) p) ∂((rho L).prod Ξ) := by
  have e : (fun ω : Fin 1 → B => ω ∘ Fin.rev) = id := by funext ω i; exact congrArg ω (Subsingleton.elim _ _)
  exact replicate (Sampler.paired hg hL (T := DKD h) rfl (by rw [e]; exact MeasurePreserving.id _)) K

end RTS.AccTeleEx
