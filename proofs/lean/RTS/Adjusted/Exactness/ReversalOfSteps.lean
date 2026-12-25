import RTS.Adjusted.Exactness.TestedPathWithRefreshes

/-!
# The printed forms of `lem:reversal` and `thm:refresh`

`reversal`: the DKD and the KDK step and their trajectories, with a separate field for each step, as bijections of phase space
with `R Ψ_h R = Ψ_h⁻¹` and `Ψ⁻¹ = R Ψ' R`. `products` and `tested_path`: parts (i) and (ii) of `thm:refresh` for the kernel
`P` of `thm:exactness` and refreshes of the direction. `ray_partial` applies both to trajectories of DKD steps with a
partial refresh.
-/

open MeasureTheory Measure Real ProbabilityTheory

namespace RTS.AdjChain

open Sampler

section Reversal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*} (g : B → E → E)

/-- The trajectory with the splitting step `T` as a bijection of phase space. Step `k` uses the field `g (ω k)`. -/
noncomputable def traj (T : List Sub) {K : ℕ} (ω : Fin K → B) : Phase E ≃ Phase E :=
  Equiv.ofBijective _ (run_bijective g (moves T ω))

/-- One DKD step is a drift, a kick and a drift with the field at the point where the kick acts. -/
theorem dkd_eq (h : ℝ) (b : B) (x : E) (u : Dir E) :
    traj g (DKD h) (fun _ : Fin 1 => b) (x, u) =
      let y := x + (h / 2) • (u : E)
      let u' := KK (h • g b y) u
      (y + (h / 2) • (u' : E), u') := rfl

/-- `Ψ⁻¹ = R Ψ' R`, where `Ψ'` uses the fields in the reverse order. -/
theorem traj_symm {T : List Sub} (hT : T.reverse = T) {K : ℕ} (ω : Fin K → B) (z : Phase E) :
    (traj g T ω).symm z = flip (traj g T (ω ∘ Fin.rev) (flip z)) := by
  rw [Equiv.symm_apply_eq]
  change z = Sampler.run g (moves T ω) (flip (Sampler.run g (moves T (ω ∘ Fin.rev)) (flip z)))
  have h := Sampler.run_reverse g (moves T ω).reverse (flip z)
  rw [List.reverse_reverse, Sampler.flip_flip] at h
  rw [moves_rev hT, h]

/-- **`lem:reversal`** for the DKD and the KDK step with any fields. -/
theorem reversal (h : ℝ) {T : List Sub} (hT : T = DKD h ∨ T = KDK h) :
    (∀ (b : B) (z : Phase E), flip (traj g T (fun _ : Fin 1 => b) (flip z)) = (traj g T fun _ : Fin 1 => b).symm z) ∧
    (∀ {K : ℕ} (ω : Fin K → B) (z : Phase E), (traj g T ω).symm z = flip (traj g T (ω ∘ Fin.rev) (flip z))) ∧
    ∀ (K : ℕ) (b : B) (z : Phase E), flip (traj g T (fun _ : Fin K => b) (flip z)) = (traj g T fun _ : Fin K => b).symm z := by
  have r : T.reverse = T := by rcases hT with rfl | rfl <;> simp [DKD, KDK]
  exact ⟨fun b z => (traj_symm g r (fun _ => b) z).symm, fun ω z => traj_symm g r ω z,
    fun K b z => (traj_symm g r (fun _ => b) z).symm⟩

end Reversal

open Refreshes ExactChain TestedPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L : E → ℝ} [IsProbabilityMeasure (rho L)] {B : Type*} [MeasurableSpace B]

section Refresh

variable {Ξ : Measure B} [IsProbabilityMeasure Ξ] {Ψ : B → Phase E → Phase E} {ι : B → B} {V : B → Phase E → ℝ}

/-- **`thm:refresh`(i)**: every product of copies of `P` and of refreshes preserves `ρ₀`. -/
theorem products (h : Paired (rho L) Ξ Ψ Sampler.flip ι V) (l : List (Kernel (Phase E) (Phase E)))
    (hl : ∀ κ ∈ l, κ = adjusted h ∨ ∃ O : Kernel (Dir E) (Dir E), IsMarkovKernel O ∧ IsRefresh O ∧ κ = lift O) :
    (l.foldr (fun κ η => κ ∘ₖ η) Kernel.id).Invariant (rho L) := by
  refine product_invariant l fun κ hκ => ?_
  rcases hl κ hκ with rfl | ⟨O, mO, hO, rfl⟩
  · exact ExactChain.invariant h
  · exact lift_invariant hO

/-- **`thm:refresh`(ii)**: a palindromic path of refreshes and trajectory maps with one test at the end. The end point is
accepted with probability `min {1, e^{-W}}`, with `W` the sum of the energy errors, and the direction at the start is flipped
otherwise. -/
theorem tested_path (h : Paired (rho L) Ξ Ψ Sampler.flip ι V) {l : List (Kernel (Phase E × ℝ) (Phase E × ℝ))}
    (hpal : l.reverse = l) (hl : ∀ κ ∈ l, κ = batchK Ξ Ψ V ∨
      ∃ O : Kernel (Dir E) (Dir E), IsMarkovKernel O ∧ IsRefresh O ∧ κ = refreshK (lift O)) :
    (tested l (flip_rho (L := L)).measurable).Invariant (rho L) := by
  refine TestedPath.invariant Sampler.flip_flip flip_rho hpal fun κ hκ => ?_
  rcases hl κ hκ with rfl | ⟨O, mO, hO, rfl⟩
  · exact segment_step h
  · exact segment_lift hO

end Refresh

/-- Trajectories of `K` DKD steps with any measurable kick field and one batch per step: the adjusted chain with a partial
refresh between its transitions, and one tested path with a partial refresh before and after the trajectory. -/
theorem ray_partial [Nontrivial E] {g : B → E → E} (hg : Measurable fun p : E × B => g p.2 p.1) (hL : Measurable L)
    (a : ℝ) {K : ℕ} {Ξ : Measure (Fin K → B)} [IsProbabilityMeasure Ξ]
    (hΞ : MeasurePreserving (fun ω : Fin K → B => ω ∘ Fin.rev) Ξ Ξ) {ν : ℝ}
    (hν : ν ≠ 0) :
    ∃ h : Paired (rho L) Ξ (fun ω => Sampler.run g (moves (DKD a) ω)) Sampler.flip (fun ω => ω ∘ Fin.rev)
        (fun ω => energy L g (moves (DKD a) ω)),
      (adjusted h ∘ₖ lift (partialO E ν)).Invariant (rho L) ∧
      (tested [refreshK (lift (partialO E ν)),
        batchK Ξ (fun ω => Sampler.run g (moves (DKD a) ω)) (fun ω => energy L g (moves (DKD a) ω)),
        refreshK (lift (partialO E ν))] (flip_rho (L := L)).measurable).Invariant (rho L) := by
  have m := isMarkov_partialO (E := E) hν
  have r := partial_isRefresh (E := E) hν
  have h := paired hg hL (T := DKD a) (by simp [DKD]) hΞ
  refine ⟨h, ?_, tested_path h rfl fun κ hκ => ?_⟩
  · have := products h [adjusted h, lift (partialO E ν)] fun κ hκ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
      rcases hκ with rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨_, m, r, rfl⟩
    simpa using this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl | rfl
    · exact .inr ⟨_, m, r, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_, m, r, rfl⟩

end RTS.AdjChain
