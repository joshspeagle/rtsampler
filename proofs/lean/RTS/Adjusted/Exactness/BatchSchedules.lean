import RTS.Dynamics.Step.RayTracer

/-!
# Batch schedules and condition (N) (paper: text after `thm:exactness`)

A random permutation of the blocks and one batch for the whole trajectory have reversible laws. A cyclic sweep
over three or more blocks does not.
-/

open MeasureTheory

namespace RTS.BatchSchedules

variable {B : Type*} [MeasurableSpace B]

theorem measurable_rev (K : ℕ) : Measurable fun ω : Fin K → B => ω ∘ Fin.rev :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.rev i)

/-- One batch for all kicks of a trajectory, drawn from any law. -/
theorem fixed_rev (K : ℕ) (P : Measure B) :
    MeasurePreserving (fun ω : Fin K → B => ω ∘ Fin.rev) (P.map fun b _ => b) (P.map fun b _ => b) := by
  refine ⟨measurable_rev K, ?_⟩
  have m : Measurable fun (b : B) (_ : Fin K) => b := measurable_pi_iff.mpr fun _ => measurable_id
  rw [Measure.map_map (measurable_rev K) m]
  rfl

/-- A uniformly random order of the blocks `b 0, …, b (K-1)`: each of the `K!` orders has the same mass. -/
theorem permutation_rev (K : ℕ) (b : Fin K → B) :
    MeasurePreserving (fun ω : Fin K → B => ω ∘ Fin.rev)
      (∑ s : Equiv.Perm (Fin K), (Fintype.card (Equiv.Perm (Fin K)) : ENNReal)⁻¹ • Measure.dirac (b ∘ s))
      (∑ s : Equiv.Perm (Fin K), (Fintype.card (Equiv.Perm (Fin K)) : ENNReal)⁻¹ • Measure.dirac (b ∘ s)) := by
  refine ⟨measurable_rev K, ?_⟩
  have m : ∀ T : Finset (Equiv.Perm (Fin K)), ∀ μ : Equiv.Perm (Fin K) → Measure (Fin K → B),
      (∑ s ∈ T, μ s).map (fun ω => ω ∘ Fin.rev) = ∑ s ∈ T, (μ s).map fun ω => ω ∘ Fin.rev := fun T μ => by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Measure.map_add _ _ (measurable_rev K), ih]
  have e : ∀ s : Equiv.Perm (Fin K), ((Fintype.card (Equiv.Perm (Fin K)) : ENNReal)⁻¹ • Measure.dirac (b ∘ s)).map
      (fun ω : Fin K → B => ω ∘ Fin.rev) = (Fintype.card (Equiv.Perm (Fin K)) : ENNReal)⁻¹ •
        Measure.dirac (b ∘ (s * Fin.revPerm : Equiv.Perm (Fin K))) := fun s => by
    rw [Measure.map_smul _ (measurable_rev K).aemeasurable, Measure.map_dirac' (measurable_rev K)]; rfl
  rw [m, Finset.sum_congr rfl fun s _ => e s]
  exact Fintype.sum_equiv (Equiv.mulRight Fin.revPerm) _ _ fun s => rfl

/-- A sweep `s, s + 1, …` over `n ≥ 3` blocks in a fixed cyclic order violates (N), whatever the law of the
first block `s`. -/
theorem cyclic_not_rev {n K : ℕ} (hn : 3 ≤ n) (hK : 2 ≤ K) (P : Measure (ZMod n)) [IsProbabilityMeasure P] :
    ¬ MeasurePreserving (fun ω : Fin K → ZMod n => ω ∘ Fin.rev) (P.map fun s k => s + (k : ℕ)) (P.map fun s k => s + (k : ℕ)) := by
  intro h
  haveI : NeZero n := ⟨by omega⟩
  have ms : Measurable fun (s : ZMod n) (k : Fin K) => s + ((k : ℕ) : ZMod n) := measurable_of_countable _
  let i : Fin K := ⟨0, by omega⟩
  let j : Fin K := ⟨1, by omega⟩
  let A : Set (Fin K → ZMod n) := {ω | ω j - ω i = 1}
  have mA : MeasurableSet A := by
    have := ((measurable_pi_apply (X := fun _ : Fin K => ZMod n) j).prodMk (measurable_pi_apply (X := fun _ : Fin K => ZMod n) i))
      (MeasurableSet.of_discrete (s := {p : ZMod n × ZMod n | p.1 - p.2 = 1}))
    exact this
  have h1 : (P.map fun (s : ZMod n) (k : Fin K) => s + ((k : ℕ) : ZMod n)) A = 1 := by
    rw [Measure.map_apply ms mA]
    have : (fun (s : ZMod n) (k : Fin K) => s + ((k : ℕ) : ZMod n)) ⁻¹' A = Set.univ := by
      ext s; simp [A, i, j]
    rw [this, measure_univ]
  have h2 := h.measure_preimage mA.nullMeasurableSet
  rw [h1, Measure.map_apply ms (h.measurable mA)] at h2
  have : (fun (s : ZMod n) (k : Fin K) => s + ((k : ℕ) : ZMod n)) ⁻¹' ((fun ω : Fin K → ZMod n => ω ∘ Fin.rev) ⁻¹' A) = ∅ := by
    ext s
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, A, Function.comp_apply]
    intro e
    have r1 : ((Fin.rev j : Fin K) : ℕ) + 1 = (Fin.rev i : Fin K) := by simp [i, j, Fin.val_rev]; omega
    rw [← r1] at e
    push_cast at e
    have e2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -e
    have := (ZMod.natCast_eq_zero_iff 2 n).mp e2
    exact absurd (Nat.le_of_dvd two_pos this) (by omega)
  rw [this, measure_empty] at h2
  exact zero_ne_one h2

end RTS.BatchSchedules
