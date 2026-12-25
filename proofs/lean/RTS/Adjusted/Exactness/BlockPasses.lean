import RTS.Adjusted.Exactness.BatchSchedules

/-!
# Passes over the data blocks in random order (paper: batch schedules after `thm:general`)

`order hK b` is the law of the first `K` blocks of a uniformly random permutation of `b 0, …, b (n-1)`, one block for each kick.
It is reversible (`partial_rev`), and so is any number of complete passes with a fresh permutation for each pass (`passes_rev`).
-/

open MeasureTheory

namespace RTS.BatchPasses

open BatchSchedules

variable {B : Type*} [MeasurableSpace B] {n K : ℕ}

/-- The law of the first `K` blocks of a uniformly random permutation of the blocks `b 0, …, b (n-1)`. -/
noncomputable def order (hK : K ≤ n) (b : Fin n → B) : Measure (Fin K → B) :=
  ∑ s : Equiv.Perm (Fin n), (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)⁻¹ • Measure.dirac fun k => b (s (Fin.castLE hK k))

theorem lintegral_order (hK : K ≤ n) (b : Fin n → B) {f : (Fin K → B) → ENNReal} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂order hK b =
      ∑ s : Equiv.Perm (Fin n), (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)⁻¹ * f fun k => b (s (Fin.castLE hK k)) := by
  rw [order, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]

instance prob_order (hK : K ≤ n) (b : Fin n → B) : IsProbabilityMeasure (order hK b) := ⟨by
  have h := lintegral_order hK b (f := fun _ => 1) measurable_const
  rw [lintegral_one] at h
  rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)⟩

/-- A trajectory with at most as many kicks as there are blocks, whose blocks are the first ones of a uniformly random
permutation, satisfies (N). -/
theorem partial_rev (hK : K ≤ n) (b : Fin n → B) :
    MeasurePreserving (fun ω : Fin K → B => ω ∘ Fin.rev) (order hK b) (order hK b) := by
  refine ⟨measurable_rev K, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have hr : Measurable fun ω : Fin K → B => f (ω ∘ Fin.rev) := hf.comp (measurable_rev K)
  rw [lintegral_map hf (measurable_rev K), lintegral_order hK b hr, lintegral_order hK b hf]
  let τ : Equiv.Perm (Fin n) := Equiv.Perm.viaEmbedding Fin.revPerm (Fin.castLEEmb hK)
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun s => ?_
  have e : ∀ k : Fin K, τ (Fin.castLE hK k) = Fin.castLE hK (Fin.rev k) := fun k =>
    Equiv.Perm.viaEmbedding_apply Fin.revPerm (Fin.castLEEmb hK) k
  have h : ((fun k => b (s (Fin.castLE hK k))) ∘ Fin.rev : Fin K → B) = fun k => b ((s * τ) (Fin.castLE hK k)) := by
    funext k
    rw [Equiv.Perm.mul_apply, e]; rfl
  exact congrArg (fun ω => (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)⁻¹ * f ω) h

theorem divNat_rev {m n : ℕ} (i : Fin (m * n)) : i.rev.divNat = i.divNat.rev := by
  ext
  have H₁ : (i : ℕ) % n < n := i.modNat.is_lt
  have H₂ : (i : ℕ) / n < m := i.divNat.is_lt
  change (i.rev : ℕ) / n = m - ((i : ℕ) / n + 1)
  rw [Fin.val_rev]
  have H₃ := Nat.div_add_mod' (i : ℕ) n
  generalize (i : ℕ) / n = q at *
  generalize (i : ℕ) % n = r at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt H₂
  have h1 : (q + d + 1) * n = q * n + d * n + n := by ring
  have h2 : (d + 1) * n = d * n + n := by ring
  rw [show q + d + 1 - (q + 1) = d by omega]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- `m` passes with independent orders of law `P`, one after the other. -/
noncomputable def passes (m : ℕ) (P : Measure (Fin n → B)) : Measure (Fin (m * n) → B) :=
  (Measure.pi fun _ : Fin m => P).map fun η k => η k.divNat k.modNat

/-- Any number of complete passes, each in a fresh reversible order, satisfies (N). -/
theorem passes_rev (m : ℕ) (P : Measure (Fin n → B)) [IsProbabilityMeasure P]
    (hP : MeasurePreserving (fun ω : Fin n → B => ω ∘ Fin.rev) P P) :
    MeasurePreserving (fun ω : Fin (m * n) → B => ω ∘ Fin.rev) (passes m P) (passes m P) := by
  have mJ : Measurable fun (η : Fin m → Fin n → B) (k : Fin (m * n)) => η k.divNat k.modNat :=
    measurable_pi_iff.mpr fun k => (measurable_pi_apply _).comp (measurable_pi_apply _)
  have h := (measurePreserving_pi (fun _ : Fin m => P) (fun _ => P) fun _ => hP).comp (Sampler.iid_rev m P)
  refine ⟨measurable_rev _, ?_⟩
  rw [passes, Measure.map_map (measurable_rev _) mJ]
  conv_rhs => rw [← h.map_eq]
  rw [Measure.map_map mJ h.measurable]
  congr 1
  funext η k
  simp only [Function.comp_apply, divNat_rev, Fin.modNat_rev]

/-- Complete passes over the blocks `b 0, …, b (n-1)`, each in a fresh uniformly random order. -/
theorem reshuffled (m : ℕ) (b : Fin n → B) :
    MeasurePreserving (fun ω : Fin (m * n) → B => ω ∘ Fin.rev) (passes m (order le_rfl b)) (passes m (order le_rfl b)) :=
  passes_rev m _ (partial_rev le_rfl b)

end RTS.BatchPasses
