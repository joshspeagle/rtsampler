import RTS.Langevin.FixedDimension.SmallStepFamilyBias
/-!
# Two stationary laws give two absorbing sets (part of `res:finiteD`(i))

If a Markov kernel has two different stationary laws, then the positive and the negative part of their difference are stationary
and live on disjoint sets, which can be chosen absorbing (`two`).
-/
open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

namespace RTS.FinDAbsorb
open FinDErg

variable {X : Type*} [MeasurableSpace X] {P : Kernel X X} [IsMarkovKernel P]

/-- The positive part of the difference of two stationary laws is stationary. -/
theorem part {α β : Measure X} [IsFiniteMeasure α] [IsFiniteMeasure β] (hα : P ∘ₘ α = α) (hβ : P ∘ₘ β = β) :
    P ∘ₘ (α - β) = α - β := by
  have h1 : α - β ≤ P ∘ₘ (α - β) := by
    rw [Measure.sub_le_iff_le_add]
    have h2 : α ≤ (α - β) + β := Measure.sub_le_iff_le_add.mp le_rfl
    calc α = P ∘ₘ α := hα.symm
      _ ≤ P ∘ₘ ((α - β) + β) := comp_mono P h2
      _ = P ∘ₘ (α - β) + P ∘ₘ β := Measure.comp_add
      _ = _ := by rw [hβ]
  exact (Measure.eq_of_le_of_measure_univ_eq h1 (comp_univ P _).symm).symm

/-- A stationary law lives on an absorbing set. -/
theorem absorb {γ : Measure X} (hγ : P ∘ₘ γ = γ) {S : Set X} (mS : MeasurableSet S) (hS : γ Sᶜ = 0) :
    ∃ A, MeasurableSet A ∧ A ⊆ S ∧ γ Aᶜ = 0 ∧ ∀ s ∈ A, P s Aᶜ = 0 := by
  obtain ⟨A, A0, As⟩ : ∃ A : ℕ → Set X, A 0 = S ∧ ∀ k, A (k + 1) = A k ∩ {s | P s (A k)ᶜ = 0} :=
    ⟨fun k => Nat.rec S (fun _ B => B ∩ {s | P s Bᶜ = 0}) k, rfl, fun k => rfl⟩
  have mA : ∀ k, MeasurableSet (A k) := fun k => by
    induction k with
    | zero => rw [A0]; exact mS
    | succ k ih => rw [As]; exact ih.inter (Kernel.measurable_coe P ih.compl (measurableSet_singleton 0))
  have gA : ∀ k, γ (A k)ᶜ = 0 := fun k => by
    induction k with
    | zero => rw [A0]; exact hS
    | succ k ih =>
      rw [As, Set.compl_inter]
      refine measure_union_null ih ?_
      have h1 : ∫⁻ s, P s (A k)ᶜ ∂γ = 0 := by
        rw [← Measure.bind_apply (mA k).compl (Kernel.aemeasurable _), hγ, ih]
      exact (lintegral_eq_zero_iff (Kernel.measurable_coe P (mA k).compl)).mp h1
  refine ⟨⋂ k, A k, MeasurableSet.iInter mA, ?_, ?_, fun s hs => ?_⟩
  · intro s hs; have := Set.mem_iInter.mp hs 0; rwa [A0] at this
  · rw [Set.compl_iInter]; exact measure_iUnion_null gA
  · rw [Set.compl_iInter]
    refine measure_iUnion_null fun k => ?_
    have := Set.mem_iInter.mp hs (k + 1)
    rw [As] at this; exact this.2

/-- **Two absorbing sets.** -/
theorem two {α β : Measure X} [IsProbabilityMeasure α] [IsProbabilityMeasure β] (hα : P ∘ₘ α = α) (hβ : P ∘ₘ β = β)
    (hne : α ≠ β) :
    ∃ A B : Set X, MeasurableSet A ∧ MeasurableSet B ∧ A.Nonempty ∧ B.Nonempty ∧ A ∩ B = ∅ ∧ (∀ s ∈ A, P s Aᶜ = 0) ∧ ∀ s ∈ B,
        P s Bᶜ = 0 := by
  have nz : ∀ {α β : Measure X} [IsProbabilityMeasure α] [IsProbabilityMeasure β], α ≠ β → α - β ≠ 0 := by
    intro α β _ _ h h0
    refine h (Measure.eq_of_le_of_measure_univ_eq ?_ (by simp))
    have := Measure.sub_le_iff_le_add.mp (le_of_eq h0)
    rwa [zero_add] at this
  obtain ⟨S, mS, s1, s2⟩ := mutually_singular_measure_sub (μ := α) (ν := β)
  obtain ⟨A, mA, a1, a2, a3⟩ := absorb (part hα hβ) mS.compl (by rwa [compl_compl])
  obtain ⟨B, mB, b1, b2, b3⟩ := absorb (part hβ hα) mS s2
  have ne : ∀ {γ : Measure X} {C : Set X}, γ ≠ 0 → γ Cᶜ = 0 → C.Nonempty := by
    intro γ C h h0
    by_contra hC
    rw [Set.not_nonempty_iff_eq_empty.mp hC, Set.compl_empty, Measure.measure_univ_eq_zero] at h0
    exact h h0
  refine ⟨A, B, mA, mB, ne (nz hne) a2, ne (nz hne.symm) b2, ?_, a3, b3⟩
  exact Set.eq_empty_of_forall_notMem fun s hs => a1 hs.1 (b1 hs.2)

end RTS.FinDAbsorb
