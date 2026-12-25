import RTS.Accuracy.ErrorOfAverages.MiniBatchAverages
import RTS.Basics.LinearChains.StationaryChainLimits
import RTS.Accuracy.GrowingNoise.GrowthAlgorithm

/-!
# The recursion of the algorithm as a Markov chain (paper: `thm:averages`)

`rec_chain`: a recursion `z_{k+1} = Φ(z_k, ξ_k)` with noise `ξ_k` of law `N` that is independent of the past is a Markov chain
with the kernel `z ↦ law of Φ(z, ξ)`. The second part shows that such noise exists for every start law: on the product space of
the start and the noise the σ-algebras `pastF` contain the start and the noise of the first `k` steps (`past_adapted`), and the
next noise is independent of them (`past_indep`). `TavgAlgo` uses both parts for the algorithm.
-/

open MeasureTheory Measure ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace RTS.TavgRun

open ReversibleChain (Chain)

section recursion

variable {X O : Type*} [MeasurableSpace X] [MeasurableSpace O] {Φ : X × O → X} {N : Measure O} [IsProbabilityMeasure N]
  {P : Kernel X X} {p₀ : Measure X} {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {ℱ : Filtration ℕ m0} {z : ℕ → Ω → X} {ξ : ℕ → Ω → O}

/-- The state and the noise of the next step, on an event of the past. -/
theorem joint {F : Set Ω} {k : ℕ} (hF : MeasurableSet[ℱ k] F) (mz : Measurable[ℱ k] (z k)) (mξ : Measurable (ξ k))
    (lξ : Q.map (ξ k) = N) (iξ : Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) Q) :
    (Q.restrict F).map (fun o => (z k o, ξ k o)) = ((Q.restrict F).map (z k)).prod N := by
  have mz' : Measurable (z k) := mz.mono (ℱ.le k) le_rfl
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  rw [Measure.map_apply (mz'.prodMk mξ) (hA.prod hB), Measure.map_apply mz' hA, Measure.restrict_apply (mz' hA),
    Measure.restrict_apply ((mz'.prodMk mξ) (hA.prod hB)), ← lξ, Measure.map_apply mξ hB]
  have e : (fun o => (z k o, ξ k o)) ⁻¹' A ×ˢ B ∩ F = (ξ k ⁻¹' B) ∩ (z k ⁻¹' A ∩ F) := by
    ext o; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto
  rw [e, (Indep_iff _ _ _).mp iξ _ _ ⟨B, hB, rfl⟩ ((mz hA).inter hF), mul_comm]

/-- **A recursion with fresh noise is a Markov chain.** -/
theorem rec_chain (hΦ : Measurable Φ) (hP : ∀ x, P x = N.map fun o => Φ (x, o)) (m₀ : Measurable[ℱ 0] (z 0))
    (l₀ : Q.map (z 0) = p₀) (mξ : ∀ k, Measurable[ℱ (k + 1)] (ξ k)) (lξ : ∀ k, Q.map (ξ k) = N)
    (iξ : ∀ k, Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) Q) (st : ∀ k o, z (k + 1) o = Φ (z k o, ξ k o)) :
    Chain Q ℱ P p₀ z := by
  have ad : ∀ k, Measurable[ℱ k] (z k) := fun k => by
    induction k with
    | zero => exact m₀
    | succ k ih =>
      have : z (k + 1) = fun o => Φ (z k o, ξ k o) := funext (st k)
      rw [this]
      exact hΦ.comp ((ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk (mξ k))
  refine ⟨ad, l₀, fun k A hA F hF => ?_⟩
  have mz : Measurable (z k) := (ad k).mono (ℱ.le k) le_rfl
  have mk : Measurable (ξ k) := (mξ k).mono (ℱ.le _) le_rfl
  have hA' : MeasurableSet (Φ ⁻¹' A) := hΦ hA
  have e1 : F ∩ z (k + 1) ⁻¹' A = (fun o => (z k o, ξ k o)) ⁻¹' (Φ ⁻¹' A) ∩ F := by
    ext o; simp only [Set.mem_inter_iff, Set.mem_preimage, st k o]; tauto
  rw [e1, ← Measure.restrict_apply ((mz.prodMk mk) hA'), ← Measure.map_apply (mz.prodMk mk) hA',
    joint hF (ad k) mk (lξ k) (iξ k), Measure.prod_apply hA', lintegral_map (measurable_measure_prodMk_left hA') mz]
  refine lintegral_congr fun o => ?_
  rw [hP, Measure.map_apply (show Measurable fun o' => Φ (z k o, o') from hΦ.comp measurable_prodMk_left) hA]
  rfl

/-- The past of step `k` on the product space: the start and the noise of the first `k` steps. -/
def past (X O : Type*) (k : ℕ) (p : X × (ℕ → O)) : X × (range k → O) := (p.1, fun i => p.2 i)

theorem past_meas (k : ℕ) : Measurable (past X O k) := by unfold past; fun_prop

/-- The filtration of the past. -/
def pastF (X O : Type*) [MeasurableSpace X] [MeasurableSpace O] :
    Filtration ℕ (inferInstance : MeasurableSpace (X × (ℕ → O))) where
  seq k := MeasurableSpace.comap (past X O k) inferInstance
  mono' k l h := by
    let g : X × (range l → O) → X × (range k → O) := fun q =>
      (q.1, fun i => q.2 ⟨i, mem_range.mpr ((mem_range.mp i.2).trans_le h)⟩)
    have mg : Measurable g := by
      refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i => ?_)
      exact (measurable_pi_apply _).comp measurable_snd
    have e : past X O k = g ∘ past X O l := rfl
    change MeasurableSpace.comap (past X O k) inferInstance ≤ MeasurableSpace.comap (past X O l) inferInstance
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono mg.comap_le
  le' k := (past_meas k).comap_le

variable (p₀) in
/-- The noise of step `k` on the product space is independent of the past. -/
theorem past_indep [IsProbabilityMeasure p₀] (k : ℕ) :
    Indep (MeasurableSpace.comap (fun p : X × (ℕ → O) => p.2 k) inferInstance) (pastF X O k) (p₀.prod (CoordPath.seqL N)) := by
  rw [Indep_iff]
  rintro _ _ ⟨B, hB, rfl⟩ ⟨A, hA, rfl⟩
  have ind : iIndepFun (fun (i : ℕ) (w : ℕ → O) => w i) (CoordPath.seqL N) :=
    iIndepFun_infinitePi (X := fun _ o => o) (by fun_prop)
  have i2 := ind.indepFun_finset {k} (range k) (by simp) (fun i => measurable_pi_apply i)
  have mA : MeasurableSet (past X O k ⁻¹' A) := past_meas k hA
  have mB : MeasurableSet ((fun p : X × (ℕ → O) => p.2 k) ⁻¹' B) := (by fun_prop : Measurable fun p : X × (ℕ → O) => p.2 k) hB
  -- at a fixed start
  have key : ∀ x, CoordPath.seqL N (Prod.mk x ⁻¹' ((fun p : X × (ℕ → O) => p.2 k) ⁻¹' B ∩ past X O k ⁻¹' A)) =
      N B * CoordPath.seqL N (Prod.mk x ⁻¹' (past X O k ⁻¹' A)) := fun x => by
    have hA' : MeasurableSet {q : range k → O | (x, q) ∈ A} := measurable_prodMk_left hA
    have hB' : MeasurableSet {q : ({k} : Finset ℕ) → O | q ⟨k, mem_singleton_self k⟩ ∈ B} :=
      (measurable_pi_apply (⟨k, mem_singleton_self k⟩ : ({k} : Finset ℕ))) hB
    have := i2.measure_inter_preimage_eq_mul _ _ hB' hA'
    have eB : CoordPath.seqL N ((fun (w : ℕ → O) (i : ({k} : Finset ℕ)) => w i) ⁻¹'
        {q : ({k} : Finset ℕ) → O | q ⟨k, mem_singleton_self k⟩ ∈ B}) = N B := by
      have e : (CoordPath.seqL N).map (fun w => w k) = N := Measure.infinitePi_map_eval (fun _ => N) k
      conv_rhs => rw [← e, Measure.map_apply (measurable_pi_apply k) hB]
      rfl
    rw [eB] at this
    exact this
  rw [Measure.prod_apply (mB.inter mA), lintegral_congr key, lintegral_const_mul _ (measurable_measure_prodMk_left mA),
    ← Measure.prod_apply mA]
  congr 1
  have e : (p₀.prod (CoordPath.seqL N)).map (fun p => p.2 k) = N := by
    have : (fun p : X × (ℕ → O) => p.2 k) = (fun w : ℕ → O => w k) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (measurable_pi_apply k) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    exact Measure.infinitePi_map_eval (fun _ => N) k
  conv_lhs => rw [← e, Measure.map_apply (by fun_prop) hB]

theorem past_noise [IsProbabilityMeasure p₀] (k : ℕ) : (p₀.prod (CoordPath.seqL N)).map (fun p => p.2 k) = N := by
  have : (fun p : X × (ℕ → O) => p.2 k) = (fun w : ℕ → O => w k) ∘ Prod.snd := rfl
  rw [this, ← Measure.map_map (measurable_pi_apply k) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  exact Measure.infinitePi_map_eval (fun _ => N) k

theorem past_adapted (k : ℕ) : Measurable[pastF X O (k + 1)] fun p : X × (ℕ → O) => p.2 k := by
  have : (fun p : X × (ℕ → O) => p.2 k) = (fun q : X × (range (k + 1) → O) => q.2 ⟨k, by simp⟩) ∘ past X O (k + 1) := rfl
  rw [this]
  exact ((measurable_pi_apply _).comp measurable_snd).comp (comap_measurable _)

theorem past_start : Measurable[pastF X O 0] fun p : X × (ℕ → O) => p.1 := by
  have : (fun p : X × (ℕ → O) => p.1) = Prod.fst ∘ past X O 0 := rfl
  rw [this]
  exact measurable_fst.comp (comap_measurable _)

end recursion

end RTS.TavgRun
