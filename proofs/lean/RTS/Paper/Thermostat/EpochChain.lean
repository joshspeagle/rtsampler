import RTS.Paper.Thermostat.SmoothPosterior
import RTS.Accuracy.Epochs.AlgorithmShuffledData

/-!
# Epochs that pass through the data in a random order

This file defines the chains of Proposition 5 (`prop:epochs`), which is in `Epochs.lean`, and shows that they are the chains of the archive.

An epoch has `m` steps. A random order `σ` of the data gives every observation one place `(e, a)`, where `e` is the step and `a` is the place in
the batch, and all orders are equally likely. The batch has the places `J ⊕ J`, which are its two halves. All steps of an epoch use the same
order, and the next epoch draws a new one.
-/

open MeasureTheory Measure ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.Paper.Thermostat

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type*} [Fintype J] {m : ℕ}

/-- **The undamped kick** `v⁺ = v + h ḡ(y)`. All other parts of the step are as in Algorithm 1. -/
noncomputable def undampedStep (h γ : ℝ) (g : ι → E → E) (z : State E) (u : Draws J ι E) : State E :=
  driftRefresh h γ (mid h z) (z.2 + h • batchMean (fun j => g (u.1.1 j) (mid h z)) (fun j => g (u.1.2 j) (mid h z))) u.2

/-- **An order of the data.** The observation `σ (e, a)` has the place `a` in the batch of the step `e`. Every observation has exactly
one place. -/
abbrev Order (m : ℕ) (J ι : Type*) := Fin m × (J ⊕ J) ≃ ι

/-- The two halves of the batch of the step `e`. -/
def batchOf (σ : Order m J ι) (e : Fin m) : (J → ι) × (J → ι) := (fun j => σ (e, Sum.inl j), fun j => σ (e, Sum.inr j))

/-- **An epoch.** The one-step map `S` acts for `e = 0, …, m - 1` with the batches of the order `σ = u.1` and the refresh vectors
`ξ_e = u.2 e`. -/
def epoch (S : State E → Draws J ι E → State E) (z : State E) (u : Order m J ι × (Fin m → E)) : State E :=
  (List.finRange m).foldl (fun z e => S z (batchOf u.1 e, u.2 e)) z

/-- The state after the first `j` steps of an epoch. -/
def epochUpTo (S : State E → Draws J ι E → State E) (j : ℕ) (z : State E) (u : Order m J ι × (Fin m → E)) : State E :=
  ((List.finRange m).take j).foldl (fun z e => S z (batchOf u.1 e, u.2 e)) z

instance : MeasurableSpace (Order m J ι) := ⊤

instance : MeasurableSingletonClass (Order m J ι) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- **The random numbers of an epoch.** All orders are equally likely, and the refresh vectors are independent and standard normal. -/
noncomputable def epochLaw (m : ℕ) (J ι : Type*) [Fintype J] (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (Order m J ι × (Fin m → E)) :=
  (uniformOn (Set.univ : Set (Order m J ι))).prod (Measure.pi fun _ => stdGaussian E)

/-- **The distribution of the state after the first `j` steps of an epoch** in a random order. The state before the epoch has the
distribution `μ`. -/
noncomputable def afterSteps [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : State E → Draws J ι E → State E) (j : ℕ) (μ : Measure (State E)) : Measure (State E) :=
  (μ.prod (epochLaw m J ι E)).map fun q => epochUpTo S j q.1 q.2

end Definitions

/-! ### These chains are those of the archive -/

section Words

open EpoWord (wk mx lint_cons lint_mx)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {β : Type*}
  {m : ℕ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem fold_measurable {T : β → State E → E → State E} (mT : ∀ b, Measurable fun q : State E × E => T b q.1 q.2) (B : Fin m → β)
    (l : List (Fin m)) : Measurable fun q : State E × (Fin m → E) => l.foldl (fun z e => T (B e) z (q.2 e)) q.1 := by
  induction l with
  | nil => exact measurable_fst
  | cons a l ih =>
    have s := (mT (B a)).comp (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd) :
      Measurable fun q : State E × (Fin m → E) => (q.1, q.2 a))
    have e := ih.comp (s.prodMk measurable_snd)
    exact e

omit [BorelSpace E] in
/-- The first `j` steps of an epoch with the batches `B 0, …, B (m - 1)`. -/
theorem word_kernel {P : β → Kernel (State E) (State E)} {T : β → State E → E → State E}
    (mT : ∀ b, Measurable fun q : State E × E => T b q.1 q.2) (hP : ∀ b z, P b z = (stdGaussian E).map (T b z)) {f : State E → ℝ≥0∞}
    (mf : Measurable f) (m : ℕ) (B : Fin m → β) (j : ℕ) (z : State E) : ∫⁻ y, f y ∂wk P ((List.ofFn B).take j) z =
      ∫⁻ ξ, f (((List.finRange m).take j).foldl (fun z e => T (B e) z (ξ e)) z) ∂Measure.pi fun _ : Fin m => stdGaussian E := by
  induction m generalizing z j with
  | zero =>
    rw [List.ofFn_zero, List.take_nil, wk, Kernel.id_apply, lintegral_dirac' _ mf]
    simp
  | succ m ih =>
    cases j with
    | zero =>
      rw [List.take_zero, List.take_zero, wk, Kernel.id_apply, lintegral_dirac' _ mf]
      simp
    | succ j =>
      have k : ∀ ξ : Fin (m + 1) → E, ((List.finRange (m + 1)).take (j + 1)).foldl (fun z e => T (B e) z (ξ e)) z =
          ((List.finRange m).take j).foldl (fun z e => T (B e.succ) z (ξ e.succ)) (T (B 0) z (ξ 0)) := fun ξ => by
        rw [List.finRange_succ, List.take_succ_cons, List.foldl_cons, ← List.map_take, List.foldl_map]
      have me : Measurable fun ξ₀ : E => T (B 0) z ξ₀ := (mT (B 0)).comp measurable_prodMk_left
      have mF : Measurable fun q : E × (Fin m → E) =>
          f (((List.finRange m).take j).foldl (fun z e => T (B e.succ) z (q.2 e)) (T (B 0) z q.1)) := by
        have e := (fold_measurable mT (fun e : Fin m => B e.succ) ((List.finRange m).take j)).comp
          ((me.comp measurable_fst).prodMk measurable_snd)
        exact mf.comp e
      have w := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => stdGaussian E) 0).lintegral_comp mF
      have w' : ∫⁻ ξ, f (((List.finRange (m + 1)).take (j + 1)).foldl (fun z e => T (B e) z (ξ e)) z)
          ∂Measure.pi (fun _ : Fin (m + 1) => stdGaussian E) =
          ∫⁻ q, f (((List.finRange m).take j).foldl (fun z e => T (B e.succ) z (q.2 e)) (T (B 0) z q.1))
            ∂(stdGaussian E).prod (Measure.pi fun _ : Fin m => stdGaussian E) := by
        rw [← w]; exact lintegral_congr fun ξ => by rw [k]; rfl
      rw [w', lintegral_prod _ mF.aemeasurable, List.ofFn_succ, List.take_succ_cons, lint_cons _ _ mf, hP,
        lintegral_map (mf.lintegral_kernel) me]
      exact lintegral_congr fun ξ₀ => ih (fun e => B e.succ) j (T (B 0) z ξ₀)

variable {J ι : Type*} [Fintype J]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem upTo_all (S : State E → Draws J ι E → State E) : epochUpTo (m := m) S m = epoch S := by
  funext z u
  rw [epochUpTo, epoch, List.take_of_length_le (by simp)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem upTo_measurable [Finite ι] {β : Type*} {T : β → State E → E → State E} (mT : ∀ b, Measurable fun q : State E × E => T b q.1 q.2)
    (B : Order m J ι → Fin m → β) {S : State E → Draws J ι E → State E} (hS : ∀ σ e z ξ, S z (batchOf σ e, ξ) = T (B σ e) z ξ) (j : ℕ) :
    Measurable fun q : State E × (Order m J ι × (Fin m → E)) => epochUpTo S j q.1 q.2 := by
  have k : ∀ σ : Order m J ι, Measurable fun q : State E × (Fin m → E) => epochUpTo S j q.1 (σ, q.2) := fun σ => by
    simp only [epochUpTo, hS]; exact fold_measurable mT (B σ) ((List.finRange m).take j)
  have K : Measurable fun q : Order m J ι × (State E × (Fin m → E)) => epochUpTo S j q.2.1 (q.1, q.2.2) :=
    measurable_from_prod_countable_right k
  have F : Measurable fun q : State E × (Order m J ι × (Fin m → E)) => ((q.2.1, (q.1, q.2.2)) : Order m J ι × (State E × (Fin m → E))) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have e := K.comp F
  exact e

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem epoch_measurable [Finite ι] {β : Type*} {T : β → State E → E → State E} (mT : ∀ b, Measurable fun q : State E × E => T b q.1 q.2)
    (B : Order m J ι → Fin m → β) {S : State E → Draws J ι E → State E} (hS : ∀ σ e z ξ, S z (batchOf σ e, ξ) = T (B σ e) z ξ) :
    Measurable fun q : State E × (Order m J ι × (Fin m → E)) => epoch S q.1 q.2 := by
  rw [← upTo_all]; exact upTo_measurable mT B hS m

variable [DecidableEq J] [Fintype ι] [DecidableEq ι]

/-- **The first `j` steps of an epoch in the archive are those of the paper**, for any distribution `q` of the order. -/
theorem upTo_kernel_any (q : Measure (Order m J ι)) [IsProbabilityMeasure q] {P : β → Kernel (State E) (State E)} {T : β → State E → E → State E}
    (mT : ∀ b, Measurable fun q : State E × E => T b q.1 q.2) (hP : ∀ b z, P b z = (stdGaussian E).map (T b z))
    (B : Order m J ι → Fin m → β) {S : State E → Draws J ι E → State E} (hS : ∀ σ e z ξ, S z (batchOf σ e, ξ) = T (B σ e) z ξ)
    (j : ℕ) (z : State E) : mx (fun σ => q.real {σ}) (fun σ => wk P ((List.ofFn (B σ)).take j)) z =
      (q.prod (Measure.pi fun _ : Fin m => stdGaussian E)).map (epochUpTo S j z) := by
  have ee : ∀ u : Order m J ι × (Fin m → E), epochUpTo S j z u =
      ((List.finRange m).take j).foldl (fun z e => T (B u.1 e) z (u.2 e)) z := fun u => by simp only [epochUpTo, hS]
  have me : Measurable (epochUpTo (m := m) S j z) := (upTo_measurable mT B hS j).comp measurable_prodMk_left
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  have mm : Measurable fun u : Order m J ι × (Fin m → E) => f (epochUpTo S j z u) := mf.comp me
  rw [lint_mx, lintegral_map mf me, lintegral_prod _ mm.aemeasurable, lintegral_fintype]
  refine sum_congr rfl fun σ _ => ?_
  rw [ofReal_measureReal, mul_comm, word_kernel mT hP mf m (B σ) j z]
  simp only [ee]

/-- The weights `pe` give the same probability to every order. -/
theorem uniform_order [Nonempty (Order m J ι)] : (fun σ => (uniformOn (Set.univ : Set (Order m J ι))).real {σ}) = EpoData.pe m (J ⊕ J) ι :=
  funext fun σ => by
    rw [measureReal_def, uniformOn_univ, count_singleton, EpoData.pe, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]

/-- The first `j` steps of an epoch, if all orders are equally likely. -/
theorem upTo_kernel [Nonempty (Order m J ι)] {P : β → Kernel (State E) (State E)} {T : β → State E → E → State E}
    (mT : ∀ b, Measurable fun q : State E × E => T b q.1 q.2) (hP : ∀ b z, P b z = (stdGaussian E).map (T b z))
    (B : Order m J ι → Fin m → β) {S : State E → Draws J ι E → State E} (hS : ∀ σ e z ξ, S z (batchOf σ e, ξ) = T (B σ e) z ξ)
    (j : ℕ) (z : State E) :
    mx (EpoData.pe m (J ⊕ J) ι) (fun σ => wk P ((List.ofFn (B σ)).take j)) z = (epochLaw m J ι E).map (epochUpTo S j z) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Order m J ι))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [← uniform_order]; exact upTo_kernel_any _ mT hP B hS j z

/-- **An epoch in the archive is an epoch in the paper**, for any distribution `q` of the order. -/
theorem epoch_kernel_any (q : Measure (Order m J ι)) [IsProbabilityMeasure q] {P : β → Kernel (State E) (State E)}
    {T : β → State E → E → State E} (mT : ∀ b, Measurable fun q : State E × E => T b q.1 q.2)
    (hP : ∀ b z, P b z = (stdGaussian E).map (T b z)) (B : Order m J ι → Fin m → β) {S : State E → Draws J ι E → State E}
    (hS : ∀ σ e z ξ, S z (batchOf σ e, ξ) = T (B σ e) z ξ) (z : State E) :
    mx (fun σ => q.real {σ}) (fun σ => wk P (List.ofFn (B σ))) z = (q.prod (Measure.pi fun _ : Fin m => stdGaussian E)).map (epoch S z) := by
  have e := upTo_kernel_any q mT hP B hS m z
  have t : ∀ σ, (List.ofFn (B σ)).take m = List.ofFn (B σ) := fun σ => List.take_of_length_le (by simp)
  simp only [t, upTo_all] at e
  exact e

/-- An epoch, if all orders are equally likely. -/
theorem epoch_kernel [Nonempty (Order m J ι)] {P : β → Kernel (State E) (State E)} {T : β → State E → E → State E}
    (mT : ∀ b, Measurable fun q : State E × E => T b q.1 q.2) (hP : ∀ b z, P b z = (stdGaussian E).map (T b z))
    (B : Order m J ι → Fin m → β) {S : State E → Draws J ι E → State E} (hS : ∀ σ e z ξ, S z (batchOf σ e, ξ) = T (B σ e) z ξ)
    (z : State E) : mx (EpoData.pe m (J ⊕ J) ι) (fun σ => wk P (List.ofFn (B σ))) z = (epochLaw m J ι E).map (epoch S z) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Order m J ι))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [← uniform_order]; exact epoch_kernel_any _ mT hP B hS z

omit [DecidableEq J] [DecidableEq ι] in
instance [Nonempty (Order m J ι)] : IsProbabilityMeasure (epochLaw m J ι E) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Order m J ι))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  unfold epochLaw; infer_instance

end Words

/-! #### One step with a fixed batch -/

section Fixed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- One step of the archive with the batch `b`. -/
theorem fixed_kernel {s : E → E} {n : β → E → E} {Kh : ℝ → β → E → E →L[ℝ] E} {h : ℝ} (M : GrowKernel.Msr s n (Kh h)) (γ : ℝ)
    (b : β) {T : State E → E → State E} (mT : Measurable fun q : State E × E => T q.1 q.2)
    (hT : ∀ z ξ, T z ξ = KineticRefresh.mv (ChainStep.GG s n Kh h b z) (RefreshExpansion.ca γ h) (RefreshExpansion.cs γ h) ξ)
    (z : State E) : ChainStep.Pk s n (Measure.dirac b) Kh γ h z = (stdGaussian E).map (T z) := by
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  have m : Measurable (T z) := mT.comp measurable_prodMk_left
  rw [lintegral_map mf m, GrowKernel.lint_Pk M γ mf, Finset.sum_eq_single b, dirac_apply_of_mem (Set.mem_singleton b), mul_one]
  · exact lintegral_congr fun ξ => by rw [hT]
  · intro c _ hc
    rw [dirac_apply' _ (measurableSet_singleton c), Set.indicator_of_notMem (by simpa using hc.symm), mul_zero]
  · intro hb; exact (hb (mem_univ b)).elim

end Fixed

/-! #### The undamped kick -/

section Plain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type*} [Fintype J] [Nonempty J]

theorem batchMean_split (s : E) (a b : J → E) : batchMean (fun j => s + a j) (fun j => s + b j) = s + batchMean a b := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have c : (2 * (Fintype.card J : ℝ))⁻¹ * Fintype.card J = 1 / 2 := by field_simp
  simp only [batchMean, sum_add_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, c]
  module

/-- The step with the undamped kick is a step of the archive with the damping matrix `1`, if `n b` is the error of the mean of the batch `b'`. -/
theorem undampedStep_mv {β : Type*} {s : E → E} {ξ g : ι → E → E} (hg : ∀ i x, g i x = s x + ξ i x) {n : β → E → E} {b : β}
    {b' : (J → ι) × (J → ι)} (hn : ∀ x, n b x = batchMean (fun j => ξ (b'.1 j) x) fun j => ξ (b'.2 j) x) (h γ : ℝ) (z : State E) (ζ : E) :
    undampedStep h γ g z (b', ζ) = KineticRefresh.mv (ChainStep.GG s n (fun _ _ _ => 1) h b z) (RefreshExpansion.ca γ h)
      (RefreshExpansion.cs γ h) ζ := by
  have e : batchMean (fun j => g (b'.1 j) (mid h z)) (fun j => g (b'.2 j) (mid h z)) = s (mid h z) + n b (mid h z) := by
    simp only [hg, hn]; exact batchMean_split _ _ _
  change driftRefresh h γ (mid h z) (z.2 + h • batchMean (fun j => g (b'.1 j) (mid h z)) (fun j => g (b'.2 j) (mid h z))) ζ = _
  rw [e]
  simp only [ChainStep.GG, ChainStep.nv]; rfl

omit [Nonempty J] in
/-- The mean of a batch in the archive, for the two ways of numbering its places. -/
theorem av_sum (ξ : ι → E) (b : J ⊕ J → ι) : BatchVar.av ξ b = batchMean (fun j => ξ (b (Sum.inl j))) fun j => ξ (b (Sum.inr j)) := by
  rw [BatchVar.av, Fintype.sum_sum_type, Fintype.card_sum, batchMean]; push_cast; rw [two_mul]

omit [Nonempty J] in
theorem nv_mean (ξ : ι → E) (b : (J → ι) × (J → ι)) :
    CutSharp.nv (BatchVar.av ξ) b = batchMean (fun j => ξ (b.1 j)) fun j => ξ (b.2 j) := by
  rw [CutSharp.nv, BatchVar.av, BatchVar.av, batchMean, ← smul_add, smul_smul, mul_inv, one_div]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [Nonempty J] in
theorem undampedStep_measurable {g : ι → E → E} (cg : ∀ i, Continuous (g i)) (h γ : ℝ) (b : (J → ι) × (J → ι)) :
    Measurable fun q : State E × E => undampedStep h γ g q.1 (b, q.2) := by
  have m : Continuous fun q : State E × E => mid h q.1 := by unfold mid; fun_prop
  have a : Continuous fun q : State E × E => batchMean (fun j => g (b.1 j) (mid h q.1)) (fun j => g (b.2 j) (mid h q.1)) := by
    unfold batchMean
    exact ((continuous_finsetSum _ fun j _ => (cg _).comp m).add (continuous_finsetSum _ fun j _ => (cg _).comp m)).const_smul _
  have v : Continuous fun q : State E × E => q.1.2 + h • batchMean (fun j => g (b.1 j) (mid h q.1)) (fun j => g (b.2 j) (mid h q.1)) :=
    (continuous_snd.comp continuous_fst).add (a.const_smul h)
  have c : Continuous fun q : State E × E => driftRefresh h γ (mid h q.1)
      (q.1.2 + h • batchMean (fun j => g (b.1 j) (mid h q.1)) (fun j => g (b.2 j) (mid h q.1))) q.2 := by
    unfold driftRefresh
    exact (m.add (v.const_smul _)).prodMk ((v.const_smul _).add (continuous_snd.const_smul _))
  exact c.measurable

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nonempty J] [FiniteDimensional ℝ E] [BorelSpace E] [Fintype J] in
/-- A step is measurable if it is measurable for every batch. -/
theorem measurable_of_batches [Finite J] [Finite ι] {S : State E → Draws J ι E → State E} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (m : ∀ b, Measurable fun q : State E × E => S q.1 (b, q.2)) : Measurable fun q : State E × Draws J ι E => S q.1 q.2 := by
  have K : Measurable fun q : ((J → ι) × (J → ι)) × (State E × E) => S q.2.1 (q.1, q.2.2) := measurable_from_prod_countable_right m
  have F : Measurable fun q : State E × Draws J ι E => ((q.2.1, (q.1, q.2.2)) : ((J → ι) × (J → ι)) × (State E × E)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have e := K.comp F
  exact e

end Plain

/-! #### One stationary distribution for every small step -/

section Laws

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] {U : Type*} [MeasurableSpace U] {ρ : Measure U}
  [IsProbabilityMeasure ρ]

omit [InnerProductSpace ℝ E] in
theorem choose_laws {T : ℝ → State E → U → State E} (mT : ∀ h, Measurable fun q : State E × U => T h q.1 q.2)
    {k : ℝ → Kernel (State E) (State E)} (hk : ∀ h z, k h z = ρ.map (T h z)) {h₁ : ℝ} (one : ∀ h, 0 < h → h ≤ h₁ → NfxBias.One {0} (k h)) :
    ∃ μ : ℝ → Measure (State E), ∀ h, 0 < h → h ≤ h₁ → OnlyStationary (T h) ρ (μ h) := by
  have ex : ∀ h, ∃ μ : Measure (State E), 0 < h → h ≤ h₁ → OnlyStationary (T h) ρ μ := fun h => by
    by_cases c : 0 < h ∧ h ≤ h₁
    · obtain ⟨μ, hμ⟩ := exists_only (mT h) (hk h) (one h c.1 c.2)
      exact ⟨μ, fun _ _ => hμ⟩
    · exact ⟨0, fun a b => (c ⟨a, b⟩).elim⟩
  choose μ hμ using ex
  exact ⟨μ, hμ⟩

end Laws

end RTS.Paper.Thermostat
