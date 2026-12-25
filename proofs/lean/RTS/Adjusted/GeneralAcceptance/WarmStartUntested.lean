import RTS.Adjusted.GeneralAcceptance.WarmStartRejections

/-!
# Warm starts: the chain without the test, and the summary
(paper: `prop:rejections`(ii))

`unadj` runs the same iterations as `AccTeleWarm.chain` but moves to the end of the path in every case. As long as nothing is rejected, both chains agree
(`no_rejection`). So the laws after `n` iterations differ on every event by at most the probability of a rejection (`close`).

`Warm` lists what a start with a bounded density gives for a tested path with a small rejection rate, and `warm_of` proves it. `warm_paired` is the case
of the chain `P` of `thm:exactness`, for any reversal-paired family and so for noisy gradients as well.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped ENNReal

namespace RTS.AccTeleFree

open TestedPath AccTelePath AccTeleWarm ExactChain

variable {Z : Type*} [MeasurableSpace Z] {ρ μ₀ : Measure Z} {R : Z → Z} {β : ℝ≥0∞}

/-- The chain without the test: a move by `Q`, and then the path. -/
noncomputable def unadj (Q : Kernel Z Z) (l : List (Kernel (Z × ℝ) (Z × ℝ))) : Kernel Z Z :=
  ((runK l).comap (fun z => (z, 0)) (by fun_prop)).map Prod.fst ∘ₖ Q

section Close

variable {Q : Kernel Z Z} [IsMarkovKernel Q] {l : List (Kernel (Z × ℝ) (Z × ℝ))} (hR : Measurable R) (hl : ∀ κ ∈ l, IsMarkovKernel κ)

omit [IsMarkovKernel Q] in
theorem lintegral_unadj {g : Z → ℝ≥0∞} (hg : Measurable g) (z : Z) :
    ∫⁻ z', g z' ∂unadj Q l z = ∫⁻ z', ∫⁻ y, g y.1 ∂runK l (z', 0) ∂Q z := by
  rw [unadj, Kernel.lintegral_comp _ _ _ hg]
  refine lintegral_congr fun z' => ?_
  rw [Kernel.map_apply _ measurable_fst, lintegral_map hg measurable_fst, Kernel.comap_apply]

include hl

theorem markov_unadj : IsMarkovKernel (unadj Q l) := by
  have := markov_runK l hl
  have : IsMarkovKernel (((runK l).comap (fun z => (z, 0)) (by fun_prop)).map Prod.fst) := Kernel.IsMarkovKernel.map _ measurable_fst
  unfold unadj; infer_instance

theorem markov_chain : IsMarkovKernel (chain Q l hR) := by
  have := markov_tested l hl hR
  unfold chain; infer_instance

variable [IsFiniteMeasure μ₀]

/-- Without a rejection the two chains agree. -/
theorem no_rejection (n : ℕ) {g : Z → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, (if y.2 = 0 then g y.1 else 0) ∂((counted Q l hR ^ n) ∘ₘ (μ₀.prod (dirac 0))) ≤ ∫⁻ z, g z ∂((unadj Q l ^ n) ∘ₘ μ₀) := by
  have m1 : ∀ {g : Z → ℝ≥0∞}, Measurable g → Measurable fun y : Z × ℕ => if y.2 = 0 then g y.1 else 0 := fun h =>
    Measurable.ite (measurable_snd (measurableSet_singleton 0)) (h.comp measurable_fst) measurable_const
  induction n generalizing g with
  | zero =>
    rw [law_zero, law_zero, lintegral_prod _ (m1 hg).aemeasurable]
    simp
  | succ n ih =>
    rw [law_succ, law_succ, Measure.lintegral_bind (Kernel.aemeasurable _) (m1 hg).aemeasurable,
      Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
    refine (lintegral_mono fun y => ?_).trans (ih (g := fun z => ∫⁻ z', g z' ∂unadj Q l z) hg.lintegral_kernel)
    beta_reduce
    rw [lintegral_counted hR hl (m1 hg)]
    by_cases h : y.2 = 0
    · rw [if_pos h, lintegral_unadj hg]
      refine lintegral_mono fun z => lintegral_mono fun p => ?_
      simp only [h, if_true, zero_add, one_ne_zero, if_false, mul_zero, add_zero]
      exact mul_le_of_le_one_left' (min_le_left _ _)
    · simp [h]

variable (hQ : Q.Invariant ρ) (hP : (tested l hR).Invariant ρ) (h₀ : μ₀ ≤ β • ρ)
include hQ hP h₀

/-- One side of the comparison. -/
theorem chain_le (n : ℕ) {A : Set Z} (hA : MeasurableSet A) :
    ((chain Q l hR ^ n) ∘ₘ μ₀) A ≤ ((unadj Q l ^ n) ∘ₘ μ₀) A + n * (β * rej ρ l) := by
  have mg : Measurable (A.indicator (1 : Z → ℝ≥0∞)) := measurable_one.indicator hA
  have m0 : MeasurableSet {y : Z × ℕ | y.2 ≠ 0} := measurable_snd (measurableSet_singleton 0).compl
  rw [← lintegral_indicator_one hA, ← fst_law hR hl n mg]
  calc ∫⁻ y, A.indicator (1 : Z → ℝ≥0∞) y.1 ∂((counted Q l hR ^ n) ∘ₘ (μ₀.prod (dirac 0)))
      ≤ ∫⁻ y, ((if y.2 = 0 then A.indicator (1 : Z → ℝ≥0∞) y.1 else 0) + {y : Z × ℕ | y.2 ≠ 0}.indicator 1 y)
          ∂((counted Q l hR ^ n) ∘ₘ (μ₀.prod (dirac 0))) := lintegral_mono fun y => by
        by_cases h : y.2 = 0
        · simp [h]
        · simp only [h, if_false, zero_add]
          rw [Set.indicator_of_mem (show y ∈ {y : Z × ℕ | y.2 ≠ 0} from h)]
          exact Set.indicator_le (fun _ _ => le_rfl) _
    _ = ∫⁻ y, (if y.2 = 0 then A.indicator (1 : Z → ℝ≥0∞) y.1 else 0) ∂((counted Q l hR ^ n) ∘ₘ (μ₀.prod (dirac 0))) +
          ((counted Q l hR ^ n) ∘ₘ (μ₀.prod (dirac 0))) {y | y.2 ≠ 0} := by
        rw [lintegral_add_right _ (measurable_one.indicator m0), lintegral_indicator_one m0]
    _ ≤ _ := by
        rw [← lintegral_indicator_one hA]
        exact add_le_add (no_rejection hR hl n mg) (some_rejection hR hl hQ hP h₀ n)

/-- **The test changes the law after `n` iterations by at most `n β` times the rejection rate**, on every event. This bounds the total variation distance
between the chain with the test and the chain without it. -/
theorem close [IsProbabilityMeasure μ₀] (n : ℕ) {A : Set Z} (hA : MeasurableSet A) :
    ((chain Q l hR ^ n) ∘ₘ μ₀) A ≤ ((unadj Q l ^ n) ∘ₘ μ₀) A + n * (β * rej ρ l) ∧
      ((unadj Q l ^ n) ∘ₘ μ₀) A ≤ ((chain Q l hR ^ n) ∘ₘ μ₀) A + n * (β * rej ρ l) := by
  refine ⟨chain_le hR hl hQ hP h₀ n hA, ?_⟩
  have m1 := markov_unadj (Q := Q) hl
  have m2 := markov_chain (Q := Q) hR hl
  have p : ∀ {κ : Kernel Z Z} [IsMarkovKernel κ], IsProbabilityMeasure ((κ ^ n) ∘ₘ μ₀) := fun {κ} _ => by
    induction n with
    | zero => rw [law_zero]; infer_instance
    | succ n ih => rw [law_succ]; infer_instance
  have p1 : IsProbabilityMeasure ((unadj Q l ^ n) ∘ₘ μ₀) := p
  have p2 : IsProbabilityMeasure ((chain Q l hR ^ n) ∘ₘ μ₀) := p
  have h := chain_le hR hl hQ hP h₀ n hA.compl
  rw [prob_compl_eq_one_sub hA, prob_compl_eq_one_sub hA] at h
  have a1 : ((unadj Q l ^ n) ∘ₘ μ₀) A ≤ 1 := prob_le_one
  have c : 1 - ((unadj Q l ^ n) ∘ₘ μ₀) A + ((unadj Q l ^ n) ∘ₘ μ₀) A ≤
      1 - ((unadj Q l ^ n) ∘ₘ μ₀) A + (((chain Q l hR ^ n) ∘ₘ μ₀) A + n * (β * rej ρ l)) := by
    rw [tsub_add_cancel_of_le a1]
    calc (1 : ℝ≥0∞) ≤ 1 - ((unadj Q l ^ n) ∘ₘ μ₀) A + n * (β * rej ρ l) + ((chain Q l hR ^ n) ∘ₘ μ₀) A := tsub_le_iff_right.mp h
      _ = _ := by ring
  exact (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).mp c

end Close

/-! ### Summary -/

/-- **What a warm start gives.** The chain applies `Q` and then the path `l` with one test, starts from `μ₀`, and has the stationary law `ρ`. The statements
are about `n` iterations. -/
structure Warm (ρ μ₀ : Measure Z) (Q : Kernel Z Z) (l : List (Kernel (Z × ℝ) (Z × ℝ))) (hR : Measurable R) (β ε : ℝ≥0∞) (n : ℕ) : Prop where
  /-- The law after `n` iterations has a density of at most `β` with respect to the stationary law. -/
  density : (chain Q l hR ^ n) ∘ₘ μ₀ ≤ β • ρ
  /-- The next path is rejected with a mean probability of at most `β ε`. -/
  next : ∫⁻ z, reject l z ∂(Q ∘ₘ ((chain Q l hR ^ n) ∘ₘ μ₀)) ≤ β * ε
  /-- The mean number of rejections is at most `n β ε`. -/
  count : ∫⁻ y, (y.2 : ℝ≥0∞) ∂((counted Q l hR ^ n) ∘ₘ (μ₀.prod (dirac 0))) ≤ n * (β * ε)
  /-- The probability of any rejection is at most `n β ε`. -/
  any : ((counted Q l hR ^ n) ∘ₘ (μ₀.prod (dirac 0))) {y | y.2 ≠ 0} ≤ n * (β * ε)
  /-- The law differs from the one of the chain without the test by at most `n β ε` on every event. -/
  untested : ∀ A, MeasurableSet A → ((chain Q l hR ^ n) ∘ₘ μ₀) A ≤ ((unadj Q l ^ n) ∘ₘ μ₀) A + n * (β * ε) ∧
    ((unadj Q l ^ n) ∘ₘ μ₀) A ≤ ((chain Q l hR ^ n) ∘ₘ μ₀) A + n * (β * ε)

/-- A larger bound for the rejection rate may take the place of `ε`. -/
theorem Warm.mono {Q : Kernel Z Z} {l : List (Kernel (Z × ℝ) (Z × ℝ))} {hR : Measurable R} {ε ε' : ℝ≥0∞} {n : ℕ} (w : Warm ρ μ₀ Q l hR β ε n)
    (h : ε ≤ ε') : Warm ρ μ₀ Q l hR β ε' n where
  density := w.density
  next := w.next.trans (by gcongr)
  count := w.count.trans (by gcongr)
  any := w.any.trans (by gcongr)
  untested := fun A hA => ⟨(w.untested A hA).1.trans (by gcongr), (w.untested A hA).2.trans (by gcongr)⟩

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ₀] {Q : Kernel Z Z} [IsMarkovKernel Q]

/-- **Warm starts.** The path is a palindromic sequence of steps and refreshes, as in `thm:refresh`(ii), and is rejected with a mean probability of at most
`ε` in the stationary law `ρ`. The kernel `Q` preserves `ρ`, and the start has a density of at most `β` with respect to `ρ`. -/
theorem warm_of (hR : ∀ z, R (R z) = z) (hRρ : MeasurePreserving R ρ ρ) {l : List (Kernel (Z × ℝ) (Z × ℝ))} (hpal : l.reverse = l)
    (hl : ∀ κ ∈ l, Segment ρ R κ) (hQ : Q.Invariant ρ) (h₀ : μ₀ ≤ β • ρ) {ε : ℝ≥0∞} (hε : rej ρ l ≤ ε) (n : ℕ) :
    Warm ρ μ₀ Q l hRρ.measurable β ε n := by
  have hM : ∀ κ ∈ l, IsMarkovKernel κ := fun κ hκ => (hl κ hκ).markov
  have hP := TestedPath.invariant hR hRρ hpal hl
  exact
  { density := law_le (hP.comp hQ) h₀ n
    next := (mean_reject _ hQ hP h₀ n).trans (by gcongr)
    count := (mean_count _ hM hQ hP h₀ n).trans (by gcongr)
    any := (some_rejection _ hM hQ hP h₀ n).trans (by gcongr)
    untested := fun A hA =>
      have c := close _ hM hQ hP h₀ n hA
      ⟨c.1.trans (by gcongr), c.2.trans (by gcongr)⟩ }

variable {B : Type*} [MeasurableSpace B] {Ξ : Measure B} [IsProbabilityMeasure Ξ] {Ψ : B → Z → Z} {ι : B → B} {V : B → Z → ℝ}

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ₀] in
/-- A tested path that consists of one step of a reversal-paired family is the kernel `P` of `thm:exactness`. -/
theorem tested_eq (h : Paired ρ Ξ Ψ R ι V) : tested [batchK Ξ Ψ V] h.flipρ.measurable = adjusted h := by
  have hM := isMarkov_batchK (Ξ := Ξ) h.measΨ h.measW
  refine Kernel.ext fun z => Measure.ext_of_lintegral _ fun g hg => ?_
  have m : Measurable fun y : Z × ℝ => min 1 (ENNReal.ofReal (exp (-y.2))) * g y.1 + (1 - min 1 (ENNReal.ofReal (exp (-y.2)))) * g (R z) := by fun_prop
  rw [lintegral_tested _ (fun κ hκ => by rw [List.mem_singleton.mp hκ]; exact hM) _ hg, runK, runK, Kernel.id_comp,
    lintegral_batchK h.measΨ h.measW m, adjusted, lintegral_draw _ _ _ hg]
  simp only [zero_add, acc]

/-- **Warm starts for the chain `P` of `thm:exactness`**, with noisy or exact gradients. The iteration is `Q` and then `P`, and `ε` is one minus the
acceptance rate in the stationary law. -/
theorem warm_paired (h : Paired ρ Ξ Ψ R ι V) (hQ : Q.Invariant ρ) (h₀ : μ₀ ≤ β • ρ) (n : ℕ) :
    chain Q [batchK Ξ Ψ V] h.flipρ.measurable = adjusted h ∘ₖ Q ∧
    Warm ρ μ₀ Q [batchK Ξ Ψ V] h.flipρ.measurable β (∫⁻ p, (1 - acc (fun p : Z × B => V p.2 p.1) p) ∂(ρ.prod Ξ)) n :=
  ⟨by rw [chain, tested_eq h], warm_of h.flip h.flipρ rfl (fun κ hκ => by rw [List.mem_singleton.mp hκ]; exact segment_step h) hQ h₀
    (rej_batch h.measΨ h.measW).le n⟩

end RTS.AccTeleFree
