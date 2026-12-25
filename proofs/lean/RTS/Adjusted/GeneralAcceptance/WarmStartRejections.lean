import RTS.Adjusted.GeneralAcceptance.RejectionOverSegments

/-!
# Rejections of a chain from a start with a bounded density
(paper: `prop:rejections`(ii))

One iteration of the chain applies a kernel `Q` that preserves `ρ`, such as a refresh of the direction or the identity, and then runs a path of steps
and refreshes with one test at its end: it accepts the end with probability `min {1, e^{-W}}` and flips the state at the start of the path otherwise.
With a path of one step and `Q` the identity this is the chain of `thm:exactness` (`AccTeleFree.tested_eq`).

`counted` is the chain with the number of rejections as a second component, and `fst_law` says that its first component is the chain. Suppose that the
start has a density of at most `β` with respect to `ρ`. The law at every iteration then has this property as well (`law_le`), because the iteration
preserves `ρ`. So the mean rejection probability at every iteration is at most `β` times the rejection rate in the stationary law (`mean_reject`), and
the number of rejections in `n` iterations has a mean of at most `n β` times this rate (`mean_count`). The same number bounds the probability that
there is any rejection (`some_rejection`).
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped ENNReal

namespace RTS.AccTeleWarm

open TestedPath AccTelePath ExactChain

variable {Z : Type*} [MeasurableSpace Z] {ρ μ₀ : Measure Z} {R : Z → Z} {β : ℝ≥0∞}

/-! ### A bound for the density is kept -/

theorem law_zero (κ : Kernel Z Z) (μ : Measure Z) : (κ ^ (0 : ℕ)) ∘ₘ μ = μ := by rw [pow_zero]; exact Measure.id_comp

theorem law_succ (κ : Kernel Z Z) (μ : Measure Z) (n : ℕ) : (κ ^ (n + 1)) ∘ₘ μ = κ ∘ₘ ((κ ^ n) ∘ₘ μ) := by
  rw [pow_succ']; exact Measure.comp_assoc.symm

theorem bind_le {κ : Kernel Z Z} (hκ : κ.Invariant ρ) {μ : Measure Z} (h : μ ≤ β • ρ) : κ ∘ₘ μ ≤ β • ρ := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.bind_apply hA κ.aemeasurable]
  calc ∫⁻ z, κ z A ∂μ ≤ ∫⁻ z, κ z A ∂(β • ρ) := lintegral_mono' h le_rfl
    _ = β * (κ ∘ₘ ρ) A := by rw [lintegral_smul_measure, Measure.bind_apply hA κ.aemeasurable, smul_eq_mul]
    _ = (β • ρ) A := by rw [hκ.def]; rfl

/-- **A chain with the invariant law `ρ` keeps a bound for the density**: if the law at the start is at most `β ρ`, then so is the law at every
iteration. -/
theorem law_le {κ : Kernel Z Z} (hκ : κ.Invariant ρ) (h : μ₀ ≤ β • ρ) (n : ℕ) : (κ ^ n) ∘ₘ μ₀ ≤ β • ρ := by
  induction n with
  | zero => rwa [law_zero]
  | succ n ih => rw [law_succ]; exact bind_le hκ ih

/-! ### The chain with a counter -/

/-- The probability that a path from `z` is rejected. -/
noncomputable def reject (l : List (Kernel (Z × ℝ) (Z × ℝ))) (z : Z) : ℝ≥0∞ := ∫⁻ y, (1 - min 1 (ENNReal.ofReal (exp (-y.2)))) ∂runK l (z, 0)

theorem rej_eq_reject (l : List (Kernel (Z × ℝ) (Z × ℝ))) : rej ρ l = ∫⁻ z, reject l z ∂ρ := rfl

theorem measurable_reject (l : List (Kernel (Z × ℝ) (Z × ℝ))) : Measurable (reject l) :=
  (measurable_test (Z := Z)).lintegral_kernel.comp (measurable_id.prodMk measurable_const)

variable (Q : Kernel Z Z) (l : List (Kernel (Z × ℝ) (Z × ℝ))) (hR : Measurable R)

/-- **The chain with the number of rejections.** From `(z, m)` the state first moves by `Q` to `z'`. A path from `z'` leads to `y` with the sum `W` of
the energy errors. The new pair is `(y, m)` with probability `min {1, e^{-W}}` and `(R z', m + 1)` otherwise. -/
noncomputable def counted : Kernel (Z × ℕ) (Z × ℕ) :=
  (pick (fun p : (Z × ℕ) × (Z × ℝ) => min 1 (ENNReal.ofReal (exp (-p.2.2)))) (fun p => (p.2.1, p.1.2)) (fun p => (R p.1.1, p.1.2 + 1))
    (by fun_prop) (by fun_prop) (by fun_prop) ∘ₖ (Kernel.id ×ₖ (runK l).comap (fun y => (y.1, 0)) (by fun_prop))) ∘ₖ (Q ∥ₖ Kernel.id)

/-- The chain without the counter: `Q`, then the tested path. -/
noncomputable def chain : Kernel Z Z := tested l hR ∘ₖ Q

variable {Q l} [IsMarkovKernel Q] (hl : ∀ κ ∈ l, IsMarkovKernel κ)
include hl

theorem lintegral_counted {G : Z × ℕ → ℝ≥0∞} (hG : Measurable G) (y : Z × ℕ) :
    ∫⁻ y', G y' ∂counted Q l hR y = ∫⁻ z, ∫⁻ p, (min 1 (ENNReal.ofReal (exp (-p.2))) * G (p.1, y.2) +
      (1 - min 1 (ENNReal.ofReal (exp (-p.2)))) * G (R z, y.2 + 1)) ∂runK l (z, 0) ∂Q y.1 := by
  have := markov_runK l hl
  have m : Measurable fun p : (Z × ℕ) × (Z × ℝ) => min 1 (ENNReal.ofReal (exp (-p.2.2))) * G (p.2.1, p.1.2) +
      (1 - min 1 (ENNReal.ofReal (exp (-p.2.2)))) * G (R p.1.1, p.1.2 + 1) := by
    have h1 : Measurable fun p : (Z × ℕ) × (Z × ℝ) => min 1 (ENNReal.ofReal (exp (-p.2.2))) := by fun_prop
    exact (h1.mul (hG.comp (by fun_prop))).add ((measurable_const.sub h1).mul (hG.comp (by fun_prop)))
  have inner : ∀ x : Z × ℕ, ∫⁻ y', G y' ∂(pick (fun p : (Z × ℕ) × (Z × ℝ) => min 1 (ENNReal.ofReal (exp (-p.2.2)))) (fun p => (p.2.1, p.1.2))
      (fun p => (R p.1.1, p.1.2 + 1)) (by fun_prop) (by fun_prop) (by fun_prop) ∘ₖ
        (Kernel.id ×ₖ (runK l).comap (fun y => (y.1, 0)) (by fun_prop))) x =
      ∫⁻ p, (min 1 (ENNReal.ofReal (exp (-p.2))) * G (p.1, x.2) + (1 - min 1 (ENNReal.ofReal (exp (-p.2)))) * G (R x.1, x.2 + 1)) ∂runK l (x.1, 0) := by
    intro x
    rw [Kernel.lintegral_comp _ _ _ hG]
    simp only [lintegral_pick _ _ _ hG]
    rw [Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply, lintegral_prod _ m.aemeasurable]
    exact lintegral_dirac' _ m.lintegral_prod_right'
  rw [counted, Kernel.lintegral_comp _ _ _ hG]
  simp only [inner]
  have mi : Measurable fun x : Z × ℕ => ∫⁻ p, (min 1 (ENNReal.ofReal (exp (-p.2))) * G (p.1, x.2) +
      (1 - min 1 (ENNReal.ofReal (exp (-p.2)))) * G (R x.1, x.2 + 1)) ∂runK l (x.1, 0) := by
    simp only [← inner]
    exact hG.lintegral_kernel
  rw [Kernel.lintegral_parallelComp_symm _ mi, Kernel.id_apply, lintegral_dirac' _ mi.lintegral_prod_left']

/-- Without the counter this is the chain. -/
theorem lintegral_fst {g : Z → ℝ≥0∞} (hg : Measurable g) (y : Z × ℕ) : ∫⁻ y', g y'.1 ∂counted Q l hR y = ∫⁻ z, g z ∂chain Q l hR y.1 := by
  rw [lintegral_counted hR hl (G := fun y => g y.1) (hg.comp measurable_fst), chain, Kernel.lintegral_comp _ _ _ hg]
  exact lintegral_congr fun z => (lintegral_tested l hl hR hg z).symm

/-- The counter grows by the rejection probability in the mean. -/
theorem lintegral_snd (y : Z × ℕ) : ∫⁻ y', (y'.2 : ℝ≥0∞) ∂counted Q l hR y = y.2 + ∫⁻ z, reject l z ∂Q y.1 := by
  have := markov_runK l hl
  have mc : Measurable fun y : Z × ℕ => (y.2 : ℝ≥0∞) := by fun_prop
  rw [lintegral_counted hR hl mc]
  have e : ∀ z, ∫⁻ p, (min 1 (ENNReal.ofReal (exp (-p.2))) * (y.2 : ℝ≥0∞) + (1 - min 1 (ENNReal.ofReal (exp (-p.2)))) * ((y.2 + 1 : ℕ) : ℝ≥0∞))
      ∂runK l (z, 0) = y.2 + reject l z := fun z => by
    have q : ∀ p : Z × ℝ, min 1 (ENNReal.ofReal (exp (-p.2))) * (y.2 : ℝ≥0∞) + (1 - min 1 (ENNReal.ofReal (exp (-p.2)))) * ((y.2 + 1 : ℕ) : ℝ≥0∞) =
        y.2 + (1 - min 1 (ENNReal.ofReal (exp (-p.2)))) := fun p => by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc, ← add_mul, add_tsub_cancel_of_le (min_le_left _ _), one_mul]
    simp only [q]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, reject]
  simp only [e]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

variable [IsProbabilityMeasure ρ] [IsFiniteMeasure μ₀]

omit [IsProbabilityMeasure ρ] in
/-- **The first component of the chain with a counter is the chain.** -/
theorem fst_law (n : ℕ) {g : Z → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y.1 ∂((counted Q l hR ^ n) ∘ₘ (μ₀.prod (dirac 0))) = ∫⁻ z, g z ∂((chain Q l hR ^ n) ∘ₘ μ₀) := by
  have m1 : ∀ {g : Z → ℝ≥0∞}, Measurable g → Measurable fun y : Z × ℕ => g y.1 := fun h => h.comp measurable_fst
  induction n generalizing g with
  | zero =>
    rw [law_zero, law_zero, lintegral_prod _ (m1 hg).aemeasurable]
    simp
  | succ n ih =>
    rw [law_succ, law_succ, Measure.lintegral_bind (Kernel.aemeasurable _) (m1 hg).aemeasurable,
      Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
    simp only [lintegral_fst hR hl hg]
    exact ih hg.lintegral_kernel

variable (hQ : Q.Invariant ρ) (hP : (tested l hR).Invariant ρ) (h₀ : μ₀ ≤ β • ρ)
include hQ hP h₀

omit hl [IsMarkovKernel Q] [IsProbabilityMeasure ρ] [IsFiniteMeasure μ₀] in
/-- **The mean rejection probability at every iteration** is at most `β` times the rejection rate in the stationary law. The state before the path has the
law of the chain after `n` iterations, moved by `Q`. -/
theorem mean_reject (n : ℕ) : ∫⁻ z, reject l z ∂(Q ∘ₘ ((chain Q l hR ^ n) ∘ₘ μ₀)) ≤ β * rej ρ l := by
  have h := bind_le hQ (law_le (hP.comp hQ) h₀ n)
  refine (lintegral_mono' h le_rfl).trans (le_of_eq ?_)
  rw [lintegral_smul_measure, smul_eq_mul]; rfl

omit [IsProbabilityMeasure ρ] in
/-- **The number of rejections in `n` iterations** has a mean of at most `n β` times the rejection rate in the stationary law. -/
theorem mean_count (n : ℕ) : ∫⁻ y, (y.2 : ℝ≥0∞) ∂((counted Q l hR ^ n) ∘ₘ (μ₀.prod (dirac 0))) ≤ n * (β * rej ρ l) := by
  have mc : Measurable fun y : Z × ℕ => (y.2 : ℝ≥0∞) := by fun_prop
  induction n with
  | zero =>
    rw [law_zero, lintegral_prod _ mc.aemeasurable]
    simp
  | succ n ih =>
    rw [law_succ, Measure.lintegral_bind (Kernel.aemeasurable _) mc.aemeasurable]
    simp only [lintegral_snd hR hl]
    have mr := measurable_reject l
    rw [lintegral_add_left mc, fst_law hR hl n (g := fun z => ∫⁻ z', reject l z' ∂Q z) mr.lintegral_kernel,
      ← Measure.lintegral_bind (Kernel.aemeasurable _) mr.aemeasurable]
    push_cast; rw [add_mul, one_mul]
    exact add_le_add ih (mean_reject hR hQ hP h₀ n)

omit [IsProbabilityMeasure ρ] in
/-- **The probability of any rejection in `n` iterations** is at most `n β` times the rejection rate in the stationary law. -/
theorem some_rejection (n : ℕ) : ((counted Q l hR ^ n) ∘ₘ (μ₀.prod (dirac 0))) {y | y.2 ≠ 0} ≤ n * (β * rej ρ l) := by
  have mc : Measurable fun y : Z × ℕ => (y.2 : ℝ≥0∞) := by fun_prop
  refine le_trans ?_ (mean_count hR hl hQ hP h₀ n)
  have h := mul_meas_ge_le_lintegral (μ := (counted Q l hR ^ n) ∘ₘ (μ₀.prod (dirac 0))) mc 1
  rw [one_mul] at h
  refine (measure_mono fun y hy => ?_).trans h
  simp only [Set.mem_setOf_eq] at hy ⊢
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hy

end RTS.AccTeleWarm
