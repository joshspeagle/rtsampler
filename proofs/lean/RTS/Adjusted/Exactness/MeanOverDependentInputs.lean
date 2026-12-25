import RTS.Adjusted.Exactness.TestedPathWithRefreshes

/-!
# One test after a list of operations with random inputs (paper on constant-speed samplers, online appendix, `prop:f-warm`(i))

A trajectory is a list of operations with one test at its end, and every operation is equal to its adjoint up to the reversal `R`. The adjoint
of the list is then the reversed list. If the list is random and the reversed list contributes the same in the mean, the chain leaves `ρ`
invariant. The archive has the case of one fixed list that reads the same in both directions (`TestedPath.invariant`).

* `back`, `stay`: the shares of the accepted and of the rejected moves in the mean of a function `g` after the move.
* `accepted`, `total`, `one_list`: the argument for one list.
* `average`: the mean over the random inputs.
* `reversed_inputs`: inputs with the same distribution in the reversed order.
-/

open MeasureTheory Measure ProbabilityTheory Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace RTS.DependentInputs

open TestedPath

/-! ### One list of operations, and the mean over the inputs -/

section Average

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ] {R : Z → Z} {g : Z → ℝ≥0∞}

/-- The share of the accepted moves, seen from their end. -/
noncomputable def back (ρ : Measure Z) (R : Z → Z) (g : Z → ℝ≥0∞) (l : List (Kernel (Z × ℝ) (Z × ℝ))) : ℝ≥0∞ :=
  ∫⁻ y, neg01 y * (run l neg01 y * g (R y.1)) ∂(ρ.prod expMeasure)

/-- The share of the rejected moves. -/
noncomputable def stay (ρ : Measure Z) (R : Z → Z) (g : Z → ℝ≥0∞) (l : List (Kernel (Z × ℝ) (Z × ℝ))) : ℝ≥0∞ :=
  ∫⁻ y, neg01 y * (run l (fun y => if y.2 < 0 then 0 else 1) y * g (R y.1)) ∂(ρ.prod expMeasure)

theorem pos01_meas : Measurable fun y : Z × ℝ => if y.2 < 0 then (0 : ℝ≥0∞) else 1 :=
  Measurable.ite (measurable_snd measurableSet_Iio) measurable_const measurable_const

/-- **The accepted moves of a list** contribute the share that belongs to the reversed list, because the adjoint of a list is the reversed
list. -/
theorem accepted (hR : ∀ z, R (R z) = z) (hRρ : MeasurePreserving R ρ ρ) {l : List (Kernel (Z × ℝ) (Z × ℝ))}
    (hl : ∀ κ ∈ l, SelfDual ρ R κ) (hg : Measurable g) :
    ∫⁻ y, neg01 y * run l (fun y => neg01 y * g y.1) y ∂(ρ.prod expMeasure) = back ρ R g l.reverse := by
  have hRm := hRρ.measurable
  have n0 := measurable_neg01 (Z := Z)
  have flipm : MeasurePreserving (flipY R) (ρ.prod expMeasure) (ρ.prod expMeasure) := hRρ.prod (MeasurePreserving.id expMeasure)
  have a1 : Measurable fun y : Z × ℝ => neg01 y * g y.1 := n0.mul (hg.comp measurable_fst)
  have a3 : Measurable fun y : Z × ℝ => neg01 y * (run l.reverse neg01 y * g (R y.1)) :=
    n0.mul ((measurable_run l.reverse n0).mul (hg.comp (hRm.comp measurable_fst)))
  rw [run_dual hR hRm l hl n0 a1, back, ← flipm.lintegral_comp a3]
  refine lintegral_congr fun y => ?_
  have e : (fun y : Z × ℝ => neg01 (flipY R y)) = (neg01 : Z × ℝ → ℝ≥0∞) := rfl
  have e' : neg01 (flipY R y) = neg01 y := rfl
  have e'' : R (flipY R y).1 = y.1 := hR _
  rw [e, e', e'']; ring

/-- The two shares add up to the mean of `g`. -/
theorem total (hRρ : MeasurePreserving R ρ ρ) {l : List (Kernel (Z × ℝ) (Z × ℝ))} (hM : ∀ κ ∈ l, IsMarkovKernel κ) (hg : Measurable g) :
    back ρ R g l + stay ρ R g l = ∫⁻ z, g z ∂ρ := by
  have hRm := hRρ.measurable
  have n0 := measurable_neg01 (Z := Z)
  have a3 : Measurable fun y : Z × ℝ => neg01 y * (run l neg01 y * g (R y.1)) :=
    n0.mul ((measurable_run l n0).mul (hg.comp (hRm.comp measurable_fst)))
  have hsum : ∀ y : Z × ℝ, run l neg01 y + run l (fun y => if y.2 < 0 then 0 else 1) y = 1 := fun y => by
    have := congrFun (run_add l (G' := fun y => if y.2 < 0 then 0 else 1) n0) y
    rw [← this]
    have e : (fun y : Z × ℝ => neg01 y + if y.2 < 0 then (0 : ℝ≥0∞) else 1) = fun _ => 1 := by
      funext y; by_cases h : y.2 < 0 <;> simp [neg01, h]
    rw [e, run_one l hM]
  rw [back, stay, ← lintegral_add_left a3]
  have : ∀ y : Z × ℝ, neg01 y * (run l neg01 y * g (R y.1)) + neg01 y * (run l (fun y => if y.2 < 0 then 0 else 1) y * g (R y.1)) =
      g (R y.1) * (if y.2 < 0 then 1 else 0) := fun y => by
    rw [← mul_add, ← add_mul, hsum, one_mul, mul_comm]; rfl
  simp only [this]
  have b2 : Measurable fun w : ℝ => if w < 0 then (1 : ℝ≥0∞) else 0 := Measurable.ite measurableSet_Iio measurable_const measurable_const
  rw [lintegral_prod_mul (f := fun z => g (R z)) (g := fun w : ℝ => if w < 0 then (1 : ℝ≥0∞) else 0) (hg.comp hRm).aemeasurable
    b2.aemeasurable, lintegral_neg_exp, mul_one]
  exact hRρ.lintegral_comp hg

/-- **The mean of `g` after one tested list of operations**: the accepted and the rejected moves. -/
theorem one_list (hR : ∀ z, R (R z) = z) (hRρ : MeasurePreserving R ρ ρ) {l : List (Kernel (Z × ℝ) (Z × ℝ))}
    (hl : ∀ κ ∈ l, Segment ρ R κ) (hg : Measurable g) :
    ∫⁻ z, ∫⁻ z', g z' ∂tested l hRρ.measurable z ∂ρ = back ρ R g l.reverse + stay ρ R g l := by
  have hM : ∀ κ ∈ l, IsMarkovKernel κ := fun κ h => (hl κ h).markov
  have := markov_runK l hM
  have n0 := measurable_neg01 (Z := Z)
  have m1 : Measurable fun y : Z × ℝ => neg01 y * g y.1 := n0.mul (hg.comp measurable_fst)
  have m2 := pos01_meas (Z := Z)
  have ma : Measurable fun y : Z × ℝ => neg01 y * run l (fun y => neg01 y * g y.1) y := n0.mul (measurable_run l m1)
  have mt : Measurable fun y : Z × ℝ => neg01 y * (run l (fun y => neg01 y * g y.1) y +
      run l (fun y => if y.2 < 0 then 0 else 1) y * g (R y.1)) :=
    n0.mul ((measurable_run l m1).add ((measurable_run l m2).mul (hg.comp (hRρ.measurable.comp measurable_fst))))
  have split : back ρ R g l.reverse + stay ρ R g l = ∫⁻ y, neg01 y * (run l (fun y => neg01 y * g y.1) y +
      run l (fun y => if y.2 < 0 then 0 else 1) y * g (R y.1)) ∂(ρ.prod expMeasure) := by
    rw [← accepted hR hRρ (fun κ h => (hl κ h).dual) hg, stay, ← lintegral_add_left ma]
    exact lintegral_congr fun y => (mul_add _ _ _).symm
  rw [split, lintegral_prod _ mt.aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [lintegral_tested l hM hRρ.measurable hg]
  have s1 : ∀ w, run l (fun y => neg01 y * g y.1) (z, w) = ∫⁻ y, neg (w + y.2) * g y.1 ∂runK l (z, 0) := fun w => by
    rw [run_shift l hl m1, run_eq l (measurable_shift w m1)]; rfl
  have s2 : ∀ w, run l (fun y => if y.2 < 0 then (0 : ℝ≥0∞) else 1) (z, w) = ∫⁻ y, (if w + y.2 < 0 then 0 else 1) ∂runK l (z, 0) :=
    fun w => by rw [run_shift l hl m2, run_eq l (measurable_shift w m2)]
  have q1 : Measurable fun p : ℝ × (Z × ℝ) => neg (p.1 + p.2.2) * g p.2.1 := (TestedPath.measurable_neg.comp (by fun_prop)).mul (hg.comp (by fun_prop))
  have q2 : Measurable fun p : ℝ × (Z × ℝ) => if p.1 + p.2.2 < 0 then (0 : ℝ≥0∞) else 1 :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const
  have e : ∀ w, neg01 (z, w) * (run l (fun y => neg01 y * g y.1) (z, w) +
      run l (fun y => if y.2 < 0 then (0 : ℝ≥0∞) else 1) (z, w) * g (R z)) =
      ∫⁻ y, neg w * (neg (w + y.2) * g y.1 + (if w + y.2 < 0 then 0 else 1) * g (R z)) ∂runK l (z, 0) := fun w => by
    have a1 : Measurable fun y : Z × ℝ => neg (w + y.2) * g y.1 := q1.comp measurable_prodMk_left
    have a2 : Measurable fun y : Z × ℝ => if w + y.2 < 0 then (0 : ℝ≥0∞) else 1 := q2.comp (measurable_prodMk_left (x := w))
    have a3 : Measurable fun y : Z × ℝ => neg (w + y.2) * g y.1 + (if w + y.2 < 0 then 0 else 1) * g (R z) := a1.add (a2.mul_const _)
    rw [s1, s2, ← lintegral_mul_const _ a2, ← lintegral_add_left a1, lintegral_const_mul _ a3]; rfl
  simp only [e]
  have mj : Measurable fun p : ℝ × (Z × ℝ) => neg p.1 * (neg (p.1 + p.2.2) * g p.2.1 + (if p.1 + p.2.2 < 0 then 0 else 1) * g (R z)) :=
    (TestedPath.measurable_neg.comp measurable_fst).mul (q1.add (q2.mul_const _))
  rw [lintegral_lintegral_swap mj.aemeasurable]
  refine lintegral_congr fun y => ?_
  have b1 : Measurable fun w => neg w * neg (w + y.2) := TestedPath.measurable_neg.mul (TestedPath.measurable_neg.comp (measurable_id.add_const _))
  have b2 : Measurable fun w => neg w * (if w + y.2 < 0 then (0 : ℝ≥0∞) else 1) := TestedPath.measurable_neg.mul (q2.comp (measurable_prodMk_right (y := y)))
  have c : ∀ w, neg w * (neg (w + y.2) * g y.1 + (if w + y.2 < 0 then 0 else 1) * g (R z)) =
      neg w * neg (w + y.2) * g y.1 + neg w * (if w + y.2 < 0 then 0 else 1) * g (R z) := fun w => by ring
  simp only [c]
  rw [lintegral_add_left (b1.mul_const _), lintegral_mul_const _ b1, lintegral_mul_const _ b2, tail, tail_compl]

variable {A : Type*} [MeasurableSpace A] {Ξ : Measure A} [IsProbabilityMeasure Ξ] {l : A → List (Kernel (Z × ℝ) (Z × ℝ))}

theorem share_meas {G : Z × ℝ → ℝ≥0∞} (ml : Measurable fun p : A × (Z × ℝ) => run (l p.1) G p.2) (hRm : Measurable R) (hg : Measurable g) :
    Measurable fun a => ∫⁻ y, neg01 y * (run (l a) G y * g (R y.1)) ∂(ρ.prod expMeasure) := by
  have : Measurable fun p : A × (Z × ℝ) => neg01 p.2 * (run (l p.1) G p.2 * g (R p.2.1)) :=
    (measurable_neg01.comp measurable_snd).mul (ml.mul (hg.comp (hRm.comp (measurable_fst.comp measurable_snd))))
  exact this.lintegral_prod_right'

/-- **The mean over the inputs.** The list `l a` depends on the inputs `a`. If the accepted shares of the lists and of the reversed lists have
the same mean, the tested chain with random inputs leaves `ρ` invariant. -/
theorem average (hR : ∀ z, R (R z) = z) (hRρ : MeasurePreserving R ρ ρ) (hl : ∀ a, ∀ κ ∈ l a, Segment ρ R κ)
    (ml : ∀ G : Z × ℝ → ℝ≥0∞, Measurable G → Measurable fun p : A × (Z × ℝ) => run (l p.1) G p.2) (hg : Measurable g)
    (rev : ∫⁻ a, back ρ R g (l a).reverse ∂Ξ = ∫⁻ a, back ρ R g (l a) ∂Ξ) :
    ∫⁻ a, ∫⁻ z, ∫⁻ z', g z' ∂tested (l a) hRρ.measurable z ∂ρ ∂Ξ = ∫⁻ z, g z ∂ρ := by
  have ms : Measurable fun a => stay ρ R g (l a) := share_meas (ml _ pos01_meas) hRρ.measurable hg
  simp only [fun a => one_list hR hRρ (hl a) hg]
  rw [lintegral_add_right _ ms, rev, ← lintegral_add_right _ ms]
  simp only [fun a => total hRρ (fun κ h => (hl a κ h).markov) hg, lintegral_const, measure_univ, mul_one]

end Average

/-! ### Inputs in the reversed order -/

section Inputs

variable {B : Type*}

/-- The inputs of the first `K` steps in the reversed order. -/
def turned (K : ℕ) (b : ℕ → B) (k : ℕ) : B := if k < K then b (K - 1 - k) else b k

/-- A sequence of inputs with the given first `K` entries. -/
def extended (K : ℕ) (c : B) (a : Fin K → B) (k : ℕ) : B := if h : k < K then a ⟨k, h⟩ else c

theorem extended_first {K : ℕ} (c : B) (a : Fin K → B) {k : ℕ} (h : k < K) : extended K c a k = a ⟨k, h⟩ := by
  simp only [extended, h, dite_true]

theorem extended_meas [MeasurableSpace B] (K : ℕ) (c : B) : Measurable (extended K c) := by
  refine measurable_pi_iff.mpr fun k => ?_
  by_cases h : k < K
  · have e : (fun a : Fin K → B => extended K c a k) = fun a => a ⟨k, h⟩ := funext fun a => extended_first c a h
    rw [e]; exact measurable_pi_apply _
  · have e : (fun a : Fin K → B => extended K c a k) = fun _ => c := funext fun a => by simp only [extended, h, dite_false]
    rw [e]; exact measurable_const

theorem turned_first {K : ℕ} (b : ℕ → B) {k : ℕ} (h : k < K) : turned K b k = b (Fin.rev (⟨k, h⟩ : Fin K)) := by
  have e : K - 1 - k = K - (k + 1) := by omega
  simp only [turned, h, ite_true, e]; rfl

/-- If the first `K` inputs have the same distribution in the reversed order, the mean of a function of these inputs does not change when the
order is reversed. -/
theorem reversed_inputs [MeasurableSpace B] {K : ℕ} {Ξ : Measure (ℕ → B)} [IsProbabilityMeasure Ξ]
    (hΞ : Ξ.map (fun b (k : Fin K) => b (Fin.rev k)) = Ξ.map fun b (k : Fin K) => b k) {Φ : (ℕ → B) → ℝ≥0∞} (mΦ : Measurable Φ)
    (dep : ∀ b b' : ℕ → B, (∀ k < K, b k = b' k) → Φ b = Φ b') : ∫⁻ b, Φ (turned K b) ∂Ξ = ∫⁻ b, Φ b ∂Ξ := by
  obtain ⟨c⟩ : Nonempty (ℕ → B) := nonempty_of_isProbabilityMeasure Ξ
  have m : Measurable fun a : Fin K → B => Φ (extended K (c 0) a) := mΦ.comp (extended_meas K (c 0))
  have m1 : Measurable fun (b : ℕ → B) (k : Fin K) => b (Fin.rev k) := measurable_pi_iff.mpr fun k => measurable_pi_apply _
  have m2 : Measurable fun (b : ℕ → B) (k : Fin K) => b k := measurable_pi_iff.mpr fun k => measurable_pi_apply _
  have e1 : ∀ b, Φ b = Φ (extended K (c 0) fun k : Fin K => b k) := fun b => dep _ _ fun k hk =>
    (extended_first (c 0) (fun k : Fin K => b k) hk).symm
  have e2 : ∀ b, Φ (turned K b) = Φ (extended K (c 0) fun k : Fin K => b (Fin.rev k)) := fun b => dep _ _ fun k hk =>
    (turned_first b hk).trans (extended_first (c 0) (fun k : Fin K => b (Fin.rev k)) hk).symm
  have a1 := lintegral_map (μ := Ξ) m m1
  have a2 := lintegral_map (μ := Ξ) m m2
  rw [hΞ] at a1
  exact (lintegral_congr e2).trans (a1.symm.trans (a2.trans (lintegral_congr fun b => (e1 b).symm)))

end Inputs

end RTS.DependentInputs
