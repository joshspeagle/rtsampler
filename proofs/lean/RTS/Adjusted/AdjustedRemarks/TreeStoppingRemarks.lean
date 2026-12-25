import RTS.Adjusted.Exactness.DoublingAlgorithm
import RTS.Dynamics.GaussianEnergy.EnergyErrorLimit

/-!
# Stopping rules and selection probabilities (paper: running text of section 4 after `prop:tree-exactness`)

* `ratio_rule`: the tree that stops at a bound on the largest weight ratio within a block preserves the target.
* `root_rule_fails`: the safeguard that compares the energy error with the starting point depends on the root, and the selection
  no longer preserves the weights.
* `inner_blocks`: a rule that reads the flag of the new half and leaves out the blocks inside it does not preserve the weights.
* `select_le`, `mean_select_le`: the probability of a move to a state with relative work `W` is at most `min {1, e^{-W}}`, whose
  mean over `W ∼ N(t²/2, t²)` is at most `e^{-t²/8}`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal

namespace RTS.TextAdjTree

open TreeAlgorithm

/-! ### A bound on the weight ratio is a function of the path -/

open Classical in
/-- Every block passes if the ratio of any two weights in it is at most `C`. -/
noncomputable def ratioF : (n : ℕ) → ℝ → (Leaf n → ℝ) → Flags n
  | 0, C, μ => decide (∀ i j, μ i ≤ C * μ j)
  | n + 1, C, μ => (decide (∀ i j, μ i ≤ C * μ j), ratioF n C (fun k => μ (Sum.inl k)), ratioF n C fun k => μ (Sum.inr k))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem measFlags_ratio : (n : ℕ) → (C : ℝ) → {μ : Leaf n → Ω → ℝ} → (∀ i, Measurable (μ i)) →
    MeasFlags n fun b => ratioF n C fun k => μ k b
  | 0, C, μ, h => by
    have : MeasurableSet {b | ∀ i j, μ i b ≤ C * μ j b} := by
      simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_le (h i) ((h j).const_mul C)
    exact measurable_to_bool (by convert this using 1; ext b; simp [ratioF, Flags.top])
  | n + 1, C, μ, h => by
    refine ⟨?_, measFlags_ratio n C fun i => h _, measFlags_ratio n C fun i => h _⟩
    have : MeasurableSet {b | ∀ i j, μ i b ≤ C * μ j b} := by
      simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_le (h i) ((h j).const_mul C)
    exact measurable_to_bool (by convert this using 1; ext b; simp [ratioF, Flags.top])

/-- The tree whose blocks pass when their largest weight ratio is at most `C` preserves the target. -/
theorem ratio_rule {n : ℕ} {T : Leaf n → Ω ≃ᵐ Ω} {μ : Leaf n → Ω → ℝ} (h : Orbit P T μ) (C : ℝ) {g : Ω → ℝ≥0∞}
    (hg : Measurable g) :
    ((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ v : Fin n → Bool, ∫⁻ z, ∑ s : Bool × Leaf n,
      doubling n (fun k => μ k ((T (rootOf n v)).symm z)) (fun k => h.pos k _)
        (ratioF n C fun k => μ k ((T (rootOf n v)).symm z)) (rootOf n v) s *
        g (T s.2 ((T (rootOf n v)).symm z)) ∂P = ∫⁻ z, g z ∂P :=
  doubling_invariant (p := fun b => ratioF n C fun k => μ k b) h (measFlags_ratio n C h.meas) hg

/-! ### The energy error relative to the starting point -/

open Classical in
/-- The usual safeguard seen from the root `i` of a tree with two leaves: a leaf `j` passes if `W j - W i ≤ Δ`. -/
noncomputable def rootF (Δ : ℝ) (W : Leaf 1 → ℝ) (i : Leaf 1) : Flags 1 :=
  (true, (decide (W (Sum.inl ()) - W i ≤ Δ) : Bool), (decide (W (Sum.inr ()) - W i ≤ Δ) : Bool))

theorem sum_leaf0 (f : Leaf 0 → ℝ) : ∑ i : Leaf 0, f i = f () := by
  haveI : Unique (Leaf 0) := inferInstanceAs (Unique Unit)
  exact Fintype.sum_unique f

/-- For every threshold `Δ > 0` there are works for which this rule depends on the root, and the selection does not preserve
the weights `e^{-W}`. -/
theorem root_rule_fails {Δ : ℝ} (hΔ : 0 < Δ) : ∃ W : Leaf 1 → ℝ,
    rootF Δ W (Sum.inl ()) ≠ rootF Δ W (Sum.inr ()) ∧
    ¬ ∀ j, ∑ i, exp (-W i) * treeK 1 (fun k => exp (-W k)) (rootF Δ W i) i j = exp (-W j) := by
  have h1 : ¬ 2 * Δ ≤ Δ := by linarith
  have h2 : -(2 * Δ) ≤ Δ := by linarith
  refine ⟨fun i => match i with | Sum.inl _ => 0 | Sum.inr _ => 2 * Δ, ?_, fun h => ?_⟩
  · simp only [rootF, h1, h2, sub_zero, sub_self, zero_sub, hΔ.le, decide_true, decide_false]
    intro h
    exact Bool.noConfusion (congrArg (fun f : Bool × Bool × Bool => f.2.2) h)
  · have := h (Sum.inl ())
    rw [sum_leaf_succ] at this
    have e : 1 ≤ rexp (2 * Δ) := one_le_exp (by linarith)
    simp only [sum_leaf0, treeK, rootF, Flags.top] at this
    simp [h1, h2, hΔ.le, ← exp_neg, e] at this

/-! ### The blocks inside the new half -/

/-- Whether growth from the root `i` goes on when only the flag of each new half is read and the blocks inside it are left out.
-/
def alT : (n : ℕ) → Flags n → Leaf n → Bool
  | 0, _, _ => true
  | n + 1, p, Sum.inl i => alT n p.2.1 i && (p.2.1.top && p.2.2.top)
  | n + 1, p, Sum.inr i => alT n p.2.2 i && (p.2.1.top && p.2.2.top)

/-- The transition probabilities of that algorithm: the recursion of `doubling` with the flag of a half in place of the test
that the half and every block inside it pass. -/
noncomputable def topK : (n : ℕ) → (Leaf n → ℝ) → Flags n → Leaf n → Leaf n → ℝ
  | 0, _, _ => fun _ _ => 1
  | n + 1, μ, p => fun i j =>
    let a : Leaf n → ℝ := fun k => μ (Sum.inl k)
    let b : Leaf n → ℝ := fun k => μ (Sum.inr k)
    match i, j with
    | Sum.inl i, Sum.inl j => (if alT (n + 1) p (Sum.inl i) then 1 - min 1 ((∑ k, b k) / ∑ k, a k) else 1) * topK n a p.2.1 i j
    | Sum.inl i, Sum.inr j => if alT (n + 1) p (Sum.inl i) then min 1 ((∑ k, b k) / ∑ k, a k) * (b j / ∑ k, b k) else 0
    | Sum.inr i, Sum.inl j => if alT (n + 1) p (Sum.inr i) then min 1 ((∑ k, a k) / ∑ k, b k) * (a j / ∑ k, a k) else 0
    | Sum.inr i, Sum.inr j => (if alT (n + 1) p (Sum.inr i) then 1 - min 1 ((∑ k, a k) / ∑ k, b k) else 1) * topK n b p.2.2 i j

/-- Four states with equal weights, of which only the third one fails its own test. -/
def oneBad : Flags 2 := (true, (true, true, true), (true, false, true))

/-- Reading only the flag of the new half does not preserve the weights: the third state receives twice its weight. With the
blocks inside the new half checked as well (`isOpen`), the weights are preserved. -/
theorem inner_blocks :
    ∑ i, topK 2 (fun _ => 1) oneBad i (Sum.inr (Sum.inl ())) = 2 ∧
    ∀ j, ∑ i, treeK 2 (fun _ => 1) (openF 2 oneBad) i j = 1 := by
  constructor
  · simp [sum_leaf_succ, sum_leaf0, topK, alT, oneBad, Flags.top, card_leaf]
    norm_num
  · intro j
    have := treeK_reversible 2 (fun _ => (1 : ℝ)) (fun _ => one_pos) (openF 2 oneBad)
    simp only [one_mul] at this
    simp_rw [this _ j]
    exact treeK_sum 2 _ (fun _ => one_pos) _ j

/-! ### Selection probabilities -/

/-- A selection with detailed balance moves from `i` to `j` with probability at most `min {1, μ_j / μ_i}`. -/
theorem select_le {ι : Type*} [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 < μ i) {A : ι → ι → ℝ} (A0 : ∀ i j, 0 ≤ A i j)
    (A1 : ∀ i, ∑ j, A i j = 1) (hr : ∀ i j, μ i * A i j = μ j * A j i) (i j : ι) : A i j ≤ min 1 (μ j / μ i) := by
  have le1 : ∀ i j, A i j ≤ 1 := fun i j => by
    rw [← A1 i]; exact single_le_sum (fun k _ => A0 i k) (mem_univ j)
  refine le_min (le1 i j) ?_
  rw [le_div_iff₀ (hμ i), mul_comm, hr]
  exact mul_le_of_le_one_right (hμ j).le (le1 j i)

/-- The tree and the window select a state with relative work `W` with probability at most `min {1, e^{-W}}`. -/
theorem tree_window_le :
    (∀ (n : ℕ) (W : Leaf n → ℝ) (f : Flags n) (i j : Leaf n),
      treeK n (fun k => exp (-W k)) f i j ≤ min 1 (exp (-(W j - W i)))) ∧
    ∀ {ι : Type*} [Fintype ι] (W : ι → ℝ) (i j : ι),
      exp (-W j) / ∑ r, exp (-W r) ≤ min 1 (exp (-(W j - W i))) := by
  have e : ∀ a b : ℝ, exp (-b) / exp (-a) = exp (-(b - a)) := fun a b => by rw [← exp_sub]; congr 1; ring
  constructor
  · intro n W f i j
    have h : ∀ k : Leaf n, 0 < exp (-W k) := fun k => exp_pos _
    have := select_le h (treeK_nonneg n _ h f) (treeK_sum n _ h f) (treeK_reversible n _ h f) i j
    rwa [e] at this
  · intro ι _ W i j
    have h : ∀ k, 0 < exp (-W k) := fun k => exp_pos _
    haveI : Nonempty ι := ⟨i⟩
    have s : 0 < ∑ r, exp (-W r) := sum_pos (fun k _ => h k) univ_nonempty
    have := select_le h (A := fun _ j => exp (-W j) / ∑ r, exp (-W r)) (fun _ j => (div_pos (h j) s).le)
      (fun _ => by rw [← sum_div, div_self s.ne']) (fun i j => by ring) i j
    rwa [e] at this

/-- Over a normal work `W ∼ N(t²/2, t²)`, the mean of `min {1, e^{-W}}` is `2 Φ(-t/2)` and at most `e^{-t²/8}`. The
probability of a move therefore decays exponentially in the variance `t²` accumulated since the starting point. -/
theorem mean_select_le (t : NNReal) :
    ∫⁻ w, ENNReal.ofReal (min 1 (exp (-w))) ∂gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2) = 2 *
        gaussianReal 0 1 (Set.Iic (-(t : ℝ) / 2)) ∧
    ∫⁻ w, ENNReal.ofReal (min 1 (exp (-w))) ∂gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2) ≤ ENNReal.ofReal (exp (-(t : ℝ) ^ 2 / 8)) :=
        by
  refine ⟨EnergyLimit.meanAcc_gaussian t, ?_⟩
  have i := integrable_exp_mul_gaussianReal (μ := (t : ℝ) ^ 2 / 2) (v := t ^ 2) (-(1 / 2))
  have c := mgf_gaussianReal (p := gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2)) (X := id) (μ := (t : ℝ) ^ 2 / 2) (v := t ^ 2)
      HasLaw.id (-(1 / 2))
  rw [mgf] at c
  simp only [id] at c
  have pt : ∀ w : ℝ, min 1 (exp (-w)) ≤ exp (-(1 / 2) * w) := fun w => by
    have p := exp_pos (-(1 / 2) * w)
    have s : exp (-w) = exp (-(1 / 2) * w) * exp (-(1 / 2) * w) := by rw [← exp_add]; congr 1; ring
    rcases le_total (exp (-(1 / 2) * w)) 1 with h | h
    · refine (min_le_right _ _).trans ?_; rw [s]; exact mul_le_of_le_one_left p.le h
    · exact (min_le_left _ _).trans h
  calc _ ≤ ∫⁻ w, ENNReal.ofReal (exp (-(1 / 2) * w)) ∂gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2) :=
        lintegral_mono fun w => ENNReal.ofReal_le_ofReal (pt w)
    _ = ENNReal.ofReal (exp (-(t : ℝ) ^ 2 / 8)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => (exp_pos _).le), c]
        congr 2; push_cast; ring

end RTS.TextAdjTree
