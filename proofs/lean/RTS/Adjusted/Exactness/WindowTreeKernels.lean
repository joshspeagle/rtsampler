import RTS.Adjusted.Exactness.AdjustedKernel
import RTS.Adjusted.Exactness.DoublingAlgorithm

/-!
# Multinomial windows and doubling trees as Markov kernels (paper: `thm:general`(iv), `prop:tree-exactness`)

The state is `z`. Each transition draws fresh randomness `ω` for every edge of a two-sided path and puts `z` at a uniform
position of a path of `K + 1` states (`window`), or grows a tree by `n` doublings in uniform directions (`tree`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped ENNReal

namespace RTS.OrbitChain

open ExactChain TreeAlgorithm

variable {Y Z B : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace B]

/-- Move to `f k y` with probability `w k y`. -/
noncomputable def select {κ : Type*} [Fintype κ] (w : κ → Y → ℝ≥0∞) (f : κ → Y → Z) (hw : ∀ k, Measurable (w k))
    (hf : ∀ k, Measurable (f k)) : Kernel Y Z where
  toFun y := ∑ k, w k y • dirac (f k y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    exact Finset.measurable_fun_sum _ fun k _ => (hw k).mul ((measurable_one.indicator hs).comp (hf k))

theorem lintegral_select {κ : Type*} [Fintype κ] {w : κ → Y → ℝ≥0∞} {f : κ → Y → Z} (hw : ∀ k, Measurable (w k))
    (hf : ∀ k, Measurable (f k)) {G : Z → ℝ≥0∞} (hG : Measurable G) (y : Y) :
    ∫⁻ z, G z ∂select w f hw hf y = ∑ k, w k y * G (f k y) := by
  change ∫⁻ z, G z ∂(∑ k, w k y • dirac (f k y)) = _
  rw [lintegral_finsetSum_measure]
  exact sum_congr rfl fun k _ => by rw [lintegral_smul_measure, lintegral_dirac' _ hG]; rfl

theorem markov_select {κ : Type*} [Fintype κ] {w : κ → Y → ℝ≥0∞} {f : κ → Y → Z} (hw : ∀ k, Measurable (w k))
    (hf : ∀ k, Measurable (f k)) (h1 : ∀ y, ∑ k, w k y = 1) : IsMarkovKernel (select w f hw hf) :=
  ⟨fun y => ⟨by
    have := lintegral_select hw hf (G := fun _ => 1) measurable_const y
    rw [lintegral_one] at this
    rw [this]; simpa using h1 y⟩⟩

/-- Fresh randomness `ω ~ N` and then a selection. -/
noncomputable def chain {κ : Type*} [Fintype κ] (N : Measure B) (w : κ → Z × B → ℝ≥0∞) (f : κ → Z × B → Z)
    (hw : ∀ k, Measurable (w k)) (hf : ∀ k, Measurable (f k)) : Kernel Z Z :=
  select w f hw hf ∘ₖ (Kernel.id ×ₖ Kernel.const Z N)

theorem chain_invariant {κ : Type*} [Fintype κ] {N : Measure B} [IsProbabilityMeasure N] {ρ : Measure Z} [IsProbabilityMeasure ρ]
    {w : κ → Z × B → ℝ≥0∞} {f : κ → Z × B → Z} (hw : ∀ k, Measurable (w k)) (hf : ∀ k, Measurable (f k))
    (h1 : ∀ y, ∑ k, w k y = 1)
    (h : ∀ g : Z → ℝ≥0∞, Measurable g → ∫⁻ q, ∑ k, w k q * g (f k q) ∂(ρ.prod N) = ∫⁻ z, g z ∂ρ) :
    IsMarkovKernel (chain N w f hw hf) ∧ (chain N w f hw hf).Invariant ρ := by
  have := markov_select hw hf h1
  have M : IsMarkovKernel (chain N w f hw hf) := by unfold chain; infer_instance
  refine ⟨M, Measure.ext_of_lintegral _ fun g hg => ?_⟩
  have m : Measurable fun q : Z × B => ∑ k, w k q * g (f k q) :=
    Finset.measurable_fun_sum _ fun k _ => (hw k).mul (hg.comp (hf k))
  rw [Measure.lintegral_bind (chain N w f hw hf).aemeasurable hg.aemeasurable, ← h g hg, lintegral_prod _ m.aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [chain, Kernel.lintegral_comp _ _ _ hg]
  simp only [lintegral_select hw hf hg]
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, lintegral_prod _ m.aemeasurable]
  exact lintegral_dirac' _ m.lintegral_prod_right'

variable {ρ : Measure Z} {Ξ : Measure B} [IsProbabilityMeasure ρ] [IsProbabilityMeasure Ξ] {Ψ : B → Z → Z} {R : Z → Z}
  {ι : B → B} {V : B → Z → ℝ}

/-- `k` steps along the path from its left end. -/
noncomputable def st (h : Paired ρ Ξ Ψ R ι V) (k : ℕ) : (Z × (ℤ → B)) ≃ᵐ (Z × (ℤ → B)) := iter (pathStep h) k

/-- The weight `e^{-W_{0→k}}` of the state after `k` steps from the left end. -/
noncomputable def wt (h : Paired ρ Ξ Ψ R ι V) (k : ℕ) : Z × (ℤ → B) → ℝ := iterWeight (pathStep h) (fun q => V (q.2 0) q.1) k

theorem wt_pos (h : Paired ρ Ξ Ψ R ι V) (k : ℕ) (b : Z × (ℤ → B)) : 0 < wt h k b := exp_pos _

theorem measurable_wt (h : Paired ρ Ξ Ψ R ι V) (k : ℕ) : Measurable (wt h k) :=
  (path_orbit h (κ := Unit) fun _ => k).meas ()

/-- The left end of the path when the current state has position `i`. -/
noncomputable def left (h : Paired ρ Ξ Ψ R ι V) (i : ℕ) (q : Z × (ℤ → B)) : Z × (ℤ → B) := (st h i).symm q

/-! ### Windows -/

/-- Position `p.1` of the current state and position `p.2` of the new state. -/
noncomputable def winW (h : Paired ρ Ξ Ψ R ι V) (K : ℕ) (p : Fin (K + 1) × Fin (K + 1)) (q : Z × (ℤ → B)) : ℝ≥0∞ :=
  ((K + 1 : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (wt h p.2 (left h p.1 q) / ∑ r : Fin (K + 1), wt h r (left h p.1 q))

theorem measurable_winW (h : Paired ρ Ξ Ψ R ι V) (K : ℕ) (p : Fin (K + 1) × Fin (K + 1)) : Measurable (winW h K p) := by
  have ml := (st h p.1).symm.measurable
  have m2 : Measurable fun b => ∑ r : Fin (K + 1), wt h r b := Finset.measurable_fun_sum _ fun r _ => measurable_wt h r
  exact (((measurable_wt h p.2).comp ml).div (m2.comp ml)).ennreal_ofReal.const_mul _

theorem measurable_state (h : Paired ρ Ξ Ψ R ι V) (i j : ℕ) : Measurable fun q => (st h j (left h i q)).1 :=
  measurable_fst.comp ((st h j).measurable.comp (st h i).symm.measurable)

/-- The multinomial window: uniform position, `i` steps back, `K - i` steps forward, multinomial choice. -/
noncomputable def window (h : Paired ρ Ξ Ψ R ι V) (K : ℕ) : Kernel Z Z :=
  chain (Measure.infinitePi fun _ : ℤ => Ξ) (winW h K) (fun p q => (st h p.2 (left h p.1 q)).1) (measurable_winW h K)
    fun p => measurable_state h p.1 p.2

theorem sum_winW (h : Paired ρ Ξ Ψ R ι V) (K : ℕ) (q : Z × (ℤ → B)) : ∑ p, winW h K p q = 1 := by
  rw [Fintype.sum_prod_type]
  have s : ∀ i : Fin (K + 1), 0 < ∑ r : Fin (K + 1), wt h r (left h i q) := fun i => sum_pos (fun r _ => wt_pos h _ _) univ_nonempty
  have e : ∀ i : Fin (K + 1), ∑ j, winW h K (i, j) q = ((K + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun i => by
    simp only [winW]
    rw [← mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun j _ => (div_pos (wt_pos h _ _) (s i)).le, ← sum_div, div_self (s i).ne',
      ENNReal.ofReal_one, mul_one]
  simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- `thm:general`(iv), windows. -/
theorem window_invariant (h : Paired ρ Ξ Ψ R ι V) (K : ℕ) : IsMarkovKernel (window h K) ∧ (window h K).Invariant ρ := by
  refine chain_invariant _ _ (sum_winW h K) fun g hg => ?_
  have T := multinomial_invariant (path_orbit h fun i : Fin (K + 1) => (i : ℕ)) (g := fun q => g q.1) (hg.comp measurable_fst)
  rw [Fintype.card_fin] at T
  have e : ∫⁻ q, g q.1 ∂(ρ.prod (Measure.infinitePi fun _ : ℤ => Ξ)) = ∫⁻ z, g z ∂ρ := by
    rw [lintegral_prod (fun q : Z × (ℤ → B) => g q.1) (hg.comp measurable_fst).aemeasurable]; simp
  rw [← e, ← T]
  have mi : ∀ i : Fin (K + 1), Measurable fun q => ∑ j : Fin (K + 1), ENNReal.ofReal (wt h j (left h i q) /
      ∑ r : Fin (K + 1), wt h r (left h i q)) * g (st h j (left h i q)).1 := fun i => by
    have ml := (st h i).symm.measurable
    have m2 : Measurable fun b => ∑ r : Fin (K + 1), wt h r b := Finset.measurable_fun_sum _ fun r _ => measurable_wt h r
    exact Finset.measurable_fun_sum _ fun j _ =>
      (((measurable_wt h j).comp ml).div (m2.comp ml)).ennreal_ofReal.mul (hg.comp (measurable_state h i j))
  refine Eq.trans ?_ (congrArg (((K + 1 : ℕ) : ℝ≥0∞)⁻¹ * ·) (lintegral_finsetSum _ fun i _ => mi i))
  refine Eq.trans ?_ (lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => mi i))
  refine lintegral_congr fun q => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_assoc _ _ _

/-! ### Trees -/

/-- The weights of the leaves from the left end `b`. -/
noncomputable def leafW (h : Paired ρ Ξ Ψ R ι V) (n : ℕ) (b : Z × (ℤ → B)) (i : Leaf n) : ℝ := wt h (Leaf.pos n i) b

/-- Directions `p.1`, and outcome `p.2` of the doubling algorithm: whether growth ended, and the final draw. -/
noncomputable def treeW (h : Paired ρ Ξ Ψ R ι V) (n : ℕ) (f : Z × (ℤ → B) → Flags n) (p : (Fin n → Bool) × (Bool × Leaf n))
    (q : Z × (ℤ → B)) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ n)⁻¹ * doubling n (leafW h n (left h (Leaf.pos n (rootOf n p.1)) q)) (fun _ => wt_pos h _ _)
    (f (left h (Leaf.pos n (rootOf n p.1)) q)) (rootOf n p.1) p.2

theorem measurable_alive : (n : ℕ) → {p : Y → Flags n} → MeasFlags n p → ∀ i, Measurable fun b => alive n (p b) i
  | 0, _, _ => fun _ => measurable_const
  | n + 1, _, h => by
    have o1 := measurable_isOpen n h.2.1
    have o2 := measurable_isOpen n h.2.2
    have c := measurable_of_countable (fun x : Bool × Bool × Bool => x.1 && (x.2.1 && x.2.2))
    rintro (i | i)
    · exact c.comp ((measurable_alive n h.2.1 i).prodMk (o1.prodMk o2))
    · exact c.comp ((measurable_alive n h.2.2 i).prodMk (o1.prodMk o2))

theorem doubling_apply (n : ℕ) (w : Leaf n → ℝ) (hw : ∀ i, 0 < w i) (p : Flags n) (i : Leaf n) (s : Bool × Leaf n) :
    doubling n w hw p i s = if alive n p i = s.1 then ENNReal.ofReal (treeK n w (openF n p) i s.2) else 0 := by
  have inj : Function.Injective (Prod.mk (alive n p i) : Leaf n → Bool × Leaf n) := fun _ _ h => (Prod.mk.inj h).2
  obtain ⟨c, j⟩ := s
  rw [doubling_law]
  split_ifs with h
  · have h : alive n p i = c := h
    rw [← h, map_in _ inj]; rfl
  · exact map_out _ fun a e => h (Prod.mk.inj e).1

theorem measurable_doubling (n : ℕ) {w : Leaf n → Y → ℝ} (mw : ∀ i, Measurable (w i)) (hw : ∀ i y, 0 < w i y) {p : Y → Flags n}
    (hp : MeasFlags n p) (i : Leaf n) (s : Bool × Leaf n) :
    Measurable fun y => doubling n (fun k => w k y) (fun k => hw k y) (p y) i s := by
  simp only [doubling_apply]
  refine Measurable.ite ?_ (measurable_treeK n mw (measFlags_openF n hp) i s.2).ennreal_ofReal measurable_const
  exact measurable_alive n hp i (measurableSet_singleton s.1)

theorem measurable_treeW (h : Paired ρ Ξ Ψ R ι V) (n : ℕ) {f : Z × (ℤ → B) → Flags n} (hf : MeasFlags n f)
    (p : (Fin n → Bool) × (Bool × Leaf n)) : Measurable (treeW h n f p) :=
  ((measurable_doubling n (w := fun k b => leafW h n b k) (fun k => measurable_wt h _) (fun k b => wt_pos h _ b) hf (rootOf n p.1) p.2).comp
    (st h (Leaf.pos n (rootOf n p.1))).symm.measurable).const_mul _

/-- The doubling tree with the path-only stopping rule `f`. -/
noncomputable def tree (h : Paired ρ Ξ Ψ R ι V) (n : ℕ) {f : Z × (ℤ → B) → Flags n} (hf : MeasFlags n f) : Kernel Z Z :=
  chain (Measure.infinitePi fun _ : ℤ => Ξ) (treeW h n f)
    (fun p q => (st h (Leaf.pos n p.2.2) (left h (Leaf.pos n (rootOf n p.1)) q)).1) (measurable_treeW h n hf)
    fun p => measurable_state h _ _

theorem sum_treeW (h : Paired ρ Ξ Ψ R ι V) (n : ℕ) (f : Z × (ℤ → B) → Flags n) (q : Z × (ℤ → B)) : ∑ p, treeW h n f p q = 1 := by
  rw [Fintype.sum_prod_type]
  have one : ∀ P : PMF (Bool × Leaf n), ∑ s, P s = 1 := fun P => by
    rw [← tsum_fintype (L := .unconditional _)]; exact P.tsum_coe
  have e : ∀ v : Fin n → Bool, ∑ s, treeW h n f (v, s) q = ((2 : ℝ≥0∞) ^ n)⁻¹ := fun v => by
    refine (mul_sum _ _ _).symm.trans ?_
    refine Eq.trans ?_ (mul_one _)
    exact congrArg (((2 : ℝ≥0∞) ^ n)⁻¹ * ·) (one (doubling n (leafW h n (left h (Leaf.pos n (rootOf n v)) q))
      (fun _ => wt_pos h _ _) (f (left h (Leaf.pos n (rootOf n v)) q)) (rootOf n v)))
  simp only [e, sum_const, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- `thm:general`(iv), trees. -/
theorem tree_preserves (h : Paired ρ Ξ Ψ R ι V) (n : ℕ) {f : Z × (ℤ → B) → Flags n} (hf : MeasFlags n f) :
    IsMarkovKernel (tree h n hf) ∧ (tree h n hf).Invariant ρ := by
  refine chain_invariant _ _ (sum_treeW h n f) fun g hg => ?_
  rw [← tree_exact h n hf hg]
  have mi : ∀ v : Fin n → Bool, Measurable fun q => ∑ s : Bool × Leaf n,
      doubling n (leafW h n (left h (Leaf.pos n (rootOf n v)) q)) (fun _ => wt_pos h _ _) (f (left h (Leaf.pos n (rootOf n v)) q))
        (rootOf n v) s * g (st h (Leaf.pos n s.2) (left h (Leaf.pos n (rootOf n v)) q)).1 := fun v =>
    Finset.measurable_fun_sum _ fun s _ => ((measurable_doubling n (w := fun k b => leafW h n b k) (fun k => measurable_wt h _)
      (fun k b => wt_pos h _ b) hf (rootOf n v) s).comp (st h (Leaf.pos n (rootOf n v))).symm.measurable).mul
      (hg.comp (measurable_state h _ _))
  refine Eq.trans ?_ (congrArg (((2 : ℝ≥0∞) ^ n)⁻¹ * ·) (lintegral_finsetSum _ fun v _ => mi v))
  refine Eq.trans ?_ (lintegral_const_mul _ (Finset.measurable_fun_sum _ fun v _ => mi v))
  refine lintegral_congr fun q => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s _ => mul_assoc _ _ _

/-! ### The ray tracer -/

open Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {g : B → E → E} {L : E → ℝ} [IsProbabilityMeasure (rho L)]

/-- `prop:tree-exactness`: a palindromic ray-tracing step `s` with fresh batches `Ξ` for every edge of the path. -/
theorem ray (hg : Measurable fun p : E × B => g p.2 p.1) (hL : Measurable L) {n : ℕ} {s : Fin n → Sub}
    (hs : ∀ i, s (Fin.rev i) = s i) {Ξ : Measure (Fin n → B)} [IsProbabilityMeasure Ξ]
    (hΞ : MeasurePreserving (fun ω : Fin n → B => ω ∘ Fin.rev) Ξ Ξ) :
    (∀ K, (window (ray_paired hg hL hs hΞ) K).Invariant (rho L)) ∧
      ∀ (m : ℕ) (f : Phase E × (ℤ → Fin n → B) → Flags m) (hf : MeasFlags m f),
        (tree (ray_paired hg hL hs hΞ) m hf).Invariant (rho L) :=
  ⟨fun K => (window_invariant _ K).2, fun m _ hf => (tree_preserves _ m hf).2⟩

end RTS.OrbitChain
