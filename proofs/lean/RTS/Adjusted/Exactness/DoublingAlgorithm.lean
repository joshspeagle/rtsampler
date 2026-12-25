import RTS.Adjusted.Exactness.WindowsAndTrees

/-!
# The doubling algorithm (paper: `prop:tree-exactness`(ii), `thm:general`(iv))

`doubling` runs the algorithm of the text step by step. A block is open when it and every dyadic block inside
it pass. The old tree is doubled while it is open. A new half that is not open is discarded and growth ends.
Otherwise a multinomial draw from the new half replaces the current draw with probability
`min {1, W_new / W_old}`. Its law is the recursion `treeK` for the flags "this block is open".
-/

open MeasureTheory Finset
open scoped ENNReal

namespace RTS.TreeAlgorithm

/-- A block is open when it and every dyadic block inside it pass. -/
def isOpen : (n : ℕ) → Flags n → Bool
  | 0, p => p
  | n + 1, p => p.1 && (isOpen n p.2.1 && isOpen n p.2.2)

/-- The flags "this block is open". -/
def openF : (n : ℕ) → Flags n → Flags n
  | 0, p => p
  | n + 1, p => (isOpen (n + 1) p, openF n p.2.1, openF n p.2.2)

theorem top_openF : (n : ℕ) → (p : Flags n) → (openF n p).top = isOpen n p
  | 0, _ => rfl
  | _ + 1, _ => rfl

section Draws

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A multinomial draw with probabilities `w j / ∑ w`. -/
noncomputable def multi (w : ι → ℝ) (hw : ∀ i, 0 < w i) : PMF ι :=
  PMF.ofFintype (fun j => ENNReal.ofReal (w j / ∑ k, w k)) (by
    have s : 0 < ∑ k, w k := sum_pos (fun k _ => hw k) univ_nonempty
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => (div_pos (hw k) s).le, ← sum_div, div_self s.ne', ENNReal.ofReal_one])

/-- The accept step: `true` with probability `min {1, x}`. -/
noncomputable def coin (x : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal (min 1 (max x 0)) else ENNReal.ofReal (1 - min 1 (max x 0))) (by
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [← ENNReal.ofReal_add (le_min zero_le_one (le_max_right _ _)) (sub_nonneg.mpr (min_le_left _ _))]
    simp)

end Draws

/-- The doubling algorithm from root `i`. The state is a flag (growth has not ended) and the current draw. -/
noncomputable def doubling : (n : ℕ) → (w : Leaf n → ℝ) → (∀ i, 0 < w i) → Flags n → Leaf n → PMF (Bool × Leaf n)
  | 0, _, _, _ => fun i => PMF.pure (true, i)
  | n + 1, w, hw, p => fun i =>
    let a : Leaf n → ℝ := fun k => w (Sum.inl k)
    let b : Leaf n → ℝ := fun k => w (Sum.inr k)
    match i with
    | Sum.inl i => (doubling n a (fun _ => hw _) p.2.1 i).bind fun s =>
        if s.1 && (isOpen n p.2.1 && isOpen n p.2.2) then
          (coin ((∑ k, b k) / ∑ k, a k)).bind fun acc =>
            if acc then (multi b fun _ => hw _).map fun j => (true, Sum.inr j) else PMF.pure (true, Sum.inl s.2)
        else PMF.pure (false, Sum.inl s.2)
    | Sum.inr i => (doubling n b (fun _ => hw _) p.2.2 i).bind fun s =>
        if s.1 && (isOpen n p.2.1 && isOpen n p.2.2) then
          (coin ((∑ k, a k) / ∑ k, b k)).bind fun acc =>
            if acc then (multi a fun _ => hw _).map fun j => (true, Sum.inl j) else PMF.pure (true, Sum.inr s.2)
        else PMF.pure (false, Sum.inr s.2)

/-- Whether growth from root `i` has not ended after `n` doublings. -/
def alive : (n : ℕ) → Flags n → Leaf n → Bool
  | 0, _, _ => true
  | n + 1, p, Sum.inl i => alive n p.2.1 i && (isOpen n p.2.1 && isOpen n p.2.2)
  | n + 1, p, Sum.inr i => alive n p.2.2 i && (isOpen n p.2.1 && isOpen n p.2.2)

/-- Growth inside an open block does not end. -/
theorem alive_of_open : (n : ℕ) → (p : Flags n) → isOpen n p = true → ∀ i, alive n p i = true
  | 0, _, _ => fun _ => rfl
  | n + 1, p, h => by
    simp only [isOpen, Bool.and_eq_true] at h
    rintro (i | i)
    · simp only [alive, alive_of_open n p.2.1 h.2.1 i, h.2.1, h.2.2, Bool.and_self]
    · simp only [alive, alive_of_open n p.2.2 h.2.2 i, h.2.1, h.2.2, Bool.and_self]

/-- The law `treeK` as a probability mass function. -/
noncomputable def tk (n : ℕ) (w : Leaf n → ℝ) (hw : ∀ i, 0 < w i) (f : Flags n) (i : Leaf n) : PMF (Leaf n) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (treeK n w f i j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => treeK_nonneg n w hw f i j, treeK_sum n w hw f i, ENNReal.ofReal_one])

/-- One doubling step, for either side: `ι` is the old half and `κ` the new half. -/
theorem step_law {ι κ S : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] (q : PMF ι) (x : ℝ) (hx : 0 ≤ x)
    (b : κ → ℝ) (hb : ∀ i, 0 < b i) (l : ι → S) (r : κ → S) (hl : Function.Injective l) (hr : Function.Injective r)
    (hlr : ∀ i j, l i ≠ r j) (al ok : Bool) (hal : ok = true → al = true) :
    ((q.map (Prod.mk al)).bind fun s => if s.1 && ok then (coin x).bind fun acc =>
        if acc then (multi b hb).map fun j => (true, r j) else PMF.pure (true, l s.2) else PMF.pure (false, l s.2)) =
      (if ok then (coin x).bind fun acc => if acc then (multi b hb).map r else q.map l else q.map l).map (Prod.mk (al && ok)) := by
  rw [PMF.bind_map]
  cases ok with
  | false =>
    simp only [Function.comp_def, Bool.and_false, Bool.false_eq_true, if_false]
    rw [PMF.map_comp]; rfl
  | true =>
    have : al = true := hal rfl
    subst this
    simp only [Function.comp_def, Bool.and_self, if_true]
    rw [PMF.map_bind, PMF.bind_comm]
    congr 1
    funext acc
    cases acc with
    | true => simp only [if_true]; rw [PMF.bind_const, PMF.map_comp]; rfl
    | false => simp only [Bool.false_eq_true, if_false]; rw [PMF.map_comp]; rfl

theorem map_in {α S : Type*} (p : PMF α) {g : α → S} (hg : Function.Injective g) (a : α) : p.map g (g a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' ha; rw [if_neg]; exact fun h => ha (hg h).symm

theorem map_out {α S : Type*} (p : PMF α) {g : α → S} {s : S} (h : ∀ a, g a ≠ s) : p.map g s = 0 := by
  classical
  rw [PMF.map_apply]; simp [fun a => (h a).symm]

theorem mixture_left {ι κ S : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] (q : PMF ι) {x : ℝ} (hx : 0 ≤ x)
    (b : κ → ℝ) (hb : ∀ i, 0 < b i) (l : ι → S) (r : κ → S) (hl : Function.Injective l) (hr : Function.Injective r)
    (hlr : ∀ i j, l i ≠ r j) :
    (∀ i, ((coin x).bind fun acc => if acc then (multi b hb).map r else q.map l) (l i) = ENNReal.ofReal (1 - min 1 x) * q i) ∧
      ∀ j, ((coin x).bind fun acc => if acc then (multi b hb).map r else q.map l) (r j) =
        ENNReal.ofReal (min 1 x) * ENNReal.ofReal (b j / ∑ k, b k) := by
  have c1 : coin x true = ENNReal.ofReal (min 1 x) := by simp [coin, max_eq_left hx]
  have c2 : coin x false = ENNReal.ofReal (1 - min 1 x) := by simp [coin, max_eq_left hx]
  constructor
  · intro i
    rw [PMF.bind_apply, tsum_bool, c1, c2]
    simp only [Bool.false_eq_true, if_false, if_true]
    rw [map_in q hl, map_out _ fun a => (hlr i a).symm, mul_zero, add_zero]
  · intro j
    rw [PMF.bind_apply, tsum_bool, c1, c2]
    simp only [Bool.false_eq_true, if_false, if_true]
    rw [map_in _ hr, map_out _ fun a => hlr a j, mul_zero, zero_add]
    rfl

/-- The law of the doubling algorithm. -/
theorem doubling_law : (n : ℕ) → (w : Leaf n → ℝ) → (hw : ∀ i, 0 < w i) → (p : Flags n) → ∀ i,
    doubling n w hw p i = (tk n w hw (openF n p) i).map (Prod.mk (alive n p i))
  | 0, w, hw, p => fun i => by
    have : tk 0 w hw (openF 0 p) i = PMF.pure i := by
      refine PMF.ext fun j => ?_
      have : j = i := rfl
      rw [this, PMF.pure_apply_self]
      simp [tk, treeK]
    rw [this, PMF.pure_map]; rfl
  | n + 1, w, hw, p => by
    have sa : 0 < ∑ k : Leaf n, w (Sum.inl k) := sum_pos (fun k _ => hw _) univ_nonempty
    have sb : 0 < ∑ k : Leaf n, w (Sum.inr k) := sum_pos (fun k _ => hw _) univ_nonempty
    have il : Function.Injective (Sum.inl : Leaf n → Leaf (n + 1)) := fun _ _ h => Sum.inl.inj h
    have ir : Function.Injective (Sum.inr : Leaf n → Leaf (n + 1)) := fun _ _ h => Sum.inr.inj h
    have lr : ∀ i j : Leaf n, (Sum.inl i : Leaf (n + 1)) ≠ Sum.inr j := fun _ _ h => nomatch h
    have ok : ((openF (n + 1) p).2.1.top && (openF (n + 1) p).2.2.top) = (isOpen n p.2.1 && isOpen n p.2.2) := by
      simp only [openF, top_openF]
    rintro (i | i)
    · have h1 := step_law (tk n (fun k => w (Sum.inl k)) (fun _ => hw _) (openF n p.2.1) i)
        ((∑ k : Leaf n, w (Sum.inr k)) / ∑ k : Leaf n, w (Sum.inl k)) (div_pos sb sa).le (fun k : Leaf n => w (Sum.inr k)) (fun _ => hw _)
        (Sum.inl : Leaf n → Leaf (n + 1)) Sum.inr il ir lr (alive n p.2.1 i) (isOpen n p.2.1 && isOpen n p.2.2) (fun h =>
          alive_of_open n p.2.1 (Bool.and_eq_true_iff.mp h).1 i)
      rw [← doubling_law n (fun k => w (Sum.inl k)) (fun _ => hw _) p.2.1 i] at h1
      refine h1.trans ?_
      congr 1
      obtain ⟨m1, m2⟩ := mixture_left (tk n (fun k => w (Sum.inl k)) (fun _ => hw _) (openF n p.2.1) i) (div_pos sb sa).le
        (fun k : Leaf n => w (Sum.inr k)) (fun _ => hw _) (Sum.inl : Leaf n → Leaf (n + 1)) Sum.inr il ir lr
      have nn : ∀ j, 0 ≤ treeK n (fun k => w (Sum.inl k)) (openF n p.2.1) i j :=
        treeK_nonneg n (fun k => w (Sum.inl k)) (fun _ => hw _) (openF n p.2.1) i
      refine PMF.ext fun j => ?_
      change _ = ENNReal.ofReal (treeK (n + 1) w (openF (n + 1) p) (Sum.inl i) j)
      rcases h : (isOpen n p.2.1 && isOpen n p.2.2) with _ | _
      · rw [h] at ok
        rcases j with j | j
        · simp only [Bool.false_eq_true, if_false]
          refine (map_in _ il j).trans ?_
          simp only [treeK, ok, Bool.false_eq_true, if_false, one_mul]; rfl
        · simp only [Bool.false_eq_true, if_false]
          refine (map_out _ fun a => lr a j).trans ?_
          simp only [treeK, ok, Bool.false_eq_true, if_false, ENNReal.ofReal_zero]
      · rw [h] at ok
        rcases j with j | j
        · simp only [if_true]
          refine (m1 j).trans ?_
          simp only [treeK, ok, if_true]
          rw [ENNReal.ofReal_mul (sub_nonneg.mpr (min_le_left _ _))]; rfl
        · simp only [if_true]
          refine (m2 j).trans ?_
          simp only [treeK, ok, if_true]
          rw [ENNReal.ofReal_mul (le_min zero_le_one (div_pos sb sa).le)]
    · have rl : ∀ i j : Leaf n, (Sum.inr i : Leaf (n + 1)) ≠ Sum.inl j := fun _ _ h => nomatch h
      have h1 := step_law (tk n (fun k => w (Sum.inr k)) (fun _ => hw _) (openF n p.2.2) i)
        ((∑ k : Leaf n, w (Sum.inl k)) / ∑ k : Leaf n, w (Sum.inr k)) (div_pos sa sb).le (fun k : Leaf n => w (Sum.inl k)) (fun _ => hw _)
        (Sum.inr : Leaf n → Leaf (n + 1)) Sum.inl ir il rl (alive n p.2.2 i) (isOpen n p.2.1 && isOpen n p.2.2) (fun h =>
          alive_of_open n p.2.2 (Bool.and_eq_true_iff.mp h).2 i)
      rw [← doubling_law n (fun k => w (Sum.inr k)) (fun _ => hw _) p.2.2 i] at h1
      refine h1.trans ?_
      congr 1
      obtain ⟨m1, m2⟩ := mixture_left (tk n (fun k => w (Sum.inr k)) (fun _ => hw _) (openF n p.2.2) i) (div_pos sa sb).le
        (fun k : Leaf n => w (Sum.inl k)) (fun _ => hw _) (Sum.inr : Leaf n → Leaf (n + 1)) Sum.inl ir il rl
      refine PMF.ext fun j => ?_
      change _ = ENNReal.ofReal (treeK (n + 1) w (openF (n + 1) p) (Sum.inr i) j)
      rcases h : (isOpen n p.2.1 && isOpen n p.2.2) with _ | _
      · rw [h] at ok
        rcases j with j | j
        · simp only [Bool.false_eq_true, if_false]
          refine (map_out _ fun a => rl a j).trans ?_
          simp only [treeK, ok, Bool.false_eq_true, if_false, ENNReal.ofReal_zero]
        · simp only [Bool.false_eq_true, if_false]
          refine (map_in _ ir j).trans ?_
          simp only [treeK, ok, Bool.false_eq_true, if_false, one_mul]; rfl
      · rw [h] at ok
        rcases j with j | j
        · simp only [if_true]
          refine (m2 j).trans ?_
          simp only [treeK, ok, if_true]
          rw [ENNReal.ofReal_mul (le_min zero_le_one (div_pos sa sb).le)]
        · simp only [if_true]
          refine (m1 j).trans ?_
          simp only [treeK, ok, if_true]
          rw [ENNReal.ofReal_mul (sub_nonneg.mpr (min_le_left _ _))]; rfl

/-! ### Directions, and the complete move -/

/-- The position of the root in the final tree. A doubling in the forward direction (`true`) makes the old tree
the left half. -/
def rootOf : (n : ℕ) → (Fin n → Bool) → Leaf n
  | 0, _ => ()
  | n + 1, v => if v (Fin.last n) then Sum.inl (rootOf n fun k => v k.castSucc) else Sum.inr (rootOf n fun k => v k.castSucc)

theorem rootOf_injective : (n : ℕ) → Function.Injective (rootOf n)
  | 0 => fun v w _ => funext fun k => k.elim0
  | n + 1 => fun v w h => by
    have key : v (Fin.last n) = w (Fin.last n) ∧ (fun k : Fin n => v k.castSucc) = fun k : Fin n => w k.castSucc := by
      simp only [rootOf] at h
      rcases hv : v (Fin.last n) with _ | _ <;> rcases hw : w (Fin.last n) with _ | _ <;>
        simp only [hv, hw, if_true, Bool.false_eq_true, if_false] at h
      · exact ⟨rfl, rootOf_injective n (Sum.inr.inj h)⟩
      · exact nomatch h
      · exact nomatch h
      · exact ⟨rfl, rootOf_injective n (Sum.inl.inj h)⟩
    funext k
    refine Fin.lastCases key.1 (fun k => ?_) k
    exact congrFun key.2 k

/-- Uniform directions give a uniform root position. -/
theorem sum_rootOf (n : ℕ) (f : Leaf n → ℝ≥0∞) : ∑ v, f (rootOf n v) = ∑ i, f i := by
  have : Function.Bijective (rootOf n) := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rootOf_injective n, by rw [card_leaf]; simp⟩
  exact this.sum_comp f

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_isOpen : (n : ℕ) → {p : Ω → Flags n} → MeasFlags n p → Measurable fun b => isOpen n (p b)
  | 0, _, h => h
  | n + 1, _, h => (measurable_of_countable (fun x : Bool × Bool × Bool => x.1 && (x.2.1 && x.2.2))).comp
      (h.1.prodMk ((measurable_isOpen n h.2.1).prodMk (measurable_isOpen n h.2.2)))

theorem measFlags_openF : (n : ℕ) → {p : Ω → Flags n} → MeasFlags n p → MeasFlags n fun b => openF n (p b)
  | 0, _, h => h
  | n + 1, _, h => ⟨measurable_isOpen (n + 1) h, measFlags_openF n h.2.1, measFlags_openF n h.2.2⟩

theorem sum_doubling (n : ℕ) (w : Leaf n → ℝ) (hw : ∀ i, 0 < w i) (p : Flags n) (i : Leaf n) (G : Leaf n → ℝ≥0∞) :
    ∑ s, doubling n w hw p i s * G s.2 = ∑ j, ENNReal.ofReal (treeK n w (openF n p) i j) * G j := by
  have inj : Function.Injective (Prod.mk (alive n p i) : Leaf n → Bool × Leaf n) := fun _ _ h => (Prod.mk.inj h).2
  rw [doubling_law, Fintype.sum_prod_type, Finset.sum_eq_single (alive n p i)]
  · exact Finset.sum_congr rfl fun j _ => by rw [map_in _ inj]; rfl
  · intro c _ hc
    exact Finset.sum_eq_zero fun j _ => by rw [map_out _ fun a h => hc (Prod.mk.inj h).1.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- `prop:tree-exactness`(ii): uniform directions, the doubling algorithm with any path-only stopping rule `p`, and the
final draw preserve `P`. The base point `b` of the path puts the current state `z` at the root position. -/
theorem doubling_invariant {n : ℕ} {T : Leaf n → Ω ≃ᵐ Ω} {μ : Leaf n → Ω → ℝ} (h : Orbit P T μ) {p : Ω → Flags n}
    (hp : MeasFlags n p) {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    ((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ v : Fin n → Bool, ∫⁻ z, ∑ s : Bool × Leaf n,
      doubling n (fun k => μ k ((T (rootOf n v)).symm z)) (fun k => h.pos k _) (p ((T (rootOf n v)).symm z)) (rootOf n v) s *
        g (T s.2 ((T (rootOf n v)).symm z)) ∂P = ∫⁻ z, g z ∂P := by
  rw [← tree_invariant h (measFlags_openF n hp) hg, card_leaf]
  push_cast
  congr 1
  rw [← sum_rootOf n]
  refine Finset.sum_congr rfl fun v _ => lintegral_congr fun z => ?_
  exact sum_doubling n (fun k => μ k ((T (rootOf n v)).symm z)) (fun k => h.pos k _) (p ((T (rootOf n v)).symm z)) (rootOf n v)
    fun j => g (T j ((T (rootOf n v)).symm z))

variable {Z B : Type*} [MeasurableSpace Z] [MeasurableSpace B] {ρ : Measure Z} {Ξ : Measure B} [IsProbabilityMeasure ρ]
  [IsProbabilityMeasure Ξ] {Ψ : B → Z → Z} {R : Z → Z} {ι : B → B} {V : B → Z → ℝ}

/-- `thm:general`(iv) for the tree: along a path with fresh randomness for every step, the doubling algorithm preserves the
law `ρ` of the state. -/
theorem tree_exact (h : Paired ρ Ξ Ψ R ι V) (n : ℕ) {p : Z × (ℤ → B) → Flags n} (hp : MeasFlags n p) {g : Z → ℝ≥0∞}
    (hg : Measurable g) :
    let T := fun i : Leaf n => iter (pathStep h) (Leaf.pos n i)
    let μ := fun i : Leaf n => iterWeight (pathStep h) (fun q => V (q.2 0) q.1) (Leaf.pos n i)
    ((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ v : Fin n → Bool, ∫⁻ q, ∑ s : Bool × Leaf n,
      doubling n (fun k => μ k ((T (rootOf n v)).symm q)) (fun k => (path_orbit h (Leaf.pos n)).pos k _)
        (p ((T (rootOf n v)).symm q)) (rootOf n v) s * g (T s.2 ((T (rootOf n v)).symm q)).1
          ∂ρ.prod (Measure.infinitePi fun _ : ℤ => Ξ) = ∫⁻ z, g z ∂ρ := by
  intro T μ
  have := doubling_invariant (path_orbit h (Leaf.pos n)) hp (g := fun q => g q.1) (hg.comp measurable_fst)
  refine this.trans ?_
  refine (lintegral_prod (fun q : Z × (ℤ → B) => g q.1) (hg.comp measurable_fst).aemeasurable).trans ?_
  simp

end RTS.TreeAlgorithm
