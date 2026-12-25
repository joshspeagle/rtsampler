import RTS.Basics.Metropolis.ReversalPairedMaps

/-!
# Multinomial windows and doubling trees (paper: `prop:tree-exactness`)

An orbit is a finite family of maps `T i` applied to a base point `b`, with weights `μ i b`. The
sampler puts the current state at a uniformly drawn position `i`, so `b = (T i)⁻¹ z`, and moves
to position `j` with probability `A b i j`. It is exact as soon as `A b` preserves the weights,
whatever else it depends on along the orbit. Multinomial selection and biased progressive
sampling on a doubling tree with a stopping rule are two such `A`.
-/

open MeasureTheory Real Finset
open scoped ENNReal

namespace RTS

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Orbit

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- `T i` carries the weighted law `μ i · P` to `P`. -/
structure Orbit (P : Measure Ω) (T : ι → Ω ≃ᵐ Ω) (μ : ι → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (μ i)
  pos : ∀ i b, 0 < μ i b
  cov : ∀ i, ∀ g : Ω → ℝ≥0∞, Measurable g →
    ∫⁻ b, g (T i b) * ENNReal.ofReal (μ i b) ∂P = ∫⁻ b, g b ∂P

variable {T : ι → Ω ≃ᵐ Ω} {μ : ι → Ω → ℝ}

/-- Uniform root and a weight-preserving choice of the new position preserve `P`. -/
theorem orbit_invariant (h : Orbit P T μ) {A : Ω → ι → ι → ℝ}
    (hA : ∀ i j, Measurable fun b => A b i j) (hA0 : ∀ b i j, 0 ≤ A b i j)
    (hstat : ∀ b j, ∑ i, μ i b * A b i j = μ j b) {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ z, ∑ j, ENNReal.ofReal (A ((T i).symm z) i j) *
      g (T j ((T i).symm z)) ∂P = ∫⁻ z, g z ∂P := by
  have mA : ∀ i j, Measurable fun b => ENNReal.ofReal (A b i j) := fun i j => (hA i j).ennreal_ofReal
  have mg : ∀ j, Measurable fun b => g (T j b) := fun j => hg.comp (T j).measurable
  have mt : ∀ i j, Measurable fun b => ENNReal.ofReal (μ i b * A b i j) * g (T j b) := fun i j =>
    (((h.meas i).mul (hA i j)).ennreal_ofReal).mul (mg j)
  have e1 : ∀ i, ∫⁻ z, ∑ j, ENNReal.ofReal (A ((T i).symm z) i j) * g (T j ((T i).symm z)) ∂P =
      ∑ j, ∫⁻ b, ENNReal.ofReal (μ i b * A b i j) * g (T j b) ∂P := by
    intro i
    have m : Measurable fun z => ∑ j, ENNReal.ofReal (A ((T i).symm z) i j) *
        g (T j ((T i).symm z)) :=
      Finset.measurable_fun_sum _ fun j _ =>
        ((mA i j).comp (T i).symm.measurable).mul ((mg j).comp (T i).symm.measurable)
    rw [← h.cov i _ m, ← lintegral_finsetSum _ fun j _ => mt i j]
    refine lintegral_congr fun b => ?_
    simp only [MeasurableEquiv.symm_apply_apply]
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (h.pos i b).le]; ring
  simp only [e1]
  rw [sum_comm]
  have e2 : ∀ j, ∑ i, ∫⁻ b, ENNReal.ofReal (μ i b * A b i j) * g (T j b) ∂P = ∫⁻ z, g z ∂P := by
    intro j
    rw [← lintegral_finsetSum _ fun i _ => mt i j, ← h.cov j g hg]
    refine lintegral_congr fun b => ?_
    rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (h.pos i b).le (hA0 b i j), hstat, mul_comm]
  simp only [e2, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- `prop:tree-exactness`(i): multinomial selection over the window. -/
theorem multinomial_invariant (h : Orbit P T μ) {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ z, ∑ j,
      ENNReal.ofReal (μ j ((T i).symm z) / ∑ r, μ r ((T i).symm z)) *
        g (T j ((T i).symm z)) ∂P = ∫⁻ z, g z ∂P := by
  have hs : ∀ b, 0 < ∑ r, μ r b := fun b => sum_pos (fun r _ => h.pos r b) univ_nonempty
  refine orbit_invariant h (A := fun b _ j => μ j b / ∑ r, μ r b)
    (fun i j => (h.meas j).div (Finset.measurable_fun_sum _ fun r _ => h.meas r))
    (fun b i j => div_nonneg (h.pos j b).le (hs b).le) (fun b j => ?_) hg
  rw [← sum_mul]
  field_simp [(hs b).ne']

end Orbit

/-! ### Doubling trees -/

/-- Positions in a tree of `2 ^ n` leaves. -/
def Leaf : ℕ → Type
  | 0 => Unit
  | n + 1 => Leaf n ⊕ Leaf n

instance leafFintype : (n : ℕ) → Fintype (Leaf n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => letI := leafFintype n; inferInstanceAs (Fintype (Leaf n ⊕ Leaf n))

instance leafNonempty : (n : ℕ) → Nonempty (Leaf n)
  | 0 => inferInstanceAs (Nonempty Unit)
  | n + 1 => letI := leafNonempty n; inferInstanceAs (Nonempty (Leaf n ⊕ Leaf n))

theorem card_leaf : (n : ℕ) → Fintype.card (Leaf n) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    have : Fintype.card (Leaf (n + 1)) = Fintype.card (Leaf n) + Fintype.card (Leaf n) :=
      Fintype.card_sum
    rw [this, card_leaf n, pow_succ]; ring

theorem sum_leaf_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Leaf (n + 1) → M) :
    ∑ i, f i = ∑ i : Leaf n, f (Sum.inl i) + ∑ i : Leaf n, f (Sum.inr i) :=
  Fintype.sum_sum_type f

/-- Position along the path, from left to right. -/
def Leaf.pos : (n : ℕ) → Leaf n → ℕ
  | 0, _ => 0
  | n + 1, Sum.inl i => Leaf.pos n i
  | n + 1, Sum.inr i => 2 ^ n + Leaf.pos n i

/-- One flag for each dyadic block. A true flag means that the expansion may continue past the
block. The flags may depend on the path and not on the root. -/
def Flags : ℕ → Type
  | 0 => Bool
  | n + 1 => Bool × Flags n × Flags n

def Flags.top : (n : ℕ) → Flags n → Bool
  | 0, b => b
  | _ + 1, f => f.1

/-- Transition probabilities from root `i` to the selected leaf `j`. A block is doubled when both
its flag and that of its sibling are true. The new half then replaces the current sample with
probability `min {1, W_new / W_old}` and a multinomial draw from the new half. -/
noncomputable def treeK : (n : ℕ) → (Leaf n → ℝ) → Flags n → Leaf n → Leaf n → ℝ
  | 0, _, _ => fun _ _ => 1
  | n + 1, μ, f => fun i j =>
    let a : Leaf n → ℝ := fun k => μ (Sum.inl k)
    let b : Leaf n → ℝ := fun k => μ (Sum.inr k)
    let ok : Bool := f.2.1.top && f.2.2.top
    match i, j with
    | Sum.inl i, Sum.inl j => (if ok then 1 - min 1 ((∑ k, b k) / ∑ k, a k) else 1) *
        treeK n a f.2.1 i j
    | Sum.inl _, Sum.inr j => if ok then min 1 ((∑ k, b k) / ∑ k, a k) * (b j / ∑ k, b k) else 0
    | Sum.inr _, Sum.inl j => if ok then min 1 ((∑ k, a k) / ∑ k, b k) * (a j / ∑ k, a k) else 0
    | Sum.inr i, Sum.inr j => (if ok then 1 - min 1 ((∑ k, a k) / ∑ k, b k) else 1) *
        treeK n b f.2.2 i j

theorem min_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : min 1 (y / x) / y = min 1 (x / y) / x := by
  rcases le_total x y with h | h
  · rw [min_eq_left ((one_le_div hx).mpr h), min_eq_right ((div_le_one hy).mpr h)]; field_simp
  · rw [min_eq_right ((div_le_one hx).mpr h), min_eq_left ((one_le_div hy).mpr h)]; field_simp

theorem treeK_nonneg : (n : ℕ) → (μ : Leaf n → ℝ) → (∀ i, 0 < μ i) → (f : Flags n) →
    ∀ i j, 0 ≤ treeK n μ f i j
  | 0, _, _, _ => fun _ _ => zero_le_one
  | n + 1, μ, h, f => by
    have ha := treeK_nonneg n (fun k => μ (Sum.inl k)) (fun k => h _) f.2.1
    have hb := treeK_nonneg n (fun k => μ (Sum.inr k)) (fun k => h _) f.2.2
    have sa : 0 < ∑ k : Leaf n, μ (Sum.inl k) := sum_pos (fun k _ => h _) univ_nonempty
    have sb : 0 < ∑ k : Leaf n, μ (Sum.inr k) := sum_pos (fun k _ => h _) univ_nonempty
    have m1 : ∀ x : ℝ, 0 ≤ 1 - min 1 x := fun x => sub_nonneg.mpr (min_le_left _ _)
    rintro (i | i) (j | j) <;> simp only [treeK] <;> split_ifs
    · exact mul_nonneg (m1 _) (ha i j)
    · exact mul_nonneg zero_le_one (ha i j)
    · exact mul_nonneg (le_min zero_le_one (div_pos sb sa).le) (div_pos (h _) sb).le
    · exact le_rfl
    · exact mul_nonneg (le_min zero_le_one (div_pos sa sb).le) (div_pos (h _) sa).le
    · exact le_rfl
    · exact mul_nonneg (m1 _) (hb i j)
    · exact mul_nonneg zero_le_one (hb i j)

/-- The rows of `treeK` sum to one. -/
theorem treeK_sum : (n : ℕ) → (μ : Leaf n → ℝ) → (∀ i, 0 < μ i) → (f : Flags n) →
    ∀ i, ∑ j, treeK n μ f i j = 1
  | 0, _, _, _ => fun _ => by simp [treeK, card_leaf]
  | n + 1, μ, h, f => by
    have ha := treeK_sum n (fun k => μ (Sum.inl k)) (fun k => h _) f.2.1
    have hb := treeK_sum n (fun k => μ (Sum.inr k)) (fun k => h _) f.2.2
    have sa : 0 < ∑ k : Leaf n, μ (Sum.inl k) := sum_pos (fun k _ => h _) univ_nonempty
    have sb : 0 < ∑ k : Leaf n, μ (Sum.inr k) := sum_pos (fun k _ => h _) univ_nonempty
    rintro (i | i) <;> rw [sum_leaf_succ] <;> simp only [treeK] <;> split_ifs
    · rw [← mul_sum, ← mul_sum, ← sum_div, ha, div_self sb.ne']; ring
    · simp [ha]
    · rw [← mul_sum, ← mul_sum, ← sum_div, hb, div_self sa.ne']; ring
    · simp [hb]

/-- Detailed balance of the tree transition with respect to the weights. -/
theorem treeK_reversible : (n : ℕ) → (μ : Leaf n → ℝ) → (∀ i, 0 < μ i) → (f : Flags n) →
    ∀ i j, μ i * treeK n μ f i j = μ j * treeK n μ f j i
  | 0, _, _, _ => fun _ _ => rfl
  | n + 1, μ, h, f => by
    have ha := treeK_reversible n (fun k => μ (Sum.inl k)) (fun k => h _) f.2.1
    have hb := treeK_reversible n (fun k => μ (Sum.inr k)) (fun k => h _) f.2.2
    have sa : 0 < ∑ k : Leaf n, μ (Sum.inl k) := sum_pos (fun k _ => h _) univ_nonempty
    have sb : 0 < ∑ k : Leaf n, μ (Sum.inr k) := sum_pos (fun k _ => h _) univ_nonempty
    have hm := min_ratio sa sb
    rintro (i | i) (j | j) <;> simp only [treeK]
    · rw [mul_left_comm, ha i j, mul_left_comm]
    · split_ifs
      · linear_combination μ (Sum.inl i) * μ (Sum.inr j) * hm
      · simp
    · split_ifs
      · linear_combination -μ (Sum.inr i) * μ (Sum.inl j) * hm
      · simp
    · rw [mul_left_comm, hb i j, mul_left_comm]

/-- Measurable dependence of the flags on the path. -/
def MeasFlags : (n : ℕ) → (Ω → Flags n) → Prop
  | 0, f => Measurable (fun b => (f b).top)
  | n + 1, f => Measurable (fun b => (f b).top) ∧ MeasFlags n (fun b => (f b).2.1) ∧
      MeasFlags n (fun b => (f b).2.2)

theorem MeasFlags.top : (n : ℕ) → {f : Ω → Flags n} → MeasFlags n f →
    Measurable fun b => (f b).top
  | 0, _, h => h
  | _ + 1, _, h => h.1

theorem measurable_treeK : (n : ℕ) → {μ : Leaf n → Ω → ℝ} → (∀ i, Measurable (μ i)) →
    {f : Ω → Flags n} → MeasFlags n f → ∀ i j, Measurable fun b => treeK n (fun k => μ k b) (f b) i j
  | 0, _, _, _, _ => fun _ _ => measurable_const
  | n + 1, μ, h, f, hf => by
    have ha := measurable_treeK n (μ := fun k => μ (Sum.inl k)) (fun k => h _) hf.2.1
    have hb := measurable_treeK n (μ := fun k => μ (Sum.inr k)) (fun k => h _) hf.2.2
    have sa : Measurable fun b => ∑ k : Leaf n, μ (Sum.inl k) b :=
      Finset.measurable_fun_sum _ fun k _ => h _
    have sb : Measurable fun b => ∑ k : Leaf n, μ (Sum.inr k) b :=
      Finset.measurable_fun_sum _ fun k _ => h _
    have ok : MeasurableSet {b | ((f b).2.1.top && (f b).2.2.top) = true} := by
      have e : {b | ((f b).2.1.top && (f b).2.2.top) = true} =
          {b | (f b).2.1.top = true} ∩ {b | (f b).2.2.top = true} := by
        ext b; simp
      rw [e]
      exact (hf.2.1.top n (measurableSet_singleton true)).inter
        (hf.2.2.top n (measurableSet_singleton true))
    have mab := measurable_const (a := (1:ℝ)).min (sb.div sa)
    have mba := measurable_const (a := (1:ℝ)).min (sa.div sb)
    rintro (i | i) (j | j) <;> simp only [treeK]
    · exact (Measurable.ite ok (measurable_const.sub mab) measurable_const).mul (ha i j)
    · exact Measurable.ite ok (mab.mul ((h _).div sb)) measurable_const
    · exact Measurable.ite ok (mba.mul ((h _).div sa)) measurable_const
    · exact (Measurable.ite ok (measurable_const.sub mba) measurable_const).mul (hb i j)

/-- `prop:tree-exactness`(ii): a doubling tree with uniform directions (equivalently a uniform
root position), any stopping rule that depends only on the path, and biased progressive sampling
preserves `P`. -/
theorem tree_invariant {n : ℕ} {T : Leaf n → Ω ≃ᵐ Ω} {μ : Leaf n → Ω → ℝ} (h : Orbit P T μ)
    {f : Ω → Flags n} (hf : MeasFlags n f) {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    (Fintype.card (Leaf n) : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ z, ∑ j,
      ENNReal.ofReal (treeK n (fun k => μ k ((T i).symm z)) (f ((T i).symm z)) i j) *
        g (T j ((T i).symm z)) ∂P = ∫⁻ z, g z ∂P := by
  refine orbit_invariant h (A := fun b => treeK n (fun k => μ k b) (f b))
    (measurable_treeK n h.meas hf) (fun b => treeK_nonneg n _ (fun k => h.pos k b) _)
    (fun b j => ?_) hg
  have hp := fun k => h.pos k b
  simp_rw [treeK_reversible n (fun k => μ k b) hp (f b) _ j]
  rw [← mul_sum, treeK_sum n _ hp, mul_one]

/-! ### Orbits of a noisy trajectory -/

/-- `k` steps of `S`. -/
def iter (S : Ω ≃ᵐ Ω) : ℕ → Ω ≃ᵐ Ω
  | 0 => MeasurableEquiv.refl Ω
  | k + 1 => (iter S k).trans S

/-- The weight `e^{-W}` after `k` steps, with `w` the energy error of one step. -/
noncomputable def iterWeight (S : Ω ≃ᵐ Ω) (w : Ω → ℝ) (k : ℕ) (b : Ω) : ℝ :=
  exp (-∑ r ∈ range k, w (iter S r b))

theorem orbit_of_step {S : Ω ≃ᵐ Ω} {w : Ω → ℝ} (hw : Measurable w)
    (hcov : ∀ g : Ω → ℝ≥0∞, Measurable g →
      ∫⁻ b, g (S b) * ENNReal.ofReal (exp (-w b)) ∂P = ∫⁻ b, g b ∂P) {ι : Type*} (p : ι → ℕ) :
    Orbit P (fun i => iter S (p i)) (fun i => iterWeight S w (p i)) where
  meas i := measurable_exp.comp
    (Finset.measurable_fun_sum _ fun r _ => hw.comp (iter S r).measurable).neg
  pos i b := exp_pos _
  cov i := by
    generalize p i = k
    induction k with
    | zero => intro g _; simp [iter, iterWeight]
    | succ k ih =>
      intro g hg
      have hm : Measurable fun b => g (S b) * ENNReal.ofReal (exp (-w b)) :=
        (hg.comp S.measurable).mul (measurable_exp.comp hw.neg).ennreal_ofReal
      rw [← hcov g hg, ← ih _ hm]
      refine lintegral_congr fun b => ?_
      have e : iterWeight S w (k + 1) b = exp (-w (iter S k b)) * iterWeight S w k b := by
        unfold iterWeight
        rw [sum_range_succ, ← exp_add]; congr 1; ring
      rw [e, ENNReal.ofReal_mul (exp_pos _).le, mul_assoc]
      rfl

variable {Z B : Type*} [MeasurableSpace Z] [MeasurableSpace B] {ρ : Measure Z} {Ξ : Measure B}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure Ξ] {Ψ : B → Z → Z} {R : Z → Z} {ι : B → B}
  {V : B → Z → ℝ}

/-- One step on states with a two-sided sequence of batches. Forward steps use the batch at `0`.
Backward steps are `R Ψ_{ι ω} R` with the batch at `-1`, as in the sampler. -/
def pathStep (h : Paired ρ Ξ Ψ R ι V) : (Z × (ℤ → B)) ≃ᵐ (Z × (ℤ → B)) where
  toFun p := (Ψ (p.2 0) p.1, fun k => p.2 (k + 1))
  invFun p := (R (Ψ (ι (p.2 (-1))) (R p.1)), fun k => p.2 (k - 1))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · simp [h.pair, h.flip]
    · funext k; simp
  right_inv p := by
    refine Prod.ext ?_ ?_
    · have := h.pair (ι (p.2 (-1))) (R p.1)
      rw [h.ι_invol, h.flip] at this
      simpa using this
    · funext k; simp
  measurable_toFun := by
    refine (h.measΨ.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).prodMk
      (Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_snd)
  measurable_invFun := by
    have hR := h.flipρ.measurable
    refine (hR.comp (h.measΨ.comp ((hR.comp measurable_fst).prodMk
      (h.ιΞ.measurable.comp ((measurable_pi_apply (-1)).comp measurable_snd))))).prodMk
      (Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_snd)

theorem shift_preserving (Ξ : Measure B) [IsProbabilityMeasure Ξ] :
    MeasurePreserving (fun (ω : ℤ → B) (k : ℤ) => ω (k + 1))
      (Measure.infinitePi fun _ => Ξ) (Measure.infinitePi fun _ => Ξ) := by
  refine ⟨Measurable.of_eval fun k => measurable_pi_apply _, ?_⟩
  have := Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℤ => Ξ) (Equiv.subRight (1 : ℤ))
  convert this using 2
  funext ω k
  have e := Equiv.piCongrLeft_apply_apply (fun _ : ℤ => B) (Equiv.subRight (1 : ℤ)) ω (k + 1)
  rw [MeasurableEquiv.coe_piCongrLeft]
  simpa using e.symm

/-- The path space of a sampler that satisfies `thm:exactness` gives an orbit, so that
`multinomial_invariant` and `tree_invariant` apply to it. -/
theorem path_orbit (h : Paired ρ Ξ Ψ R ι V) {κ : Type*} (p : κ → ℕ) :
    Orbit (ρ.prod (Measure.infinitePi fun _ : ℤ => Ξ)) (fun i => iter (pathStep h) (p i))
      (fun i => iterWeight (pathStep h) (fun q => V (q.2 0) q.1) (p i)) := by
  have m0 : Measurable fun q : Z × (ℤ → B) => (q.1, q.2 0) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have hw : Measurable fun q : Z × (ℤ → B) => V (q.2 0) q.1 := h.measW.comp m0
  refine orbit_of_step hw (fun g hg => ?_) p
  have hL : Measurable fun q : Z × (ℤ → B) => g (pathStep h q) *
      ENNReal.ofReal (exp (-V (q.2 0) q.1)) :=
    (hg.comp (pathStep h).measurable).mul (measurable_exp.comp hw.neg).ennreal_ofReal
  rw [lintegral_prod_symm' _ hL, lintegral_prod_symm' _ hg]
  have e : ∀ ω : ℤ → B, ∫⁻ z, g (pathStep h (z, ω)) * ENNReal.ofReal (exp (-V (ω 0) z)) ∂ρ =
      ∫⁻ z, g (z, fun k => ω (k + 1)) ∂ρ := fun ω =>
    h.cov (ω 0) (fun z => g (z, fun k => ω (k + 1)))
      (hg.comp (measurable_id.prodMk measurable_const))
  simp only [e]
  exact (shift_preserving Ξ).lintegral_comp (f := fun ω => ∫⁻ z, g (z, ω) ∂ρ)
    hg.lintegral_prod_left'

end RTS
