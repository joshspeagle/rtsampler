import RTS.LargeData.WarmUp.AnyErrorLaw
import RTS.LargeData.CostLargeData.CostLawRate

/-!
# The cost of an average when the errors have any law (paper: `thm:cost`(i))

The chain runs on `N(m, H⁻¹)`, and the errors of the score have any law with finite second moments. A state is recorded with the sum of the
centered positions so far. `HalfLaw.finite` gives finitely many halves with weights that have the same means of all functions that enter
the first and second moments of a step. One step then changes the first and second moments of the linear functions of the state and of the
sum as it does for these finitely many halves (`HalfLaw.sum_step`), and this holds after every number of steps (`HalfLaw.sum_moments`). So
the cost law `RevTCost.law` with the rate of `BigCostAnyLaw.fast` carries over (`HalfLaw.cost`).
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.NoiseLimit RTS.DampCov RTS.WarmBounds RTS.RevTCost
open RTS.NoiseCost (fn fn_meas)
open RTS.CostLinear (Fin3)
open RTS.CostStep (stpB)
open RTS.CostHalves (Within)
open scoped RealInnerProductSpace

namespace RTS.AnyError

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → E →L[ℝ] E} {v : Ω → E} {H : E →L[ℝ] E} {m : E} {h c s : ℝ}

/-- One step of the state together with the sum of the centered positions. `x.1.2` is the sum before the step. -/
noncomputable def moveS (R : Ω → E →L[ℝ] E) (v : Ω → E) (H : E →L[ℝ] E) (m : E) (h c s : ℝ) (b : Ω × Ω) (x : ((E × E) × E) × E) :
    (E × E) × E := (move R v H m h c s b (x.1.1, x.2), x.1.2 + ((move R v H m h c s b (x.1.1, x.2)).1 - m))

/-- The law of the state and of the sum after one step from the law `X`. -/
noncomputable def genS (P : Measure Ω) (R : Ω → E →L[ℝ] E) (v : Ω → E) (H : E →L[ℝ] E) (m : E) (h c s : ℝ) (X : Measure ((E × E) × E)) :
    Measure ((E × E) × E) := ((X.prod (stdGaussian E)).prod (P.prod P)).map fun q => moveS R v H m h c s q.2 q.1

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] in
/-- A linear function of the state and of the sum after a step. -/
theorem fn_moveS (b : Ω × Ω) (z : E × E) (w : E) (x : ((E × E) × E) × E) : fn m z w (moveS R v H m h c s b x) =
    lin m (z + (w, 0)) (move R v H m h c s b (x.1.1, x.2)) + ⟪w, x.1.2⟫ := by
  simp only [fn, moveS, lin, Prod.fst_add, Prod.snd_add, add_zero, inner_add_left, inner_add_right]; ring

omit [MeasurableSpace Ω] in
/-- Two laws with the same first and second moments of the linear functions of the state and of the sum still have the same ones after a
step that is a random affine map plus an independent normal vector. -/
theorem nxt_agree {B : Type*} [Fintype B] {p : B → ℝ} {st : B → ((E × E) × E) × E → (E × E) × E} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    (ms : ∀ b, Measurable (st b)) (act : ∀ b z w, ∃ z' t y, ∀ x, fn m z w (st b x) = fn m z' w x.1 + t + ⟪y, x.2⟫)
    {X X' : Measure ((E × E) × E)} (hX : Fin3 m X) (hX' : Fin3 m X')
    (e : ∀ z w, ∫ x, fn m z w x ∂X = ∫ x, fn m z w x ∂X' ∧ ∫ x, fn m z w x ^ 2 ∂X = ∫ x, fn m z w x ^ 2 ∂X') :
    Fin3 m (CostLinear.nxt p st X') ∧ ∀ z w,
      ∫ x, fn m z w x ∂CostLinear.nxt p st X = ∫ x, fn m z w x ∂CostLinear.nxt p st X' ∧
      ∫ x, fn m z w x ^ 2 ∂CostLinear.nxt p st X = ∫ x, fn m z w x ^ 2 ∂CostLinear.nxt p st X' := by
  choose z' t y act using act
  have key : ∀ {Y : Measure ((E × E) × E)}, Fin3 m Y → ∀ z w, MemLp (fn m z w) 2 (CostLinear.nxt p st Y) ∧
      ∫ x, fn m z w x ∂CostLinear.nxt p st Y = ∑ b, p b * (∫ x, fn m (z' b z w) w x ∂Y + t b z w) ∧
      ∫ x, fn m z w x ^ 2 ∂CostLinear.nxt p st Y = ∑ b, p b * (∫ x, fn m (z' b z w) w x ^ 2 ∂Y + t b z w ^ 2 + ‖y b z w‖ ^ 2 +
        2 * t b z w * ∫ x, fn m (z' b z w) w x ∂Y) := fun {Y} hY z w => by
    have := hY.1
    have q := fun b => CostLinear.sqsum (hY.2 (z' b z w) w) (t b z w) (y b z w)
    have I1 := CostLinear.int_nxt p0 ms (fn_meas (m := m) z w) (X := Y) fun b => by
      simp only [act]; exact (q b).1.integrable one_le_two
    have I2 := CostLinear.int_nxt p0 ms ((fn_meas (m := m) z w).pow_const 2) (X := Y) fun b => by
      simp only [act]; exact (q b).1.integrable_sq
    refine ⟨(memLp_two_iff_integrable_sq (fn_meas z w).aestronglyMeasurable).mpr I2.1, I1.2.trans ?_, I2.2.trans ?_⟩
    · simp only [act, fun b => (q b).2.1]
    · simp only [act, fun b => (q b).2.2]
  refine ⟨⟨⟨?_⟩, fun z w => (key hX' z w).1⟩, fun z w => ⟨?_, ?_⟩⟩
  · have := hX'.1
    have fin : ∀ b, IsProbabilityMeasure ((X'.prod (stdGaussian E)).map (st b)) := fun b =>
      (Measure.isProbabilityMeasure_map_iff (ms b).aemeasurable).mpr inferInstance
    simp only [CostLinear.nxt, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => p0 b, p1, ENNReal.ofReal_one]
  · rw [(key hX z w).2.1, (key hX' z w).2.1]; simp only [(e _ _).1]
  · rw [(key hX z w).2.2, (key hX' z w).2.2]; simp only [(e _ _).1, (e _ _).2]

namespace HalfLaw
variable (T : HalfLaw P R v h)
include T

theorem moveS_measurable : Measurable fun q : (((E × E) × E) × E) × (Ω × Ω) => moveS R v H m h c s q.2 q.1 := by
  have k := T.move_measurable (H := H) (m := m) (c := c) (s := s)
  have mf : Measurable fun q : (((E × E) × E) × E) × (Ω × Ω) => ((q.1.1.1, q.1.2), q.2) := by fun_prop
  unfold moveS
  generalize move R v H m h c s = g at k ⊢
  have k' := k.comp mf
  exact k'.prodMk ((by fun_prop : Measurable fun q : (((E × E) × E) × E) × (Ω × Ω) => q.1.1.2).add (k'.fst.sub_const m))

theorem moveS_measurable₂ (b : Ω × Ω) : Measurable (moveS R v H m h c s b) := by
  have mM := T.moveS_measurable (H := H) (m := m) (c := c) (s := s)
  have mf : Measurable fun x : ((E × E) × E) × E => (x, b) := by fun_prop
  generalize moveS R v H m h c s = g at mM ⊢
  exact mM.comp mf

theorem fn_memLp (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) {X : Measure ((E × E) × E)} (hX : Fin3 m X) (z : E × E) (w : E) :
    MemLp (fun q : (((E × E) × E) × E) × (Ω × Ω) => fn m z w (moveS R v H m h c s q.2 q.1)) 2 ((X.prod (stdGaussian E)).prod (P.prod P)) ∧
    ∀ b, MemLp (fun x : ((E × E) × E) × E => fn m z w (moveS R v H m h c s b x)) 2 (X.prod (stdGaussian E)) := by
  have := T.prob
  have := hX.1
  have pf : MeasurePreserving Prod.fst X (X.map Prod.fst) := measurable_fst.measurePreserving X
  have f2 : Fin2 m (X.map Prod.fst) := ⟨(Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hX.1, fun z =>
    (memLp_map_measure_iff (lin_meas z).aestronglyMeasurable measurable_fst.aemeasurable).mpr (by
      have e : fn m z 0 = lin m z ∘ Prod.fst := funext fun x => by simp [fn]
      exact e ▸ hX.2 z 0)⟩
  have := f2.1
  have p1 := pf.prod (MeasurePreserving.id (stdGaussian E))
  have p2 := p1.prod (MeasurePreserving.id (P.prod P))
  have S : MemLp (fun x : (E × E) × E => ⟪w, x.2⟫) 2 X := by
    have e : fn m 0 w = fun x : (E × E) × E => ⟪w, x.2⟫ := funext fun x => by simp [fn, lin]
    exact e ▸ hX.2 0 w
  obtain ⟨a, b⟩ := T.move_memLp (c := c) (s := s) sH f2 (z + (w, 0))
  simp only [fn_moveS]
  exact ⟨(a.comp_measurePreserving p2).add ((S.comp_fst (stdGaussian E)).comp_fst (P.prod P)), fun d =>
    ((b d).comp_measurePreserving p1).add (S.comp_fst (stdGaussian E))⟩

/-- **One step has the same first and second moments** with the finitely many halves `a i` and the weights `μ i`. -/
theorem sum_step (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) {n : ℕ} {μ : Fin n → ℝ} {a : Fin n → Ω} (p0 : ∀ i, 0 ≤ μ i)
    (hQ : ∀ f ∈ Qc (fun a => cutm (3 / 2) (R a)) v * Qc (fun a => cutm (3 / 2) (R a)) v, ∑ i, μ i * f (a i) = ∫ ω, f ω ∂P)
    {X : Measure ((E × E) × E)} (hX : Fin3 m X) : Fin3 m (genS P R v H m h c s X) ∧ ∀ z w,
      ∫ x, fn m z w x ∂genS P R v H m h c s X =
        ∫ x, fn m z w x ∂CostLinear.nxt (pp μ) (fun b : Fin n × Fin n => moveS R v H m h c s (a b.1, a b.2)) X ∧
      ∫ x, fn m z w x ^ 2 ∂genS P R v H m h c s X =
        ∫ x, fn m z w x ^ 2 ∂CostLinear.nxt (pp μ) (fun b : Fin n × Fin n => moveS R v H m h c s (a b.1, a b.2)) X := by
  have := T.prob
  have := hX.1
  have mM := T.moveS_measurable (H := H) (m := m) (c := c) (s := s)
  have mb : ∀ b, Measurable (moveS R v H m h c s b) := T.moveS_measurable₂
  have ml := fun z w => T.fn_memLp (c := c) (s := s) sH hX z w
  -- the functions of one half
  have cons : ∀ t : ℝ, (fun _ : Ω => t) ∈ Qc (fun a => cutm (3 / 2) (R a)) v := fun t => Submodule.mem_sup_right (by
    have := mem_aff (X := v) 0 t; simpa using this)
  have mem : ∀ z w x, (∀ y, (fun u => fn m z w (moveS R v H m h c s (u, y) x)) ∈ Qc (fun a => cutm (3 / 2) (R a)) v) ∧
      ∀ u, (fun y => fn m z w (moveS R v H m h c s (u, y) x)) ∈ Qc (fun a => cutm (3 / 2) (R a)) v := fun z w x => by
    simp only [fn_moveS]
    obtain ⟨k1, k2⟩ := move_mem (R := R) (v := v) (m := m) (h := h) (c := c) (s := s) sH (z + (w, 0)) (x.1.1, x.2)
    exact ⟨fun y => Submodule.add_mem _ (k1 y) (cons _), fun u => Submodule.add_mem _ (k2 u) (cons _)⟩
  have one : (1 : Ω → ℝ) ∈ Qc (fun a => cutm (3 / 2) (R a)) v := Submodule.mem_sup_right one_mem_aff
  -- the mean of a function of a linear function
  have main : ∀ z w {f : ℝ → ℝ}, Measurable f →
      Integrable (fun q : (((E × E) × E) × E) × (Ω × Ω) => f (fn m z w (moveS R v H m h c s q.2 q.1)))
        ((X.prod (stdGaussian E)).prod (P.prod P)) →
      (∀ b, Integrable (fun x => f (fn m z w (moveS R v H m h c s b x))) (X.prod (stdGaussian E))) →
      (∀ g ∈ Qc (fun a => cutm (3 / 2) (R a)) v, (fun x => f (g x)) ∈ Qc (fun a => cutm (3 / 2) (R a)) v *
        Qc (fun a => cutm (3 / 2) (R a)) v) →
      ∫ x, f (fn m z w x) ∂genS P R v H m h c s X =
        ∫ x, f (fn m z w x) ∂CostLinear.nxt (pp μ) (fun b : Fin n × Fin n => moveS R v H m h c s (a b.1, a b.2)) X :=
      fun z w f mf i1 i2 hf => by
    have r := (CostLinear.int_nxt (p := pp μ) (st := fun b : Fin n × Fin n => moveS R v H m h c s (a b.1, a b.2)) (X := X)
      (f := fun x => f (fn m z w x)) (fun b => mul_nonneg (p0 _) (p0 _)) (fun b => mb _) (mf.comp (fn_meas z w)) fun b => i2 _).2
    have l := joint_sum (fun g hg => T.integrable_sq hg) hQ (G := fun x b => f (fn m z w (moveS R v H m h c s b x))) i1 i2
      (fun x y => hf _ ((mem z w x).1 y)) fun x u => hf _ ((mem z w x).2 u)
    exact (integral_map mM.aemeasurable (mf.comp (fn_meas z w)).aestronglyMeasurable).trans (l.trans r.symm)
  refine ⟨⟨(Measure.isProbabilityMeasure_map_iff mM.aemeasurable).mpr inferInstance, fun z w =>
    (memLp_map_measure_iff (fn_meas z w).aestronglyMeasurable mM.aemeasurable).mpr (ml z w).1⟩, fun z w => ⟨?_, ?_⟩⟩
  · exact main z w (f := id) measurable_id ((ml z w).1.integrable one_le_two) (fun b => ((ml z w).2 b).integrable one_le_two) fun g hg => by
      have := Submodule.mul_mem_mul hg one; rwa [mul_one] at this
  · exact main z w (f := fun t => t ^ 2) (by fun_prop) (ml z w).1.integrable_sq (fun b => ((ml z w).2 b).integrable_sq) fun g hg => by
      have := Submodule.mul_mem_mul hg hg
      convert this using 1; funext x; exact sq _

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] T in
/-- A step of the state and of the sum acts on their linear functions by an affine map, and adds a normal number. -/
theorem fn_act (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (b : Ω × Ω) (z : E × E) (w : E) : ∃ z' t, ∀ x : ((E × E) × E) × E,
    fn m z w (moveS R v H m h c s b x) = fn m z' w x.1 + t + ⟪s • z.2, x.2⟫ := by
  obtain ⟨y, hy⟩ : ∃ y, y = z + (w, 0) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (y.1 - h • H (ee h c y), (h / 2) • (y.1 - h • H (ee h c y))) := ⟨_, rfl⟩
  have e2 : y.2 = z.2 := by rw [hy]; simp
  refine ⟨u + (0, Kd (cutm (3 / 2) (R b.1)) (cutm (3 / 2) (R b.2)) (ee h c y)), h * ⟪ee h c y, (1 / 2 : ℝ) • (v b.1 + v b.2)⟫,
    fun x => ?_⟩
  rw [fn_moveS, ← hy, lin_move sH, ← hu, e2, ← Kd_sym]
  simp only [fn, lin, Prod.fst_add, Prod.snd_add, add_zero, inner_add_left]; ring

/-- **The second moments after every step** are those of the chain with finitely many halves. -/
theorem sum_moments (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) {n : ℕ} {μ : Fin n → ℝ} {a : Fin n → Ω}
    (F : Half μ (fun i => R (a i)) (fun i => v (a i)) h)
    (hQ : ∀ f ∈ Qc (fun a => cutm (3 / 2) (R a)) v * Qc (fun a => cutm (3 / 2) (R a)) v, ∑ i, μ i * f (a i) = ∫ ω, f ω ∂P)
    {X : Measure ((E × E) × E)} (hX : Fin3 m X) (k : ℕ) : ∀ z w, ∫ x, fn m z w x ^ 2 ∂(genS P R v H m h c s)^[k] X =
        ∫ x, fn m z w x ^ 2 ∂CostHalves.sums false μ (fun i => R (a i)) (fun i => v (a i)) (3 / 2) H m h c s X k := by
  have e' : (fun b : Fin n × Fin n => stpB false H
      (Ks (fun b : Fin n × Fin n => cutm (3 / 2) (R (a b.1))) (fun b => cutm (3 / 2) (R (a b.2))) b) m h c s (nv (fun i => v (a i)) b)) =
      fun b : Fin n × Fin n => moveS R v H m h c s (a b.1, a b.2) := by
    funext b x
    simp only [stpB, Bool.false_eq_true, if_false, moveS]; rfl
  simp only [CostHalves.sums]
  rw [e']
  have p1 : ∑ b : Fin n × Fin n, pp μ b = 1 := by simp only [pp, Fintype.sum_prod_type, ← mul_sum, F.p1, mul_one]
  have ag := fun {X X' : Measure ((E × E) × E)} (hX : Fin3 m X) (hX' : Fin3 m X') => nxt_agree (m := m) (p := pp μ)
    (st := fun b : Fin n × Fin n => moveS R v H m h c s (a b.1, a b.2)) (fun b => mul_nonneg (F.p0 _) (F.p0 _)) p1
    (fun b => T.moveS_measurable₂ _) (fun b z w => by
      obtain ⟨z', t, q⟩ := fn_act (R := R) (v := v) (h := h) (m := m) (c := c) (s := s) sH (a b.1, a b.2) z w
      exact ⟨z', t, _, q⟩) hX hX'
  suffices Fin3 m (CostLinear.law (pp μ) (fun b : Fin n × Fin n => moveS R v H m h c s (a b.1, a b.2)) X k) ∧
      Fin3 m ((genS P R v H m h c s)^[k] X) ∧ ∀ z w,
      ∫ x, fn m z w x ∂(genS P R v H m h c s)^[k] X =
        ∫ x, fn m z w x ∂CostLinear.law (pp μ) (fun b : Fin n × Fin n => moveS R v H m h c s (a b.1, a b.2)) X k ∧
      ∫ x, fn m z w x ^ 2 ∂(genS P R v H m h c s)^[k] X =
        ∫ x, fn m z w x ^ 2 ∂CostLinear.law (pp μ) (fun b : Fin n × Fin n => moveS R v H m h c s (a b.1, a b.2)) X k from
    fun z w => (this.2.2 z w).2
  induction k with
  | zero => exact ⟨hX, hX, fun z w => ⟨rfl, rfl⟩⟩
  | succ k ih =>
    obtain ⟨f1, f2, e⟩ := ih
    rw [CostLinear.law_succ, Function.iterate_succ_apply']
    obtain ⟨g1, g2⟩ := ag f2 f1 e
    obtain ⟨o1, o2⟩ := T.sum_step (c := c) (s := s) sH F.p0 hQ f2
    exact ⟨g1, o1, fun z w => ⟨(o2 z w).1.trans (g2 z w).1, (o2 z w).2.trans (g2 z w).2⟩⟩

/-- **The cost law for errors with any law.** The number `z` bounds the mean of the estimate from one half, `g` bounds `h² H`, and `l` is an
excess of the estimate over the cap `3/2`. `C` is the covariance of the error of the mean of a batch times the number `B` of its
estimates. From every start with finite second moments the second moment of the sum of `k` centered positions, in units of the variance of
the target and times `B / k`, tends to `κ u` with an error of `K / k`. -/
theorem cost (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) {γ z g r f β B : ℝ} (h0 : 0 < h) (hγ : 0 < γ)
    (z0 : 0 ≤ z) (g0 : 0 < g) (q3 : 19 / 16 * z + g ≤ 3) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
    (hz : ∀ e, ∫ a, ⟪R a e, e⟫ ∂P ≤ z * ‖e‖ ^ 2) {l : Ω → ℝ} (il : Integrable l P) (l0 : ∀ a, 0 ≤ l a)
    (hl : ∀ a x, ⟪R a x, x⟫ ≤ (3 / 2 + l a) * ‖x‖ ^ 2) (hr : ∫ a, l a ∂P ≤ r * tanh (γ * h / 2))
    (hf : fac z g r ≤ f) (hβ : β ≤ uu z g ^ 2) (B0 : 0 < B) {C : E →L[ℝ] E}
    (hC : ∀ e, ⟪C e, e⟫ = B * ∫ b, ⟪e, (1 / 2 : ℝ) • (v b.1 + v b.2)⟫ ^ 2 ∂P.prod P) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ κ : E → ℝ, (∀ X : Measure (E × E), Fin2 m X → ∀ u, u ≠ 0 → ∃ K, 0 ≤ K ∧ ∀ k : ℕ, 0 < k →
        |k * B * (∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂(genS P R v H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)))^[k] (X.prod (Measure.dirac 0))) /
          ⟪u, I u⟫ - κ u| ≤ K / k) ∧
      Within C H I (4 * B / h ^ 2 * tanh (γ * h / 2)) f β κ := by
  have := T.prob
  -- finitely many halves with the same means
  let φ : E → (E →L[ℝ] E) →ₗ[ℝ] ℝ := fun e =>
    { toFun := fun D => ⟪D e, e⟫
      map_add' := fun D D' => by simp only [_root_.add_apply, inner_add_left]
      map_smul' := fun r D => by simp only [_root_.smul_apply, real_inner_smul_left, RingHom.id_apply, smul_eq_mul] }
  obtain ⟨n, μ, a, F, hM, hQ⟩ := T.finite (M := aff R ⊔ Submodule.span ℝ {l}) (aff_fg.sup (Submodule.fg_span_singleton l)) (fun f hf => by
    obtain ⟨f₁, h₁, f₂, h₂, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp h₂
    exact (T.integrable_aff h₁).add (il.const_mul t)) le_sup_left
  have hR : ∀ e, ∑ i, μ i * ⟪R (a i) e, e⟫ = ∫ a, ⟪R a e, e⟫ ∂P := fun e => by
    have := hM _ (Submodule.mem_sup_left (mem_aff (X := R) (φ e) 0)); simp only [add_zero] at this; exact this
  have hL := hM l (Submodule.mem_sup_right (Submodule.mem_span_singleton_self l))
  have hv : ∀ e, ∑ b, pp μ b * ⟪e, nv (fun i => v (a i)) b⟫ ^ 2 = ∫ b, ⟪e, (1 / 2 : ℝ) • (v b.1 + v b.2)⟫ ^ 2 ∂P.prod P := fun e => by
    have cv : ∀ y, (fun x => ⟪e, (1 / 2 : ℝ) • (v x + v y)⟫) ∈ Qc (fun a => cutm (3 / 2) (R a)) v := fun y => Submodule.mem_sup_right (by
      have := mem_aff (X := v) ((1 / 2 : ℝ) • (innerSL ℝ e).toLinearMap) (1 / 2 * ⟪e, v y⟫)
      convert this using 1; funext x
      simp only [inner_smul_right, inner_add_right, LinearMap.smul_apply, smul_eq_mul]
      change _ = 1 / 2 * ⟪e, v x⟫ + _; ring)
    have i : MemLp (fun b : Ω × Ω => ⟪e, (1 / 2 : ℝ) • (v b.1 + v b.2)⟫) 2 (P.prod P) :=
      (((T.lv.comp_fst P).add (T.lv.comp_snd P)).const_smul (1 / 2 : ℝ)).const_inner e
    refine (pair_sum (fun g hg => T.integrable_sq hg) hQ i.integrable_sq (fun y => ?_) fun x => ?_).symm
    · convert Submodule.mul_mem_mul (cv y) (cv y) using 1; funext x; exact sq _
    · have := Submodule.mul_mem_mul (cv x) (cv x)
      convert this using 1; funext y; simp only [add_comm (v x)]; exact sq _
  obtain ⟨I, HI, κ, lim, W⟩ := RevTCost.law (m := m) (B := B) F sH posH h0 hγ z0 g0 q3 hH (fun e => by rw [hR]; exact hz e)
    (l := fun i => l (a i)) (fun i => l0 _) (fun i x => hl _ x) (by rw [hL]; exact hr) hf hβ B0 (fun e => by rw [hC, hv])
  have fast := BigCostAnyLaw.fast (m := m) F sH posH HI h0 hγ z0 g0 q3 hH
    (fun e => (F.below e).trans (by rw [hR]; exact hz e)) B0 lim
  refine ⟨I, HI, κ false, fun X hX u hu => ?_, W false⟩
  obtain ⟨K, K0, hK⟩ := fast false X hX u hu
  have mom := T.sum_moments (m := m) (c := exp (-γ * h)) (s := √(1 - exp (-2 * γ * h))) sH F hQ (CostRule.start hX)
  refine ⟨K, K0, fun k k0 => ?_⟩
  have e : ∀ Y : Measure ((E × E) × E), ∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂Y = ∫ x, fn m 0 ((k : ℝ)⁻¹ • u) x ^ 2 ∂Y := fun Y => by
    simp only [fn, lin, Prod.fst_zero, Prod.snd_zero, inner_zero_left, add_zero, zero_add, real_inner_smul_left, real_inner_smul_right]
  have hk := (hK k k0).2
  rw [e] at hk ⊢
  rw [mom k]
  exact hk

end HalfLaw
end RTS.AnyError
