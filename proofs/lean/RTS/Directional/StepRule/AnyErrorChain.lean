import RTS.Directional.StepRule.AnyErrorMoments

/-!
# The first and second moments of the chain when the errors have any law (paper: `thm:rule`, `thm:automatic`)

`gen P R v H m h c s` maps the law of the state to the law after one step of the algorithm on `N(m, H⁻¹)`, for two independent halves with
the law `P`. Suppose that finitely many halves `a i` with weights `μ i` have the means of `HalfLaw.finite`. Then one step changes the first
and second moments of the linear functions of `(x - m, v)` as it does for the chain with these finitely many halves. This holds after every
number of steps (`HalfLaw.moments`), so the bounds for finitely many values carry over.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.NoiseLimit RTS.DampCov
open scoped RealInnerProductSpace

namespace RTS.AnyError

section chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → E →L[ℝ] E} {v : Ω → E} {H : E →L[ℝ] E} {m : E} {h c s : ℝ}

/-- One step from the state `w.1` with the refresh vector `w.2` and the halves `b`. -/
noncomputable def move (R : Ω → E →L[ℝ] E) (v : Ω → E) (H : E →L[ℝ] E) (m : E) (h c s : ℝ) (b : Ω × Ω) (w : (E × E) × E) : E × E :=
  stp H m h c s (Kd (cutm (3 / 2) (R b.1)) (cutm (3 / 2) (R b.2))) ((1 / 2 : ℝ) • (v b.1 + v b.2)) w

/-- The law after one step from the law `X`, for halves with any law `P`. -/
noncomputable def gen (P : Measure Ω) (R : Ω → E →L[ℝ] E) (v : Ω → E) (H : E →L[ℝ] E) (m : E) (h c s : ℝ) (X : Measure (E × E)) :
    Measure (E × E) := ((X.prod (stdGaussian E)).prod (P.prod P)).map fun q => move R v H m h c s q.2 q.1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A linear function of the state after a step. -/
theorem lin_stp (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (k : E →L[ℝ] E) (n : E) (z : E × E) (w : (E × E) × E) : lin m z (stp H m h c s k n w) =
    lin m (z.1 - h • H (ee h c z), (h / 2) • (z.1 - h • H (ee h c z))) w.1 + ⟪s • z.2, w.2⟫ + (⟪ee h c z, k w.1.2⟫ + h * ⟪ee h c z, n⟫) :=
        by
  obtain ⟨⟨x, u⟩, ξ⟩ := w
  obtain ⟨e, he⟩ : ∃ e, e = ee h c z := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = x + (h / 2) • u - m := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = k u + h • (-H d + n) := ⟨_, rfl⟩
  have e1 : x - m + (h / 2) • u = d := by rw [hd]; abel
  have e2 : x + (h / 2) • u + (h / 2) • g - m = d + (h / 2) • g := by rw [hd]; abel
  have l : lin m z (stp H m h c s k n ((x, u), ξ)) = ⟪z.1, d⟫ + ⟪e, g⟫ + s * ⟪z.2, ξ⟫ := by
    simp only [lin, stp]
    rw [← hd, ← hg, e2, he, ee]
    simp only [inner_add_right, inner_add_left, real_inner_smul_left, real_inner_smul_right]; ring
  have r : lin m (z.1 - h • H e, (h / 2) • (z.1 - h • H e)) (x, u) = ⟪z.1, d⟫ - h * ⟪e, H d⟫ := by
    simp only [lin]
    rw [real_inner_smul_left, ← real_inner_smul_right, ← inner_add_right, e1, inner_sub_left, real_inner_smul_left, sH]
  rw [l, ← he, r, hg]
  simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left, inner_neg_right]; ring

omit [BorelSpace E] in
/-- The velocity has finite second moments. -/
theorem velocity_memLp {X : Measure (E × E)} (hX : Fin2 m X) : MemLp (fun w : E × E => w.2) 2 X := by
  have e : (fun w : E × E => w.2) = fun w => ∑ i, ⟪stdOrthonormalBasis ℝ E i, w.2⟫ • stdOrthonormalBasis ℝ E i :=
    funext fun w => ((stdOrthonormalBasis ℝ E).sum_repr' w.2).symm
  rw [e]
  refine memLp_finsetSum _ fun i _ => (ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ E i)).comp_memLp' ?_
  have e : lin m (0, stdOrthonormalBasis ℝ E i) = fun w : E × E => ⟪stdOrthonormalBasis ℝ E i, w.2⟫ := funext fun w => by simp [lin]
  exact e ▸ hX.2 (0, stdOrthonormalBasis ℝ E i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] in
theorem lin_move [FiniteDimensional ℝ E] (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (b : Ω × Ω) (z : E × E) (w : (E × E) × E) :
    lin m z (move R v H m h c s b w) = lin m (z.1 - h • H (ee h c z), (h / 2) • (z.1 - h • H (ee h c z))) w.1 + ⟪s • z.2, w.2⟫ +
      (⟪ee h c z, Kd (cutm (3 / 2) (R b.1)) (cutm (3 / 2) (R b.2)) w.1.2⟫ + h * ⟪ee h c z, (1 / 2 : ℝ) • (v b.1 + v b.2)⟫) :=
  lin_stp sH _ _ z w

omit [MeasurableSpace Ω] in
/-- The mean of a function after a step of a chain with finitely many batches. -/
theorem nxt_mean {B : Type*} [Fintype B] {p : B → ℝ} {K : B → E →L[ℝ] E} {n : B → E} (p0 : ∀ b, 0 ≤ p b) {X : Measure (E × E)}
    {f : E × E → ℝ} (mf : Measurable f) (i : ∀ b, Integrable (fun w => f (stp H m h c s (K b) (n b) w)) (X.prod (stdGaussian E))) :
    ∫ w, f w ∂nxt p K H n m h c s X = ∑ b, p b * ∫ w, f (stp H m h c s (K b) (n b) w) ∂X.prod (stdGaussian E) := by
  have pm : ∀ b, Measurable (stp H m h c s (K b) (n b)) := fun b => stp_meas _ _
  rw [nxt, integral_finsetSum_measure fun b _ =>
    ((integrable_map_measure mf.aestronglyMeasurable (pm b).aemeasurable).mpr (i b)).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_smul_measure, integral_map (pm b).aemeasurable mf.aestronglyMeasurable, ENNReal.toReal_ofReal (p0 b), smul_eq_mul]

namespace HalfLaw

variable (T : HalfLaw P R v h)
include T

/-- The damped velocity is a measurable function of the halves and of the velocity. -/
theorem kick_measurable {α : Type*} [MeasurableSpace α] {a b : α → Ω} {u : α → E} (ha : Measurable a) (hb : Measurable b)
    (hu : Measurable u) : Measurable fun q => Kd (cutm (3 / 2) (R (a q))) (cutm (3 / 2) (R (b q))) (u q) := by
  have ap : ∀ {A : α → E →L[ℝ] E} {w : α → E}, Measurable A → Measurable w → Measurable fun q => A q (w q) := fun hA hw =>
    (isBoundedBilinearMap_apply.continuous.measurable).comp (hA.prodMk hw)
  have c1 := T.mC.comp ha
  have c2 := T.mC.comp hb
  simp only [Kd_apply]
  exact (hu.sub (((ap c1 hu).add (ap c2 hu)).const_smul _)).sub ((((ap c1 (ap c1 hu)).sub (ap c1 (ap c2 hu))).sub
    ((ap c2 (ap c1 hu)).sub (ap c2 (ap c2 hu)))).const_smul _)

theorem move_measurable : Measurable fun q : ((E × E) × E) × (Ω × Ω) => move R v H m h c s q.2 q.1 := by
  have n1 : Measurable fun q : ((E × E) × E) × (Ω × Ω) => v q.2.1 := T.mv.comp (by fun_prop)
  have n2 : Measurable fun q : ((E × E) × E) × (Ω × Ω) => v q.2.2 := T.mv.comp (by fun_prop)
  have y0 : Measurable fun q : ((E × E) × E) × (Ω × Ω) => q.1.1.1 + (h / 2) • q.1.1.2 := by fun_prop
  have k : Measurable fun q : ((E × E) × E) × (Ω × Ω) => Kd (cutm (3 / 2) (R q.2.1)) (cutm (3 / 2) (R q.2.2)) q.1.1.2 +
      h • (-H (q.1.1.1 + (h / 2) • q.1.1.2 - m) + (1 / 2 : ℝ) • (v q.2.1 + v q.2.2)) :=
    (T.kick_measurable (by fun_prop) (by fun_prop) (by fun_prop)).add
      (((H.measurable.comp (y0.sub_const m)).neg.add ((n1.add n2).const_smul _)).const_smul _)
  exact (y0.add (k.const_smul _)).prodMk ((k.const_smul c).add (measurable_fst.snd.const_smul s))

theorem move_memLp (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) {X : Measure (E × E)} (hX : Fin2 m X) (z : E × E) :
    MemLp (fun q : ((E × E) × E) × (Ω × Ω) => lin m z (move R v H m h c s q.2 q.1)) 2 ((X.prod (stdGaussian E)).prod (P.prod P)) ∧
    ∀ b, MemLp (fun w : (E × E) × E => lin m z (move R v H m h c s b w)) 2 (X.prod (stdGaussian E)) := by
  have := T.prob
  have := hX.1
  obtain ⟨z', hz⟩ : ∃ z', z' = (z.1 - h • H (ee h c z), (h / 2) • (z.1 - h • H (ee h c z))) := ⟨_, rfl⟩
  have a : MemLp (fun w : (E × E) × E => lin m z' w.1 + ⟪s • z.2, w.2⟫) 2 (X.prod (stdGaussian E)) :=
    ((hX.2 z').comp_fst _).add ((gm (s • z.2)).1.comp_snd _)
  have u : MemLp (fun w : (E × E) × E => w.1.2) 2 (X.prod (stdGaussian E)) := (velocity_memLp hX).comp_fst _
  have bd : ∀ b : Ω × Ω, ∀ x : E, ‖⟪ee h c z, Kd (cutm (3 / 2) (R b.1)) (cutm (3 / 2) (R b.2)) x⟫‖ ≤ ‖ee h c z‖ * 3 * ‖x‖ := fun b x => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Kd _ _).le_of_opNorm_le (Kd_norm (T.cap _) (T.cap _)) x) (norm_nonneg _)
  have me : ∀ b : Ω × Ω, Measurable fun w : (E × E) × E => ⟪ee h c z, Kd (cutm (3 / 2) (R b.1)) (cutm (3 / 2) (R b.2)) w.1.2⟫ := fun b => by
    fun_prop
  constructor
  · have n : MemLp (fun q : ((E × E) × E) × (Ω × Ω) => h * ⟪ee h c z, (1 / 2 : ℝ) • (v q.2.1 + v q.2.2)⟫) 2
      ((X.prod (stdGaussian E)).prod (P.prod P)) :=
      ((((T.lv.comp_fst P).add (T.lv.comp_snd P)).const_smul (1 / 2 : ℝ)).const_inner (ee h c z)).const_mul h |>.comp_snd _
    have g : MemLp (fun q : ((E × E) × E) × (Ω × Ω) => ⟪ee h c z, Kd (cutm (3 / 2) (R q.2.1)) (cutm (3 / 2) (R q.2.2)) q.1.1.2⟫) 2
        ((X.prod (stdGaussian E)).prod (P.prod P)) :=
      (u.comp_fst (P.prod P)).of_le_mul (c := ‖ee h c z‖ * 3)
        (measurable_const.inner (T.kick_measurable (by fun_prop) (by fun_prop) (by fun_prop))).aestronglyMeasurable
        (.of_forall fun q => bd q.2 _)
    refine ((a.comp_fst (P.prod P)).add (g.add n)).ae_eq (.of_forall fun q => ?_)
    beta_reduce; rw [lin_move sH, ← hz]; rfl
  · refine fun b => (a.add ((u.of_le_mul (c := ‖ee h c z‖ * 3) (me b).aestronglyMeasurable (.of_forall fun w => bd b _)).add
      (memLp_const (h * ⟪ee h c z, (1 / 2 : ℝ) • (v b.1 + v b.2)⟫)))).ae_eq (.of_forall fun w => ?_)
    beta_reduce; rw [lin_move sH, ← hz]; rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] T in
/-- A linear function of the new state is a function of `Qc` of each half. -/
theorem move_mem (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (z : E × E) (w : (E × E) × E) :
    (∀ y, (fun x => lin m z (move R v H m h c s (x, y) w)) ∈ Qc (fun a => cutm (3 / 2) (R a)) v) ∧
    ∀ x, (fun y => lin m z (move R v H m h c s (x, y) w)) ∈ Qc (fun a => cutm (3 / 2) (R a)) v := by
  constructor
  · intro y
    convert kick_mem (C := fun a => cutm (3 / 2) (R a)) (v := v) (cutm (3 / 2) (R y)) (v y) (ee h c z) w.1.2 h _ using 1
    funext x
    rw [lin_move sH, add_comm]
  · intro x
    convert kick_mem (C := fun a => cutm (3 / 2) (R a)) (v := v) (cutm (3 / 2) (R x)) (v x) (ee h c z) w.1.2 h _ using 1
    funext y
    rw [lin_move sH, Kd_comm, add_comm (v (x, y).1), add_comm]

omit T in
/-- The mean over a random vector and two independent halves. -/
theorem joint_sum [IsProbabilityMeasure P] {W : Submodule ℝ (Ω → ℝ)} (iW : ∀ f ∈ W, Integrable f P) {n : ℕ} {μ : Fin n → ℝ} {a : Fin n → Ω}
    (hW : ∀ f ∈ W, ∑ i, μ i * f (a i) = ∫ ω, f ω ∂P) {S : Type*} [MeasurableSpace S] {N : Measure S} [SFinite N] {G : S → Ω × Ω → ℝ}
    (i1 : Integrable (fun q : S × (Ω × Ω) => G q.1 q.2) (N.prod (P.prod P))) (i2 : ∀ b, Integrable (fun w => G w b) N)
    (h1 : ∀ w y, (fun x => G w (x, y)) ∈ W) (h2 : ∀ w x, (fun y => G w (x, y)) ∈ W) :
    ∫ q, G q.1 q.2 ∂N.prod (P.prod P) = ∑ b : Fin n × Fin n, pp μ b * ∫ w, G w (a b.1, a b.2) ∂N := by
  rw [integral_prod _ i1, integral_congr_ae (i1.prod_right_ae.mono fun w iw => pair_sum iW hW iw (h1 w) (h2 w)),
    integral_finsetSum _ fun b _ => (i2 _).const_mul _]
  exact sum_congr rfl fun b _ => integral_const_mul _ _

/-- The mean of a function `f` of a linear function of the new state, if `f` maps `Qc` to products of two functions of `Qc`. -/
theorem one_mean (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) {n : ℕ} {μ : Fin n → ℝ} {a : Fin n → Ω} (p0 : ∀ i, 0 ≤ μ i)
    (hQ : ∀ f ∈ Qc (fun a => cutm (3 / 2) (R a)) v * Qc (fun a => cutm (3 / 2) (R a)) v, ∑ i, μ i * f (a i) = ∫ ω, f ω ∂P)
    {X : Measure (E × E)} (hX : Fin2 m X) (z : E × E) {f : ℝ → ℝ} (mf : Measurable f)
    (i1 : Integrable (fun q : ((E × E) × E) × (Ω × Ω) => f (lin m z (move R v H m h c s q.2 q.1)))
        ((X.prod (stdGaussian E)).prod (P.prod P)))
    (i2 : ∀ b, Integrable (fun w => f (lin m z (move R v H m h c s b w))) (X.prod (stdGaussian E)))
    (hf : ∀ g ∈ Qc (fun a => cutm (3 / 2) (R a)) v, (fun x => f (g x)) ∈ Qc (fun a => cutm (3 / 2) (R a)) v *
        Qc (fun a => cutm (3 / 2) (R a)) v) :
    ∫ w, f (lin m z w) ∂gen P R v H m h c s X = ∫ w, f (lin m z w) ∂nxt (pp μ) (Ks (fun b : Fin n × Fin n => cutm (3 / 2) (R (a b.1)))
      fun b => cutm (3 / 2) (R (a b.2))) H (nv fun i => v (a i)) m h c s X := by
  have := T.prob
  have := hX.1
  have r := nxt_mean (H := H) (m := m) (h := h) (c := c) (s := s) (X := X) (f := fun w => f (lin m z w)) (p := pp μ)
    (K := Ks (fun b : Fin n × Fin n => cutm (3 / 2) (R (a b.1))) fun b => cutm (3 / 2) (R (a b.2))) (n := nv fun i => v (a i))
    (fun b => mul_nonneg (p0 _) (p0 _)) (mf.comp (lin_meas z)) fun b => i2 (a b.1, a b.2)
  have l := joint_sum (fun g hg => T.integrable_sq hg) hQ (G := fun w b => f (lin m z (move R v H m h c s b w))) i1 i2
    (fun w y => hf _ ((move_mem sH z w).1 y)) fun w x => hf _ ((move_mem sH z w).2 x)
  have g := integral_map (μ := (X.prod (stdGaussian E)).prod (P.prod P)) (f := fun w => f (lin m z w))
    (T.move_measurable (H := H) (m := m) (c := c) (s := s)).aemeasurable (mf.comp (lin_meas z)).aestronglyMeasurable
  exact g.trans (l.trans r.symm)

/-- **One step has the same first and second moments** with the finitely many halves `a i` and the weights `μ i`. -/
theorem one_step (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) {n : ℕ} {μ : Fin n → ℝ} {a : Fin n → Ω} (p0 : ∀ i, 0 ≤ μ i)
    (hQ : ∀ f ∈ Qc (fun a => cutm (3 / 2) (R a)) v * Qc (fun a => cutm (3 / 2) (R a)) v, ∑ i, μ i * f (a i) = ∫ ω, f ω ∂P)
    {X : Measure (E × E)} (hX : Fin2 m X) :
    Fin2 m (gen P R v H m h c s X) ∧ ∀ z,
      ∫ w, lin m z w ∂gen P R v H m h c s X = ∫ w, lin m z w ∂nxt (pp μ) (Ks (fun b : Fin n × Fin n => cutm (3 / 2) (R (a b.1)))
        fun b => cutm (3 / 2) (R (a b.2))) H (nv fun i => v (a i)) m h c s X ∧
      ∫ w, lin m z w ^ 2 ∂gen P R v H m h c s X = ∫ w, lin m z w ^ 2 ∂nxt (pp μ) (Ks (fun b : Fin n × Fin n => cutm (3 / 2) (R (a b.1)))
        fun b => cutm (3 / 2) (R (a b.2))) H (nv fun i => v (a i)) m h c s X := by
  have := T.prob
  have := hX.1
  have mM := T.move_measurable (H := H) (m := m) (c := c) (s := s)
  have ml := fun z => T.move_memLp (c := c) (s := s) sH hX z
  have one : (1 : Ω → ℝ) ∈ Qc (fun a => cutm (3 / 2) (R a)) v := Submodule.mem_sup_right one_mem_aff
  refine ⟨⟨(Measure.isProbabilityMeasure_map_iff mM.aemeasurable).mpr inferInstance, fun z => ?_⟩, fun z => ⟨?_, ?_⟩⟩
  · exact (memLp_map_measure_iff (lin_meas z).aestronglyMeasurable mM.aemeasurable).mpr (ml z).1
  · exact T.one_mean sH p0 hQ hX z (f := id) measurable_id ((ml z).1.integrable one_le_two)
      (fun b => ((ml z).2 b).integrable one_le_two) fun g hg => by
      have := Submodule.mul_mem_mul hg one; rwa [mul_one] at this
  · exact T.one_mean sH p0 hQ hX z (f := fun t => t ^ 2) (by fun_prop) (ml z).1.integrable_sq
      (fun b => ((ml z).2 b).integrable_sq) fun g hg => by
      have := Submodule.mul_mem_mul hg hg
      convert this using 1; funext x; exact sq _

/-- **The first and second moments after every step** are those of the chain with finitely many halves. -/
theorem moments (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) {n : ℕ} {μ : Fin n → ℝ} {a : Fin n → Ω}
    (F : Half μ (fun i => R (a i)) (fun i => v (a i)) h)
    (hQ : ∀ f ∈ Qc (fun a => cutm (3 / 2) (R a)) v * Qc (fun a => cutm (3 / 2) (R a)) v, ∑ i, μ i * f (a i) = ∫ ω, f ω ∂P)
    {A J V : E →L[ℝ] E} {q : ℝ} (S : Step (pp μ) (Ks (fun b : Fin n × Fin n => cutm (3 / 2) (R (a b.1))) fun b => cutm (3 / 2) (R (a b.2)))
      A H J V h c s q) {X : Measure (E × E)} (hX : Fin2 m X) (k : ℕ) :
    Fin2 m ((gen P R v H m h c s)^[k] X) ∧ ∀ z,
      ∫ w, lin m z w ∂(gen P R v H m h c s)^[k] X = ∫ w, lin m z w ∂chain2 μ (fun i => R (a i)) (fun i => v (a i)) (3 / 2) H m h c s X k ∧
      ∫ w, lin m z w ^ 2 ∂(gen P R v H m h c s)^[k] X =
        ∫ w, lin m z w ^ 2 ∂chain2 μ (fun i => R (a i)) (fun i => v (a i)) (3 / 2) H m h c s X k := by
  suffices Fin2 m (chain2 μ (fun i => R (a i)) (fun i => v (a i)) (3 / 2) H m h c s X k) ∧ Fin2 m ((gen P R v H m h c s)^[k] X) ∧ ∀ z,
      ∫ w, lin m z w ∂(gen P R v H m h c s)^[k] X = ∫ w, lin m z w ∂chain2 μ (fun i => R (a i)) (fun i => v (a i)) (3 / 2) H m h c s X k ∧
      ∫ w, lin m z w ^ 2 ∂(gen P R v H m h c s)^[k] X =
        ∫ w, lin m z w ^ 2 ∂chain2 μ (fun i => R (a i)) (fun i => v (a i)) (3 / 2) H m h c s X k from this.2
  induction k with
  | zero => exact ⟨hX, hX, fun z => ⟨rfl, rfl⟩⟩
  | succ k ih =>
    obtain ⟨f1, f2, e⟩ := ih
    simp only [chain2, NoiseLimit.law, Function.iterate_succ_apply'] at f1 e ⊢
    obtain ⟨g1, g2, g3⟩ := NoiseLimit.moments S F.noise_mean f1
    obtain ⟨-, d2, d3⟩ := NoiseLimit.moments S F.noise_mean f2
    obtain ⟨o1, o2⟩ := T.one_step (c := c) (s := s) sH F.p0 hQ f2
    refine ⟨g1, o1, fun z => ⟨?_, ?_⟩⟩
    · rw [(o2 z).1, d2, g2]; simp only [(e _).1]
    · rw [(o2 z).2, d3, g3]; simp only [Op, (e _).1, (e _).2]

end HalfLaw

end chain

end RTS.AnyError
