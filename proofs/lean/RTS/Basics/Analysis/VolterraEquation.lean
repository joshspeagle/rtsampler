import Mathlib

/-!
# A linear Volterra equation of the second kind (paper: `res:mean-field`)

`exists_sol`, `unique_sol`: for continuous `R`, `K` the equation `X r = R r + ∫₀^r K (r - s) X s ds` has one continuous
solution on
`[0, ∞)`. `resolvent`: for a bounded measurable `a`, `∫₀^T R (T - s) a s ds = ∫₀^T X (T - s) (a - K * a) s ds`.
`limit`: the solution operator passes to pointwise bounded limits.
-/

open MeasureTheory Set Filter Topology intervalIntegral

namespace RTS.MeanVolterra

/-- Convolution over `[0, r]`. -/
noncomputable def cv (K u : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, K (r - s) * u s

variable {K R u v : ℝ → ℝ} {T : ℝ}

theorem cv_cont (hK : Continuous K) (hu : Continuous u) : Continuous (cv K u) :=
  continuous_parametric_intervalIntegral_of_continuous (f := fun r s => K (r - s) * u s) (by fun_prop) continuous_id

/-- Iterated convolutions decay factorially. -/
theorem iter_bound {u : ℕ → ℝ → ℝ} (h : ∀ k r, 0 ≤ r → r ≤ T → u (k + 1) r = cv K (u k) r) {B M : ℝ} (B0 : 0 ≤ B) (M0 : 0 ≤ M)
    (h0 : ∀ r, 0 ≤ r → r ≤ T → |u 0 r| ≤ B) (hM : ∀ r, 0 ≤ r → r ≤ T → |K r| ≤ M) (k : ℕ) :
    ∀ r, 0 ≤ r → r ≤ T → |u k r| ≤ B * (M * r) ^ k / k.factorial := by
  induction k with
  | zero => intro r a b; simpa using h0 r a b
  | succ k ih =>
    intro r a b
    rw [h k r a b, cv]
    have I : IntervalIntegrable (fun s => M * (B * (M * s) ^ k / k.factorial)) volume 0 r :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have e := norm_integral_le_of_norm_le (μ := volume) (f := fun s => K (r - s) * u k s) a (.of_forall fun s hs => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM _ (by linarith [hs.2]) (by linarith [hs.1])) (ih s hs.1.le (hs.2.trans b)) (abs_nonneg _) M0) I
    rw [Real.norm_eq_abs] at e
    refine e.trans (le_of_eq ?_)
    have : ∀ s : ℝ, M * (B * (M * s) ^ k / k.factorial) = M * (B * M ^ k / k.factorial) * s ^ k := fun s => by rw [mul_pow]; ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    have := Nat.factorial_ne_zero k
    field_simp; ring

theorem bdd (hu : Continuous u) (T : ℝ) : ∃ M, 0 ≤ M ∧ ∀ r, 0 ≤ r → r ≤ T → |u r| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hu.continuousOn
  exact ⟨|C|, abs_nonneg _, fun r a b => (hC r ⟨a, b⟩).trans (le_abs_self _)⟩

/-- Uniqueness on an interval. -/
theorem unique_sol (hK : Continuous K) (hu : Continuous u) (hv : Continuous v)
    (h1 : ∀ r, 0 ≤ r → r ≤ T → u r = R r + cv K u r) (h2 : ∀ r, 0 ≤ r → r ≤ T → v r = R r + cv K v r) {r : ℝ} (r0 : 0 ≤ r)
    (rT : r ≤ T) :
    u r = v r := by
  obtain ⟨M, M0, hM⟩ := bdd hK T
  obtain ⟨B, B0, hB⟩ := bdd (hu.sub hv) T
  have h : ∀ (k : ℕ) r, 0 ≤ r → r ≤ T → u r - v r = cv K (fun s => u s - v s) r := fun _ r a b => by
    have i : ∀ {w : ℝ → ℝ}, Continuous w → IntervalIntegrable (fun s => K (r - s) * w s) volume 0 r := fun hw =>
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [h1 r a b, h2 r a b]
    simp only [cv, mul_sub]
    rw [intervalIntegral.integral_sub (i hu) (i hv)]; ring
  have b := fun k => iter_bound (u := fun _ r => u r - v r) h B0 M0 hB hM k r r0 rT
  have l : Tendsto (fun k : ℕ => B * (M * r) ^ k / k.factorial) atTop (𝓝 0) := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop (M * r)).const_mul B
    simpa [mul_div_assoc] using this
  have := ge_of_tendsto' l b
  linarith [abs_nonpos_iff.mp this]

/-- Existence. -/
theorem exists_sol (hK : Continuous K) (hR : Continuous R) : ∃ X : ℝ → ℝ, Continuous X ∧ ∀ r, 0 ≤ r → X r = R r + cv K X r := by
  let u : ℕ → ℝ → ℝ := fun k => Nat.rec R (fun _ w => cv K w) k
  have us : ∀ k, u (k + 1) = cv K (u k) := fun k => rfl
  have uc : ∀ k, Continuous (u k) := fun k => by
    induction k with
    | zero => exact hR
    | succ k ih => rw [us]; exact cv_cont hK ih
  have ub : ∀ T, ∃ B M, 0 ≤ B ∧ 0 ≤ M ∧ (∀ r, 0 ≤ r → r ≤ T → |K r| ≤ M) ∧
      ∀ k r, 0 ≤ r → r ≤ T → |u k r| ≤ B * ((M * |T|) ^ k / k.factorial) := fun T => by
    obtain ⟨M, M0, hM⟩ := bdd hK T
    obtain ⟨B, B0, hB⟩ := bdd hR T
    refine ⟨B, M, B0, M0, hM, fun k r a b => ?_⟩
    refine (iter_bound (u := u) (fun k r _ _ => by rw [us]) B0 M0 hB hM k r a b).trans ?_
    rw [mul_div_assoc]
    have : r ≤ |T| := b.trans (le_abs_self T)
    gcongr
  let Y : ℝ → ℝ := fun r => ∑' k, u k r
  have S : ∀ B a : ℝ, Summable fun k : ℕ => B * (a ^ k / k.factorial) :=
    fun B a => (Real.summable_pow_div_factorial a).mul_left B
  have Yc : ContinuousOn Y (Ici 0) := fun r hr => by
    obtain ⟨B, M, B0, M0, -, h⟩ := ub (r + 1)
    have c : ContinuousOn Y (Icc 0 (r + 1)) := continuousOn_tsum (fun k => (uc k).continuousOn) (S B (M * |r + 1|))
      fun k s hs => h k s hs.1 hs.2
    refine (c r ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin ?_
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  have Ys : ∀ r, 0 ≤ r → HasSum (fun k => u k r) (Y r) := fun r hr => by
    obtain ⟨B, M, B0, M0, -, h⟩ := ub r
    exact (Summable.of_norm_bounded (S B (M * |r|)) fun k => h k r hr le_rfl).hasSum
  refine ⟨fun r => Y (max r 0), Yc.comp_continuous (by fun_prop) fun r => mem_Ici.mpr (le_max_right _ _), fun r hr => ?_⟩
  beta_reduce
  rw [max_eq_left hr]
  obtain ⟨B, M, B0, M0, hM, h⟩ := ub r
  have e1 : cv K (fun r => Y (max r 0)) r = ∫ s in (0 : ℝ)..r, K (r - s) * Y s := integral_congr fun s hs => by
    rw [uIcc_of_le hr] at hs; beta_reduce; rw [max_eq_left hs.1]
  have key : HasSum (fun k => ∫ s in (0 : ℝ)..r, K (r - s) * u k s) (∫ s in (0 : ℝ)..r, K (r - s) * Y s) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => M * (B * ((M * |r|) ^ k / k.factorial)))
      (fun k => ?_)
      (fun k => .of_forall fun s hs => ?_) (.of_forall fun s _ => (S B (M * |r|)).mul_left M) intervalIntegrable_const
      (.of_forall fun s hs => ?_)
    · have := uc k
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [uIoc_of_le hr] at hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM _ (by linarith [hs.2]) (by linarith [hs.1])) (h k s hs.1.le hs.2) (abs_nonneg _) M0
    · rw [uIoc_of_le hr] at hs
      exact (Ys s hs.1.le).mul_left _
  rw [e1]
  have a := (hasSum_nat_add_iff' 1).mpr (Ys r hr)
  simp only [Finset.range_one, Finset.sum_singleton] at a
  have := a.unique key
  have z : u 0 r = R r := rfl
  rw [z] at this; linarith

/-- Fubini over a triangle. -/
theorem triangle {k : ℝ → ℝ → ℝ} (hk : Continuous (Function.uncurry k)) {a : ℝ → ℝ}
    (ma : AEStronglyMeasurable a (volume.restrict (Ioc 0 T)))
    {A : ℝ} (hA : ∀ s, 0 < s → s ≤ T → |a s| ≤ A) (T0 : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (∫ s in t..T, k s t) * a t = ∫ s in (0 : ℝ)..T, ∫ t in (0 : ℝ)..s, k s t * a t := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_Icc (a := (0 : ℝ))
    (b := T))).exists_bound_of_continuousOn
    hk.continuousOn
  let F : ℝ → ℝ → ℝ := fun t s => (Ici t).indicator (fun s => k s t * a t) s
  have fin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 T)) := ⟨by simp⟩
  have mF : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
    have e : Function.uncurry F = {p : ℝ × ℝ | p.1 ≤ p.2}.indicator fun p => k p.2 p.1 * a p.1 := by
      funext p; simp only [F, Function.uncurry, indicator, mem_Ici, mem_setOf_eq]
    rw [e]
    refine AEStronglyMeasurable.indicator ?_ (measurableSet_le measurable_fst measurable_snd)
    exact (hk.comp (continuous_snd.prodMk continuous_fst)).aestronglyMeasurable.mul ma.comp_fst
  have iF : IntegrableOn (Function.uncurry F) (uIoc 0 T ×ˢ uIoc 0 T) := by
    rw [uIoc_of_le T0, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine Integrable.of_bound mF (|C| * |A|) ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr (.of_forall fun p hp => ?_)
    simp only [Function.uncurry, F, indicator]
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul ((hC (p.2, p.1) ⟨⟨hp.2.1.le, hp.2.2⟩, ⟨hp.1.1.le, hp.1.2⟩⟩).trans (le_abs_self _))
        ((hA _ hp.1.1 hp.1.2).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
    · rw [norm_zero]; positivity
  have sw := intervalIntegral_intervalIntegral_swap iF
  have l : ∫ t in (0 : ℝ)..T, (∫ s in t..T, k s t) * a t = ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, F t s := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le T0] at ht
    beta_reduce
    rw [← intervalIntegral.integral_mul_const, integral_of_le ht.2, integral_of_le T0, setIntegral_indicator measurableSet_Ici]
    rw [← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_set ?_
    have this : (Ioc 0 T ∩ Ici t : Set ℝ) =ᵐ[volume] (Icc 0 T ∩ Ici t : Set ℝ) := Ioc_ae_eq_Icc.inter .rfl
    have e : (Icc 0 T ∩ Ici t : Set ℝ) = Icc t T := by
      ext s; simp only [mem_inter_iff, mem_Icc, mem_Ici]; constructor
      · rintro ⟨⟨_, b⟩, c⟩; exact ⟨c, b⟩
      · rintro ⟨b, c⟩; exact ⟨⟨ht.1.trans b, c⟩, b⟩
    rw [e] at this
    exact this.symm
  have r : ∫ s in (0 : ℝ)..T, ∫ t in (0 : ℝ)..s, k s t * a t = ∫ s in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, F t s := by
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le T0] at hs
    beta_reduce
    have e : (fun t => F t s) = (Iic s).indicator fun t => k s t * a t := by
      funext t; simp only [F, indicator, mem_Ici, mem_Iic]
    rw [e, integral_of_le hs.1, integral_of_le T0, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hs.2]
  rw [l, r, sw]

theorem mul_int (hK : Continuous K) {a : ℝ → ℝ} (ma : AEStronglyMeasurable a (volume.restrict (Ioc 0 T))) {A : ℝ}
    (hA : ∀ s, 0 < s → s ≤ T → |a s| ≤ A) (T0 : 0 ≤ T) : IntervalIntegrable (fun s => K s * a s) volume 0 T := by
  have fin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 T)) := ⟨by simp⟩
  have I : IntervalIntegrable a volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T0]
    exact Integrable.of_bound ma A ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs => hA s hs.1 hs.2))
  exact I.continuousOn_mul hK.continuousOn

theorem cv_meas (hK : Continuous K) {a : ℝ → ℝ} (ma : AEStronglyMeasurable a (volume.restrict (Ioc 0 T))) {A : ℝ}
    (hA : ∀ s, 0 < s → s ≤ T → |a s| ≤ A) :
    AEStronglyMeasurable (cv K a) (volume.restrict (Ioc 0 T)) ∧ ∃ C, ∀ s, 0 < s → s ≤ T → |cv K a s| ≤ C := by
  have fin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 T)) := ⟨by simp⟩
  obtain ⟨M, M0, hM⟩ := bdd hK T
  constructor
  · have m : AEStronglyMeasurable ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p => K (p.1 - p.2) * a p.2)
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) :=
      AEStronglyMeasurable.indicator ((Continuous.aestronglyMeasurable (by fun_prop)).mul ma.comp_snd)
        (measurableSet_le measurable_snd measurable_fst)
    refine m.integral_prod_right'.congr ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun r hr => ?_))
    have e : (fun s => {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => K (p.1 - p.2) * a p.2) (r, s)) =
        (Iic r).indicator fun s => K (r - s) * a s := by
      funext s; simp only [indicator, mem_setOf_eq, mem_Iic]
    beta_reduce
    rw [e, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hr.2, cv, integral_of_le hr.1.le]
  · refine ⟨M * |A| * T, fun r r0 rT => ?_⟩
    have := norm_integral_le_of_norm_le_const (a := 0) (b := r) (f := fun s => K (r - s) * a s) (C := M * |A|) fun s hs => by
      rw [uIoc_of_le r0.le] at hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM _ (by linarith [hs.2]) (by linarith [hs.1])) ((hA s hs.1 (hs.2.trans rT)).trans (le_abs_self _))
        (abs_nonneg _) M0
    refine (le_of_eq_of_le (by rw [cv, Real.norm_eq_abs]) this).trans ?_
    rw [sub_zero, abs_of_pos r0]; gcongr

/-- The solution operator, moved from the unknown to the data. -/
theorem resolvent {X : ℝ → ℝ} (hK : Continuous K) (hX : Continuous X) (h : ∀ r, 0 ≤ r → r ≤ T → X r = R r + cv K X r)
    {a : ℝ → ℝ} (ma : AEStronglyMeasurable a (volume.restrict (Ioc 0 T))) {A : ℝ} (hA : ∀ s, 0 < s → s ≤ T → |a s| ≤ A)
    (T0 : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, R (T - s) * a s = ∫ s in (0 : ℝ)..T, X (T - s) * (a s - cv K a s) := by
  have hR : ∀ s ∈ uIcc 0 T, R (T - s) * a s = X (T - s) * a s - (∫ t in s..T, K (t - s) * X (T - t)) * a s := fun s hs => by
    rw [uIcc_of_le T0] at hs
    have e := h (T - s) (by linarith [hs.2]) (by linarith [hs.1])
    have c : cv K X (T - s) = ∫ t in s..T, K (t - s) * X (T - t) := by
      have := intervalIntegral.integral_comp_sub_left (a := s) (b := T) (fun t => K (T - s - t) * X t) T
      rw [sub_self] at this
      rw [cv, ← this]
      refine integral_congr fun t _ => ?_
      beta_reduce; congr 2; ring
    rw [← c, e]; ring
  rw [integral_congr hR]
  have hk : Continuous (Function.uncurry fun t s : ℝ => K (t - s) * X (T - t)) := by unfold Function.uncurry; fun_prop
  have t := triangle hk ma hA T0
  have i1 : IntervalIntegrable (fun s => X (T - s) * a s) volume 0 T := mul_int (K := fun s => X (T - s)) (by fun_prop) ma hA T0
  have i2 : IntervalIntegrable (fun s => (∫ t in s..T, K (t - s) * X (T - t)) * a s) volume 0 T := by
    refine mul_int (K := fun s => ∫ t in s..T, K (t - s) * X (T - t)) ?_ ma hA T0
    have : ∀ s, ∫ t in s..T, K (t - s) * X (T - t) = -∫ t in T..s, K (t - s) * X (T - t) := fun s => integral_symm _ _
    simp only [this]
    exact (continuous_parametric_intervalIntegral_of_continuous (f := fun s t => K (t - s) * X (T - t)) (by fun_prop)
      continuous_id).neg
  rw [intervalIntegral.integral_sub i1 i2, t]
  have q : ∀ s, ∫ t in (0 : ℝ)..s, K (s - t) * X (T - s) * a t = X (T - s) * cv K a s := fun s => by
    rw [cv, ← intervalIntegral.integral_const_mul]
    exact integral_congr fun t _ => by ring
  simp only [q]
  obtain ⟨mc, C, hC⟩ := cv_meas hK ma hA
  have i3 : IntervalIntegrable (fun s => X (T - s) * cv K a s) volume 0 T :=
    mul_int (K := fun s => X (T - s)) (by fun_prop) mc hC T0
  rw [← intervalIntegral.integral_sub i1 i3]
  exact integral_congr fun s _ => by ring

/-- **Limits.** `a n = b n + K * a n` with `b n → b` pointwise and boundedly gives `R * a n → X * b`. -/
theorem limit {X : ℝ → ℝ} (hK : Continuous K) (hX : Continuous X) (h : ∀ r, 0 ≤ r → r ≤ T → X r = R r + cv K X r) (T0 : 0 ≤ T)
    {a b : ℕ → ℝ → ℝ} {β : ℝ → ℝ} (ma : ∀ n, AEStronglyMeasurable (a n) (volume.restrict (Ioc 0 T)))
    (hA : ∀ n, ∃ A, ∀ s, 0 < s → s ≤ T → |a n s| ≤ A) (e : ∀ᶠ n in atTop, ∀ s, 0 < s → s ≤ T → a n s = b n s + cv K (a n) s)
    (l : ∀ s, 0 < s → s ≤ T → Tendsto (fun n => b n s) atTop (𝓝 (β s))) {C : ℝ} (hC : ∀ᶠ n in atTop, ∀ s, 0 < s → s ≤
    T → |b n s| ≤ C) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..T, R (T - s) * a n s) atTop (𝓝 (∫ s in (0 : ℝ)..T, X (T - s) * β s)) := by
  obtain ⟨M, M0, hM⟩ := bdd hX T
  have key : Tendsto (fun n => ∫ s in (0 : ℝ)..T, X (T - s) * (a n s - cv K (a n) s))
    atTop (𝓝 (∫ s in (0 : ℝ)..T, X (T - s) * β s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * C) (.of_forall fun n => ?_) ?_ intervalIntegrable_const
      (.of_forall fun s hs => ?_)
    · obtain ⟨A, hA'⟩ := hA n
      rw [uIoc_of_le T0]
      refine (Continuous.aestronglyMeasurable (by fun_prop)).mul ((ma n).sub ?_)
      exact (cv_meas hK (ma n) hA').1
    · filter_upwards [e, hC] with n en hn
      refine .of_forall fun s hs => ?_
      rw [uIoc_of_le T0] at hs
      rw [show a n s - cv K (a n) s = b n s by rw [en s hs.1 hs.2]; ring, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM _ (by linarith [hs.2]) (by linarith [hs.1])) (hn s hs.1 hs.2) (abs_nonneg _) M0
    · rw [uIoc_of_le T0] at hs
      refine Tendsto.const_mul _ ((l s hs.1 hs.2).congr' ?_)
      filter_upwards [e] with n en
      rw [en s hs.1 hs.2]; ring
  refine key.congr fun n => ?_
  obtain ⟨A, hA'⟩ := hA n
  exact (resolvent hK hX h (ma n) hA' T0).symm

end RTS.MeanVolterra
