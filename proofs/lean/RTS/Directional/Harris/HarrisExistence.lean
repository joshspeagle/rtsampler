import RTS.Directional.Harris.HarrisOneLaw
import RTS.Directional.MiniBatchBias.BiasFromOneStep

/-!
# Existence and uniqueness of the stationary law (paper: `thm:minibatch`)
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace RTS.HarrisLaw

open HarrisKernel StepBias

variable {X : Type*} [MeasurableSpace X]

/-- A sequence of laws that is Cauchy uniformly over events converges to a law. -/
theorem cauchy_limit {m : ℕ → Measure X} [∀ k, IsProbabilityMeasure (m k)] {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ k j, k ≤ j → ∀ A, MeasurableSet A → |(m j).real A - (m k).real A| ≤ e k) :
    ∃ L : Measure X, IsProbabilityMeasure L ∧ ∀ k A, MeasurableSet A → |L.real A - (m k).real A| ≤ e k := by
  have lim : ∀ A, ∃ l, MeasurableSet A → Tendsto (fun k => (m k).real A) atTop (𝓝 l) := fun A => by
    by_cases hA : MeasurableSet A
    · have : CauchySeq fun k => (m k).real A := by
        refine Metric.cauchySeq_iff'.mpr fun ε ε0 => ?_
        obtain ⟨N, hN⟩ := (he.eventually (gt_mem_nhds ε0)).exists
        exact ⟨N, fun n hn => (h N n hn A hA).trans_lt hN⟩
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete this
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => (hA h).elim⟩
  choose l hl using lim
  have near : ∀ k A, MeasurableSet A → |l A - (m k).real A| ≤ e k := fun k A hA =>
    le_of_tendsto (((hl A hA).sub_const _).abs) (eventually_atTop.mpr ⟨k, fun j hj => h k j hj A hA⟩)
  have l0 : ∀ A, MeasurableSet A → 0 ≤ l A := fun A hA =>
    ge_of_tendsto' (hl A hA) fun k => measureReal_nonneg
  have add : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → l (A ∪ B) = l A + l B :=
    fun A B hA hB d => tendsto_nhds_unique (hl _ (hA.union hB)) (((hl A hA).add (hl B hB)).congr fun k =>
      (measureReal_union d hB).symm)
  have emp : l ∅ = 0 := tendsto_nhds_unique (hl _ .empty) (by simp)
  have ctb : ∀ f : ℕ → Set X, (∀ i, MeasurableSet (f i)) → Pairwise (Function.onFun Disjoint f) →
      HasSum (fun i => l (f i)) (l (⋃ i, f i)) := fun f mf df => by
    let U : ℕ → Set X := fun n => ⋃ i ∈ range n, f i
    let V : ℕ → Set X := fun n => ⋃ i, f (i + n)
    have mU : ∀ n, MeasurableSet (U n) := fun n => Finset.measurableSet_biUnion _ fun i _ => mf i
    have mV : ∀ n, MeasurableSet (V n) := fun n => .iUnion fun i => mf _
    have sU : ∀ n, l (U n) = ∑ i ∈ range n, l (f i) := fun n => by
      induction n with
      | zero => simp [U, emp]
      | succ n ih =>
        have : U (n + 1) = U n ∪ f n := by
          ext x; simp only [U, Set.mem_iUnion, Set.mem_union, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
          constructor
          · rintro ⟨i, hi | rfl, hx⟩
            exacts [.inl ⟨i, hi, hx⟩, .inr hx]
          · rintro (⟨i, hi, hx⟩ | hx)
            exacts [⟨i, .inl hi, hx⟩, ⟨n, .inr rfl, hx⟩]
        rw [this, add _ _ (mU n) (mf n), ih, sum_range_succ]
        refine Set.disjoint_iUnion₂_left.mpr fun i hi => df (by have := Finset.mem_range.mp hi; omega)
    have dUV : ∀ n, Disjoint (U n) (V n) := fun n =>
      Set.disjoint_iUnion₂_left.mpr fun i hi => Set.disjoint_iUnion_right.mpr fun j =>
        df (by have := Finset.mem_range.mp hi; omega)
    have uUV : ∀ n, (⋃ i, f i) = U n ∪ V n := fun n => by
      ext x; simp only [U, V, Set.mem_iUnion, Set.mem_union, Finset.mem_range]
      constructor
      · rintro ⟨i, hx⟩
        rcases lt_or_ge i n with h | h
        · exact .inl ⟨i, h, hx⟩
        · exact .inr ⟨i - n, by rwa [Nat.sub_add_cancel h]⟩
      · rintro (⟨i, -, hx⟩ | ⟨i, hx⟩)
        exacts [⟨i, hx⟩, ⟨_, hx⟩]
    have tail : Tendsto (fun n => l (V n)) atTop (𝓝 0) := by
      have tk : ∀ k, Tendsto (fun n => (m k).real (V n)) atTop (𝓝 0) := fun k => by
        have a : Antitone V := fun a b hab x hx => by
          simp only [V, Set.mem_iUnion] at hx ⊢
          obtain ⟨i, hi⟩ := hx
          exact ⟨i + (b - a), by rwa [add_assoc, Nat.sub_add_cancel hab]⟩
        have i0 : ⋂ n, V n = ∅ := by
          ext x
          simp only [V, Set.mem_iInter, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_forall, not_exists]
          by_cases hx : ∃ i, x ∈ f i
          · obtain ⟨i, hi⟩ := hx
            refine ⟨i + 1, fun j hj => ?_⟩
            exact Set.disjoint_left.mp (df (by omega : i ≠ j + (i + 1))) hi hj
          · push_neg at hx; exact ⟨0, fun j => hx _⟩
        have := tendsto_measure_iInter_atTop (μ := m k) (fun n => (mV n).nullMeasurableSet) a ⟨0, measure_ne_top _ _⟩
        rw [i0, measure_empty] at this
        have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
        rw [ENNReal.toReal_zero] at this
        exact this
      refine Metric.tendsto_atTop.mpr fun ε ε0 => ?_
      obtain ⟨k, hk⟩ := (he.eventually (gt_mem_nhds (half_pos ε0))).exists
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tk k) (ε / 2) (half_pos ε0)
      refine ⟨N, fun n hn => ?_⟩
      have a := abs_le.mp (near k (V n) (mV n))
      have b := hN n hn
      rw [Real.dist_eq, sub_zero] at b ⊢
      have b := (le_abs_self _).trans_lt b
      rw [abs_of_nonneg (l0 _ (mV n))]; linarith [a.2]
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun i => l0 _ (mf i)) _).mpr ?_
    have : ∀ n, ∑ i ∈ range n, l (f i) = l (⋃ i, f i) - l (V n) := fun n => by
      rw [← sU, uUV n, add _ _ (mU n) (mV n) (dUV n)]; ring
    simp only [this]
    simpa using tail.const_sub (l (⋃ i, f i))
  let L : Measure X := Measure.ofMeasurable (fun A _ => ENNReal.ofReal (l A)) (by simp [emp]) fun f mf df => by
    have := ctb f mf df
    rw [← this.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => l0 _ (mf i)) this.summable]
  have hL : ∀ A, MeasurableSet A → L A = ENNReal.ofReal (l A) := fun A hA => Measure.ofMeasurable_apply A hA
  have hLr : ∀ A, MeasurableSet A → L.real A = l A := fun A hA => by
    rw [measureReal_def, hL A hA, ENNReal.toReal_ofReal (l0 A hA)]
  refine ⟨L, ⟨?_⟩, fun k A hA => by rw [hLr A hA]; exact near k A hA⟩
  have : l Set.univ = 1 := tendsto_nhds_unique (hl _ .univ) (by simp)
  rw [hL _ .univ, this, ENNReal.ofReal_one]

/-- Events that are close give functions with values in `[0, 1]` that are close. -/
theorem lint_close {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {e : ℝ}
    (h : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ e) {f : X → ℝ} (mf : Measurable f)
    (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν + ENNReal.ofReal e := by
  have cut : ∀ μ : Measure X, ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {x | t < f x} :=
    fun μ => by
      rw [lintegral_eq_lintegral_meas_lt μ (.of_forall f0) mf.aemeasurable]
      have dj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
        Set.disjoint_left.mpr fun t h1 h2 => not_lt.mpr h1.2 h2
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), lintegral_union measurableSet_Ioi dj]
      have : ∫⁻ t in Set.Ioi (1 : ℝ), μ {x | t < f x} = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun t ht => ?_, lintegral_zero]
        have : {x | t < f x} = ∅ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact (f1 x).trans (le_of_lt ht)
        beta_reduce; rw [this, measure_empty]
      rw [this, add_zero]
  rw [cut, cut]
  calc _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, (ν {x | t < f x} + ENNReal.ofReal e) := by
        refine lintegral_mono fun t => ?_
        have a := (abs_le.mp (h {x | t < f x} (measurableSet_lt measurable_const mf))).2
        have e0 : 0 ≤ e := (abs_nonneg _).trans (h ∅ .empty)
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_toReal (measure_ne_top ν _),
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg e0]
        exact ENNReal.ofReal_le_ofReal (by simp only [measureReal_def] at a; linarith)
    _ = _ := by rw [lintegral_add_right _ measurable_const, setLIntegral_const]; simp

variable {T : Kernel X X} [IsMarkovKernel T] {W : X → ℝ} {lam K R : ℝ} {η : Measure X}

/-- Iterated means of a bounded function. -/
noncomputable def itA (T : Kernel X X) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | k + 1 => fun z => ∫ y, itA T f k y ∂T z

theorem itA_meas {f : X → ℝ} (mf : Measurable f) (k : ℕ) : Measurable (itA T f k) := by
  induction k with
  | zero => exact mf
  | succ k ih => exact (ih.stronglyMeasurable.integral_kernel).measurable

theorem itA_bound {f : X → ℝ} {A : ℝ} (hf : ∀ z, |f z| ≤ A) (k : ℕ) (z : X) : |itA T f k z| ≤ A := by
  induction k generalizing z with
  | zero => exact hf z
  | succ k ih =>
    have := norm_integral_le_of_norm_le_const (μ := T z) (f := itA T f k) (.of_forall ih)
    rw [probReal_univ, mul_one] at this; exact this

theorem itA_osc {β δ : ℝ} (β0 : 0 < β) (δ1 : δ < 1) (W1 : ∀ z, 1 ≤ W z)
    (hc : ∀ (f : X → ℝ) (A : ℝ), 0 ≤ A → Measurable f → (∀ z z', |f z - f z'| ≤ A * (2 + β * W z + β * W z')) →
      ∀ z z', |∫ y, f y ∂T z - ∫ y, f y ∂T z'| ≤ (1 - δ) * A * (2 + β * W z + β * W z'))
    {f : X → ℝ} (mf : Measurable f) (hf : ∀ z, |f z| ≤ 1) (k : ℕ) (z z' : X) :
    |itA T f k z - itA T f k z'| ≤ (1 - δ) ^ k * (2 + β * W z + β * W z') := by
  induction k generalizing z z' with
  | zero =>
    have a := (abs_sub _ _).trans (add_le_add (hf z) (hf z'))
    have p := mul_pos β0 (zero_lt_one.trans_le (W1 z))
    have q := mul_pos β0 (zero_lt_one.trans_le (W1 z'))
    simp only [itA, pow_zero, one_mul]; linarith
  | succ k ih =>
    have := hc _ _ (pow_nonneg (by linarith) k) (itA_meas (T := T) mf k) ih z z'
    rw [pow_succ']; exact this

theorem itA_stat {μ : Measure X} [IsProbabilityMeasure μ] (h : T ∘ₘ μ = μ) {f : X → ℝ} (mf : Measurable f)
    (hf : ∀ z, |f z| ≤ 1) (k : ℕ) : ∫ z, itA T f k z ∂μ = ∫ z, f z ∂μ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have i : Integrable (itA T f k) (T ∘ₘ μ) :=
      Integrable.of_bound (itA_meas mf k).aestronglyMeasurable 1 (.of_forall (itA_bound hf k))
    rw [← ih]
    exact (comp_int i).2.symm.trans (by rw [h])

/-- **One stationary law.** -/
theorem stationary (H : Har T W lam K R η) [Nonempty X] : ∃ μ : Measure X, IsProbabilityMeasure μ ∧ T ∘ₘ μ = μ ∧
    ∀ μ' : Measure X, IsProbabilityMeasure μ' → T ∘ₘ μ' = μ' → μ' = μ := by
  obtain ⟨β, δ, β0, δ0, δ1, hc⟩ := contraction H
  have W1 := H.one
  have r0 : 0 ≤ 1 - δ := by linarith
  have r1 : 1 - δ < 1 := by linarith
  have pw := tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1
  -- uniqueness
  have uniq : ∀ μ ν : Measure X, IsProbabilityMeasure μ → IsProbabilityMeasure ν → T ∘ₘ μ = μ → T ∘ₘ ν = ν →
      μ = ν := fun μ ν _ _ hμ hν => by
    refine Measure.ext fun A hA => ?_
    let f : X → ℝ := A.indicator fun _ => 1
    have mf : Measurable f := measurable_const.indicator hA
    have hf : ∀ z, |f z| ≤ 1 := fun z => by
      by_cases h : z ∈ A <;> simp [f, h]
    have dif : ∀ k, ∫ z, f z ∂μ - ∫ z, f z ∂ν = ∫ p : X × X, (itA T f k p.1 - itA T f k p.2) ∂μ.prod ν := fun k => by
      have i : ∀ ρ : Measure X, IsProbabilityMeasure ρ → Integrable (itA T f k) ρ := fun ρ _ =>
        Integrable.of_bound (itA_meas mf k).aestronglyMeasurable 1 (.of_forall (itA_bound hf k))
      rw [← itA_stat hμ mf hf k, ← itA_stat hν mf hf k,
        integral_sub ((i μ inferInstance).comp_fst ν) ((i ν inferInstance).comp_snd μ),
        integral_fun_fst (μ := μ) (ν := ν) (itA T f k), integral_fun_snd (μ := μ) (ν := ν) (itA T f k)]
      simp
    have z : Tendsto (fun k => ∫ p : X × X, (itA T f k p.1 - itA T f k p.2) ∂μ.prod ν) atTop (𝓝 0) := by
      rw [← integral_zero (X × X) ℝ (μ := μ.prod ν)]
      refine tendsto_integral_of_dominated_convergence (fun _ => 2) (fun k => ?_) (integrable_const 2)
        (fun k => .of_forall fun p => ?_) (.of_forall fun p => ?_)
      · have m := itA_meas (T := T) mf k
        exact ((m.comp measurable_fst).sub (m.comp measurable_snd)).aestronglyMeasurable
      · exact (abs_sub _ _).trans (by linarith [itA_bound (T := T) hf k p.1, itA_bound (T := T) hf k p.2])
      · refine squeeze_zero_norm (fun k => itA_osc β0 δ1 W1 hc mf hf k p.1 p.2) ?_
        simpa using pw.mul_const (2 + β * W p.1 + β * W p.2)
    simp only [← dif] at z
    have e := tendsto_nhds_unique z tendsto_const_nhds
    have e1 : ∀ ρ : Measure X, ∫ z, f z ∂ρ = ρ.real A := fun ρ => by
      simp only [f]; rw [integral_indicator hA]; simp
    rw [e1, e1] at e
    have : μ.real A = ν.real A := by linarith
    exact (measureReal_eq_measureReal_iff).mp this
  -- existence
  obtain ⟨z₀⟩ := ‹Nonempty X›
  let m : ℕ → Measure X := fun k => (fun μ => T ∘ₘ μ)^[k] (dirac z₀)
  have ms : ∀ k, m (k + 1) = T ∘ₘ m k := fun k => Function.iterate_succ_apply' _ _ _
  have mp : ∀ k, IsProbabilityMeasure (m k) := fun k => by
    induction k with
    | zero => exact inferInstanceAs (IsProbabilityMeasure (dirac z₀))
    | succ k ih => rw [ms]; infer_instance
  have me : ∀ k {f : X → ℝ}, Measurable f → (∀ z, |f z| ≤ 1) → ∫ z, f z ∂m k = itA T f k z₀ := fun k f mf hf => by
    have key : ∀ k j, ∫ z, itA T f j z ∂m k = itA T f (j + k) z₀ := fun k => by
      induction k with
      | zero => intro j; exact integral_dirac' _ _ (itA_meas mf j).stronglyMeasurable
      | succ k ih =>
        intro j
        have i : Integrable (itA T f j) (T ∘ₘ m k) :=
          Integrable.of_bound (itA_meas mf j).aestronglyMeasurable 1 (.of_forall (itA_bound hf j))
        rw [ms, (comp_int i).2, show j + (k + 1) = (j + 1) + k by ring, ← ih (j + 1)]; rfl
    have := key k 0; rwa [zero_add] at this
  let C := 2 + β * W z₀ + β * (lam * W z₀ + K)
  have C0 : 0 ≤ C := by
    have := H.lam0; have := H.K0; have := W1 z₀; positivity
  have one : ∀ k A, MeasurableSet A → |(m (k + 1)).real A - (m k).real A| ≤ C * (1 - δ) ^ k := fun k A hA => by
    let f : X → ℝ := A.indicator fun _ => 1
    have mf : Measurable f := measurable_const.indicator hA
    have hf : ∀ z, |f z| ≤ 1 := fun z => by by_cases h : z ∈ A <;> simp [f, h]
    have e1 : ∀ ρ : Measure X, ∫ z, f z ∂ρ = ρ.real A := fun ρ => by
      simp only [f]; rw [integral_indicator hA]; simp
    rw [← e1, ← e1, me _ mf hf, me _ mf hf]
    have i : Integrable (itA T f k) (T z₀) :=
      Integrable.of_bound (itA_meas mf k).aestronglyMeasurable 1 (.of_forall (itA_bound hf k))
    have : itA T f (k + 1) z₀ - itA T f k z₀ = ∫ y, (itA T f k y - itA T f k z₀) ∂T z₀ := by
      rw [integral_sub i (integrable_const _)]; simp [itA]
    rw [this]
    have j : Integrable (fun y => (1 - δ) ^ k * (2 + β * W y + β * W z₀)) (T z₀) :=
      (((integrable_const 2).add ((H.int z₀).1.const_mul β)).add (integrable_const _)).const_mul _
    refine (norm_integral_le_of_norm_le (f := fun y => itA T f k y - itA T f k z₀) j (.of_forall fun y => itA_osc β0 δ1 W1 hc mf hf k y z₀)).trans ?_
    have j1 : ∫ y, (2 + β * W y + β * W z₀) ∂T z₀ = 2 + β * ∫ y, W y ∂T z₀ + β * W z₀ := by
      have k1 : ∫ y, (2 + β * W y + β * W z₀) ∂T z₀ = ∫ y, (2 + β * W y) ∂T z₀ + ∫ _, β * W z₀ ∂T z₀ :=
        integral_add ((integrable_const 2).add ((H.int z₀).1.const_mul β)) (integrable_const _)
      rw [k1, integral_add (integrable_const 2) ((H.int z₀).1.const_mul β), integral_const_mul]; simp
    rw [integral_const_mul, j1, mul_comm C]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg r0 k)
    have := mul_le_mul_of_nonneg_left (H.int z₀).2 β0.le
    simp only [C]; linarith
  have far : ∀ k j, k ≤ j → ∀ A, MeasurableSet A → |(m j).real A - (m k).real A| ≤ C / δ * (1 - δ) ^ k := by
    intro k j hj A hA
    have s : ∀ i, |(m (k + i)).real A - (m k).real A| ≤ C / δ * ((1 - δ) ^ k - (1 - δ) ^ (k + i)) := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        have a := one (k + i) A hA
        have b := abs_sub_le ((m (k + (i + 1))).real A) ((m (k + i)).real A) ((m k).real A)
        have c : C * (1 - δ) ^ (k + i) = C / δ * ((1 - δ) ^ (k + i) - (1 - δ) ^ (k + (i + 1))) := by
          rw [← add_assoc, pow_succ]; field_simp; ring
        rw [← add_assoc] at b ⊢
        rw [← add_assoc] at c
        linarith
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    refine (s i).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [pow_nonneg r0 (k + i)]
  have t0 : Tendsto (fun k => C / δ * (1 - δ) ^ k) atTop (𝓝 0) := by simpa using pw.const_mul (C / δ)
  obtain ⟨L, hL, near⟩ := cauchy_limit t0 far
  have sub : ∀ A, MeasurableSet A → (T ∘ₘ L).real A ≤ L.real A := fun A hA => by
    have st : ∀ k, (T ∘ₘ L).real A ≤ (m (k + 1)).real A + C / δ * (1 - δ) ^ k := fun k => by
      have e : ∀ ρ : Measure X, (T ∘ₘ ρ) A = ∫⁻ z, ENNReal.ofReal ((T z).real A) ∂ρ := fun ρ => by
        rw [Measure.bind_apply hA T.aemeasurable]
        exact lintegral_congr fun z => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      have mt : Measurable fun z => (T z).real A := (T.measurable_coe hA).ennreal_toReal
      have := lint_close (fun B hB => near k B hB) mt (fun z => measureReal_nonneg) fun z => measureReal_le_one
      rw [← e, ← e, ← ms] at this
      have p : 0 ≤ C / δ * (1 - δ) ^ k := by positivity
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) this
      rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal p] at this
    have lt : Tendsto (fun k => (m (k + 1)).real A + C / δ * (1 - δ) ^ k) atTop (𝓝 (L.real A + 0)) := by
      refine Tendsto.add ?_ t0
      refine (tendsto_add_atTop_iff_nat (f := fun k => (m k).real A) 1).mpr ?_
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) t0)
      rw [Real.dist_eq, abs_sub_comm]; exact near k A hA
    rw [add_zero] at lt
    exact ge_of_tendsto' lt st
  have stat : T ∘ₘ L = L := by
    refine Measure.ext fun A hA => (measureReal_eq_measureReal_iff).mp (le_antisymm (sub A hA) ?_)
    have := sub Aᶜ hA.compl
    rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at this
    linarith
  exact ⟨L, hL, stat, fun μ' hμ' h => uniq μ' L hμ' hL h stat⟩

/-- The same when the two-step kernel has the small set. -/
theorem stationary_two {P : Kernel X X} [IsMarkovKernel P] (H : Har (P ∘ₖ P) W lam K R η) [Nonempty X] :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ P ∘ₘ μ = μ ∧
      ∀ μ' : Measure X, IsProbabilityMeasure μ' → P ∘ₘ μ' = μ' → μ' = μ := by
  obtain ⟨μ, hμ, h1, h2⟩ := stationary H
  have two : ∀ ρ : Measure X, (P ∘ₖ P) ∘ₘ ρ = P ∘ₘ (P ∘ₘ ρ) := fun ρ => Measure.comp_assoc.symm
  have st : P ∘ₘ μ = μ := h2 _ inferInstance (by
    have h1' : P ∘ₘ (P ∘ₘ μ) = μ := (two μ).symm.trans h1
    rw [two, h1'])
  exact ⟨μ, hμ, st, fun μ' hμ' h => h2 μ' hμ' (by rw [two, h, h])⟩

end RTS.HarrisLaw
