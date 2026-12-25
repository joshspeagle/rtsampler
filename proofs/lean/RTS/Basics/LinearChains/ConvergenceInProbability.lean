import Mathlib

/-!
# Convergence to zero in probability and tightness along a family of probability spaces

The dimension grows, so every member of the family lives on its own probability space. `Small l P X` says `X i → 0` in
probability along `l`, `Tight l P X` says that `X i` is bounded in probability. The rules for sums, products, continuous
functions and changes of variables are the ones that are used in the proof of `thm:limit`(i). No measurability is needed.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace RTS.CoordProb

variable {ι : Type*} {l : Filter ι} {Ω Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Ω' i)]
  {P : ∀ i, Measure (Ω i)} {P' : ∀ i, Measure (Ω' i)} {F G : Type*} [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]

/-- Convergence to zero in probability. -/
def Small (l : Filter ι) (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → F) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun i => P i {ω | ε ≤ ‖X i ω‖}) l (𝓝 0)

/-- Boundedness in probability. -/
def Tight (l : Filter ι) (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → F) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, P i {ω | M ≤ ‖X i ω‖} ≤ ε

/-- `{p} ⊆ {q}` for sets given by predicates. -/
theorem mono_set {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) :
    Q {ω | p ω} ≤ Q {ω | q ω} := measure_mono h

/-- `{p} ⊆ {q} ∪ {r}` for sets given by predicates. -/
theorem cover {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) {p q r : Ω → Prop} (h : ∀ ω, p ω → ¬ q ω → r ω) :
    Q {ω | p ω} ≤ Q {ω | q ω} + Q {ω | r ω} := by
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_cases hq : q ω
  · exact .inl hq
  · exact .inr (h ω hω hq)

variable {X Y : ∀ i, Ω i → F}

theorem Small.of_le {Y : ∀ i, Ω i → G} (h : Small l P X) (hY : ∀ᶠ i in l, ∀ ω, ‖Y i ω‖ ≤ ‖X i ω‖) : Small l P Y := fun ε hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hε) (.of_forall fun _ => zero_le)
    (hY.mono fun i hi => mono_set (P i) fun ω hω => hω.trans (hi ω))

theorem Tight.of_le {Y : ∀ i, Ω i → G} (h : Tight l P X) (hY : ∀ᶠ i in l, ∀ ω, ‖Y i ω‖ ≤ ‖X i ω‖) : Tight l P Y := fun ε hε => by
  obtain ⟨M, M0, hM⟩ := h ε hε
  exact ⟨M, M0, (hM.and hY).mono fun i hi => (mono_set (P i) fun ω hω => hω.trans (hi.2 ω)).trans hi.1⟩

theorem small_norm : Small l P (fun i ω => ‖X i ω‖) ↔ Small l P X := by simp [Small]

theorem tight_norm : Tight l P (fun i ω => ‖X i ω‖) ↔ Tight l P X := by simp [Tight]

theorem Small.neg (h : Small l P X) : Small l P (fun i ω => -X i ω) := h.of_le (.of_forall fun _ _ => (norm_neg _).le)

theorem Tight.neg (h : Tight l P X) : Tight l P (fun i ω => -X i ω) := h.of_le (.of_forall fun _ _ => (norm_neg _).le)

theorem Small.add (h : Small l P X) (k : Small l P Y) : Small l P (fun i ω => X i ω + Y i ω) := fun ε hε => by
  have := (h (ε / 2) (by positivity)).add (k (ε / 2) (by positivity))
  rw [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le) fun i => ?_
  refine cover (P i) fun ω hω hc => ?_
  rw [not_le] at hc
  linarith [norm_add_le (X i ω) (Y i ω)]

theorem Small.sub (h : Small l P X) (k : Small l P Y) : Small l P (fun i ω => X i ω - Y i ω) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Tight.add (h : Tight l P X) (k : Tight l P Y) : Tight l P (fun i ω => X i ω + Y i ω) := fun ε hε => by
  obtain ⟨M, M0, hM⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨N, N0, hN⟩ := k (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨M + N, by positivity, (hM.and hN).mono fun i hi => ?_⟩
  refine (cover (P i) fun ω hω hc => ?_).trans ((add_le_add hi.1 hi.2).trans_eq (ENNReal.add_halves ε))
  rw [not_le] at hc
  linarith [norm_add_le (X i ω) (Y i ω)]

theorem Tight.sub (h : Tight l P X) (k : Tight l P Y) : Tight l P (fun i ω => X i ω - Y i ω) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Small.tight (h : Small l P X) : Tight l P X := fun ε hε =>
  ⟨1, one_pos, ((tendsto_order.mp (h 1 one_pos)).2 ε hε).mono fun _ hi => hi.le⟩

theorem small_zero : Small l P (fun _ _ => (0 : F)) := fun ε hε => by
  have : ∀ i, P i {_ω | ε ≤ ‖(0 : F)‖} = 0 := fun i => by simp [not_le.mpr hε]
  simp only [this]; exact tendsto_const_nhds

/-- A deterministic family that converges to zero. -/
theorem small_det {x : ι → F} (h : Tendsto x l (𝓝 0)) : Small l P (fun i _ => x i) := fun ε hε => by
  have h' : ∀ᶠ i in l, ‖x i‖ < ε := (tendsto_order.mp (tendsto_zero_iff_norm_tendsto_zero.mp h)).2 ε hε
  refine tendsto_const_nhds.congr' (h'.mono fun i hi => ?_)
  simp [not_le.mpr hi]

theorem tight_bdd {C : ℝ} (h : ∀ᶠ i in l, ∀ ω, ‖X i ω‖ ≤ C) : Tight l P X := fun ε _ => by
  refine ⟨max C 0 + 1, by positivity, h.mono fun i hi => ?_⟩
  have : {ω | max C 0 + 1 ≤ ‖X i ω‖} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    linarith [hi ω, le_max_left C 0]
  rw [this]; simp

theorem tight_const (x : F) : Tight l P (fun _ _ => x) := tight_bdd (.of_forall fun _ _ => le_rfl)

/-- A small family times a tight one. -/
theorem Small.mul {Z : ∀ i, Ω i → ℝ} {X : ∀ i, Ω i → F} {Y : ∀ i, Ω i → G} (h : Small l P X) (k : Tight l P Y)
    (hZ : ∀ᶠ i in l, ∀ ω, ‖Z i ω‖ ≤ ‖X i ω‖ * ‖Y i ω‖) : Small l P Z := fun ε hε => by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨M, M0, hM⟩ := k (δ / 2) (ENNReal.half_pos hδ.ne')
  have hX := (ENNReal.tendsto_nhds_zero.mp (h (ε / M) (by positivity))) (δ / 2) (ENNReal.half_pos hδ.ne')
  filter_upwards [hM, hX, hZ] with i h1 h2 h3
  refine (cover (P i) fun ω hω hc => ?_).trans ((add_le_add h2 h1).trans_eq (ENNReal.add_halves δ))
  by_contra hc'
  rw [not_le] at hc hc'
  have a := h3 ω
  have : ‖X i ω‖ * ‖Y i ω‖ < ε / M * M := mul_lt_mul'' hc hc' (norm_nonneg _) (norm_nonneg _)
  rw [div_mul_cancel₀ _ M0.ne'] at this
  linarith

theorem Small.mul_tight {X Y : ∀ i, Ω i → ℝ} (h : Small l P X) (k : Tight l P Y) : Small l P (fun i ω => X i ω * Y i ω) :=
  h.mul k (.of_forall fun _ _ => (norm_mul _ _).le)

theorem Tight.mul_small {X Y : ∀ i, Ω i → ℝ} (h : Tight l P X) (k : Small l P Y) : Small l P (fun i ω => X i ω * Y i ω) :=
  k.mul h (.of_forall fun i ω => by rw [norm_mul, mul_comm])

theorem Tight.mul {X Y : ∀ i, Ω i → ℝ} (h : Tight l P X) (k : Tight l P Y) : Tight l P (fun i ω => X i ω * Y i ω) :=
    fun ε hε => by
  obtain ⟨M, M0, hM⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨N, N0, hN⟩ := k (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨M * N, by positivity, (hM.and hN).mono fun i hi => ?_⟩
  refine (cover (P i) fun ω hω hc => ?_).trans ((add_le_add hi.1 hi.2).trans_eq (ENNReal.add_halves ε))
  by_contra hc'
  rw [not_le] at hc hc'
  have := mul_lt_mul'' hc hc' (norm_nonneg _) (norm_nonneg _)
  rw [norm_mul] at hω; linarith

theorem Small.const_mul {X : ∀ i, Ω i → ℝ} (c : ℝ) (h : Small l P X) : Small l P (fun i ω => c * X i ω) :=
  (tight_const c).mul_small h

theorem Tight.const_mul {X : ∀ i, Ω i → ℝ} (c : ℝ) (h : Tight l P X) : Tight l P (fun i ω => c * X i ω) :=
  (tight_const c).mul h

theorem small_sum {κ : Type*} (s : Finset κ) {X : κ → ∀ i, Ω i → F} (h : ∀ k ∈ s, Small l P (X k)) :
    Small l P (fun i ω => ∑ k ∈ s, X k i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem tight_sum {κ : Type*} (s : Finset κ) {X : κ → ∀ i, Ω i → F} (h : ∀ k ∈ s, Tight l P (X k)) :
    Tight l P (fun i ω => ∑ k ∈ s, X k i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tight_const (0 : F)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- A finite tuple is small when its components are. -/
theorem small_pi {κ : Type*} [Fintype κ] {F : κ → Type*} [∀ k, SeminormedAddCommGroup (F k)] {X : ∀ i, Ω i → ∀ k, F k}
    (h : ∀ k, Small l P (fun i ω => X i ω k)) : Small l P X := by
  have := small_sum (l := l) (P := P) Finset.univ (X := fun k i ω => ‖X i ω k‖) fun k _ => small_norm.mpr (h k)
  refine this.of_le (.of_forall fun i ω => ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _)]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _)).mpr fun k =>
    Finset.single_le_sum (f := fun k => ‖X i ω k‖) (fun k _ => norm_nonneg _) (Finset.mem_univ k)

theorem tight_pi {κ : Type*} [Fintype κ] {F : κ → Type*} [∀ k, SeminormedAddCommGroup (F k)] {X : ∀ i, Ω i → ∀ k, F k}
    (h : ∀ k, Tight l P (fun i ω => X i ω k)) : Tight l P X := by
  have := tight_sum (l := l) (P := P) Finset.univ (X := fun k i ω => ‖X i ω k‖) fun k _ => tight_norm.mpr (h k)
  refine this.of_le (.of_forall fun i ω => ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _)]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _)).mpr fun k =>
    Finset.single_le_sum (f := fun k => ‖X i ω k‖) (fun k _ => norm_nonneg _) (Finset.mem_univ k)

/-- A function that is continuous at `x₀` of a family that converges to `x₀` in probability. -/
theorem Small.cont {x₀ : F} {g : F → G} (hg : ContinuousAt g x₀) (h : Small l P (fun i ω => X i ω - x₀)) :
    Small l P (fun i ω => g (X i ω) - g x₀) := fun ε hε => by
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ δ0) (fun _ => zero_le) fun i => ?_
  refine mono_set (P i) fun ω hω => ?_
  by_contra hc
  rw [not_le] at hc
  have := hδ (by rwa [dist_eq_norm] : dist (X i ω) x₀ < δ)
  rw [dist_eq_norm] at this; linarith

/-- Change of variables. -/
theorem Small.comp {X : ∀ i, Ω' i → F} (h : Small l P' X) {T : ∀ i, Ω i → Ω' i} (mT : ∀ i, Measurable (T i))
    (hT : ∀ᶠ i in l, (P i).map (T i) = P' i) : Small l P (fun i ω => X i (T i ω)) := fun ε hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hε) (.of_forall fun _ => zero_le)
    (hT.mono fun i hi => by rw [← hi]; exact Measure.le_map_apply (mT i).aemeasurable {ω | ε ≤ ‖X i ω‖})

theorem Tight.comp {X : ∀ i, Ω' i → F} (h : Tight l P' X) {T : ∀ i, Ω i → Ω' i} (mT : ∀ i, Measurable (T i))
    (hT : ∀ᶠ i in l, (P i).map (T i) = P' i) : Tight l P (fun i ω => X i (T i ω)) := fun ε hε => by
  obtain ⟨M, M0, hM⟩ := h ε hε
  refine ⟨M, M0, (hM.and hT).mono fun i hi => le_trans ?_ hi.1⟩
  rw [← hi.2]; exact Measure.le_map_apply (mT i).aemeasurable {ω | M ≤ ‖X i ω‖}

/-- A small family from a moment. -/
theorem small_of_lintegral {p : ℕ} (hp : p ≠ 0) (mX : ∀ i, AEMeasurable (fun ω => ‖X i ω‖) (P i))
    (h : Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ p) ∂P i) l (𝓝 0)) : Small l P X := fun ε hε => by
  have e0 : ENNReal.ofReal (ε ^ p) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hε p)).ne'
  have k := ENNReal.Tendsto.div_const h (b := ENNReal.ofReal (ε ^ p)) (.inr e0)
  rw [ENNReal.zero_div] at k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k (fun _ => zero_le) fun i => ?_
  refine (mono_set (P i) (q := fun ω => ENNReal.ofReal (ε ^ p) ≤ ENNReal.ofReal (‖X i ω‖ ^ p)) fun ω hω => ?_).trans
    (meas_ge_le_lintegral_div ((mX i).pow_const p).ennreal_ofReal e0 ENNReal.ofReal_ne_top)
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hω p)

/-- A tight family from a bounded second moment. -/
theorem tight_of_lintegral {B : ℝ≥0∞} (hB : B ≠ ∞) (mX : ∀ i, AEMeasurable (fun ω => ‖X i ω‖) (P i))
    (h : ∀ᶠ i in l, ∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ 2) ∂P i ≤ B) : Tight l P X := fun ε hε => by
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hB hε.ne')
  have N0 : (0 : ℝ) < N + 1 := by positivity
  refine ⟨N + 1, N0, h.mono fun i hi => ?_⟩
  have e0 : ENNReal.ofReal ((N + 1 : ℝ) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos N0 2)).ne'
  refine ((mono_set (P i) (q := fun ω => ENNReal.ofReal ((N + 1 : ℝ) ^ 2) ≤ ENNReal.ofReal (‖X i ω‖ ^ 2)) fun ω hω => ?_).trans
    (meas_ge_le_lintegral_div ((mX i).pow_const 2).ennreal_ofReal e0 ENNReal.ofReal_ne_top)).trans ?_
  · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ N0.le hω 2)
  · rcases eq_or_ne ε ∞ with rfl | e1
    · exact le_top
    rw [ENNReal.div_le_iff e0 ENNReal.ofReal_ne_top]
    refine hi.trans ?_
    have a : B ≤ N * ε := by
      have := (ENNReal.div_lt_iff (.inl hε.ne') (.inl e1)).mp hN; exact this.le
    refine a.trans ?_
    rw [mul_comm]
    gcongr
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

/-- The probability of the complement of a ball for a tight family with one member. -/
theorem tight_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → F} (hX : Measurable fun ω =>
    ‖X ω‖)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ M : ℝ, 0 < M ∧ P {ω | M ≤ ‖X ω‖} ≤ ε := by
  have h : Tendsto (fun n : ℕ => P {ω | (n : ℝ) ≤ ‖X ω‖}) atTop (𝓝 (P (⋂ n : ℕ, {ω | (n : ℝ) ≤ ‖X ω‖}))) :=
    tendsto_measure_iInter_atTop (fun n => (measurableSet_le measurable_const hX).nullMeasurableSet)
      (fun a b hab ω (hω : (b : ℝ) ≤ ‖X ω‖) => le_trans (by exact_mod_cast hab : (a : ℝ) ≤ b) hω) ⟨0, measure_ne_top _ _⟩
  have e : ⋂ n : ℕ, {ω | (n : ℝ) ≤ ‖X ω‖} = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    exact exists_nat_gt _
  rw [e, measure_empty] at h
  obtain ⟨n, hn, h1⟩ := (((tendsto_order.mp h).2 ε hε).and (eventually_ge_atTop 1)).exists
  exact ⟨n, by exact_mod_cast h1, hn.le⟩

end RTS.CoordProb
