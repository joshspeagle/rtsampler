import RTS.Adjusted.NoisyTests.SequentialPair

/-!
# Terms with two values (paper: the text after `prop:sequential`)

The information condition of `prop:sequential` cannot be dropped. Let each term be `w + t` or `w - t` with probability `1/2`, so
that it has the mean `w` and the variance `t²`. The rule `both` draws until it has seen two different values. Their mean is `w`,
and the rule accepts with probability `min(1, e^{-w})`. This is the exact Metropolis-Hastings test, and the mean number of terms
is `3` for every `t ≠ 0`.
-/

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped ENNReal NNReal

namespace RTS.SeqTwoValues

open SeqRule

/-- The law of a term: `w + t` or `w - t` with probability `1/2` each. -/
noncomputable def two (t w : ℝ) : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (w + t) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (w - t)

instance (t w : ℝ) : IsProbabilityMeasure (two t w) := ⟨by
  simp only [two, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]⟩

theorem integral_two (t w : ℝ) (f : ℝ → ℝ) : ∫ y, f y ∂two t w = (f (w + t) + f (w - t)) / 2 := by
  rw [two, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring

/-- The mean of a term is `w` and its mean squared deviation from `w` is `t²`. -/
theorem moments (t w : ℝ) : ∫ y, y ∂two t w = w ∧ ∫ y, (y - w) ^ 2 ∂two t w = t ^ 2 := by
  rw [integral_two t w (fun y => y), integral_two t w fun y => (y - w) ^ 2]
  constructor <;> ring

theorem two_plus {t : ℝ} (ht : t ≠ 0) (w : ℝ) : two t w {w + t} = 2⁻¹ := by
  have h : w - t ≠ w + t := fun h => ht (by linarith)
  simp [two, h]

theorem two_minus {t : ℝ} (ht : t ≠ 0) (w : ℝ) : two t w {w - t} = 2⁻¹ := by
  have h : w + t ≠ w - t := fun h => ht (by linarith)
  simp [two, h]

theorem two_ae (t w : ℝ) : ∀ᵐ y ∂two t w, y = w + t ∨ y = w - t := by
  rw [two, ae_add_measure_iff]
  constructor <;> refine Measure.ae_smul_measure ?_ _ <;> rw [ae_dirac_iff (by measurability)] <;> simp

/-- Draw until two different values have been seen, then accept if `u < min(1, e^{-m})`, where `m` is their mean. -/
noncomputable def both : Rule ℝ ℝ where
  act n := match n with
    | 0 => fun _ => .next
    | n + 1 => fun p => if ∀ i, p.2 i = p.2 0 then .next else
        if p.1 < min 1 (exp (-((p.2 0 + p.2 (Fin.last n)) / 2))) then .accept else .reject
  meas n := by
    cases n with
    | zero => exact measurable_const
    | succ n =>
      refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
      · rw [Set.setOf_forall]
        exact MeasurableSet.iInter fun i => measurableSet_eq_fun (by fun_prop) (by fun_prop)
      · exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem act_succ (n : ℕ) (ω : ℝ × (ℕ → ℝ)) : both.act (n + 1) (hist (n + 1) ω) = if ∀ i ≤ n, ω.2 i = ω.2 0 then .next else
    if ω.1 < min 1 (exp (-((ω.2 0 + ω.2 n) / 2))) then .accept else .reject := by
  have h : (∀ i : Fin (n + 1), (hist (n + 1) ω).2 i = (hist (n + 1) ω).2 0) ↔ ∀ i ≤ n, ω.2 i = ω.2 0 :=
    ⟨fun h i hi => h ⟨i, by omega⟩, fun h i => h i (by omega)⟩
  simp only [both, h]
  rfl

theorem mem_reach (n : ℕ) (ω : ℝ × (ℕ → ℝ)) : ω ∈ both.reach (n + 1) ↔ ∀ i < n, ω.2 i = ω.2 0 := by
  constructor
  · intro h i hi
    have := h (i + 1) (by omega)
    rw [act_succ] at this
    split_ifs at this with h1
    exact h1 i le_rfl
  · intro h k hk
    cases k with
    | zero => rfl
    | succ k => rw [act_succ, ite_eq_left fun i hi => h i (by omega)]

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem run_snd (P : Measure ℝ) [IsProbabilityMeasure P] {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    run ν P {ω | ω.2 ∈ A} = Measure.infinitePi (fun _ : ℕ => P) A := by
  have : {ω : ℝ × (ℕ → ℝ) | ω.2 ∈ A} = Set.univ ×ˢ A := by ext; simp
  rw [this, run, Measure.prod_prod, measure_univ, one_mul]

/-- The first `n ≥ 1` terms are equal with probability `2 (1/2)ⁿ`. -/
theorem equal {t : ℝ} (ht : t ≠ 0) (w : ℝ) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ => two t w) {y | ∀ i < n + 1, y i = y 0} = 2 * 2⁻¹ ^ (n + 1) := by
  have cyl : ∀ v, two t w {v} = 2⁻¹ →
      Measure.infinitePi (fun _ : ℕ => two t w) (Set.pi (range (n + 1)) fun _ => {v}) = 2⁻¹ ^ (n + 1) := fun v hv => by
    rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton v]
    simp [hv]
  have h0 : ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ => two t w), y 0 = w + t ∨ y 0 = w - t :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => two t w) 0).quasiMeasurePreserving.ae (two_ae t w)
  have e : ({y | ∀ i < n + 1, y i = y 0} : Set (ℕ → ℝ)) =ᵐ[Measure.infinitePi (fun _ : ℕ => two t w)]
      ((Set.pi (range (n + 1)) fun _ => {w + t}) ∪ Set.pi (range (n + 1)) fun _ => {w - t} : Set (ℕ → ℝ)) := by
    filter_upwards [h0] with y hy
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hy with hy | hy
      · exact Or.inl fun i hi => (h i (by simpa using hi)).trans hy
      · exact Or.inr fun i hi => (h i (by simpa using hi)).trans hy
    · rcases h with h | h <;> exact fun i hi => (h i (by simpa using hi)).trans (h 0 (by simp)).symm
  rw [measure_congr e, measure_union, cyl _ (two_plus ht w), cyl _ (two_minus ht w), two_mul]
  · rw [Set.disjoint_left]
    intro y h1 h2
    have a := h1 0 (by simp)
    have b := h2 0 (by simp)
    simp only [Set.mem_singleton_iff] at a b
    exact ht (by linarith)
  · exact MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_singleton _

/-- The mean number of terms is `3`. -/
theorem terms_eq {t : ℝ} (ht : t ≠ 0) (w : ℝ) : both.terms ν (two t w) = 3 := by
  have m : ∀ n, MeasurableSet {y : ℕ → ℝ | ∀ i < n, y i = y 0} := fun n => by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h : ∀ n, run ν (two t w) (both.reach (n + 1)) =
      Measure.infinitePi (fun _ : ℕ => two t w) {y | ∀ i < n, y i = y 0} := fun n => by
    rw [← run_snd (ν := ν) _ (m n)]
    congr 1; ext ω; exact mem_reach n ω
  rw [Rule.terms_eq, tsum_eq_zero_add' ENNReal.summable, h 0]
  simp only [h, equal ht w, not_lt_zero, false_implies, implies_true, Set.setOf_true, measure_univ]
  have : ∀ n : ℕ, (2 * 2⁻¹ ^ (n + 1) : ℝ≥0∞) = 2⁻¹ ^ n := fun n => by
    rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [tsum_congr this, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  norm_num

/-- Almost surely the terms have only two values, and both appear. -/
theorem ae_both {t : ℝ} (ht : t ≠ 0) (w : ℝ) : ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ => two t w),
    (∀ i, y i = w + t ∨ y i = w - t) ∧ ∃ i, y i ≠ y 0 := by
  refine (ae_all_iff.mpr fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => two t w) i).quasiMeasurePreserving.ae (two_ae t w)).and ?_
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n : ℕ => (2 * 2⁻¹ ^ (n + 1) : ℝ≥0∞)) ?_ fun n => ?_) zero_le
  · have := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp)).comp (tendsto_add_atTop_nat 1)
    simpa using ENNReal.Tendsto.const_mul this (Or.inr ENNReal.ofNat_ne_top) (a := 2)
  · rw [← equal ht w n]
    exact measure_mono fun y hy i _ => not_not.mp fun h => hy ⟨i, h⟩

/-- **The rule is the exact Metropolis-Hastings test.** -/
theorem prob_eq {t : ℝ} (ht : t ≠ 0) (w : ℝ) :
    both.prob (volume.restrict (Set.Icc 0 1)) (two t w) = ENNReal.ofReal (min 1 (exp (-w))) := by
  have key : both.accepts =ᵐ[run (volume.restrict (Set.Icc 0 1)) (two t w)]
      ({ω | ω.1 < min 1 (exp (-w))} : Set (ℝ × (ℕ → ℝ))) := by
    have a := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
      (ν := Measure.infinitePi (fun _ : ℕ => two t w))).ae (ae_both ht w)
    filter_upwards [a] with ω hω
    obtain ⟨h1, h2⟩ := hω
    have sum : ∀ n, ω.2 n ≠ ω.2 0 → (ω.2 0 + ω.2 n) / 2 = w := fun n hn => by
      rcases h1 0 with a | a <;> rcases h1 n with b | b <;> first | exact absurd (b.trans a.symm) hn | (rw [a, b]; ring)
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨n, hn, hk⟩
      cases n with
      | zero => cases hn
      | succ n =>
        rw [act_succ] at hn
        split_ifs at hn with c1 c2
        have : ω.2 n ≠ ω.2 0 := fun e => c1 fun i hi => by
          rcases hi.lt_or_eq with hi | rfl
          · exact (mem_reach n ω).mp hk i hi
          · exact e
        rwa [sum n this] at c2
    · classical
      have hn := Nat.find_spec h2
      have hm := fun k => Nat.find_min h2 (m := k)
      set n := Nat.find h2
      refine ⟨n + 1, ?_, fun k hk => (mem_reach n ω).mpr (fun i hi => not_not.mp (hm i hi)) k hk⟩
      rw [act_succ, ite_eq_right fun c => hn (c n le_rfl), sum n hn]
      exact ite_eq_left h
  have q0 : 0 ≤ min 1 (exp (-w)) := le_min zero_le_one (exp_pos _).le
  have q1 : min 1 (exp (-w)) ≤ 1 := min_le_left _ _
  have e : {ω : ℝ × (ℕ → ℝ) | ω.1 < min 1 (exp (-w))} = Set.Iio (min 1 (exp (-w))) ×ˢ Set.univ := by ext; simp
  have i : Set.Iio (min 1 (exp (-w))) ∩ Set.Icc 0 1 = Set.Ico 0 (min 1 (exp (-w))) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]; constructor
    · rintro ⟨a, b, -⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a, (b.trans_le q1).le⟩
  haveI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  rw [Rule.prob, measure_congr key, e, run, Measure.prod_prod, measure_univ, mul_one,
    Measure.restrict_apply measurableSet_Iio, i, Real.volume_Ico, sub_zero]

/-- **Two values.** For every `t ≠ 0` the rule satisfies detailed balance at every log ratio, accepts with probability
`min(1, e^{-w})` and draws three terms on average. The left side of the pair bound of `prop:sequential` at `w = 0` is `2`, and its
right side `4 (3 + 3) / t²` tends to `0` as `t` grows. -/
theorem two_values {t : ℝ} (ht : t ≠ 0) (w : ℝ) :
    SeqPair.Balanced both (volume.restrict (Set.Icc 0 1)) (two t) w ∧
    both.prob (volume.restrict (Set.Icc 0 1)) (two t w) = ENNReal.ofReal (min 1 (exp (-w))) ∧
    both.terms (volume.restrict (Set.Icc 0 1)) (two t w) = 3 := by
  haveI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨?_, prob_eq ht w, terms_eq ht w⟩
  rw [SeqPair.Balanced, prob_eq ht, prob_eq ht, ← ENNReal.ofReal_mul (exp_pos _).le, neg_neg]
  congr 1
  rw [mul_min_of_nonneg _ _ (exp_pos _).le, mul_one, ← exp_add, neg_add_cancel, exp_zero, min_comm]

end RTS.SeqTwoValues
