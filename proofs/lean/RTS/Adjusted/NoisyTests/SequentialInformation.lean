import RTS.Adjusted.NoisyTests.SequentialBound

/-!
# The information bound for sequential rules (paper: `prop:f-batch-tests`, first step)

`L_n` is the log likelihood ratio of the first `n` terms. The rule stopped after at most `M` terms has the mean log likelihood
ratio `KL · E min(N, M)`, because the decision to draw term `j` is made before this term is seen. With `log x ≥ 1 - 1/x` this
gives `f log c - (c - 1) f' ≤ KL · E N` for every `c > 0`.
-/

open MeasureTheory ProbabilityTheory Real Finset InformationTheory Filter Topology
open scoped ENNReal NNReal

namespace RTS.SeqInfo

open SeqRule

variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y] {ν : Measure U} [IsProbabilityMeasure ν] {P P' : Measure Y}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {n : ℕ}

/-! ### The law of the past and of the next term -/

/-- The law of the randomization and the first `n` terms. -/
theorem map_hist (n : ℕ) : (run ν P).map (hist n) = ν.prod (Measure.pi fun _ : Fin n => P) := by
  have h : (hist n : U × (ℕ → Y) → U × (Fin n → Y)) = Prod.map id (fun y (i : Fin n) => y i) := rfl
  rw [run, h, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
  congr 1
  rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => P) (f := fun i : Fin n => (i : ℕ)) Fin.val_injective,
    Measure.infinitePi_eq_pi]

/-- Term `n + 1` has the law `P`. -/
theorem map_term (n : ℕ) : (run ν P).map (fun ω => ω.2 n) = P :=
  ((measurePreserving_eval_infinitePi (fun _ : ℕ => P) n).comp measurePreserving_snd).map_eq

/-- Term `n + 1` is independent of the randomization and the first `n` terms. -/
theorem indep (n : ℕ) : IndepFun (hist n) (fun ω : U × (ℕ → Y) => ω.2 n) (run ν P) := by
  have mg : Measurable fun (y : ℕ → Y) (i : Fin n) => y i := by fun_prop
  have mh : Measurable fun y : ℕ → Y => y n := by fun_prop
  have i1 : IndepFun (fun (y : ℕ → Y) (i : Fin n) => y i) (fun y => y n) (Measure.infinitePi fun _ : ℕ => P) := by
    have h := (iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ x => x) fun _ => measurable_id).indepFun_finset
        (range n) {n}
      (by simp) (fun i => measurable_pi_apply i)
    exact h.comp (φ := fun (y : range n → Y) (i : Fin n) => y ⟨i, mem_range.mpr i.2⟩) (ψ := fun y : ({n} : Finset ℕ) → Y =>
      y ⟨n, mem_singleton_self n⟩) (by fun_prop) (by fun_prop)
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_hist n).aemeasurable (by fun_prop)]
  have i2 := i1.map_prod_eq_prod_map_map mg.aemeasurable mh.aemeasurable
  have e : (run ν P).map (fun ω => (hist n ω, ω.2 n)) =
      ((ν.prod (Measure.infinitePi fun _ : ℕ => P)).map (Prod.map id fun y => ((fun i : Fin n => y i), y n))).map
        (MeasurableEquiv.prodAssoc (α := U) (β := Fin n → Y) (γ := Y)).symm := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have h : (hist n : U × (ℕ → Y) → U × (Fin n → Y)) = Prod.map id (fun y (i : Fin n) => y i) := rfl
  have p1 : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ => P).map fun (y : ℕ → Y) (i : Fin n) => y i) :=
    (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance
  have p2 : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ => P).map fun y : ℕ → Y => y n) :=
    (Measure.isProbabilityMeasure_map_iff mh.aemeasurable).mpr inferInstance
  rw [e, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, i2,
    ((measurePreserving_prodAssoc _ _ _).symm _).map_eq, h, run, ← Measure.map_prod_map _ _ measurable_id mg, Measure.map_id]
  congr 1
  exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => P) n).map_eq.trans (map_term (ν := ν) n).symm)

/-- The mean of a function of the next term over an event of the past. -/
theorem integral_next {l : Y → ℝ} (ml : Measurable l) {G : Set (U × (ℕ → Y))} (hG : MeasurableSet[past n] G) :
    ∫ ω in G, l (ω.2 n) ∂run ν P = (run ν P).real G * ∫ y, l y ∂P := by
  obtain ⟨T, hT, rfl⟩ := hG
  have mT : Measurable (T.indicator (1 : U × (Fin n → Y) → ℝ)) := measurable_one.indicator hT
  have i := (indep (ν := ν) (P := P) n).comp mT ml
  have h := i.integral_fun_mul_eq_mul_integral (mT.comp (measurable_hist n)).aestronglyMeasurable
    (ml.comp (by fun_prop)).aestronglyMeasurable
  have e1 : ∫ ω, (T.indicator (1 : U × (Fin n → Y) → ℝ) ∘ hist n) ω ∂run ν P = (run ν P).real (hist n ⁻¹' T) := by
    rw [← integral_indicator_one (measurable_hist n hT)]; rfl
  have e2 : ∫ ω, (l ∘ fun ω : U × (ℕ → Y) => ω.2 n) ω ∂run ν P = ∫ y, l y ∂P := by
    conv_rhs => rw [← map_term (ν := ν) (P := P) n]
    rw [integral_map (by fun_prop) ml.aestronglyMeasurable]; rfl
  rw [e1, e2] at h
  rw [← h, ← integral_indicator (measurable_hist n hT)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  by_cases hω : hist n ω ∈ T
  · have : ω ∈ hist n ⁻¹' T := hω
    simp [Set.indicator_of_mem this, Set.indicator_of_mem hω]
  · have : ω ∉ hist n ⁻¹' T := hω
    simp [Set.indicator_of_notMem this, Set.indicator_of_notMem hω]

/-! ### Change of measure -/

/-- If `ρ P ≤ P'`, then `ρ(y_1) ⋯ ρ(y_n) P^n ≤ P'^n`. -/
theorem lintegral_pi_le {ρ : Y → ℝ≥0∞} (mρ : Measurable ρ) (h : P.withDensity ρ ≤ P') (n : ℕ) {F : (Fin n → Y) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ y, F y * ∏ i, ρ (y i) ∂(Measure.pi fun _ => P) ≤ ∫⁻ y, F y ∂(Measure.pi fun _ => P') := by
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]; simp
  | succ n ih =>
    have e1 := ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) 0).symm _).lintegral_comp
      (f := fun y => F y * ∏ i, ρ (y i)) (by fun_prop)
    have e2 := ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P') 0).symm _).lintegral_comp hF
    have mc : Measurable fun p : Y × (Fin n → Y) => (Fin.cons p.1 p.2 : Fin (n + 1) → Y) := by
      refine measurable_pi_iff.mpr fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; fun_prop
      · simp only [Fin.cons_succ]; fun_prop
    have c : ∀ p : Y × (Fin n → Y), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Y) 0).symm p = Fin.cons p.1 p.2 :=
      fun p => by simp [MeasurableEquiv.piFinSuccAbove]
    rw [← e1, ← e2]
    simp only [c, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
    have m2 : Measurable fun y0 : Y => ∫⁻ y, F (Fin.cons y0 y) ∂(Measure.pi fun _ : Fin n => P') :=
      Measurable.lintegral_prod_right' (f := fun p : Y × (Fin n → Y) => F (Fin.cons p.1 p.2)) (hF.comp mc)
    calc _ = ∫⁻ y0, ρ y0 * ∫⁻ y, F (Fin.cons y0 y) * ∏ i, ρ (y i) ∂(Measure.pi fun _ : Fin n => P) ∂P := by
          refine lintegral_congr fun y0 => ?_
          have mm : Measurable fun y : Fin n → Y => F (Fin.cons y0 y) * ∏ i, ρ (y i) :=
            (hF.comp (mc.comp measurable_prodMk_left)).mul (by fun_prop)
          rw [← lintegral_const_mul _ mm]
          exact lintegral_congr fun y => by ring
      _ ≤ ∫⁻ y0, ρ y0 * ∫⁻ y, F (Fin.cons y0 y) ∂(Measure.pi fun _ : Fin n => P') ∂P :=
          lintegral_mono fun y0 => mul_le_mul' le_rfl (ih (hF.comp (mc.comp measurable_prodMk_left)))
      _ = ∫⁻ y0, ∫⁻ y, F (Fin.cons y0 y) ∂(Measure.pi fun _ : Fin n => P') ∂(P.withDensity ρ) :=
          (lintegral_withDensity_eq_lintegral_mul _ mρ m2).symm
      _ ≤ _ := lintegral_mono' h le_rfl

/-- The likelihood ratio of the first `n` terms on an event that they determine. -/
theorem change {ρ : Y → ℝ≥0∞} (mρ : Measurable ρ) (h : P.withDensity ρ ≤ P') {G : Set (U × (ℕ → Y))}
    (hG : MeasurableSet[past n] G) :
    ∫⁻ ω in G, ∏ i ∈ range n, ρ (ω.2 i) ∂run ν P ≤ run ν P' G := by
  obtain ⟨T, hT, rfl⟩ := hG
  have mF : Measurable (T.indicator (1 : U × (Fin n → Y) → ℝ≥0∞)) := measurable_one.indicator hT
  have mH : Measurable fun p : U × (Fin n → Y) => T.indicator 1 p * ∏ i, ρ (p.2 i) := mF.mul (by fun_prop)
  have e : ∫⁻ ω in hist n ⁻¹' T, ∏ i ∈ range n, ρ (ω.2 i) ∂run ν P =
      ∫⁻ p, T.indicator 1 p * ∏ i, ρ (p.2 i) ∂(ν.prod (Measure.pi fun _ : Fin n => P)) := by
    rw [← map_hist, lintegral_map mH (measurable_hist n), ← lintegral_indicator (measurable_hist n hT)]
    refine lintegral_congr fun ω => ?_
    have p : ∏ i ∈ range n, ρ (ω.2 i) = ∏ i : Fin n, ρ ((hist n ω).2 i) :=
        (Fin.prod_univ_eq_prod_range (fun i => ρ (ω.2 i)) n).symm
    by_cases hω : hist n ω ∈ T
    · rw [Set.indicator_of_mem (show ω ∈ hist n ⁻¹' T from hω), Set.indicator_of_mem hω, p, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem (show ω ∉ hist n ⁻¹' T from hω), Set.indicator_of_notMem hω, zero_mul]
  rw [e, lintegral_prod _ mH.aemeasurable]
  calc _ ≤ ∫⁻ u, ∫⁻ y, T.indicator 1 (u, y) ∂(Measure.pi fun _ : Fin n => P') ∂ν :=
        lintegral_mono fun u => lintegral_pi_le mρ h n (mF.comp measurable_prodMk_left)
    _ = (ν.prod (Measure.pi fun _ : Fin n => P')) T := by
        rw [← lintegral_prod _ mF.aemeasurable, lintegral_indicator_one hT]
    _ = _ := by rw [← map_hist, Measure.map_apply (measurable_hist n) hT]

/-- The log likelihood ratio of two laws with a finite divergence. -/
theorem exists_ratio {K : ℝ} (K0 : 0 ≤ K) (hK : klDiv P P' ≤ ENNReal.ofReal K) : ∃ l : Y → ℝ, Measurable l ∧ Integrable l P ∧
    ∫ y, l y ∂P ≤ K ∧ P.withDensity (fun y => ENNReal.ofReal (exp (-l y))) ≤ P' := by
  obtain ⟨ac, il⟩ := klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK)
  refine ⟨llr P P', measurable_llr _ _, il, ?_, ?_⟩
  · rw [← toReal_klDiv_of_measure_eq ac (by rw [measure_univ, measure_univ])]
    exact ENNReal.toReal_le_of_le_ofReal K0 hK
  · refine le_trans (le_of_eq (withDensity_congr_ae ?_)) (Measure.withDensity_rnDeriv_le P' P)
    filter_upwards [exp_neg_llr ac, Measure.rnDeriv_lt_top P' P] with y h1 h2
    rw [h1, ENNReal.ofReal_toReal h2.ne]

/-! ### The bound -/

variable {l : Y → ℝ}

/-- The log likelihood ratio of the first `n` terms. -/
noncomputable def L (l : Y → ℝ) (n : ℕ) (ω : U × (ℕ → Y)) : ℝ := ∑ i ∈ range n, l (ω.2 i)

theorem integrable_term (il : Integrable l P) (i : ℕ) : Integrable (fun ω : U × (ℕ → Y) => l (ω.2 i)) (run ν P) := by
  have : Integrable l ((run ν P).map fun ω => ω.2 i) := by rw [map_term]; exact il
  exact this.comp_measurable (by fun_prop)

theorem integrable_L (il : Integrable l P) (n : ℕ) : Integrable (L l n) (run ν P) :=
  integrable_finsetSum _ fun i _ => integrable_term il i

/-- `log x ≥ 1 - 1/x` at `x = e^{L_n} / c`, integrated over an event that the first `n` terms determine. -/
theorem piece (ml : Measurable l) (il : Integrable l P) (h : P.withDensity (fun y => ENNReal.ofReal (exp (-l y))) ≤ P')
    {G : Set (U × (ℕ → Y))} (hG : MeasurableSet[past n] G) {c : ℝ} (c0 : 0 < c) :
    (log c + 1) * (run ν P).real G - c * (run ν P').real G ≤ ∫ ω in G, L l n ω ∂run ν P := by
  have mL : Measurable (L l n : U × (ℕ → Y) → ℝ) := by unfold L; fun_prop
  have b : ∫⁻ ω in G, ENNReal.ofReal (exp (-L l n ω)) ∂run ν P ≤ run ν P' G := by
    refine le_trans (le_of_eq ?_) (change (ρ := fun y => ENNReal.ofReal (exp (-l y))) (by fun_prop) h hG)
    refine lintegral_congr fun ω => ?_
    rw [L, ← sum_neg_distrib, exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le]
  have ie : IntegrableOn (fun ω => exp (-L l n ω)) G (run ν P) := by
    have m : Measurable fun ω : U × (ℕ → Y) => exp (-L l n ω) := by fun_prop
    refine ⟨m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le)]
    exact b.trans_lt (measure_lt_top _ _)
  have b' : ∫ ω in G, exp (-L l n ω) ∂run ν P ≤ (run ν P').real G := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (exp_pos _).le) ie.1]
    exact ENNReal.toReal_mono (measure_ne_top _ _) b
  have pt : ∀ ω : U × (ℕ → Y), (log c + 1) - c * exp (-L l n ω) ≤ L l n ω := fun ω => by
    have := add_one_le_exp (log c - L l n ω)
    rw [sub_eq_add_neg, exp_add, exp_log c0] at this; linarith
  have i1 : IntegrableOn (fun ω : U × (ℕ → Y) => (log c + 1) - c * exp (-L l n ω)) G (run ν P) :=
    (integrable_const _).sub (ie.const_mul c)
  have h1 := setIntegral_mono i1 (integrable_L il n).integrableOn pt
  rw [integral_sub (integrable_const _) (ie.const_mul c), integral_const_mul, setIntegral_const, smul_eq_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left b' c0.le]

/-- An average over the runs with at least `n` terms splits by the decision after `n` terms. -/
theorem split_integral (R : Rule U Y) (Q : Measure (U × (ℕ → Y))) {g : U × (ℕ → Y) → ℝ} (ig : Integrable g Q) (n : ℕ) :
    ∫ ω in R.reach n, g ω ∂Q = ∫ ω in R.accAt n, g ω ∂Q + ∫ ω in R.rejAt n, g ω ∂Q + ∫ ω in R.reach (n + 1), g ω ∂Q := by
  have m1 := past_le n _ (R.past_accAt n)
  have m2 := past_le n _ (R.past_rejAt n)
  have m3 := past_le n _ (R.past_reach_succ n)
  rw [R.reach_split n, setIntegral_union (R.disj2 n) m3 ig.integrableOn ig.integrableOn,
    setIntegral_union (R.disj1 n) m2 ig.integrableOn ig.integrableOn]

theorem split_measure (R : Rule U Y) (Q : Measure (U × (ℕ → Y))) [IsProbabilityMeasure Q] (n : ℕ) :
    Q.real (R.reach n) = Q.real (R.accAt n) + Q.real (R.rejAt n) + Q.real (R.reach (n + 1)) := by
  have := split_integral R Q (g := fun _ => 1) (integrable_const _) n
  simpa using this

/-- The rule stopped after at most `M` terms. The left side has the runs that stop with an acceptance and the runs that go on. -/
theorem upto (ml : Measurable l) (il : Integrable l P) (h : P.withDensity (fun y => ENNReal.ofReal (exp (-l y))) ≤ P')
    (R : Rule U Y) {c : ℝ} (c0 : 0 < c) (M : ℕ) :
    ∑ n ∈ range M, (log c * (run ν P).real (R.accAt n) - (c - 1) * (run ν P').real (R.accAt n)) +
      (∫ ω in R.reach M, L l M ω ∂run ν P - ((run ν P).real (R.reach M) - (run ν P').real (R.reach M))) ≤
      (∫ y, l y ∂P) * ∑ n ∈ range M, (run ν P).real (R.reach (n + 1)) := by
  induction M with
  | zero => simp [Rule.reach_zero, L]
  | succ M ih =>
    have s1 := split_integral R (run ν P) (integrable_L il M) M
    have s2 := split_measure R (run ν P) M
    have s3 := split_measure R (run ν P') M
    have a := piece (ν := ν) ml il h (R.past_accAt M) c0
    have r := piece (ν := ν) ml il h (R.past_rejAt M) one_pos
    have e : ∫ ω in R.reach (M + 1), L l (M + 1) ω ∂run ν P =
        ∫ ω in R.reach (M + 1), L l M ω ∂run ν P + (run ν P).real (R.reach (M + 1)) * ∫ y, l y ∂P := by
      rw [← integral_next ml (R.past_reach_succ M),
          ← integral_add (integrable_L il M).integrableOn (integrable_term il M).integrableOn]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      simp only [L, sum_range_succ]
    rw [log_one, zero_add, one_mul, one_mul] at r
    rw [sum_range_succ, sum_range_succ, e, mul_add]
    linarith

/-- The acceptance probability is the sum over the number of terms. -/
theorem tendsto_prob (R : Rule U Y) (ν : Measure U) [IsProbabilityMeasure ν] (P : Measure Y) [IsProbabilityMeasure P] :
    Tendsto (fun M => ∑ n ∈ range M, (run ν P).real (R.accAt n)) atTop (𝓝 (R.prob ν P).toReal) := by
  have e : R.prob ν P = ∑' n, run ν P (R.accAt n) := by
    rw [Rule.prob, R.accepts_eq, measure_iUnion R.accAt_disjoint fun n => past_le n _ (R.past_accAt n)]
  have f : ∑' n, run ν P (R.accAt n) ≠ ∞ := e ▸ measure_ne_top _ _
  rw [e, ENNReal.tsum_toReal_eq fun n => measure_ne_top _ _]
  exact (ENNReal.hasSum_toReal f).tendsto_sum_nat

/-- **The information bound.** For terms with `KL(P | P') ≤ K` and every `c > 0`, the acceptance probabilities `f` under `P`
and `f'` under `P'` satisfy `f log c - (c - 1) f' ≤ K · E N`, where `E N` is the mean number of terms under `P`. -/
theorem info {K : ℝ} (K0 : 0 ≤ K) (hK : klDiv P P' ≤ ENNReal.ofReal K) (R : Rule U Y) (hN : R.terms ν P ≠ ∞) {c : ℝ}
    (c0 : 0 < c) :
    log c * (R.prob ν P).toReal - (c - 1) * (R.prob ν P').toReal ≤ K * (R.terms ν P).toReal := by
  obtain ⟨l, ml, il, lK, hl⟩ := exists_ratio K0 hK
  have b : ∀ M, ∑ n ∈ range M, (log c * (run ν P).real (R.accAt n) - (c - 1) * (run ν P').real (R.accAt n)) ≤
      K * (R.terms ν P).toReal := fun M => by
    have h1 := upto (ν := ν) ml il hl R c0 M
    have h2 := piece (ν := ν) ml il hl (R.past_reach M) one_pos
    rw [log_one, zero_add, one_mul, one_mul] at h2
    have h3 : 0 ≤ ∑ n ∈ range M, (run ν P).real (R.reach (n + 1)) := sum_nonneg fun n _ => measureReal_nonneg
    have h4 : ∑ n ∈ range M, (run ν P).real (R.reach (n + 1)) ≤ (R.terms ν P).toReal := by
      rw [R.terms_eq] at hN ⊢
      have := ENNReal.toReal_mono hN (ENNReal.sum_le_tsum (f := fun n => run ν P (R.reach (n + 1))) (range M))
      rwa [ENNReal.toReal_sum fun n _ => measure_ne_top _ _] at this
    calc _ ≤ (∫ y, l y ∂P) * ∑ n ∈ range M, (run ν P).real (R.reach (n + 1)) := by linarith
      _ ≤ K * ∑ n ∈ range M, (run ν P).real (R.reach (n + 1)) := mul_le_mul_of_nonneg_right lK h3
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 K0
  have t := ((tendsto_prob R ν P).const_mul (log c)).sub ((tendsto_prob R ν P').const_mul (c - 1))
  refine le_of_tendsto t (.of_forall fun M => ?_)
  have := b M
  rwa [sum_sub_distrib, ← mul_sum, ← mul_sum] at this

end RTS.SeqInfo
