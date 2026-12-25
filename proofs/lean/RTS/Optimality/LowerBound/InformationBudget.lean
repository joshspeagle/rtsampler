import RTS.Optimality.LowerBound.LocalMinimax

/-!
# A method with an information budget (paper: `thm:info`)

`Method.capped O I y` asks the questions of a method as long as their information stays within the budget `I`. The first question that exceeds
the budget is not asked any more, the method stops, and its estimate is the number `y`. On the event that the original method stays within
the budget both methods have the same run and the same estimate. The stopped method is used to replace a condition on the mean
information at all parameters near zero by a condition at the parameter zero that holds with high probability.

* `capped_spent`: the information of the stopped method is at most `I`.
* `capped_mse`: its mean squared error is at most that of the original method plus `(y - z)² P_ε (budget exceeded)`.
* `exceed`: `P_ε (budget exceeded)² ≤ exp (ε² I) P_0 (budget exceeded)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoOracle

open CostSequential CostOracle CostGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Method

variable (M : Method E) (O : Family E)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The information of the first `n + 1` questions depends on the first `n` answers only. -/
theorem info_cut (n : ℕ) (x : M.W × (ℕ → E)) :
    M.info O (n + 1) (x.1, fun j => if j < n then x.2 j else 0) = M.info O (n + 1) x := by
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  congr 3
  ext j
  by_cases h : j < k
  · simp [h, h.trans_le hk]
  · simp [h]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem info_mono {m n : ℕ} (h : m ≤ n) (x : M.W × (ℕ → E)) : M.info O m x ≤ M.info O n x :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => O.gain_nonneg _

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The information of the first `n` questions of a run, computed from the start and all answers. -/
theorem info_record (ε : ℝ) (n : ℕ) (ω : M.W × (ℕ → E)) : M.info O n (M.record O ε ω) = M.gained O ε n ω := by
  refine sum_congr rfl fun k _ => ?_
  rw [ask, hist_eq]
  rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem info_hist (ε : ℝ) (n : ℕ) (ω : M.W × (ℕ → E)) : M.info O (n + 1) (ω.1, M.hist O ε n ω) = M.gained O ε (n + 1) ω := by
  have h := M.info_cut O n (M.record O ε ω)
  rw [M.info_record] at h
  rw [hist_eq]
  exact h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem gained_mono (ε : ℝ) {m n : ℕ} (h : m ≤ n) (ω : M.W × (ℕ → E)) : M.gained O ε m ω ≤ M.gained O ε n ω := by
  rw [← info_record, ← info_record]; exact M.info_mono O h _

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem hist_succ (ε : ℝ) (n : ℕ) (ω : M.W × (ℕ → E)) : M.hist O ε (n + 1) ω =
    Function.update (M.hist O ε n ω) n (O.ans ε (M.rule n (ω.1, M.hist O ε n ω)) (ω.2 n)) := by
  rw [hist, run_succ]; rfl

open scoped Classical in
/-- **The method with an information budget.** It asks the questions of `M` as long as their information is at most `I`. Then it stops
and returns the number `y`. -/
noncomputable abbrev capped (I y : ℝ) : Method E where
  W := M.W
  start := M.start
  rule k x := if M.info O (k + 1) x ≤ I then M.rule k x else (0, 0)
  mr k := Measurable.ite (measurableSet_le (M.measurable_info O (k + 1)) measurable_const) (M.mr k) measurable_const
  est x := if ∀ n, M.info O n x ≤ I then M.est x else y
  me := by
    refine Measurable.ite ?_ M.me measurable_const
    have : {x | ∀ n, M.info O n x ≤ I} = ⋂ n, {x | M.info O n x ≤ I} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun n => measurableSet_le (M.measurable_info O n) measurable_const

variable {M O} {I y ε : ℝ} {ω : M.W × (ℕ → E)}

/-- Within the budget both methods have the same answers. -/
theorem capped_hist {n : ℕ} (h : M.gained O ε n ω ≤ I) : (M.capped O I y).hist O ε n ω = M.hist O ε n ω := by
  induction n with
  | zero => rw [hist_eq, hist_eq]; simp
  | succ n ih =>
    have ih := ih ((M.gained_mono O ε n.le_succ ω).trans h)
    have k : (M.capped O I y).rule n (ω.1, M.hist O ε n ω) = M.rule n (ω.1, M.hist O ε n ω) :=
      if_pos (by rw [info_hist]; exact h)
    rw [hist_succ, hist_succ, ih, k]

theorem capped_record (h : ∀ n, M.gained O ε n ω ≤ I) : (M.capped O I y).record O ε ω = M.record O ε ω := by
  refine Prod.ext rfl (funext fun n => ?_)
  have k : (M.capped O I y).ask O ε n ω = M.ask O ε n ω := by
    rw [ask, capped_hist (h n)]
    exact if_pos (by rw [info_hist]; exact h _)
  change O.ans ε ((M.capped O I y).ask O ε n ω) (ω.2 n) = O.ans ε (M.ask O ε n ω) (ω.2 n)
  rw [k]

/-- **The information of the stopped method is at most `I`** in every run. -/
theorem capped_gained (I0 : 0 ≤ I) (n : ℕ) : (M.capped O I y).gained O ε n ω ≤ I := by
  induction n with
  | zero => simpa [gained] using I0
  | succ n ih =>
    by_cases h : M.info O (n + 1) (ω.1, (M.capped O I y).hist O ε n ω) ≤ I
    · refine le_trans (sum_le_sum fun k hk => ?_) h
      have hk : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have e : (fun j => if j < k then (M.capped O I y).hist O ε n ω j else 0) = (M.capped O I y).hist O ε k ω := by
        rw [hist_eq, hist_eq]
        ext j
        by_cases h : j < k
        · simp [h, h.trans_le hk]
        · simp [h]
      change _ ≤ O.gain (M.rule k (ω.1, fun j => if j < k then (M.capped O I y).hist O ε n ω j else 0))
      rw [e, ask]
      change O.gain (if _ then _ else _) ≤ _
      split_ifs
      · exact le_rfl
      · simpa [Family.gain] using O.gain_nonneg _
    · have k : (M.capped O I y).ask O ε n ω = (0, 0) := if_neg h
      rw [gained, sum_range_succ, k]
      simpa [Family.gain, gained] using ih

/-- The mean information of the stopped method is at most `I` at every parameter. -/
theorem capped_spent (I0 : 0 ≤ I) : (M.capped O I y).spent O (fun x => ‖O.u x‖ ^ 2) ε ≤ ENNReal.ofReal I := by
  refine (lintegral_mono fun ω => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (capped_gained (M := M) (O := O) (y := y) (ε := ε) (ω := ω) I0 n))
  rw [gained, ENNReal.ofReal_sum_of_nonneg fun _ _ => O.gain_nonneg _]
  refine sum_congr rfl fun k _ => ?_
  rw [Family.gain, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- The stopped method records whether the budget was exceeded. -/
theorem capped_exceed (I0 : 0 ≤ I) :
    (∃ n, I < M.info O n ((M.capped O I y).record O ε ω)) ↔ ∃ n, I < M.gained O ε n ω := by
  classical
  constructor
  · rintro ⟨n, hn⟩
    by_contra h
    push_neg at h
    rw [capped_record h, info_record] at hn
    exact absurd (h n) (not_le.mpr hn)
  · intro h
    obtain ⟨n, hn, hm⟩ : ∃ n, I < M.gained O ε n ω ∧ ∀ m < n, M.gained O ε m ω ≤ I :=
      ⟨Nat.find h, Nat.find_spec h, fun m hm => not_lt.mp (Nat.find_min h hm)⟩
    rcases n with - | n
    · simp only [gained, range_zero, sum_empty] at hn
      exact absurd I0 (not_le.mpr hn)
    · refine ⟨n + 1, ?_⟩
      have e : (fun j => if j < n then ((M.capped O I y).record O ε ω).2 j else 0) = M.hist O ε n ω := by
        rw [← capped_hist (y := y) (hm n n.lt_succ_self), hist_eq]
        rfl
      rw [← M.info_cut O n, e]
      change I < M.info O (n + 1) (ω.1, M.hist O ε n ω)
      rw [info_hist]
      exact hn

/-- **The error of the stopped method** as an estimate of the number `z`. -/
theorem capped_mse (I0 : 0 ≤ I) (z : ℝ) : (M.capped O I y).mse O ε z ≤
    M.mse O ε z + ENNReal.ofReal ((y - z) ^ 2) * M.P {ω | ∃ n, I < M.gained O ε n ω} := by
  classical
  have mg : ∀ n, Measurable fun ω => M.gained O ε n ω := fun n =>
    (M.measurable_gained O n).comp (f := fun ω : M.W × (ℕ → E) => (ε, ω)) (by fun_prop)
  have mB : MeasurableSet {ω | ∃ n, I < M.gained O ε n ω} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (mg n)
  rw [← lintegral_indicator_const mB, mse, mse, ← lintegral_add_right _ (measurable_const.indicator mB)]
  refine lintegral_mono fun ω => ?_
  by_cases h : ∃ n, I < M.gained O ε n ω
  · have k : (M.capped O I y).est ((M.capped O I y).record O ε ω) = y := if_neg (by
      push_neg; exact (capped_exceed I0).mpr h)
    rw [k, Set.indicator_of_mem (by exact h)]
    exact le_add_self
  · have k : (M.capped O I y).est ((M.capped O I y).record O ε ω) = M.est (M.record O ε ω) := by
      push_neg at h
      rw [capped_record h]
      exact if_pos fun n => by rw [info_record]; exact h n
    rw [k]
    exact le_self_add

/-- **The probability that the budget is exceeded** at the parameter `ε`, bounded by the one at zero:
`P_ε (exceeded)² ≤ exp (ε² I) P_0 (exceeded)`. -/
theorem exceed (I0 : 0 ≤ I) : M.P {ω | ∃ n, I < M.gained O ε n ω} ^ 2 ≤
    ENNReal.ofReal (exp (ε ^ 2 * I)) * M.P {ω | ∃ n, I < M.gained O 0 n ω} := by
  obtain ⟨M', hM'⟩ : ∃ M', M' = M.capped O I 0 := ⟨_, rfl⟩
  -- the events in terms of the first `n` answers of the stopped method
  let B : ℕ → Set (M.W × (ℕ → E)) := fun n => {x | I < M.info O (n + 1) x}
  have mB : ∀ n, MeasurableSet (B n) := fun n => measurableSet_lt measurable_const (M.measurable_info O (n + 1))
  have up : ∀ θ : ℝ, M.P {ω | ∃ n, I < M.gained O θ n ω} =
      ⨆ n, M.P {ω | (ω.1, (M.capped O I 0).hist O θ n ω) ∈ B n} := fun θ => by
    have e : {ω : M.W × (ℕ → E) | ∃ n, I < M.gained O θ n ω} = ⋃ n, {ω | (ω.1, (M.capped O I 0).hist O θ n ω) ∈ B n} := by
      ext ω
      rw [Set.mem_setOf_eq, ← capped_exceed (y := 0) I0, Set.mem_iUnion]
      have c : ∀ n, (ω.1, (M.capped O I 0).hist O θ n ω) ∈ B n ↔ I < M.info O (n + 1) ((M.capped O I 0).record O θ ω) := fun n => by
        rw [← M.info_cut O n ((M.capped O I 0).record O θ ω)]
        rw [Set.mem_setOf_eq, hist_eq]
        rfl
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, (c n).mpr (hn.trans_le (M.info_mono O n.le_succ _))⟩
      · rintro ⟨n, hn⟩
        exact ⟨n + 1, (c n).mp hn⟩
    rw [e]
    refine Monotone.measure_iUnion fun m n h ω hω => ?_
    have c : ∀ n, (ω.1, (M.capped O I 0).hist O θ n ω) ∈ B n ↔ I < M.info O (n + 1) ((M.capped O I 0).record O θ ω) := fun n => by
      rw [← M.info_cut O n ((M.capped O I 0).record O θ ω)]
      rw [Set.mem_setOf_eq, hist_eq]
      rfl
    rw [Set.mem_setOf_eq, c] at hω ⊢
    exact hω.trans_le (M.info_mono O (Nat.succ_le_succ h) _)
  have mh : ∀ (θ : ℝ) n, Measurable fun ω : M.W × (ℕ → E) => (ω.1, (M.capped O I 0).hist O θ n ω) := fun θ n =>
    measurable_fst.prodMk (((M.capped O I 0).measurable_hist O n).comp (f := fun ω : M.W × (ℕ → E) => (θ, ω)) (by fun_prop))
  -- the change of the parameter for the first `n` answers
  have one : ∀ n, M.P {ω | (ω.1, (M.capped O I 0).hist O ε n ω) ∈ B n} ^ 2 ≤
      ENNReal.ofReal (exp (ε ^ 2 * I)) * M.P {ω | (ω.1, (M.capped O I 0).hist O 0 n ω) ∈ B n} := fun n => by
    have mr : Measurable fun ω => ENNReal.ofReal ((M.capped O I 0).ratio O ε n ω) :=
      (((M.capped O I 0).measurable_ratio O n).comp (f := fun ω : M.W × (ℕ → E) => (ε, ω)) (by fun_prop)).ennreal_ofReal
    have p : ∀ θ : ℝ, ∫⁻ ω, (B n).indicator (fun _ => (1 : ℝ≥0∞)) (ω.1, (M.capped O I 0).hist O θ n ω) ∂M.P =
        M.P {ω | (ω.1, (M.capped O I 0).hist O θ n ω) ∈ B n} := fun θ => by
      change ∫⁻ ω, {ω : M.W × (ℕ → E) | (ω.1, (M.capped O I 0).hist O θ n ω) ∈ B n}.indicator 1 ω ∂M.P = _
      exact lintegral_indicator_one (mh θ n (mB n))
    have l := (M.capped O I 0).law O ε n (F := (B n).indicator fun _ => 1) (measurable_const.indicator (mB n))
    change ∫⁻ ω, (B n).indicator (fun _ => (1 : ℝ≥0∞)) (ω.1, (M.capped O I 0).hist O ε n ω) ∂M.P =
      ∫⁻ ω, (B n).indicator (fun _ => (1 : ℝ≥0∞)) (ω.1, (M.capped O I 0).hist O 0 n ω) *
        ENNReal.ofReal ((M.capped O I 0).ratio O ε n ω) ∂M.P at l
    rw [← p, l, mul_comm (ENNReal.ofReal _)]
    refine (cs M.P ((measurable_const.indicator (mB n)).comp (mh 0 n)).aemeasurable mr.aemeasurable).trans (mul_le_mul' (le_of_eq ?_) ?_)
    · rw [← p]
      refine lintegral_congr fun ω => ?_
      by_cases h : (ω.1, (M.capped O I 0).hist O 0 n ω) ∈ B n
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    · have q : ∀ ω : M.W × (ℕ → E), ENNReal.ofReal ((M.capped O I 0).ratio O ε n ω) ^ 2 ≤
          ENNReal.ofReal ((M.capped O I 0).ratio O (2 * ε) n ω) * ENNReal.ofReal (exp (ε ^ 2 * I)) := fun ω => by
        rw [← ENNReal.ofReal_pow ((M.capped O I 0).ratio_nonneg O ε n ω), ← ENNReal.ofReal_mul ((M.capped O I 0).ratio_nonneg O _ n ω)]
        refine ENNReal.ofReal_le_ofReal ?_
        have g := capped_gained (M := M) (O := O) (y := 0) (ε := 0) (ω := ω) I0 n
        rw [ratio, ratio, ← exp_nat_mul, ← exp_add]
        refine exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left g (sq_nonneg ε)
        push_cast
        nlinarith
      refine (lintegral_mono q).trans (le_of_eq ?_)
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have := (M.capped O I 0).ratio_one O (2 * ε) n
      change ∫⁻ ω, ENNReal.ofReal ((M.capped O I 0).ratio O (2 * ε) n ω) ∂M.P = 1 at this
      rw [this, one_mul]
  rw [up ε, up 0, ENNReal.iSup_pow]
  exact iSup_le fun n => (one n).trans (mul_le_mul' le_rfl (le_iSup (fun n => M.P {ω | (ω.1, (M.capped O I 0).hist O 0 n ω) ∈ B n}) n))

end Method

end RTS.InfoOracle
