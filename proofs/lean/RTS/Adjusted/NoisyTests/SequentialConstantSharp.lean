import RTS.Adjusted.NoisyTests.SequentialExample

/-!
# The constant of the pair bound for sequential rules cannot be lowered (paper: `prop:f-batch-tests`, part (ii))

The terms are `±1` with probabilities proportional to `e^{±w/(2a)}`, for an integer `a ≥ 1`. Their information is at most that
of normal terms with the variance `v = 4a²`. The rule adds up the terms, accepts when the sum is `-a` and rejects when it is
`1`. It satisfies detailed balance at every log ratio. At the log ratio zero it accepts with probability `1/(a + 1)` and draws
`a` terms on average, so the pair bound reads `4a²/(a + 1) ≤ 4a`. The two sides have the ratio `1 + 1/a`. On the target with
mass `1/2` on each of `±(1, …, 1)`, the proposal `x' = -x` and `Dσ₁² = a²`, an effective sample costs exactly `Dσ₁²` terms,
and the bound of the proposition is `a³/(a + 1)`.
-/

open MeasureTheory ProbabilityTheory Real Finset InformationTheory Filter Topology
open scoped ENNReal NNReal

namespace RTS.SeqSharp

open SeqRule SeqInfo

/-! ### Terms `±1` -/

/-- The value of a term. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

theorem sg_true : ((sg true : ℤ) : ℝ) = 1 := by simp [sg]

theorem sg_false : ((sg false : ℤ) : ℝ) = -1 := by simp [sg]

theorem sg_eq (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

noncomputable def Z (x : ℝ) : ℝ := exp x + exp (-x)

theorem Z_pos (x : ℝ) : 0 < Z x := by unfold Z; positivity

theorem Z_neg (x : ℝ) : Z (-x) = Z x := by unfold Z; rw [neg_neg, add_comm]

/-- The law of a term: `±1` with probabilities proportional to `e^{±x}`. -/
noncomputable def coin (x : ℝ) : Measure Bool :=
  ENNReal.ofReal (exp x / Z x) • Measure.dirac true + ENNReal.ofReal (exp (-x) / Z x) • Measure.dirac false

theorem p_nonneg (x y : ℝ) : 0 ≤ exp y / Z x := (div_pos (exp_pos _) (Z_pos _)).le

instance (x : ℝ) : IsProbabilityMeasure (coin x) := ⟨by
  simp only [coin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (p_nonneg _ _) (p_nonneg _ _), ← add_div, show exp x + exp (-x) = Z x from rfl,
      div_self (Z_pos x).ne',
    ENNReal.ofReal_one]⟩

theorem integral_coin (x : ℝ) (f : Bool → ℝ) : ∫ b, f b ∂coin x = (exp x * f true + exp (-x) * f false) / Z x := by
  rw [coin, integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal (p_nonneg _ _), ENNReal.toReal_ofReal (p_nonneg _ _)]
  simp only [smul_eq_mul]; ring

/-- The log likelihood ratio of a term. -/
noncomputable def ell (x y : ℝ) (b : Bool) : ℝ := (x - y) * sg b + log (Z y / Z x)

theorem coin_true (x : ℝ) : coin x {true} = ENNReal.ofReal (exp x / Z x) := by simp [coin]

theorem coin_false (x : ℝ) : coin x {false} = ENNReal.ofReal (exp (-x) / Z x) := by simp [coin]

theorem coin_withDensity (x y : ℝ) : (coin y).withDensity (fun b => ENNReal.ofReal (exp (ell x y b))) = coin x := by
  have zx := Z_pos x
  have zy := Z_pos y
  have e : exp (log (Z y / Z x)) = Z y / Z x := exp_log (div_pos zy zx)
  refine Measure.ext_of_singleton fun b => ?_
  rw [withDensity_apply _ (measurableSet_singleton b), lintegral_singleton]
  cases b
  · rw [coin_false, coin_false, ← ENNReal.ofReal_mul (exp_pos _).le, ell, exp_add, e]
    have : exp ((x - y) * (sg false : ℝ)) * exp (-y) = exp (-x) := by rw [← exp_add, sg_false]; congr 1; ring
    rw [← this]; congr 1; field_simp
  · rw [coin_true, coin_true, ← ENNReal.ofReal_mul (exp_pos _).le, ell, exp_add, e]
    have : exp ((x - y) * (sg true : ℝ)) * exp y = exp x := by rw [← exp_add, sg_true]; congr 1; ring
    rw [← this]; congr 1; field_simp

/-- The divergence of two such laws is at most `(x - y)²/2`, by Hoeffding's lemma. -/
theorem klDiv_coin (x y : ℝ) : klDiv (coin x) (coin y) ≤ ENNReal.ofReal ((x - y) ^ 2 / 2) := by
  have ac : coin x ≪ coin y := by
    conv_lhs => rw [← coin_withDensity x y]
    exact withDensity_absolutelyContinuous _ _
  have h1 : llr (coin x) (coin y) =ᵐ[coin x] ell x y := by
    refine ac.ae_le ?_
    have := Measure.rnDeriv_withDensity (coin y) (f := fun b => ENNReal.ofReal (exp (ell x y b))) Measurable.of_discrete
    rw [coin_withDensity] at this
    filter_upwards [this] with b hb
    rw [llr, hb, ENNReal.toReal_ofReal (exp_pos _).le, log_exp]
  have il : Integrable (ell x y) (coin x) := .of_finite
  rw [klDiv_of_ac_of_integrable ac ((integrable_congr h1).mpr il), integral_congr_ae h1, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal ?_
  have zx := Z_pos x
  set m := ∫ b, (sg b : ℝ) ∂coin x with hm
  have hs := (hasSubgaussianMGF_of_mem_Icc (μ := coin x) (X := fun b => (sg b : ℝ)) (a := -1) (b := 1)
    Measurable.of_discrete.aemeasurable (.of_forall fun b => by cases b <;> simp [sg])).mgf_le (y - x)
  have c : (((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 := by push_cast; norm_num
  rw [c, one_mul, mgf, ← hm, integral_coin] at hs
  have e1 : (exp x * exp ((y - x) * ((sg true : ℤ) - m)) + exp (-x) * exp ((y - x) * ((sg false : ℤ) - m))) / Z x =
      exp (-((y - x) * m)) * (Z y / Z x) := by
    have a1 : exp x * exp ((y - x) * ((sg true : ℤ) - m)) = exp (-((y - x) * m)) * exp y := by
      rw [← exp_add, ← exp_add, sg_true]; congr 1; ring
    have a2 : exp (-x) * exp ((y - x) * ((sg false : ℤ) - m)) = exp (-((y - x) * m)) * exp (-y) := by
      rw [← exp_add, ← exp_add, sg_false]; congr 1; ring
    rw [a1, a2, show Z y = exp y + exp (-y) from rfl]; ring
  rw [e1] at hs
  have h2 : log (Z y / Z x) ≤ (y - x) * m + (y - x) ^ 2 / 2 := by
    have p := div_pos (Z_pos y) zx
    have := log_le_log (by positivity) hs
    rw [log_mul (exp_pos _).ne' p.ne', log_exp, log_exp] at this
    linarith
  have h3 : ∫ b, ell x y b ∂coin x = (x - y) * m + log (Z y / Z x) := by
    simp only [ell]
    rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [h3]; nlinarith

/-! ### The rule -/

/-- The sum of the first `n` terms. -/
def pos (n : ℕ) (ω : Unit × (ℕ → Bool)) : ℤ := ∑ i ∈ range n, sg (ω.2 i)

theorem pos_succ (n : ℕ) (ω : Unit × (ℕ → Bool)) : pos (n + 1) ω = pos n ω + sg (ω.2 n) := sum_range_succ _ _

/-- Accept when the sum of the terms is `-a`, reject when it is `1`. -/
def ruin (a : ℕ) : Rule Unit Bool where
  act n p := if ∑ i, sg (p.2 i) = -(a : ℤ) then .accept else if ∑ i, sg (p.2 i) = 1 then .reject else .next
  meas n := Measurable.of_discrete

variable {a : ℕ}

theorem act_eq (n : ℕ) (ω : Unit × (ℕ → Bool)) :
    (ruin a).act n (hist n ω) = if pos n ω = -(a : ℤ) then .accept else if pos n ω = 1 then .reject else .next := by
  have : ∑ i : Fin n, sg ((hist n ω).2 i) = pos n ω := Fin.sum_univ_eq_sum_range (fun i => sg (ω.2 i)) n
  simp only [ruin, this]

theorem accept_iff (n : ℕ) (ω : Unit × (ℕ → Bool)) : (ruin a).act n (hist n ω) = .accept ↔ pos n ω = -(a : ℤ) := by
  rw [act_eq]; split_ifs <;> simp_all

theorem reject_imp (n : ℕ) (ω : Unit × (ℕ → Bool)) (h : (ruin a).act n (hist n ω) = .reject) : pos n ω = 1 := by
  rw [act_eq] at h; split_ifs at h <;> simp_all

theorem next_imp (n : ℕ) (ω : Unit × (ℕ → Bool)) (h : (ruin a).act n (hist n ω) = .next) : pos n ω ≠ -(a : ℤ) ∧ pos n ω ≠ 1 := by
  rw [act_eq] at h; split_ifs at h <;> simp_all

/-- While the rule goes on, the sum stays between `-a` and `1`. -/
theorem pos_mem {n : ℕ} {ω : Unit × (ℕ → Bool)} (h : ω ∈ (ruin a).reach n) : -(a : ℤ) ≤ pos n ω ∧ pos n ω ≤ 1 := by
  induction n with
  | zero => simp [pos]
  | succ n ih =>
    rw [Rule.reach_succ] at h
    have h1 := ih h.1
    have h2 := next_imp n ω h.2
    rw [pos_succ]
    rcases sg_eq (ω.2 n) with e | e <;> omega

/-! ### Detailed balance -/

theorem balance_at {ν : Measure Unit} [IsProbabilityMeasure ν] (x : ℝ) (n : ℕ) :
    run ν (coin x) ((ruin a).accAt n) = ENNReal.ofReal (exp (-(2 * a * x))) * run ν (coin (-x)) ((ruin a).accAt n) := by
  have key : ∀ x : ℝ, ENNReal.ofReal (exp (-(2 * a * x))) * run ν (coin (-x)) ((ruin a).accAt n) ≤
      run ν (coin x) ((ruin a).accAt n) :=
    fun x => by
    have m := past_le n _ ((ruin a).past_accAt n)
    refine le_trans (le_of_eq ?_) (change (ρ := fun b => ENNReal.ofReal (exp (ell x (-x) b))) Measurable.of_discrete
      (coin_withDensity x (-x)).le ((ruin a).past_accAt n))
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun m fun ω hω => ?_
    have h := (accept_iff n ω).mp hω.2
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← exp_sum]
    congr 2
    have e : ∀ b, ell x (-x) b = 2 * x * sg b := fun b => by rw [ell, Z_neg, div_self (Z_pos x).ne', log_one]; ring
    simp only [e]
    rw [← mul_sum, show ∑ i ∈ range n, (sg (ω.2 i) : ℝ) = (pos n ω : ℝ) by rw [pos]; push_cast; rfl, h]
    push_cast; ring
  refine le_antisymm ?_ (key x)
  have h := mul_le_mul_right (key (-x)) (ENNReal.ofReal (exp (-(2 * a * x))))
  rw [neg_neg, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add] at h
  simpa using h

theorem prob_eq {ν : Measure Unit} [IsProbabilityMeasure ν] (x : ℝ) :
    (ruin a).prob ν (coin x) = ∑' n, run ν (coin x) ((ruin a).accAt n) := by
  rw [Rule.prob, Rule.accepts_eq, measure_iUnion (ruin a).accAt_disjoint fun n => past_le n _ ((ruin a).past_accAt n)]

/-- Detailed balance holds at every log ratio `w` when the terms have the law `coin (w / (2a))`. -/
theorem balanced {ν : Measure Unit} [IsProbabilityMeasure ν] (a0 : 0 < a) (w : ℝ) :
    SeqPair.Balanced (ruin a) ν (fun w => coin (w / (2 * a))) w := by
  have a1 : (0 : ℝ) < a := by exact_mod_cast a0
  rw [SeqPair.Balanced, prob_eq, prob_eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [balance_at, neg_div]
  congr 4; field_simp

/-! ### The log ratio zero -/

/-- The value of a term as a real number. -/
def sr (b : Bool) : ℝ := sg b

theorem mean_zero : ∫ b, sr b ∂coin 0 = 0 := by rw [integral_coin]; simp [sr, sg]

theorem L_eq (n : ℕ) (ω : Unit × (ℕ → Bool)) : L sr n ω = pos n ω := by simp only [L, sr, pos]; push_cast; rfl

theorem measurable_L (n : ℕ) : Measurable (L sr n : Unit × (ℕ → Bool) → ℝ) := by
  have : Measurable sr := Measurable.of_discrete
  unfold L; fun_prop

theorem abs_L_le (n : ℕ) (ω : Unit × (ℕ → Bool)) : |L sr n ω| ≤ n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ range n, |sr (ω.2 i)| ≤ 1 := fun i _ => by rcases sg_eq (ω.2 i) with e | e <;> simp [sr, e]
  simpa using sum_le_sum this

variable {ν : Measure Unit} [IsProbabilityMeasure ν]

theorem integrable_sq (n : ℕ) : Integrable (fun ω => L sr n ω ^ 2) (run ν (coin 0)) :=
  .of_bound ((measurable_L n).pow_const 2).aestronglyMeasurable ((n : ℝ) ^ 2) (.of_forall fun ω => by
    rw [norm_pow, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_L_le n ω) 2)

/-- The next term is independent of the sum so far and has mean zero. -/
theorem cross (n : ℕ) : ∫ ω in (ruin a).reach (n + 1), L sr n ω * sr (ω.2 n) ∂run ν (coin 0) = 0 := by
  obtain ⟨T, hT, e⟩ := (ruin a).past_reach_succ n
  have ms : Measurable sr := Measurable.of_discrete
  have mT : Measurable (T.indicator fun p : Unit × (Fin n → Bool) => ∑ i, sr (p.2 i)) := Measurable.of_discrete
  have i := (indep (ν := ν) (P := coin 0) n).comp mT ms
  have h := i.integral_fun_mul_eq_mul_integral (mT.comp (measurable_hist n)).aestronglyMeasurable
    (ms.comp (by fun_prop)).aestronglyMeasurable
  have e2 : ∫ ω, (sr ∘ fun ω : Unit × (ℕ → Bool) => ω.2 n) ω ∂run ν (coin 0) = 0 := by
    refine Eq.trans ?_ mean_zero
    conv_rhs => rw [← map_term (ν := ν) (P := coin 0) n]
    rw [integral_map (by fun_prop) ms.aestronglyMeasurable]; rfl
  rw [e2, mul_zero] at h
  refine Eq.trans ?_ h
  rw [← e, ← integral_indicator (measurable_hist n hT)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  by_cases hω : hist n ω ∈ T
  · have h1 : ω ∈ hist n ⁻¹' T := hω
    simp only [Set.indicator_of_mem h1, Function.comp_apply, Set.indicator_of_mem hω]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i => sr (ω.2 i)) n).symm
  · have h1 : ω ∉ hist n ⁻¹' T := hω
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem hω]

/-- First and second moment of the sum on the runs with at least `M` terms. -/
theorem moments (M : ℕ) :
    ∫ ω in (ruin a).reach M, L sr M ω ∂run ν (coin 0) =
      a * ∑ n ∈ range M, (run ν (coin 0)).real ((ruin a).accAt n) - ∑ n ∈ range M, (run ν (coin 0)).real ((ruin a).rejAt n) ∧
    ∫ ω in (ruin a).reach M, L sr M ω ^ 2 ∂run ν (coin 0) = ∑ n ∈ range M, (run ν (coin 0)).real ((ruin a).reach (n + 1)) -
      a ^ 2 * ∑ n ∈ range M, (run ν (coin 0)).real ((ruin a).accAt n) - ∑ n ∈ range M, (run ν (coin 0)).real ((ruin a).rejAt n) ∧
    (run ν (coin 0)).real ((ruin a).reach M) =
      1 - ∑ n ∈ range M, (run ν (coin 0)).real ((ruin a).accAt n) - ∑ n ∈ range M, (run ν (coin 0)).real ((ruin a).rejAt n) := by
  induction M with
  | zero => simp [Rule.reach_zero, L]
  | succ M ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have ms : Measurable sr := Measurable.of_discrete
    have il : Integrable sr (coin 0) := .of_finite
    have i1 : Integrable (L sr M) (run ν (coin 0)) := integrable_L il M
    have i2 := integrable_sq (ν := ν) M
    have it : Integrable (fun ω : Unit × (ℕ → Bool) => sr (ω.2 M)) (run ν (coin 0)) := integrable_term il M
    have s1 := split_integral (ruin a) (run ν (coin 0)) i1 M
    have s2 := split_integral (ruin a) (run ν (coin 0)) i2 M
    have s3 := split_measure (ruin a) (run ν (coin 0)) M
    have mA := past_le M _ ((ruin a).past_accAt M)
    have mR := past_le M _ ((ruin a).past_rejAt M)
    have vA : ∀ ω ∈ (ruin a).accAt M, L sr M ω = -a := fun ω hω => by
      rw [L_eq, (accept_iff M ω).mp hω.2]; push_cast; rfl
    have vR : ∀ ω ∈ (ruin a).rejAt M, L sr M ω = 1 := fun ω hω => by rw [L_eq, reject_imp M ω hω.2]; simp
    have a1 : ∫ ω in (ruin a).accAt M, L sr M ω ∂run ν (coin 0) = -a * (run ν (coin 0)).real ((ruin a).accAt M) := by
      rw [setIntegral_congr_fun mA vA, setIntegral_const, smul_eq_mul, mul_comm]
    have a2 : ∫ ω in (ruin a).accAt M, L sr M ω ^ 2 ∂run ν (coin 0) = a ^ 2 * (run ν (coin 0)).real ((ruin a).accAt M) := by
      rw [setIntegral_congr_fun (g := fun _ => (a : ℝ) ^ 2) mA fun ω hω => by simp only [vA ω hω]; ring, setIntegral_const,
          smul_eq_mul,
        mul_comm]
    have r1 : ∫ ω in (ruin a).rejAt M, L sr M ω ∂run ν (coin 0) = (run ν (coin 0)).real ((ruin a).rejAt M) := by
      rw [setIntegral_congr_fun mR vR, setIntegral_const, smul_eq_mul, mul_one]
    have r2 : ∫ ω in (ruin a).rejAt M, L sr M ω ^ 2 ∂run ν (coin 0) = (run ν (coin 0)).real ((ruin a).rejAt M) := by
      rw [setIntegral_congr_fun (g := fun _ => (1 : ℝ)) mR fun ω hω => by simp only [vR ω hω]; ring, setIntegral_const,
          smul_eq_mul,
        mul_one]
    have n0 : ∫ ω in (ruin a).reach (M + 1), sr (ω.2 M) ∂run ν (coin 0) = 0 := by
      rw [integral_next ms ((ruin a).past_reach_succ M), mean_zero, mul_zero]
    have n1 : ∫ ω in (ruin a).reach (M + 1), L sr (M + 1) ω ∂run ν (coin 0) =
        ∫ ω in (ruin a).reach (M + 1), L sr M ω ∂run ν (coin 0) := by
      have := integral_add i1.integrableOn (it.integrableOn (s := (ruin a).reach (M + 1)))
      rw [n0, add_zero] at this
      rw [← this]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      simp only [L, sum_range_succ]
    have ip : Integrable (fun ω : Unit × (ℕ → Bool) => 2 * (L sr M ω * sr (ω.2 M))) (run ν (coin 0)) := by
      refine .of_bound (((measurable_L M).mul (ms.comp (by fun_prop))).const_mul 2).aestronglyMeasurable (2 * M)
          (.of_forall fun ω => ?_)
      have b2 : |sr (ω.2 M)| = 1 := by rcases sg_eq (ω.2 M) with e | e <;> simp [sr, e]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, b2, abs_two, mul_one]
      linarith [abs_L_le M ω]
    have ic : Integrable (fun ω : Unit × (ℕ → Bool) => 2 * (L sr M ω * sr (ω.2 M)) + 1) (run ν (coin 0)) :=
        ip.add (integrable_const 1)
    have n2 : ∫ ω in (ruin a).reach (M + 1), L sr (M + 1) ω ^ 2 ∂run ν (coin 0) =
        ∫ ω in (ruin a).reach (M + 1), L sr M ω ^ 2 ∂run ν (coin 0) + (run ν (coin 0)).real ((ruin a).reach (M + 1)) := by
      have c : ∫ ω in (ruin a).reach (M + 1), (2 * (L sr M ω * sr (ω.2 M)) + 1) ∂run ν (coin 0) =
          (run ν (coin 0)).real ((ruin a).reach (M + 1)) := by
        rw [integral_add ip.integrableOn (integrable_const _), integral_const_mul, cross, mul_zero, zero_add,
            setIntegral_const, smul_eq_mul,
          mul_one]
      rw [← c, ← integral_add i2.integrableOn ic.integrableOn]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      have b2 : sr (ω.2 M) ^ 2 = 1 := by rcases sg_eq (ω.2 M) with e | e <;> simp [sr, e]
      have : L sr (M + 1) ω = L sr M ω + sr (ω.2 M) := by simp only [L, sum_range_succ]
      simp only [this]; linear_combination b2
    rw [n1, n2]
    simp only [sum_range_succ]
    refine ⟨by linarith, by linarith, by linarith⟩

/-- **Gambler's ruin.** At the log ratio zero the rule accepts with probability `1/(a + 1)` and draws `a` terms on average. -/
theorem prob_terms (a0 : 0 < a) : (ruin a).prob ν (coin 0) = ENNReal.ofReal (1 / (a + 1)) ∧
    (ruin a).terms ν (coin 0) = ENNReal.ofReal a := by
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast a0
  set Q := run ν (coin 0)
  let A := fun M => ∑ n ∈ range M, Q.real ((ruin a).accAt n)
  let B := fun M => ∑ n ∈ range M, Q.real ((ruin a).rejAt n)
  let T := fun M => ∑ n ∈ range M, Q.real ((ruin a).reach (n + 1))
  let r := fun M => Q.real ((ruin a).reach M)
  let I := fun M => ∫ ω in (ruin a).reach M, L sr M ω ∂Q
  let J := fun M => ∫ ω in (ruin a).reach M, L sr M ω ^ 2 ∂Q
  have H : ∀ M, I M = a * A M - B M ∧ J M = T M - a ^ 2 * A M - B M ∧ r M = 1 - A M - B M := fun M => moments (ν := ν) M
  have mr : ∀ M, MeasurableSet ((ruin a).reach M) := fun M => past_le M _ ((ruin a).past_reach M)
  have bd : ∀ M, ∀ ω ∈ (ruin a).reach M, |L sr M ω| ≤ a := fun M ω hω => by
    have := pos_mem hω
    have h1 : (-(a : ℝ)) ≤ pos M ω := by exact_mod_cast this.1
    have h2 : (pos M ω : ℝ) ≤ 1 := by exact_mod_cast this.2
    rw [L_eq, abs_le]; exact ⟨h1, h2.trans a1⟩
  have r0 : ∀ M, 0 ≤ r M := fun M => measureReal_nonneg
  have A0 : ∀ M, 0 ≤ A M := fun M => sum_nonneg fun n _ => measureReal_nonneg
  have B0 : ∀ M, 0 ≤ B M := fun M => sum_nonneg fun n _ => measureReal_nonneg
  have bI : ∀ M, |I M| ≤ a * r M := fun M => by
    have := norm_setIntegral_le_of_norm_le_const (μ := Q) (measure_lt_top Q ((ruin a).reach M)) (f := L sr M) (C := a) (bd M)
    rwa [Real.norm_eq_abs] at this
  have bJ : ∀ M, |J M| ≤ a ^ 2 * r M := fun M => by
    have := norm_setIntegral_le_of_norm_le_const (μ := Q) (measure_lt_top Q ((ruin a).reach M)) (f :=
        fun ω => L sr M ω ^ 2) (C := a ^ 2)
      fun ω hω => by rw [norm_pow, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (bd M ω hω) 2
    rwa [Real.norm_eq_abs] at this
  have bT : ∀ M, T M ≤ a ^ 2 := fun M => by
    obtain ⟨-, h2, h3⟩ := H M
    have h4 := (abs_le.mp (bJ M)).2
    have h5 : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ a1
    nlinarith [B0 M, mul_le_mul_of_nonneg_right h5 (B0 M)]
  have sT : Summable fun n => Q.real ((ruin a).reach (n + 1)) := summable_of_sum_range_le (fun n => measureReal_nonneg) bT
  have tr : Tendsto r atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp sT.tendsto_atTop_zero
  have tI : Tendsto I atTop (𝓝 0) := squeeze_zero_norm bI (by simpa using tr.const_mul (a : ℝ))
  have tJ : Tendsto J atTop (𝓝 0) := squeeze_zero_norm bJ (by simpa using tr.const_mul ((a : ℝ) ^ 2))
  have eA : ∀ M, A M = (I M + (1 - r M)) / (a + 1) := fun M => by
    obtain ⟨h1, -, h3⟩ := H M
    rw [eq_div_iff (by positivity)]; linarith
  have tA : Tendsto A atTop (𝓝 (1 / (a + 1))) := by
    have := (tI.add (tr.const_sub 1)).div_const ((a : ℝ) + 1)
    rw [zero_add, sub_zero] at this
    exact this.congr fun M => (eA M).symm
  have tT : Tendsto T atTop (𝓝 a) := by
    have := (tJ.add (tA.const_mul ((a : ℝ) ^ 2 - 1))).add (tr.const_sub 1)
    have e : 0 + ((a : ℝ) ^ 2 - 1) * (1 / (a + 1)) + (1 - 0) = a := by field_simp; ring
    rw [e] at this
    exact this.congr fun M => by obtain ⟨-, h2, h3⟩ := H M; linarith
  constructor
  · rw [← tendsto_nhds_unique (tendsto_prob (ruin a) ν (coin 0)) tA, ENNReal.ofReal_toReal (SeqPair.prob_ne_top _ _)]
  · rw [Rule.terms_eq, ← tendsto_nhds_unique sT.hasSum.tendsto_sum_nat tT,
      ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) sT]
    exact tsum_congr fun n => (ofReal_measureReal (measure_ne_top _ _)).symm

/-- **The pair bound with the constant 4 is sharp.** For terms with the information of normal terms of variance `v = 4a²` the
two sides `v f(0) = 4a²/(a + 1)` and `4 n(0) = 4a` of `SeqPair.pair` have the ratio `1 + 1/a`. -/
theorem sharp (a0 : 0 < a) :
    (∀ w w' : ℝ, klDiv (coin (w / (2 * a))) (coin (w' / (2 * a))) ≤ ENNReal.ofReal ((w - w') ^ 2 / (2 * (4 * (a : ℝ) ^ 2)))) ∧
    (∀ w : ℝ, SeqPair.Balanced (ruin a) ν (fun w => coin (w / (2 * a))) w) ∧
    (ruin a).prob ν (coin (0 / (2 * a))) = ENNReal.ofReal (1 / (a + 1)) ∧
      (ruin a).terms ν (coin (0 / (2 * a))) = ENNReal.ofReal a := by
  have a1 : (0 : ℝ) < a := by exact_mod_cast a0
  have z : (0 : ℝ) / (2 * a) = 0 := zero_div _
  refine ⟨fun w w' => (klDiv_coin _ _).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring))), balanced a0, ?_, ?_⟩
  · rw [← (prob_terms (ν := ν) a0).1]; exact SeqChain.prob_congr _ (by rw [z])
  · rw [← (prob_terms (ν := ν) a0).2]; exact SeqChain.terms_congr _ (by rw [z])

/-! ### The chain -/

section Chain

open TestChain AnyProposal SeqPair SeqChain SeqExample ExPenalty EssSharp

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- The rule that rejects at once. -/
def reject : Rule Unit Bool where
  act _ _ := .reject
  meas _ := measurable_const

theorem reject_prob (P : Measure Bool) [IsProbabilityMeasure P] : reject.prob ν P = 0 := by
  have : reject.accepts = ∅ := by ext ω; simp [Rule.accepts, reject]
  rw [Rule.prob, this, measure_empty]

theorem reject_terms (P : Measure Bool) [IsProbabilityMeasure P] : reject.terms ν P = 0 := by
  have : ∀ n, reject.reach (n + 1) = ∅ := fun n => by
    ext ω; simp only [Rule.reach, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have := h 0 (by omega)
    simp [reject] at this
  rw [Rule.terms_eq]; simp [this]

/-- The law of a term at the pair `z`, with the information of a normal term of variance `v = σ₁² |x' - x|²`. -/
noncomputable def law (σ2 : ℝ) (z : Eu × Eu) (w : ℝ) : Measure Bool := coin (w / √(SeqExample.var σ2 z : ℝ))

instance (σ2 : ℝ) (z : Eu × Eu) (w : ℝ) : IsProbabilityMeasure (law σ2 z w) := by unfold law; infer_instance

open Classical in
/-- The rule `ruin a` at the pairs with `v = 4a²`. The other pairs, which the chain does not propose, are rejected at once. -/
noncomputable def ruins (a : ℕ) (σ2 : ℝ) (z : Eu × Eu) : Rule Unit Bool :=
    if (SeqExample.var σ2 z : ℝ) = 4 * (a : ℝ) ^ 2 then ruin a else reject

variable {σ2 : ℝ}

theorem law_zero (z : Eu × Eu) : law σ2 z 0 = coin 0 := by rw [law, zero_div]

theorem law_pair (z : Eu × Eu) (h : (SeqExample.var σ2 z : ℝ) = 4 * (a : ℝ) ^ 2) : law σ2 z = fun w => coin (w / (2 * a)) := by
  funext w
  rw [law, h, show 4 * (a : ℝ) ^ 2 = (2 * a) ^ 2 by ring, sqrt_sq (by positivity)]

open Classical in
theorem ruins_prob (a0 : 0 < a) (z : Eu × Eu) : (ruins a σ2 z).prob ν (law σ2 z 0) =
    if (SeqExample.var σ2 z : ℝ) = 4 * (a : ℝ) ^ 2 then ENNReal.ofReal (1 / (a + 1)) else 0 := by
  unfold ruins
  split_ifs
  · rw [← (prob_terms (ν := ν) a0).1]; exact prob_congr _ (law_zero z)
  · exact reject_prob _

open Classical in
theorem ruins_terms (a0 : 0 < a) (z : Eu × Eu) : (ruins a σ2 z).terms ν (law σ2 z 0) =
    if (SeqExample.var σ2 z : ℝ) = 4 * (a : ℝ) ^ 2 then ENNReal.ofReal a else 0 := by
  unfold ruins
  split_ifs
  · rw [← (prob_terms (ν := ν) a0).2]; exact terms_congr _ (law_zero z)
  · exact reject_terms _

theorem ruins_balanced (a0 : 0 < a) (z : Eu × Eu) (w : ℝ) : SeqPair.Balanced (ruins a σ2 z) ν (law σ2 z) w := by
  unfold ruins
  split_ifs with h
  · have b := balanced (ν := ν) a0 w
    have e := fun w => congrFun (law_pair z h) w
    rw [SeqPair.Balanced] at b ⊢
    rw [prob_congr _ (e w), prob_congr _ (e (-w))]; exact b
  · rw [SeqPair.Balanced, reject_prob, reject_prob, mul_zero]

/-- **The cost of `prop:f-batch-tests`(ii) for sequential rules is attained up to the factor `1 + 1/a`.** On the two-point target with `Dσ₁² = a²` every
hypothesis of `SeqChain.any_terms` holds. A proposal draws `a` terms on average, the squared jump is `4/(a + 1)` and the
asymptotic variance is `a` in every coordinate, so an effective sample costs `a² = Dσ₁²` terms. The lower bound is
`(4 - 4/(a + 1)) Dσ₁²/4 = a³/(a + 1)`. -/
theorem attained (hD : 0 < D) (a0 : 0 < a) (hσ : D * σ2 = (a : ℝ) ^ 2) :
    ∃ hA : Measurable (SeqChain.acc Set.univ ν (ruins a σ2) (law σ2) fun _ : Eu × Eu => 0), (mh refl _ hA).IsReversible two ∧
      meanTerms two refl Set.univ ν (ruins a σ2) (law σ2) (fun _ : Eu × Eu => 0) = ENNReal.ofReal a ∧
      (∀ i : Fin D, ejump (mh refl _ hA) two i = ENNReal.ofReal (4 / (a + 1)) ∧
        ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
          (_ : ReversibleChain.Chain Q ℱ (mh refl _ hA) two x),
          Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 a)) ∧
      (a : ℝ) * a = D * σ2 ∧ (4 - 4 / ((a : ℝ) + 1)) * (D * σ2) / 4 = a ^ 3 / (a + 1) ∧ (a : ℝ) ^ 3 / (a + 1) ≤ a * a := by
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have a1 : (0 : ℝ) < a := by exact_mod_cast a0
  have σ0 : 0 < σ2 := by
    have : 0 < D * σ2 := by rw [hσ]; positivity
    exact (mul_pos_iff_of_pos_left D0).mp this
  have mv := measurable_var (D := D) σ2
  have ms : MeasurableSet {z : Eu × Eu | (SeqExample.var σ2 z : ℝ) = 4 * (a : ℝ) ^ 2} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
  have mA : Measurable fun z : Eu × Eu => (ruins a σ2 z).prob ν (law σ2 z 0) := by
    simp only [ruins_prob a0]; exact Measurable.ite ms measurable_const measurable_const
  have mN : Measurable fun z : Eu × Eu => (ruins a σ2 z).terms ν (law σ2 z 0) := by
    simp only [ruins_terms a0]; exact Measurable.ite ms measurable_const measurable_const
  have n2 : ‖(-e1 : Eu)‖ ^ 2 = D := by rw [norm_neg, norm_e1]
  have v1 : (SeqExample.var σ2 ((e1 : Eu), -e1) : ℝ) = 4 * (a : ℝ) ^ 2 := by rw [var_pair σ0 norm_e1, hσ]
  have v2 : (SeqExample.var σ2 (-e1, (e1 : Eu)) : ℝ) = 4 * (a : ℝ) ^ 2 := by
    have := var_pair σ0 n2
    rwa [neg_neg, hσ] at this
  have eN : meanTerms two refl Set.univ ν (ruins a σ2) (law σ2) (fun _ : Eu × Eu => 0) = ENNReal.ofReal a := by
    rw [meanTerms, Measure.restrict_univ, lintegral_pair mN, ruins_terms a0, ruins_terms a0, ite_eq_left v1, ite_eq_left v2,
        ← two_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have G := any_terms (ν := ν) (μ := two) (q := (refl : Kernel Eu Eu)) MeasurableSet.univ (fun _ => Iff.rfl) flip
    (v := fun z => (SeqExample.var σ2 z : ℝ)) (fun z => by rw [var_swap]) σ0 (fun z => (Real.coe_toNNReal _ (by positivity)).ge)
    (P := law σ2) (fun z => by funext w; rw [law, law, var_swap])
    (fun z hz w w' => (klDiv_coin _ _).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by
      have p : (0 : ℝ) < SeqExample.var σ2 z := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hz)
      rw [← sub_div, div_pow, sq_sqrt p.le]; field_simp))))
    (R := ruins a σ2) (fun z => by rw [ruins, ruins, var_swap]) mA mN (fun z _ w _ => ruins_balanced a0 z w)
    (by rw [eN]; exact ENNReal.ofReal_ne_top)
  obtain ⟨hr, -, H⟩ := G
  have ac : ∀ z : Eu × Eu, SeqChain.acc Set.univ ν (ruins a σ2) (law σ2) (fun _ => 0) z = (ruins a σ2 z).prob ν (law σ2 z 0) :=
    fun z => Set.indicator_of_mem (Set.mem_univ z) _
  have A1 : ∀ z : Eu × Eu, SeqChain.acc Set.univ ν (ruins a σ2) (law σ2) (fun _ => 0) z ≤ 1 :=
      fun z => (ac z).trans_le (prob_le_one _ _)
  have p0 : 0 < 1 / ((a : ℝ) + 1) := by positivity
  have p1 : 1 / ((a : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have q1 := (ac (e1, -e1)).trans (by rw [ruins_prob a0, ite_eq_left v1])
  have q2 := (ac (-e1, e1)).trans (by rw [ruins_prob a0, ite_eq_left v2])
  have J := flip_jump _ A1 p0 p1 q1 q2 hr
  have e1' : 4 * (1 / ((a : ℝ) + 1)) = 4 / (a + 1) := by ring
  have e2 : (1 - 1 / ((a : ℝ) + 1)) / (1 / (a + 1)) = a := by field_simp; ring
  rw [e1', e2] at J
  have e3 : (4 - 4 / ((a : ℝ) + 1)) * (D * σ2) / 4 = a ^ 3 / (a + 1) := by rw [hσ]; field_simp; ring
  refine ⟨_, hr, eN, J, by rw [hσ]; ring, e3, ?_⟩
  have := isMarkov_mh (q := (refl : Kernel Eu Eu)) (hA := SeqChain.measurable_acc MeasurableSet.univ mA) A1
  have C := exists_chain (mh refl _ (SeqChain.measurable_acc MeasurableSet.univ mA)) two
  have T := (flip_jump _ A1 p0 p1 q1 q2 hr ⟨0, hD⟩).2 C
  rw [e2] at T
  have h := ((H ⟨0, hD⟩ fun j => ((J _).1.trans (J j).1.symm).le).2 (var_coord _) C T).2.1
  rw [(J _).1, eN, ENNReal.toReal_ofReal a1.le, ENNReal.toReal_ofReal (by positivity), e3] at h
  exact h

end Chain

end RTS.SeqSharp
