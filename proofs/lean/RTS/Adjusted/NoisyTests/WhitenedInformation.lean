import RTS.Adjusted.NoisyTests.SequentialGaussian
import RTS.Adjusted.NoisyTests.WhitenedNumbers

/-!
# Few rejections need many terms (paper: `prop:penalty-white`, rules that choose their batch size)

* `info_rej`: the information bound of `SeqInfo.info` for the runs that are not accepted.
* `pair_white`: a pair and its swap with the mean acceptance probability `a` and the mean number `n̄` of terms satisfy
  `n̄ (1 - a) ≥ v a / 50`. If `1 - a ≥ 0.08`, this is the pair bound `v a ≤ 4 n̄`. If `1 - a` is small, the rule has to
  tell the log ratio `w` from `w + 8 (1 - a)`, where detailed balance forces it to reject more often.
-/

open MeasureTheory ProbabilityTheory Real Finset InformationTheory Filter Topology
open scoped ENNReal NNReal

namespace RTS.WhiteInfo

open SeqRule SeqInfo SeqPair WhiteScalar

variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y] {ν : Measure U} [IsProbabilityMeasure ν]

/-! ### Information -/

section Info

variable {P P' : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {l : Y → ℝ}

/-- `SeqInfo.upto` with the constant `c` on the rejections. -/
theorem upto_rej (ml : Measurable l) (il : Integrable l P) (h : P.withDensity (fun y => ENNReal.ofReal (exp (-l y))) ≤ P')
    (R : Rule U Y) {c : ℝ} (c0 : 0 < c) (M : ℕ) :
    ∑ n ∈ range M, (log c * (run ν P).real (R.rejAt n) - (c - 1) * (run ν P').real (R.rejAt n)) +
      (∫ ω in R.reach M, L l M ω ∂run ν P - ((run ν P).real (R.reach M) - (run ν P').real (R.reach M))) ≤
      (∫ y, l y ∂P) * ∑ n ∈ range M, (run ν P).real (R.reach (n + 1)) := by
  induction M with
  | zero => simp [Rule.reach_zero, L]
  | succ M ih =>
    have s1 := split_integral R (run ν P) (integrable_L il M) M
    have s2 := split_measure R (run ν P) M
    have s3 := split_measure R (run ν P') M
    have a := piece (ν := ν) ml il h (R.past_accAt M) one_pos
    have r := piece (ν := ν) ml il h (R.past_rejAt M) c0
    have e : ∫ ω in R.reach (M + 1), L l (M + 1) ω ∂run ν P =
        ∫ ω in R.reach (M + 1), L l M ω ∂run ν P + (run ν P).real (R.reach (M + 1)) * ∫ y, l y ∂P := by
      rw [← integral_next ml (R.past_reach_succ M),
          ← integral_add (integrable_L il M).integrableOn (integrable_term il M).integrableOn]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      simp only [L, sum_range_succ]
    rw [log_one, zero_add, one_mul, one_mul] at a
    rw [sum_range_succ, sum_range_succ, e, mul_add]
    linarith

/-- The runs that are not accepted within `M - 1` terms. -/
theorem compl (R : Rule U Y) (Q : Measure (U × (ℕ → Y))) [IsProbabilityMeasure Q] (M : ℕ) :
    1 - ∑ n ∈ range M, Q.real (R.accAt n) = ∑ n ∈ range M, Q.real (R.rejAt n) + Q.real (R.reach M) := by
  induction M with
  | zero => simp [Rule.reach_zero]
  | succ M ih => rw [sum_range_succ, sum_range_succ]; have := split_measure R Q M; linarith

/-- **The information in the rejections.** `(1 - f) log c - (c - 1) (1 - f') ≤ K n` for terms with `KL(P | P') ≤ K` and every
`c > 0`. The rule need not stop under `P'`. -/
theorem info_rej {K : ℝ} (K0 : 0 ≤ K) (hK : klDiv P P' ≤ ENNReal.ofReal K) (R : Rule U Y) (hN : R.terms ν P ≠ ∞) {c : ℝ}
    (c0 : 0 < c) :
    log c * (1 - (R.prob ν P).toReal) - (c - 1) * (1 - (R.prob ν P').toReal) ≤ K * (R.terms ν P).toReal := by
  obtain ⟨l, ml, il, lK, hl⟩ := exists_ratio K0 hK
  have b : ∀ M, log c * (1 - ∑ n ∈ range M, (run ν P).real (R.accAt n)) -
      (c - 1) * (1 - ∑ n ∈ range M, (run ν P').real (R.accAt n)) ≤ K * (R.terms ν P).toReal := fun M => by
    have h1 := upto_rej (ν := ν) ml il hl R c0 M
    have h2 := piece (ν := ν) ml il hl (R.past_reach M) c0
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h1
    have h3 : 0 ≤ ∑ n ∈ range M, (run ν P).real (R.reach (n + 1)) := sum_nonneg fun n _ => measureReal_nonneg
    have h4 : ∑ n ∈ range M, (run ν P).real (R.reach (n + 1)) ≤ (R.terms ν P).toReal := by
      rw [R.terms_eq] at hN ⊢
      have := ENNReal.toReal_mono hN (ENNReal.sum_le_tsum (f := fun n => run ν P (R.reach (n + 1))) (range M))
      rwa [ENNReal.toReal_sum fun n _ => measure_ne_top _ _] at this
    rw [compl, compl]
    calc _ ≤ (∫ y, l y ∂P) * ∑ n ∈ range M, (run ν P).real (R.reach (n + 1)) := by linarith
      _ ≤ K * ∑ n ∈ range M, (run ν P).real (R.reach (n + 1)) := mul_le_mul_of_nonneg_right lK h3
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 K0
  have t := (((tendsto_prob R ν P).const_sub 1).const_mul (log c)).sub (((tendsto_prob R ν P').const_sub 1).const_mul (c - 1))
  exact le_of_tendsto t (.of_forall b)

end Info

/-! ### The inequality between numbers -/

/-- `δ` is the mean rejection probability of a pair and its swap, `nb` their mean number of terms, `r` the probability that
the rule does not accept, as a function of the log ratio. -/
theorem real_rej {v w δ nb n : ℝ} {r : ℝ → ℝ} (v0 : 0 < v)
    (hI : ∀ l, 0 < l → log (1 / 4) * r w - (1 / 4 - 1) * r (w + l) ≤ (w - (w + l)) ^ 2 / (2 * v) * n)
    (hr : ∀ l, 0 < l → 1 - exp (-l) ≤ r (w + l)) (h1 : r w ≤ 2 * δ) (n0 : 0 ≤ nb) (h2 : n ≤ 2 * nb) (δ0 : 0 ≤ δ)
    (δ1 : δ ≤ 0.08) : v / 50 ≤ nb * δ := by
  have L4 : log (1 / 4) = -(2 * log 2) := by
    rw [one_div, log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  have L2 := Real.log_two_lt_d9
  have L0 := Real.log_two_gt_d9
  obtain ⟨x, hx⟩ : ∃ x, x = nb / v := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have key : ∀ l, 0 < l → 3 / 4 * (l - l ^ 2 / 2) ≤ 2.7726 * δ + l ^ 2 * x := fun l l0 => by
    have a := hI l l0
    have b := hr l l0
    have e := exp_neg_le l0.le
    have k : (w - (w + l)) ^ 2 / (2 * v) * n ≤ l ^ 2 * x := by
      have : (w - (w + l)) ^ 2 / (2 * v) * n ≤ (w - (w + l)) ^ 2 / (2 * v) * (2 * nb) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      refine this.trans (le_of_eq ?_)
      rw [hx]; field_simp; ring
    rw [L4] at a
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * log 2)]
  rcases δ0.eq_or_lt with h | h
  · exfalso
    obtain ⟨l, hl⟩ : ∃ l, l = 1 / (2 * (x + 1)) := ⟨_, rfl⟩
    have l0 : 0 < l := by rw [hl]; positivity
    have e : l * (x + 1) = 1 / 2 := by rw [hl]; field_simp
    have a := key l l0
    rw [← h] at a
    have a' : l * (3 / 4 * (1 - l / 2)) ≤ l * (l * x) := by nlinarith
    have := le_of_mul_le_mul_left a' l0
    nlinarith
  · have a := key (8 * δ) (by positivity)
    have a' : δ * (6 - 24 * δ) ≤ δ * (2.7726 + 64 * (δ * x)) := by nlinarith
    have a2 := le_of_mul_le_mul_left a' h
    have a3 : 1 / 50 ≤ δ * x := by linarith
    have a4 := mul_le_mul_of_nonneg_left a3 v0.le
    have e : v * (δ * x) = nb * δ := by rw [hx]; field_simp
    linarith

/-! ### One pair and its swap -/

variable {P : ℝ → Measure Y} [∀ w, IsProbabilityMeasure (P w)]

/-- The case `w ≥ 0`. -/
theorem pair_pos {v : ℝ} (v0 : 0 < v) (hP : ∀ w w', klDiv (P w) (P w') ≤ ENNReal.ofReal ((w - w') ^ 2 / (2 * v))) (R : Rule U Y)
    (hb : ∀ w, Balanced R ν P w) {w : ℝ} (w0 : 0 ≤ w) (i1 : R.terms ν (P w) ≠ ∞) (i2 : R.terms ν (P (-w)) ≠ ∞) :
    1 / 25 * v * (R.prob ν (P w)).toReal * (1 + exp (-w)) ≤
      ((R.terms ν (P w)).toReal + (R.terms ν (P (-w))).toReal * exp (-w)) * (1 + exp (-w) - 2 * (R.prob ν (P w)).toReal) := by
  have bal : ∀ w', (R.prob ν (P w')).toReal = exp (-w') * (R.prob ν (P (-w'))).toReal := fun w' => by
    rw [hb w', ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le]
  have f0 : ∀ w', 0 ≤ (R.prob ν (P w')).toReal := fun _ => ENNReal.toReal_nonneg
  have f1 : ∀ w', (R.prob ν (P w')).toReal ≤ 1 := fun w' => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (ν := ν) R (P w'))
  have fe : ∀ w', (R.prob ν (P w')).toReal ≤ exp (-w') := fun w' => by
    rw [bal w']; exact mul_le_of_le_one_right (exp_pos _).le (f1 _)
  have n1 : 0 ≤ (R.terms ν (P w)).toReal := ENNReal.toReal_nonneg
  have n2 : 0 ≤ (R.terms ν (P (-w))).toReal := ENNReal.toReal_nonneg
  have m0 := exp_pos (-w)
  have m1 : exp (-w) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  -- the pair bound of `prop:sequential`
  have pb : v * (2 * (R.prob ν (P w)).toReal) ≤ 4 * ((R.terms ν (P w)).toReal + (R.terms ν (P (-w))).toReal * exp (-w)) := by
    have h := pair (ν := ν) v0 hP R (w := w) fun w' _ => hb w'
    have b := hb w
    rw [SeqPair.Balanced, mul_comm] at b
    rw [← b] at h
    have fin : (4 : ℝ≥0∞) * (R.terms ν (P w) + R.terms ν (P (-w)) * ENNReal.ofReal (exp (-w))) ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨i1, ENNReal.mul_ne_top i2 ENNReal.ofReal_ne_top⟩)
    have t := ENNReal.toReal_mono fin h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal v0.le, ENNReal.toReal_add (prob_ne_top R _) (prob_ne_top R _),
      ENNReal.toReal_mul, ENNReal.toReal_add i1 (ENNReal.mul_ne_top i2 ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal m0.le] at t
    simpa [two_mul] using t
  have info := fun (l : ℝ) (_ : 0 < l) => info_rej (ν := ν) (c := 1 / 4) (by positivity) (hP w (w + l)) R i1 (by norm_num)
  have rej : ∀ l, 0 < l → 1 - exp (-l) ≤ 1 - (R.prob ν (P (w + l))).toReal := fun l _ => by
    have := fe (w + l)
    have := exp_le_exp.mpr (by linarith : -(w + l) ≤ -l)
    linarith
  have fw0 := f0 w
  have fw1 := f1 w
  have fwe := fe w
  obtain ⟨M, hM⟩ : ∃ M, M = (R.terms ν (P w)).toReal + (R.terms ν (P (-w))).toReal * exp (-w) := ⟨_, rfl⟩
  have nM : (R.terms ν (P w)).toReal ≤ M := by rw [hM]; have := mul_nonneg n2 m0.le; linarith
  have M0 : 0 ≤ M := n1.trans nM
  rw [← hM] at pb ⊢
  obtain ⟨p, hp⟩ : ∃ p, p = 1 + exp (-w) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have p2 : p ≤ 2 := by rw [hp]; linarith
  rw [← hp]
  obtain ⟨f, hf⟩ : ∃ f, f = (R.prob ν (P w)).toReal := ⟨_, rfl⟩
  rw [← hf] at pb fw0 fw1 fwe ⊢
  have fp : 2 * f ≤ p := by rw [hp]; linarith
  -- `δ = 1 - a` and `n̄`
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - 2 * f / p := ⟨_, rfl⟩
  have eδ : δ * p = p - 2 * f := by rw [hδ]; field_simp
  have δ0 : 0 ≤ δ := by rw [hδ, sub_nonneg, div_le_one p0]; exact fp
  obtain ⟨nb, hnb⟩ : ∃ nb, nb = M / p := ⟨_, rfl⟩
  have en : nb * p = M := by rw [hnb]; field_simp
  have nb0 : 0 ≤ nb := by rw [hnb]; positivity
  have goal : v * (2 * f) / 50 ≤ nb * δ * p := by
    rcases le_total δ 0.08 with h | h
    · have r := real_rej (v := v) (w := w) (δ := δ) (nb := nb) (n := (R.terms ν (P w)).toReal)
        (r := fun w => 1 - (R.prob ν (P w)).toReal) v0 info rej
        (by rw [← hf]; rw [hp] at eδ p2; nlinarith) nb0 (by nlinarith) δ0 h
      have := mul_le_mul_of_nonneg_right r p0.le
      nlinarith [mul_le_mul_of_nonneg_left fp v0.le]
    · have := mul_le_mul_of_nonneg_left h M0
      rw [show nb * δ * p = nb * p * δ by ring, en]
      linarith
  calc 1 / 25 * v * f * p = v * (2 * f) / 50 * p := by ring
    _ ≤ nb * δ * p * p := mul_le_mul_of_nonneg_right goal p0.le
    _ = (nb * p) * (δ * p) := by ring
    _ = _ := by rw [en, eδ]

/-- **One pair and its swap.** With `a = 2 f(w)/(1 + e^{-w})`, the mean acceptance probability of the two, and `n̄`, their mean
number of terms, `v a / 50 ≤ n̄ (1 - a)`. -/
theorem pair_white {v : ℝ} (v0 : 0 < v) (hP : ∀ w w', klDiv (P w) (P w') ≤ ENNReal.ofReal ((w - w') ^ 2 / (2 * v)))
    (R : Rule U Y) (hb : ∀ w, Balanced R ν P w) (w : ℝ) (i1 : R.terms ν (P w) ≠ ∞) (i2 : R.terms ν (P (-w)) ≠ ∞) :
    1 / 25 * v * (R.prob ν (P w)).toReal * (1 + exp (-w)) ≤
      ((R.terms ν (P w)).toReal + (R.terms ν (P (-w))).toReal * exp (-w)) * (1 + exp (-w) - 2 * (R.prob ν (P w)).toReal) := by
  rcases le_total 0 w with h | h
  · exact pair_pos v0 hP R hb h i1 i2
  · have a := pair_pos v0 hP R hb (w := -w) (by linarith) i2 (by rwa [neg_neg])
    rw [neg_neg] at a
    have b : (R.prob ν (P w)).toReal = exp (-w) * (R.prob ν (P (-w))).toReal := by
      rw [hb w, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le]
    have E : exp w * exp (-w) = 1 := by rw [← exp_add]; simp
    have a' := mul_le_mul_of_nonneg_left a (sq_nonneg (exp (-w)))
    rw [b]
    generalize exp w = G at *
    generalize exp (-w) = g at *
    generalize (R.prob ν (P (-w))).toReal = f at *
    generalize (R.terms ν (P w)).toReal = n at *
    generalize (R.terms ν (P (-w))).toReal = n' at *
    have e1 : g ^ 2 * (1 / 25 * v * f * (1 + G)) = 1 / 25 * v * (g * f) * (1 + g) := by
      linear_combination (1 / 25 * v * f * g) * E
    have e2 : g ^ 2 * ((n' + n * G) * (1 + G - 2 * f)) = (n + n' * g) * (1 + g - 2 * (g * f)) := by
      linear_combination (n' * g + n * g + n * (G * g + 1) - 2 * n * f * g) * E
    rw [e1, e2] at a'
    exact a'

end RTS.WhiteInfo
