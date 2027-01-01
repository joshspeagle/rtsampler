import RTS.Adjusted.NoisyTests.SequentialInformation

/-!
# One pair and its swap for sequential rules (paper: `prop:f-batch-tests`, second step)

`P w` is the law of a term at the log ratio `w`, and `KL(P w | P w') ≤ (w - w')² / (2v)`, with equality for normal terms of
variance `v`. If the rule satisfies detailed balance `f(w) = e^{-w} f(-w)`, then the pair and its swap need at least `v/4`
terms per accepted move, `v (f(w) + e^{-w} f(-w)) ≤ 4 (n(w) + e^{-w} n(-w))`.
-/

open MeasureTheory ProbabilityTheory Real Finset InformationTheory Filter Topology
open scoped ENNReal NNReal

namespace RTS.SeqPair

open SeqRule

/-! ### The inequalities between numbers -/

/-- `(1 - e^{-w})² = e^{-w} (2 sinh (w/2))² ≥ w² e^{-w}`. -/
theorem sq_exp (w : ℝ) : w ^ 2 * exp (-w) ≤ (1 - exp (-w)) ^ 2 := by
  have h : (w / 2) ^ 2 ≤ sinh (w / 2) ^ 2 := by
    rcases le_total 0 (w / 2) with h | h
    · exact pow_le_pow_left₀ h (self_le_sinh_iff.mpr h) 2
    · have := sinh_le_self_iff.mpr h
      nlinarith
  have e : (1 - exp (-w)) ^ 2 = exp (-w) * (2 * sinh (w / 2)) ^ 2 := by
    have h1 : exp (-w) = exp (-(w / 2)) * exp (-(w / 2)) := by rw [← exp_add]; congr 1; ring
    have h2 : exp (w / 2) * exp (-(w / 2)) = 1 := by rw [← exp_add]; simp
    rw [sinh_eq, h1]
    linear_combination (-(exp (w / 2) * exp (-(w / 2)) + 1) + 2 * exp (-(w / 2)) * exp (-(w / 2))) * h2
  rw [e]
  nlinarith [exp_pos (-w)]

/-- The case `w ≠ 0`. Here `p = f(-w)`, `n = n(w)`, `n' = n(-w)`. -/
theorem real_ne {v w p n n' : ℝ} (v0 : 0 < v) (w0 : w ≠ 0) (p0 : 0 ≤ p)
    (h1 : log (exp (-w)) * (exp (-w) * p) - (exp (-w) - 1) * p ≤ (w - -w) ^ 2 / (2 * v) * n)
    (h2 : log (exp w) * p - (exp w - 1) * (exp (-w) * p) ≤ (-w - w) ^ 2 / (2 * v) * n') :
    v * (exp (-w) * p + p * exp (-w)) ≤ 4 * (n + n' * exp (-w)) := by
  have a0 := exp_pos (-w)
  have ab : exp w * exp (-w) = 1 := by rw [← exp_add]; simp
  rw [log_exp] at h1 h2
  have w2 : 0 < w ^ 2 := by positivity
  have k1 : (w - -w) ^ 2 / (2 * v) = 2 * w ^ 2 / v := by field_simp; ring
  have k2 : (-w - w) ^ 2 / (2 * v) = 2 * w ^ 2 / v := by field_simp; ring
  rw [k1] at h1; rw [k2] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 a0.le
  have s : p * (1 - exp (-w)) ^ 2 ≤ 2 * w ^ 2 / v * (n + n' * exp (-w)) := by
    have e : p * (1 - exp (-w)) ^ 2 = (-w * (exp (-w) * p) - (exp (-w) - 1) * p) +
        (w * p - (exp w - 1) * (exp (-w) * p)) * exp (-w) := by
      linear_combination (p * exp (-w)) * ab
    rw [e]; linarith
  have t := (mul_le_mul_of_nonneg_left (sq_exp w) p0).trans s
  have u : 2 * w ^ 2 / v * (n + n' * exp (-w)) = w ^ 2 * (2 * (n + n' * exp (-w)) / v) := by ring
  rw [u, show p * (w ^ 2 * exp (-w)) = w ^ 2 * (p * exp (-w)) by ring] at t
  have t' := le_of_mul_le_mul_left t w2
  rw [le_div_iff₀ v0] at t'
  linarith

/-- The case `w = 0`. Here `f = f(0)`, `n = n(0)` and `F l = f(-l)`, `e^{-l} F l = f(l)`. The three hypotheses are the
information bounds from `0` to `l` with `c = e^{l/2}`, from `0` to `-l` with `c = e^{-l/2}` and from `0` to `-l` with
`c = e^l`. -/
theorem real_zero {v f n : ℝ} (v0 : 0 < v) (n0 : 0 ≤ n) {F : ℝ → ℝ}
    (h1 : ∀ l, 0 < l → log (exp (l / 2)) * f - (exp (l / 2) - 1) * (exp (-l) * F l) ≤ (0 - l) ^ 2 / (2 * v) * n)
    (h2 : ∀ l, 0 < l → log (exp (-(l / 2))) * f - (exp (-(l / 2)) - 1) * F l ≤ (0 - -l) ^ 2 / (2 * v) * n)
    (h3 : ∀ l, 0 < l → log (exp l) * f - (exp l - 1) * F l ≤ (0 - -l) ^ 2 / (2 * v) * n) (F0 : ∀ l, 0 ≤ F l) :
    v * f ≤ 4 * n := by
  -- the first two bounds add up to `F l (1 - e^{-l/2})² ≤ l² n / v`
  have a : ∀ l, 0 < l → F l * (1 - exp (-(l / 2))) ^ 2 ≤ l ^ 2 * (n / v) := fun l l0 => by
    have b1 := h1 l l0
    have b2 := h2 l l0
    rw [log_exp] at b1 b2
    have e1 : exp (l / 2) * exp (-(l / 2)) = 1 := by rw [← exp_add]; simp
    have e2 : exp (-l) = exp (-(l / 2)) * exp (-(l / 2)) := by rw [← exp_add]; congr 1; ring
    have e3 : (0 - l) ^ 2 / (2 * v) * n + (0 - -l) ^ 2 / (2 * v) * n = l ^ 2 * (n / v) := by field_simp; ring
    rw [e2] at b1
    have e4 : F l * (1 - exp (-(l / 2))) ^ 2 = (l / 2 * f - (exp (l / 2) - 1) * (exp (-(l / 2)) * exp (-(l / 2)) * F l)) +
        (-(l / 2) * f - (exp (-(l / 2)) - 1) * F l) := by
      linear_combination (F l * exp (-(l / 2))) * e1
    rw [e4, ← e3]; linarith
  -- at small `l`, with explicit bounds for the exponentials
  have b : ∀ l, 0 < l → l ≤ 1 → (1 / 2 - l / 4) ^ 2 * (f - l * (n / (2 * v))) ≤ (1 + l) * (n / v) := fun l l0 l1 => by
    have x1 := abs_le.mp (abs_exp_sub_one_sub_id_le (show |l| ≤ 1 by rw [abs_of_pos l0]; exact l1))
    have x2 := abs_le.mp (abs_exp_sub_one_sub_id_le (show |-(l / 2)| ≤ 1 by rw [abs_neg, abs_of_pos (by linarith)]; linarith))
    have c1 : (1 / 2 - l / 4) ^ 2 * F l ≤ n / v := by
      have m : l * (1 / 2 - l / 4) ≤ 1 - exp (-(l / 2)) := by nlinarith [x2.2]
      have m0 : 0 ≤ l * (1 / 2 - l / 4) := by nlinarith
      have s := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m0 m 2) (F0 l)).trans (a l l0)
      have : l ^ 2 * ((1 / 2 - l / 4) ^ 2 * F l) ≤ l ^ 2 * (n / v) := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    have c2 : f - l * (n / (2 * v)) ≤ (1 + l) * F l := by
      have b3 := h3 l l0
      rw [log_exp] at b3
      have e : (0 - -l) ^ 2 / (2 * v) * n = l * (l * (n / (2 * v))) := by ring
      rw [e] at b3
      have s : (exp l - 1) * F l ≤ l * (1 + l) * F l := mul_le_mul_of_nonneg_right (by nlinarith [x1.2]) (F0 l)
      have : l * (f - l * (n / (2 * v))) ≤ l * ((1 + l) * F l) := by nlinarith
      exact le_of_mul_le_mul_left this l0
    calc _ ≤ (1 / 2 - l / 4) ^ 2 * ((1 + l) * F l) := mul_le_mul_of_nonneg_left c2 (sq_nonneg _)
      _ = (1 + l) * ((1 / 2 - l / 4) ^ 2 * F l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left c1 (by linarith)
  have t1 : Tendsto (fun l : ℝ => (1 / 2 - l / 4) ^ 2 * (f - l * (n / (2 * v)))) (𝓝[>] 0) (𝓝 ((1 / 2) ^ 2 * f)) := by
    have : Continuous fun l : ℝ => (1 / 2 - l / 4) ^ 2 * (f - l * (n / (2 * v))) := by fun_prop
    exact (this.tendsto' 0 _ (by norm_num)).mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun l : ℝ => (1 + l) * (n / v)) (𝓝[>] 0) (𝓝 (n / v)) := by
    have : Continuous fun l : ℝ => (1 + l) * (n / v) := by fun_prop
    exact (this.tendsto' 0 _ (by norm_num)).mono_left nhdsWithin_le_nhds
  have h := le_of_tendsto_of_tendsto t1 t2 (by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with l hl
    exact b l hl.1 hl.2)
  rw [le_div_iff₀ v0] at h
  linarith

/-! ### The pair bound -/

variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]

/-- Detailed balance at the log ratio `w`. -/
def Balanced (R : Rule U Y) (ν : Measure U) (P : ℝ → Measure Y) [∀ w, IsProbabilityMeasure (P w)] (w : ℝ) : Prop :=
  R.prob ν (P w) = ENNReal.ofReal (exp (-w)) * R.prob ν (P (-w))

variable {ν : Measure U} [IsProbabilityMeasure ν] {P : ℝ → Measure Y} [∀ w, IsProbabilityMeasure (P w)]

theorem prob_ne_top (R : Rule U Y) (Q : Measure Y) [IsProbabilityMeasure Q] : R.prob ν Q ≠ ∞ := measure_ne_top _ _

theorem prob_le_one (R : Rule U Y) (Q : Measure Y) [IsProbabilityMeasure Q] : R.prob ν Q ≤ 1 :=
  MeasureTheory.prob_le_one

/-- **One pair and its swap.** At `w ≠ 0` only detailed balance at `w` is used. -/
theorem pair {v : ℝ} (v0 : 0 < v) (hP : ∀ w w', klDiv (P w) (P w') ≤ ENNReal.ofReal ((w - w') ^ 2 / (2 * v)))
    (R : Rule U Y) {w : ℝ}
    (hb : ∀ w', w = 0 ∨ w' = w → Balanced R ν P w') :
    ENNReal.ofReal v * (R.prob ν (P w) + R.prob ν (P (-w)) * ENNReal.ofReal (exp (-w))) ≤
      4 * (R.terms ν (P w) + R.terms ν (P (-w)) * ENNReal.ofReal (exp (-w))) := by
  have e0 : ENNReal.ofReal (exp (-w)) ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  by_cases i1 : R.terms ν (P w) = ∞
  · rw [i1, top_add, ENNReal.mul_top (by norm_num)]; exact le_top
  by_cases i2 : R.terms ν (P (-w)) = ∞
  · rw [i2, ENNReal.top_mul e0, add_top, ENNReal.mul_top (by norm_num)]; exact le_top
  have K0 : ∀ a b : ℝ, 0 ≤ (a - b) ^ 2 / (2 * v) := fun a b => by positivity
  have I := fun (a b : ℝ) (ha : R.terms ν (P a) ≠ ∞) (c : ℝ) => SeqInfo.info (ν := ν) (c :=
      exp c) (K0 a b) (hP a b) R ha (exp_pos c)
  have bal : ∀ w', w = 0 ∨ w' = w → (R.prob ν (P w')).toReal = exp (-w') * (R.prob ν (P (-w'))).toReal := fun w' h => by
    rw [hb w' h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le]
  have key : v * ((R.prob ν (P w)).toReal + (R.prob ν (P (-w))).toReal * exp (-w)) ≤
      4 * ((R.terms ν (P w)).toReal + (R.terms ν (P (-w))).toReal * exp (-w)) := by
    rcases eq_or_ne w 0 with rfl | hw
    · have h := real_zero (f := (R.prob ν (P 0)).toReal) (F := fun l => (R.prob ν (P (-l))).toReal) v0
        (ENNReal.toReal_nonneg (a := R.terms ν (P 0)))
        (fun l _ => by have := I 0 l i1 (l / 2); rwa [bal l (.inl rfl)] at this) (fun l _ => I 0 (-l) i1 (-(l / 2)))
        (fun l _ => I 0 (-l) i1 l) fun l => ENNReal.toReal_nonneg
      rw [neg_zero, exp_zero, mul_one, mul_one]; linarith
    · have h1 := I w (-w) i1 (-w)
      have h2 := I (-w) w i2 w
      rw [bal w (.inr rfl)] at h1 h2 ⊢
      exact real_ne v0 hw ENNReal.toReal_nonneg h1 h2
  have l1 : R.prob ν (P w) = ENNReal.ofReal (R.prob ν (P w)).toReal := (ENNReal.ofReal_toReal (prob_ne_top R _)).symm
  have l2 : R.prob ν (P (-w)) = ENNReal.ofReal (R.prob ν (P (-w))).toReal := (ENNReal.ofReal_toReal (prob_ne_top R _)).symm
  have l3 : R.terms ν (P w) = ENNReal.ofReal (R.terms ν (P w)).toReal := (ENNReal.ofReal_toReal i1).symm
  have l4 : R.terms ν (P (-w)) = ENNReal.ofReal (R.terms ν (P (-w))).toReal := (ENNReal.ofReal_toReal i2).symm
  have n : ∀ x : ℝ≥0∞, 0 ≤ x.toReal := fun x => ENNReal.toReal_nonneg
  rw [l1, l2, l3, l4, ← ENNReal.ofReal_mul (n _), ← ENNReal.ofReal_mul (n _),
      ← ENNReal.ofReal_add (n _) (mul_nonneg (n _) (exp_pos _).le),
    ← ENNReal.ofReal_add (n _) (mul_nonneg (n _) (exp_pos _).le), ← ENNReal.ofReal_mul v0.le, ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal key

end RTS.SeqPair
