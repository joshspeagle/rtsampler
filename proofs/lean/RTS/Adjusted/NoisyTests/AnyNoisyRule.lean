import RTS.Adjusted.NoisyTests.PenaltyTest

/-!
# Any acceptance rule that uses a noisy log ratio (paper: `prop:any-rule`)

A rule sees the log ratio `w` through one Gaussian estimate `N(w, v)` and accepts with probability
`a (estimate)`. If its acceptance probability satisfies `f(w) ≤ e^{-w}` for every `w`, which
detailed balance implies, then `f(w) ≤ e^{-w/2 - v/8}`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace RTS.AnyRule

/-- Mean acceptance probability at the log ratio `w`. -/
noncomputable def acc (a : ℝ → ℝ) (v : ℝ≥0) (w : ℝ) : ℝ := ∫ y, a y ∂gaussianReal w v

theorem integrable_rule {a : ℝ → ℝ} (ha : Measurable a) (h0 : ∀ y, 0 ≤ a y) (h1 : ∀ y, a y ≤ 1)
    (w : ℝ) (v : ℝ≥0) : Integrable a (gaussianReal w v) :=
  Integrable.of_bound ha.aestronglyMeasurable 1
    (.of_forall fun y => by rw [Real.norm_of_nonneg (h0 y)]; exact h1 y)

/-- Detailed balance at every log ratio gives `f(w) ≤ e^{-w}`. -/
theorem le_exp_neg {a : ℝ → ℝ} (ha : Measurable a) (h0 : ∀ y, 0 ≤ a y) (h1 : ∀ y, a y ≤ 1)
    {v : ℝ≥0} (hdb : ∀ w, acc a v w = exp (-w) * acc a v (-w)) (w : ℝ) :
    acc a v w ≤ exp (-w) := by
  have : acc a v (-w) ≤ 1 := by
    have := integral_mono (integrable_rule ha h0 h1 (-w) v) (integrable_const (1 : ℝ)) h1
    simpa [acc] using this
  rw [hdb]
  exact mul_le_of_le_one_right (exp_pos _).le this

/-- The densities at means `w`, `w + v/2` and `w - v/2`. -/
theorem pdf_sq {v : ℝ≥0} (hv : v ≠ 0) (w y : ℝ) :
    gaussianPDFReal w v y ^ 2 =
      gaussianPDFReal (w + v / 2) v y * gaussianPDFReal (w - v / 2) v y * exp (v / 4) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  simp only [gaussianPDFReal]
  rw [mul_pow, ← exp_natCast_mul]
  rw [show ∀ c p q r : ℝ, c * p * (c * q) * r = c ^ 2 * (p * q * r) by intros; ring,
    ← exp_add, ← exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- `prop:any-rule`: no rule accepts with probability above `e^{-w/2 - v/8}`. -/
theorem acc_le {a : ℝ → ℝ} (ha : Measurable a) (h0 : ∀ y, 0 ≤ a y) (h1 : ∀ y, a y ≤ 1)
    {v : ℝ≥0} (hv : v ≠ 0) (hb : ∀ w, acc a v w ≤ exp (-w)) (w : ℝ) :
    acc a v w ≤ exp (-w / 2 - v / 8) := by
  set k := exp (w / 2 + 3 * v / 8) with hk
  have k0 : 0 < k := exp_pos _
  have ip : ∀ m, Integrable (gaussianPDFReal m v) := fun m => integrable_gaussianPDFReal m v
  have ia : ∀ m, Integrable fun y => gaussianPDFReal m v y * a y := fun m =>
    (ip m).mul_bdd (c := 1) ha.aestronglyMeasurable
      (.of_forall fun y => by rw [Real.norm_of_nonneg (h0 y)]; exact h1 y)
  have ea : ∀ m, acc a v m = ∫ y, gaussianPDFReal m v y * a y := fun m => by
    rw [acc, integral_gaussianReal_eq_integral_smul hv]; rfl
  have pt : ∀ y, gaussianPDFReal w v y * a y ≤
      k / 2 * (gaussianPDFReal (w + v / 2) v y * a y) +
        exp (v / 4) / (2 * k) * gaussianPDFReal (w - v / 2) v y := by
    intro y
    have s := pdf_sq hv w y
    set p := gaussianPDFReal w v y
    set q := gaussianPDFReal (w + v / 2) v y
    set r := gaussianPDFReal (w - v / 2) v y
    have p0 : 0 ≤ p := gaussianPDFReal_nonneg _ _ _
    have q0 : 0 < q := gaussianPDFReal_pos _ _ _ hv
    have r0 : 0 ≤ r := gaussianPDFReal_nonneg _ _ _
    have hr : exp (v / 4) * r = p ^ 2 / q := by rw [s]; field_simp
    rw [show exp (v / 4) / (2 * k) * r = (exp (v / 4) * r) / (2 * k) by ring, hr]
    have : k / 2 * (q * a y) + p ^ 2 / q / (2 * k) - p * a y =
        ((k * q * a y - p) ^ 2 + (k * q) ^ 2 * (a y * (1 - a y))) / (2 * k * q) := by
      field_simp; ring
    have h2 : 0 ≤ ((k * q * a y - p) ^ 2 + (k * q) ^ 2 * (a y * (1 - a y))) / (2 * k * q) :=
      div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
        (mul_nonneg (h0 y) (sub_nonneg.mpr (h1 y))))) (by positivity)
    linarith
  have h := integral_mono (ia w) (((ia (w + v / 2)).const_mul (k / 2)).add
    ((ip (w - v / 2)).const_mul (exp (v / 4) / (2 * k)))) pt
  have e : ∫ y, (k / 2 * (gaussianPDFReal (w + v / 2) v y * a y) +
      exp (v / 4) / (2 * k) * gaussianPDFReal (w - v / 2) v y) =
      k / 2 * acc a v (w + v / 2) + exp (v / 4) / (2 * k) := by
    rw [integral_add ((ia _).const_mul _) ((ip _).const_mul _), integral_const_mul,
      integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, ← ea, mul_one]
  have h' : acc a v w ≤ k / 2 * acc a v (w + v / 2) + exp (v / 4) / (2 * k) := by
    rw [ea w, ← e]; exact h
  have b := hb (w + v / 2)
  have c1 : k / 2 * exp (-(w + v / 2)) = exp (-w / 2 - v / 8) / 2 := by
    rw [hk, div_mul_eq_mul_div, ← exp_add]; congr 2; ring
  have c2 : exp (v / 4) / (2 * k) = exp (-w / 2 - v / 8) / 2 := by
    rw [hk, mul_comm, ← div_div, ← exp_sub]; congr 2; ring
  have := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ k / 2)
  linarith

/-- The paired form that the averaging argument of `prop:penalty` uses. -/
theorem acc_pair {a : ℝ → ℝ} (ha : Measurable a) (h0 : ∀ y, 0 ≤ a y) (h1 : ∀ y, a y ≤ 1)
    {v : ℝ≥0} (hv : v ≠ 0) (hdb : ∀ w, acc a v w = exp (-w) * acc a v (-w)) (w : ℝ) :
    acc a v w + acc a v (-w) * exp (-w) ≤ exp (-(v : ℝ) / 8) + exp (-(v : ℝ) / 8) * exp (-w) := by
  have h := acc_le ha h0 h1 hv (le_exp_neg ha h0 h1 hdb) w
  have e : acc a v (-w) * exp (-w) = acc a v w := by rw [hdb w]; ring
  have hs : exp (-w / 2 - v / 8) = exp (-(v : ℝ) / 8) * exp (-w / 2) := by
    rw [← exp_add]; congr 1; ring
  have hq : exp (-w) = exp (-w / 2) ^ 2 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [e, hq]
  rw [hs] at h
  nlinarith [mul_nonneg (exp_pos (-(v : ℝ) / 8)).le (sq_nonneg (1 - exp (-w / 2)))]

/-- `s² e^{-s²/8} ≤ 8/e`, attained at `s² = 8`. -/
theorem kappa (t : ℝ) : t * exp (-t / 8) ≤ 8 / exp 1 := by
  have h := add_one_le_exp (t / 8 - 1)
  have e : exp (t / 8 - 1) * exp (-t / 8) * exp 1 = 1 := by
    rw [← exp_add, ← exp_add]; simp [show t / 8 - 1 + -t / 8 + 1 = 0 by ring]
  rw [le_div_iff₀ (exp_pos 1)]
  have p : 0 < exp (-t / 8) * exp 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h p.le]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Ω} {W : Ω → ℝ}

open Acceptance Penalty

/-- `prop:any-rule`, mean acceptance of a stationary chain, against swap-invariant weights `h`.
The rule `a v` may depend on the noise variance. -/
theorem acceptance_le (hF : FlipSymmetric P F W) {v : Ω → ℝ≥0} (hvm : Measurable v)
    (hvF : ∀ ω, v (F ω) = v ω) {h : Ω → ℝ≥0∞} (hh : Measurable h) (hhF : ∀ ω, h (F ω) = h ω)
    (hz : ∀ ω, v ω = 0 → h ω = 0) {a : ℝ≥0 → ℝ → ℝ} (ha : ∀ s, Measurable (a s))
    (h0 : ∀ s y, 0 ≤ a s y) (h1 : ∀ s y, a s y ≤ 1)
    (hdb : ∀ s, s ≠ 0 → ∀ w, acc (a s) s w = exp (-w) * acc (a s) s (-w))
    (hm : Measurable fun ω => acc (a (v ω)) (v ω) (W ω)) :
    ∫⁻ ω, h ω * ENNReal.ofReal (acc (a (v ω)) (v ω) (W ω)) ∂P ≤
      ∫⁻ ω, h ω * ENNReal.ofReal (exp (-(v ω : ℝ) / 8)) ∂P := by
  refine lintegral_le_of_paired
    (f := fun ω => h ω * ENNReal.ofReal (acc (a (v ω)) (v ω) (W ω)))
    (g := fun ω => h ω * ENNReal.ofReal (exp (-(v ω : ℝ) / 8))) hF
    (hh.mul hm.ennreal_ofReal) (hh.mul (by fun_prop)) fun ω => ?_
  rw [hhF, hvF, hF.odd]
  by_cases hω : v ω = 0
  · rw [hz ω hω]; simp
  · have hp := acc_pair (ha (v ω)) (h0 _) (h1 _) hω (hdb _ hω) (W ω)
    have n0 : ∀ w, 0 ≤ acc (a (v ω)) (v ω) w := fun w => integral_nonneg (h0 _)
    have hp' := ENNReal.ofReal_le_ofReal hp
    rw [ENNReal.ofReal_add (n0 _) (mul_nonneg (n0 _) (exp_pos _).le), ENNReal.ofReal_mul (n0 _),
      ENNReal.ofReal_add (exp_pos _).le (by positivity), ENNReal.ofReal_mul (exp_pos _).le] at hp'
    calc _ = h ω * (ENNReal.ofReal (acc (a (v ω)) (v ω) (W ω)) +
          ENNReal.ofReal (acc (a (v ω)) (v ω) (-W ω)) * e (W ω)) := by ring
      _ ≤ h ω * (ENNReal.ofReal (exp (-(v ω : ℝ) / 8)) +
          ENNReal.ofReal (exp (-(v ω : ℝ) / 8)) * e (W ω)) := mul_le_mul' le_rfl hp'
      _ = _ := by ring

/-- `prop:any-rule`: the total expected squared jump is at most `(8/e) E B / σ₁²`. The cost bound
then follows from `Penalty.cost_ge`. -/
theorem total_jump_le (hF : FlipSymmetric P F W) {v : Ω → ℝ≥0} (hvm : Measurable v)
    (hvF : ∀ ω, v (F ω) = v ω) {r2 B : Ω → ℝ≥0∞} (hr : Measurable r2) (hrF : ∀ ω, r2 (F ω) = r2 ω)
    (hB : Measurable B) {σ2 : ℝ≥0∞} (hσ : σ2 ≠ 0) (hσ' : σ2 ≠ ∞)
    (hnoise : ∀ ω, σ2 * r2 ω ≤ (v ω : ℝ≥0∞) * B ω) {a : ℝ≥0 → ℝ → ℝ} (ha : ∀ s, Measurable (a s))
    (h0 : ∀ s y, 0 ≤ a s y) (h1 : ∀ s y, a s y ≤ 1)
    (hdb : ∀ s, s ≠ 0 → ∀ w, acc (a s) s w = exp (-w) * acc (a s) s (-w))
    (hm : Measurable fun ω => acc (a (v ω)) (v ω) (W ω)) :
    σ2 * ∫⁻ ω, r2 ω * ENNReal.ofReal (acc (a (v ω)) (v ω) (W ω)) ∂P ≤
      ENNReal.ofReal (8 / exp 1) * ∫⁻ ω, B ω ∂P := by
  have hz : ∀ ω, v ω = 0 → r2 ω = 0 := fun ω hω => by
    have := hnoise ω
    simp only [hω, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, mul_eq_zero] at this
    exact this.resolve_left hσ
  calc _ ≤ σ2 * ∫⁻ ω, r2 ω * ENNReal.ofReal (exp (-(v ω : ℝ) / 8)) ∂P :=
        mul_le_mul' le_rfl (acceptance_le hF hvm hvF hr hrF hz ha h0 h1 hdb hm)
    _ = ∫⁻ ω, σ2 * (r2 ω * ENNReal.ofReal (exp (-(v ω : ℝ) / 8))) ∂P :=
        (lintegral_const_mul' _ _ hσ').symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (8 / exp 1) * B ω ∂P := by
        refine lintegral_mono fun ω => ?_
        have hk : (v ω : ℝ≥0∞) * ENNReal.ofReal (exp (-(v ω : ℝ) / 8)) ≤
            ENNReal.ofReal (8 / exp 1) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (v ω).coe_nonneg]
          exact ENNReal.ofReal_le_ofReal (kappa _)
        calc _ = σ2 * r2 ω * ENNReal.ofReal (exp (-(v ω : ℝ) / 8)) := by ring
          _ ≤ (v ω : ℝ≥0∞) * B ω * ENNReal.ofReal (exp (-(v ω : ℝ) / 8)) :=
              mul_le_mul' (hnoise ω) le_rfl
          _ = (v ω : ℝ≥0∞) * ENNReal.ofReal (exp (-(v ω : ℝ) / 8)) * B ω := by ring
          _ ≤ _ := mul_le_mul' hk le_rfl
    _ = _ := lintegral_const_mul _ hB

end RTS.AnyRule
