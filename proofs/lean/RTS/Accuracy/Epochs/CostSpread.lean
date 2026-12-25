import RTS.Accuracy.Epochs.CostExcess

/-!
# The price of symmetric epochs, part 1: the spread of a function over an interval (paper: `app:epochs`, online appendix: `prop:f-symmetric`)

The errors of the batches of an epoch have the sum zero. So only the variance of the response over the epoch counts, and `spread` is this
variance times the square of the length of the interval.

* The spread is a double integral of squares of differences. So it is monotone in the differences (`spread_mono`), and it decreases if the
  interval becomes smaller (`spread_sub`).
* The response to a batch that is used at the times `t + s` and `t - s` before the end is even in `s`. If the second derivative of the response
  has absolute values between `a` and `b` on the interval `[t - T, t + T]`, then the spread lies between those of `a s²` and `b s²`
  (`pair_spread_ge`, `pair_spread_le`), which are `a² 4 T⁶ / 45` and `b² 4 T⁶ / 45` (`spread_square`).
-/

open Filter Topology MeasureTheory Set

namespace RTS.EpochCost

open EpoHeat Langevin

/-! ### The spread of a function over an interval -/

/-- `(b - a) ∫ g² - (∫ g)²`: the variance of `g` over the interval, times the square of the length. -/
noncomputable def spread (a b : ℝ) (g : ℝ → ℝ) : ℝ := (b - a) * (∫ s in a..b, g s ^ 2) - (∫ s in a..b, g s) ^ 2

section spread

variable {a b : ℝ} {g G : ℝ → ℝ}

theorem inner_spread (cg : Continuous g) (a b s : ℝ) : ∫ r in a..b, (g s - g r) ^ 2 =
    (b - a) * g s ^ 2 - 2 * (∫ r in a..b, g r) * g s + ∫ r in a..b, g r ^ 2 := by
  have i0 : IntervalIntegrable (fun r => 2 * g s * g r) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun r => g r ^ 2) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun _ : ℝ => g s ^ 2) volume a b := continuous_const.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun r => g s ^ 2 - 2 * g s * g r) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  have e : ∀ r, (g s - g r) ^ 2 = g s ^ 2 - 2 * g s * g r + g r ^ 2 := fun r => by ring
  simp only [e]
  rw [intervalIntegral.integral_add i3 i1, intervalIntegral.integral_sub i2 i0, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

theorem inner_continuous (cg : Continuous g) (a b : ℝ) : Continuous fun s => ∫ r in a..b, (g s - g r) ^ 2 := by
  simp only [inner_spread cg]; fun_prop

/-- The spread is half the double integral of the squares of the differences. -/
theorem two_spread (cg : Continuous g) (a b : ℝ) : ∫ s in a..b, ∫ r in a..b, (g s - g r) ^ 2 = 2 * spread a b g := by
  simp only [inner_spread cg]
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ r in a..b, g r := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ r in a..b, g r ^ 2 := ⟨_, rfl⟩
  rw [spread, ← hI, ← hJ]
  have i0 : IntervalIntegrable (fun s => 2 * I * g s) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun s => (b - a) * g s ^ 2) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun _ : ℝ => J) volume a b := continuous_const.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun s => (b - a) * g s ^ 2 - 2 * I * g s) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i3 i2, intervalIntegral.integral_sub i1 i0, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, smul_eq_mul, ← hI, ← hJ]
  ring

/-- **The spread is monotone in the differences.** -/
theorem spread_mono (hab : a ≤ b) (cg : Continuous g) (cG : Continuous G) (H : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, |g s - g r| ≤ |G s - G r|) :
    spread a b g ≤ spread a b G := by
  have h : ∫ s in a..b, ∫ r in a..b, (g s - g r) ^ 2 ≤ ∫ s in a..b, ∫ r in a..b, (G s - G r) ^ 2 :=
    intervalIntegral.integral_mono_on hab ((inner_continuous cg a b).intervalIntegrable _ _) ((inner_continuous cG a b).intervalIntegrable _ _)
      fun s hs => intervalIntegral.integral_mono_on hab ((by fun_prop : Continuous fun r => (g s - g r) ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun r => (G s - G r) ^ 2).intervalIntegrable _ _) fun r hr => sq_le_sq.mpr (H s hs r hr)
  rw [two_spread cg, two_spread cG] at h
  linarith

theorem spread_nonneg (hab : a ≤ b) (cg : Continuous g) : 0 ≤ spread a b g := by
  have h := spread_mono (g := fun _ => 0) hab continuous_const cg fun s _ r _ => by simp
  simpa [spread] using h

theorem spread_sub {c d : ℝ} (h1 : a ≤ c) (h2 : c ≤ d) (h3 : d ≤ b) (cg : Continuous g) : spread c d g ≤ spread a b g := by
  have cf : ∀ s, Continuous fun r => (g s - g r) ^ 2 := fun s => by fun_prop
  have h : ∫ s in c..d, ∫ r in c..d, (g s - g r) ^ 2 ≤ ∫ s in a..b, ∫ r in a..b, (g s - g r) ^ 2 := by
    calc ∫ s in c..d, ∫ r in c..d, (g s - g r) ^ 2 ≤ ∫ s in c..d, ∫ r in a..b, (g s - g r) ^ 2 :=
          intervalIntegral.integral_mono_on h2 ((inner_continuous cg c d).intervalIntegrable _ _)
            ((inner_continuous cg a b).intervalIntegrable _ _) fun s _ =>
              intervalIntegral.integral_mono_interval h1 h2 h3 (.of_forall fun r => sq_nonneg _) ((cf s).intervalIntegrable _ _)
      _ ≤ _ := intervalIntegral.integral_mono_interval h1 h2 h3
          (.of_forall fun s => intervalIntegral.integral_nonneg (h1.trans (h2.trans h3)) fun r _ => sq_nonneg _)
          ((inner_continuous cg a b).intervalIntegrable _ _)
  rw [two_spread cg, two_spread cg] at h
  linarith

theorem spread_square (c T : ℝ) : spread 0 T (fun s => c * s ^ 2) = c ^ 2 * (4 * T ^ 6 / 45) := by
  have e0 : ∀ s : ℝ, (c * s ^ 2) ^ 2 = c ^ 2 * s ^ 4 := fun s => by ring
  have e1 : ∫ s in (0 : ℝ)..T, (c * s ^ 2) ^ 2 = c ^ 2 * (T ^ 5 / 5) := by
    simp only [e0]; rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have e2 : ∫ s in (0 : ℝ)..T, c * s ^ 2 = c * (T ^ 3 / 3) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
  rw [spread, e1, e2]; ring

theorem spread_linear (c a b : ℝ) : spread a b (fun s => c * s) = c ^ 2 * (b - a) ^ 4 / 12 := by
  have e0 : ∀ s : ℝ, (c * s) ^ 2 = c ^ 2 * s ^ 2 := fun s => by ring
  have e1 : ∫ s in a..b, (c * s) ^ 2 = c ^ 2 * ((b ^ 3 - a ^ 3) / 3) := by
    simp only [e0]; rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have e2 : ∫ s in a..b, c * s = c * ((b ^ 2 - a ^ 2) / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
  rw [spread, e1, e2]; ring

end spread

/-! ### Even functions -/

theorem mono_upto {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (cf : Continuous f') {r s : ℝ} (rs : r ≤ s) (hb : ∀ t ∈ Icc r s, 0 ≤ f' t) :
    f r ≤ f s := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (cf.intervalIntegrable r s)
  have p := intervalIntegral.integral_nonneg (μ := volume) rs hb
  linarith

/-- `F (t + s) + F (t - s)`, an even function of `s`. -/
def pairAt (F : ℝ → ℝ) (t s : ℝ) : ℝ := F (t + s) + F (t - s)

section pair

variable {F F1 F2 : ℝ → ℝ} {t T a b : ℝ}

theorem pairAt_continuous (cF : Continuous F) (t : ℝ) : Continuous (pairAt F t) := by unfold pairAt; fun_prop

theorem pair_deriv (h1 : ∀ x, HasDerivAt F (F1 x) x) (t s : ℝ) : HasDerivAt (pairAt F t) (F1 (t + s) - F1 (t - s)) s :=
  (((h1 (t + s)).comp_const_add t s).add ((h1 (t - s)).comp_const_sub t s)).congr_deriv (by ring)

theorem pair_ge (h1 : ∀ x, HasDerivAt F (F1 x) x) (h2 : ∀ x, HasDerivAt F1 (F2 x) x) (c1 : Continuous F1) (c2 : Continuous F2)
    (h : ∀ x ∈ Icc (t - T) (t + T), a ≤ F2 x) {r s : ℝ} (r0 : 0 ≤ r) (rs : r ≤ s) (sT : s ≤ T) :
    a * (s ^ 2 - r ^ 2) ≤ pairAt F t s - pairAt F t r := by
  have d : ∀ x, 0 ≤ x → x ≤ T → 0 ≤ F1 (t + x) - F1 (t - x) - 2 * a * x := fun x hx xT =>
    nonneg_upto (T := T) (f := fun x => F1 (t + x) - F1 (t - x) - 2 * a * x) (f' := fun x => F2 (t + x) + F2 (t - x) - 2 * a)
      (fun x => ((((h2 (t + x)).comp_const_add t x).sub ((h2 (t - x)).comp_const_sub t x)).sub
        ((hasDerivAt_id x).const_mul (2 * a))).congr_deriv (by ring)) (by fun_prop) (by simp) (fun y hy yT => by
          linarith [h (t + y) ⟨by linarith, by linarith⟩, h (t - y) ⟨by linarith, by linarith⟩]) hx xT
  have m := mono_upto (f := fun x => pairAt F t x - a * x ^ 2) (f' := fun x => F1 (t + x) - F1 (t - x) - 2 * a * x)
    (fun x => ((pair_deriv h1 t x).sub ((hasDerivAt_pow 2 x).const_mul a)).congr_deriv (by norm_num; ring)) (by fun_prop) rs
    fun x hx => d x (r0.trans hx.1) (hx.2.trans sT)
  linarith

/-- The same for `-F`. -/
theorem pair_le (h1 : ∀ x, HasDerivAt F (F1 x) x) (h2 : ∀ x, HasDerivAt F1 (F2 x) x) (c1 : Continuous F1) (c2 : Continuous F2)
    (h : ∀ x ∈ Icc (t - T) (t + T), F2 x ≤ b) {r s : ℝ} (r0 : 0 ≤ r) (rs : r ≤ s) (sT : s ≤ T) :
    pairAt F t s - pairAt F t r ≤ b * (s ^ 2 - r ^ 2) := by
  have k := pair_ge (F := fun x => -F x) (F1 := fun x => -F1 x) (F2 := fun x => -F2 x) (a := -b) (fun x => (h1 x).fun_neg) (fun x => (h2 x).fun_neg)
    c1.neg c2.neg (fun x hx => neg_le_neg (h x hx)) r0 rs sT
  simp only [pairAt] at k ⊢
  linarith

theorem pair_spread_le (h1 : ∀ x, HasDerivAt F (F1 x) x) (h2 : ∀ x, HasDerivAt F1 (F2 x) x) (c0 : Continuous F) (c1 : Continuous F1)
    (c2 : Continuous F2) (T0 : 0 ≤ T) (h : ∀ x ∈ Icc (t - T) (t + T), |F2 x| ≤ b) : spread 0 T (pairAt F t) ≤ b ^ 2 * (4 * T ^ 6 / 45) := by
  rw [← spread_square]
  have key : ∀ r s, 0 ≤ r → r ≤ s → s ≤ T → |pairAt F t s - pairAt F t r| ≤ |b * s ^ 2 - b * r ^ 2| := fun r s r0 rs sT => by
    have k1 := pair_ge (a := -b) h1 h2 c1 c2 (fun x hx => (abs_le.mp (h x hx)).1) r0 rs sT
    have k2 := pair_le h1 h2 c1 c2 (fun x hx => (abs_le.mp (h x hx)).2) r0 rs sT
    refine le_trans (abs_le.mpr ⟨?_, k2⟩) (le_trans (le_of_eq (by ring)) (le_abs_self _))
    linarith
  refine spread_mono T0 (pairAt_continuous c0 t) (by fun_prop) fun s hs r hr => ?_
  rcases le_total r s with h | h
  · exact key r s hr.1 h hs.2
  · rw [abs_sub_comm, abs_sub_comm (b * s ^ 2)]; exact key s r hs.1 h hr.2

theorem pair_spread_ge (h1 : ∀ x, HasDerivAt F (F1 x) x) (h2 : ∀ x, HasDerivAt F1 (F2 x) x) (c0 : Continuous F) (c1 : Continuous F1)
    (c2 : Continuous F2) (T0 : 0 ≤ T) (a0 : 0 ≤ a) (h : (∀ x ∈ Icc (t - T) (t + T), a ≤ F2 x) ∨ ∀ x ∈ Icc (t - T) (t + T), F2 x ≤ -a) :
    a ^ 2 * (4 * T ^ 6 / 45) ≤ spread 0 T (pairAt F t) := by
  rw [← spread_square]
  have key : ∀ r s, 0 ≤ r → r ≤ s → s ≤ T → |a * s ^ 2 - a * r ^ 2| ≤ |pairAt F t s - pairAt F t r| := fun r s r0 rs sT => by
    have p : 0 ≤ a * s ^ 2 - a * r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0 rs 2) a0]
    rw [abs_of_nonneg p]
    rcases h with h | h
    · have k := pair_ge h1 h2 c1 c2 h r0 rs sT
      exact le_trans (by linarith) (le_abs_self _)
    · have k := pair_le h1 h2 c1 c2 h r0 rs sT
      exact le_trans (by linarith) (neg_le_abs _)
  refine spread_mono T0 (by fun_prop) (pairAt_continuous c0 t) fun s hs r hr => ?_
  rcases le_total r s with h | h
  · exact key r s hr.1 h hs.2
  · rw [abs_sub_comm, abs_sub_comm (pairAt F t s)]; exact key s r hs.1 h hr.2

end pair

/-- A continuous function that is not small on an interval keeps its sign there. -/
theorem sign_const {f : ℝ → ℝ} (cf : Continuous f) {a b c : ℝ} (c0 : 0 < c) (H : ∀ x ∈ Icc a b, c ≤ |f x|) :
    (∀ x ∈ Icc a b, c ≤ f x) ∨ ∀ x ∈ Icc a b, f x ≤ -c := by
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx, fx⟩, y, hy, fy⟩ := h
  have x1 : f x ≤ -c := by rcases le_abs.mp (H x hx) with h | h <;> linarith
  have y1 : c ≤ f y := by rcases le_abs.mp (H y hy) with h | h <;> linarith
  obtain ⟨z, hz, fz⟩ := intermediate_value_uIcc (cf.continuousOn (s := uIcc x y))
    (show (0 : ℝ) ∈ uIcc (f x) (f y) from Set.mem_uIcc.mpr (.inl ⟨by linarith, by linarith⟩))
  have := H z (uIcc_subset_Icc hx hy hz)
  rw [fz, abs_zero] at this
  linarith

end RTS.EpochCost
