import RTS.Dynamics.Step.NoisyStep
import RTS.Concentration.LimitMap.GlobalAttraction
import RTS.Basics.MarkovChains.StationaryRateFromSteps

/-!
# The limit map on `X = {Q² ≤ R}` (paper: `lem:apx-reduced`, `prop:apx-attract`)

`F` maps `X` to itself, is continuous, enters `{Q² < R}` after two steps, and has an adapted distance
`VA` to its fixed point that shrinks by a fixed factor in one step on every bounded set.
-/

open Real Set Finset

namespace RTS.LimitMap

open LyapunovStep PlanarStep NoisyStep

variable {h s R Q : ℝ}

theorem xx_pos' (hs : 0 < s) (hm : Q ^ 2 ≤ R) : 0 < xx h s R Q := by
  have : 0 ≤ rr h R Q := by nlinarith [rr_sub h R Q, sq_nonneg (pp h Q)]
  unfold xx; positivity

theorem ZZ_pos' (h0 : 0 < h) (hs : 0 < s) (hm : Q ^ 2 ≤ R) : 0 < ZZ h s R Q := by
  have x0 := xx_pos' (h := h) hs hm
  have d0 := sqrt_pos.mpr x0
  have hp : h * pp h Q ≤ √(xx h s R Q) := by
    refine le_sqrt_of_sq_le ?_
    rw [xx, mul_pow]
    nlinarith [rr_sub h R Q, mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hm)]
  have : h * pp h Q * a1 (xx h s R Q) ≤ sinh √(xx h s R Q) := by
    rw [a1, mul_div_assoc', div_le_iff₀ d0, mul_comm]
    exact mul_le_mul_of_nonneg_left hp (sinh_nonneg_iff.mpr d0.le)
  rw [ZZ]; linarith [sinh_lt_cosh √(xx h s R Q)]

theorem a_rel {x : ℝ} (hx : 0 < x) : a1 x ^ 2 = 2 * a2 x + x * a2 x ^ 2 ∧ cosh √x = 1 + x * a2 x := by
  have d2 := sq_sqrt hx.le
  have hc : cosh √x = 1 + x * a2 x := by rw [a2]; field_simp; ring
  refine ⟨?_, hc⟩
  have h1 := cosh_sq √x
  have h2 : sinh √x ^ 2 = x * a1 x ^ 2 := by
    rw [a1, div_pow, d2]; field_simp
  rw [h2, hc] at h1
  have : x * (a1 x ^ 2 - (2 * a2 x + x * a2 x ^ 2)) = 0 := by linear_combination -h1
  linarith [(mul_eq_zero.mp this).resolve_left hx.ne']

/-- The exact identity for `|y|² - (y·u₁)²`, valid also at `Q² = R`. -/
theorem m_eq (h0 : 0 < h) (hs : 0 < s) (hm : Q ^ 2 ≤ R) :
    (rr h R Q - ee h s R Q ^ 2) * ZZ h s R Q ^ 2 = (R - Q ^ 2) + s * rr h R Q * GG h s R Q := by
  have x0 := xx_pos' (h := h) hs hm
  have z0 := ZZ_pos' h0 hs hm
  obtain ⟨r1, r2⟩ := a_rel x0
  have hN : ee h s R Q * ZZ h s R Q =
      pp h Q - rr h R Q * h * (a1 (xx h s R Q) - a2 (xx h s R Q) * h * pp h Q) := by
    rw [ee, sub_mul, div_mul_cancel₀ _ z0.ne', ZZ, r2, ← rr_sub h R Q]
    nth_rewrite 1 [xx]; ring
  have : (rr h R Q - ee h s R Q ^ 2) * ZZ h s R Q ^ 2 =
      rr h R Q * ZZ h s R Q ^ 2 - (ee h s R Q * ZZ h s R Q) ^ 2 := by ring
  rw [this, hN, ZZ, r2, GG, ← rr_sub h R Q]
  have xe : s = xx h s R Q - h ^ 2 * rr h R Q := by rw [xx]; ring
  generalize xx h s R Q = x at *
  rw [xe]
  linear_combination rr h R Q * ((h * pp h Q) ^ 2 - x) * r1

theorem m_next (ρ : ℝ) : F1 h s R Q - F2 h s ρ R Q ^ 2 =
    rr h R Q - ee h s R Q ^ 2 + (1 - ρ ^ 2) * (ee h s R Q + h / 2) ^ 2 := by
  rw [F1, F2]; ring

theorem ee_sq_le (h0 : 0 < h) (hs : 0 < s) (hm : Q ^ 2 ≤ R) : ee h s R Q ^ 2 ≤ rr h R Q := by
  have e := m_eq h0 hs hm
  have z0 := ZZ_pos' h0 hs hm
  have r0 : 0 ≤ rr h R Q := by nlinarith [rr_sub h R Q, sq_nonneg (pp h Q)]
  have g0 : 0 ≤ GG h s R Q := by unfold GG; positivity
  have : 0 ≤ (rr h R Q - ee h s R Q ^ 2) * ZZ h s R Q ^ 2 := by
    rw [e]; have := mul_nonneg (mul_nonneg hs.le r0) g0; linarith
  linarith [nonneg_of_mul_nonneg_left this (by positivity)]

theorem ee_sq_lt (h0 : 0 < h) (hs : 0 < s) (hm : Q ^ 2 ≤ R) (hp : Q ^ 2 < R ∨ pp h Q ≠ 0) :
    ee h s R Q ^ 2 < rr h R Q := by
  have e := m_eq h0 hs hm
  have z0 := ZZ_pos' h0 hs hm
  have x0 := xx_pos' (h := h) hs hm
  have rs := rr_sub h R Q
  have r0 : 0 ≤ rr h R Q := by nlinarith [sq_nonneg (pp h Q)]
  have g0 : 0 ≤ GG h s R Q := by unfold GG; positivity
  have : 0 < (rr h R Q - ee h s R Q ^ 2) * ZZ h s R Q ^ 2 := by
    rw [e]
    have k := mul_nonneg (mul_nonneg hs.le r0) g0
    rcases hm.lt_or_eq with g | g
    · linarith
    have hp := hp.resolve_left (by linarith)
    have p2 : 0 < pp h Q ^ 2 := by positivity
    have : 0 < GG h s R Q := by
      refine lt_of_le_of_ne g0 fun hg => ?_
      have hg : a1 (xx h s R Q) = a2 (xx h s R Q) * h * pp h Q := by
        rw [GG, eq_comm, sq_eq_zero_iff] at hg; linarith
      obtain ⟨r1, -⟩ := a_rel x0
      have xe : xx h s R Q = (h * pp h Q) ^ 2 + s := by
        rw [xx, show rr h R Q = pp h Q ^ 2 by linarith]; ring
      have apos : 0 < a2 (xx h s R Q) :=
        div_pos (by linarith [one_lt_cosh.mpr (sqrt_pos.mpr x0).ne']) x0
      rw [hg] at r1
      nth_rewrite 3 [xe] at r1
      nlinarith [mul_pos hs (pow_pos apos 2)]
    have : 0 < s * rr h R Q * GG h s R Q := mul_pos (mul_pos hs (by linarith)) this
    linarith
  linarith [pos_of_mul_pos_left this (by positivity)]

section Fl
variable {σ T : ℝ}

theorem rho_le (hT : 0 ≤ T) : (1 / √(1 + T)) ^ 2 ≤ 1 := by
  rw [div_pow, one_pow, sq_sqrt (by linarith)]; exact div_le_one_of_le₀ (by linarith) (by linarith)

theorem Fl_m (hT : 0 ≤ T) (z : ℝ × ℝ) :
    rr h z.1 z.2 - ee h (σ ^ 2 * h ^ 2) z.1 z.2 ^ 2 ≤ (Fl h σ T z).1 - (Fl h σ T z).2 ^ 2 := by
  have := mul_nonneg (sub_nonneg.mpr (rho_le hT))
    (sq_nonneg (ee h (σ ^ 2 * h ^ 2) z.1 z.2 + h / 2))
  simp only [Fl]; rw [m_next]; linarith

theorem Fl_mem (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) :
    (Fl h σ T z).2 ^ 2 ≤ (Fl h σ T z).1 := by
  linarith [Fl_m (h := h) (σ := σ) hT z, ee_sq_le h0 (by positivity : 0 < σ ^ 2 * h ^ 2) hz]

/-- After two steps the state is off the line `x ∥ u`. -/
theorem Fl_two (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) :
    (Fl h σ T (Fl h σ T z)).2 ^ 2 < (Fl h σ T (Fl h σ T z)).1 := by
  have hs : 0 < σ ^ 2 * h ^ 2 := by positivity
  have h1 := Fl_mem h0 hσ hT hz
  suffices (Fl h σ T z).2 ^ 2 < (Fl h σ T z).1 ∨ pp h (Fl h σ T z).2 ≠ 0 by
    linarith [Fl_m (h := h) (σ := σ) hT (Fl h σ T z), ee_sq_lt h0 hs h1 this]
  by_cases hp : z.2 ^ 2 < z.1 ∨ pp h z.2 ≠ 0
  · left; linarith [Fl_m (h := h) (σ := σ) hT z, ee_sq_lt h0 hs hz hp]
  · push Not at hp
    right
    have r : rr h z.1 z.2 = 0 := by
      have := rr_sub h z.1 z.2
      rw [hp.2] at this; linarith [hp.1]
    have e : ee h (σ ^ 2 * h ^ 2) z.1 z.2 = 0 := by
      have := ee_sq_le h0 hs hz
      rw [r] at this; exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))
    have : 0 < 1 / √(1 + T) := by positivity
    simp only [Fl, F2, e, pp]; positivity

theorem Fl_radius (h0 : 0 < h) (hσ : 0 < σ) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) :
    √(Fl h σ T z).1 ≤ √z.1 + h := by
  have z0 : 0 ≤ z.1 := (sq_nonneg _).trans hz
  have e := ee_sq_le h0 (by positivity : 0 < σ ^ 2 * h ^ 2) hz
  have q := (abs_le.mp (abs_le_of_sq_le_sq (hz.trans_eq (sq_sqrt z0).symm) (sqrt_nonneg _))).2
  have s2 := sq_sqrt z0
  have r : rr h z.1 z.2 ≤ (√z.1 + h / 2) ^ 2 := by
    rw [rr]; nlinarith [mul_le_mul_of_nonneg_left q h0.le]
  have e2 := (abs_le.mp (abs_le_of_sq_le_sq (e.trans r) (by positivity))).2
  rw [sqrt_le_left (by positivity)]
  simp only [Fl, F1]; nlinarith [mul_le_mul_of_nonneg_left e2 h0.le]

theorem Fl_smooth (h0 : 0 < h) (hσ : 0 < σ) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) :
    ContDiffAt ℝ 1 (Fl h σ T) z := by
  have hs : 0 < σ ^ 2 * h ^ 2 := by positivity
  have x0 := xx_pos' (h := h) hs hz
  have cX : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => xx h (σ ^ 2 * h ^ 2) z.1 z.2) z := by
    unfold xx rr; fun_prop
  have c1 := (contDiffAt_a1 x0).comp z cX
  have c2 := (contDiffAt_a2 x0).comp z cX
  have c3 := (contDiff_cosh.contDiffAt.comp _ (contDiffAt_sqrt (n := 1) x0.ne')).comp z cX
  simp only [Function.comp_def] at c1 c2 c3
  have cp : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => pp h z.2) z := by unfold pp; fun_prop
  have cr : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => rr h z.1 z.2) z := by unfold rr; fun_prop
  have cz : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => ZZ h (σ ^ 2 * h ^ 2) z.1 z.2) z := by
    unfold ZZ; fun_prop
  have ce : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => ee h (σ ^ 2 * h ^ 2) z.1 z.2) z := by
    unfold ee
    exact cp.sub (ContDiffAt.div (by fun_prop) cz (ZZ_pos' h0 hs hz).ne')
  unfold Fl F1 F2
  exact ContDiffAt.prodMk (by fun_prop) (by fun_prop)

end Fl

end RTS.LimitMap
