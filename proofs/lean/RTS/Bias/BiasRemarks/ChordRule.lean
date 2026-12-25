import RTS.Bias.BiasRemarks.IntroductionClaims

/-!
# The chord rule and the speed of HMC (paper: Section 1)

On `N(0, I)` a unit-mass Hamiltonian trajectory satisfies `x' = p`, `p' = -x`. The chord rule of NUTS stops when `(x_t - x_0)·p_0` or `(x_t - x_0)·p_t`
is no longer positive. `chord_end` and `chord_start` give the two products. For `x_0 ⊥ p_0` the first stop is the half turn if `|p_0|² ≤ 2 |x_0|²`
(`first_stop_slow`), and it is `arccos (-|x_0|²/(|p_0|² - |x_0|²)) < π` if `|p_0|² > 2 |x_0|²` (`first_stop_fast`). In the second case a faster start
stops earlier (`stop_anti`). The stopping angle therefore depends on the kinetic energy.
-/

open Real Set
open scoped RealInnerProductSpace

namespace RTS.TextCleanChord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x p : ℝ → E}

theorem momentum (dx : ∀ t, HasDerivAt x (p t) t) (dp : ∀ t, HasDerivAt p (-x t) t) (t : ℝ) : p t = cos t • p 0 - sin t • x 0 := by
  have h := (TextCleanIntro.hmc_ellipse (x := p) (p := fun t => -x t) dp (fun t => (dx t).neg) t).1
  rw [h, smul_neg, sub_eq_add_neg]

/-- The product of the chord with the momentum at its end. -/
theorem chord_end (dx : ∀ t, HasDerivAt x (p t) t) (dp : ∀ t, HasDerivAt p (-x t) t) (t : ℝ) :
    ⟪x t - x 0, p t⟫ = ⟪x 0, p 0⟫ * (cos (2 * t) - cos t) + sin t * (‖x 0‖ ^ 2 + (‖p 0‖ ^ 2 - ‖x 0‖ ^ 2) * cos t) := by
  rw [momentum dx dp t, (TextCleanIntro.hmc_ellipse dx dp t).1, cos_two_mul']
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (x 0) (p 0), RCLike.conj_to_real]
  ring

/-- The product of the chord with the momentum at its start. -/
theorem chord_start (dx : ∀ t, HasDerivAt x (p t) t) (dp : ∀ t, HasDerivAt p (-x t) t) (t : ℝ) :
    ⟪x t - x 0, p 0⟫ = ⟪x 0, p 0⟫ * (cos t - 1) + sin t * ‖p 0‖ ^ 2 := by
  rw [(TextCleanIntro.hmc_ellipse dx dp t).1]
  simp only [inner_sub_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  ring

/-- The chord rule stops at `t` when one of the two products is not positive. -/
def Stops (x p : ℝ → E) (t : ℝ) : Prop := ⟪x t - x 0, p 0⟫ ≤ 0 ∨ ⟪x t - x 0, p t⟫ ≤ 0

theorem stops_iff (dx : ∀ t, HasDerivAt x (p t) t) (dp : ∀ t, HasDerivAt p (-x t) t) (h0 : ⟪x 0, p 0⟫ = 0) (hp : p 0 ≠ 0) {t : ℝ} (t0 : 0 < t)
    (t1 : t < π) : Stops x p t ↔ ‖x 0‖ ^ 2 + (‖p 0‖ ^ 2 - ‖x 0‖ ^ 2) * cos t ≤ 0 := by
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi t0 t1
  have hb : 0 < ‖p 0‖ ^ 2 := by positivity
  rw [Stops, chord_start dx dp, chord_end dx dp, h0, zero_mul, zero_add, zero_mul, zero_add]
  constructor
  · rintro (h | h)
    · exact absurd h (not_le.2 (mul_pos hs hb))
    · exact nonpos_of_mul_nonpos_right h hs
  · exact fun h => Or.inr (mul_nonpos_of_nonneg_of_nonpos hs.le h)

/-- A start with `|p|² ≤ 2 |x|²` and `x ⊥ p` stops at the half turn. -/
theorem first_stop_slow (dx : ∀ t, HasDerivAt x (p t) t) (dp : ∀ t, HasDerivAt p (-x t) t) (h0 : ⟪x 0, p 0⟫ = 0) (hx : x 0 ≠ 0) (hp : p 0 ≠ 0)
    (h : ‖p 0‖ ^ 2 ≤ 2 * ‖x 0‖ ^ 2) : IsLeast {t | 0 < t ∧ Stops x p t} π := by
  have ha : 0 < ‖x 0‖ ^ 2 := by positivity
  have hb : 0 < ‖p 0‖ ^ 2 := by positivity
  refine ⟨⟨pi_pos, Or.inl ?_⟩, fun t ⟨t0, ht⟩ => ?_⟩
  · rw [chord_start dx dp, h0]; simp
  · by_contra hlt
    rw [not_le] at hlt
    rw [stops_iff dx dp h0 hp t0 hlt] at ht
    have c1 : cos t < 1 := by simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hlt.le t0
    have c2 : -1 < cos t := by simpa using cos_lt_cos_of_nonneg_of_le_pi t0.le le_rfl hlt
    rcases le_total 0 (cos t) with hc | hc
    · nlinarith [mul_nonneg hb.le hc, mul_pos ha (sub_pos.2 c1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 hc), mul_pos ha (neg_lt_iff_pos_add.1 c2)]

/-- A start with `|p|² > 2 |x|²` and `x ⊥ p` stops before the half turn, at an angle that depends on `|p|`. -/
theorem first_stop_fast (dx : ∀ t, HasDerivAt x (p t) t) (dp : ∀ t, HasDerivAt p (-x t) t) (h0 : ⟪x 0, p 0⟫ = 0) (hx : x 0 ≠ 0) (hp : p 0 ≠ 0)
    (h : 2 * ‖x 0‖ ^ 2 < ‖p 0‖ ^ 2) :
    IsLeast {t | 0 < t ∧ Stops x p t} (arccos (-(‖x 0‖ ^ 2 / (‖p 0‖ ^ 2 - ‖x 0‖ ^ 2)))) ∧ arccos (-(‖x 0‖ ^ 2 / (‖p 0‖ ^ 2 - ‖x 0‖ ^ 2))) < π := by
  have ha : 0 < ‖x 0‖ ^ 2 := by positivity
  have hd : 0 < ‖p 0‖ ^ 2 - ‖x 0‖ ^ 2 := by linarith
  set r := ‖x 0‖ ^ 2 / (‖p 0‖ ^ 2 - ‖x 0‖ ^ 2) with hr
  have r0 : 0 < r := div_pos ha hd
  have r1 : r < 1 := (div_lt_one hd).2 (by linarith)
  have er : (‖p 0‖ ^ 2 - ‖x 0‖ ^ 2) * r = ‖x 0‖ ^ 2 := by rw [hr]; field_simp
  have T0 : 0 < arccos (-r) := arccos_pos.2 (by linarith)
  have T1 : arccos (-r) < π := lt_of_le_of_ne (arccos_le_pi _) fun e => by linarith [arccos_eq_pi.1 e]
  have eT : cos (arccos (-r)) = -r := cos_arccos (by linarith) (by linarith)
  refine ⟨⟨⟨T0, (stops_iff dx dp h0 hp T0 T1).2 ?_⟩, fun t ⟨t0, ht⟩ => ?_⟩, T1⟩
  · rw [eT]; linarith
  · by_contra hlt
    rw [not_le] at hlt
    rw [stops_iff dx dp h0 hp t0 (hlt.trans T1)] at ht
    have hc : -r < cos t := eT ▸ cos_lt_cos_of_nonneg_of_le_pi t0.le T1.le hlt
    nlinarith [mul_pos hd (neg_lt_iff_pos_add.1 hc)]

/-- Among the starts of `first_stop_fast` at a given radius, a larger kinetic energy stops earlier. -/
theorem stop_anti {a : ℝ} (ha : 0 < a) : StrictAntiOn (fun b : ℝ => arccos (-(a / (b - a)))) (Ioi (2 * a)) := by
  intro b hb b' hb' hlt
  have h1 : 0 < b - a := by have := mem_Ioi.1 hb; linarith
  have h2 : 0 < b' - a := by linarith
  have h3 : a / (b' - a) < a / (b - a) := div_lt_div_of_pos_left ha h1 (by linarith)
  have h4 : a / (b - a) < 1 := (div_lt_one h1).2 (by have := mem_Ioi.1 hb; linarith)
  have h5 : 0 < a / (b' - a) := div_pos ha h2
  exact arccos_lt_arccos (by linarith) (by linarith) (by linarith)

end RTS.TextCleanChord
