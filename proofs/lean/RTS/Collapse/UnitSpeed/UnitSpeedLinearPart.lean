import RTS.Collapse.UnitSpeed.UnitSpeedMatrixStep

/-!
# The linear part of the unit-speed step contracts (finite step, `thm:unit-speed`)

`T` is the noise-free step after the refresh factor `c`. In the energy `|x|² + (1 - h²/4)|v|²` it never expands, and two steps
contract by a factor that depends only on `h`, on the refresh and on a bound `ζ` for the noise per step. `V` is a quadratic form
in which every step contracts.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.SphereDirectionalLinear

open GaussOp MidpointLaw SphereDirectionalStep

section algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The energy that the clean step preserves. -/
noncomputable def nq (h : ℝ) (z : E × E) : ℝ := ‖z.1‖ ^ 2 + (1 - h ^ 2 / 4) * ‖z.2‖ ^ 2

/-- New velocity of the noise-free step. -/
noncomputable def Tv (h c : ℝ) (P : E →L[ℝ] E) : E × E →L[ℝ] E :=
  -(h • P.comp (ContinuousLinearMap.fst ℝ E E)) +
    c • ((2 * (1 - h ^ 2 / 4)) • P.comp (ContinuousLinearMap.snd ℝ E E) - ContinuousLinearMap.snd ℝ E E)

/-- The noise-free step with the refresh factor `c`. -/
noncomputable def T (h c : ℝ) (P : E →L[ℝ] E) : E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.fst ℝ E E + (h / 2) • (c • ContinuousLinearMap.snd ℝ E E + Tv h c P)).prod (Tv h c P)

variable {h c : ℝ} {Z P : E →L[ℝ] E}

theorem Tv_apply (z : E × E) : Tv h c P z = -(h • P z.1) + c • ((2 * (1 - h ^ 2 / 4)) • P z.2 - z.2) := rfl

theorem T_apply (z : E × E) : T h c P z = (z.1 + (h / 2) • (c • z.2 + Tv h c P z), Tv h c P z) := rfl

theorem nq_nonneg (m0 : 0 ≤ 1 - h ^ 2 / 4) (z : E × E) : 0 ≤ nq h z := by unfold nq; positivity

theorem nq_smul (t : ℝ) (z : E × E) : nq h (t • z) = t ^ 2 * nq h z := by
  unfold nq
  rw [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, mul_pow, mul_pow, norm_eq_abs, sq_abs]; ring

theorem norm_sq_add_le {ε : ℝ} (e0 : 0 < ε) (a b : E) : ‖a + b‖ ^ 2 ≤ (1 + ε) * ‖a‖ ^ 2 + (1 + 1 / ε) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h2 : 2 * (‖a‖ * ‖b‖) ≤ ε * ‖a‖ ^ 2 + 1 / ε * ‖b‖ ^ 2 := by
    have : 0 ≤ (ε * ‖a‖ - ‖b‖) ^ 2 / ε := by positivity
    have e : (ε * ‖a‖ - ‖b‖) ^ 2 / ε = ε * ‖a‖ ^ 2 - 2 * (‖a‖ * ‖b‖) + 1 / ε * ‖b‖ ^ 2 := by field_simp; ring
    linarith
  nlinarith

theorem nq_add_le (m0 : 0 ≤ 1 - h ^ 2 / 4) {ε : ℝ} (e0 : 0 < ε) (a b : E × E) :
    nq h (a + b) ≤ (1 + ε) * nq h a + (1 + 1 / ε) * nq h b := by
  unfold nq
  have h1 := norm_sq_add_le e0 a.1 b.1
  have h2 := mul_le_mul_of_nonneg_left (norm_sq_add_le e0 a.2 b.2) m0
  rw [Prod.fst_add, Prod.snd_add]; linarith

/-- The energy balance of one step: only the component `ω` of the damping loses energy. -/
theorem balance (z : E × E) : nq h (T h c P z) + (‖(1 - h ^ 2 / 4) • (c • z.2) - (h / 2) • z.1‖ ^ 2 -
    ‖(2 : ℝ) • P ((1 - h ^ 2 / 4) • (c • z.2) - (h / 2) • z.1) - ((1 - h ^ 2 / 4) • (c • z.2) - (h / 2) • z.1)‖ ^ 2) =
      nq h (z.1, c • z.2) := by
  obtain ⟨w, hw⟩ : ∃ w, w = c • z.2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 1 - h ^ 2 / 4 := ⟨_, rfl⟩
  have hm' : h ^ 2 = 4 * (1 - m) := by rw [hm]; ring
  obtain ⟨ω, hω⟩ : ∃ ω, ω = m • w - (h / 2) • z.1 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = (2 : ℝ) • P ω - ω := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = z.1 + (h / 2) • w := ⟨_, rfl⟩
  have e1 : Tv h c P z = η - (h / 2) • y := by
    rw [Tv_apply, hη, hω, hy, map_sub, map_smul, map_smul, ← hm]
    have : c • ((2 * m) • P z.2 - z.2) = (2 * m) • P w - w := by rw [hw, map_smul]; module
    rw [this]
    have q : w = m • w + (h / 2 * (h / 2)) • w := by
      rw [← add_smul, show m + h / 2 * (h / 2) = 1 by rw [hm]; ring, one_smul]
    nth_rewrite 2 [q]
    module
  have e2 : (T h c P z).1 = m • y + (h / 2) • η := by
    rw [T_apply]
    change z.1 + (h / 2) • (c • z.2 + Tv h c P z) = _
    rw [e1, ← hw]
    have q : y = m • y + (h / 2 * (h / 2)) • y := by
      rw [← add_smul, show m + h / 2 * (h / 2) = 1 by rw [hm]; ring, one_smul]
    have q2 : z.1 = y - (h / 2) • w := by rw [hy]; abel
    rw [q2]
    nth_rewrite 1 [q]
    module
  have e3 : (T h c P z).2 = η - (h / 2) • y := by rw [← e1]; rfl
  have a1 : ‖m • y + (h / 2) • η‖ ^ 2 + m * ‖η - (h / 2) • y‖ ^ 2 = m * ‖y‖ ^ 2 + ‖η‖ ^ 2 := by
    rw [@norm_add_sq_real, @norm_sub_sq_real, norm_smul, norm_smul, norm_smul, mul_pow, mul_pow, mul_pow, norm_eq_abs,
        norm_eq_abs,
      sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm η y]
    linear_combination (‖η‖ ^ 2 / 4 + m * ‖y‖ ^ 2 / 4) * hm'
  have a2 : m * ‖y‖ ^ 2 + ‖ω‖ ^ 2 = ‖z.1‖ ^ 2 + m * ‖w‖ ^ 2 := by
    rw [hy, hω, @norm_add_sq_real, @norm_sub_sq_real, norm_smul, norm_smul, norm_smul, mul_pow, mul_pow, mul_pow, norm_eq_abs,
      norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm w z.1]
    linear_combination (‖z.1‖ ^ 2 / 4 + m * ‖w‖ ^ 2 / 4) * hm'
  unfold nq
  rw [e2, e3, ← hw, ← hm, ← hω, ← hη, a1]
  linarith

theorem damp_le (D : Damp Z P) (a : E) : ‖(2 : ℝ) • P a - a‖ ≤ ‖a‖ := by
  have := D.balance a; have := D.pos (P a)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)

theorem T_le (D : Damp Z P) (z : E × E) : nq h (T h c P z) ≤ ‖z.1‖ ^ 2 + (1 - h ^ 2 / 4) * (c ^ 2 * ‖z.2‖ ^ 2) := by
  have b := balance (h := h) (c := c) (P := P) z
  have d := pow_le_pow_left₀ (norm_nonneg _) (damp_le D ((1 - h ^ 2 / 4) • (c • z.2) - (h / 2) • z.1)) 2
  have e : nq h (z.1, c • z.2) = ‖z.1‖ ^ 2 + (1 - h ^ 2 / 4) * (c ^ 2 * ‖z.2‖ ^ 2) := by
    unfold nq; rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
  linarith

/-- The damping is bounded below when the noise per step is bounded. -/
theorem le_damp (D : Damp Z P) {ζ : ℝ} (hz : ∀ x, ‖Z x‖ ≤ ζ * ‖x‖) (x : E) : ‖x‖ ≤ (1 + ζ / 4) * ‖P x‖ := by
  have h1 := D.inv' x
  calc ‖x‖ = ‖P x + (1 / 4 : ℝ) • Z (P x)‖ := by rw [h1]
    _ ≤ ‖P x‖ + 1 / 4 * ‖Z (P x)‖ := (norm_add_le _ _).trans (by rw [norm_smul, norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)])
    _ ≤ _ := by have := hz (P x); linarith

/-- The two-step factor of the energy. -/
noncomputable def th (h s ζ : ℝ) : ℝ := 1 - s ^ 2 * (1 - h ^ 2 / 4) / (2 * ((1 + ζ / 4) / h) ^ 2 + 1)

theorem th_facts {s ζ : ℝ} (h0 : 0 < h) (h2 : h < 2) (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) (z0 : 0 ≤ ζ) :
    0 < th h s ζ ∧ th h s ζ < 1 := by
  have m0 := (ta_facts h0 h2).2.2
  have s1 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have b0 : 0 < 2 * ((1 + ζ / 4) / h) ^ 2 := by positivity
  have n0 : 0 < s ^ 2 * (1 - h ^ 2 / 4) := by positivity
  have n1 : s ^ 2 * (1 - h ^ 2 / 4) ≤ 1 := by nlinarith [sq_nonneg h]
  unfold th
  constructor
  · have : s ^ 2 * (1 - h ^ 2 / 4) / (2 * ((1 + ζ / 4) / h) ^ 2 + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  · have : 0 < s ^ 2 * (1 - h ^ 2 / 4) / (2 * ((1 + ζ / 4) / h) ^ 2 + 1) := by positivity
    linarith

/-- **Two steps contract the energy.** -/
theorem two_steps (D : Damp Z P) {s ζ : ℝ} (h0 : 0 < h) (h2 : h < 2) (c0 : 0 ≤ c) (s0 : 0 < s)
    (cs : c ^ 2 + s ^ 2 = 1) (z0 : 0 ≤ ζ)
    (hz : ∀ x, ‖Z x‖ ≤ ζ * ‖x‖) (z : E × E) : nq h (T h c P (T h c P z)) ≤ th h s ζ * nq h z := by
  obtain ⟨-, -, m0⟩ := ta_facts h0 h2
  obtain ⟨m, hm⟩ : ∃ m, m = 1 - h ^ 2 / 4 := ⟨_, rfl⟩
  rw [← hm] at m0
  have m1 : m ≤ 1 := by rw [hm]; nlinarith [sq_nonneg h]
  have c1 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have b1 := T_le (h := h) (c := c) D (T h c P z)
  have b2 := T_le (h := h) (c := c) D z
  obtain ⟨p, hp⟩ : ∃ p, p = ‖(T h c P z).2‖ := ⟨_, rfl⟩
  have e1 : nq h (T h c P z) = ‖(T h c P z).1‖ ^ 2 + m * p ^ 2 := by unfold nq; rw [hp, hm]
  rw [← hm, ← hp] at b1
  rw [← hm] at b2
  -- the position is controlled by the two velocities
  have p0 : 0 ≤ p := by rw [hp]; exact norm_nonneg _
  have hx : h * ‖P z.1‖ ≤ p + ‖z.2‖ := by
    have e : h • P z.1 = -(T h c P z).2 + c • ((2 * m) • P z.2 - z.2) := by
      change _ = -(Tv h c P z) + _
      rw [Tv_apply, ← hm]; abel
    have a : ‖(2 * m) • P z.2 - z.2‖ ≤ ‖z.2‖ := by
      have e2 : (2 * m) • P z.2 - z.2 = m • ((2 : ℝ) • P z.2 - z.2) + (-(1 - m)) • z.2 := by module
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_of_nonneg m0.le, norm_neg, norm_of_nonneg (by linarith)]
      have := mul_le_mul_of_nonneg_left (damp_le D z.2) m0.le
      linarith
    calc h * ‖P z.1‖ = ‖h • P z.1‖ := by rw [norm_smul, norm_of_nonneg h0.le]
      _ ≤ ‖(T h c P z).2‖ + ‖c • ((2 * m) • P z.2 - z.2)‖ := by rw [e]; exact (norm_add_le _ _).trans (by rw [norm_neg])
      _ ≤ p + ‖z.2‖ := by
          rw [norm_smul, norm_of_nonneg c0, ← hp]
          have := mul_le_mul c1 a (norm_nonneg _) zero_le_one
          linarith
  obtain ⟨k, hk⟩ : ∃ k, k = (1 + ζ / 4) / h := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  have x1 : ‖z.1‖ ≤ k * (p + ‖z.2‖) := by
    refine (le_damp D hz z.1).trans ?_
    rw [hk, div_mul_eq_mul_div, le_div_iff₀ h0, mul_assoc, mul_comm ‖P z.1‖]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have x2 : ‖z.1‖ ^ 2 ≤ 2 * k ^ 2 * (p ^ 2 + ‖z.2‖ ^ 2) := by
    calc ‖z.1‖ ^ 2 ≤ (k * (p + ‖z.2‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) x1 2
      _ = k ^ 2 * (p + ‖z.2‖) ^ 2 := by ring
      _ ≤ k ^ 2 * (2 * (p ^ 2 + ‖z.2‖ ^ 2)) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p - ‖z.2‖)]) (sq_nonneg k)
      _ = _ := by ring
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ 2 + ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  rw [← hq] at x2
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have n1 : nq h z ≤ (2 * k ^ 2 + 1) * q := by
    unfold nq; rw [← hm]
    have : m * ‖z.2‖ ^ 2 ≤ q := by rw [hq]; nlinarith [sq_nonneg ‖z.2‖, sq_nonneg p]
    linarith
  have n2 : nq h (T h c P (T h c P z)) ≤ nq h z - s ^ 2 * m * q := by
    have e2 : nq h z = ‖z.1‖ ^ 2 + m * ‖z.2‖ ^ 2 := by unfold nq; rw [hm]
    have hc : c ^ 2 = 1 - s ^ 2 := by linarith
    rw [hc] at b1 b2
    rw [e2, hq]; nlinarith
  have n3 : s ^ 2 * m / (2 * k ^ 2 + 1) * nq h z ≤ s ^ 2 * m * q := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc (s ^ 2 * m)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold th
  rw [← hm, ← hk]; linarith

/-- The quadratic form in which every step contracts, `V(z) = |z|² + |T z|² / r` with `r² = th`. -/
noncomputable def V (h c s ζ : ℝ) (P : E →L[ℝ] E) (z : E × E) : ℝ := nq h z + (√(th h s ζ))⁻¹ * nq h (T h c P z)

/-- **Every step contracts `V`.** -/
theorem V_step (D : Damp Z P) {s ζ : ℝ} (h0 : 0 < h) (h2 : h < 2) (c0 : 0 ≤ c) (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) (z0 : 0 ≤ ζ)
    (hz : ∀ x, ‖Z x‖ ≤ ζ * ‖x‖) (z : E × E) : V h c s ζ P (T h c P z) ≤ √(th h s ζ) * V h c s ζ P z := by
  obtain ⟨t0, t1⟩ := th_facts h0 h2 s0 cs z0
  have H := two_steps D h0 h2 c0 s0 cs z0 hz z
  unfold V
  obtain ⟨r, hr⟩ : ∃ r, r = √(th h s ζ) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr t0
  have r2 : th h s ζ = r * r := by rw [hr]; exact (mul_self_sqrt t0.le).symm
  rw [← hr]
  rw [r2] at H
  have a := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr r0.le)
  have e : r⁻¹ * (r * r * nq h z) = r * nq h z := by field_simp
  have e2 : r * (nq h z + r⁻¹ * nq h (T h c P z)) = r * nq h z + nq h (T h c P z) := by field_simp
  rw [e] at a; rw [e2]; linarith

theorem V_bounds (D : Damp Z P) {s ζ : ℝ} (h0 : 0 < h) (h2 : h < 2) (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) (z : E × E) :
    nq h z ≤ V h c s ζ P z ∧ V h c s ζ P z ≤ (1 + (√(th h s ζ))⁻¹) * nq h z := by
  obtain ⟨-, -, m0⟩ := ta_facts h0 h2
  have r0 : 0 ≤ (√(th h s ζ))⁻¹ := inv_nonneg.mpr (sqrt_nonneg _)
  have a := T_le (h := h) (c := c) D z
  have b : nq h (T h c P z) ≤ nq h z := by
    refine a.trans ?_
    unfold nq
    have : c ^ 2 * ‖z.2‖ ^ 2 ≤ ‖z.2‖ ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg ‖z.2‖]
    have := mul_le_mul_of_nonneg_left this m0.le
    linarith
  unfold V
  exact ⟨le_add_of_nonneg_right (mul_nonneg r0 (nq_nonneg m0.le _)), by nlinarith [mul_le_mul_of_nonneg_left b r0]⟩

theorem V_add_le (h0 : 0 < h) (h2 : h < 2) {s ζ ε : ℝ} (e0 : 0 < ε) (a b : E × E) :
    V h c s ζ P (a + b) ≤ (1 + ε) * V h c s ζ P a + (1 + 1 / ε) * V h c s ζ P b := by
  obtain ⟨-, -, m0⟩ := ta_facts h0 h2
  have r0 : 0 ≤ (√(th h s ζ))⁻¹ := inv_nonneg.mpr (sqrt_nonneg _)
  unfold V
  have h1 := nq_add_le m0.le e0 a b
  have h2 := mul_le_mul_of_nonneg_left (nq_add_le m0.le e0 (T h c P a) (T h c P b)) r0
  rw [map_add]; nlinarith

end algebra

end RTS.SphereDirectionalLinear
