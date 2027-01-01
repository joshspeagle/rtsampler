import RTS.Accuracy.Epochs.CostExcess

/-!
# The price of shuffled epochs: a lower bound of the excess for every design (paper: `prop:f-epoch-price`)

`unitExcess γ T` is the relative excess of the variance that shuffled epochs of the duration `T` cause at the friction `γ` in a direction with the
precision one. For short epochs it is close to `T³ / (24 γ)`, and it is never larger. `excess_low` is a lower bound of the same form for all
frictions and durations: the excess in a direction with the precision `lam` is at least `T³ lam² / (24 γ)` divided by `1 + γ T/4 + lam T²/12`.

The proof uses `Φ(T) = ∫₀ᵀ (T - t) (1 - C γ t) dt = γ T unitExcess γ T`. It solves `Φ'' + γ Φ' + Φ = T²/2`. The difference
`D = (24 + 6 γ T + 2 T²) Φ - T⁴` solves the same equation with a right side `R` that starts at zero and increases, and this makes `D` nonnegative
(`below_nonneg`).
-/

namespace RTS.EpoExcessBelow

open EpoHeat Langevin EpochCost

variable {γ T lam : ℝ}

/-- `Φ(t) = ∫₀ᵗ (t - s) (1 - C γ s) ds` in closed form (`excess_wedge`). -/
noncomputable def wedge (γ t : ℝ) : ℝ := t ^ 2 / 2 - γ * t + γ * S γ t - (1 - γ ^ 2) * (1 - C γ t)

/-- `Φ'(t) = ∫₀ᵗ (1 - C γ s) ds` in closed form. -/
noncomputable def slope (γ t : ℝ) : ℝ := t - S γ t - γ * (1 - C γ t)

/-- `R`, the right side of the equation of the difference `D`. -/
noncomputable def rhs (γ t : ℝ) : ℝ :=
  -(γ * t ^ 3) + (12 * γ + 8 * t) * slope γ t + (4 + 6 * γ ^ 2 + 4 * γ * t) * wedge γ t

theorem wedge_deriv (γ t : ℝ) : HasDerivAt (wedge γ) (slope γ t) t := by
  have h := ((((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_id t).const_mul γ)).add ((hasDerivAt_S γ t).const_mul γ)).sub
    (((hasDerivAt_C γ t).const_sub 1).const_mul (1 - γ ^ 2))
  refine h.congr_deriv ?_
  rw [slope]; norm_num; ring

theorem slope_deriv (γ t : ℝ) : HasDerivAt (slope γ) (1 - C γ t) t := by
  have h := ((hasDerivAt_id t).sub (hasDerivAt_S γ t)).sub (((hasDerivAt_C γ t).const_sub 1).const_mul γ)
  refine h.congr_deriv ?_
  ring

theorem wedge_zero (γ : ℝ) : wedge γ 0 = 0 ∧ slope γ 0 = 0 := by simp [wedge, slope, C_zero, S_zero]

/-- The equation `Φ'' + γ Φ' + Φ = t² / 2`. -/
theorem wedge_ode (γ t : ℝ) : 1 - C γ t + γ * slope γ t + wedge γ t = t ^ 2 / 2 := by rw [slope, wedge]; ring

theorem continuous_slope (γ : ℝ) : Continuous (slope γ) := continuous_iff_continuousAt.mpr fun t => (slope_deriv γ t).continuousAt

theorem continuous_wedge (γ : ℝ) : Continuous (wedge γ) := continuous_iff_continuousAt.mpr fun t => (wedge_deriv γ t).continuousAt

theorem excess_wedge (hγ : 0 < γ) (T0 : 0 < T) : wedge γ T = γ * T * unitExcess γ T := by
  have cC := continuous_C γ
  have d : ∀ t : ℝ, HasDerivAt (fun t => (T - t) * (S γ t + γ * (1 - C γ t)) + (1 - C γ t) + γ * t - γ * (S γ t + γ * (1 - C γ t)))
      ((T - t) * C γ t) t := fun t => by
    have c := (hasDerivAt_C γ t).const_sub 1
    have i := (hasDerivAt_S γ t).add (c.const_mul γ)
    refine (((((hasDerivAt_id t).const_sub T).mul i).add c).add ((hasDerivAt_id t).const_mul γ) |>.sub (i.const_mul γ)).congr_deriv ?_
    simp only [id, Pi.add_apply]; ring
  rw [unitExcess, left, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((by fun_prop : Continuous fun t => (T - t) * C γ t).intervalIntegrable _ _), wedge]
  simp only [C_zero, S_zero]
  field_simp; ring

theorem signs (hγ : 0 < γ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - C γ t ∧ 0 ≤ slope γ t ∧ 0 ≤ wedge γ t ∧ wedge γ t ≤ t * slope γ t := by
  have cC := continuous_C γ
  have a : ∀ t, 0 ≤ t → 0 ≤ 1 - C γ t := fun t ht => by linarith [(abs_le.mp (C_le hγ.le ht)).2]
  have b : ∀ t, 0 ≤ t → 0 ≤ slope γ t := fun t ht =>
    nonneg_upto (T := t) (slope_deriv γ) (by fun_prop) (wedge_zero γ).2.ge (fun s hs _ => a s hs) ht le_rfl
  refine ⟨a t ht, b t ht, nonneg_upto (T := t) (wedge_deriv γ) (continuous_slope γ) (wedge_zero γ).1.ge (fun s hs _ => b s hs) ht le_rfl, ?_⟩
  have h := nonneg_upto (T := t) (f := fun t => t * slope γ t - wedge γ t) (f' := fun t => t * (1 - C γ t))
    (fun t => (((hasDerivAt_id t).mul (slope_deriv γ t)).sub (wedge_deriv γ t)).congr_deriv (by simp only [id]; ring)) (by fun_prop)
    (by simp [wedge_zero]) (fun s hs _ => mul_nonneg hs (a s hs)) ht le_rfl
  linarith

/-- **`D(T) ≥ 0`.** The proof differentiates `S γ (T - t) D'(t) + C γ (T - t) D(t) + (1 - C γ (T - t)) R(t)`, which is zero at `t = 0` and `D(T)`
at `t = T`. The derivative is `(1 - C γ (T - t)) R'(t)`. -/
theorem below_nonneg (hγ : 0 < γ) (T0 : 0 ≤ T) : T ^ 4 ≤ (24 + 6 * γ * T + 2 * T ^ 2) * wedge γ T := by
  have cC := continuous_C γ
  have cs := continuous_slope γ
  have cw := continuous_wedge γ
  -- the difference `D`, its derivative `E`, and the derivative of `R`
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun t => (24 + 6 * γ * t + 2 * t ^ 2) * wedge γ t - t ^ 4 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun t => (6 * γ + 4 * t) * wedge γ t + (24 + 6 * γ * t + 2 * t ^ 2) * slope γ t - 4 * t ^ 3 := ⟨_, rfl⟩
  have p : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 24 + 6 * γ * t + 2 * t ^ 2) (6 * γ + 4 * t) t := fun t =>
    ((((hasDerivAt_id t).const_mul (6 * γ)).const_add 24).add ((hasDerivAt_pow 2 t).const_mul 2)).congr_deriv (by norm_num; ring)
  have dD : ∀ t, HasDerivAt D (E t) t := fun t => by
    rw [hD, hE]
    exact (((p t).mul (wedge_deriv γ t)).sub (hasDerivAt_pow 4 t)).congr_deriv (by norm_num)
  have dE : ∀ t, HasDerivAt E (rhs γ t - γ * E t - D t) t := fun t => by
    have q : HasDerivAt (fun t : ℝ => 6 * γ + 4 * t) 4 t := (((hasDerivAt_id t).const_mul 4).const_add (6 * γ)).congr_deriv (by ring)
    have o := wedge_ode γ t
    rw [hD, hE]
    refine (((q.mul (wedge_deriv γ t)).add ((p t).mul (slope_deriv γ t))).sub ((hasDerivAt_pow 3 t).const_mul 4)).congr_deriv ?_
    rw [rhs]; norm_num
    linear_combination (24 + 6 * γ * t + 2 * t ^ 2) * o
  have dR : ∀ t, HasDerivAt (rhs γ) (6 * γ * (1 - C γ t) + 8 * t * (1 - C γ t) + (12 + 4 * γ * t) * slope γ t - 2 * γ * wedge γ t) t := fun t => by
    have q1 : HasDerivAt (fun t : ℝ => 12 * γ + 8 * t) 8 t := (((hasDerivAt_id t).const_mul 8).const_add (12 * γ)).congr_deriv (by ring)
    have q2 : HasDerivAt (fun t : ℝ => 4 + 6 * γ ^ 2 + 4 * γ * t) (4 * γ) t :=
      (((hasDerivAt_id t).const_mul (4 * γ)).const_add (4 + 6 * γ ^ 2)).congr_deriv (by ring)
    have o := wedge_ode γ t
    refine (((((hasDerivAt_pow 3 t).const_mul γ).neg).add (q1.mul (slope_deriv γ t))).add (q2.mul (wedge_deriv γ t))).congr_deriv ?_
    norm_num
    linear_combination 6 * γ * o
  have cE : Continuous E := continuous_iff_continuousAt.mpr fun t => (dE t).continuousAt
  have r : ∀ t : ℝ, HasDerivAt (fun t => T - t) (-1) t := fun t => (hasDerivAt_id t).const_sub T
  have dF : ∀ t, HasDerivAt (fun t => S γ (T - t) * E t + C γ (T - t) * D t + (1 - C γ (T - t)) * rhs γ t)
      ((1 - C γ (T - t)) * (6 * γ * (1 - C γ t) + 8 * t * (1 - C γ t) + (12 + 4 * γ * t) * slope γ t - 2 * γ * wedge γ t)) t := fun t => by
    have s1 := (hasDerivAt_S γ (T - t)).comp t (r t)
    have c1 := (hasDerivAt_C γ (T - t)).comp t (r t)
    refine (((s1.mul (dE t)).add (c1.mul (dD t))).add ((c1.const_sub 1).mul (dR t))).congr_deriv ?_
    simp only [Function.comp_apply]; ring
  have h := nonneg_upto (T := T) dF (by fun_prop) (by simp [hD, hE, rhs, wedge_zero]) (fun t ht tT => by
    obtain ⟨a, b, c, d⟩ := signs hγ ht
    refine mul_nonneg (signs hγ (sub_nonneg.mpr tT)).1 ?_
    have e1 : 0 ≤ (6 * γ + 8 * t) * (1 - C γ t) := mul_nonneg (by positivity) a
    have e2 : 0 ≤ γ * (t * slope γ t - wedge γ t) := mul_nonneg hγ.le (sub_nonneg.mpr d)
    have e3 : 0 ≤ γ * (t * slope γ t) := by positivity
    linarith) T0 le_rfl
  simp only [sub_self, S_zero, C_zero, zero_mul, zero_add, one_mul, add_zero, hD] at h
  linarith

/-- **A lower bound of the excess for every friction and every duration**, in a direction with the precision one:
`T³ / (24 γ) ≤ (1 + γ T / 4 + T² / 12) unitExcess γ T`. -/
theorem unitExcess_low (hγ : 0 < γ) (T0 : 0 < T) : T ^ 3 / (24 * γ) ≤ (1 + γ * T / 4 + T ^ 2 / 12) * unitExcess γ T := by
  have h := below_nonneg hγ T0.le
  rw [excess_wedge hγ T0] at h
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ T0
  linarith [show T * ((1 + γ * T / 4 + T ^ 2 / 12) * unitExcess γ T * (24 * γ)) =
    (24 + 6 * γ * T + 2 * T ^ 2) * (γ * T * unitExcess γ T) by ring]

/-- **The excess of the variance is at least `T³ lam² / (24 γ)`, its value for short epochs, divided by `1 + γ T / 4 + lam T² / 12`**, for every
friction `γ`, every duration `T` and every precision `lam`. By `EpochCost.excess_le` it is at most `T³ lam² / (24 γ)`. -/
theorem excess_low (hγ : 0 < γ) (T0 : 0 < T) (l0 : 0 < lam) :
    T ^ 3 * lam ^ 2 / (24 * γ) / (1 + γ * T / 4 + lam * T ^ 2 / 12) ≤ excess γ T lam := by
  have s0 : 0 < √lam := Real.sqrt_pos.mpr l0
  have h := unitExcess_low (div_pos hγ s0) (mul_pos T0 s0)
  have e1 : γ / √lam * (T * √lam) = γ * T := by field_simp
  have e2 : (T * √lam) ^ 2 = lam * T ^ 2 := by rw [mul_pow, Real.sq_sqrt l0.le, mul_comm]
  rw [e1, e2, lead_eq hγ l0, ← excess_eq hγ l0] at h
  rwa [div_le_iff₀ (by positivity), mul_comm (excess γ T lam)]

end RTS.EpoExcessBelow
