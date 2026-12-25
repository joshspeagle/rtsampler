import RTS.Accuracy.Epochs.HeatLimit

/-!
# Heat of shuffled epochs, part 10: short and long epochs (paper: `prop:epoch-heat`)

`left γ τ = 1 - (2/τ²) ∫₀^τ (τ - t) C γ t dt` is the share of the heat that shuffled epochs of the time `τ` leave in the limit of small steps.
`left_short`: it is at most `τ²/12` at every friction, and at least `τ²/12 - γ τ³/60 - τ⁴/360`. The proof integrates the equation of `C` four times,
with one inequality at each step (`S_le_self`, `C_ge`, `S_ge`, `C_le_quartic`). `left_long`: `τ (1 - left γ τ) → 2γ` for `τ → ∞`, so the share is
close to `1 - 2γ/τ` for long epochs, and it tends to one (`left_one`).
-/

open Filter Topology MeasureTheory

namespace RTS.EpoHeat

open Langevin

variable {γ : ℝ}

/-- A function that starts at zero is nonnegative if its derivative is. -/
theorem prim_nonneg {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (cf : Continuous f') (f0 : f 0 = 0) (hb : ∀ t, 0 ≤ t → 0 ≤ f' t)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have e : f t = ∫ s in (0 : ℝ)..t, f' s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s) (cf.intervalIntegrable _ _), f0, sub_zero]
  rw [e]
  exact intervalIntegral.integral_nonneg ht fun s hs => hb s hs.1

/-- `S γ t ≤ t`, because `(exp (γ t) (t - S γ t))' = exp (γ t) (γ t + 1 - C γ t)`. -/
theorem S_le_self (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 ≤ t) : S γ t ≤ t := by
  have cC := continuous_C γ
  have h := prim_nonneg (f := fun t => Real.exp (γ * t) * (t - S γ t)) (f' := fun t => Real.exp (γ * t) * (γ * t + (1 - C γ t)))
    (fun t => by
      have h1 := (((hasDerivAt_id t).const_mul γ).exp).mul ((hasDerivAt_id t).sub (hasDerivAt_S γ t))
      refine h1.congr_deriv ?_
      simp only [id, Pi.sub_apply]; ring) (by fun_prop) (by simp [S_zero]) (fun t ht => by
        have h1 := (abs_le.mp (C_le hγ ht)).2
        have h2 := mul_nonneg hγ ht
        exact mul_nonneg (Real.exp_pos _).le (by linarith)) ht
  have := (mul_nonneg_iff_of_pos_left (Real.exp_pos (γ * t))).mp h
  linarith

/-- The autocorrelation function lies above the parabola `1 - t²/2` at every friction. -/
theorem C_ge (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ C γ t := by
  have cS := continuous_S γ
  have h := prim_nonneg (f := fun t => C γ t - 1 + t ^ 2 / 2) (f' := fun t => t - S γ t)
    (fun t => by
      have h1 := ((hasDerivAt_C γ t).sub_const 1).add ((hasDerivAt_pow 2 t).div_const 2)
      refine h1.congr_deriv ?_
      norm_num; ring) (by fun_prop) (by simp [C_zero]) (fun t ht => sub_nonneg.mpr (S_le_self hγ ht)) ht
  linarith

theorem S_ge (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 ≤ t) : t - γ * t ^ 2 / 2 - t ^ 3 / 6 ≤ S γ t := by
  have cC := continuous_C γ
  have cS := continuous_S γ
  have h := prim_nonneg (f := fun t => S γ t - (t - γ * t ^ 2 / 2 - t ^ 3 / 6)) (f' := fun t => C γ t - γ * S γ t - (1 - γ * t - t ^ 2 / 2))
    (fun t => by
      have h1 := (hasDerivAt_S γ t).sub (((hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).const_mul γ).div_const 2)).sub
        ((hasDerivAt_pow 3 t).div_const 6))
      refine h1.congr_deriv ?_
      norm_num; ring) (by fun_prop) (by simp [S_zero]) (fun t ht => by
        have h1 := C_ge hγ ht
        have h2 := mul_le_mul_of_nonneg_left (S_le_self hγ ht) hγ
        linarith) ht
  linarith

/-- The autocorrelation function lies below `1 - t²/2 + γ t³/6 + t⁴/24`. -/
theorem C_le_quartic (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 ≤ t) : C γ t ≤ 1 - t ^ 2 / 2 + γ * t ^ 3 / 6 + t ^ 4 / 24 := by
  have cS := continuous_S γ
  have h := prim_nonneg (f := fun t => 1 - t ^ 2 / 2 + γ * t ^ 3 / 6 + t ^ 4 / 24 - C γ t) (f' := fun t => S γ t - (t - γ * t ^ 2 / 2 - t ^ 3 / 6))
    (fun t => by
      have h1 := ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add (((hasDerivAt_pow 3 t).const_mul γ).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_C γ t)
      refine h1.congr_deriv ?_
      norm_num; ring) (by fun_prop) (by simp [C_zero]) (fun t ht => sub_nonneg.mpr (S_ge hγ ht)) ht
  linarith

/-- The integral of `τ - t` times a polynomial. -/
theorem wedge_quartic (τ a b c : ℝ) : ∫ t in (0 : ℝ)..τ, (τ - t) * (1 + a * t ^ 2 + b * t ^ 3 + c * t ^ 4) =
    τ ^ 2 / 2 + a * τ ^ 4 / 12 + b * τ ^ 5 / 20 + c * τ ^ 6 / 30 := by
  have d : ∀ t : ℝ, HasDerivAt (fun t => τ * t - t ^ 2 / 2 + a * (τ * t ^ 3 / 3 - t ^ 4 / 4) + b * (τ * t ^ 4 / 4 - t ^ 5 / 5) +
      c * (τ * t ^ 5 / 5 - t ^ 6 / 6)) ((τ - t) * (1 + a * t ^ 2 + b * t ^ 3 + c * t ^ 4)) t := fun t => by
    have p : ∀ n : ℕ, HasDerivAt (fun t : ℝ => t ^ n) (n * t ^ (n - 1)) t := fun n => hasDerivAt_pow n t
    have h := (((((hasDerivAt_id t).const_mul τ).sub ((p 2).div_const 2)).add
      (((((p 3).const_mul τ).div_const 3).sub ((p 4).div_const 4)).const_mul a)).add
      (((((p 4).const_mul τ).div_const 4).sub ((p 5).div_const 5)).const_mul b)).add
      (((((p 5).const_mul τ).div_const 5).sub ((p 6).div_const 6)).const_mul c)
    refine h.congr_deriv ?_
    norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  ring

/-- **Short epochs**: the share of the heat that is left is at most `τ²/12` at every friction, and it is at least `τ²/12 - γ τ³/60 - τ⁴/360`. -/
theorem left_short (hγ : 0 ≤ γ) {τ : ℝ} (τ0 : 0 < τ) :
    τ ^ 2 / 12 - γ * τ ^ 3 / 60 - τ ^ 4 / 360 ≤ left γ τ ∧ left γ τ ≤ τ ^ 2 / 12 := by
  have cC := continuous_C γ
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ t in (0 : ℝ)..τ, (τ - t) * C γ t := ⟨_, rfl⟩
  have lo : τ ^ 2 / 2 + -1 / 2 * τ ^ 4 / 12 + 0 * τ ^ 5 / 20 + 0 * τ ^ 6 / 30 ≤ J := by
    rw [← wedge_quartic, hJ]
    refine intervalIntegral.integral_mono_on τ0.le ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht => mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
    have := C_ge hγ ht.1
    linarith
  have hi : J ≤ τ ^ 2 / 2 + -1 / 2 * τ ^ 4 / 12 + γ / 6 * τ ^ 5 / 20 + 1 / 24 * τ ^ 6 / 30 := by
    rw [← wedge_quartic, hJ]
    refine intervalIntegral.integral_mono_on τ0.le ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht => mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
    have := C_le_quartic hγ ht.1
    linarith
  have e : left γ τ = 1 - 2 / τ ^ 2 * J := by rw [left, hJ]
  have s : 0 ≤ 2 / τ ^ 2 := by positivity
  constructor
  · have h := mul_le_mul_of_nonneg_left hi s
    have q : 2 / τ ^ 2 * (τ ^ 2 / 2 + -1 / 2 * τ ^ 4 / 12 + γ / 6 * τ ^ 5 / 20 + 1 / 24 * τ ^ 6 / 30) =
        1 - τ ^ 2 / 12 + γ * τ ^ 3 / 60 + τ ^ 4 / 360 := by field_simp; ring
    rw [e]; linarith
  · have h := mul_le_mul_of_nonneg_left lo s
    have q : 2 / τ ^ 2 * (τ ^ 2 / 2 + -1 / 2 * τ ^ 4 / 12 + 0 * τ ^ 5 / 20 + 0 * τ ^ 6 / 30) = 1 - τ ^ 2 / 12 := by field_simp; ring
    rw [e]; linarith

/-- **Long epochs**: `τ (1 - left γ τ) → 2γ`, so the part `2γ/τ` of the heat is missing when an epoch takes a long time `τ`. -/
theorem left_long (hγ : 0 < γ) : Tendsto (fun τ => τ * (1 - left γ τ)) atTop (𝓝 (2 * γ)) := by
  obtain ⟨ε, ε0, K, K0, hK⟩ := flow_decay hγ
  have cC := continuous_C γ
  have c2 : Continuous fun t => t * C γ t := by fun_prop
  -- the second part of the integral is bounded
  have b : ∀ τ, 0 ≤ τ → |∫ t in (0 : ℝ)..τ, t * C γ t| ≤ K * (4 / ε ^ 2) := fun τ hτ => by
    have bd : ∀ t, 0 ≤ t → |t * C γ t| ≤ K * (2 / ε) * Real.exp (-(ε / 2) * t) := fun t ht => by
      have h1 : |C γ t| ≤ K * Real.exp (-(ε * t)) := hK t ht 0 0
      have h2 : t ≤ 2 / ε * Real.exp (ε / 2 * t) := by
        have := Real.add_one_le_exp (ε / 2 * t)
        rw [div_mul_eq_mul_div, le_div_iff₀ ε0]; linarith
      have h3 : Real.exp (-(ε * t)) = Real.exp (-(ε / 2) * t) * Real.exp (-(ε / 2) * t) := by rw [← Real.exp_add]; ring_nf
      have h4 : Real.exp (ε / 2 * t) * Real.exp (-(ε / 2) * t) = 1 := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
      rw [abs_mul, abs_of_nonneg ht]
      calc t * |C γ t| ≤ (2 / ε * Real.exp (ε / 2 * t)) * (K * Real.exp (-(ε * t))) := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
        _ = K * (2 / ε) * Real.exp (-(ε / 2) * t) * (Real.exp (ε / 2 * t) * Real.exp (-(ε / 2) * t)) := by rw [h3]; ring
        _ = _ := by rw [h4, mul_one]
    have cE : Continuous fun t : ℝ => K * (2 / ε) * Real.exp (-(ε / 2) * t) := by fun_prop
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hτ (.of_forall fun t ht => bd t ht.1.le) (cE.intervalIntegrable _ _)).trans ?_
    have dv : ∀ t, HasDerivAt (fun t => -(K * (4 / ε ^ 2)) * Real.exp (-(ε / 2) * t)) (K * (2 / ε) * Real.exp (-(ε / 2) * t)) t := fun t => by
      have h1 := (((hasDerivAt_id t).const_mul (-(ε / 2))).exp).const_mul (-(K * (4 / ε ^ 2)))
      refine h1.congr_deriv ?_
      simp only [id]; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dv t) (cE.intervalIntegrable _ _)]
    have := Real.exp_pos (-(ε / 2) * τ)
    have k : 0 ≤ K * (4 / ε ^ 2) := by positivity
    simp only [mul_zero, Real.exp_zero, mul_one]
    nlinarith [mul_nonneg k this.le]
  have l1 := integral_C hγ
  have l2 : Tendsto (fun τ => 2 / τ * ∫ t in (0 : ℝ)..τ, t * C γ t) atTop (𝓝 0) := by
    have l : Tendsto (fun τ : ℝ => 2 / τ * (K * (4 / ε ^ 2))) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_id (α := ℝ) (x := atTop))
      simpa using this.mul_const (K * (4 / ε ^ 2))
    refine squeeze_zero_norm' ?_ l
    filter_upwards [eventually_gt_atTop 0] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (b τ hτ.le) (by positivity)
  have l3 := l1.sub l2
  rw [sub_zero] at l3
  refine l3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  have e : ∫ t in (0 : ℝ)..τ, (τ - t) * C γ t = τ * (∫ t in (0 : ℝ)..τ, C γ t) - ∫ t in (0 : ℝ)..τ, t * C γ t := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub ((cC.intervalIntegrable _ _).const_mul _) (c2.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  rw [left, e]; field_simp; ring

/-- For long epochs all the heat is left. -/
theorem left_one (hγ : 0 < γ) : Tendsto (left γ) atTop (𝓝 1) := by
  have l := (left_long hγ).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [mul_zero] at l
  have := l.const_sub 1
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  field_simp; ring

end RTS.EpoHeat
