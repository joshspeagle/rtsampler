import RTS.Accuracy.Epochs.HeatShortLong

/-!
# The price of shuffled epochs, part 1: the excess of the variance (paper: `app:epochs`, online appendix: `prop:f-epoch-price`)

The target is a normal posterior with the precision matrix `H`, and `lam` is the precision in one of its principal directions. The errors of the
`N` data have the covariance `N H`. For small steps, independent batches raise the variance in this direction by the fraction `T lam / (2 γ)`,
where `T` is the duration of one pass through the data and `γ` the friction. Shuffled epochs keep the share `left (γ / √lam) (T √lam)` of it
(`EpoHeat.share_limit`), and the product is `excess γ T lam`. The file `CostShuffled` derives this number from the steps of the sampler.

* `excess_le`, `excess_ge`: the excess is at most `T³ lam² / (24 γ)` for every friction and every duration, and it is close to this number for
  short epochs (`excess_short`).
* `unitExcess_mono`: the excess grows with the duration of the epoch.
* `unitExcess_ge`: a lower bound for all durations, which is used for long epochs and large frictions.
-/

open Filter Topology MeasureTheory

namespace RTS.EpochCost

open EpoHeat Langevin

variable {γ T lam : ℝ}

/-- The relative excess of the variance in a direction with the precision one. -/
noncomputable def unitExcess (γ T : ℝ) : ℝ := T / (2 * γ) * left γ T

/-- **The relative excess of the variance** that shuffled epochs of the duration `T` cause at the friction `γ` in a direction with the precision
`lam`, in the limit of small steps: the excess `T lam / (2 γ)` of independent batches times the share that shuffled epochs keep. -/
noncomputable def excess (γ T lam : ℝ) : ℝ := T * lam / (2 * γ) * left (γ / √lam) (T * √lam)

/-- In units of the time `1 / √lam` the direction has the precision one. -/
theorem excess_eq (hγ : 0 < γ) (l0 : 0 < lam) : excess γ T lam = unitExcess (γ / √lam) (T * √lam) := by
  have s0 : 0 < √lam := Real.sqrt_pos.mpr l0
  have e : T * lam / (2 * γ) = T * √lam / (2 * (γ / √lam)) := by
    calc T * lam / (2 * γ) = T * (√lam * √lam) / (2 * γ) := by rw [Real.mul_self_sqrt l0.le]
      _ = _ := by field_simp
  rw [excess, unitExcess, e]

theorem excess_one (γ T : ℝ) : excess γ T 1 = unitExcess γ T := by simp [excess, unitExcess]

/-! ### Short epochs -/

theorem unitExcess_le (hγ : 0 < γ) (T0 : 0 < T) : unitExcess γ T ≤ T ^ 3 / (24 * γ) := by
  have h := mul_le_mul_of_nonneg_left (left_short hγ.le T0).2 (by positivity : 0 ≤ T / (2 * γ))
  refine h.trans (le_of_eq ?_)
  field_simp; ring

theorem unitExcess_short (hγ : 0 < γ) (T0 : 0 < T) : T ^ 3 / (24 * γ) * (1 - γ * T / 5 - T ^ 2 / 30) ≤ unitExcess γ T := by
  have h := mul_le_mul_of_nonneg_left (left_short hγ.le T0).1 (by positivity : 0 ≤ T / (2 * γ))
  refine le_trans (le_of_eq ?_) h
  field_simp; ring

/-- The leading term in the units of the direction. -/
theorem lead_eq (hγ : 0 < γ) (l0 : 0 < lam) : (T * √lam) ^ 3 / (24 * (γ / √lam)) = T ^ 3 * lam ^ 2 / (24 * γ) := by
  have s0 : 0 < √lam := Real.sqrt_pos.mpr l0
  calc (T * √lam) ^ 3 / (24 * (γ / √lam)) = T ^ 3 * (√lam * √lam) ^ 2 / (24 * γ) := by field_simp
    _ = _ := by rw [Real.mul_self_sqrt l0.le]

/-- **The excess is at most `T³ lam² / (24 γ)`**, for every friction, every duration of the epochs and every direction. -/
theorem excess_le (hγ : 0 < γ) (T0 : 0 < T) (l0 : 0 < lam) : excess γ T lam ≤ T ^ 3 * lam ^ 2 / (24 * γ) := by
  have s0 : 0 < √lam := Real.sqrt_pos.mpr l0
  rw [excess_eq hγ l0, ← lead_eq hγ l0]
  exact unitExcess_le (div_pos hγ s0) (mul_pos T0 s0)

/-- **The excess is close to `T³ lam² / (24 γ)` for short epochs.** -/
theorem excess_ge (hγ : 0 < γ) (T0 : 0 < T) (l0 : 0 < lam) :
    T ^ 3 * lam ^ 2 / (24 * γ) * (1 - γ * T / 5 - lam * T ^ 2 / 30) ≤ excess γ T lam := by
  have s0 : 0 < √lam := Real.sqrt_pos.mpr l0
  have h := unitExcess_short (div_pos hγ s0) (mul_pos T0 s0)
  rw [excess_eq hγ l0, ← lead_eq hγ l0]
  refine le_trans (le_of_eq ?_) h
  have e1 : γ / √lam * (T * √lam) = γ * T := by field_simp
  have e2 : (T * √lam) ^ 2 = lam * T ^ 2 := by rw [mul_pow, Real.sq_sqrt l0.le, mul_comm]
  rw [e1, e2]

/-- The ratio of the excess and `T³ lam² / (24 γ)` tends to one when the epochs get shorter at a fixed friction. -/
theorem excess_short (hγ : 0 < γ) (l0 : 0 < lam) :
    Tendsto (fun T => excess γ T lam / (T ^ 3 * lam ^ 2 / (24 * γ))) (𝓝[>] 0) (𝓝 1) := by
  have l : Tendsto (fun T : ℝ => 1 - γ * T / 5 - lam * T ^ 2 / 30) (𝓝[>] 0) (𝓝 1) := by
    have c : Continuous fun T : ℝ => 1 - γ * T / 5 - lam * T ^ 2 / 30 := by fun_prop
    have := c.tendsto 0
    simp only [mul_zero, zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have T0 : 0 < T := hT
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact excess_ge hγ T0 l0
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have T0 : 0 < T := hT
    exact (div_le_one (by positivity)).mpr (excess_le hγ T0 l0)

/-! ### All durations -/

/-- The excess is `(1/γ) ∫₀ᵀ (1 - t/T) (1 - C γ t) dt`, where `C γ` is the autocorrelation function of the position. -/
theorem unitExcess_eq (T0 : 0 < T) : unitExcess γ T = γ⁻¹ * ∫ t in (0 : ℝ)..T, (1 - t / T) * (1 - C γ t) := by
  have cC := continuous_C γ
  have i1 : IntervalIntegrable (fun t : ℝ => T⁻¹ * ((T - t) * (1 + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4))) volume 0 T :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ => T⁻¹ * ((T - t) * C γ t)) volume 0 T := (by fun_prop : Continuous _).intervalIntegrable _ _
  have e : ∀ t, (1 - t / T) * (1 - C γ t) = T⁻¹ * ((T - t) * (1 + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4)) - T⁻¹ * ((T - t) * C γ t) := fun t => by
    field_simp; ring
  simp only [e]
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, wedge_quartic, unitExcess,
    left]
  rcases eq_or_ne γ 0 with rfl | g
  · simp
  · field_simp; ring

/-- **The excess grows with the duration of the epochs.** -/
theorem unitExcess_mono (hγ : 0 < γ) (T0 : 0 < T) {T' : ℝ} (h : T ≤ T') : unitExcess γ T ≤ unitExcess γ T' := by
  have T1 : 0 < T' := T0.trans_le h
  have cC := continuous_C γ
  have c : ∀ R : ℝ, Continuous fun t : ℝ => (1 - t / R) * (1 - C γ t) := fun R => by fun_prop
  have p : ∀ t, 0 ≤ t → 0 ≤ 1 - C γ t := fun t ht => by linarith [(abs_le.mp (C_le hγ.le ht)).2]
  rw [unitExcess_eq T0, unitExcess_eq T1]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hγ.le)
  calc ∫ t in (0 : ℝ)..T, (1 - t / T) * (1 - C γ t) ≤ ∫ t in (0 : ℝ)..T, (1 - t / T') * (1 - C γ t) := by
        refine intervalIntegral.integral_mono_on T0.le ((c T).intervalIntegrable _ _) ((c T').intervalIntegrable _ _) fun t ht => ?_
        exact mul_le_mul_of_nonneg_right (by linarith [div_le_div_of_nonneg_left ht.1 T0 h]) (p t ht.1)
    _ ≤ (∫ t in (0 : ℝ)..T, (1 - t / T') * (1 - C γ t)) + ∫ t in T..T', (1 - t / T') * (1 - C γ t) := by
        refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg h fun t ht => ?_)
        exact mul_nonneg (by linarith [(div_le_one T1).mpr ht.2]) (p t (T0.le.trans ht.1))
    _ = _ := intervalIntegral.integral_add_adjacent_intervals ((c T').intervalIntegrable _ _) ((c T').intervalIntegrable _ _)

/-- A function is nonnegative on `[0, T]` if it is nonnegative at zero and its derivative is nonnegative on `[0, T]`. -/
theorem nonneg_upto {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (cf : Continuous f') (f0 : 0 ≤ f 0)
    (hb : ∀ t, 0 ≤ t → t ≤ T → 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) (tT : t ≤ T) : 0 ≤ f t := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s) (cf.intervalIntegrable 0 t)
  have p : 0 ≤ ∫ s in (0 : ℝ)..t, f' s := intervalIntegral.integral_nonneg ht fun s hs => hb s hs.1 (hs.2.trans tT)
  linarith

/-- `S γ t ≤ 1 / γ`, because `(exp (γ t) (1 / γ - S γ t))' = exp (γ t) (1 - C γ t)`. -/
theorem S_le_inv (hγ : 0 < γ) {t : ℝ} (ht : 0 ≤ t) : S γ t ≤ 1 / γ := by
  have cC := continuous_C γ
  have h := nonneg_upto (T := t) (f := fun t => Real.exp (γ * t) * (1 / γ - S γ t)) (f' := fun t => Real.exp (γ * t) * (1 - C γ t))
    (fun t => by
      have h1 := (((hasDerivAt_id t).const_mul γ).exp).mul ((hasDerivAt_S γ t).const_sub (1 / γ))
      refine h1.congr_deriv ?_
      simp only [id]; field_simp; ring) (by fun_prop) (by simp [S_zero, hγ.le]) (fun s hs _ =>
        mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (C_le hγ.le hs)).2])) ht le_rfl
  have := (mul_nonneg_iff_of_pos_left (Real.exp_pos (γ * t))).mp h
  linarith

/-- The autocorrelation function lies above the line `1 - t / γ`. -/
theorem C_ge_line (hγ : 0 < γ) {t : ℝ} (ht : 0 ≤ t) : 1 - t / γ ≤ C γ t := by
  have cS := continuous_S γ
  have h := nonneg_upto (T := t) (f := fun t => C γ t - (1 - t / γ)) (f' := fun t => 1 / γ - S γ t)
    (fun t => by
      have h1 := (hasDerivAt_C γ t).sub (((hasDerivAt_id t).div_const γ).const_sub 1)
      refine h1.congr_deriv ?_
      ring) (by fun_prop) (by simp [C_zero]) (fun s hs _ => sub_nonneg.mpr (S_le_inv hγ hs)) ht le_rfl
  linarith

/-- If the autocorrelation function is at least `r = c (1 + γ T)` on `[0, T]`, then `S γ t ≥ c t` and `C γ t ≤ 1 - c t² / 2` there. -/
theorem S_C_of_ge (hγ : 0 < γ) {c : ℝ} (c0 : 0 ≤ c) (hr : ∀ t, 0 ≤ t → t ≤ T → c * (1 + γ * T) ≤ C γ t) {t : ℝ} (ht : 0 ≤ t) (tT : t ≤ T) :
    c * t ≤ S γ t ∧ C γ t ≤ 1 - c / 2 * t ^ 2 := by
  have cC := continuous_C γ
  have cS := continuous_S γ
  -- `S γ t ≥ c t`
  have s1 : ∀ t, 0 ≤ t → t ≤ T → c * t ≤ S γ t := fun t ht tT => by
    have h := nonneg_upto (T := T) (f := fun t => Real.exp (γ * t) * (S γ t - c * t)) (f' := fun t => Real.exp (γ * t) * (C γ t - c * (1 + γ * t)))
      (fun t => by
        have h1 := (((hasDerivAt_id t).const_mul γ).exp).mul ((hasDerivAt_S γ t).sub ((hasDerivAt_id t).const_mul c))
        refine h1.congr_deriv ?_
        simp only [id, Pi.sub_apply]; ring) (by fun_prop) (by simp [S_zero]) (fun s hs sT => by
          refine mul_nonneg (Real.exp_pos _).le ?_
          have h1 : c * (1 + γ * s) ≤ c * (1 + γ * T) := mul_le_mul_of_nonneg_left (by nlinarith) c0
          linarith [hr s hs sT]) ht tT
    have := (mul_nonneg_iff_of_pos_left (Real.exp_pos (γ * t))).mp h
    linarith
  have h := nonneg_upto (T := T) (f := fun t => 1 - C γ t - c / 2 * t ^ 2) (f' := fun t => S γ t - c * t)
    (fun t => by
      have h1 := ((hasDerivAt_C γ t).const_sub 1).sub ((hasDerivAt_pow 2 t).const_mul (c / 2))
      refine h1.congr_deriv ?_
      norm_num; ring) (by fun_prop) (by simp [C_zero]) (fun s hs sT => sub_nonneg.mpr (s1 s hs sT)) ht tT
  exact ⟨s1 t ht tT, by linarith⟩

/-- **A lower bound for all durations.** If the autocorrelation function is at least `r` on `[0, T]`, then the excess is at least
`r T³ / (24 γ (1 + γ T))`. -/
theorem unitExcess_ge (hγ : 0 < γ) (T0 : 0 < T) {r : ℝ} (r0 : 0 ≤ r) (hr : ∀ t, 0 ≤ t → t ≤ T → r ≤ C γ t) :
    r * T ^ 3 / (24 * γ * (1 + γ * T)) ≤ unitExcess γ T := by
  have cC := continuous_C γ
  obtain ⟨c, hc⟩ : ∃ c, c = r / (1 + γ * T) := ⟨_, rfl⟩
  have q0 : 0 < 1 + γ * T := by positivity
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have cr : c * (1 + γ * T) = r := by rw [hc]; field_simp
  have s2 : ∀ t, 0 ≤ t → t ≤ T → c / 2 * t ^ 2 ≤ 1 - C γ t := fun t ht tT => by
    linarith [(S_C_of_ge hγ c0 (by rwa [cr]) ht tT).2]
  have i : ∫ t in (0 : ℝ)..T, (1 - t / T) * (c / 2 * t ^ 2) = c * T ^ 3 / 24 := by
    have d : ∀ t : ℝ, HasDerivAt (fun t => c / 2 * (t ^ 3 / 3 - t ^ 4 / (4 * T))) ((1 - t / T) * (c / 2 * t ^ 2)) t := fun t => by
      have h := (((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_pow 4 t).div_const (4 * T))).const_mul (c / 2)
      refine h.congr_deriv ?_
      norm_num; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    field_simp; ring
  have j : c * T ^ 3 / 24 ≤ ∫ t in (0 : ℝ)..T, (1 - t / T) * (1 - C γ t) := by
    rw [← i]
    refine intervalIntegral.integral_mono_on T0.le ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht => mul_le_mul_of_nonneg_left (s2 t ht.1 ht.2) ?_
    linarith [(div_le_one T0).mpr ht.2]
  rw [unitExcess_eq T0]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left j (inv_nonneg.mpr hγ.le))
  rw [hc]; field_simp

end RTS.EpochCost
