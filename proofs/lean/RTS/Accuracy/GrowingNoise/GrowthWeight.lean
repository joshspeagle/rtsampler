import RTS.Accuracy.GrowingNoise.RefreshBatchAverages

/-!
# The weight `(1 + h V) ^ (θ / h)` and the energy with a decreasing cross term (paper: `thm:minibatch`)

The weight lies between every power of `1 + V` and `exp (θ V)`, and it is log-concave in `V`, so that one bound on the
exponential moment of the change of `V` gives a bound for the weight.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.GrowWeight

open GrowDrift GrowAverage

/-- The weight. -/
noncomputable def wt (θ h V : ℝ) : ℝ := (1 + h * V) ^ (θ / h)

section weight
variable {θ h V V' : ℝ}

theorem wt_pos (h0 : 0 < h) (V0 : 0 ≤ V) : 0 < wt θ h V := rpow_pos_of_pos (by positivity) _

theorem one_le_wt (h0 : 0 < h) (θ0 : 0 ≤ θ) (V0 : 0 ≤ V) : 1 ≤ wt θ h V :=
  one_le_rpow (by nlinarith [mul_nonneg h0.le V0]) (by positivity)

theorem wt_mono (h0 : 0 < h) (θ0 : 0 ≤ θ) (V0 : 0 ≤ V) (hV : V ≤ V') : wt θ h V ≤ wt θ h V' :=
  rpow_le_rpow (by positivity) (by gcongr) (by positivity)

/-- Log-concavity: the weight after a step. -/
theorem wt_step (h0 : 0 < h) (θ0 : 0 ≤ θ) (V0 : 0 ≤ V) (V1 : 0 ≤ V') :
    wt θ h V' ≤ wt θ h V * exp (θ / (1 + h * V) * (V' - V)) := by
  have p : 0 < 1 + h * V := by positivity
  have a : 1 + h * V' ≤ (1 + h * V) * exp (h * (V' - V) / (1 + h * V)) := by
    calc 1 + h * V' = (1 + h * V) * (h * (V' - V) / (1 + h * V) + 1) := by field_simp; ring
      _ ≤ _ := by gcongr; exact add_one_le_exp _
  calc wt θ h V' ≤ ((1 + h * V) * exp (h * (V' - V) / (1 + h * V))) ^ (θ / h) :=
        rpow_le_rpow (by positivity) a (by positivity)
    _ = _ := by
        rw [mul_rpow p.le (exp_pos _).le, ← exp_mul, wt]
        congr 2; field_simp

theorem wt_le_exp (h0 : 0 < h) (θ0 : 0 ≤ θ) (V0 : 0 ≤ V) : wt θ h V ≤ exp (θ * V) := by
  have := wt_step (θ := θ) h0 θ0 le_rfl V0
  simpa [wt] using this

/-- The weight dominates every power, for small steps. -/
theorem pow_le_wt (h0 : 0 < h) (V0 : 0 ≤ V) {m : ℕ} (m0 : 0 < m) (hm : h * m ≤ θ) :
    (1 + θ / m * V) ^ m ≤ wt θ h V := by
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  have θ0 : 0 < θ := lt_of_lt_of_le (by positivity) hm
  have p : 1 ≤ θ / (h * m) := (one_le_div (by positivity)).mpr hm
  have b := one_add_mul_self_le_rpow_one_add (s := h * V) (by nlinarith [mul_nonneg h0.le V0]) p
  have e : θ / (h * m) * (h * V) = θ / m * V := by field_simp
  rw [e] at b
  calc (1 + θ / m * V) ^ m ≤ ((1 + h * V) ^ (θ / (h * m))) ^ m := by gcongr
    _ = _ := by
        rw [← rpow_natCast, ← rpow_mul (by positivity), wt]
        congr 1; field_simp

theorem half_log {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : exp (x / 2) ≤ 1 + x := by
  have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := x / 2) (by rw [abs_of_nonneg (by linarith)]; linarith))).2
  nlinarith

/-- The weight is of exponential size up to `V = 1 / h`. -/
theorem exp_le_wt (h0 : 0 < h) (θ0 : 0 ≤ θ) (V0 : 0 ≤ V) : exp (θ / 2 * min V (1 / h)) ≤ wt θ h V := by
  obtain ⟨u, hu⟩ : ∃ u, u = min V (1 / h) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have u1 : h * u ≤ 1 := by
    have : u ≤ 1 / h := by rw [hu]; exact min_le_right _ _
    calc h * u ≤ h * (1 / h) := by gcongr
      _ = 1 := by field_simp
  rw [← hu]
  calc exp (θ / 2 * u) = exp (h * u / 2) ^ (θ / h) := by rw [← exp_mul]; congr 1; field_simp
    _ ≤ (1 + h * u) ^ (θ / h) := rpow_le_rpow (exp_pos _).le (half_log (by positivity) u1) (by positivity)
    _ ≤ _ := wt_mono h0 θ0 u0 (by rw [hu]; exact min_le_left _ _)

theorem wt_meas (θ h : ℝ) : Measurable (wt θ h) := by unfold wt; fun_prop

end weight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coefficient of the cross term and the cross term. -/
noncomputable def ac (ε h : ℝ) (y : E) : ℝ := ε / (1 + h * ‖y‖ ^ 2)
noncomputable def cr (ε h : ℝ) (y : E) : E := ac ε h y • y

/-- The energy at the midpoint. -/
noncomputable def En (U : E → ℝ) (ε h : ℝ) (y v : E) : ℝ := 2 * U y + ‖v‖ ^ 2 + 2 * ⟪cr ε h y, v⟫

section cross
variable {ε h : ℝ}

theorem ac_nonneg (h0 : 0 ≤ h) (ε0 : 0 ≤ ε) (y : E) : 0 ≤ ac ε h y := by unfold ac; positivity

theorem ac_le (h0 : 0 ≤ h) (ε0 : 0 ≤ ε) (y : E) : ac ε h y ≤ ε :=
  div_le_self ε0 (by nlinarith [mul_nonneg h0 (sq_nonneg ‖y‖)])

theorem cr_sq (h0 : 0 ≤ h) (ε0 : 0 ≤ ε) (y : E) : ‖cr ε h y‖ ^ 2 ≤ ε * (ac ε h y * ‖y‖ ^ 2) := by
  have a := ac_nonneg h0 ε0 y
  rw [cr, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  calc ac ε h y ^ 2 * ‖y‖ ^ 2 = ac ε h y * (ac ε h y * ‖y‖ ^ 2) := by ring
    _ ≤ _ := by gcongr; exact ac_le h0 ε0 y

theorem cr_sq' (h0 : 0 ≤ h) (ε0 : 0 ≤ ε) (y : E) : ‖cr ε h y‖ ^ 2 ≤ ε ^ 2 * ‖y‖ ^ 2 := by
  refine (cr_sq h0 ε0 y).trans ?_
  calc _ ≤ ε * (ε * ‖y‖ ^ 2) := by gcongr; exact ac_le h0 ε0 y
    _ = _ := by ring

theorem cr_force (h0 : 0 ≤ h) (ε0 : 0 ≤ ε) {α ζ : ℝ} (z0 : 0 ≤ ζ) {y s : E} (hs : ⟪y, s⟫ ≤ -α * ‖y‖ ^ 2 + ζ) :
    ⟪cr ε h y, s⟫ ≤ -α * (ac ε h y * ‖y‖ ^ 2) + ε * ζ := by
  have a := ac_nonneg h0 ε0 y
  rw [cr, real_inner_smul_left]
  calc _ ≤ ac ε h y * (-α * ‖y‖ ^ 2 + ζ) := by gcongr
    _ = -α * (ac ε h y * ‖y‖ ^ 2) + ac ε h y * ζ := by ring
    _ ≤ _ := by gcongr; exact ac_le h0 ε0 y

theorem cr_lip (h0 : 0 ≤ h) (ε0 : 0 ≤ ε) (y y' : E) : ‖cr ε h y' - cr ε h y‖ ≤ 3 * ε * ‖y' - y‖ := by
  obtain ⟨p, hp⟩ : ∃ p, p = 1 + h * ‖y‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = 1 + h * ‖y'‖ ^ 2 := ⟨_, rfl⟩
  have p1 : 1 ≤ p := by rw [hp]; nlinarith [mul_nonneg h0 (sq_nonneg ‖y‖)]
  have p1' : 1 ≤ p' := by rw [hp']; nlinarith [mul_nonneg h0 (sq_nonneg ‖y'‖)]
  have e : cr ε h y' - cr ε h y = (ε / p') • (y' - y) + (ε * (h * (‖y‖ ^ 2 - ‖y'‖ ^ 2)) / (p * p')) • y := by
    have q : ε * (h * (‖y‖ ^ 2 - ‖y'‖ ^ 2)) / (p * p') = ε / p' - ε / p := by
      have : h * (‖y‖ ^ 2 - ‖y'‖ ^ 2) = p - p' := by rw [hp, hp']; ring
      rw [this]; field_simp
    rw [q, cr, cr, ac, ac, ← hp, ← hp']; module
  rw [e]
  have a1 : ‖(ε / p') • (y' - y)‖ ≤ ε * ‖y' - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr; exact div_le_self ε0 p1'
  have a2 : ‖(ε * (h * (‖y‖ ^ 2 - ‖y'‖ ^ 2)) / (p * p')) • y‖ ≤ 2 * ε * ‖y' - y‖ := by
    have d : |‖y‖ ^ 2 - ‖y'‖ ^ 2| ≤ (‖y‖ + ‖y'‖) * ‖y' - y‖ := by
      have : ‖y‖ ^ 2 - ‖y'‖ ^ 2 = (‖y‖ + ‖y'‖) * (‖y‖ - ‖y'‖) := by ring
      rw [this, abs_mul, abs_of_nonneg (by positivity)]
      gcongr; rw [norm_sub_rev]; exact abs_norm_sub_norm_le _ _
    have k : h * (‖y‖ + ‖y'‖) * ‖y‖ ≤ 2 * (p * p') := by
      have u1 : h * ‖y‖ ^ 2 ≤ p := by rw [hp]; linarith
      have u2 : h * ‖y'‖ ^ 2 ≤ p' := by rw [hp']; linarith
      have u3 : p ≤ p * p' := by nlinarith
      have u4 : p' ≤ p * p' := by nlinarith
      nlinarith [mul_nonneg h0 (sq_nonneg (‖y‖ - ‖y'‖))]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg ε0, abs_of_nonneg h0,
      abs_of_pos (by positivity : 0 < p * p'), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc _ ≤ ε * (h * ((‖y‖ + ‖y'‖) * ‖y' - y‖)) * ‖y‖ := by gcongr
      _ = ε * ‖y' - y‖ * (h * (‖y‖ + ‖y'‖) * ‖y‖) := by ring
      _ ≤ ε * ‖y' - y‖ * (2 * (p * p')) := by gcongr
      _ = _ := by ring
  calc _ ≤ ε * ‖y' - y‖ + 2 * ε * ‖y' - y‖ := (norm_add_le _ _).trans (add_le_add a1 a2)
    _ = _ := by ring

variable {U : E → ℝ}

theorem En_lo (h0 : 0 ≤ h) (ε0 : 0 ≤ ε) {cU : ℝ} (hε : 2 * ε ^ 2 ≤ cU) (lo : ∀ y, cU * ‖y‖ ^ 2 ≤ U y) (y v : E) :
    cU * ‖y‖ ^ 2 + 1 / 2 * ‖v‖ ^ 2 ≤ En U ε h y v := by
  have a := abs_real_inner_le_norm (cr ε h y) v
  have b := neg_abs_le ⟪cr ε h y, v⟫
  have c := cr_sq' h0 ε0 y
  have d := lo y
  have e := mul_le_mul_of_nonneg_right hε (sq_nonneg ‖y‖)
  unfold En
  nlinarith [sq_nonneg (2 * ‖cr ε h y‖ - ‖v‖)]

theorem En_up (h0 : 0 ≤ h) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) {CU : ℝ} (up : ∀ y, U y ≤ CU * (1 + ‖y‖ ^ 2)) (CU0 : 0 ≤ CU)
    (y v : E) : En U ε h y v ≤ (2 * CU + 2) * (1 + ‖y‖ ^ 2 + ‖v‖ ^ 2) := by
  have a := real_inner_le_norm (cr ε h y) v
  have c := cr_sq' h0 ε0 y
  have d := up y
  have e : ε ^ 2 * ‖y‖ ^ 2 ≤ 1 * ‖y‖ ^ 2 := by gcongr; exact pow_le_one₀ ε0 ε1
  have f := mul_nonneg CU0 (sq_nonneg ‖v‖)
  have g := sq_nonneg ‖y‖
  unfold En
  nlinarith [sq_nonneg (‖cr ε h y‖ - ‖v‖)]

theorem En_cont (hU : Continuous U) (h0 : 0 ≤ h) : Continuous fun z : E × E => En U ε h z.1 z.2 := by
  have : ∀ z : E × E, 1 + h * ‖z.1‖ ^ 2 ≠ 0 := fun z => by positivity
  unfold En cr ac
  fun_prop (disch := assumption)

end cross

end RTS.GrowWeight
