import RTS.Accuracy.Epochs.CostSymmetric

/-!
# The price of symmetric epochs, part 9: long epochs, a window at the turning point (online appendix: `prop:f-symmetric`)

If the duration `T` of an epoch is a multiple of the half period of the oscillation, then the two halves of a symmetric epoch cancel up to a term
with the factor `γ`, for epochs of any length. This file and `CostLongSmallFriction.lean` show that they never cancel better. Here we prove the lower
bound `c γ² T` with `c > 0` for all frictions `γ ≤ Γ` and all durations `T ≥ 1/2` (`small_window`).

Only the first double epoch is used. Its response at the time `r` before the turning point is `S r + S (2 T - r)`. The proof integrates this response
over a short interval against a test function that is orthogonal to all functions `K + S (2 T - r)`.
-/

open Filter Topology Set MeasureTheory

namespace RTS.EpochCost

open EpoHeat Langevin

variable {γ T : ℝ}

/-! ### The response of the first double epoch -/

/-- The spread is the length of the interval times the integral of the squared distance from the mean `K`. -/
theorem first_center (γ : ℝ) (T0 : 0 < T) : ∃ K, spread 0 T (pairAt (S γ) T) = T * ∫ r in (0 : ℝ)..T, (S γ r + S γ (2 * T - r) - K) ^ 2 := by
  have cS := continuous_S γ
  have cg := pairAt_continuous cS T
  obtain ⟨g, hg⟩ : ∃ g, g = pairAt (S γ) T := ⟨_, rfl⟩
  rw [← hg] at cg ⊢
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ s in (0 : ℝ)..T, g s := ⟨_, rfl⟩
  refine ⟨I / T, ?_⟩
  have i0 : IntervalIntegrable (fun s => 2 * (I / T) * g s) volume 0 T := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun s => g s ^ 2) volume 0 T := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun _ : ℝ => (I / T) ^ 2) volume 0 T := continuous_const.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun s => (I / T) ^ 2 - 2 * (I / T) * g s) volume 0 T := (by fun_prop : Continuous _).intervalIntegrable _ _
  have e : ∀ s, (g s - I / T) ^ 2 = (I / T) ^ 2 - 2 * (I / T) * g s + g s ^ 2 := fun s => by ring
  have c : ∫ s in (0 : ℝ)..T, (g s - I / T) ^ 2 = ∫ r in (0 : ℝ)..T, (S γ r + S γ (2 * T - r) - I / T) ^ 2 := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := T) (fun r => (S γ r + S γ (2 * T - r) - I / T) ^ 2) T
    rw [sub_self, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have e1 : 2 * T - (T - s) = T + s := by ring
    simp only [hg, pairAt, e1]; ring
  rw [← c]
  simp only [e]
  rw [intervalIntegral.integral_add i3 i1, intervalIntegral.integral_sub i2 i0, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    ← hI, spread, ← hI, smul_eq_mul]
  field_simp
  ring

/-! ### A fixed window -/

/-- **Frictions `γ ≤ Γ`**: the spread of the first double epoch is at least `c γ² T`. -/
theorem small_window {Γ : ℝ} (hΓ : 1 ≤ Γ) :
    ∃ c, 0 < c ∧ ∀ γ T, 0 < γ → γ ≤ Γ → 1 / 2 ≤ T → c * (γ ^ 2 * T) ≤ spread 0 T (pairAt (S γ) T) := by
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / (2 * Γ) := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ 1 / 2 := by rw [hw]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have wΓ : Γ * w = 1 / 2 := by rw [hw]; field_simp
  -- the test function `p³` with `p = w r - r²`, and its derivatives
  have dp : ∀ r : ℝ, HasDerivAt (fun r => w * r - r ^ 2) (w - 2 * r) r := fun r =>
    (((hasDerivAt_id r).const_mul w).sub (hasDerivAt_pow 2 r)).congr_deriv (by norm_num)
  have dq : ∀ r : ℝ, HasDerivAt (fun r => w - 2 * r) (-2) r := fun r =>
    (((hasDerivAt_id r).const_mul 2).const_sub w).congr_deriv (by norm_num)
  let P0 : ℝ → ℝ := fun r => (w * r - r ^ 2) ^ 3
  let P1 : ℝ → ℝ := fun r => 3 * (w * r - r ^ 2) ^ 2 * (w - 2 * r)
  let P2 : ℝ → ℝ := fun r => 6 * (w * r - r ^ 2) * (w - 2 * r) ^ 2 - 6 * (w * r - r ^ 2) ^ 2
  let P3 : ℝ → ℝ := fun r => 6 * (w - 2 * r) ^ 3 - 36 * (w * r - r ^ 2) * (w - 2 * r)
  have d0 : ∀ r, HasDerivAt P0 (P1 r) r := fun r => ((dp r).pow 3).congr_deriv (by simp only [P1]; norm_num)
  have d1 : ∀ r, HasDerivAt P1 (P2 r) r := fun r =>
    ((((dp r).pow 2).const_mul 3).mul (dq r)).congr_deriv (by simp only [P2]; norm_num; ring)
  have d2 : ∀ r, HasDerivAt P2 (P3 r) r := fun r =>
    ((((dp r).const_mul 6).mul ((dq r).pow 2)).sub (((dp r).pow 2).const_mul 6)).congr_deriv (by simp only [P3]; norm_num; ring)
  have c0 : Continuous P0 := by simp only [P0]; fun_prop
  have c1 : Continuous P1 := by simp only [P1]; fun_prop
  have c2 : Continuous P2 := by simp only [P2]; fun_prop
  have c3 : Continuous P3 := by simp only [P3]; fun_prop
  have z : P0 0 = 0 ∧ P1 0 = 0 ∧ P2 0 = 0 ∧ P0 w = 0 ∧ P1 w = 0 ∧ P2 w = 0 := by
    have : w * w - w ^ 2 = 0 := by ring
    simp [P0, P1, P2, this]
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := z
  have pos : ∀ r, 0 ≤ r → r ≤ w → 0 ≤ P0 r := fun r r0 rw => pow_nonneg (by nlinarith) 3
  -- a bound for the function `φ = P3 + γ P2 + P1` that is orthogonal to `K + S (2 T - r)`
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (by fun_prop : Continuous fun x : ℝ × ℝ => P3 x.2 + x.1 * P2 x.2 + P1 x.2).continuousOn (s := Icc (0 : ℝ) Γ ×ˢ Icc (0 : ℝ) w)
  obtain ⟨F, hF⟩ : ∃ F, F = (|A| + 1) ^ 2 := ⟨_, rfl⟩
  have F0 : 0 < F := by rw [hF]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ r in (0 : ℝ)..w, r / 2 * P0 r := ⟨_, rfl⟩
  have M0 : 0 < M := by
    rw [hM]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ((by fun_prop : Continuous _).intervalIntegrable _ _) (fun r hr => ?_) w0
    have h1 := hr.1; have h2 := hr.2
    have h3 : 0 < w * r - r ^ 2 := by nlinarith
    simp only [P0]; positivity
  refine ⟨4 * M ^ 2 / F, by positivity, fun γ T hγ gΓ hT => ?_⟩
  have T0 : 0 < T := by linarith
  have cC := continuous_C γ
  have cS := continuous_S γ
  have cA := acc_continuous γ
  obtain ⟨K, hK⟩ := first_center γ T0
  rw [hK]
  -- the integral of the response against the test function
  let G : ℝ → ℝ := fun r => S γ r + S γ (2 * T - r)
  let φ : ℝ → ℝ := fun r => P3 r + γ * P2 r + P1 r
  have cG : Continuous G := by simp only [G]; fun_prop
  have cφ : Continuous φ := by simp only [φ]; fun_prop
  have hφ : ∫ r in (0 : ℝ)..w, φ r = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => P2 r + γ * P1 r + P0 r)
      (fun r _ => ((d2 r).add ((d1 r).const_mul γ)).add (d0 r)) (cφ.intervalIntegrable _ _), z1, z2, z3, z4, z5, z6]
    ring
  have hG : ∫ r in (0 : ℝ)..w, (G r * φ r - 2 * γ * (acc γ r * P0 r)) = 0 := by
    have dG : ∀ r, HasDerivAt G ((C γ r - γ * S γ r) - (C γ (2 * T - r) - γ * S γ (2 * T - r))) r := fun r =>
      ((hasDerivAt_S γ r).add ((hasDerivAt_S γ (2 * T - r)).comp_const_sub (2 * T) r)).congr_deriv (by ring)
    have dG' : ∀ r, HasDerivAt (fun r => (C γ r - γ * S γ r) - (C γ (2 * T - r) - γ * S γ (2 * T - r))) (acc γ r + acc γ (2 * T - r)) r := fun r =>
      ((slope_deriv γ r).sub ((slope_deriv γ (2 * T - r)).comp_const_sub (2 * T) r)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => G r * P2 r -
        ((C γ r - γ * S γ r) - (C γ (2 * T - r) - γ * S γ (2 * T - r))) * P1 r + γ * (G r * P1 r) - 2 * γ * ((C γ r - γ * S γ r) * P0 r))
      (fun r _ => ((((dG r).mul (d2 r)).sub ((dG' r).mul (d1 r))).add (((dG r).mul (d1 r)).const_mul γ)).sub
        (((slope_deriv γ r).mul (d0 r)).const_mul (2 * γ)) |>.congr_deriv (by simp only [G, φ, acc]; ring))
      ((by fun_prop : Continuous _).intervalIntegrable _ _), z1, z2, z3, z4, z5, z6]
    ring
  have i1 : IntervalIntegrable (fun r => G r * φ r) volume 0 w := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun r => 2 * γ * (acc γ r * P0 r)) volume 0 w := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at hG
  -- `S'' ≤ -r/2` in the window
  have neg : ∀ r ∈ Icc 0 w, acc γ r * P0 r ≤ -(r / 2 * P0 r) := fun r hr => by
    have γw : γ * w ≤ 1 / 2 := by rw [← wΓ]; exact mul_le_mul_of_nonneg_right gΓ w0.le
    have h1 := C_ge hγ.le hr.1
    have h2 := S_le_self hγ.le hr.1
    have h3 := (S_C_of_ge (T := w) hγ (c := 1 / 2) (by norm_num) (fun t t0 tw => by
      have := C_ge hγ.le t0
      nlinarith) hr.1 hr.2).1
    have h4 : γ * S γ r ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (h2.trans hr.2) hγ.le).trans γw
    have h5 : r ^ 2 ≤ 1 / 4 := by nlinarith [hr.1, hr.2]
    have h6 : acc γ r ≤ -(r / 2) := by
      have : 0 ≤ γ * (C γ r - γ * S γ r) := mul_nonneg hγ.le (by linarith)
      unfold acc; linarith
    linarith [mul_le_mul_of_nonneg_right h6 (pos r hr.1 hr.2)]
  have J : ∫ r in (0 : ℝ)..w, acc γ r * P0 r ≤ -M := by
    rw [hM, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on w0.le ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) neg
  -- the square of `G - K + μ φ`
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 2 * γ * M / F := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; positivity
  have sq : ∫ r in (0 : ℝ)..w, (2 * μ * K * φ r - 2 * μ * (G r * φ r) - μ ^ 2 * F) ≤ ∫ r in (0 : ℝ)..w, (G r - K) ^ 2 := by
    refine intervalIntegral.integral_mono_on w0.le ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
      fun r hr => ?_
    have b : |φ r| ≤ |A| + 1 := by
      have := hA (γ, r) ⟨⟨hγ.le, gΓ⟩, hr⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans ((le_abs_self A).trans (by linarith))
    have b2 : φ r ^ 2 ≤ F := by rw [hF, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b 2
    nlinarith [sq_nonneg (G r - K + μ * φ r), mul_le_mul_of_nonneg_left b2 (sq_nonneg μ)]
  have i3 : IntervalIntegrable (fun r => 2 * μ * K * φ r) volume 0 w := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun r => 2 * μ * (G r * φ r)) volume 0 w := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i5 : IntervalIntegrable (fun r => 2 * μ * K * φ r - 2 * μ * (G r * φ r)) volume 0 w := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub i5 (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_sub i3 i4, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hφ, intervalIntegral.integral_const, smul_eq_mul] at sq
  have big : ∫ r in (0 : ℝ)..w, (G r - K) ^ 2 ≤ ∫ r in (0 : ℝ)..T, (S γ r + S γ (2 * T - r) - K) ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl w0.le (by linarith) (.of_forall fun r => sq_nonneg _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have low : 4 * M ^ 2 / F * γ ^ 2 ≤ ∫ r in (0 : ℝ)..T, (S γ r + S γ (2 * T - r) - K) ^ 2 := by
    refine le_trans ?_ (sq.trans big)
    have e1 : ∫ r in (0 : ℝ)..w, G r * φ r ≤ -(2 * γ * M) := by
      have := mul_le_mul_of_nonneg_left J (by positivity : 0 ≤ 2 * γ)
      linarith
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 2 * μ)
    have e3 : μ * F = 2 * γ * M := by rw [hμ]; field_simp
    have e4 : 4 * M ^ 2 / F * γ ^ 2 = μ * (2 * γ * M) := by rw [hμ]; field_simp; ring
    have e5 : (w - 0) * (μ ^ 2 * F) ≤ μ * (2 * γ * M) := by
      calc (w - 0) * (μ ^ 2 * F) = w * (μ * (μ * F)) := by ring
        _ = w * (μ * (2 * γ * M)) := by rw [e3]
        _ ≤ 1 * (μ * (2 * γ * M)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := one_mul _
    rw [e4]; linarith
  calc 4 * M ^ 2 / F * (γ ^ 2 * T) = T * (4 * M ^ 2 / F * γ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low T0.le

end RTS.EpochCost
