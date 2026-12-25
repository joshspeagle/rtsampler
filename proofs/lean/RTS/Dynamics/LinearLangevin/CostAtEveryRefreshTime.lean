import RTS.Dynamics.LinearLangevin.LangevinFullRefresh
import RTS.Paper.RayTracer.RefreshCorrelations

/-!
# Full refreshes at any time (paper on constant-speed samplers, online appendix, `sec:f-full`)

The target is `N(0, I)`, the noise friction is `γ > 0`, and a full refresh follows after every trajectory of the duration `ϑ`. In the limit of many dimensions and
small steps the autocorrelations of `x₁` and of `x₁²` at successive refreshes are the powers of `𝒞(ϑ)` and of `𝒞(ϑ)²`, where `𝒞` solves
`𝒞'' + γ 𝒞' + 𝒞 = 0`, `𝒞(0) = 1`, `𝒞'(0) = 0` (`RTS.Paper.RayTracer.refresh_correlations`). A trajectory costs `ϑ/(2γ)` times `σ₁²` gradients.

* `drawCost`: the cost of a draw, divided by `σ₁²`.
* `cos_le_C`: the correlation is at least `cos ϑ` on the first quarter turn.
* `one_le_cost`: a draw of `x₁` costs at least `1`, by the Cauchy-Schwarz inequality.
* `every_refresh_time`: for every `ϑ > 0` a draw of `x₁` or a draw of `x₁²` costs at least `π/4` times `1/min{1, γ}`, and this is the cost with the best partial refresh
  (`RTS.Paper.RayTracer.refreshes`). So no refresh time saves more than the fraction `1 - π/4`.
* `quarter_turn`: the limit of weak noise. For `γ = 0` the correlation is `cos ϑ`, and quarter turns attain the bound.
-/

open Real Set Filter Topology

namespace RTS.CostAtEveryRefreshTime

open Langevin (C S hasDerivAt_C hasDerivAt_S C_zero S_zero continuous_C continuous_S C_sq_lt)

/-- **The cost of a draw**, divided by `σ₁²`: a trajectory of the duration `ϑ` costs `ϑ/(2γ)`, and the autocorrelations at the lags `1, 2, …` are `r, r², …`. -/
noncomputable def drawCost (γ ϑ r : ℝ) : ℝ := ϑ / (2 * γ) * (1 + 2 * ∑' j : ℕ, r ^ (j + 1))

theorem drawCost_eq (γ ϑ : ℝ) {r : ℝ} (hr : |r| < 1) : drawCost γ ϑ r = ϑ / (2 * γ) * ((1 + r) / (1 - r)) := by
  have n : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr).2]
  have e : ∑' j : ℕ, r ^ (j + 1) = (1 - r)⁻¹ * r := by
    simp only [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_abs_lt_one hr]
  rw [drawCost, e]
  field_simp
  ring

/-! ### The correlation and the cosine -/

/-- If the correlation is not negative before the time `T ≤ π/2`, it is at least `cos T` at this time. -/
theorem compare {γ T : ℝ} (hγ : 0 ≤ γ) (T0 : 0 ≤ T) (T1 : T ≤ π / 2) (pos : ∀ t ∈ Ioo 0 T, 0 ≤ C γ t) : cos T ≤ C γ T := by
  -- the function `e^{γ t} S` increases, and `-S` is the derivative of `C`
  have d1 : ∀ t, HasDerivAt (fun t => exp (γ * t) * S γ t) (exp (γ * t) * C γ t) t := fun t => by
    have e : HasDerivAt (fun t => γ * t) γ t := by simpa using (hasDerivAt_id t).const_mul γ
    exact (e.exp.fun_mul (hasDerivAt_S γ t)).congr_deriv (by ring)
  have m1 : MonotoneOn (fun t => exp (γ * t) * S γ t) (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (fun t _ => (d1 t).continuousAt.continuousWithinAt)
      (fun t _ => (d1 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(d1 t).deriv]
    exact mul_nonneg (exp_pos _).le (pos t ht)
  have S0 : ∀ t ∈ Icc 0 T, 0 ≤ S γ t := fun t ht => by
    have := m1 (left_mem_Icc.mpr T0) ht ht.1
    simp only [mul_zero, S_zero] at this
    exact nonneg_of_mul_nonneg_right this (exp_pos _)
  -- the difference of the two functions
  have d2 : ∀ t, HasDerivAt (fun t => (C γ t - cos t) * cos (T - t) + (sin t - S γ t) * sin (T - t)) (γ * S γ t * sin (T - t)) t := fun t => by
    have e : HasDerivAt (fun t => T - t) (-1) t := by simpa using (hasDerivAt_id t).const_sub T
    exact ((((hasDerivAt_C γ t).fun_sub (hasDerivAt_cos t)).fun_mul e.cos).fun_add
      (((hasDerivAt_sin t).fun_sub (hasDerivAt_S γ t)).fun_mul e.sin)).congr_deriv (by ring)
  have m2 : MonotoneOn (fun t => (C γ t - cos t) * cos (T - t) + (sin t - S γ t) * sin (T - t)) (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (fun t _ => (d2 t).continuousAt.continuousWithinAt)
      (fun t _ => (d2 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(d2 t).deriv]
    exact mul_nonneg (mul_nonneg hγ (S0 t ⟨ht.1.le, ht.2.le⟩)) (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1, pi_pos]))
  have h := m2 (left_mem_Icc.mpr T0) (right_mem_Icc.mpr T0) T0
  simp only [C_zero, S_zero, cos_zero, sin_zero, sub_self, zero_mul, add_zero, mul_zero, mul_one] at h
  linarith

/-- The correlation is positive before the first quarter turn. -/
theorem C_pos {γ t : ℝ} (hγ : 0 ≤ γ) (t0 : 0 ≤ t) (t1 : t < π / 2) : 0 < C γ t := by
  by_contra no
  have cZ : IsCompact (Icc 0 t ∩ {s | C γ s ≤ 0}) := isCompact_Icc.inter_right (isClosed_le (continuous_C γ) continuous_const)
  obtain ⟨T, ⟨hT, hT0⟩, least⟩ := cZ.exists_isLeast ⟨t, right_mem_Icc.mpr t0, not_lt.mp no⟩
  have h := compare hγ hT.1 (hT.2.trans t1.le) fun s hs => by
    by_contra neg
    exact absurd (least ⟨⟨hs.1.le, hs.2.le.trans hT.2⟩, (not_le.mp neg).le⟩) (not_le.mpr hs.2)
  have c : 0 < cos T := cos_pos_of_mem_Ioo ⟨by linarith [hT.1, pi_pos], hT.2.trans_lt t1⟩
  have hT0 : C γ T ≤ 0 := hT0
  linarith

/-- **The correlation is at least the cosine** on the first quarter turn. -/
theorem cos_le_C {γ ϑ : ℝ} (hγ : 0 ≤ γ) (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ π / 2) : cos ϑ ≤ C γ ϑ :=
  compare hγ h0 h1 fun _ ht => (C_pos hγ ht.1.le (ht.2.trans_le h1)).le

/-! ### The bound -/

/-- Before the first quarter turn draws of `x₁` are expensive. -/
theorem early {ϑ r : ℝ} (h0 : 0 < ϑ) (h1 : ϑ ≤ π / 2) (hr : cos ϑ ≤ r) (r1 : r < 1) : π / 2 ≤ ϑ * ((1 + r) / (1 - r)) := by
  have p := pi_pos
  have l := (one_sub_mul_le_cos h0.le h1).trans hr
  obtain ⟨a, ha⟩ : ∃ a, a = 2 / π * ϑ := ⟨_, rfl⟩
  have e : π * a = 2 * ϑ := by rw [ha]; field_simp
  rw [← ha] at l
  have a0 : 0 < a := by rw [ha]; positivity
  have a1 : a ≤ 1 := by
    have : π * a ≤ π * 1 := by linarith
    exact le_of_mul_le_mul_left this p
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
  calc π / 2 * (1 - r) ≤ π / 2 * a := by gcongr; linarith
    _ = ϑ * 1 := by linarith
    _ ≤ ϑ * (1 + r) := by gcongr; linarith

/-- After the first quarter turn draws of `x₁²` are expensive. -/
theorem late {ϑ q : ℝ} (h1 : π / 2 ≤ ϑ) (q0 : 0 ≤ q) (q1 : q < 1) : π / 2 ≤ ϑ * ((1 + q) / (1 - q)) := by
  have p := pi_pos
  have t0 : 0 ≤ ϑ := by linarith
  have : 1 ≤ (1 + q) / (1 - q) := by rw [le_div_iff₀ (by linarith)]; linarith
  calc π / 2 ≤ ϑ * 1 := by linarith
    _ ≤ ϑ * ((1 + q) / (1 - q)) := by gcongr

/-- **The bound for `x₁` at every friction.** With `S = -𝒞'` we have `1 - 𝒞(ϑ) = ∫ S` and `1 - 𝒞(ϑ)² - S(ϑ)² = 2 γ ∫ S²` over `[0, ϑ]`, and the Cauchy-Schwarz inequality gives
`2 γ (1 - 𝒞(ϑ))² ≤ ϑ (1 - 𝒞(ϑ)²)`. -/
theorem one_le_cost {γ ϑ : ℝ} (hγ : 0 < γ) (h0 : 0 < ϑ) : 2 * γ * (1 - C γ ϑ) ≤ ϑ * (1 + C γ ϑ) := by
  have c1 : C γ ϑ < 1 := (abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp (C_sq_lt hγ h0))).2
  -- `m` is the mean of `S`, and the derivative below is `2 γ (S - m)²`
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - C γ ϑ) / ϑ := ⟨_, rfl⟩
  have em : m * ϑ = 1 - C γ ϑ := by rw [hm]; field_simp
  have m0 : 0 < m := by rw [hm]; exact div_pos (by linarith) h0
  have d : ∀ t, HasDerivAt (fun t => 1 - C γ t ^ 2 - S γ t ^ 2 - 4 * γ * m * (1 - C γ t) + 2 * γ * m ^ 2 * t) (2 * γ * (S γ t - m) ^ 2) t := fun t => by
    have dC := hasDerivAt_C γ t
    have dS := hasDerivAt_S γ t
    have dt : HasDerivAt (fun t => 2 * γ * m ^ 2 * t) (2 * γ * m ^ 2) t := by simpa using (hasDerivAt_id t).const_mul (2 * γ * m ^ 2)
    exact (((((dC.fun_pow 2).const_sub 1).fun_sub (dS.fun_pow 2)).fun_sub ((dC.const_sub 1).const_mul (4 * γ * m))).fun_add dt).congr_deriv (by push_cast; ring)
  have mono := monotone_of_deriv_nonneg (fun t => (d t).differentiableAt) fun t => by rw [(d t).deriv]; positivity
  have h := mono h0.le
  simp only [C_zero, S_zero] at h
  have k : m * ϑ * (2 * γ * m) ≤ m * ϑ * (1 + C γ ϑ) := by
    have e : (1 - C γ ϑ) * (1 + C γ ϑ) = 1 - C γ ϑ ^ 2 := by ring
    rw [← em] at h e
    linarith [sq_nonneg (S γ ϑ)]
  have k2 := le_of_mul_le_mul_left k (mul_pos m0 h0)
  calc 2 * γ * (1 - C γ ϑ) = ϑ * (2 * γ * m) := by rw [← em]; ring
    _ ≤ ϑ * (1 + C γ ϑ) := by gcongr

/-- **Every refresh time.** Let `𝒞` solve `𝒞'' + γ 𝒞' + 𝒞 = 0` with `𝒞(0) = 1` and `𝒞'(0) = 0`, and let `ϑ > 0`. The draws of `x₁` and of `x₁²` have finite costs. The
larger one is at least `π/4` times the cost `1/min{1, γ}` with the best partial refresh, and for `γ ≥ 1` it is at least this cost. -/
theorem every_refresh_time {γ ϑ : ℝ} (hγ : 0 < γ) (h0 : 0 < ϑ) {c c' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt c (c' t) t)
    (h2 : ∀ t, HasDerivAt c' (-γ * c' t - c t) t) (c0 : c 0 = 1) (c0' : c' 0 = 0) :
    |c ϑ| < 1 ∧ drawCost γ ϑ (c ϑ) = ϑ / (2 * γ) * ((1 + c ϑ) / (1 - c ϑ)) ∧
      drawCost γ ϑ (c ϑ ^ 2) = ϑ / (2 * γ) * ((1 + c ϑ ^ 2) / (1 - c ϑ ^ 2)) ∧
      π / 4 * (1 / min 1 γ) ≤ max (drawCost γ ϑ (c ϑ)) (drawCost γ ϑ (c ϑ ^ 2)) ∧
      (1 ≤ γ → 1 / min 1 γ ≤ max (drawCost γ ϑ (c ϑ)) (drawCost γ ϑ (c ϑ ^ 2))) := by
  have e := Paper.RayTracer.oscillator_unique hγ.le h1 h2 c0 c0' h0.le
  have q1 : c ϑ ^ 2 < 1 := by rw [e]; exact C_sq_lt hγ h0
  have a1 : |c ϑ| < 1 := by rwa [sq_lt_one_iff_abs_lt_one] at q1
  have q0 := sq_nonneg (c ϑ)
  have b1 := drawCost_eq γ ϑ a1
  have b2 := drawCost_eq γ ϑ (r := c ϑ ^ 2) (by rwa [abs_of_nonneg q0])
  -- strong noise
  have b3 : 1 ≤ drawCost γ ϑ (c ϑ) := by
    have f := one_le_cost hγ h0
    rw [← e] at f
    rw [b1, div_mul_div_comm, le_div_iff₀ (mul_pos (by linarith) (by linarith [(abs_lt.mp a1).2]))]
    linarith
  have strong : 1 ≤ γ → 1 / min 1 γ ≤ max (drawCost γ ϑ (c ϑ)) (drawCost γ ϑ (c ϑ ^ 2)) := fun g1 => by
    rw [min_eq_left g1, div_one]
    exact le_max_of_le_left b3
  refine ⟨a1, b1, b2, ?_, strong⟩
  rcases le_total 1 γ with g1 | g1
  · refine le_trans ?_ (strong g1)
    rw [min_eq_left g1]
    linarith [pi_le_four]
  rw [min_eq_right g1]
  have key : ∀ x : ℝ, π / 2 ≤ ϑ * x → π / 4 * (1 / γ) ≤ ϑ / (2 * γ) * x := fun x hx => by
    calc π / 4 * (1 / γ) = π / 2 * (1 / (2 * γ)) := by field_simp; ring
      _ ≤ ϑ * x * (1 / (2 * γ)) := by gcongr
      _ = _ := by ring
  rcases le_total ϑ (π / 2) with h | h
  · refine le_max_of_le_left ?_
    rw [b1]
    exact key _ (early h0 h (by rw [e]; exact cos_le_C hγ.le h0.le h) (abs_lt.mp a1).2)
  · refine le_max_of_le_right ?_
    rw [b2]
    exact key _ (late h q0 q1)

/-- **Quarter turns without noise.** For the correlation `cos ϑ` of the limit `γ → 0` the time `ϑ = π/2` attains the bound. -/
theorem quarter_turn (γ : ℝ) : drawCost γ (π / 2) (cos (π / 2)) = π / 4 * (1 / γ) ∧ drawCost γ (π / 2) (cos (π / 2) ^ 2) = π / 4 * (1 / γ) := by
  have h : drawCost γ (π / 2) 0 = π / 4 * (1 / γ) := by
    rw [drawCost_eq γ (π / 2) (by simp)]; simp only [add_zero, sub_zero, div_one, mul_one]; ring
  rw [cos_pi_div_two]
  exact ⟨h, by rw [zero_pow two_ne_zero]; exact h⟩

end RTS.CostAtEveryRefreshTime
