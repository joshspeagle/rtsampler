import RTS.Accuracy.Epochs.HeatSmallSteps

/-!
# Heat of shuffled epochs, part 9: the share that is left for small steps (paper: `prop:epoch-heat`)

`left γ τ = 1 - (2/τ²) ∫₀^τ (τ - t) C γ t dt`, where `C γ` is the autocorrelation function of the stationary position of the Langevin equation
`dx = v dt`, `dv = -x dt - γ v dt + √(2γ) dW`. `share_limit`: if `h → 0` and the time `m h` of an epoch converges to `τ > 0`, then the share of
the heat of independent batches that shuffled epochs leave converges to `left γ τ`, for any sizes `B ≥ 1` of the batches. `C_ode` and `C_unique`
describe `C γ` by its differential equation, and `Langevin.corr_solution` shows that it is the autocorrelation function of the position.
-/

open Filter Topology Finset

namespace RTS.EpoHeat

open Langevin

variable {γ τ : ℝ} {h : ℕ → ℝ} {m B : ℕ → ℕ}

/-- The share of the heat that is left in the limit of small steps, when an epoch takes the time `τ`. -/
noncomputable def left (γ τ : ℝ) : ℝ := 1 - 2 / τ ^ 2 * ∫ t in (0 : ℝ)..τ, (τ - t) * C γ t

/-! ### The autocorrelation function of the Langevin equation -/

theorem C_le (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 ≤ t) : |C γ t| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_le_one hγ ht, sq_nonneg (S γ t)])

theorem S_le (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 ≤ t) : |S γ t| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_le_one hγ ht, sq_nonneg (C γ t)])

theorem C_lip (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |C γ y - C γ x| ≤ |y - x| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := C γ) (f' := fun t => -S γ t) (C := 1) (s := Set.Ici 0)
    (fun t _ => (hasDerivAt_C γ t).hasDerivWithinAt) (fun t ht => by rw [norm_neg]; exact S_le hγ ht) (convex_Ici 0) hx hy
  simpa using this

/-- `C γ` solves `ρ'' + γ ρ' + ρ = 0` with `ρ(0) = 1` and `ρ'(0) = 0`, and its derivative is `-S γ`. -/
theorem C_ode (γ t : ℝ) : HasDerivAt (C γ) (-S γ t) t ∧ HasDerivAt (fun t => -S γ t) (-C γ t - γ * -S γ t) t ∧ C γ 0 = 1 ∧ -S γ 0 = 0 :=
  ⟨hasDerivAt_C γ t, (hasDerivAt_S γ t).neg.congr_deriv (by ring), C_zero γ, by rw [S_zero, neg_zero]⟩

/-- It is the only solution for `t ≥ 0`. -/
theorem C_unique (hγ : 0 ≤ γ) {ρ ρ' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt ρ (ρ' t) t) (h2 : ∀ t, HasDerivAt ρ' (-ρ t - γ * ρ' t) t) (r0 : ρ 0 = 1)
    (r1 : ρ' 0 = 0) {t : ℝ} (ht : 0 ≤ t) : ρ t = C γ t := by
  -- the energy of the difference of two solutions decreases
  have d : ∀ t, HasDerivAt (fun t => (ρ t - C γ t) ^ 2 + (ρ' t + S γ t) ^ 2) (-(2 * γ) * (ρ' t + S γ t) ^ 2) t := fun t => by
    refine ((((h1 t).sub (hasDerivAt_C γ t)).pow 2).add (((h2 t).add (hasDerivAt_S γ t)).pow 2)).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.add_apply]; push_cast; ring
  have an : AntitoneOn (fun t => (ρ t - C γ t) ^ 2 + (ρ' t + S γ t) ^ 2) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t _ => by
        rw [(d t).deriv]; nlinarith [mul_nonneg hγ (sq_nonneg (ρ' t + S γ t))]
  have k := an (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [r0, r1, C_zero, S_zero, sub_self, add_zero] at k
  have z : (ρ t - C γ t) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (ρ' t + S γ t)]) (sq_nonneg _)
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp z)

/-! ### Riemann sums -/

/-- A Riemann sum of a Lipschitz function with the mesh `h`. -/
theorem riemann_lip {g : ℝ → ℝ} (cg : Continuous g) {K h : ℝ} (K0 : 0 ≤ K) (h0 : 0 < h) (n : ℕ)
    (hK : ∀ x y, 0 ≤ x → x ≤ y → y ≤ n * h → |g y - g x| ≤ K * (y - x)) :
    |(∫ t in (0 : ℝ)..(n * h), g t) - h * ∑ d ∈ range n, g (d * h)| ≤ K * h ^ 2 * n := by
  have i : ∀ a b, IntervalIntegrable g MeasureTheory.volume a b := fun a b => cg.intervalIntegrable a b
  have s := intervalIntegral.sum_integral_adjacent_intervals (f := g) (a := fun k : ℕ => (k : ℝ) * h) (n := n)
    (μ := MeasureTheory.volume) fun k _ => i _ _
  simp only [Nat.cast_zero, zero_mul] at s
  rw [← s, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (K * h ^ 2) fun d hd => ?_).trans
    (by rw [card_range, nsmul_eq_mul, mul_comm]))
  have dn : (d : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hd
  have e : (∫ t in (d : ℝ) * h..((d + 1 : ℕ) : ℝ) * h, g t) - h * g (d * h) =
      ∫ t in (d : ℝ) * h..((d + 1 : ℕ) : ℝ) * h, (g t - g (d * h)) := by
    rw [intervalIntegral.integral_sub (i _ _) (by simp), intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  rw [e, ← Real.norm_eq_abs]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (d : ℝ) * h) (b := ((d + 1 : ℕ) : ℝ) * h)
    (f := fun t => g t - g (d * h)) (C := K * h) fun t ht => by
      rw [Set.uIoc_of_le (by push_cast; nlinarith)] at ht
      push_cast at ht
      have := hK (d * h) t (by positivity) ht.1.le (by nlinarith [ht.2])
      rw [Real.norm_eq_abs]
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) K0)
  refine b.trans (le_of_eq ?_)
  push_cast
  rw [show ((d : ℝ) + 1) * h - d * h = h by ring, abs_of_pos h0]; ring

theorem continuous_wedge (γ : ℝ) : Continuous fun T : ℝ => ∫ t in (0 : ℝ)..T, (T - t) * C γ t := by
  have i1 : ∀ a b, IntervalIntegrable (C γ) MeasureTheory.volume a b := fun a b => (continuous_C γ).intervalIntegrable a b
  have c2 : Continuous fun t => t * C γ t := continuous_id.mul (continuous_C γ)
  have i2 : ∀ a b, IntervalIntegrable (fun t => t * C γ t) MeasureTheory.volume a b := fun a b => c2.intervalIntegrable a b
  have e : (fun T : ℝ => ∫ t in (0 : ℝ)..T, (T - t) * C γ t) = fun T => T * (∫ t in (0 : ℝ)..T, C γ t) - ∫ t in (0 : ℝ)..T, t * C γ t :=
    funext fun T => by
      simp only [sub_mul]
      rw [intervalIntegral.integral_sub ((i1 _ _).const_mul _) (i2 _ _), intervalIntegral.integral_const_mul]
  rw [e]
  exact (continuous_id.mul (intervalIntegral.continuous_primitive i1 0)).sub (intervalIntegral.continuous_primitive i2 0)

/-! ### The limit -/

theorem autoc_zero {h : ℝ} (hs : Stable γ h) (h0 : 0 < h) : autoc γ h 0 = 1 := by
  have := autoc_mul hs h0 0
  rw [lag_zero] at this
  exact mul_left_cancel₀ (lag_pos hs h0).ne' (this.trans (mul_one _).symm)

/-- The mean of the autocorrelation over the pairs of steps of an epoch, for small steps. -/
theorem overlap_limit (hγ : 0 < γ) (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (τ0 : 0 < τ)
    (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 τ)) :
    Tendsto (fun j => overlap γ (h j) (m j)) atTop (𝓝 (2 / τ ^ 2 * ∫ t in (0 : ℝ)..τ, (τ - t) * C γ t)) := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, T = fun j => (m j : ℝ) * h j := ⟨_, rfl⟩
  have T0 : ∀ j, 0 ≤ T j := fun j => by rw [hT]; exact mul_nonneg (Nat.cast_nonneg _) (hpos j).le
  have lT : Tendsto T atTop (𝓝 τ) := by rw [hT]; exact hm
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun T => ∫ t in (0 : ℝ)..T, (T - t) * C γ t := ⟨_, rfl⟩
  have lF : Tendsto (fun j => F (T j)) atTop (𝓝 (F τ)) := by rw [hF]; exact ((continuous_wedge γ).tendsto τ).comp lT
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℝ, U = fun j => h j * ∑ d ∈ range (m j), (T j - d * h j) * C γ (d * h j) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, V = fun j => h j * ∑ d ∈ range (m j), (T j - d * h j) * autoc γ (h j) d := ⟨_, rfl⟩
  have dT : ∀ j, ∀ d ∈ range (m j), 0 ≤ T j - d * h j ∧ T j - d * h j ≤ T j := fun j d hd => by
    have h1 : (d : ℝ) ≤ m j := by exact_mod_cast (mem_range.mp hd).le
    have h2 := hpos j
    refine ⟨?_, by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h2.le]⟩
    rw [hT]; nlinarith
  -- the Riemann sum of the limit
  have l1 : Tendsto (fun j => F (T j) - U j) atTop (𝓝 0) := by
    have b : ∀ j, ‖F (T j) - U j‖ ≤ (1 + T j) * h j * T j := fun j => by
      have hp := hpos j
      have := riemann_lip (g := fun t => (T j - t) * C γ t) ((continuous_const.sub continuous_id).mul (continuous_C γ))
        (K := 1 + T j) (by linarith [T0 j]) hp (m j) fun x y hx hxy hy => by
          have e : (T j - y) * C γ y - (T j - x) * C γ x = (T j - y) * (C γ y - C γ x) - (y - x) * C γ x := by ring
          have y0 := hx.trans hxy
          have yT : 0 ≤ T j - y := by rw [hT]; simpa using hy
          have c1 := C_lip hγ.le hx y0
          rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at c1
          have c2 := C_le hγ.le hx
          rw [e]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg yT, abs_of_nonneg (sub_nonneg.mpr hxy)]
          have h1 : (T j - y) * |C γ y - C γ x| ≤ T j * (y - x) := mul_le_mul (by linarith) c1 (abs_nonneg _) (T0 j)
          have h2 : (y - x) * |C γ x| ≤ (y - x) * 1 := mul_le_mul_of_nonneg_left c2 (sub_nonneg.mpr hxy)
          linarith
      rw [Real.norm_eq_abs, hF, hU]
      have eT : T j = (m j : ℝ) * h j := by rw [hT]
      simp only
      rw [← eT] at this
      refine this.trans (le_of_eq ?_)
      rw [eT]; ring
    have l := ((lT.const_add 1).mul h0).mul lT
    simp only [mul_zero, zero_mul] at l
    exact squeeze_zero_norm b l
  -- the autocorrelation of the chain against its limit
  have l2 : Tendsto (fun j => V j - U j) atTop (𝓝 0) := by
    obtain ⟨ε, lε, H⟩ := autoc_uniform hγ hpos h0 hm
    have l := (lT.mul lT).mul lε
    simp only [mul_zero] at l
    refine squeeze_zero_norm' ?_ l
    filter_upwards [H] with j hj
    have hp := hpos j
    have e : V j - U j = h j * ∑ d ∈ range (m j), (T j - d * h j) * (autoc γ (h j) d - C γ (d * h j)) := by
      rw [hV, hU]; simp only [mul_sub, sum_sub_distrib]
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    have b : |∑ d ∈ range (m j), (T j - d * h j) * (autoc γ (h j) d - C γ (d * h j))| ≤ m j * (T j * ε j) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (T j * ε j) fun d hd => ?_).trans (by rw [card_range, nsmul_eq_mul]))
      obtain ⟨d1, d2⟩ := dT j d hd
      rw [abs_mul, abs_of_nonneg d1]
      exact mul_le_mul d2 (hj d (mem_range.mp hd).le) (abs_nonneg _) (T0 j)
    refine (mul_le_mul_of_nonneg_left b hp.le).trans (le_of_eq ?_)
    have eT : T j = (m j : ℝ) * h j := by rw [hT]
    rw [eT]; ring
  have lV : Tendsto V atTop (𝓝 (F τ)) := by
    have := (lF.sub l1).add l2
    simp only [sub_zero, add_zero] at this
    exact this.congr fun j => by ring
  -- the mean over pairs in terms of `V`
  have l3 : Tendsto (fun j => 2 * (V j - h j * T j) / (T j * (T j - h j))) atTop (𝓝 (2 * (F τ - 0 * τ) / (τ * (τ - 0)))) :=
    ((lV.sub (h0.mul lT)).const_mul 2).div (lT.mul (lT.sub h0)) (by rw [sub_zero]; positivity)
  have e : 2 * (F τ - 0 * τ) / (τ * (τ - 0)) = 2 / τ ^ 2 * ∫ t in (0 : ℝ)..τ, (τ - t) * C γ t := by
    rw [hF]; simp only [zero_mul, sub_zero]; ring
  rw [e] at l3
  refine l3.congr' ?_
  filter_upwards [h0.eventually_lt_const (show (0 : ℝ) < 2 by norm_num)] with j hj
  have hp := hpos j
  have hs := (stable_iff hγ hp).mpr hj
  have e1 : V j = h j ^ 2 * ∑ d ∈ range (m j), ((m j : ℝ) - d) * autoc γ (h j) d := by
    rw [hV, hT]; simp only
    rw [sq, mul_assoc]; congr 1
    rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
  have e2 : T j = m j * h j := by rw [hT]
  rw [overlap, pairs, lags, autoc_zero hs hp, e1, e2]
  rw [show 2 * (h j ^ 2 * ∑ d ∈ range (m j), ((m j : ℝ) - d) * autoc γ (h j) d - h j * (m j * h j)) =
      h j ^ 2 * (2 * (∑ d ∈ range (m j), ((m j : ℝ) - d) * autoc γ (h j) d - m j * 1)) by ring,
    show (m j : ℝ) * h j * (m j * h j - h j) = h j ^ 2 * (m j * (m j - 1)) by ring, mul_div_mul_left _ _ (by positivity)]

/-- Without replacement or with: the factor `(N - B)/(N - 1)` tends to one when the number `m` of batches grows, for any sizes `B ≥ 1`. -/
theorem factor_limit (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (τ0 : 0 < τ) (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 τ))
    (hB : ∀ j, 1 ≤ B j) : Tendsto (fun j => ((m j * B j : ℝ) - B j) / (m j * B j - 1)) atTop (𝓝 1) := by
  have l : Tendsto (fun j => 1 - h j / (m j * h j)) atTop (𝓝 (1 - 0 / τ)) := (h0.div hm τ0.ne').const_sub 1
  rw [zero_div, sub_zero] at l
  have big : ∀ᶠ j in atTop, (2 : ℝ) < m j := by
    filter_upwards [hm.eventually_const_lt (show τ / 2 < τ by linarith), h0.eventually_lt_const (show 0 < τ / 4 by positivity)] with j h1 h2
    by_contra hc
    push Not at hc
    nlinarith [hpos j]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
  · filter_upwards [big] with j hj
    have b1 : (1 : ℝ) ≤ B j := by exact_mod_cast hB j
    have hp := (hpos j).ne'
    have m0 : (m j : ℝ) ≠ 0 := by linarith
    have n1 : 0 < (m j : ℝ) * B j - 1 := by nlinarith
    rw [show h j / (m j * h j) = 1 / m j by field_simp, le_div_iff₀ n1, show (1 : ℝ) - 1 / m j = (m j - 1) / m j by field_simp,
      div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  · filter_upwards [big] with j hj
    have b1 : (1 : ℝ) ≤ B j := by exact_mod_cast hB j
    have n1 : 0 < (m j : ℝ) * B j - 1 := by nlinarith
    rw [div_le_one n1]; linarith

/-- **The share that is left for small steps.** If `h → 0` with fixed friction and the time `m h` of an epoch converges to `τ > 0`, then the share
of the heat of independent batches that shuffled epochs leave converges to `1 - (2/τ²) ∫₀^τ (τ - t) C γ t dt`. -/
theorem share_limit (hγ : 0 < γ) (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (τ0 : 0 < τ)
    (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 τ)) (hB : ∀ j, 1 ≤ B j) :
    Tendsto (fun j => share γ (h j) (m j) (B j)) atTop (𝓝 (left γ τ)) := by
  have := (factor_limit hpos h0 τ0 hm hB).mul ((overlap_limit hγ hpos h0 τ0 hm).const_sub 1)
  rw [one_mul] at this
  exact this

end RTS.EpoHeat
