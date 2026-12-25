import RTS.Accuracy.Epochs.CostExcess

/-!
# The price of shuffled epochs, part 2: the best friction and duration (paper: `eq:epoch-cost`, online appendix: `prop:f-epoch-price`)

The precisions of a normal posterior lie between `1/κ` and `1`. In the direction with the precision `1/κ` the chain without errors needs the time
`2 γ κ` for an effective draw of the position and the time `γ κ + 1/γ` for one of its square (`CostDraws.lean`). `drawTime γ κ` is the larger one.
An epoch takes the time `T` and uses every datum once, so `drawTime γ κ / T` is the number of passes through the data for each effective draw.

Let `s` be the set of the precisions of all directions, that is the set of the eigenvalues of the precision matrix, whose largest element is `1`.
`price s κ ε` is the infimum of `drawTime γ κ / T` over all frictions `γ` and all durations `T` for which the relative excess of the variance is at
most `ε` in every direction. The main theorem `price_bounds` says that for all `κ ≥ 1` and `ε > 0` it lies between
`(1 - 12 ε^(1/3)) lead κ ε` and `lead κ ε`, where `lead κ ε = 2 κ^(2/3) / (24 ε)^(1/3)`. The upper bound is reached by the friction `1/√κ`
(`best_design`), and `price_limit` is the limit `ε → 0`.
-/

open Filter Topology

namespace RTS.EpochCost

open EpoHeat Langevin

variable {γ T κ ε : ℝ}

/-- **The time for an effective draw** in the direction with the precision `1/κ`: `2 γ κ` for the position, `γ κ + 1/γ` for its square, and here
the larger of the two. -/
noncomputable def drawTime (γ κ : ℝ) : ℝ := max (2 * γ * κ) (γ * κ + 1 / γ)

/-- **The price of shuffled epochs**: the smallest number of passes through the data for each effective draw, over all frictions `γ` and all
durations `T` of an epoch for which the relative excess of the variance is at most `ε` in every direction. Here `s` is the set of the
eigenvalues of the precision matrix. -/
noncomputable def price (s : Set ℝ) (κ ε : ℝ) : ℝ :=
  sInf {p | ∃ γ T, 0 < γ ∧ 0 < T ∧ (∀ lam ∈ s, excess γ T lam ≤ ε) ∧ p = drawTime γ κ / T}

/-- The leading term of the price. -/
noncomputable def lead (κ ε : ℝ) : ℝ := 2 * κ ^ (2 / 3 : ℝ) / (24 * ε) ^ (1 / 3 : ℝ)

/-! ### The time for a draw -/

theorem drawTime_pos (hγ : 0 < γ) (hκ : 0 < κ) : 0 < drawTime γ κ := lt_max_of_lt_left (by positivity)

/-- For every friction the third power of the time for a draw is at least `8 γ κ²`. Equality holds for `γ = 1/√κ`. -/
theorem drawTime_cube (hγ : 0 < γ) (hκ : 0 < κ) : 8 * γ * κ ^ 2 ≤ drawTime γ κ ^ 3 := by
  rcases le_total 1 (γ ^ 2 * κ) with h | h
  · calc 8 * γ * κ ^ 2 ≤ 8 * γ * κ ^ 2 * (γ ^ 2 * κ) := le_mul_of_one_le_right (by positivity) h
      _ = (2 * γ * κ) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_max_left _ _) 3
  · obtain ⟨a, ha⟩ : ∃ a, a = 1 / γ := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = γ * κ := ⟨_, rfl⟩
    have a0 : 0 < a := by rw [ha]; positivity
    have b0 : 0 < b := by rw [hb]; positivity
    have ag : a * γ = 1 := by rw [ha]; field_simp
    have ba : b ≤ a := by
      have h1 : a * (γ ^ 2 * κ) ≤ a * 1 := mul_le_mul_of_nonneg_left h a0.le
      have h2 : a * (γ ^ 2 * κ) = b := by rw [hb]; linear_combination γ * κ * ag
      linarith
    have e : 8 * γ * κ ^ 2 = 8 * a * b ^ 2 := by rw [hb]; linear_combination -(8 * γ * κ ^ 2) * ag
    have q : 8 * a * b ^ 2 ≤ (b + a) ^ 3 := by
      have h1 : 0 ≤ a ^ 2 + 4 * a * b - b ^ 2 := by nlinarith [mul_pos a0 b0]
      have h2 := mul_nonneg (sub_nonneg.mpr ba) h1
      linarith [show (a - b) * (a ^ 2 + 4 * a * b - b ^ 2) = (b + a) ^ 3 - 8 * a * b ^ 2 by ring]
    rw [e]
    refine q.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
    rw [hb, ha]; exact le_max_right _ _

theorem drawTime_best (κ : ℝ) : drawTime (1 / √κ) κ = 2 * √κ := by
  have e : 1 / √κ * κ = √κ := by rw [one_div_mul_eq_div, Real.div_sqrt]
  rw [drawTime, mul_assoc, e, one_div_one_div, ← two_mul, max_self]

/-! ### The leading term -/

theorem cube_root {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem lead_pos (hκ : 0 < κ) (hε : 0 < ε) : 0 < lead κ ε := by unfold lead; positivity

theorem lead_cube (hκ : 0 < κ) (hε : 0 < ε) : 3 * ε * lead κ ε ^ 3 = κ ^ 2 := by
  have e1 : (κ ^ (2 / 3 : ℝ)) ^ 3 = κ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le]; norm_num
  have h : 24 * ε ≠ 0 := by positivity
  rw [lead, div_pow, mul_pow, e1, cube_root (by positivity), mul_div_assoc', div_eq_iff h]
  ring

/-! ### The upper bound -/

/-- **The best design.** The friction `1/√κ` and the duration `(24 γ ε)^(1/3)` keep the excess below `ε` in every direction, and their price is
the leading term. -/
theorem best_design (hκ : 1 ≤ κ) (hε : 0 < ε) (hγ : γ = 1 / √κ) (hT : T = (24 * γ * ε) ^ (1 / 3 : ℝ)) :
    0 < γ ∧ 0 < T ∧ (∀ lam, 0 < lam → lam ≤ 1 → excess γ T lam ≤ ε) ∧ drawTime γ κ / T = lead κ ε := by
  have k0 : 0 < κ := one_pos.trans_le hκ
  have s0 : 0 < √κ := Real.sqrt_pos.mpr k0
  have g0 : 0 < γ := by rw [hγ]; positivity
  have T0 : 0 < T := by rw [hT]; positivity
  have T3 : T ^ 3 = 24 * γ * ε := by rw [hT]; exact cube_root (by positivity)
  refine ⟨g0, T0, fun lam p0 l1 => ?_, ?_⟩
  · refine (excess_le g0 T0 p0).trans ?_
    rw [T3, div_le_iff₀ (by positivity)]
    have h1 : lam ^ 2 ≤ 1 := pow_le_one₀ p0.le l1
    calc 24 * γ * ε * lam ^ 2 ≤ 24 * γ * ε * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε * (24 * γ) := by ring
  · have e : √κ ^ 2 = κ := Real.sq_sqrt k0.le
    have gs : γ * √κ = 1 := by rw [hγ]; field_simp
    have d : drawTime γ κ = 2 * √κ := by rw [hγ]; exact drawTime_best κ
    have p1 : 0 ≤ drawTime γ κ / T := (div_pos (drawTime_pos g0 k0) T0).le
    refine (pow_left_inj₀ p1 (lead_pos k0 hε).le three_ne_zero).mp (mul_left_cancel₀ (by positivity : 3 * ε ≠ 0) ?_)
    rw [lead_cube k0 hε, div_pow, T3, d, mul_div_assoc', div_eq_iff (by positivity)]
    calc 3 * ε * (2 * √κ) ^ 3 = 24 * ε * (√κ ^ 2 * √κ) := by ring
      _ = 24 * ε * (√κ ^ 2 * √κ) * (γ * √κ) := by rw [gs, mul_one]
      _ = 24 * γ * ε * (√κ ^ 2) ^ 2 := by ring
      _ = κ ^ 2 * (24 * γ * ε) := by rw [e]; ring

variable {s : Set ℝ}

theorem price_bdd (hκ : 0 < κ) (s : Set ℝ) (ε : ℝ) :
    BddBelow {p | ∃ γ T, 0 < γ ∧ 0 < T ∧ (∀ lam ∈ s, excess γ T lam ≤ ε) ∧ p = drawTime γ κ / T} :=
  ⟨0, by rintro p ⟨γ, T, g0, T0, -, rfl⟩; exact (div_pos (drawTime_pos g0 hκ) T0).le⟩

theorem price_le (hκ : 1 ≤ κ) (hs : s ⊆ Set.Ioc 0 1) (hε : 0 < ε) : price s κ ε ≤ lead κ ε := by
  obtain ⟨g0, T0, h, e⟩ := best_design hκ hε rfl rfl
  exact csInf_le (price_bdd (one_pos.trans_le hκ) s ε) ⟨_, _, g0, T0, fun lam hl => h lam (hs hl).1 (hs hl).2, e.symm⟩

/-! ### The lower bound -/

/-- **Every design** with an excess of at most `ε` in the direction with the precision one has almost the price of the leading term. -/
theorem design_ge (hκ : 1 ≤ κ) {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) (hγ : 0 < γ) (T0 : 0 < T) (hE : unitExcess γ T ≤ ε)
    (hε : ε ≤ δ ^ 3 / 1536) : (1 - δ) * κ ^ 2 ≤ 3 * ε * (drawTime γ κ / T) ^ 3 := by
  have k0 : 0 < κ := one_pos.trans_le hκ
  have M0 := drawTime_pos hγ k0
  have δ2 : δ ^ 2 ≤ δ := by nlinarith
  have δ3 : 0 < δ ^ 3 := by positivity
  have δ3' : δ ^ 3 ≤ δ := by nlinarith
  -- short epochs
  have short : T ≤ δ → γ * T ≤ δ → (1 - δ) * κ ^ 2 ≤ 3 * ε * (drawTime γ κ / T) ^ 3 := fun h1 h2 => by
    have h3 : 1 - δ ≤ 1 - γ * T / 5 - T ^ 2 / 30 := by nlinarith
    have h4 : T ^ 3 / (24 * γ) * (1 - δ) ≤ ε := by
      refine le_trans ?_ ((unitExcess_short hγ T0).trans hE)
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    calc (1 - δ) * κ ^ 2 = 3 * (T ^ 3 / (24 * γ) * (1 - δ)) * (8 * γ * κ ^ 2 / T ^ 3) := by field_simp; ring
      _ ≤ 3 * ε * (drawTime γ κ ^ 3 / T ^ 3) := by
        have h5 : 0 ≤ T ^ 3 / (24 * γ) * (1 - δ) := mul_nonneg (by positivity) (by linarith)
        have h6 : 8 * γ * κ ^ 2 / T ^ 3 ≤ drawTime γ κ ^ 3 / T ^ 3 := div_le_div_of_nonneg_right (drawTime_cube hγ k0) (by positivity)
        exact mul_le_mul (by linarith) h6 (by positivity) (by linarith)
      _ = _ := by rw [div_pow]
  rcases le_or_gt γ 1 with g1 | g1
  · rcases le_or_gt T δ with t1 | t1
    · exact short t1 (by nlinarith)
    · -- small friction and long epochs: the excess is too large
      exfalso
      have h1 := (unitExcess_short hγ d0).trans ((unitExcess_mono hγ d0 t1.le).trans hE)
      have h2 : (1 : ℝ) / 2 ≤ 1 - γ * δ / 5 - δ ^ 2 / 30 := by nlinarith
      have h3 : δ ^ 3 / 24 ≤ δ ^ 3 / (24 * γ) := div_le_div_of_nonneg_left δ3.le (by positivity) (by linarith)
      have h4 : δ ^ 3 / 24 * (1 / 2) ≤ δ ^ 3 / (24 * γ) * (1 - γ * δ / 5 - δ ^ 2 / 30) := mul_le_mul h3 h2 (by norm_num) (by positivity)
      linarith
  · rcases le_or_gt (γ * T) δ with t1 | t1
    · exact short (by nlinarith) t1
    · -- large friction and epochs that are long compared with `1/γ`
      rcases le_or_gt T (γ / 2) with t2 | t2
      · have h1 := unitExcess_ge hγ T0 (r := 1 / 2) (by norm_num) fun t ht tT => by
          have h2 : t / γ ≤ 1 / 2 := by rw [div_le_iff₀ hγ]; linarith
          linarith [C_ge_line hγ ht]
        -- `T² δ ≤ 96 γ² ε`
        have h2 : T ^ 2 * δ ≤ 96 * γ ^ 2 * ε := by
          have h3 := h1.trans hE
          rw [div_le_iff₀ (by positivity)] at h3
          have h4 : δ * (1 + γ * T) ≤ 2 * (γ * T) := by nlinarith
          have h5 : T ^ 2 * (δ * (1 + γ * T)) ≤ T ^ 2 * (2 * (γ * T)) := mul_le_mul_of_nonneg_left h4 (by positivity)
          have h6 : T ^ 2 * (2 * (γ * T)) ≤ 96 * γ ^ 2 * ε * (1 + γ * T) := by nlinarith
          have h7 : T ^ 2 * δ * (1 + γ * T) ≤ 96 * γ ^ 2 * ε * (1 + γ * T) := by linarith
          exact le_of_mul_le_mul_right h7 (by positivity)
        have ε0 : 0 < ε := by
          have : 0 < T ^ 2 * δ := by positivity
          by_contra c
          have : 96 * γ ^ 2 * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp c)
          linarith
        obtain ⟨p, hp⟩ : ∃ p, p = drawTime γ κ / T := ⟨_, rfl⟩
        have p0 : 0 < p := by rw [hp]; positivity
        have h3 : 2 * γ * κ ≤ p * T := by
          rw [hp, div_mul_cancel₀ _ T0.ne']; exact le_max_left _ _
        have h4 : κ ^ 2 * δ ≤ 24 * ε * p ^ 2 := by
          have h5 : (2 * γ * κ) ^ 2 ≤ (p * T) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
          have h6 : 4 * γ ^ 2 * (κ ^ 2 * δ) ≤ 4 * γ ^ 2 * (24 * ε * p ^ 2) := by
            calc 4 * γ ^ 2 * (κ ^ 2 * δ) = (2 * γ * κ) ^ 2 * δ := by ring
              _ ≤ (p * T) ^ 2 * δ := mul_le_mul_of_nonneg_right h5 d0.le
              _ = p ^ 2 * (T ^ 2 * δ) := by ring
              _ ≤ p ^ 2 * (96 * γ ^ 2 * ε) := mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = _ := by ring
          exact le_of_mul_le_mul_left h6 (by positivity)
        have h5 : 8 ≤ δ * p := by
          have h6 : δ ≤ 24 * ε * p ^ 2 := le_trans (by nlinarith [one_le_pow₀ hκ (n := 2)]) h4
          have h7 : δ * 64 ≤ δ * (δ * p) ^ 2 := by
            have h8 : 24 * ε * p ^ 2 ≤ 24 * (δ ^ 3 / 1536) * p ^ 2 := by gcongr
            nlinarith
          have h9 : (8 : ℝ) ^ 2 ≤ (δ * p) ^ 2 := by linarith [le_of_mul_le_mul_left h7 d0]
          exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) two_ne_zero).mp h9
        rw [← hp]
        calc (1 - δ) * κ ^ 2 ≤ 1 * κ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ δ * p / 8 * κ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = p / 8 * (κ ^ 2 * δ) := by ring
          _ ≤ p / 8 * (24 * ε * p ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = _ := by ring
      · -- the excess is too large
        exfalso
        have h1 := (unitExcess_ge hγ (half_pos hγ) (r := 1 / 2) (by norm_num) fun t ht tT => by
          have h2 : t / γ ≤ 1 / 2 := by rw [div_le_iff₀ hγ]; linarith
          linarith [C_ge_line hγ ht]).trans ((unitExcess_mono hγ (half_pos hγ) t2.le).trans hE)
        rw [div_le_iff₀ (by positivity)] at h1
        have h2 : ε ≤ 1 / 1536 := by linarith
        have h3 : ε * (24 * γ * (1 + γ * (γ / 2))) ≤ 1 / 1536 * (24 * γ * (1 + γ * (γ / 2))) := mul_le_mul_of_nonneg_right h2 (by positivity)
        have h4 : γ < γ ^ 3 := by nlinarith [mul_pos hγ (sub_pos.mpr g1)]
        nlinarith

/-- **The price of shuffled epochs**, for every condition number `κ ≥ 1` and every tolerance `ε > 0`: at most `2 κ^(2/3) / (24 ε)^(1/3)` passes
through the data for each effective draw, and at least this number times `1 - 12 ε^(1/3)`. The largest eigenvalue is one. -/
theorem price_bounds (hκ : 1 ≤ κ) (hs : s ⊆ Set.Ioc 0 1) (h1 : 1 ∈ s) (hε : 0 < ε) :
    (1 - 12 * ε ^ (1 / 3 : ℝ)) * lead κ ε ≤ price s κ ε ∧ price s κ ε ≤ lead κ ε := by
  have k0 : 0 < κ := one_pos.trans_le hκ
  have L0 := lead_pos k0 hε
  refine ⟨?_, price_le hκ hs hε⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 12 * ε ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have d0 : 0 < δ := by rw [hδ]; positivity
  have d3 : δ ^ 3 = 1728 * ε := by rw [hδ, mul_pow, cube_root hε.le]; norm_num
  rw [← hδ]
  obtain ⟨g0, T0, h0, e0⟩ := best_design hκ hε rfl rfl
  refine le_csInf ⟨_, _, _, g0, T0, fun lam hl => h0 lam (hs hl).1 (hs hl).2, rfl⟩ ?_
  rintro p ⟨γ, T, hγ, hT, h, rfl⟩
  have p0 : 0 < drawTime γ κ / T := div_pos (drawTime_pos hγ k0) hT
  rcases le_or_gt δ 1 with d1 | d1
  · have h2 := design_ge hκ d0 d1 hγ hT (ε := ε) (by rw [← excess_one]; exact h 1 h1) (by rw [d3]; linarith)
    rw [← lead_cube k0 hε] at h2
    have h3 : 3 * ε * ((1 - δ) * lead κ ε) ^ 3 ≤ 3 * ε * (drawTime γ κ / T) ^ 3 := by
      refine le_trans ?_ h2
      have h4 : (1 - δ) ^ 3 ≤ 1 - δ := pow_le_of_le_one (by linarith) (by linarith) three_ne_zero
      calc 3 * ε * ((1 - δ) * lead κ ε) ^ 3 = (1 - δ) ^ 3 * (3 * ε * lead κ ε ^ 3) := by ring
        _ ≤ (1 - δ) * (3 * ε * lead κ ε ^ 3) := mul_le_mul_of_nonneg_right h4 (by positivity)
    exact (pow_le_pow_iff_left₀ (mul_nonneg (by linarith) L0.le) p0.le three_ne_zero).mp (le_of_mul_le_mul_left h3 (by positivity))
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) L0.le) p0.le

/-! ### The limit -/

theorem lead_scale (κ : ℝ) (hε : 0 < ε) : ε ^ (1 / 3 : ℝ) * lead κ ε = 2 * κ ^ (2 / 3 : ℝ) / 24 ^ (1 / 3 : ℝ) := by
  rw [lead, Real.mul_rpow (by norm_num) hε.le]
  have : ε ^ (1 / 3 : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The limit of the price** for a small tolerance: `ε^(1/3) price s κ ε → 2 κ^(2/3) / 24^(1/3)` for every condition number `κ ≥ 1`. -/
theorem price_limit (hκ : 1 ≤ κ) (hs : s ⊆ Set.Ioc 0 1) (h1 : 1 ∈ s) :
    Tendsto (fun ε => ε ^ (1 / 3 : ℝ) * price s κ ε) (𝓝[>] 0) (𝓝 (2 * κ ^ (2 / 3 : ℝ) / 24 ^ (1 / 3 : ℝ))) := by
  have r : Tendsto (fun ε : ℝ => ε ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 / 3) (.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have l := ((r.const_mul 12).const_sub 1).mul_const (2 * κ ^ (2 / 3 : ℝ) / 24 ^ (1 / 3 : ℝ))
  rw [mul_zero, sub_zero, one_mul] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have e0 : 0 < ε := hε
    rw [← lead_scale κ e0, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (price_bounds hκ hs h1 e0).1 (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have e0 : 0 < ε := hε
    rw [← lead_scale κ e0]
    exact mul_le_mul_of_nonneg_left (price_bounds hκ hs h1 e0).2 (by positivity)

end RTS.EpochCost
