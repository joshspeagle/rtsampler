import RTS.Accuracy.Epochs.ExcessBelow

/-!
# The price of shuffled epochs, part 2: the best friction and duration (paper: `eq:epoch-cost`, online appendix: `prop:f-epoch-price`)

The precisions of a normal posterior lie between `1/κ` and `1`. In the direction with the precision `1/κ` the chain without errors needs the time
`2 γ κ` for an effective draw of the position and the time `γ κ + 1/γ` for one of its square (`CostDraws.lean`). `drawTime γ κ` is the larger one.
An epoch takes the time `T` and uses every datum once, so `drawTime γ κ / T` is the number of passes through the data for each effective draw.

Let `s` be the set of the precisions of all directions, that is the set of the eigenvalues of the precision matrix, whose largest element is `1`.
`price s κ ε` is the infimum of `drawTime γ κ / T` over all frictions `γ` and all durations `T` for which the relative excess of the variance is at
most `ε` in every direction. The main theorem `price_bounds` says that for all `κ ≥ 1` and `ε > 0` it lies between
`(1 - (2/5) ε^(1/3) κ^(-1/6)) lead κ ε` and `lead κ ε`, where `lead κ ε = 2 κ^(2/3) / (24 ε)^(1/3)`. The upper bound is reached by the friction
`1/√κ` (`best_design`), and `price_limit` is the limit `ε → 0`. The lower bound comes from the sharper inequality
`κ² ≤ ε (3 P³ + 3 P²/2 + κ P)` for the price `P` (`price_cubic`), which holds because the excess of every design has the lower bound
`EpoExcessBelow.unitExcess_low`.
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

/-- **Every design** with an excess of at most `ε` in the direction with the precision one has a price `p = drawTime γ κ / T` with
`κ² ≤ ε (3 p³ + 3 p² / 2 + κ p)`. For the leading term `lead κ ε` the first summand alone is `κ²`. -/
theorem design_cubic (hκ : 1 ≤ κ) (hγ : 0 < γ) (T0 : 0 < T) (hE : unitExcess γ T ≤ ε) :
    κ ^ 2 ≤ ε * (3 * (drawTime γ κ / T) ^ 3 + 3 / 2 * (drawTime γ κ / T) ^ 2 + κ * (drawTime γ κ / T)) := by
  have k0 : 0 < κ := one_pos.trans_le hκ
  obtain ⟨p, hp⟩ : ∃ p, p = drawTime γ κ / T := ⟨_, rfl⟩
  have hA : drawTime γ κ = p * T := by rw [hp, div_mul_cancel₀ _ T0.ne']
  have p0 : 0 < p := by rw [hp]; exact div_pos (drawTime_pos hγ k0) T0
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + γ * T / 4 + T ^ 2 / 12 := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  -- the lower bound of the excess, and the two lower bounds of the time for a draw
  have h1 : T ^ 3 ≤ 24 * γ * ε * q := by
    have h := EpoExcessBelow.unitExcess_low hγ T0
    rw [← hq, div_le_iff₀ (by positivity)] at h
    calc T ^ 3 ≤ q * unitExcess γ T * (24 * γ) := h
      _ ≤ q * ε * (24 * γ) := by gcongr
      _ = _ := by ring
  have h2 : 8 * γ * κ ^ 2 ≤ p ^ 3 * T ^ 3 := by rw [← mul_pow, ← hA]; exact drawTime_cube hγ k0
  have h3 : 2 * γ * κ ≤ p * T := by rw [← hA]; exact le_max_left _ _
  have e0 : 0 < ε := pos_of_mul_pos_right ((by positivity : 0 < T ^ 3).trans_le (h1.trans (le_of_eq (by ring : _ = 24 * γ * q * ε)))) (by positivity)
  have h4 : κ ^ 2 ≤ 3 * ε * p ^ 3 * q := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 8 * γ)
    calc 8 * γ * κ ^ 2 ≤ p ^ 3 * T ^ 3 := h2
      _ ≤ p ^ 3 * (24 * γ * ε * q) := by gcongr
      _ = _ := by ring
  have h5 : κ * T ^ 2 ≤ 12 * ε * p * q := by
    refine le_of_mul_le_mul_left ?_ T0
    calc T * (κ * T ^ 2) = κ * T ^ 3 := by ring
      _ ≤ κ * (24 * γ * ε * q) := by gcongr
      _ = 2 * γ * κ * (12 * ε * q) := by ring
      _ ≤ p * T * (12 * ε * q) := by gcongr
      _ = _ := by ring
  -- `κ² (q - 1) ≤ ε (3 p² / 2 + κ p) q`
  have h6 : κ ^ 2 * (q - 1) ≤ ε * (3 / 2 * p ^ 2 + κ * p) * q := by
    calc κ ^ 2 * (q - 1) = T * κ * (2 * γ * κ) / 8 + κ ^ 2 * T ^ 2 / 12 := by rw [hq]; ring
      _ ≤ T * κ * (p * T) / 8 + κ ^ 2 * T ^ 2 / 12 := by gcongr
      _ = κ * T ^ 2 * (p / 8 + κ / 12) := by ring
      _ ≤ 12 * ε * p * q * (p / 8 + κ / 12) := by gcongr
      _ = _ := by ring
  rw [← hp]
  refine le_of_mul_le_mul_right ?_ q0
  linarith

theorem price_nonneg (hκ : 0 < κ) (s : Set ℝ) (ε : ℝ) : 0 ≤ price s κ ε :=
  Real.sInf_nonneg (by rintro p ⟨γ, T, g0, T0, -, rfl⟩; exact (div_pos (drawTime_pos g0 hκ) T0).le)

/-- **A lower bound of the price**: `κ² ≤ ε (3 P³ + 3 P² / 2 + κ P)` for `P = price s κ ε`, every condition number `κ ≥ 1` and every tolerance
`ε > 0`. The largest eigenvalue is one. -/
theorem price_cubic (hκ : 1 ≤ κ) (hs : s ⊆ Set.Ioc 0 1) (h1 : 1 ∈ s) (hε : 0 < ε) :
    κ ^ 2 ≤ ε * (3 * price s κ ε ^ 3 + 3 / 2 * price s κ ε ^ 2 + κ * price s κ ε) := by
  obtain ⟨g0, T0, h0, e0⟩ := best_design hκ hε rfl rfl
  have c : IsClosed {p : ℝ | κ ^ 2 ≤ ε * (3 * p ^ 3 + 3 / 2 * p ^ 2 + κ * p)} := isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ c (csInf_mem_closure ⟨_, _, _, g0, T0, fun lam hl => h0 lam (hs hl).1 (hs hl).2, rfl⟩
    (price_bdd (one_pos.trans_le hκ) s ε))
  rintro p ⟨γ, T, hγ, hT, h, rfl⟩
  exact design_cubic hκ hγ hT (by rw [← excess_one]; exact h 1 h1)

/-- **The price of shuffled epochs**, for every condition number `κ ≥ 1` and every tolerance `ε > 0`: at most `2 κ^(2/3) / (24 ε)^(1/3)` passes
through the data for each effective draw, and at least this number times `1 - (2/5) ε^(1/3) κ^(-1/6)`. The largest eigenvalue is one. -/
theorem price_bounds (hκ : 1 ≤ κ) (hs : s ⊆ Set.Ioc 0 1) (h1 : 1 ∈ s) (hε : 0 < ε) :
    (1 - 2 / 5 * (ε ^ (1 / 3 : ℝ) * κ ^ (-(1 / 6) : ℝ))) * lead κ ε ≤ price s κ ε ∧ price s κ ε ≤ lead κ ε := by
  have k0 : 0 < κ := one_pos.trans_le hκ
  have L0 := lead_pos k0 hε
  refine ⟨?_, price_le hκ hs hε⟩
  have P0 := price_nonneg k0 s ε
  have hP := price_cubic hκ hs h1 hε
  obtain ⟨u, hu⟩ : ∃ u, u = ε ^ (1 / 3 : ℝ) * κ ^ (-(1 / 6) : ℝ) := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have r1 : 1 ≤ √κ := Real.one_le_sqrt.mpr hκ
  have r2 : √κ ^ 2 = κ := Real.sq_sqrt k0.le
  have u3 : u ^ 3 * √κ = ε := by
    have e : (κ ^ (-(1 / 6) : ℝ)) ^ 3 * √κ = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul k0.le, Real.sqrt_eq_rpow, ← Real.rpow_add k0]; norm_num
    rw [hu, mul_pow, cube_root hε.le, mul_assoc, e, mul_one]
  rw [← hu]
  generalize price s κ ε = P at *
  -- `(u lead)³ = κ^(3/2) / 3`, so that `√κ ≤ 1.4424 u lead`
  have w : √κ ≤ 14424 / 10000 * (u * lead κ ε) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) three_ne_zero).mp ?_
    have e : √κ * √κ ^ 3 = √κ * (3 * (u * lead κ ε) ^ 3) := by
      calc √κ * √κ ^ 3 = (√κ ^ 2) ^ 2 := by ring
        _ = 3 * (u ^ 3 * √κ) * lead κ ε ^ 3 := by rw [r2, u3, lead_cube k0 hε]
        _ = _ := by ring
    have e' := mul_left_cancel₀ (one_pos.trans_le r1).ne' e
    rw [e', mul_pow (14424 / 10000 : ℝ)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have L3 := lead_cube k0 hε
  generalize lead κ ε = L at *
  by_contra! c
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 - 2 / 5 * u := ⟨_, rfl⟩
  rw [← hθ] at c
  have θ0 : 0 < θ := pos_of_mul_pos_left (P0.trans_lt c) L0.le
  have h2 : ε * (3 * P ^ 3 + 3 / 2 * P ^ 2 + κ * P) < ε * (3 * (θ * L) ^ 3 + 3 / 2 * (θ * L) ^ 2 + κ * (θ * L)) := by gcongr
  have h3 : ε * (3 / 2 * (θ * L) ^ 2) ≤ κ ^ 2 * (7212 / 10000 * u * θ ^ 2) := by
    calc ε * (3 / 2 * (θ * L) ^ 2) ≤ ε * (3 / 2 * (θ * L) ^ 2) * (14424 / 10000 * (u * L)) :=
          le_mul_of_one_le_right (by positivity) (r1.trans w)
      _ = 3 * ε * L ^ 3 * (7212 / 10000 * u * θ ^ 2) := by ring
      _ = _ := by rw [L3]
  have h4 : ε * (κ * (θ * L)) ≤ κ ^ 2 * (694 / 1000 * u ^ 2 * θ) := by
    calc ε * (κ * (θ * L)) ≤ ε * ((14424 / 10000 * (u * L)) ^ 2 * (θ * L)) := by
          rw [← r2]; gcongr
      _ = 3 * ε * L ^ 3 * ((14424 / 10000) ^ 2 / 3 * u ^ 2 * θ) := by ring
      _ ≤ 3 * ε * L ^ 3 * (694 / 1000 * u ^ 2 * θ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_pos (pow_pos u0 2) θ0]
      _ = _ := by rw [L3]
  have h5 : κ ^ 2 * 1 < κ ^ 2 * (θ ^ 3 + 7212 / 10000 * u * θ ^ 2 + 694 / 1000 * u ^ 2 * θ) := by
    linarith [show ε * (3 * (θ * L) ^ 3) = κ ^ 2 * θ ^ 3 by rw [← L3]; ring]
  have h6 := lt_of_mul_lt_mul_left h5 (by positivity)
  have h7 : 0 < 4788 / 10000 - 59704 / 100000 * u + 226208 / 1000000 * u ^ 2 := by nlinarith [sq_nonneg (u - 13197 / 10000)]
  have h8 := mul_pos u0 h7
  rw [hθ] at h6
  linarith [show u * (4788 / 10000 - 59704 / 100000 * u + 226208 / 1000000 * u ^ 2) = 1 - ((1 - 2 / 5 * u) ^ 3 +
    7212 / 10000 * u * (1 - 2 / 5 * u) ^ 2 + 694 / 1000 * u ^ 2 * (1 - 2 / 5 * u)) by ring]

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
  have l := (((r.mul_const (κ ^ (-(1 / 6) : ℝ))).const_mul (2 / 5)).const_sub 1).mul_const (2 * κ ^ (2 / 3 : ℝ) / 24 ^ (1 / 3 : ℝ))
  rw [zero_mul, mul_zero, sub_zero, one_mul] at l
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
