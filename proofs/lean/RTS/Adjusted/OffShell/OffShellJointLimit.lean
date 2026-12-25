import RTS.Adjusted.OffShell.OffShellSmallSteps

/-!
# The joint limit of small steps and high dimension (paper: `prop:off-shell`(iii))

All steps are palindromic compositions with nonnegative arcs and with the same constant `β₂ = β`, in any order, and
`κ = β (r² - m(θ))`.

* `joint`: if `D → ∞`, `h/√D → 0`, `K h/√D → θ` and `|x|/√D → r`, then `W/h² → κ` in probability.
* `formula`: if `κ ≠ 0`, the acceptance rate differs from `min 1 (exp (-h² κ))` by at most `ε` in this limit, uniformly in `h`.
* `quarter`: with `h² = ℓ² √D (1 + o(1))`, `W/√D → ℓ² κ` in probability.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelJoint

open Sampler FlowSteps MixtWord MixtLimit ShelPlane ShelLim ShelFlow ShelSign ShelScale
open GaussianStart (L0)

variable {J : Type*} [Fintype J] {l : J → List Sub}

/-- **The joint limit.** -/
theorem joint (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) (r θ : ℝ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          unif E {u : Dir E | ε ≤ |en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2 - β * (r ^ 2 - ShelFlow.mt r θ)|} ≤
            ENNReal.ofReal ε := by
  obtain ⟨d, d0, d1, H⟩ := near hl hβ r θ ε0
  have B0 : 0 < |r| + |θ| + 1 := by positivity
  have ev1 := ratio.eventually (Metric.ball_mem_nhds 1 (show 0 < min 1 (d / (4 * (|r| + |θ| + 1))) by positivity))
  have ev2 : ∀ᶠ D : ℕ in atTop, 1 / (d ^ 2 * ε) ≤ (D : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp (ev1.and ev2)
  refine ⟨d / 8, by positivity, max D₀ 2, le_max_right _ _, ?_⟩
  intro E _ _ _ _ _ hD K ω x h h0 h1 hx hK
  have hD2 : 2 ≤ Module.finrank ℝ E := (le_max_right _ _).trans hD
  haveI := FarRate.nontriv hD2
  have n0 := FarRate.cod_pos hD2
  obtain ⟨q1, q2⟩ := hD₀ _ ((le_max_left _ _).trans hD)
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = √(Module.finrank ℝ E : ℝ) / √(cod E : ℝ) := ⟨_, rfl⟩
  have q1' : |κ - 1| < min 1 (d / (4 * (|r| + |θ| + 1))) := by rw [hκ]; exact q1
  have k1 : |κ - 1| < 1 := q1'.trans_le (min_le_left _ _)
  have k2 : |κ - 1| * (|r| + |θ| + 1) < d / 4 := by
    have := q1'.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have sD : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
  have sn : 0 < √(cod E : ℝ) := sqrt_pos.mpr n0
  have k3 : |κ| ≤ 2 := by have := abs_lt.mp k1; rw [abs_le]; constructor <;> linarith
  have cl : ∀ a b : ℝ, |a| ≤ |r| + |θ| → |b / √(Module.finrank ℝ E : ℝ) - a| ≤ d / 8 → |b / √(cod E : ℝ) - a| < d := by
    intro a b ha hb
    have e : b / √(cod E : ℝ) - a = (b / √(Module.finrank ℝ E : ℝ) - a) * κ + a * (κ - 1) := by rw [hκ]; field_simp; ring
    rw [e]
    calc _ ≤ |(b / √(Module.finrank ℝ E : ℝ) - a) * κ| + |a * (κ - 1)| := abs_add_le _ _
      _ ≤ d / 8 * 2 + (|r| + |θ| + 1) * |κ - 1| := by
        rw [abs_mul, abs_mul]
        gcongr
        linarith
      _ < d := by linarith
  have c1 := cl r ‖x‖ (by linarith [abs_nonneg θ]) hx
  have c2 := cl θ (K * h) (by linarith [abs_nonneg r]) hK
  have t0 : 0 < h / √(cod E : ℝ) := by positivity
  have c3 : h / √(cod E : ℝ) < d := by
    have e : h / √(cod E : ℝ) = h / √(Module.finrank ℝ E : ℝ) * κ := by rw [hκ]; field_simp
    have : κ ≤ 2 := (le_abs_self _).trans k3
    rw [e]
    calc _ ≤ d / 8 * 2 := mul_le_mul h1 this (by rw [hκ]; positivity) (by positivity)
      _ < d := by linarith
  -- the comparison with the plane
  have key : ∀ (u : Dir E) (q : ℝ), |q| < d → ⟪x, (u : E)⟫ = ‖x‖ * q →
      |en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2 - β * (r ^ 2 - ShelFlow.mt r θ)| < ε := by
    intro u q hq hxu
    have p := plane n0 cod_P2 (steps l ω) h (x, u) (ps (‖x‖ / √(cod E : ℝ)) q)
      (by rw [ps_norm, div_pow, sq_sqrt n0.le]) (by rw [ps_inner _ (hq.le.trans d1), hxu]; ring)
    have e : en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2 =
        en L0 ((steps l ω).map (scale (h / √(cod E : ℝ)))) (ps (‖x‖ / √(cod E : ℝ)) q) / (h / √(cod E : ℝ)) ^ 2 := by
      rw [p, div_pow, sq_sqrt n0.le]; field_simp
    rw [e]
    exact H K ω _ _ q t0 c3 c1 hq (by rw [← mul_div_assoc]; exact c2)
  rcases eq_or_ne x 0 with rfl | hx0
  · have : {u : Dir E | ε ≤ |en L0 ((steps l ω).map (scale h)) ((0 : E), u) / h ^ 2 - β * (r ^ 2 - ShelFlow.mt r θ)|} = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      exact absurd (key u 0 (by simpa using d0) (by simp)) (not_lt.mpr hu)
    rw [this, measure_empty]; exact zero_le
  · have xp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have he : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ xp.ne']
    refine le_trans (measure_mono fun u hu => ?_) ((cheb he d0).trans (ENNReal.ofReal_le_ofReal ?_))
    · by_contra hc
      have hc' : |⟪(u : E), ‖x‖⁻¹ • x⟫| < d := not_le.mp hc
      refine absurd (key u _ hc' ?_) (not_lt.mpr hu)
      rw [inner_smul_right, real_inner_comm]; field_simp
    · rw [div_le_iff₀ (by positivity)] at q2 ⊢
      linarith

/-- `min 1 (exp (-s))` for `s = h² κ'` with `κ'` close to `κ ≠ 0`, uniformly in `h`. -/
theorem close {κ κ' ε : ℝ} (hκ : κ ≠ 0) (ε0 : 0 < ε) (hc : |κ' - κ| < |κ| / 2) (hc' : |κ' - κ| < |κ| * ε / 2) (h : ℝ) :
    |min 1 (exp (-(h ^ 2 * κ'))) - min 1 (exp (-(h ^ 2 * κ)))| ≤ ε := by
  have h2 : 0 ≤ h ^ 2 := sq_nonneg h
  rcases lt_or_gt_of_ne hκ with k | k
  · rw [abs_of_neg k] at hc
    have k' : κ' < 0 := by have := (abs_lt.mp hc).2; linarith
    rw [min_eq_left (one_le_exp (by nlinarith)), min_eq_left (one_le_exp (by nlinarith)), sub_self, abs_zero]
    exact ε0.le
  · rw [abs_of_pos k] at hc hc'
    have k' : κ / 2 < κ' := by have := (abs_lt.mp hc).1; linarith
    rw [min_eq_right (exp_le_one_iff.mpr (by nlinarith)), min_eq_right (exp_le_one_iff.mpr (by nlinarith))]
    -- the mean value bound on `[h² κ/2, ∞)`
    have b : ∀ s ∈ Ici (h ^ 2 * (κ / 2)), ‖-exp (-s)‖ ≤ exp (-(h ^ 2 * (κ / 2))) := fun s hs => by
      rw [norm_neg, Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr (neg_le_neg hs)
    have dv : ∀ s ∈ Ici (h ^ 2 * (κ / 2)), HasDerivWithinAt (fun s => exp (-s)) (-exp (-s)) (Ici (h ^ 2 * (κ / 2))) s := fun s _ => by
      have := ((hasDerivAt_id s).neg).exp
      simpa using this.hasDerivWithinAt
    have := (convex_Ici (h ^ 2 * (κ / 2))).norm_image_sub_le_of_norm_hasDerivWithin_le dv b
      (show h ^ 2 * κ ∈ _ from mul_le_mul_of_nonneg_left (by linarith) h2)
      (show h ^ 2 * κ' ∈ _ from mul_le_mul_of_nonneg_left k'.le h2)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg h2] at this
    refine this.trans ?_
    have e1 : h ^ 2 * (κ / 2) * exp (-(h ^ 2 * (κ / 2))) ≤ 1 := by
      have a := add_one_le_exp (h ^ 2 * (κ / 2))
      have c := exp_pos (-(h ^ 2 * (κ / 2)))
      calc _ ≤ exp (h ^ 2 * (κ / 2)) * exp (-(h ^ 2 * (κ / 2))) := by gcongr; linarith
        _ = 1 := by rw [← exp_add]; simp
    have c := exp_pos (-(h ^ 2 * (κ / 2)))
    calc exp (-(h ^ 2 * (κ / 2))) * (h ^ 2 * |κ' - κ|) ≤ exp (-(h ^ 2 * (κ / 2))) * (h ^ 2 * (κ * ε / 2)) := by gcongr
      _ = h ^ 2 * (κ / 2) * exp (-(h ^ 2 * (κ / 2))) * ε := by ring
      _ ≤ 1 * ε := by gcongr
      _ = ε := one_mul _

/-- The acceptance rate as an integral of real numbers. -/
theorem rate_real {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : List Sub) (h : ℝ) (x : E) :
    (rate (T.map (scale h)) x).toReal = ∫ u, min 1 (exp (-en L0 (T.map (scale h)) (x, u))) ∂unif E := by
  have m : Measurable fun u : Dir E => min 1 (exp (-en L0 (T.map (scale h)) (x, u))) := measurable_const.min (meas_en T h x).neg.exp
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall fun u => le_min zero_le_one (exp_pos _).le) m.aestronglyMeasurable).symm

/-- **The acceptance rate.** If `κ = β (r² - m(θ))` is not zero, the rate is close to `min 1 (exp (-h² κ))`, uniformly in `h`. -/
theorem formula (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) {r θ : ℝ}
    (hκ : β * (r ^ 2 - ShelFlow.mt r θ) ≠ 0) {ε : ℝ} (ε0 : 0 < ε) : ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          |(rate ((steps l ω).map (scale h)) x).toReal - min 1 (exp (-(h ^ 2 * (β * (r ^ 2 - ShelFlow.mt r θ)))))| ≤ ε := by
  obtain ⟨κ, hk⟩ : ∃ κ, κ = β * (r ^ 2 - ShelFlow.mt r θ) := ⟨_, rfl⟩
  rw [← hk] at hκ
  have κ0 : 0 < |κ| := abs_pos.mpr hκ
  obtain ⟨d, d0, D₀, hD₀, H⟩ := joint hl hβ r θ (show 0 < min (ε / 2) (min (|κ| / 2) (|κ| * (ε / 2) / 2)) by positivity)
  refine ⟨d, d0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K ω x h h0 h1 hx hK
  haveI := FarRate.nontriv (hD₀.trans hD)
  have a := H E hD K ω x h h0 h1 hx hK
  rw [← hk] at a ⊢
  obtain ⟨ε', he⟩ : ∃ ε', ε' = min (ε / 2) (min (|κ| / 2) (|κ| * (ε / 2) / 2)) := ⟨_, rfl⟩
  rw [← he] at a
  obtain ⟨B, hB⟩ : ∃ B : Set (Dir E), B = {u : Dir E | ε' ≤ |en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2 - κ|} := ⟨_, rfl⟩
  have mB : MeasurableSet B := by
    rw [hB]; exact measurableSet_le measurable_const (((meas_en _ h x).div_const _).sub_const _).abs
  rw [← hB] at a
  have a' : (unif E).real B ≤ ε / 2 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (a.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [he]; exact min_le_left _ _
  have f1 : ∀ s : ℝ, 0 ≤ min 1 (exp (-s)) ∧ min 1 (exp (-s)) ≤ 1 := fun s => ⟨le_min zero_le_one (exp_pos _).le, min_le_left _ _⟩
  have mf : Measurable fun u : Dir E => min 1 (exp (-en L0 ((steps l ω).map (scale h)) (x, u))) :=
    measurable_const.min (meas_en _ h x).neg.exp
  have int : Integrable (fun u : Dir E => min 1 (exp (-en L0 ((steps l ω).map (scale h)) (x, u)))) (unif E) :=
    Integrable.of_bound mf.aestronglyMeasurable 1 (.of_forall fun u => by
      rw [Real.norm_of_nonneg (f1 _).1]; exact (f1 _).2)
  have iB : Integrable (fun u : Dir E => B.indicator (1 : Dir E → ℝ) u) (unif E) := (integrable_const (1 : ℝ)).indicator mB
  have pt : ∀ u : Dir E, |min 1 (exp (-en L0 ((steps l ω).map (scale h)) (x, u))) - min 1 (exp (-(h ^ 2 * κ)))| ≤
      ε / 2 + B.indicator 1 u := fun u => by
    by_cases hu : u ∈ B
    · rw [indicator_of_mem hu, Pi.one_apply]
      have p1 := f1 (en L0 ((steps l ω).map (scale h)) (x, u))
      have p2 := f1 (h ^ 2 * κ)
      rw [abs_le]; constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]
    · rw [indicator_of_notMem hu, add_zero]
      rw [hB, mem_setOf_eq, not_le] at hu
      have e : en L0 ((steps l ω).map (scale h)) (x, u) = h ^ 2 * (en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2) := by field_simp
      rw [e]
      exact close hκ (half_pos ε0) (hu.trans_le (by rw [he]; exact (min_le_right _ _).trans (min_le_left _ _)))
        (hu.trans_le (by rw [he]; exact (min_le_right _ _).trans (min_le_right _ _))) h
  rw [rate_real]
  calc |∫ u, min 1 (exp (-en L0 ((steps l ω).map (scale h)) (x, u))) ∂unif E - min 1 (exp (-(h ^ 2 * κ)))|
      = |∫ u, (min 1 (exp (-en L0 ((steps l ω).map (scale h)) (x, u))) - min 1 (exp (-(h ^ 2 * κ)))) ∂unif E| := by
        rw [integral_sub int (integrable_const _)]; simp
    _ ≤ ∫ u, |min 1 (exp (-en L0 ((steps l ω).map (scale h)) (x, u))) - min 1 (exp (-(h ^ 2 * κ)))| ∂unif E := abs_integral_le_integral_abs
    _ ≤ ∫ u, (ε / 2 + B.indicator 1 u) ∂unif E := by
      exact integral_mono (int.sub (integrable_const _)).abs ((integrable_const _).add iB) pt
    _ = ε / 2 + (unif E).real B := by
      rw [integral_add (integrable_const _) iB, integral_indicator_one mB]; simp
    _ ≤ ε := by linarith

/-- **Steps of the order `D^{1/4}`**: if `h²/√D` is close to `ℓ²`, then `W/√D` is close to `ℓ² β (r² - m(θ))`. -/
theorem quarter (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) (r θ ℓ : ℝ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (x : E) (h : ℝ), 0 < h →
        |h ^ 2 / √(Module.finrank ℝ E : ℝ) - ℓ ^ 2| ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          unif E {u : Dir E | ε ≤ |en L0 ((steps l ω).map (scale h)) (x, u) / √(Module.finrank ℝ E : ℝ) -
            ℓ ^ 2 * (β * (r ^ 2 - ShelFlow.mt r θ))|} ≤ ENNReal.ofReal ε := by
  obtain ⟨κ, hk⟩ : ∃ κ, κ = β * (r ^ 2 - ShelFlow.mt r θ) := ⟨_, rfl⟩
  obtain ⟨ε', he⟩ : ∃ ε', ε' = min ε (ε / (2 * (ℓ ^ 2 + 1))) := ⟨_, rfl⟩
  have e0 : 0 < ε' := by rw [he]; positivity
  obtain ⟨d, d0, D₀, hD₀, H⟩ := joint hl hβ r θ e0
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually_ge_atTop (((ℓ ^ 2 + 1) / d ^ 2) ^ 2))
  refine ⟨min d (min 1 (ε / (2 * (|κ| + 1)))), by positivity, max D₀ (max D₁ 1), hD₀.trans (le_max_left _ _), ?_⟩
  intro E _ _ _ _ _ hD K ω x h h0 h1 hx hK
  have D1 : ((ℓ ^ 2 + 1) / d ^ 2) ^ 2 ≤ (Module.finrank ℝ E : ℝ) :=
    hD₁ _ ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast (Nat.one_pos.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans hD)))
  obtain ⟨s, hs⟩ : ∃ s, s = √(Module.finrank ℝ E : ℝ) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact sqrt_pos.mpr D0
  have s1 : (ℓ ^ 2 + 1) / d ^ 2 ≤ s := by rw [hs]; exact le_sqrt_of_sq_le D1
  rw [← hs] at h1 hx hK ⊢
  have h3 : h ^ 2 / s ≤ ℓ ^ 2 + 1 := by
    have := (abs_le.mp h1).2
    linarith [(min_le_right d (min 1 (ε / (2 * (|κ| + 1))))).trans (min_le_left _ _)]
  have h2 : h / s ≤ d := by
    rw [div_le_iff₀ (by positivity)] at s1 h3
    have : h ^ 2 ≤ (d * s) ^ 2 := by nlinarith
    rw [div_le_iff₀ s0]
    exact le_of_sq_le_sq this (by positivity)
  have a := H E ((le_max_left _ _).trans hD) K ω x h h0 (by rw [← hs]; exact h2) (by rw [← hs]; exact hx.trans (min_le_left _ _))
    (by rw [← hs]; exact hK.trans (min_le_left _ _))
  rw [← hk] at a ⊢
  refine le_trans (measure_mono fun u hu => ?_) (a.trans (ENNReal.ofReal_le_ofReal (by rw [he]; exact min_le_left _ _)))
  rw [mem_setOf_eq] at hu ⊢
  by_contra hc
  rw [not_le] at hc
  refine absurd hu (not_le.mpr ?_)
  have h4 : 0 ≤ h ^ 2 / s := by positivity
  have e : en L0 ((steps l ω).map (scale h)) (x, u) / s - ℓ ^ 2 * κ =
      h ^ 2 / s * (en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2 - κ) + (h ^ 2 / s - ℓ ^ 2) * κ := by field_simp; ring
  rw [e]
  have b1 : |h ^ 2 / s * (en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2 - κ)| < ε / 2 := by
    rw [abs_mul, abs_of_nonneg h4]
    have p : 0 < ℓ ^ 2 + 1 := by positivity
    calc _ ≤ (ℓ ^ 2 + 1) * |en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2 - κ| := by gcongr
      _ < (ℓ ^ 2 + 1) * ε' := by gcongr
      _ ≤ (ℓ ^ 2 + 1) * (ε / (2 * (ℓ ^ 2 + 1))) := by gcongr; rw [he]; exact min_le_right _ _
      _ = ε / 2 := by field_simp
  have b2 : |(h ^ 2 / s - ℓ ^ 2) * κ| ≤ ε / 2 := by
    rw [abs_mul]
    calc _ ≤ ε / (2 * (|κ| + 1)) * (|κ| + 1) := by
          gcongr
          · exact h1.trans ((min_le_right _ _).trans (min_le_right _ _))
          · linarith
      _ = ε / 2 := by field_simp
  exact (abs_add_le _ _).trans_lt (by linarith)

end RTS.ShelJoint
