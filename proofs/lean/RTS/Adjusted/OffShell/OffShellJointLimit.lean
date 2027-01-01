import RTS.Adjusted.OffShell.OffShellCompositions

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

open Sampler FlowSteps MixtWord MixtLimit ShelPlane ShelLim ShelFlow ShelSign ShelScale ShelRand ShelList
open GaussianStart (L0)

variable {J : Type*} [Fintype J] {l : J → List Sub}

/-- **The joint limit** for steps with one constant, from the limit for every list (`ShelList.joint`). -/
theorem joint (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) (r θ : ℝ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          unif E {u : Dir E | ε ≤ |en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2 - β * (r ^ 2 - ShelFlow.mt r θ)|} ≤
            ENNReal.ofReal ε := by
  have cm : ContinuousAt (fun s => β * (r ^ 2 - ShelFlow.mt r s)) θ := ((continuousAt_const).sub (dm r θ).continuousAt).const_mul β
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp cm (ε / 2) (half_pos ε0)
  obtain ⟨d₁, d10, D₁, hD₁, H1⟩ := ShelList.joint hl r (show 0 < |θ| + 1 by positivity) (half_pos ε0)
  obtain ⟨d₂, d20, D₂, H2⟩ := ShelList.cod_close θ δ0
  refine ⟨min d₁ (min d₂ 1), by positivity, max D₁ D₂, hD₁.trans (le_max_left _ _), ?_⟩
  intro E _ _ _ _ _ hD K ω x h h0 h1 hx hK
  obtain ⟨hK2, hK3⟩ := le_min_iff.mp (hK.trans (min_le_right _ _))
  have a := H1 E ((le_max_left _ _).trans hD) K ω x h h0 (h1.trans (min_le_left _ _)) (hx.trans (min_le_left _ _))
    (by linarith [(abs_le.mp hK3).2, le_abs_self θ])
  have b := hδ (x := K * (h / √(cod E : ℝ))) (by rw [Real.dist_eq, ← mul_div_assoc]; exact H2 _ ((le_max_right _ _).trans hD) _ hK2)
  rw [Real.dist_eq] at b
  refine (measure_mono fun u hu => ?_).trans (a.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  rw [mem_setOf_eq, kap_one hβ]
  rw [mem_setOf_eq] at hu
  linarith [abs_sub_le (en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2) (β * (r ^ 2 - ShelFlow.mt r (K * (h / √(cod E : ℝ)))))
    (β * (r ^ 2 - ShelFlow.mt r θ))]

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

/-- If `W/h²` is close to `κ ≠ 0` with high probability, the mean of `min 1 (exp (-W))` is close to `min 1 (exp (-h² κ))`. -/
theorem rate_close {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {W : Ω → ℝ} (mW : Measurable W) {κ ε ε' h : ℝ}
    (hκ : κ ≠ 0) (ε0 : 0 < ε) (h0 : 0 < h) (h1 : ε' ≤ ε / 2) (h2 : ε' ≤ |κ| / 2) (h3 : ε' ≤ |κ| * (ε / 2) / 2)
    (a : ν {u | ε' ≤ |W u / h ^ 2 - κ|} ≤ ENNReal.ofReal ε') :
    |(∫⁻ u, ENNReal.ofReal (min 1 (exp (-W u))) ∂ν).toReal - min 1 (exp (-(h ^ 2 * κ)))| ≤ ε := by
  obtain ⟨B, hB⟩ : ∃ B : Set Ω, B = {u | ε' ≤ |W u / h ^ 2 - κ|} := ⟨_, rfl⟩
  have mB : MeasurableSet B := by
    rw [hB]; exact measurableSet_le measurable_const ((mW.div_const _).sub_const _).abs
  rw [← hB] at a
  have a' : ν.real B ≤ ε / 2 := ENNReal.toReal_le_of_le_ofReal (by positivity) (a.trans (ENNReal.ofReal_le_ofReal h1))
  have f1 : ∀ s : ℝ, 0 ≤ min 1 (exp (-s)) ∧ min 1 (exp (-s)) ≤ 1 := fun s => ⟨le_min zero_le_one (exp_pos _).le, min_le_left _ _⟩
  have mf : Measurable fun u => min 1 (exp (-W u)) := measurable_const.min mW.neg.exp
  have int : Integrable (fun u => min 1 (exp (-W u))) ν :=
    Integrable.of_bound mf.aestronglyMeasurable 1 (.of_forall fun u => by rw [Real.norm_of_nonneg (f1 _).1]; exact (f1 _).2)
  have iB : Integrable (fun u => B.indicator (1 : Ω → ℝ) u) ν := (integrable_const (1 : ℝ)).indicator mB
  have pt : ∀ u, |min 1 (exp (-W u)) - min 1 (exp (-(h ^ 2 * κ)))| ≤ ε / 2 + B.indicator 1 u := fun u => by
    by_cases hu : u ∈ B
    · rw [indicator_of_mem hu, Pi.one_apply]
      have p1 := f1 (W u)
      have p2 := f1 (h ^ 2 * κ)
      rw [abs_le]; constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]
    · rw [indicator_of_notMem hu, add_zero]
      rw [hB, mem_setOf_eq, not_le] at hu
      have e : W u = h ^ 2 * (W u / h ^ 2) := by field_simp
      rw [e]
      exact close hκ (half_pos ε0) (hu.trans_le h2) (hu.trans_le h3) h
  rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun u => (f1 (W u)).1) mf.aestronglyMeasurable]
  calc |∫ u, min 1 (exp (-W u)) ∂ν - min 1 (exp (-(h ^ 2 * κ)))|
      = |∫ u, (min 1 (exp (-W u)) - min 1 (exp (-(h ^ 2 * κ)))) ∂ν| := by
        rw [integral_sub int (integrable_const _)]; simp
    _ ≤ ∫ u, |min 1 (exp (-W u)) - min 1 (exp (-(h ^ 2 * κ)))| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ u, (ε / 2 + B.indicator 1 u) ∂ν := integral_mono (int.sub (integrable_const _)).abs ((integrable_const _).add iB) pt
    _ = ε / 2 + ν.real B := by
      rw [integral_add (integrable_const _) iB, integral_indicator_one mB]; simp
    _ ≤ ε := by linarith

/-- A rate close to `min 1 (exp (-h² κ))` with `κ > 0` is small for large `h`. -/
theorem reject_of {κ ε h : ℝ} (hκ : 0 < κ) (ε0 : 0 < ε) (h0 : max 1 (-log (ε / 2) / κ) ≤ h) {p : ℝ≥0∞} (hp : p ≤ 1)
    (a : |p.toReal - min 1 (exp (-(h ^ 2 * κ)))| ≤ ε / 2) : p ≤ ENNReal.ofReal ε := by
  have h1 : 1 ≤ h := (le_max_left _ _).trans h0
  have b : exp (-(h ^ 2 * κ)) ≤ ε / 2 := by
    have c := (le_max_right 1 (-log (ε / 2) / κ)).trans h0
    rw [div_le_iff₀ hκ] at c
    calc exp (-(h ^ 2 * κ)) ≤ exp (log (ε / 2)) := exp_le_exp.mpr (by nlinarith [mul_nonneg hκ.le (by nlinarith : 0 ≤ h ^ 2 - h)])
      _ = ε / 2 := exp_log (by positivity)
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hp)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp a).2, min_le_right 1 (exp (-(h ^ 2 * κ)))])

/-- A rate close to `min 1 (exp (-h² κ))` with `κ < 0` is close to one. -/
theorem accept_of {κ ε h : ℝ} (hκ : κ < 0) (ε0 : 0 < ε) {p : ℝ≥0∞} (hp : p ≤ 1) (a : |p.toReal - min 1 (exp (-(h ^ 2 * κ)))| ≤ ε) :
    1 - ENNReal.ofReal ε ≤ p := by
  rw [min_eq_left (one_le_exp (by nlinarith [sq_nonneg h]))] at a
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ε0.le, ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hp)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp a).1])

/-- **The acceptance rate.** If `κ = β (r² - m(θ))` is not zero, the rate is close to `min 1 (exp (-h² κ))`, uniformly in `h`. -/
theorem formula (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) {r θ : ℝ}
    (hκ : β * (r ^ 2 - ShelFlow.mt r θ) ≠ 0) {ε : ℝ} (ε0 : 0 < ε) : ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          |(rate ((steps l ω).map (scale h)) x).toReal - min 1 (exp (-(h ^ 2 * (β * (r ^ 2 - ShelFlow.mt r θ)))))| ≤ ε := by
  have κ0 := abs_pos.mpr hκ
  obtain ⟨d, d0, D₀, hD₀, H⟩ := joint hl hβ r θ (lt_min (half_pos ε0) (lt_min (half_pos κ0) (half_pos (mul_pos κ0 (half_pos ε0)))))
  refine ⟨d, d0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K ω x h h0 h1 hx hK
  have := FarRate.nontriv (hD₀.trans hD)
  exact rate_close (meas_en _ h x) hκ ε0 h0 (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (H E hD K ω x h h0 h1 hx hK)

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
