import RTS.Concentration.LimitMap.CleanLimitMap

/-!
# A cycle of period two of the limit map for `h > 2` (paper: `thm:limit-chain`(i))

With `P a = a tanh (a/2)`, a state `(R, Q)` with midpoint radius `a/h` and `h (Q + h/2) = P a` is mapped to `(R, -Q)`. Two
rapidities `a > b` with `P a + P b = h²` and `a² - h² P a = b² - h² P b` give a cycle of period two. They exist for `h > 2`
because `a² - h² P a` decreases through the rapidity of the fixed point.
-/

open Real Filter Topology Set

namespace RTS.LimitTwoCycle

open LimitOrbit

/-- `a tanh (a/2)`, extended to an odd function. -/
noncomputable def P (a : ℝ) : ℝ := |a| * tanh (a / 2)

theorem P_of_nonneg {a : ℝ} (ha : 0 ≤ a) : P a = a * tanh (a / 2) := by rw [P, abs_of_nonneg ha]

theorem P_neg (a : ℝ) : P (-a) = -P a := by rw [P, P, abs_neg, neg_div, tanh_neg]; ring

theorem P_strictMono : StrictMono P := by
  refine strictMono_of_odd_strictMonoOn_nonneg P_neg fun a ha b hb hab => ?_
  have := mono ha hb hab
  simp only at this
  rw [P_of_nonneg ha, P_of_nonneg hb]; linarith

theorem P_continuous : Continuous P := by
  have := continuous_tanh
  unfold P; fun_prop

theorem P_surjective : Function.Surjective P := by
  have pos : ∀ y : ℝ, 0 < y → ∃ a, P a = y := fun y hy => by
    obtain ⟨δ, ⟨d0, hd⟩, -⟩ := exists_unique_rapidity (sqrt_pos.mpr (by positivity : 0 < 2 * y))
    rw [sq_sqrt (by positivity)] at hd
    exact ⟨δ, by rw [P_of_nonneg d0.le]; linarith⟩
  intro y
  rcases lt_trichotomy y 0 with h | h | h
  · obtain ⟨a, ha⟩ := pos (-y) (by linarith)
    exact ⟨-a, by rw [P_neg, ha, neg_neg]⟩
  · exact ⟨0, by simp [P, h]⟩
  · exact pos y h

/-- The inverse of `P`. -/
noncomputable def G : ℝ ≃o ℝ := (P_strictMono.orderIsoOfSurjective P P_surjective).symm

theorem P_G (y : ℝ) : P (G y) = y := P_strictMono.orderIsoOfSurjective_self_symm_apply P P_surjective y
theorem G_P (a : ℝ) : G (P a) = a := P_strictMono.orderIsoOfSurjective_symm_apply_self P P_surjective a

variable {h δ : ℝ}

/-- A state with midpoint rapidity `a` and `h (Q + h/2) = a tanh (a/2)` is mapped to its reflection. -/
theorem flip {a R Q : ℝ} (h0 : 0 < h) (a0 : 0 < a) (hr : rr h R Q = (a / h) ^ 2)
    (hp : h * (Q + h / 2) = a * tanh (a / 2)) : F h (R, Q) = (R, -Q) ∧ Q ^ 2 < R := by
  have hq : √((a / h) ^ 2) = a / h := sqrt_sq (by positivity)
  have ht : pp h Q = √((a / h) ^ 2) * tanh (a / 2) := by rw [hq, pp]; field_simp; linarith
  have he : ee h ((a / h) ^ 2) (pp h Q) = -(Q + h / 2) := by
    rw [ht, ee_tanh (by positivity), hq, show a / 2 - h * (a / h) = -(a / 2) by field_simp; ring, tanh_neg]
    field_simp; linarith
  constructor
  · simp only [F, hr, he]
    refine Prod.ext ?_ ?_ <;> simp only
    · rw [← hr, rr]; ring
    · ring
  · have e1 : R - Q ^ 2 = (a / h) ^ 2 * (1 - tanh (a / 2) ^ 2) := by
      have : pp h Q ^ 2 = (a / h) ^ 2 * tanh (a / 2) ^ 2 := by rw [ht, hq]; ring
      rw [pp] at this; rw [rr] at hr
      linear_combination hr - this
    have e2 : 0 < 1 - tanh (a / 2) ^ 2 := by linarith [tanh_sq_lt_one (a / 2)]
    have : 0 < (a / h) ^ 2 * (1 - tanh (a / 2) ^ 2) := by positivity
    linarith

theorem hasDerivAt_P (d0 : 0 < δ) : HasDerivAt P (tanh (δ / 2) + δ / 2 * (1 - tanh (δ / 2) ^ 2)) δ := by
  have h1 : HasDerivAt (fun a : ℝ => tanh (a / 2)) ((1 - tanh (δ / 2) ^ 2) * (1 / 2)) δ := by
    have hc := (cosh_pos (δ / 2)).ne'
    have i := (hasDerivAt_id' δ).div_const 2
    have := ((hasDerivAt_sinh _).comp δ i).div ((hasDerivAt_cosh _).comp δ i) hc
    simp only [Function.comp_def] at this
    refine (this.congr_of_eventuallyEq (.of_forall fun a => tanh_eq_sinh_div_cosh _)).congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]; field_simp
  have h2 := (hasDerivAt_id' δ).fun_mul h1
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [lt_mem_nhds d0] with a ha using P_of_nonneg ha.le

/-- `thm:limit-chain`(i): for every `h > 2` the limit map has a cycle of period two inside `{Q² < R}`. -/
theorem two_cycle (h2 : 2 < h) :
    ∃ R Q : ℝ, Q ≠ 0 ∧ Q ^ 2 < R ∧ F h (R, Q) = (R, -Q) ∧ F h (R, -Q) = (R, Q) := by
  have h0 : 0 < h := by linarith
  obtain ⟨δ, ⟨d0, hd⟩, -⟩ := exists_unique_rapidity h0
  have ht : 0 < tanh (δ / 2) := tanh_pos (by linarith)
  -- `W a = a² - h² P a` has a negative derivative at `δ`
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun a => a ^ 2 - h ^ 2 * P a := ⟨_, rfl⟩
  have k2 : kap δ < -2 := by
    have := (stable_iff h0 d0 hd).2.2.mpr h2
    rw [J, Matrix.trace_fin_two_of] at this; linarith
  obtain ⟨w', hw', w0⟩ : ∃ w', HasDerivAt W w' δ ∧ w' < 0 := by
    refine ⟨2 * δ - h ^ 2 * (tanh (δ / 2) + δ / 2 * (1 - tanh (δ / 2) ^ 2)), ?_, ?_⟩
    · rw [hW]
      exact ((hasDerivAt_pow 2 δ).congr_deriv (by simp)).fun_sub ((hasDerivAt_P d0).const_mul _)
    · rw [← hd]
      have : 2 * δ - 2 * δ * tanh (δ / 2) * (tanh (δ / 2) + δ / 2 * (1 - tanh (δ / 2) ^ 2)) = δ * (2 + kap δ) := by
        rw [kap]; ring
      rw [this]; exact mul_neg_of_pos_of_neg d0 (by linarith)
  have cW : Continuous W := by rw [hW]; have := P_continuous; fun_prop
  -- so `W` decreases through `δ`
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ, 0 < ρ ∧ ∀ x, |x - δ| < ρ → x ≠ δ → (W x - W δ) / (x - δ) < 0 := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hw').eventually_lt_const w0
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨ρ, ρ0, h1⟩ := h1
    refine ⟨ρ, ρ0, fun x hx hne => ?_⟩
    have := h1 (y := x) (by rwa [dist_eq]) hne
    rwa [slope_def_field] at this
  have Pδ : P δ = h ^ 2 / 2 := by rw [P_of_nonneg d0.le]; linarith
  -- the partner of `b`
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun b => G (h ^ 2 - P b) := ⟨_, rfl⟩
  have cA : Continuous A := by
    rw [hA]; exact G.continuous.comp (continuous_const.sub P_continuous)
  have PA : ∀ b, P (A b) + P b = h ^ 2 := fun b => by rw [hA]; simp only [P_G]; ring
  have Aδ : A δ = δ := by rw [hA]; simp only; rw [Pδ, show h ^ 2 - h ^ 2 / 2 = P δ by rw [Pδ]; ring, G_P]
  have Agt : ∀ b, b < δ → δ < A b := fun b hb => by
    have h1 := P_strictMono hb
    have h2 := PA b
    exact P_strictMono.lt_iff_lt.mp (by linarith)
  -- a point `b₁ < δ` with `W (A b₁) < W b₁`
  obtain ⟨b₁, b1, b2, b3⟩ : ∃ b₁, 0 < b₁ ∧ b₁ < δ ∧ W (A b₁) < W b₁ := by
    have e1 : ∀ᶠ b in 𝓝 δ, |A b - δ| < ρ := by
      have := (cA.tendsto δ).eventually (Metric.ball_mem_nhds _ ρ0)
      filter_upwards [this] with b hb
      have hb : dist (A b) (A δ) < ρ := hb
      rwa [Aδ, dist_eq] at hb
    have e2 : ∀ᶠ b in 𝓝 δ, |b - δ| < ρ := by
      filter_upwards [Metric.ball_mem_nhds δ ρ0] with b hb
      have hb : dist b δ < ρ := hb
      rwa [dist_eq] at hb
    have e3 := (e1.and (e2.and (lt_mem_nhds d0))).filter_mono (nhdsWithin_le_nhds (s := Iio δ))
    obtain ⟨b, ⟨i1, i2, i3⟩, i4⟩ := (e3.and self_mem_nhdsWithin).exists
    have i4 : b < δ := i4
    have j1 := hρ _ i1 (Agt b i4).ne'
    have j2 := hρ _ i2 i4.ne
    rw [div_neg_iff] at j1 j2
    have l1 := Agt b i4
    refine ⟨b, i3, i4, ?_⟩
    rcases j1 with ⟨-, j1⟩ | ⟨j1, -⟩
    · linarith
    · rcases j2 with ⟨j2, -⟩ | ⟨-, j2⟩
      · linarith
      · linarith
  -- at `b = 0` the order is reversed
  have z0 : W 0 < W (A 0) := by
    have P0 : P 0 = 0 := by simp [P]
    have PA0 : P (A 0) = h ^ 2 := by have := PA 0; rwa [P0, add_zero] at this
    have A0 : 0 < A 0 := d0.trans (Agt 0 d0)
    have l1 : h ^ 2 < A 0 := by
      have h1 := (abs_lt.mp (abs_tanh_lt_one (A 0 / 2))).2
      rw [← PA0, P_of_nonneg A0.le]; exact mul_lt_of_lt_one_right A0 h1
    simp only [hW]
    rw [PA0, P0]
    nlinarith [sq_nonneg h]
  -- the intermediate value theorem
  obtain ⟨b, ⟨hb0, hb1⟩, hb⟩ := intermediate_value_Ioo' b1.le
    (f := fun b => W (A b) - W b) ((cW.comp cA).sub cW).continuousOn
    (show (0 : ℝ) ∈ Ioo (W (A b₁) - W b₁) (W (A 0) - W 0) from ⟨by linarith, by linarith⟩)
  have hb : W (A b) - W b = 0 := hb
  have hbδ : b < δ := hb1.trans b2
  obtain ⟨a, ha⟩ : ∃ a, a = A b := ⟨_, rfl⟩
  have ab : δ < a := by rw [ha]; exact Agt b hbδ
  have a0 : 0 < a := d0.trans ab
  have e1 := PA b
  rw [← ha] at e1 hb
  rw [hW] at hb
  simp only at hb
  have pa := P_of_nonneg a0.le
  have pb := P_of_nonneg hb0.le
  generalize P a = pA at *
  generalize P b = pB at *
  have hne : pB < pA := by
    have : b ^ 2 < a ^ 2 := by nlinarith
    have : h ^ 2 * (pA - pB) = a ^ 2 - b ^ 2 := by linarith
    have : 0 < h ^ 2 * (pA - pB) := by linarith
    have := pos_of_mul_pos_right this (by positivity)
    linarith
  -- the cycle
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (pA - pB) / (2 * h) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (a ^ 2 + b ^ 2) / (2 * h ^ 2) - h ^ 2 / 4 := ⟨_, rfl⟩
  have hQ' : 2 * h * Q = pA - pB := by rw [hQ]; field_simp
  have f1 := flip (R := R) (Q := Q) h0 a0 (by
    have : h ^ 2 * (pA - pB) = a ^ 2 - b ^ 2 := by linarith
    rw [rr, hR]
    have : h * Q = (a ^ 2 - b ^ 2) / (2 * h ^ 2) := by
      rw [← this]; field_simp; linarith
    rw [this]; field_simp; ring) (by rw [← pa]; linarith)
  have f2 := flip (R := R) (Q := -Q) h0 hb0 (by
    have : h ^ 2 * (pA - pB) = a ^ 2 - b ^ 2 := by linarith
    rw [rr, hR]
    have : h * -Q = -((a ^ 2 - b ^ 2) / (2 * h ^ 2)) := by
      rw [← this]; field_simp; linarith
    rw [this]; field_simp; ring) (by rw [← pb]; linarith)
  rw [neg_neg] at f2
  refine ⟨R, Q, ?_, f1.2, f1.1, f2.1⟩
  rw [hQ]; exact div_ne_zero (by linarith) (by positivity)

end RTS.LimitTwoCycle
