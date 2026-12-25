import Mathlib

/-!
# Optimal tuning (paper: `prop:tuning`, `thm:energy`(iv), the constant of `prop:penalty`)

For every `p > 0` the function `t ^ p Φ(-t/2)` on `t ≥ 0` has a unique maximizer, the only root of
`2 p Φ(-t/2) = t Φ'(t/2)`. The tuning rule uses `p = 1/2` and the penalty bound uses `p = 2`.
-/

open ProbabilityTheory Real Set Filter Topology MeasureTheory

namespace RTS.Tuning

/-- The standard normal distribution function. -/
noncomputable def Phi (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-- The standard normal density. -/
noncomputable def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

theorem phi_eq (x : ℝ) : phi x = (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := by
  simp [phi, gaussianPDFReal]

theorem phi_pos (x : ℝ) : 0 < phi x := gaussianPDFReal_pos _ _ _ one_ne_zero

theorem phi_neg (x : ℝ) : phi (-x) = phi x := by simp [phi_eq]

theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have e : phi = fun x => (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := funext phi_eq
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg.div_const 2)
    convert this using 1
    simp; ring
  rw [e]
  convert (h1.exp.const_mul (√(2 * π))⁻¹) using 1
  ring

theorem hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have hi : Integrable phi := integrable_gaussianPDFReal 0 1
  have hc : Continuous phi := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_phi x).continuousAt
  have e : ∀ y, Phi y = ∫ x in Iic y, phi x := fun y => by
    rw [Phi, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
    rfl
  have e2 : Phi = fun y => Phi 0 + ∫ x in (0 : ℝ)..y, phi x := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn, e y, e 0]; ring
  rw [e2]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

theorem Phi_strictMono : StrictMono Phi :=
  strictMono_of_deriv_pos fun x => by rw [(hasDerivAt_Phi x).deriv]; exact phi_pos x

theorem Phi_pos (x : ℝ) : 0 < Phi x :=
  (cdf_nonneg _ (x - 1)).trans_lt (Phi_strictMono (by linarith))

/-- The sign of the derivative of `t ^ p Φ(-t/2)`, with `c = 2 p`. -/
noncomputable def G (c t : ℝ) : ℝ := c * Phi (-t / 2) - t * phi (t / 2)

theorem hasDerivAt_Phi_half (t : ℝ) :
    HasDerivAt (fun t => Phi (-t / 2)) (-(phi (t / 2) / 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2) t := (hasDerivAt_id t).neg.div_const 2
  have := (hasDerivAt_Phi (-t / 2)).comp t h1
  rw [show -t / 2 = -(t / 2) by ring, phi_neg] at this
  convert this using 1
  · funext t; simp [Function.comp]
  · ring

theorem hasDerivAt_G (c t : ℝ) :
    HasDerivAt (G c) (phi (t / 2) * (t ^ 2 / 4 - 1 - c / 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have h2 : HasDerivAt (fun t => phi (t / 2)) (-(t / 2) * phi (t / 2) * (1 / 2)) t :=
    (hasDerivAt_phi (t / 2)).comp t h1
  have := ((hasDerivAt_Phi_half t).const_mul c).sub ((hasDerivAt_id' t).mul h2)
  convert this using 1
  · rfl
  · ring

theorem tendsto_G (c : ℝ) : Tendsto (G c) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => -t / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot).atBot_div_const two_pos
  have h2 : Tendsto (fun t => Phi (-t / 2)) atTop (𝓝 0) := (tendsto_cdf_atBot _).comp h1
  have h3 : Tendsto (fun t => t * phi (t / 2)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun t : ℝ => (√(2 * π))⁻¹ * (8 / t)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_mul (√(2 * π))⁻¹
    refine squeeze_zero' ?_ ?_ h4
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact mul_nonneg ht.le (phi_pos _).le
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [phi_eq, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h5 : t ^ 2 / 8 ≤ exp (t ^ 2 / 8) := by linarith [add_one_le_exp (t ^ 2 / 8)]
      rw [show -(t / 2) ^ 2 / 2 = -(t ^ 2 / 8) by ring, exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (exp_pos _) ht]
      nlinarith
  have := (h2.const_mul c).sub h3
  simp only [mul_zero, sub_zero] at this
  exact this

/-- `G c` has exactly one zero on `t ≥ 0` and changes sign there from plus to minus. -/
theorem exists_root {c : ℝ} (hc : 0 < c) :
    ∃ w, 0 < w ∧ G c w = 0 ∧ (∀ t, 0 ≤ t → t < w → 0 < G c t) ∧ ∀ t, w < t → G c t < 0 := by
  set m := √(4 + 2 * c)
  have hm : m ^ 2 = 4 + 2 * c := sq_sqrt (by positivity)
  have m0 : 0 < m := sqrt_pos.mpr (by positivity)
  have hcont : Continuous (G c) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_G c x).continuousAt
  have hanti : StrictAntiOn (G c) (Icc 0 m) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      rw [(hasDerivAt_G c x).deriv]
      exact mul_neg_of_pos_of_neg (phi_pos _) (by nlinarith [hx.1, hx.2])
  have hmono : StrictMonoOn (G c) (Ici m) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn fun x hx => by
      rw [interior_Ici] at hx
      rw [(hasDerivAt_G c x).deriv]
      exact mul_pos (phi_pos _) (by nlinarith [mem_Ioi.mp hx])
  have hneg : ∀ t, m ≤ t → G c t < 0 := fun t ht => by
    have h1 : G c t < G c (t + 1) :=
      hmono (mem_Ici.mpr ht) (mem_Ici.mpr (by linarith)) (by linarith)
    have h2 : G c (t + 1) ≤ 0 := by
      refine ge_of_tendsto (tendsto_G c) ?_
      filter_upwards [eventually_ge_atTop (t + 1)] with s hs
      exact hmono.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hs
    linarith
  have h0 : 0 < G c 0 := by
    have := Phi_pos 0
    simp only [G, neg_zero, zero_div, zero_mul, sub_zero]; positivity
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' m0.le hcont.continuousOn
    ⟨(hneg m le_rfl).le, h0.le⟩
  have w0 : 0 < w := lt_of_le_of_ne hw.1 fun h => by rw [← h] at hw0; linarith
  refine ⟨w, w0, hw0, fun t t0 ht => ?_, fun t ht => ?_⟩
  · rw [← hw0]; exact hanti ⟨t0, ht.le.trans hw.2⟩ hw ht
  · rcases le_total t m with h | h
    · rw [← hw0]; exact hanti hw ⟨w0.le.trans ht.le, h⟩ ht
    · exact hneg t h

/-- `t ^ p Φ(-t/2)` has a unique maximizer on `t ≥ 0`, the root of `2 p Φ(-w/2) = w Φ'(w/2)`. -/
theorem exists_unique_max {p : ℝ} (hp : 0 < p) :
    ∃ w, 0 < w ∧ 2 * p * Phi (-w / 2) = w * phi (w / 2) ∧
      ∀ t, 0 ≤ t → t ≠ w → t ^ p * Phi (-t / 2) < w ^ p * Phi (-w / 2) := by
  obtain ⟨w, w0, hw, hpos, hneg⟩ := exists_root (c := 2 * p) (by positivity)
  refine ⟨w, w0, by unfold G at hw; linarith, ?_⟩
  let F : ℝ → ℝ := fun t => t ^ p * Phi (-t / 2)
  have hd : ∀ t, 0 < t → HasDerivAt F (t ^ (p - 1) / 2 * G (2 * p) t) t := fun t ht => by
    have := (hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).mul (hasDerivAt_Phi_half t)
    convert this using 1
    have : t ^ p = t ^ (p - 1) * t := by rw [← rpow_add_one ht.ne']; congr 1; ring
    rw [this, G]; ring
  have hc : ContinuousOn F (Ici 0) := by
    have : Continuous fun t => Phi (-t / 2) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Phi_half x).continuousAt
    exact ((continuous_id.rpow_const fun _ => Or.inr hp.le).mul this).continuousOn
  have hup : StrictMonoOn F (Icc 0 w) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono Icc_subset_Ici_self) fun x hx => by
      rw [interior_Icc] at hx
      rw [(hd x hx.1).deriv]
      exact mul_pos (div_pos (rpow_pos_of_pos hx.1 _) two_pos) (hpos x hx.1.le hx.2)
  have hdown : StrictAntiOn F (Ici w) :=
    strictAntiOn_of_deriv_neg (convex_Ici _) (hc.mono (Ici_subset_Ici.mpr w0.le)) fun x hx => by
      rw [interior_Ici] at hx
      have x0 : 0 < x := w0.trans hx
      rw [(hd x x0).deriv]
      exact mul_neg_of_pos_of_neg (div_pos (rpow_pos_of_pos x0 _) two_pos) (hneg x hx)
  intro t t0 ht
  rcases lt_or_gt_of_ne ht with h | h
  · exact hup ⟨t0, h.le⟩ ⟨w0.le, le_rfl⟩ h
  · exact hdown (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h

/-- The efficiency `2 (1 - cos ϑ) ℓ p_acc / ϑ` with `p_acc = 2 Φ(-σ_W/2)` and `σ_W² = ℓ⁴ G`. -/
noncomputable def eff (Gv ϑ ℓ : ℝ) : ℝ := 2 * (1 - cos ϑ) * ℓ * (2 * Phi (-√(ℓ ^ 4 * Gv) / 2)) / ϑ

/-- `prop:tuning`: one `w`, the root of `Φ(-w/2) = w Φ'(w/2)`, is optimal for every `G` and `ϑ`.
The maximal efficiency is `2 p* √w (1 - cos ϑ) / (ϑ G^{1/4})`, attained only at `ℓ⁴ = w² / G`. -/
theorem optimal_tuning : ∃ w, 0 < w ∧ Phi (-w / 2) = w * phi (w / 2) ∧
    ∀ Gv ϑ ℓ : ℝ, 0 < Gv → 0 < ϑ → cos ϑ < 1 → 0 < ℓ →
      eff Gv ϑ ℓ ≤ 2 * (2 * Phi (-w / 2)) * √w * (1 - cos ϑ) / (ϑ * √(√Gv)) ∧
      (eff Gv ϑ ℓ = 2 * (2 * Phi (-w / 2)) * √w * (1 - cos ϑ) / (ϑ * √(√Gv)) ↔
        ℓ ^ 4 = w ^ 2 / Gv) := by
  obtain ⟨w, w0, hw, hmax⟩ := exists_unique_max (p := 1 / 2) (by norm_num)
  refine ⟨w, w0, by linarith, fun Gv ϑ ℓ hG hϑ hcos hℓ => ?_⟩
  set s := √(ℓ ^ 4 * Gv) with hs
  have s0 : 0 < s := sqrt_pos.mpr (by positivity)
  have q0 : 0 < √(√Gv) := sqrt_pos.mpr (sqrt_pos.mpr hG)
  have hs' : s = ℓ ^ 2 * √Gv := by
    rw [hs, sqrt_mul (by positivity), show ℓ ^ 4 = (ℓ ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
  have hℓs : ℓ = √s / √(√Gv) := by
    rw [hs', sqrt_mul (by positivity), sqrt_sq hℓ.le]; field_simp
  set A := 4 * (1 - cos ϑ) / (ϑ * √(√Gv))
  have A0 : 0 < A := by have : 0 < 1 - cos ϑ := by linarith
                        positivity
  have e1 : eff Gv ϑ ℓ = A * (s ^ (1 / 2 : ℝ) * Phi (-s / 2)) := by
    rw [eff, ← hs, ← sqrt_eq_rpow]
    conv_lhs => rw [hℓs]
    simp only [A]; field_simp; ring
  have e2 : 2 * (2 * Phi (-w / 2)) * √w * (1 - cos ϑ) / (ϑ * √(√Gv)) =
      A * (w ^ (1 / 2 : ℝ) * Phi (-w / 2)) := by
    rw [← sqrt_eq_rpow]; simp only [A]; field_simp; ring
  have e3 : ℓ ^ 4 = w ^ 2 / Gv ↔ s = w := by
    rw [eq_div_iff hG.ne', ← sqrt_eq_iff_eq_sq (by positivity) w0.le]
  rw [e1, e2, e3]
  by_cases h : s = w
  · simp [h]
  · have := mul_lt_mul_of_pos_left (hmax s s0.le h) A0
    exact ⟨this.le, iff_of_false this.ne h⟩

end RTS.Tuning
