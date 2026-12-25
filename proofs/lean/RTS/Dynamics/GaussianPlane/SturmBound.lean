import Mathlib

/-!
# The Sturm bound (paper: `prop:sturm`)
-/

open Real Set Filter Topology

namespace RTS

section Comparison

variable {k : ℝ} {f z z' : ℝ → ℝ}

/-- Along solutions of `z'' + (k² - f) z = 0`, the Wronskian with `v = (2/k) sin (k t)` has
derivative `f z v`. -/
theorem hasDerivAt_wronskian (hk : 0 < k) (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : ∀ t, HasDerivAt z' (-(k ^ 2 - f t) * z t) t) (t : ℝ) :
    HasDerivAt (fun t => z' t * (2 / k * sin (k * t)) - z t * (2 * cos (k * t)))
      (f t * z t * (2 / k * sin (k * t))) t := by
  have hm : HasDerivAt (fun t : ℝ => k * t) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  refine (((hz' t).mul (hm.sin.const_mul (2 / k))).sub
    ((hz t).mul (hm.cos.const_mul 2))).congr_deriv ?_
  field_simp
  ring

theorem v_pos (hk : 0 < k) {t : ℝ} (ht : t ∈ Ioo 0 (π / k)) : 0 < 2 / k * sin (k * t) := by
  have h2 : k * t < π := by have := (lt_div_iff₀ hk).mp ht.2; linarith
  exact mul_pos (by positivity) (sin_pos_of_pos_of_lt_pi (mul_pos hk ht.1) h2)

/-- While `z > 0`, the ratio `z / v` is nondecreasing. -/
theorem ratio_mono (hk : 0 < k) (hf : ∀ t, 0 ≤ f t) (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : ∀ t, HasDerivAt z' (-(k ^ 2 - f t) * z t) t) (h0 : z 0 = 0) {T : ℝ}
    (hT : T ∈ Ioo 0 (π / k)) (hpos : ∀ t ∈ Ioo 0 T, 0 < z t) :
    MonotoneOn (fun t => z t / (2 / k * sin (k * t))) (Ioc 0 T) := by
  have hsub : ∀ {t}, t ∈ Ioc 0 T → t ∈ Ioo 0 (π / k) := fun h => ⟨h.1, h.2.trans_lt hT.2⟩
  have hw : MonotoneOn (fun t => z' t * (2 / k * sin (k * t)) - z t * (2 * cos (k * t)))
      (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hasDerivAt_wronskian hk hz hz' t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_wronskian hk hz hz' t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_wronskian hk hz hz' t).deriv]
    exact mul_nonneg (mul_nonneg (hf t) (hpos t ht).le) (v_pos hk (hsub ⟨ht.1, ht.2.le⟩)).le
  have hw0 : ∀ t ∈ Icc 0 T, 0 ≤ z' t * (2 / k * sin (k * t)) - z t * (2 * cos (k * t)) := by
    intro t ht
    have := hw ⟨le_rfl, hT.1.le⟩ ht ht.1
    simpa [h0] using this
  have hd : ∀ t ∈ Ioc 0 T, HasDerivAt (fun t => z t / (2 / k * sin (k * t)))
      ((z' t * (2 / k * sin (k * t)) - z t * (2 * cos (k * t))) / (2 / k * sin (k * t)) ^ 2) t := by
    intro t ht
    have hm : HasDerivAt (fun t : ℝ => k * t) k t := by
      simpa using (hasDerivAt_id t).const_mul k
    refine ((hz t).div (hm.sin.const_mul (2 / k)) (v_pos hk (hsub ht)).ne').congr_deriv ?_
    congr 2
    field_simp
  refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  have ht := interior_subset ht
  rw [(hd t ht).deriv]
  exact div_nonneg (hw0 t ⟨ht.1.le, ht.2⟩) (sq_nonneg _)

theorem nhdsGT_le_nhdsNE : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 :=
  nhdsWithin_mono 0 fun _ ht => ne_of_gt (Set.mem_Ioi.mp ht)

theorem eventually_pos (hz : ∀ t, HasDerivAt z (z' t) t) (h0 : z 0 = 0) (h1 : z' 0 = 2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < z t := by
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp (hz 0)).mono_left
    nhdsGT_le_nhdsNE
  rw [h1] at h
  filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 2)), self_mem_nhdsWithin]
    with t ht ht0
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at ht
  exact (pos_iff_pos_of_mul_pos ht).mp (inv_pos.mpr ht0)

/-- Sturm comparison: `z ≥ (2/k) sin (k t)` up to the first zero of the comparison solution. -/
theorem sturm_comparison (hk : 0 < k) (hf : ∀ t, 0 ≤ f t) (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : ∀ t, HasDerivAt z' (-(k ^ 2 - f t) * z t) t) (h0 : z 0 = 0) (h1 : z' 0 = 2)
    {t : ℝ} (ht : t ∈ Ioo 0 (π / k)) : 2 / k * sin (k * t) ≤ z t := by
  have hcont : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  obtain ⟨ε, hε, hεz⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_pos hz h0 h1)
  have hε : 0 < ε := hε
  -- `z` has no zero before `π / k`
  have hpos : ∀ s ∈ Ioo 0 (π / k), 0 < z s := by
    intro s hs
    by_contra hneg
    have hneg : z s ≤ 0 := not_lt.mp hneg
    have hεs : ε / 2 ≤ s := by
      by_contra hlt
      exact absurd (hεz ⟨hs.1, by linarith⟩ : 0 < z s) (not_lt.mpr hneg)
    have hcomp : IsCompact (Icc (ε / 2) s ∩ {r | z r ≤ 0}) :=
      isCompact_Icc.inter_right (isClosed_le hcont continuous_const)
    obtain ⟨T, ⟨hTI, hTz⟩, hTmin⟩ := hcomp.exists_isLeast ⟨s, ⟨hεs, le_rfl⟩, hneg⟩
    have hTz : z T ≤ 0 := hTz
    have hT : T ∈ Ioo 0 (π / k) := ⟨by linarith [hTI.1], hTI.2.trans_lt hs.2⟩
    have hp : ∀ r ∈ Ioo 0 T, 0 < z r := by
      intro r hr
      rcases lt_or_ge r (ε / 2) with h | h
      · exact hεz ⟨hr.1, by linarith⟩
      · by_contra hc
        exact absurd (hTmin ⟨⟨h, hr.2.le.trans hTI.2⟩, not_lt.mp hc⟩) (not_le.mpr hr.2)
    have hmono := ratio_mono hk hf hz hz' h0 hT hp
    have hhalf : T / 2 ∈ Ioo 0 T := ⟨by linarith [hT.1], by linarith [hT.1]⟩
    have h3 := hmono ⟨hhalf.1, hhalf.2.le⟩ ⟨hT.1, le_rfl⟩ hhalf.2.le
    have h4 : 0 < z (T / 2) / (2 / k * sin (k * (T / 2))) :=
      div_pos (hp _ hhalf) (v_pos hk ⟨hhalf.1, hhalf.2.trans hT.2⟩)
    have h5 : z T / (2 / k * sin (k * T)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hTz (v_pos hk hT).le
    simp only at h3
    linarith
  -- the ratio tends to one at zero
  have hm : HasDerivAt (fun t : ℝ => 2 / k * sin (k * t)) 2 0 := by
    have hm : HasDerivAt (fun t : ℝ => k * t) k 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul k
    refine (hm.sin.const_mul (2 / k)).congr_deriv ?_
    simp; field_simp
  have hle := nhdsGT_le_nhdsNE
  have l1 := (hasDerivAt_iff_tendsto_slope_zero.mp (hz 0)).mono_left hle
  have l2 := (hasDerivAt_iff_tendsto_slope_zero.mp hm).mono_left hle
  have hlim : Tendsto (fun s => z s / (2 / k * sin (k * s))) (𝓝[>] 0) (𝓝 1) := by
    have := l1.div l2 (by norm_num)
    rw [h1, div_self (by norm_num : (2:ℝ) ≠ 0)] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : (0:ℝ) < s := hs
    simp only [Pi.div_apply, zero_add, h0, sub_zero, smul_eq_mul, mul_zero, sin_zero]
    exact mul_div_mul_left _ _ (inv_ne_zero hs.ne')
  have hmono := ratio_mono hk hf hz hz' h0 ht fun r hr => hpos r ⟨hr.1, hr.2.trans ht.2⟩
  have : 1 ≤ z t / (2 / k * sin (k * t)) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hmono ⟨hs.1, hs.2.le⟩ ⟨ht.1, le_rfl⟩ hs.2.le
  rwa [le_div_iff₀ (v_pos hk ht), one_mul] at this

end Comparison

/-- `prop:sturm`. `(R, q)` solves `eq:Rq`, and `y = ∂R/∂q₀`, `p = ∂q/∂q₀` solve its variational
equations. Then `y ≥ 2/√(3c) · sin (√(3c) t) · e^{c (R_t - R_0)/2} > 0` on `(0, π/√(3c))`. -/
theorem sturm_bound {c : ℝ} (hc : 0 < c) {R q y p : ℝ → ℝ} (hR0 : ∀ t, 0 ≤ R t)
    (hR : ∀ t, HasDerivAt R (2 * q t) t)
    (hq : ∀ t, HasDerivAt q (1 - c * (R t - q t ^ 2)) t)
    (hy : ∀ t, HasDerivAt y (2 * p t) t)
    (hp : ∀ t, HasDerivAt p (-c * y t + 2 * c * q t * p t) t)
    (hy0 : y 0 = 0) (hp0 : p 0 = 1) {t : ℝ} (ht : t ∈ Ioo 0 (π / √(3 * c))) :
    2 / √(3 * c) * sin (√(3 * c) * t) * exp (c * (R t - R 0) / 2) ≤ y t ∧ 0 < y t := by
  have hk : 0 < √(3 * c) := by positivity
  have hk2 : √(3 * c) ^ 2 = 3 * c := sq_sqrt (by positivity)
  have hE : ∀ t, HasDerivAt (fun t => exp (-(c * (R t - R 0) / 2)))
      (exp (-(c * (R t - R 0) / 2)) * (-(c * q t))) t := fun t => by
    refine ((((hR t).sub_const (R 0)).const_mul c).div_const 2).neg.exp.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hz : ∀ t, HasDerivAt (fun t => y t * exp (-(c * (R t - R 0) / 2)))
      ((2 * p t - c * q t * y t) * exp (-(c * (R t - R 0) / 2))) t := fun t => by
    refine ((hy t).mul (hE t)).congr_deriv ?_
    ring
  have hz' : ∀ t, HasDerivAt
      (fun t => (2 * p t - c * q t * y t) * exp (-(c * (R t - R 0) / 2)))
      (-(√(3 * c) ^ 2 - c ^ 2 * R t) * (y t * exp (-(c * (R t - R 0) / 2)))) t := fun t => by
    refine ((((hp t).const_mul 2).sub (((hq t).const_mul c).mul (hy t))).mul (hE t)).congr_deriv ?_
    rw [hk2]
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have h := sturm_comparison hk (f := fun t => c ^ 2 * R t)
    (fun t => mul_nonneg (sq_nonneg _) (hR0 t)) hz hz' (by simp [hy0]) (by simp [hy0, hp0]) ht
  have e : exp (-(c * (R t - R 0) / 2)) * exp (c * (R t - R 0) / 2) = 1 := by
    rw [← exp_add]; simp
  have h' : 2 / √(3 * c) * sin (√(3 * c) * t) * exp (c * (R t - R 0) / 2) ≤ y t := by
    calc _ ≤ y t * exp (-(c * (R t - R 0) / 2)) * exp (c * (R t - R 0) / 2) := by gcongr
      _ = y t := by rw [mul_assoc, e, mul_one]
  exact ⟨h', lt_of_lt_of_le (mul_pos (v_pos hk ht) (exp_pos _)) h'⟩

end RTS
