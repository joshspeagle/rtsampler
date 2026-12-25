import RTS.HighDim.Recurrence.RadialMotionPeriodic

/-!
# Half waves of the radial motion (paper: `res:recurrence`)

`R' = 2q`, `q' = a`, and `a` decreases with `R`. Between two consecutive zeros of `q`, at a distance `L`, the function `|q|` is
concave, so `L |q| ≤ R₊ - R₋` (`half_wave`), and `R ≥ R₊/2` for at least a quarter of the time. For a motion with the least
period `T` this gives `T² q² ≤ 128 ∫₀¹ R(sT)² ds` at every point (`Wave.bound`).
-/

open MeasureTheory Real Set Filter
open scoped Topology

namespace RTS.LargeWave

open LargePeriod

variable {R q a : ℝ → ℝ}

theorem half_wave (dR : ∀ t, HasDerivAt R (2 * q t) t) (dq : ∀ t, HasDerivAt q (a t) t) (mono : ∀ s t, R s ≤ R t → a t ≤ a s)
    (R0 : ∀ t, 0 ≤ R t) {t₀ t₁ : ℝ} (h : t₀ < t₁) (q0 : q t₀ = 0) (q1 : q t₁ = 0) (pos : ∀ t ∈ Ioo t₀ t₁, 0 < q t) :
    (∀ t ∈ Icc t₀ t₁, (t₁ - t₀) * q t ≤ R t₁ - R t₀) ∧ ∀ t ∈ Icc (t₁ - (t₁ - t₀) / 4) t₁, R t₁ / 2 ≤ R t := by
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (dq t).continuousAt
  have cR : Continuous R := continuous_iff_continuousAt.mpr fun t => (dR t).continuousAt
  have q' : ∀ t ∈ Icc t₀ t₁, 0 ≤ q t := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · exact q0.ge
    · rcases eq_or_lt_of_le ht.2 with rfl | h2
      · exact q1.ge
      · exact (pos t ⟨h1, h2⟩).le
  have mR : MonotoneOn R (Icc t₀ t₁) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) cR.continuousOn
    (fun t _ => (dR t).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [interior_Icc] at ht
      rw [(dR t).deriv]; have := pos t ht; positivity
  have conc : ConcaveOn ℝ (Icc t₀ t₁) q := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) cq.continuousOn
      (fun t _ => (dq t).differentiableAt.differentiableWithinAt) fun s hs t ht hst => ?_
    rw [interior_Icc] at hs ht
    rw [(dq s).deriv, (dq t).deriv]
    exact mono _ _ (mR (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hst)
  have m0 : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr h.le
  have m1 : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.mpr h.le
  have key : ∀ s ∈ Icc t₀ t₁, (t₁ - t₀) * q s ≤ R t₁ - R t₀ := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · rw [q0, mul_zero, sub_nonneg]; exact mR m0 m1 h.le
    rcases eq_or_lt_of_le hs.2 with rfl | h2
    · rw [q1, mul_zero, sub_nonneg]; exact mR m0 m1 h.le
    have l1 : 0 < s - t₀ := by linarith
    have l2 : 0 < t₁ - s := by linarith
    -- the chord from the left end
    have a1 : q s * (s - t₀) ≤ R s - R t₀ := by
      have d : ∀ t, HasDerivAt (fun t => R t - q s / (s - t₀) * (t - t₀) ^ 2) (2 * q t - q s / (s - t₀) * (2 * (t - t₀))) t :=
          fun t => by
        have := (dR t).sub ((((hasDerivAt_id' t).sub_const t₀).pow 2).const_mul (q s / (s - t₀)))
        refine this.congr_deriv ?_
        push_cast; ring
      have m : MonotoneOn (fun t => R t - q s / (s - t₀) * (t - t₀) ^ 2) (Icc t₀ s) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _) (continuous_iff_continuousAt.mpr fun t => (d t).continuousAt).continuousOn
          (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => by
            rw [interior_Icc] at ht
            rw [(d t).deriv]
            have u0 : 0 ≤ (s - t) / (s - t₀) := div_nonneg (by linarith [ht.2]) l1.le
            have u1 : 0 ≤ (t - t₀) / (s - t₀) := div_nonneg (by linarith [ht.1]) l1.le
            have e : (s - t) / (s - t₀) + (t - t₀) / (s - t₀) = 1 := by rw [← add_div]; field_simp; ring
            have c := conc.2 m0 hs u0 u1 e
            simp only [smul_eq_mul, q0, mul_zero, zero_add] at c
            have e2 : (s - t) / (s - t₀) * t₀ + (t - t₀) / (s - t₀) * s = t := by field_simp; ring
            rw [e2] at c
            have e3 : q s / (s - t₀) * (2 * (t - t₀)) = 2 * ((t - t₀) / (s - t₀) * q s) := by ring
            rw [e3]; linarith
      have := m (left_mem_Icc.mpr h1.le) (right_mem_Icc.mpr h1.le) h1.le
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at this
      have e : q s / (s - t₀) * (s - t₀) ^ 2 = q s * (s - t₀) := by field_simp
      rw [e] at this; linarith
    have a2 : q s * (t₁ - s) ≤ R t₁ - R s := by
      have d : ∀ t, HasDerivAt (fun t => R t + q s / (t₁ - s) * (t₁ - t) ^ 2) (2 * q t - q s / (t₁ - s) * (2 * (t₁ - t))) t :=
          fun t => by
        have := (dR t).add ((((hasDerivAt_id' t).const_sub t₁).pow 2).const_mul (q s / (t₁ - s)))
        refine this.congr_deriv ?_
        push_cast; ring
      have m : MonotoneOn (fun t => R t + q s / (t₁ - s) * (t₁ - t) ^ 2) (Icc s t₁) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _) (continuous_iff_continuousAt.mpr fun t => (d t).continuousAt).continuousOn
          (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => by
            rw [interior_Icc] at ht
            rw [(d t).deriv]
            have u0 : 0 ≤ (t₁ - t) / (t₁ - s) := div_nonneg (by linarith [ht.2]) l2.le
            have u1 : 0 ≤ (t - s) / (t₁ - s) := div_nonneg (by linarith [ht.1]) l2.le
            have e : (t₁ - t) / (t₁ - s) + (t - s) / (t₁ - s) = 1 := by rw [← add_div]; field_simp; ring
            have c := conc.2 hs m1 u0 u1 e
            simp only [smul_eq_mul, q1, mul_zero, add_zero] at c
            have e2 : (t₁ - t) / (t₁ - s) * s + (t - s) / (t₁ - s) * t₁ = t := by field_simp; ring
            rw [e2] at c
            have e3 : q s / (t₁ - s) * (2 * (t₁ - t)) = 2 * ((t₁ - t) / (t₁ - s) * q s) := by ring
            rw [e3]; linarith
      have := m (left_mem_Icc.mpr h2.le) (right_mem_Icc.mpr h2.le) h2.le
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at this
      have e : q s / (t₁ - s) * (t₁ - s) ^ 2 = q s * (t₁ - s) := by field_simp
      rw [e] at this; linarith
    linarith
  refine ⟨key, fun t ht => ?_⟩
  have L : 0 < t₁ - t₀ := by linarith
  have t0 : t₀ ≤ t := by linarith [ht.1]
  have := (convex_Icc t t₁).image_sub_le_mul_sub_of_deriv_le cR.continuousOn
    (fun s _ => (dR s).differentiableAt.differentiableWithinAt) (C := 2 * (R t₁ / (t₁ - t₀))) (fun s hs => by
      rw [interior_Icc] at hs
      rw [(dR s).deriv]
      have k := key s ⟨t0.trans hs.1.le, hs.2.le⟩
      have : q s ≤ R t₁ / (t₁ - t₀) := by rw [le_div_iff₀ L]; linarith [R0 t₀]
      linarith) t (left_mem_Icc.mpr ht.2) t₁ (right_mem_Icc.mpr ht.2) ht.2
  have e : 2 * (R t₁ / (t₁ - t₀)) * (t₁ - t) ≤ R t₁ / 2 := by
    have : t₁ - t ≤ (t₁ - t₀) / 4 := by linarith [ht.1]
    calc 2 * (R t₁ / (t₁ - t₀)) * (t₁ - t) ≤ 2 * (R t₁ / (t₁ - t₀)) * ((t₁ - t₀) / 4) :=
          mul_le_mul_of_nonneg_left this (by have := R0 t₁; positivity)
      _ = R t₁ / 2 := by field_simp; ring
  linarith

/-- A motion with its symmetry about the zeros of `q` and its least period `T`. -/
structure Wave (R q a : ℝ → ℝ) (T : ℝ) : Prop where
  dR : ∀ t, HasDerivAt R (2 * q t) t
  dq : ∀ t, HasDerivAt q (a t) t
  mono : ∀ s t, R s ≤ R t → a t ≤ a s
  nonneg : ∀ t, 0 ≤ R t
  bdd : ∃ B, ∀ t, |R t| ≤ B
  symm : ∀ t₀, q t₀ = 0 → ∀ t, R (t₀ + t) = R (t₀ - t) ∧ q (t₀ + t) = -q (t₀ - t)
  pos : 0 < T
  per : ∀ t, R (t + T) = R t ∧ q (t + T) = q t
  least : ∀ L > 0, (∀ t, R (t + L) = R t ∧ q (t + L) = q t) → T ≤ L

theorem Wave.rev {T : ℝ} (h : Wave R q a T) : Wave (fun t => R (-t)) (fun t => -q (-t)) (fun t => a (-t)) T where
  dR t := ((h.dR (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  dq t := (((h.dq (-t)).comp t (hasDerivAt_neg t)).neg).congr_deriv (by ring)
  mono s t hst := h.mono _ _ hst
  nonneg t := h.nonneg _
  bdd := by obtain ⟨B, hB⟩ := h.bdd; exact ⟨B, fun t => hB _⟩
  symm t₀ h0 t := by
    obtain ⟨h1, h2⟩ := h.symm (-t₀) (neg_eq_zero.mp h0) (-t)
    rw [show -t₀ + -t = -(t₀ + t) by ring, show -t₀ - -t = -(t₀ - t) by ring] at h1 h2
    exact ⟨h1, by rw [h2]⟩
  pos := h.pos
  per t := by
    obtain ⟨h1, h2⟩ := h.per (-(t + T))
    rw [show -(t + T) + T = -t by ring] at h1 h2
    exact ⟨h1.symm, by rw [h2]⟩
  least L L0 hL := h.least L L0 fun t => by
    obtain ⟨h1, h2⟩ := hL (-(t + L))
    rw [show -(-(t + L) + L) = t by ring, neg_neg] at h1 h2
    exact ⟨h1.symm, (neg_injective h2).symm⟩

/-- Consecutive zeros around a point where `q ≠ 0`. -/
theorem Wave.zeros {T : ℝ} (h : Wave R q a T) (h0 : q 0 ≠ 0) : ∃ t₀ < 0, ∃ t₁ > 0, q t₀ = 0 ∧ q t₁ = 0 ∧
    ∀ t ∈ Ioo t₀ t₁, q t ≠ 0 := by
  have after : ∀ {R q a : ℝ → ℝ}, Wave R q a T → q 0 ≠ 0 → ∃ t₁ > 0, q t₁ = 0 ∧ ∀ t ∈ Ico 0 t₁, q t ≠ 0 := fun {R q a} h h0 => by
    have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (h.dq t).continuousAt
    obtain ⟨B, hB⟩ := h.bdd
    obtain ⟨τ, τ0, hτ⟩ := zero_after' h.dR h.dq h.mono hB h0
    have ne : (Icc 0 τ ∩ {t | q t = 0}).Nonempty := ⟨τ, ⟨le_of_lt τ0, le_rfl⟩, hτ⟩
    obtain ⟨t₁, ⟨m1, z1⟩, l1⟩ := (isCompact_Icc.inter_right (isClosed_eq cq continuous_const)).exists_isLeast ne
    refine ⟨t₁, lt_of_le_of_ne m1.1 fun e => h0 (by have z2 : q t₁ = 0 := z1; rw [← e] at z2; exact z2), z1, fun t ht z => ?_⟩
    exact absurd (l1 ⟨⟨ht.1, ht.2.le.trans m1.2⟩, z⟩) (not_le.mpr ht.2)
  obtain ⟨t₁, p1, z1, n1⟩ := after h h0
  obtain ⟨s, p0, z0, n0⟩ := after h.rev (by simpa using h0)
  refine ⟨-s, by linarith, t₁, p1, neg_eq_zero.mp z0, z1, fun t ht => ?_⟩
  rcases le_total 0 t with l | l
  · exact n1 t ⟨l, ht.2⟩
  · have := n0 (-t) ⟨by linarith, by linarith [ht.1]⟩
    simpa using this

/-- The least period is between once and twice the distance of consecutive zeros. -/
theorem Wave.length {T : ℝ} (h : Wave R q a T) {t₀ t₁ : ℝ} (lt : t₀ < t₁) (z0 : q t₀ = 0) (z1 : q t₁ = 0)
    (ne : ∀ t ∈ Ioo t₀ t₁, q t ≠ 0) : t₁ - t₀ ≤ T ∧ T ≤ 2 * (t₁ - t₀) := by
  constructor
  · by_contra hn
    push Not at hn
    exact ne (t₀ + T) ⟨by linarith [h.pos], by linarith⟩ (by rw [(h.per t₀).2, z0])
  · refine h.least _ (by linarith) fun t => ?_
    have a1 := h.symm t₁ z1 (t + t₁ - 2 * t₀)
    have a0 := h.symm t₀ z0 (t₀ - t)
    rw [show t₁ + (t + t₁ - 2 * t₀) = t + 2 * (t₁ - t₀) by ring, show t₁ - (t + t₁ - 2 * t₀) = 2 * t₀ - t by ring] at a1
    rw [show t₀ + (t₀ - t) = 2 * t₀ - t by ring, show t₀ - (t₀ - t) = t by ring] at a0
    exact ⟨a1.1.trans a0.1, by rw [a1.2, a0.2, neg_neg]⟩

/-- The mean of `R²` over a period is the same for the reversed motion. -/
theorem mean_shift {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (per : ∀ t, f (t + T) = f t) (b : ℝ) :
    ∫ s in (0 : ℝ)..1, f (s * T) = 1 / T * ∫ t in (b - T)..b, f t := by
  have p : Function.Periodic f T := per
  have h1 := intervalIntegral.integral_comp_mul_right f hT.ne' (a := 0) (b := 1)
  have h2 := p.intervalIntegral_add_eq (b - T) 0
  rw [sub_add_cancel, zero_add] at h2
  rw [h1, zero_mul, one_mul, h2, smul_eq_mul, one_div]

theorem Wave.bound_pos {T : ℝ} (h : Wave R q a T) (h0 : 0 < q 0) : T ^ 2 * q 0 ^ 2 ≤ 128 * ∫ s in (0 : ℝ)..1, R (s * T) ^ 2 := by
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (h.dq t).continuousAt
  have cR : Continuous R := continuous_iff_continuousAt.mpr fun t => (h.dR t).continuousAt
  obtain ⟨t₀, n0, t₁, p1, z0, z1, ne⟩ := h.zeros h0.ne'
  have lt : t₀ < t₁ := n0.trans p1
  obtain ⟨l1, l2⟩ := h.length lt z0 z1 ne
  have pos : ∀ t ∈ Ioo t₀ t₁, 0 < q t := fun t ht => by
    by_contra hn
    push Not at hn
    have m : uIcc 0 t ⊆ Ioo t₀ t₁ := (ordConnected_Ioo).uIcc_subset ⟨n0, p1⟩ ht
    obtain ⟨s, hs, e⟩ := intermediate_value_uIcc (cq.continuousOn (s := uIcc 0 t)) (show (0 : ℝ) ∈ uIcc (q 0) (q t) from by
      rw [uIcc_of_ge (hn.trans h0.le)]; exact ⟨hn, h0.le⟩)
    exact ne s (m hs) e
  obtain ⟨w1, w2⟩ := half_wave h.dR h.dq h.mono h.nonneg lt z0 z1 pos
  have k1 := w1 0 ⟨n0.le, p1.le⟩
  have r1 := h.nonneg t₁
  have k2 : T * q 0 ≤ 2 * R t₁ := by
    have : T * q 0 ≤ 2 * (t₁ - t₀) * q 0 := mul_le_mul_of_nonneg_right l2 h0.le
    linarith [h.nonneg t₀]
  have k3 : T ^ 2 * q 0 ^ 2 ≤ 4 * R t₁ ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg h.pos.le h0.le) k2 2
    nlinarith
  -- the mean
  have L : 0 < t₁ - t₀ := by linarith
  have c2 : Continuous fun t => R t ^ 2 := cR.pow 2
  have m1 : (t₁ - t₀) / 4 * (R t₁ / 2) ^ 2 ≤ ∫ t in (t₁ - T)..t₁, R t ^ 2 := by
    have s1 : ∫ t in (t₁ - (t₁ - t₀) / 4)..t₁, (R t₁ / 2) ^ 2 ≤ ∫ t in (t₁ - (t₁ - t₀) / 4)..t₁, R t ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _) (c2.intervalIntegrable _ _)
        fun t ht => pow_le_pow_left₀ (by positivity) (w2 t ht) 2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at s1
    refine s1.trans (intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (.of_forall fun t => by positivity)
      (c2.intervalIntegrable _ _))
  rw [mean_shift (f := fun t => R t ^ 2) h.pos (fun t => by rw [(h.per t).1]) t₁]
  have m2 : R t₁ ^ 2 / 32 ≤ 1 / T * ∫ t in (t₁ - T)..t₁, R t ^ 2 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h.pos]
    refine le_trans ?_ m1
    have := mul_le_mul_of_nonneg_left l2 (by positivity : 0 ≤ R t₁ ^ 2 / 32)
    calc R t₁ ^ 2 / 32 * T ≤ R t₁ ^ 2 / 32 * (2 * (t₁ - t₀)) := this
      _ = _ := by ring
  linarith

/-- **`T² q² ≤ 128 ∫₀¹ R(sT)² ds`** at every point of the orbit. -/
theorem Wave.bound {T : ℝ} (h : Wave R q a T) : T ^ 2 * q 0 ^ 2 ≤ 128 * ∫ s in (0 : ℝ)..1, R (s * T) ^ 2 := by
  rcases lt_trichotomy (q 0) 0 with l | l | l
  · have := h.rev.bound_pos (by simpa using l)
    simp only [neg_zero, neg_sq] at this
    have p1 : ∀ t, R (t + T) ^ 2 = R t ^ 2 := fun t => by rw [(h.per t).1]
    have p2 : ∀ t, R (-(t + T)) ^ 2 = R (-t) ^ 2 := fun t => by rw [(h.rev.per t).1]
    have e : ∫ s in (0 : ℝ)..1, R (-(s * T)) ^ 2 = ∫ s in (0 : ℝ)..1, R (s * T) ^ 2 := by
      rw [mean_shift (f := fun t => R (-t) ^ 2) h.pos p2 0, mean_shift (f := fun t => R t ^ 2) h.pos p1 T]
      congr 1
      rw [intervalIntegral.integral_comp_neg (fun t => R t ^ 2)]; simp
    rw [e] at this; exact this
  · rw [l]
    have : 0 ≤ ∫ s in (0 : ℝ)..1, R (s * T) ^ 2 := intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _
    simpa using this
  · exact h.bound_pos l

end RTS.LargeWave
