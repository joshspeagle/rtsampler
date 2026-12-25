import RTS.Dynamics.GaussianPlane.RadiusCosineChain

/-!
# The flow in the plane from a turning point (paper: `prop:off-shell`(ii), `lem:plane-flow`)

`qq r t` and `mt r t` are `x·u` and `|x|² - (x·u)²` along the exact flow of the ray tracer on the standard normal target in the
plane, at time `t` after a start with `|x| = r` and `x·u = 0`.

* `inv`: `q² + m - log m` is conserved, and `key`: `r² q² ≤ (r² - 1)(r² - m)`. So `m ≤ r²` if `r > 1` and `m ≥ r²` if `r < 1`, and
  equality holds only if the flow is back at its start (`back`).
* `no_return`: for `r ≠ 1` the flow is not back at its start at any time in `(0, π/√2]`.
* `return_ge`: a time of return is at least `2 √(r² - log r² - 1)`.
* `mode`: from `|x| = θ` the flow is not back at the time `θ`, for every `θ > 0` other than one.
-/

open MeasureTheory Real Set Filter Topology

namespace RTS.ShelFlow

open RadialChain

noncomputable def qq (r t : ℝ) : ℝ := (flowR 1 t (r ^ 2, 0)).2
noncomputable def mt (r t : ℝ) : ℝ := (flowR 1 t (r ^ 2, 0)).1 - (flowR 1 t (r ^ 2, 0)).2 ^ 2

theorem start_mem (r : ℝ) : ((r ^ 2, (0 : ℝ)) : ℝ × ℝ).2 ^ 2 ≤ ((r ^ 2, (0 : ℝ)) : ℝ × ℝ).1 := by simp [sq_nonneg]

theorem spec (r : ℝ) : flowR 1 0 (r ^ 2, 0) = (r ^ 2, 0) ∧
    ∀ t, HasDerivAt (fun t => flowR 1 t (r ^ 2, 0)) (SturmFlow.field 1 (flowR 1 t (r ^ 2, 0))) t := flowR_spec 1 (start_mem r)

theorem at_zero (r : ℝ) : qq r 0 = 0 ∧ mt r 0 = r ^ 2 := by simp [qq, mt, (spec r).1]

theorem dq (r t : ℝ) : HasDerivAt (qq r) (1 - mt r t) t := by
  have := SturmFlow.snd_deriv (spec r).2 t
  rwa [one_mul] at this

theorem dm (r t : ℝ) : HasDerivAt (mt r) (2 * qq r t * mt r t) t := by
  have h1 := SturmFlow.fst_deriv (spec r).2 t
  have h2 := (dq r t).pow 2
  refine (h1.sub h2).congr_deriv ?_
  simp only [qq, mt]; push_cast; ring

/-- To the right of a point with a negative derivative there are smaller values. -/
theorem right_lt {f : ℝ → ℝ} {d a b : ℝ} (h : HasDerivAt f d a) (hd : d < 0) (hb : a < b) : ∃ t ∈ Ioo a b, f t < f a := by
  have e1 := h.tendsto_slope_zero_right.eventually (gt_mem_nhds hd)
  have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (b - a) := Ioo_mem_nhdsGT (by linarith)
  obtain ⟨t, h1, h2⟩ := (e1.and e2).exists
  refine ⟨a + t, ⟨by linarith [h2.1], by linarith [h2.2]⟩, ?_⟩
  rw [smul_eq_mul] at h1
  have := (inv_pos.mpr h2.1)
  nlinarith [neg_of_mul_neg_right h1 this.le]

/-- To the left of a point with a negative derivative there are larger values. -/
theorem left_gt {f : ℝ → ℝ} {d a b : ℝ} (h : HasDerivAt f d b) (hd : d < 0) (ha : a < b) : ∃ t ∈ Ioo a b, f b < f t := by
  have h' : HasDerivAt (fun s => -f (-s)) d (-b) := by
    have h2 : HasDerivAt f d (-(-b)) := by rwa [neg_neg]
    have := (HasDerivAt.scomp (-b) h2 (hasDerivAt_neg (-b))).neg
    exact this.congr_deriv (by simp)
  obtain ⟨s, hs, h1⟩ := right_lt h' hd (show -b < -a by linarith)
  refine ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  simp only [neg_neg] at h1
  linarith

variable {r : ℝ}

theorem mpos (r0 : 0 < r) (t : ℝ) : 0 < mt r t := sub_pos.mpr (flowR_mem 1 t (by simpa using by positivity))

/-- **The conserved quantity.** -/
theorem inv (r0 : 0 < r) (t : ℝ) : qq r t ^ 2 + mt r t - log (mt r t) = r ^ 2 - log (r ^ 2) := by
  have d : ∀ t, HasDerivAt (fun t => qq r t ^ 2 + mt r t - log (mt r t)) 0 t := fun t => by
    refine (((dq r t).pow 2).add (dm r t) |>.sub ((dm r t).log (mpos r0 t).ne')).congr_deriv ?_
    have := (mpos r0 t).ne'
    push_cast; field_simp; ring
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  rw [this, (at_zero r).1, (at_zero r).2]; ring

/-- `r² q² ≤ (r² - 1)(r² - m)`. -/
theorem key (r0 : 0 < r) (t : ℝ) : r ^ 2 * qq r t ^ 2 ≤ (r ^ 2 - 1) * (r ^ 2 - mt r t) := by
  have h := inv r0 t
  have m0 := mpos r0 t
  have r2 : 0 < r ^ 2 := by positivity
  have l := log_le_sub_one_of_pos (div_pos m0 r2)
  rw [log_div m0.ne' r2.ne'] at l
  have e : r ^ 2 * (mt r t / r ^ 2) = mt r t := by field_simp
  nlinarith

/-- `m = r²` only if the flow is back at its start. -/
theorem back (r0 : 0 < r) {P : ℝ} (h : mt r P = r ^ 2) : flowR 1 P (r ^ 2, 0) = (r ^ 2, 0) := by
  have k := key r0 P
  rw [h, sub_self, mul_zero] at k
  have q0 : qq r P = 0 := by
    have : 0 < r ^ 2 := by positivity
    have := nonpos_of_mul_nonpos_right k this
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))
  have q0' : (flowR 1 P (r ^ 2, 0)).2 = 0 := q0
  refine Prod.ext ?_ q0'
  have : mt r P = (flowR 1 P (r ^ 2, 0)).1 - (flowR 1 P (r ^ 2, 0)).2 ^ 2 := rfl
  rw [h, q0'] at this
  simp only; linarith

/-- After a return the motion repeats. -/
theorem periodic (r0 : 0 < r) {P : ℝ} (h : mt r P = r ^ 2) (t : ℝ) : qq r (t + P) = qq r t ∧ mt r (t + P) = mt r t := by
  have b := back r0 h
  have hz : ∀ t, HasDerivAt (fun t => flowR 1 (t + P) (r ^ 2, 0)) (SturmFlow.field 1 (flowR 1 (t + P) (r ^ 2, 0))) t := fun t => by
    have := ((spec r).2 (t + P)).scomp t ((hasDerivAt_id t).add_const P)
    exact this.congr_deriv (by simp)
  have := flowR_unique hz (by simp only [zero_add, b]; exact start_mem r) t
  simp only [zero_add, b] at this
  simp only [qq, mt, this, and_self]

/-- **No early return.** For `r ≠ 1` the flow is not back at its start at any time in `(0, π/√2]`. -/
theorem no_return (r0 : 0 < r) (r1 : r ≠ 1) {P : ℝ} (P0 : 0 < P) (hP : P ≤ π / √2) : mt r P ≠ r ^ 2 := by
  intro h
  have per := periodic r0 h
  have w0 : 0 < √(2 : ℝ) := by positivity
  have ww : √(2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
  have wP : √2 * P / 2 ≤ π / 2 := by rw [le_div_iff₀ w0] at hP; linarith
  have wP0 : 0 < √2 * P / 2 := by positivity
  -- `m ≤ 1` at every time
  have m1 : ∀ s, mt r s ≤ 1 := fun s => by
    have d : ∀ t, HasDerivAt (fun t => qq r t * cos (√2 * (t - s - P / 2)) + log (mt r t) / √2 * sin (√2 * (t - s - P / 2)))
        ((1 - mt r t + log (mt r t)) * cos (√2 * (t - s - P / 2))) t := fun t => by
      have a : HasDerivAt (fun t => √2 * (t - s - P / 2)) √2 t := by
        simpa using (((hasDerivAt_id t).sub_const s).sub_const (P / 2)).const_mul √2
      have b := ((dq r t).mul a.cos).add ((((dm r t).log (mpos r0 t).ne').div_const √2).mul a.sin)
      refine b.congr_deriv ?_
      have := (mpos r0 t).ne'
      generalize cos (√2 * (t - s - P / 2)) = C
      generalize sin (√2 * (t - s - P / 2)) = D
      field_simp
      linear_combination (-(qq r t) * D) * ww
    have mono : AntitoneOn (fun t => qq r t * cos (√2 * (t - s - P / 2)) + log (mt r t) / √2 * sin (√2 * (t - s - P / 2)))
        (Icc s (s + P)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ => (d t).continuousAt.continuousWithinAt)
        (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(d t).deriv]
      have c0 : 0 ≤ cos (√2 * (t - s - P / 2)) := by
        refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
        · nlinarith [mul_pos w0 (sub_pos.mpr ht.1)]
        · nlinarith [mul_pos w0 (sub_pos.mpr ht.2)]
      have l := log_le_sub_one_of_pos (mpos r0 t)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) c0
    have e := mono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
    simp only at e
    rw [(per s).1, (per s).2, show √2 * (s + P - s - P / 2) = √2 * P / 2 by ring,
      show √2 * (s - s - P / 2) = -(√2 * P / 2) by ring, cos_neg, sin_neg] at e
    have s0 : 0 < sin (√2 * P / 2) := sin_pos_of_pos_of_lt_pi wP0 (by linarith [pi_pos])
    have l0 : log (mt r s) / √2 * sin (√2 * P / 2) ≤ 0 := by linarith
    have l1 : log (mt r s) ≤ 0 := by
      by_contra hc
      have := mul_pos (div_pos (not_le.mp hc) w0) s0
      linarith
    exact (log_nonpos_iff (mpos r0 s).le).mp l1
  -- so `q` increases, and it increases strictly at the start
  have mq : Monotone (qq r) := monotone_of_deriv_nonneg (fun t => (dq r t).differentiableAt) fun t => by
    rw [(dq r t).deriv]; linarith [m1 t]
  have z := at_zero r
  have qP : qq r P = 0 := by have := (per 0).1; rwa [zero_add, z.1] at this
  have r2 : r ^ 2 < 1 := by
    refine lt_of_le_of_ne (z.2 ▸ m1 0) fun hc => r1 ?_
    exact (pow_eq_one_iff_of_nonneg r0.le two_ne_zero).mp hc
  have dd := (dq r 0).neg
  rw [z.2] at dd
  obtain ⟨t, ht, h3⟩ := right_lt dd (by linarith) P0
  simp only [Pi.neg_apply, z.1] at h3
  have := mq ht.2.le
  linarith

/-- **A return takes long if `r` is large.** -/
theorem return_ge (r1 : 1 < r) {P : ℝ} (P0 : 0 < P) (h : mt r P = r ^ 2) : 4 * (r ^ 2 - log (r ^ 2) - 1) ≤ P ^ 2 := by
  have r0 : 0 < r := by linarith
  have r2 : 1 < r ^ 2 := by nlinarith
  have z := at_zero r
  have qP : qq r P = 0 := by have := (periodic r0 h 0).1; rwa [zero_add, z.1] at this
  have cq : ContinuousOn (qq r) (Icc 0 P) := fun t _ => (dq r t).continuousAt.continuousWithinAt
  have ne : (Icc 0 P).Nonempty := nonempty_Icc.mpr P0.le
  -- `q - t` decreases
  have lip : ∀ a b, a ≤ b → qq r b - qq r a ≤ b - a := by
    have d : ∀ t, HasDerivAt (fun t => qq r t - t) (-mt r t) t := fun t =>
      ((dq r t).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have := antitone_of_deriv_nonpos (fun t => (d t).differentiableAt) fun t => by
      rw [(d t).deriv]; linarith [mpos r0 t]
    intro a b hab
    have := this hab
    simp only at this
    linarith
  -- a point where `q` is extremal and not zero has `m = 1`
  have ex : ∀ t ∈ Icc 0 P, qq r t ≠ 0 → (IsMinOn (qq r) (Icc 0 P) t ∨ IsMaxOn (qq r) (Icc 0 P) t) →
      qq r t ^ 2 = r ^ 2 - log (r ^ 2) - 1 := by
    intro t ht h0 hm
    have t0 : 0 < t := lt_of_le_of_ne ht.1 fun hc => h0 (by rw [← hc, z.1])
    have t1 : t < P := lt_of_le_of_ne ht.2 fun hc => h0 (by rw [hc, qP])
    have nb := Icc_mem_nhds t0 t1
    have e : 1 - mt r t = 0 := by
      rcases hm with hm | hm
      · exact (hm.isLocalMin nb).hasDerivAt_eq_zero (dq r t)
      · exact (hm.isLocalMax nb).hasDerivAt_eq_zero (dq r t)
    have := inv r0 t
    rw [show mt r t = 1 by linarith, log_one] at this
    linarith
  obtain ⟨t₁, h1, m1⟩ := isCompact_Icc.exists_isMinOn ne cq
  obtain ⟨t₂, h2, m2⟩ := isCompact_Icc.exists_isMaxOn ne cq
  have n1 : qq r t₁ < 0 := by
    have dd := dq r 0
    rw [z.2] at dd
    obtain ⟨t, ht, h3⟩ := right_lt dd (by linarith) P0
    rw [z.1] at h3
    exact lt_of_le_of_lt (m1 ⟨ht.1.le, ht.2.le⟩) h3
  have n2 : 0 < qq r t₂ := by
    have dd := dq r P
    rw [h] at dd
    obtain ⟨t, ht, h3⟩ := left_gt dd (by linarith) P0
    rw [qP] at h3
    exact lt_of_lt_of_le h3 (m2 ⟨ht.1.le, ht.2.le⟩)
  have e1 := ex t₁ h1 n1.ne (.inl m1)
  have e2 := ex t₂ h2 n2.ne' (.inr m2)
  have e3 : qq r t₂ = -qq r t₁ := by nlinarith
  have s : qq r t₂ - qq r t₁ ≤ P := by
    rcases le_total t₁ t₂ with hc | hc
    · have := lip _ _ hc; linarith [h1.1, h2.2]
    · have a := lip 0 t₂ h2.1
      have b := lip t₁ P h1.2
      rw [z.1] at a
      rw [qP] at b
      linarith
  rw [← e2]
  nlinarith

/-! ### The signs -/

theorem lt_of_gt (r1 : 1 < r) {θ : ℝ} (h : mt r θ ≠ r ^ 2) : mt r θ < r ^ 2 := by
  have k := key (by linarith : 0 < r) θ
  refine lt_of_le_of_ne ?_ h
  have : 0 < r ^ 2 - 1 := by nlinarith
  have := nonneg_of_mul_nonneg_right (le_trans (by positivity) k) this
  linarith

theorem gt_of_lt (r0 : 0 < r) (r1 : r < 1) {θ : ℝ} (h : mt r θ ≠ r ^ 2) : r ^ 2 < mt r θ := by
  have k := key r0 θ
  refine lt_of_le_of_ne ?_ (Ne.symm h)
  have a : 0 < 1 - r ^ 2 := by nlinarith
  have b : 0 ≤ (1 - r ^ 2) * (mt r θ - r ^ 2) := le_trans (by positivity) (k.trans (le_of_eq (by ring)))
  have := nonneg_of_mul_nonneg_right b a
  linarith

/-- **From `|x| = θ` the flow is not back at the time `θ`**, for every positive `θ ≠ 1`. -/
theorem mode {θ : ℝ} (θ0 : 0 < θ) (θ1 : θ ≠ 1) : mt θ θ ≠ θ ^ 2 := by
  rcases le_or_gt θ (π / √2) with hc | hc
  · exact no_return θ0 θ1 θ0 hc
  intro h
  have s2 : √(2 : ℝ) < 3 / 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have w0 : 0 < √(2 : ℝ) := by positivity
  have t2 : 2 < θ := by
    refine lt_trans ?_ hc
    rw [lt_div_iff₀ w0]
    linarith [pi_gt_three]
  have k := return_ge (by linarith) θ0 h
  have l := log_le_sub_one_of_pos (show 0 < θ / 2 by positivity)
  rw [log_div θ0.ne' two_ne_zero] at l
  have l2 := log_two_lt_d9
  rw [log_pow] at k
  push_cast at k
  nlinarith

end RTS.ShelFlow
