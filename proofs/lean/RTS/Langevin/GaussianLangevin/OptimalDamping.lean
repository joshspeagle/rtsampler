import RTS.Dynamics.LinearLangevin.LangevinFullRefresh

/-!
# The choice of the damping (paper: `prop:damping`)

`worst s γₙ γ` is the larger of the costs `(γ/γₙ) s` and `s (γ + 1/γ)/(2γₙ)` of `x₁` and `x₁²` at total friction `γ`, with
`s = σ₁²` and the noise friction `γₙ` (`LangevinTimes.costs`). `theta0 γ` is the first zero of the autocorrelation of `x₁`.
-/

open Real Set Filter Topology

namespace RTS.DampingChoice

noncomputable def worst (s γn γ : ℝ) : ℝ := max (γ / γn * s) (s * (γ + γ⁻¹) / (2 * γn))

variable {s γn γ : ℝ}

theorem worst_of_one_le (hs : 0 < s) (hn : 0 < γn) (h1 : 1 ≤ γ) : worst s γn γ = γ / γn * s := by
  have h0 : 0 < γ := by linarith
  have h2 : γ⁻¹ ≤ γ := (inv_le_one_of_one_le₀ h1).trans h1
  refine max_eq_left ?_
  rw [div_le_iff₀ (by positivity)]
  have : γ / γn * s * (2 * γn) = s * (2 * γ) := by field_simp
  rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hs.le

/-- Every total friction other than one costs more than `s/γₙ` on one of the two observables. -/
theorem lt_worst (hs : 0 < s) (hn : 0 < γn) (h0 : 0 < γ) (h1 : γ ≠ 1) : s / γn < worst s γn γ := by
  refine lt_max_of_lt_right ?_
  have h2 : 2 < γ + γ⁻¹ := by
    have : 0 < (γ - 1) ^ 2 / γ := by have := sq_pos_of_ne_zero (sub_ne_zero.mpr h1); positivity
    have e : (γ - 1) ^ 2 / γ = γ + γ⁻¹ - 2 := by field_simp; ring
    linarith
  rw [div_lt_div_iff₀ hn (by positivity)]
  have := mul_lt_mul_of_pos_left h2 (mul_pos hs hn)
  linarith

/-- `prop:damping`(i): without refreshes the worst cost is `s` exactly for `γₙ ≥ 1`, and it is larger for `γₙ < 1`. -/
theorem refresh_free (hs : 0 < s) (hn : 0 < γn) : (worst s γn γn = s ↔ 1 ≤ γn) ∧ s ≤ worst s γn γn := by
  have k : 1 ≤ γn → worst s γn γn = s := fun h => by rw [worst_of_one_le hs hn h, div_self hn.ne', one_mul]
  refine ⟨⟨fun h => ?_, k⟩, ?_⟩
  · by_contra h1
    have h2 := lt_worst (γ := γn) hs hn hn (by linarith)
    rw [h, div_lt_iff₀ hn] at h2
    nlinarith
  · refine le_max_of_le_left ?_
    rw [div_self hn.ne', one_mul]

/-- `prop:damping`(ii): total friction one has worst cost `s/γₙ`, and every other total friction, the noise friction alone
included, costs more. -/
theorem partial_refresh (hs : 0 < s) (hn : 0 < γn) :
    worst s γn 1 = s / γn ∧ ∀ γ, 0 < γ → γ ≠ 1 → worst s γn 1 < worst s γn γ := by
  have e : worst s γn 1 = s / γn := by rw [worst_of_one_le hs hn le_rfl]; ring
  exact ⟨e, fun γ h0 h1 => by rw [e]; exact lt_worst hs hn h0 h1⟩

/-- The first zero of the autocorrelation of `x₁` at friction `γ`. -/
noncomputable def theta0 (γ : ℝ) : ℝ := FirstZero.zero (arcsin (γ / 2))

theorem angle_mem (h0 : 0 ≤ γ) (h2 : γ < 2) : arcsin (γ / 2) ∈ Ico 0 (π / 2) :=
  ⟨arcsin_nonneg.mpr (by linarith), arcsin_lt_pi_div_two.mpr (by linarith)⟩

theorem two_sin (h0 : 0 ≤ γ) (h2 : γ < 2) : 2 * sin (arcsin (γ / 2)) = γ := by
  rw [sin_arcsin (by linarith) (by linarith)]; ring

/-- `theta0 γ` is the first zero, and it is `(π/2 + α)/cos α` with `γ = 2 sin α`. -/
theorem theta0_spec (h0 : 0 ≤ γ) (h2 : γ < 2) :
    Langevin.C γ (theta0 γ) = 0 ∧ ∀ t, 0 ≤ t → t < theta0 γ → 0 < Langevin.C γ t := by
  obtain ⟨a0, a1⟩ := angle_mem h0 h2
  have hc := FirstZero.cos_pos' a0 a1
  have e : ∀ t, Langevin.C γ t = FirstZero.C (arcsin (γ / 2)) t := fun t => by
    have := Langevin.explicit hc.ne' t
    rwa [two_sin h0 h2] at this
  obtain ⟨z1, z2⟩ := FirstZero.first_zero a0 a1
  exact ⟨by rw [e]; exact z1, fun t t0 ht => by rw [e]; exact z2 t t0 ht⟩

theorem theta0_strictMono : StrictMonoOn theta0 (Ico 0 2) := fun a ha b hb hab =>
  FirstZero.zero_strictMono (angle_mem ha.1 ha.2) (angle_mem hb.1 hb.2)
    (strictMonoOn_arcsin ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith))

theorem theta0_zero : theta0 0 = π / 2 := by simp [theta0, FirstZero.zero]

theorem theta0_continuousAt (h0 : 0 ≤ γ) (h2 : γ < 2) : ContinuousAt theta0 γ := by
  obtain ⟨a0, a1⟩ := angle_mem h0 h2
  have hc := (FirstZero.cos_pos' a0 a1).ne'
  unfold theta0 FirstZero.zero
  have : ContinuousAt (fun γ : ℝ => arcsin (γ / 2)) γ := (continuous_arcsin.comp (continuous_id.div_const 2)).continuousAt
  exact (continuousAt_const.add this).div (continuous_cos.continuousAt.comp this) hc

/-- The text after `prop:damping`: the first zero decreases to the quarter turn as the friction vanishes. -/
theorem theta0_limit : Tendsto theta0 (𝓝[>] 0) (𝓝 (π / 2)) := by
  have := (theta0_continuousAt le_rfl two_pos).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [theta0_zero] at this

/-- `prop:damping`(iii). There is exactly one friction `γ_c` in `(0, 2)` with `theta0 γ_c = 2`. For `γₙ < 2` a full refresh at
the first zero costs `½ θ₀(γₙ) s/γₙ`, and this is below the cost `s/γₙ` of (ii) exactly for `γₙ < γ_c`. The root is
`0.638` to three digits. -/
theorem full_refresh : ∃ c, (∃! γ, γ ∈ Ioo (0 : ℝ) 2 ∧ theta0 γ = 2) ∧ theta0 c = 2 ∧ 0.6375 < c ∧ c < 0.6385 ∧
    ∀ s γn : ℝ, 0 < s → 0 < γn → γn < 2 →
      (1 / 2 * theta0 γn * s / γn < worst s γn 1 ↔ γn < c) := by
  obtain ⟨a, ⟨ha, hz⟩, uni⟩ := FirstZero.crossover
  have s0 : 0 < sin a := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, pi_pos])
  have s1 : sin a < 1 := by
    rw [← sin_pi_div_two]; exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1, pi_pos]) le_rfl ha.2
  have as : arcsin (2 * sin a / 2) = a := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, arcsin_sin (by linarith [ha.1, pi_pos]) ha.2.le]
  have tc : theta0 (2 * sin a) = 2 := by rw [theta0, as, hz]
  have mc : 2 * sin a ∈ Ico (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
  -- numerical enclosure of the angle
  have hc := FirstZero.cos_pos' ha.1.le ha.2
  have eq : π / 2 + a = 2 * cos a := by rw [FirstZero.zero, div_eq_iff hc.ne'] at hz; exact hz
  have an : Antitone fun x : ℝ => -x := fun _ _ h => neg_le_neg h
  have cosb : ∀ x : ℝ, 0 < x → x ≤ 1 → 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 600 ≤ cos x ∧ cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    intro x x0 x1
    have e : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
      have := cos_two_mul (x / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this
      rw [this, cos_sq']; ring
    have b1 := sin_gt_sub_cube (by linarith : 0 < x / 2)
    have b2 := sin_lt_sub_cube_add_pow_five (by linarith : 0 < x / 2)
    have c0 : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by nlinarith [pow_pos x0 2, pow_le_one₀ x0.le x1 (n := 2)]
    have c1 := pow_le_pow_left₀ c0 b1.le 2
    have c2 := pow_le_pow_left₀ (c0.trans b1.le) b2.le 2
    rw [e]
    constructor
    · have : (x / 2 - (x / 2) ^ 3 / 6 + (x / 2) ^ 5 / 120) ^ 2 * 2 ≤ x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 600 := by
        have p6 : 0 ≤ x ^ 6 := by positivity
        have p8 : x ^ 8 ≤ x ^ 6 := pow_le_pow_of_le_one x0.le x1 (by norm_num)
        have p10 : x ^ 10 ≤ x ^ 6 := pow_le_pow_of_le_one x0.le x1 (by norm_num)
        have q8 : 0 ≤ x ^ 8 := by positivity
        nlinarith
      linarith
    · have : x ^ 2 / 2 - x ^ 4 / 24 ≤ (x / 2 - (x / 2) ^ 3 / 6) ^ 2 * 2 := by
        have p6 : 0 ≤ x ^ 6 := by positivity
        nlinarith
      linarith
  have a1 : (0.3246 : ℝ) < a := by
    by_contra h
    push Not at h
    have h1 : cos 0.3246 ≤ cos a := cos_le_cos_of_nonneg_of_le_pi ha.1.le (by linarith [pi_gt_three]) h
    have h2 := (cosb 0.3246 (by norm_num) (by norm_num)).1
    have := pi_lt_d6
    norm_num at h2 this ⊢
    linarith
  have a2 : a < (0.3248 : ℝ) := by
    by_contra h
    push Not at h
    have h1 : cos a ≤ cos 0.3248 := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [ha.2, pi_pos]) h
    have h2 := (cosb 0.3248 (by norm_num) (by norm_num)).2
    have := pi_gt_d6
    norm_num at h2 this ⊢
    linarith
  refine ⟨2 * sin a, ⟨2 * sin a, ⟨⟨by linarith, by linarith⟩, tc⟩, fun γ ⟨hγ, e⟩ => ?_⟩, tc, ?_, ?_, ?_⟩
  · exact theta0_strictMono.injOn ⟨hγ.1.le, hγ.2⟩ mc (e.trans tc.symm)
  · have h1 := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos] : -(π / 2) ≤ 0.3246) ha.2.le a1
    have h2 := sin_gt_sub_cube (by norm_num : (0 : ℝ) < 0.3246)
    norm_num at h1 h2 ⊢
    linarith
  · have h1 := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1, pi_pos] : -(π / 2) ≤ a)
      (by linarith [pi_gt_three] : (0.3248 : ℝ) ≤ π / 2) a2
    have h2 := sin_lt_sub_cube_add_pow_five (by norm_num : (0 : ℝ) < 0.3248)
    norm_num at h1 h2 ⊢
    linarith
  · intro s γn hs hn h2
    rw [(partial_refresh hs hn).1, div_lt_div_iff_of_pos_right hn]
    have e : theta0 γn < 2 ↔ γn < 2 * sin a := by
      have := theta0_strictMono.lt_iff_lt ⟨hn.le, h2⟩ mc
      rwa [tc] at this
    rw [← e]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

/-- Between `γₙ = 0` and `γ_c` the factor `½ θ₀(γₙ)` lies between `π/4` and one. -/
theorem factor_range {c : ℝ} (hc : c < 2) (h : theta0 c = 2) (h0 : 0 ≤ γn) (h1 : γn ≤ c) :
    π / 4 ≤ 1 / 2 * theta0 γn ∧ 1 / 2 * theta0 γn ≤ 1 := by
  have m := theta0_strictMono.monotoneOn
  have l1 := m ⟨le_rfl, two_pos⟩ ⟨h0, h1.trans_lt hc⟩ h0
  have l2 := m ⟨h0, h1.trans_lt hc⟩ ⟨h0.trans h1, hc⟩ h1
  rw [theta0_zero] at l1; rw [h] at l2
  constructor <;> linarith

end RTS.DampingChoice
