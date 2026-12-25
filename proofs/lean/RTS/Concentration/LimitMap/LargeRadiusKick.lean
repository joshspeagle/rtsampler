import RTS.Dynamics.Step.LyapunovOneStep

/-!
# The kick at large radius (paper: `lem:apx-large`)

At a midpoint `r = ρ²`, `p = ρ t`. With `A = hρ a₁`, `S = σ²h² a₂` and `c = cosh δ`, the kick lowers
the cosine `t` by `(A(1 - t²) + S t)/(c - A t)`. All bounds hold for every size of `δ`.
-/

open Real

namespace RTS.LargeRadius

open RTS.LyapunovStep

/-- Bounds on the coefficients, `x = δ²`. -/
theorem coeff {x : ℝ} (hx : 0 < x) : 1 ≤ a1 x ∧ 1 / 2 ≤ a2 x ∧ a2 x ≤ a1 x / 2 ∧
    cosh √x ≤ a1 x * (√x + 1) ∧ sinh √x = √x * a1 x ∧ cosh √x = 1 + x * a2 x := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ d ^ 2 = x := ⟨√x, sqrt_pos.mpr hx, sq_sqrt hx.le⟩
  have e := sqrt_sq hd.le
  simp only [a1, a2, e]
  have s1 : d < sinh d := self_lt_sinh_iff.mpr hd
  have h2 : 0 < d / 2 := by positivity
  have s2 : d / 2 < sinh (d / 2) := self_lt_sinh_iff.mpr h2
  have c2 : cosh d = 1 + 2 * sinh (d / 2) ^ 2 := by
    have := cosh_two_mul (d / 2); have := cosh_sq (d / 2)
    rw [show 2 * (d / 2) = d by ring] at *; linarith
  have sd : sinh d = 2 * sinh (d / 2) * cosh (d / 2) := by
    rw [← sinh_two_mul]; congr 1; ring
  have th : sinh (d / 2) ≤ d / 2 * cosh (d / 2) := by
    obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_slope sinh cosh h2 continuous_sinh.continuousOn
      fun y _ => hasDerivAt_sinh y
    rw [sinh_zero, sub_zero, sub_zero, eq_div_iff h2.ne'] at e
    have : cosh y ≤ cosh (d / 2) := by
      rw [cosh_le_cosh, abs_of_pos hy.1, abs_of_pos h2]; exact hy.2.le
    nlinarith
  have ex : cosh d ≤ sinh d + 1 := by
    have := cosh_sub_sinh d; have := exp_le_one_iff.mpr (neg_nonpos.mpr hd.le); linarith
  refine ⟨by rw [le_div_iff₀ hd]; linarith, ?_, ?_, ?_, by field_simp, by field_simp; ring⟩
  · rw [le_div_iff₀ (by positivity), c2]; nlinarith
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), c2, sd]
    nlinarith [mul_le_mul_of_nonneg_left th (by positivity : 0 ≤ 4 * d * sinh (d / 2))]
  · rw [div_mul_eq_mul_div, le_div_iff₀ hd]; nlinarith

/-- From `t ≤ -1/2` the kick ends below `-1/2 - g`. The condition is linear in `t`. -/
theorem kick_inward {A S c g t : ℝ} (hg : 0 ≤ g) (_hg1 : g ≤ 1 / 4) (hA : 0 < A) (hAc : A < c)
    (hS : S ≤ A / 8) (hgc : g * c ≤ A / 16) (h1 : -1 ≤ t) (h2 : t ≤ -(1 / 2)) :
    t - (A * (1 - t ^ 2) + S * t) / (c - A * t) ≤ -(1 / 2) - g := by
  have hZ : 0 < c - A * t := by nlinarith
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hZ]
  have e1 : 0 ≤ (1 / 2 - g) * (A + c) - S := by nlinarith
  have e2 : 0 ≤ (3 / 4 - g / 2) * A - S / 2 - g * c := by nlinarith
  nlinarith [mul_nonneg (by linarith : 0 ≤ -(1 / 2) - t) e1, mul_nonneg (by linarith : 0 ≤ t + 1) e2]

/-- From `t ≥ -1/2` the kick lowers `t` by at least `a (1 - t) + b`. -/
theorem kick_turn {A S c t : ℝ} (hA : 0 < A) (hAc : A < c) (hS0 : 0 ≤ S) (hS : S ≤ A / 8)
    (h1 : -(1 / 2) ≤ t) (h2 : t ≤ 1) :
    A / (8 * (c + 2 * A)) * (1 - t) + S / (2 * (c + 2 * A)) ≤
      (A * (1 - t ^ 2) + S * t) / (c - A * t) := by
  have hZ : 0 < c - A * t := by nlinarith
  have hZ' : c - A * t ≤ c + 2 * A := by nlinarith
  have hc : 0 < c + 2 * A := by linarith
  rw [le_div_iff₀ hZ]
  have s0 : 0 ≤ 1 - t := by linarith
  calc _ ≤ (A / (8 * (c + 2 * A)) * (1 - t) + S / (2 * (c + 2 * A))) * (c + 2 * A) := by gcongr
    _ = A / 8 * (1 - t) + S / 2 := by
      obtain ⟨w, hw⟩ : ∃ w, w = c + 2 * A := ⟨_, rfl⟩
      rw [← hw] at hc ⊢
      have := hc.ne'
      field_simp
      try ring
    _ ≤ _ := by
      rcases le_or_gt (1 / 2) t with h | h
      · nlinarith [mul_nonneg hA.le s0, mul_nonneg hS0 (by linarith : 0 ≤ t - 1 / 2),
          mul_nonneg (mul_nonneg hA.le s0) (by linarith : 0 ≤ t)]
      · nlinarith [mul_nonneg hA.le s0, mul_nonneg hS0 (by linarith : 0 ≤ t + 1 / 2),
          mul_nonneg (mul_nonneg hA.le s0) (by linarith : 0 ≤ t + 1 / 2)]

/-- The kick in the variables of the two lemmas. -/
theorem kick_eq {h s ρ t : ℝ} (hρ : 0 < ρ) {R Q : ℝ} (hr : rr h R Q = ρ ^ 2) (hp : pp h Q = ρ * t) :
    ee h s R Q = ρ * (t - (h * ρ * a1 (h ^ 2 * ρ ^ 2 + s) * (1 - t ^ 2) +
      s * a2 (h ^ 2 * ρ ^ 2 + s) * t) /
        (cosh √(h ^ 2 * ρ ^ 2 + s) - h * ρ * a1 (h ^ 2 * ρ ^ 2 + s) * t)) := by
  have hm : R - Q ^ 2 = ρ ^ 2 * (1 - t ^ 2) := by rw [← rr_sub h R Q, hr, hp]; ring
  have hx : xx h s R Q = h ^ 2 * ρ ^ 2 + s := by rw [xx, hr]
  rw [ee, ZZ, hx, hm, hp]
  have e1 : h * (ρ ^ 2 * (1 - t ^ 2)) * a1 (h ^ 2 * ρ ^ 2 + s) +
      s * a2 (h ^ 2 * ρ ^ 2 + s) * (ρ * t) = ρ * (h * ρ * a1 (h ^ 2 * ρ ^ 2 + s) * (1 - t ^ 2) +
      s * a2 (h ^ 2 * ρ ^ 2 + s) * t) := by ring
  have e2 : h * (ρ * t) * a1 (h ^ 2 * ρ ^ 2 + s) = h * ρ * a1 (h ^ 2 * ρ ^ 2 + s) * t := by ring
  rw [e1, e2, mul_div_assoc]; ring

/-- The size conditions of `kick_inward`, uniformly in `δ`. Here `g = (2/ρ + γr) h`. -/
theorem sizes {γn γr h ρ : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (h0 : 0 < h) (h1 : h ≤ 1)
    (h2 : 2 * γn * h ≤ 1) (h3 : γr * h ≤ 1 / 64) (hρ1 : 256 ≤ ρ) (hρ2 : 128 * γr ≤ ρ)
    (hρ3 : 8 * γn ≤ ρ) :
    let x := h ^ 2 * ρ ^ 2 + 2 * γn * h
    let A := h * ρ * a1 x
    let S := 2 * γn * h * a2 x
    let g := (2 / ρ + γr) * h
    0 < A ∧ A < cosh √x ∧ 0 < S ∧ S ≤ A / 8 ∧ 0 ≤ g ∧ g ≤ 1 / 4 ∧ g * cosh √x ≤ A / 16 := by
  intro x A S g
  have ρ0 : 0 < ρ := by linarith
  have x0 : 0 < x := by positivity
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := coeff x0
  have hρh : h * ρ < √x := lt_sqrt_of_sq_lt (by simp only [x]; nlinarith [mul_pos hγ h0])
  have hsq : √x ≤ h * ρ + 1 := by
    rw [sqrt_le_left (by positivity)]; simp only [x]; nlinarith [mul_pos h0 ρ0]
  have a10 : 0 < a1 x := by linarith
  have A0 : 0 < A := by positivity
  have e : 2 / ρ * ρ = 2 := by field_simp
  have k0 : 0 ≤ 2 / ρ + γr := by positivity
  have k1 : (2 / ρ + γr) * h ≤ 1 / 32 := by
    have : 2 / ρ ≤ 1 / 128 := by rw [div_le_div_iff₀ ρ0 (by norm_num)]; linarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 128 - 2 / ρ) h0.le]
  have k2 : (2 / ρ + γr) * 64 ≤ ρ := by
    have : 2 / ρ ≤ 1 / 128 := by rw [div_le_div_iff₀ ρ0 (by norm_num)]; linarith
    linarith
  refine ⟨A0, ?_, by positivity, ?_, by positivity, by linarith [k1], ?_⟩
  · have := sinh_lt_cosh √x
    rw [b5] at this
    exact (mul_lt_mul_of_pos_right hρh a10).trans this
  · simp only [S, A]
    have h4 := mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ 2 * γn * h)
    have h5 := mul_le_mul_of_nonneg_right hρ3 (by positivity : 0 ≤ h * a1 x)
    linarith
  · have h4 : cosh √x ≤ a1 x * (h * ρ + 2) := b4.trans (mul_le_mul_of_nonneg_left (by linarith) a10.le)
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ g)
    have h6 : g * (h * ρ + 2) ≤ h * ρ / 16 := by
      simp only [g]
      nlinarith [mul_le_mul_of_nonneg_right k1 (by positivity : 0 ≤ h * ρ),
        mul_le_mul_of_nonneg_right k2 h0.le]
    have h7 := mul_le_mul_of_nonneg_right h6 a10.le
    simp only [A]; linarith

/-- `lem:apx-large`(i): midpoint to midpoint. The next step starts from `R₁ = F1`, `Q₁ = F2`. -/
theorem inward_step {γn γr h ρ t R Q : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (h0 : 0 < h) (h1 : h ≤ 1)
    (h2 : 2 * γn * h ≤ 1) (h3 : γr * h ≤ 1 / 64) (hρ1 : 256 ≤ ρ) (hρ2 : 128 * γr ≤ ρ)
    (hρ3 : 8 * γn ≤ ρ) (hrr : rr h R Q = ρ ^ 2) (hp : pp h Q = ρ * t) (t1 : -1 ≤ t)
    (t2 : t ≤ -(1 / 2)) :
    rr h (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γr * h) R Q) ≤ (ρ - h / 4) ^ 2 ∧
    pp h (F2 h (2 * γn * h) (1 - γr * h) R Q) ≤ -(ρ / 2) := by
  have ρ0 : 0 < ρ := by linarith
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sizes hγ hr h0 h1 h2 h3 hρ1 hρ2 hρ3
  have K := kick_inward s5 s6 s1 s2 s4 s7 t1 t2
  have E := kick_eq (s := 2 * γn * h) ρ0 hrr hp
  obtain ⟨t', ht'⟩ : ∃ t', t' = t - (h * ρ * a1 (h ^ 2 * ρ ^ 2 + 2 * γn * h) * (1 - t ^ 2) +
      2 * γn * h * a2 (h ^ 2 * ρ ^ 2 + 2 * γn * h) * t) / (cosh √(h ^ 2 * ρ ^ 2 + 2 * γn * h) -
        h * ρ * a1 (h ^ 2 * ρ ^ 2 + 2 * γn * h) * t) := ⟨_, rfl⟩
  rw [← ht'] at K E
  have r' : 0 ≤ γr * h := by positivity
  have g1 : ρ * ((2 / ρ + γr) * h) = 2 * h + γr * h * ρ := by field_simp
  have w1 : ρ * t' ≤ -(ρ / 2) - 2 * h - γr * h * ρ := by nlinarith [mul_le_mul_of_nonneg_left K ρ0.le]
  constructor
  · simp only [F1, F2, rr] at hrr ⊢
    rw [E]
    have w2 : ρ * t' ≤ -(ρ / 2) := by nlinarith [mul_nonneg r' ρ0.le]
    have w3 := mul_le_mul_of_nonneg_left w2 (by nlinarith : 0 ≤ h * (2 - γr * h))
    nlinarith [mul_pos h0 ρ0, mul_nonneg r' (mul_pos h0 h0).le,
      mul_nonneg (by linarith : 0 ≤ 1 / 64 - γr * h) (mul_pos h0 ρ0).le,
      mul_nonneg (by linarith : 0 ≤ ρ - 256) h0.le, mul_nonneg (by linarith : 0 ≤ 1 - h) h0.le]
  · simp only [F2, pp]
    rw [E]
    have w3 := mul_le_mul_of_nonneg_left w1 (by linarith : 0 ≤ 1 - γr * h)
    nlinarith [mul_nonneg r' ρ0.le, mul_nonneg r' h0.le,
      mul_nonneg (by linarith : 0 ≤ 1 / 64 - γr * h) (mul_nonneg r' ρ0.le)]

/-- The kick from `t ≥ -1/2`, with explicit rates `a` and `b`. -/
theorem turn_kick {γn γr h ρ t : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (h0 : 0 < h) (h1 : h ≤ 1)
    (h2 : 2 * γn * h ≤ 1) (h3 : γr * h ≤ 1 / 64) (hρ1 : 256 ≤ ρ) (hρ2 : 128 * γr ≤ ρ)
    (hρ3 : 8 * γn ≤ ρ) (t1 : -(1 / 2) ≤ t) (t2 : t ≤ 1) :
    let x := h ^ 2 * ρ ^ 2 + 2 * γn * h
    ∃ b, 0 < b ∧ (√x ≤ 1 → γn * h / 10 ≤ b) ∧
      h * ρ / (8 * (2 + 3 * (h * ρ))) * (1 - t) + b ≤
        (h * ρ * a1 x * (1 - t ^ 2) + 2 * γn * h * a2 x * t) / (cosh √x - h * ρ * a1 x * t) := by
  intro x
  have ρ0 : 0 < ρ := by linarith
  have x0 : 0 < x := by positivity
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := coeff x0
  obtain ⟨s1, s2, s3, s4, -, -, -⟩ := sizes hγ hr h0 h1 h2 h3 hρ1 hρ2 hρ3
  have K := kick_turn s1 s2 s3.le s4 t1 t2
  have hsq : √x ≤ h * ρ + 1 := by
    rw [sqrt_le_left (by positivity)]; simp only [x]; nlinarith [mul_pos h0 ρ0]
  have a10 : 0 < a1 x := by linarith
  have w0 : 0 < h * ρ := by positivity
  have c0 := cosh_pos √x
  refine ⟨2 * γn * h * a2 x / (2 * (cosh √x + 2 * (h * ρ * a1 x))), by positivity, fun hd => ?_,
    le_trans ?_ K⟩
  · have hw : h * ρ ≤ 1 := by
      have : h * ρ < √x := lt_sqrt_of_sq_lt (by simp only [x]; nlinarith [mul_pos hγ h0])
      linarith
    have hx1 : x ≤ 1 := by
      have := sq_sqrt x0.le; nlinarith [sqrt_nonneg x]
    obtain ⟨-, c1, c2⟩ := series_bounds x0 hx1
    rw [one_mul, abs_of_pos x0, abs_le] at c1 c2
    have c3 : a1 x ≤ 3 / 2 := by
      have := cosh_sub_sinh √x
      have e1 : sinh √x ≤ 3 / 2 * √x := by
        have := (abs_le.mp (RadialStep.sinh_cosh_bounds (x := √x)
          (by rwa [abs_of_nonneg (sqrt_nonneg _)])).1).2
        rw [abs_of_nonneg (sqrt_nonneg _)] at this
        have p := sqrt_nonneg x
        have p3 : √x ^ 3 ≤ √x := by nlinarith [mul_nonneg p p, mul_nonneg p (mul_nonneg p p)]
        have p5 : √x ^ 5 ≤ √x := by
          calc √x ^ 5 = √x ^ 3 * √x ^ 2 := by ring
            _ ≤ √x * 1 := mul_le_mul p3 (by nlinarith) (by positivity) p
            _ = √x := mul_one _
        linarith
      rw [b5] at e1
      exact le_of_mul_le_mul_left (by linarith) (sqrt_pos.mpr x0)
    have c4 : cosh √x + 2 * (h * ρ * a1 x) ≤ 10 * a2 x := by
      have h5 : h * ρ * a1 x ≤ 1 * a1 x := by gcongr
      have h6 : x * a2 x ≤ 1 * a2 x := by gcongr
      rw [b6]; linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ γn * h)]
  · have h4 : cosh √x ≤ a1 x * (h * ρ + 2) :=
      b4.trans (mul_le_mul_of_nonneg_left (by linarith) a10.le)
    have h5 : h * ρ / (8 * (2 + 3 * (h * ρ))) ≤
        h * ρ * a1 x / (8 * (cosh √x + 2 * (h * ρ * a1 x))) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8 * (h * ρ))]
    have h6 := mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ 1 - t)
    simp only [x] at h6 ⊢
    linarith

/-- The drifts and the refresh between two kicks. `w` is the cosine after the kick. -/
theorem between {h κ γr ρ w ρ' t' : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (hr : 0 ≤ γr) (hκ : κ = 1 - γr * h)
    (h3 : γr * h ≤ 1 / 64) (hρ1 : 256 ≤ ρ) (w1 : -1 ≤ w) (w2 : w ≤ 1) (hρ' : 0 < ρ')
    (e1 : ρ' ^ 2 = ρ ^ 2 + (1 + κ) * (h * (ρ * w)) + (1 + κ) * h ^ 2 / 2)
    (e2 : ρ' * t' = κ * (ρ * w) + (1 + κ) * h / 2) :
    ρ' ≤ ρ + h ∧ t' ≤ w + (6 / ρ + 2 * γr) * h ∧ (0 ≤ w → (1 - 4 * h / ρ) * (1 - w) ≤ 1 - t') := by
  have ρ0 : 0 < ρ := by linarith
  have r0 : 0 ≤ γr * h := by positivity
  have κ0 : 0 < κ := by linarith
  have κ1 : κ ≤ 1 := by linarith
  have hw := mul_pos h0 ρ0
  have up : ρ' ≤ ρ + h := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [e1]
    nlinarith [mul_nonneg hw.le (by linarith : 0 ≤ 1 - w), mul_nonneg hw.le (by linarith : 0 ≤ 1 - κ),
      mul_nonneg (mul_nonneg hw.le (by linarith : 0 ≤ 1 + w)) (by linarith : 0 ≤ 1 - κ),
      mul_nonneg (mul_pos h0 h0).le (by linarith : 0 ≤ 1 - κ)]
  have lo : ρ - 2 * h ≤ ρ' := by
    refine le_of_sq_le_sq ?_ hρ'.le
    rw [e1]
    nlinarith [mul_nonneg (mul_nonneg hw.le (by linarith : 0 ≤ 1 + w)) (by linarith : 0 ≤ 1 + κ),
      mul_nonneg hw.le (by linarith : 0 ≤ 1 - κ), mul_nonneg (mul_pos h0 h0).le κ0.le,
      mul_nonneg h0.le (by linarith : 0 ≤ ρ - 256), mul_nonneg h0.le (by linarith : 0 ≤ 1 - h)]
  refine ⟨up, ?_, fun hw0 => ?_⟩
  · refine le_of_mul_le_mul_left ?_ hρ'
    rw [e2]
    have g0 : 0 ≤ (6 / ρ + 2 * γr) * h := by positivity
    have g1 : ρ * ((6 / ρ + 2 * γr) * h) = 6 * h + 2 * (γr * h) * ρ := by field_simp
    have g2 : 3 * h + γr * h * ρ ≤ ρ' * ((6 / ρ + 2 * γr) * h) := by
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : ρ / 2 ≤ ρ') g0]
    have g3 : -(2 * h) ≤ (ρ' - ρ) * w := by
      rcases le_or_gt 0 w with q | q
      · nlinarith [mul_nonneg (by linarith : 0 ≤ ρ' - ρ + 2 * h) q]
      · nlinarith [mul_nonneg (by linarith : 0 ≤ ρ + h - ρ') (by linarith : 0 ≤ -w)]
    have g4 : -(γr * h * ρ * w) ≤ γr * h * ρ := by
      nlinarith [mul_nonneg (mul_nonneg r0 ρ0.le) (by linarith : 0 ≤ 1 + w)]
    rw [hκ]; nlinarith [mul_nonneg r0 h0.le]
  · obtain ⟨ε, hε⟩ : ∃ ε, ε = h / ρ := ⟨_, rfl⟩
    have ε0 : 0 < ε := by rw [hε]; positivity
    have ε1 : ε ≤ 1 / 256 := by rw [hε, div_le_div_iff₀ ρ0 (by norm_num)]; linarith
    have eh : h = ε * ρ := by rw [hε]; field_simp
    obtain ⟨y, hy⟩ : ∃ y, y = 1 - (1 - 4 * ε) * (1 - w) := ⟨_, rfl⟩
    have y0 : 0 < y ∨ w = 0 ∧ y = 4 * ε := by left; rw [hy]; nlinarith
    have y0 : 0 < y := y0.elim id fun q => by linarith [q.2]
    have y1 : y ≤ 1 := by rw [hy]; nlinarith
    suffices t' ≤ y by rw [show 4 * h / ρ = 4 * ε by rw [hε]; ring]; linarith
    refine le_of_mul_le_mul_left (?_ : ρ' * t' ≤ ρ' * y) hρ'
    refine le_of_sq_le_sq ?_ (by positivity)
    obtain ⟨P, hP⟩ : ∃ P, P = κ * (ρ * w) + (1 + κ) * h / 2 := ⟨_, rfl⟩
    have P0 : 0 ≤ P := by rw [hP]; positivity
    have P1 : P ≤ ρ * (w + ε) := by
      rw [hP, eh]
      nlinarith [mul_nonneg (mul_nonneg ρ0.le hw0) (by linarith : 0 ≤ 1 - κ),
        mul_nonneg (mul_nonneg ρ0.le ε0.le) (by linarith : 0 ≤ 1 - κ)]
    have P2 := pow_le_pow_left₀ P0 P1 2
    have mm : ρ ^ 2 * (1 - w ^ 2) ≤ ρ' ^ 2 - P ^ 2 := by
      rw [e1, hP]
      have : 0 ≤ (1 - κ ^ 2) * (ρ * w + h / 2) ^ 2 :=
        mul_nonneg (by nlinarith) (sq_nonneg _)
      nlinarith
    rw [e2, ← hP, mul_pow]
    have key : (w + ε) ^ 2 * (1 - y ^ 2) ≤ (1 - w ^ 2) * y ^ 2 := by
      have hy' : y = w + 4 * ε * (1 - w) := by rw [hy]; ring
      have v0 : 0 ≤ 1 - w := by linarith
      have : 0 ≤ (1 + w) * (w + 4 * ε * (1 - w)) ^ 2 -
          (w + ε) ^ 2 * (1 - 4 * ε) * (1 + w + 4 * ε * (1 - w)) := by
        have : (1 + w) * (w + 4 * ε * (1 - w)) ^ 2 -
          (w + ε) ^ 2 * (1 - 4 * ε) * (1 + w + 4 * ε * (1 - w)) =
          2 * w * ε * (3 - w) + ε ^ 2 * (16 * (1 + w) * (1 - w) ^ 2 + 16 * w ^ 2 - (1 + w) +
            16 * w ^ 2 * (1 - w)) + ε ^ 3 * (8 * w + 32 * w * (1 - w)) +
            16 * ε ^ 4 * (1 - w) := by ring
        rw [this]
        have q : 0 ≤ 16 * (1 + w) * (1 - w) ^ 2 + 16 * w ^ 2 - (1 + w) + 16 * w ^ 2 * (1 - w) := by
          nlinarith [mul_nonneg hw0 v0, mul_nonneg (mul_nonneg hw0 v0) v0, sq_nonneg (w - 1 / 2)]
        have : 0 ≤ 3 - w := by linarith
        positivity
      rw [hy']
      nlinarith [mul_nonneg v0 this]
    have y2 : 0 ≤ 1 - y ^ 2 := sub_nonneg.mpr (pow_le_one₀ y0.le y1)
    have A1 := mul_le_mul_of_nonneg_right P2 y2
    have A2 := mul_le_mul_of_nonneg_right mm (sq_nonneg y)
    have A3 := mul_le_mul_of_nonneg_left key (sq_nonneg ρ)
    linarith

end RTS.LargeRadius
