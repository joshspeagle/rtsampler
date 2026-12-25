import RTS.Dynamics.Step.StepInPlane

/-!
# Return from large radius with noise (paper: `lem:apx-drift`, deterministic part)

On the event that the noise components are of typical size, a kick at large radius ends with
`y·u₁/√D ≤ -3/4 |y|/√D`, and two steps lower `√R` by at least `h/10`.
-/

open Real

namespace RTS.NoisyDrift

open RTS.LyapunovStep RTS.PlanarStep

variable {h σ : ℝ}

/-- `eD` in terms of the length `g` of the field, its cosine `c` with `u`, and `Y = y·ŵ/√D`. -/
theorem eD_polar (h0 : 0 < h) (hσ : 0 < σ) {p q a b τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) :
    let g := √(WW σ p q a b τ)
    let c := (-p + σ * a) / g
    let Y := yw σ p q a b / g
    0 < g ∧ ZD h σ p q a b τ κ = cosh (κ * h * g) + c * sinh (κ * h * g) ∧
      eD h σ p q a b τ κ =
        Y + (p - c * Y - Y * (1 - c) * exp (-(κ * h * g))) / ZD h σ p q a b τ κ := by
  intro g c Y
  have W0 : 0 < WW σ p q a b τ := by unfold WW; positivity
  have g0 : 0 < g := sqrt_pos.mpr W0
  have g2 : g ^ 2 = WW σ p q a b τ := sq_sqrt W0.le
  have x0 := XX_pos (p := p) (q := q) (a := a) (b := b) h0 hσ hτ hκ
  have hX : √(XX h σ p q a b τ κ) = κ * h * g := by
    rw [XX, ← g2, ← mul_pow, sqrt_sq (by positivity)]
  obtain ⟨e1, e2⟩ := cosh_form x0
  have XE : XX h σ p q a b τ κ = (κ * h) ^ 2 * g ^ 2 := by rw [XX, g2]
  rw [hX] at e1 e2
  have ex : exp (-(κ * h * g)) = cosh (κ * h * g) - sinh (κ * h * g) := (cosh_sub_sinh _).symm
  have cg : -p + σ * a = c * g := by simp only [c]; field_simp
  have Yg : yw σ p q a b = Y * g := by simp only [Y]; field_simp
  have hc : cosh (κ * h * g) - 1 = (κ * h) ^ 2 * g ^ 2 * a2 (XX h σ p q a b τ κ) := by
    rw [← e1, ← XE]; ring
  have hZ : ZD h σ p q a b τ κ = cosh (κ * h * g) + c * sinh (κ * h * g) := by
    rw [ZD, e1, cg, ← e2]; ring
  refine ⟨g0, hZ, ?_⟩
  have z0 := ZD_pos (p := p) (q := q) (a := a) (b := b) h0 hσ hτ hκ
  have n1 : p + κ * h * a1 (XX h σ p q a b τ κ) * (Y * g) +
      (κ * h) ^ 2 * a2 (XX h σ p q a b τ κ) * (c * g) * (Y * g) =
      p + Y * (sinh (κ * h * g) + c * (cosh (κ * h * g) - 1)) := by rw [hc, ← e2]; ring
  rw [eD, cg, Yg, n1, div_eq_iff z0.ne', add_mul, div_mul_cancel₀ _ z0.ne', hZ, ex]
  ring

theorem cauchy (p q x y : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (p * x + q * y) ^ 2 ≤ (p ^ 2 + q ^ 2) * (x ^ 2 + y ^ 2 + w) := by
  have := mul_nonneg (add_nonneg (sq_nonneg p) (sq_nonneg q)) hw
  nlinarith [sq_nonneg (p * y - q * x)]

theorem sinh_big {x y : ℝ} (hx : 2 ≤ x) (hy : x ≤ y) : x ^ 4 / 96 ≤ sinh y := by
  have m : sinh x ≤ sinh y := sinh_le_sinh.mpr hy
  have e1 := pow_div_factorial_le_exp x (by linarith) 4
  have e2 : exp (-x) ≤ 1 / 2 := by
    have := add_one_le_exp x
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e4 := add_one_le_exp x
  rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at e1
  have : sinh x = (exp x - exp (-x)) / 2 := sinh_eq _
  linarith

theorem normalizer_big {c g δ : ℝ} (hσ : 0 < σ) (h0 : 0 < h) (c1 : c ^ 2 < 1)
    (c2 : c ^ 2 * g ^ 2 + σ ^ 2 / 2 ≤ g ^ 2) (hg : 2 ≤ h * g) (hδ : h * g ≤ δ)
    (h6 : 100 ≤ σ * h ^ 2 * g) : 24 ≤ cosh δ + c * sinh δ := by
  have c3 := abs_lt.mp ((sq_lt_one_iff_abs_lt_one c).mp c1)
  have cp : 0 < 1 + c := by linarith
  have k3 : σ ^ 2 / 4 ≤ (1 + c) * g ^ 2 := by
    have : (1 - c) * ((1 + c) * g ^ 2) ≤ 2 * ((1 + c) * g ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have k4 := mul_le_mul_of_nonneg_left (sinh_big hg hδ) cp.le
  have k5 := mul_le_mul_of_nonneg_right k3 (by positivity : 0 ≤ h ^ 4 * g ^ 2 / 96)
  have k6 := pow_le_pow_left₀ (by norm_num) h6 2
  have e : σ ^ 2 / 4 * (h ^ 4 * g ^ 2 / 96) = (σ * h ^ 2 * g) ^ 2 / 384 := by ring
  have e' : (1 + c) * g ^ 2 * (h ^ 4 * g ^ 2 / 96) = (1 + c) * ((h * g) ^ 4 / 96) := by ring
  linarith [sinh_lt_cosh δ]

set_option maxHeartbeats 1000000 in
theorem kick_far (h0 : 0 < h) (hσ : 0 < σ) : ∃ ρW, 0 < ρW ∧ ∀ ρ p q a b τ κ : ℝ, ρW ≤ ρ →
    p ^ 2 + q ^ 2 = ρ ^ 2 → |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → 1 / 2 ≤ τ → τ ≤ 2 → 1 ≤ κ →
      eD h σ p q a b τ κ ≤ -(3 / 4 * ρ) := by
  refine ⟨22 * σ + 4 / h + 200 / (σ * h ^ 2), by positivity,
    fun ρ p q a b τ κ hρ hpq ha hb hτ hτ2 hκ => ?_⟩
  have k1 : 0 < 4 / h := by positivity
  have k2 : 0 < 200 / (σ * h ^ 2) := by positivity
  have ρ1 : 22 * σ ≤ ρ := by linarith
  have ρ2 : 4 ≤ h * ρ := by
    have : 4 / h ≤ ρ := by linarith
    rwa [div_le_iff₀' h0] at this
  have ρ3 : 200 ≤ σ * h ^ 2 * ρ := by
    have : 200 / (σ * h ^ 2) ≤ ρ := by linarith
    rwa [div_le_iff₀' (by positivity)] at this
  have ρ0 : 0 < ρ := by linarith
  have τ0 : 0 < τ := by linarith
  have κ0 : 0 < κ := by linarith
  obtain ⟨g0, hZ, he⟩ := eD_polar (p := p) (q := q) (a := a) (b := b) h0 hσ τ0 κ0
  have g2 : √(WW σ p q a b τ) ^ 2 = WW σ p q a b τ := sq_sqrt (by unfold WW; positivity)
  have z0 := ZD_pos (p := p) (q := q) (a := a) (b := b) h0 hσ τ0 κ0
  generalize √(WW σ p q a b τ) = g at *
  have a2' : a ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have b2' : b ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
  -- Cauchy-Schwarz in the plane
  have cs1 : (p * a + q * b) ^ 2 ≤ ρ ^ 2 := by
    nlinarith [sq_nonneg (p * b - q * a), mul_le_mul_of_nonneg_left (add_le_add a2' b2') (sq_nonneg ρ)]
  have cs2 := abs_le.mp (abs_le_of_sq_le_sq cs1 ρ0.le)
  have eyw : yw σ p q a b = -ρ ^ 2 + σ * (p * a + q * b) := by rw [yw, ← hpq]; ring
  have eW : WW σ p q a b τ = ρ ^ 2 - 2 * σ * (p * a + q * b) + σ ^ 2 * (a ^ 2 + b ^ 2 + τ) := by
    rw [WW, ← hpq]; ring
  have gu : g ≤ ρ + 2 * σ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [g2, eW]
    nlinarith [mul_le_mul_of_nonneg_left cs2.1 hσ.le,
      mul_le_mul_of_nonneg_left (by linarith : a ^ 2 + b ^ 2 + τ ≤ 3) (sq_nonneg σ), mul_pos hσ ρ0]
  have gl : ρ / 2 ≤ g := by
    refine le_of_sq_le_sq ?_ g0.le
    rw [g2, eW]
    nlinarith [mul_le_mul_of_nonneg_left cs2.2 hσ.le, mul_pos hσ ρ0,
      mul_nonneg (sq_nonneg σ) (by positivity : 0 ≤ a ^ 2 + b ^ 2 + τ),
      mul_le_mul_of_nonneg_right ρ1 ρ0.le]
  obtain ⟨c, hc⟩ : ∃ c, c = (-p + σ * a) / g := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = yw σ p q a b / g := ⟨_, rfl⟩
  rw [← hc] at hZ
  rw [← hc, ← hY] at he
  have cg : c * g = -p + σ * a := by rw [hc]; field_simp
  have Yg : Y * g = yw σ p q a b := by rw [hY]; field_simp
  have Y1 : Y ≤ -(7 / 8 * ρ) := by
    rw [hY, div_le_iff₀ g0, eyw]
    nlinarith [mul_le_mul_of_nonneg_left cs2.2 hσ.le, mul_le_mul_of_nonneg_left gu ρ0.le,
      mul_le_mul_of_nonneg_right ρ1 ρ0.le]
  have Y2 : -ρ ≤ Y := by
    rw [hY, le_div_iff₀ g0]
    have : yw σ p q a b ^ 2 ≤ (ρ * g) ^ 2 := by
      rw [mul_pow, g2, ← hpq, yw, WW]
      exact cauchy _ _ _ _ (by positivity)
    linarith [(abs_le.mp (abs_le_of_sq_le_sq this (by positivity))).1]
  have c2 : c ^ 2 * g ^ 2 + σ ^ 2 / 2 ≤ g ^ 2 := by
    rw [← mul_pow, cg, g2, WW]
    nlinarith [sq_nonneg (-q + σ * b), mul_le_mul_of_nonneg_left hτ (sq_nonneg σ)]
  have c1 : c ^ 2 < 1 := by
    by_contra hh
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.mp hh) (sq_nonneg g), pow_pos hσ 2]
  have c3 := abs_lt.mp ((sq_lt_one_iff_abs_lt_one c).mp c1)
  -- the normalizer is large
  have x1 : h * g ≤ κ * h * g := by nlinarith [mul_pos h0 g0]
  have x2 : 2 ≤ h * g := by nlinarith [mul_le_mul_of_nonneg_left gl h0.le]
  have Z1 : 24 ≤ ZD h σ p q a b τ κ := by
    rw [hZ]
    exact normalizer_big hσ h0 c1 c2 x2 x1
      (by nlinarith [mul_le_mul_of_nonneg_left gl (by positivity : 0 ≤ σ * h ^ 2)])
  have ex : exp (-(κ * h * g)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have num : p - c * Y - Y * (1 - c) * exp (-(κ * h * g)) ≤ 3 * ρ := by
    have p1 : p ≤ ρ := (abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg q]) ρ0.le)).2
    have q1 : -Y * (1 - c) * exp (-(κ * h * g)) ≤ -Y * (1 - c) * 1 :=
      mul_le_mul_of_nonneg_left ex (mul_nonneg (by linarith) (by linarith))
    nlinarith [mul_nonneg (by linarith : 0 ≤ -Y) (by linarith : 0 ≤ 1 + c)]
  have : (p - c * Y - Y * (1 - c) * exp (-(κ * h * g))) / ZD h σ p q a b τ κ ≤ ρ / 8 := by
    rw [div_le_iff₀ z0]; nlinarith
  rw [he]; linarith

/-- The radius after one step, from the value `e` of the kick. -/
noncomputable def radN (h r e : ℝ) : ℝ := r + h * e + h ^ 2 / 4

/-- Two steps. `R, Q` start, `e₁` first kick, `Q₁` after the refresh, `e₂` second kick. -/
theorem two_steps {R Q R₁ Q₁ e₁ e₂ ρ₁ ρ₂ : ℝ} (h0 : 0 < h) (hR : (20 * h) ^ 2 ≤ R)
    (hQ : Q ^ 2 ≤ R) (p1 : 0 ≤ ρ₁) (p2 : 0 ≤ ρ₂) (r1 : ρ₁ ^ 2 = rr h R Q)
    (k1 : e₁ ≤ -(3 / 4 * ρ₁)) (s1 : R₁ = radN h (ρ₁ ^ 2) e₁) (s1' : 0 ≤ R₁)
    (q1 : Q₁ ≤ √R₁ / 10) (r2 : ρ₂ ^ 2 = rr h R₁ Q₁) (k2 : e₂ ≤ -(3 / 4 * ρ₂)) :
    √(radN h (ρ₂ ^ 2) e₂) ≤ √R - h / 10 := by
  have R0 : 0 ≤ R := (sq_nonneg _).trans hR
  obtain ⟨s, hs⟩ : ∃ s, s = √R := ⟨_, rfl⟩
  have s2 : s ^ 2 = R := by rw [hs]; exact sq_sqrt R0
  have s0 : 0 ≤ s := by rw [hs]; exact sqrt_nonneg _
  have sh : 20 * h ≤ s := by rw [hs]; exact le_sqrt_of_sq_le hR
  obtain ⟨u, hu⟩ : ∃ u, u = √R₁ := ⟨_, rfl⟩
  have u2 : u ^ 2 = R₁ := by rw [hu]; exact sq_sqrt s1'
  have u0 : 0 ≤ u := by rw [hu]; exact sqrt_nonneg _
  rw [← hs]; rw [← hu] at q1
  have Qs := (abs_le.mp (abs_le_of_sq_le_sq (hQ.trans_eq s2.symm) s0))
  have a1 : ρ₁ ≤ s + h / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [r1, rr, ← s2]; nlinarith [mul_le_mul_of_nonneg_left Qs.2 h0.le]
  have a2 : s - h / 2 ≤ ρ₁ := by
    refine le_of_sq_le_sq ?_ p1
    rw [r1, rr, ← s2]; nlinarith [mul_le_mul_of_nonneg_left Qs.1 h0.le]
  have b1 : u ≤ ρ₁ - 9 / 25 * h := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [u2, s1, radN]
    nlinarith [mul_le_mul_of_nonneg_left k1 h0.le, mul_le_mul_of_nonneg_left a2 h0.le,
      mul_le_mul_of_nonneg_left sh h0.le]
  have c1 : ρ₂ ≤ s + h / 5 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [r2, rr, ← u2]
    have : u ≤ s + 7 / 50 * h := by linarith
    have := pow_le_pow_left₀ u0 this 2
    nlinarith [mul_le_mul_of_nonneg_left q1 h0.le, mul_le_mul_of_nonneg_left sh h0.le]
  rw [sqrt_le_left (by linarith), radN]
  rcases le_or_gt (s / 2) ρ₂ with g | g
  · have : ρ₂ ^ 2 - 3 / 4 * h * ρ₂ ≤ (s + h / 5) ^ 2 - 3 / 4 * h * (s + h / 5) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr c1) (by linarith : 0 ≤ ρ₂ + (s + h / 5) - 3 / 4 * h)]
    nlinarith [mul_le_mul_of_nonneg_left k2 h0.le, mul_le_mul_of_nonneg_left sh h0.le]
  · nlinarith [mul_le_mul_of_nonneg_left k2 h0.le, mul_nonneg h0.le p2,
      mul_le_mul_of_nonneg_left sh h0.le, pow_le_pow_left₀ p2 g.le 2]

end RTS.NoisyDrift
