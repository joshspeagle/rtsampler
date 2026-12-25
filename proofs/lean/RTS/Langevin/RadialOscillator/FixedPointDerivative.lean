import RTS.Concentration.Coordinates.LimitChainLinear
import RTS.Concentration.LimitMap.CircularOrbitContraction

/-!
# The derivative of one noisy step at the fixed point (paper: `res:radial`)

`PlanarStep.eD` gives `y·u₁/√D` after the kick as a function of `(R, Q)` and of the noise variables `(a, b, τ, κ)`. `line` is its
derivative at `(R_σ, 0, 0, 0, 1, 1)` in every direction, with the coefficients `cR, cQ, ca, cb, ct, ck`, and `total` is the
Fréchet derivative. `coeff_limits` gives the coefficients for `h → 0` at fixed friction rates: `(cR, cQ - 1)/h → (-1, -γₙ)`,
`ca²/h → 0`, `cb²/h → 2 γₙ`, `ct²/h → 0`.
-/

open Real Filter Topology

namespace RTS.RadiusKick

open LyapunovStep PlanarStep NoisyStep LimitLinear LocalContraction

section defs
variable (h σ R : ℝ)

/-- The mean of `y·(-y)` in units of `D`. -/
noncomputable def y0 : ℝ := -(R + h ^ 2 / 4)
/-- The factor of the variation of the argument of `a1`, `a2`. -/
noncomputable def GG : ℝ := h * y0 h R * deriv a1 (xs h σ R) - h ^ 3 / 2 * y0 h R * deriv a2 (xs h σ R) +
  h / 2 * (a2 (xs h σ R) + xs h σ R * deriv a2 (xs h σ R) - h ^ 2 / 2 * deriv a1 (xs h σ R))
/-- The factor of the variation of `y·ĝ`. -/
noncomputable def HH : ℝ := h * a1 (xs h σ R) - h ^ 3 / 2 * a2 (xs h σ R)

noncomputable def cR : ℝ := (GG h σ R * h ^ 2 - HH h σ R) / Zv h σ R
noncomputable def cQ : ℝ :=
  (GG h σ R * h ^ 3 - h * HH h σ R + 1 - h ^ 2 * a2 (xs h σ R) * y0 h R - h ^ 2 * a1 (xs h σ R) / 2) / Zv h σ R
noncomputable def ca : ℝ :=
  σ * (HH h σ R * h / 2 - GG h σ R * h ^ 3 + h ^ 2 * a2 (xs h σ R) * y0 h R + h ^ 2 * a1 (xs h σ R) / 2) / Zv h σ R
noncomputable def cb : ℝ := σ * √R * (HH h σ R - 2 * GG h σ R * h ^ 2) / Zv h σ R
noncomputable def ct : ℝ := GG h σ R * (h ^ 2 * σ ^ 2) / Zv h σ R
noncomputable def ck : ℝ := (GG h σ R * (2 * xs h σ R) + h * a1 (xs h σ R) * y0 h R - h ^ 3 * a2 (xs h σ R) * y0 h R -
  h ^ 3 / 4 * a1 (xs h σ R)) / Zv h σ R
end defs

variable {h σ R T : ℝ}

/-- At a fixed point of the limit map `y·u₁/√D = -h/2`. -/
theorem ee_fix (h0 : 0 < h) (fix : Fl h σ T (R, 0) = (R, 0)) : ee h (σ ^ 2 * h ^ 2) R 0 = -(h / 2) := by
  have := congrArg Prod.fst fix
  simp only [Fl, F1, rr] at this
  have : h * (ee h (σ ^ 2 * h ^ 2) R 0 + h / 2) = 0 := by linear_combination this
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h h0.ne'
  · linarith

set_option maxHeartbeats 1000000 in
/-- **The derivative of the kick** at the fixed point in every direction. -/
theorem line (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) (he : ee h (σ ^ 2 * h ^ 2) R 0 = -(h / 2)) (r q a b t k : ℝ) :
    HasDerivAt (fun s : ℝ => eD h σ (pp h (s * q)) √(R + s * r - (s * q) ^ 2) (s * a) (s * b) (1 + s * t) (1 + s * k))
      (cR h σ R * r + cQ h σ R * q + ca h σ R * a + cb h σ R * b + ct h σ R * t + ck h σ R * k) 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x = xs h σ R := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact xs_pos h0 hR
  have Z0 := (Zv_pos h0 hR hσ).ne'
  have Ze := Zv_eq (σ := σ) h0 hR
  have w0 : 0 < √R := sqrt_pos.mpr hR
  have ws : √R ^ 2 = R := sq_sqrt hR.le
  obtain ⟨D1, hD1⟩ : ∃ D1, D1 = deriv a1 x := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D2, D2 = deriv a2 x := ⟨_, rfl⟩
  have d1 : HasDerivAt a1 D1 x := by rw [hD1]; exact ((contDiffAt_a1 x0).differentiableAt one_ne_zero).hasDerivAt
  have d2 : HasDerivAt a2 D2 x := by rw [hD2]; exact ((contDiffAt_a2 x0).differentiableAt one_ne_zero).hasDerivAt
  have lin : ∀ c : ℝ, HasDerivAt (fun s : ℝ => s * c) c 0 := fun c => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  have hp : HasDerivAt (fun s : ℝ => pp h (s * q)) q 0 := by
    have := (lin q).add_const (h / 2)
    exact this
  have hw : HasDerivAt (fun s : ℝ => √(R + s * r - (s * q) ^ 2)) (r / (2 * √R)) 0 := by
    have i : HasDerivAt (fun s : ℝ => R + s * r - (s * q) ^ 2) r 0 := by
      refine (((lin r).const_add R).fun_sub ((lin q).fun_pow 2)).congr_deriv ?_
      norm_num
    have := i.sqrt (by simpa using hR.ne')
    simpa using this
  have hk : HasDerivAt (fun s : ℝ => (1 + s * k) * h) (k * h) 0 := ((lin k).const_add 1).mul_const h
  have ht : HasDerivAt (fun s : ℝ => σ ^ 2 * (1 + s * t)) (σ ^ 2 * t) 0 := ((lin t).const_add 1).const_mul (σ ^ 2)
  have hA : HasDerivAt (fun s : ℝ => -pp h (s * q) + σ * (s * a)) (-q + σ * a) 0 := hp.fun_neg.fun_add ((lin a).const_mul σ)
  have hB : HasDerivAt (fun s : ℝ => -√(R + s * r - (s * q) ^ 2) + σ * (s * b)) (-(r / (2 * √R)) + σ * b) 0 :=
    hw.fun_neg.fun_add ((lin b).const_mul σ)
  have hW : HasDerivAt (fun s : ℝ => WW σ (pp h (s * q)) √(R + s * r - (s * q) ^ 2) (s * a) (s * b) (1 + s * t))
      (h * q - h * σ * a + r - 2 * σ * √R * b + σ ^ 2 * t) 0 := by
    have := ((hA.fun_pow 2).fun_add (hB.fun_pow 2)).fun_add ht
    refine this.congr_deriv ?_
    simp only [pp, zero_mul, mul_zero, add_zero, zero_add]
    norm_num
    field_simp
    ring
  have W0 : WW σ (pp h (0 * q)) √(R + 0 * r - (0 * q) ^ 2) (0 * a) (0 * b) (1 + 0 * t) = R + h ^ 2 / 4 + σ ^ 2 := by
    simp only [WW, pp, zero_mul, mul_zero, add_zero, zero_add, mul_one]
    norm_num
    rw [ws]; ring
  have hX : HasDerivAt (fun s : ℝ => XX h σ (pp h (s * q)) √(R + s * r - (s * q) ^ 2) (s * a) (s * b) (1 + s * t) (1 + s * k))
      (h ^ 2 * (h * q - h * σ * a + r - 2 * σ * √R * b + σ ^ 2 * t) + 2 * x * k) 0 := by
    have := (hk.fun_pow 2).fun_mul hW
    refine this.congr_deriv ?_
    rw [W0, hx, xs]
    norm_num
    ring
  have X0 : XX h σ (pp h (0 * q)) √(R + 0 * r - (0 * q) ^ 2) (0 * a) (0 * b) (1 + 0 * t) (1 + 0 * k) = x := by
    rw [XX, W0, hx, xs]; ring
  obtain ⟨dX, hdX⟩ : ∃ dX, dX = h ^ 2 * (h * q - h * σ * a + r - 2 * σ * √R * b + σ ^ 2 * t) + 2 * x * k := ⟨_, rfl⟩
  rw [← hdX] at hX
  have e1 : HasDerivAt (fun s : ℝ => a1 (XX h σ (pp h (s * q)) √(R + s * r - (s * q) ^ 2) (s * a) (s * b) (1 + s * t)
      (1 + s * k)))
      (D1 * dX) 0 := HasDerivAt.comp (h₂ := a1) (0 : ℝ) (by rw [X0]; exact d1) hX
  have e2 : HasDerivAt (fun s : ℝ => a2 (XX h σ (pp h (s * q)) √(R + s * r - (s * q) ^ 2) (s * a) (s * b) (1 + s * t)
      (1 + s * k)))
      (D2 * dX) 0 := HasDerivAt.comp (h₂ := a2) (0 : ℝ) (by rw [X0]; exact d2) hX
  have hy : HasDerivAt (fun s : ℝ => yw σ (pp h (s * q)) √(R + s * r - (s * q) ^ 2) (s * a) (s * b))
      (-(h * q) + h * σ / 2 * a - r + σ * √R * b) 0 := by
    have := (hp.fun_mul hA).fun_add (hw.fun_mul hB)
    refine this.congr_deriv ?_
    simp only [pp, zero_mul, mul_zero, add_zero, zero_add]
    norm_num
    field_simp
    ring
  have Y0 : yw σ (pp h (0 * q)) √(R + 0 * r - (0 * q) ^ 2) (0 * a) (0 * b) = y0 h R := by
    simp only [yw, y0, pp, zero_mul, mul_zero, add_zero, zero_add]
    norm_num
    rw [mul_self_sqrt hR.le]; ring
  have hZ : HasDerivAt (fun s : ℝ => ZD h σ (pp h (s * q)) √(R + s * r - (s * q) ^ 2) (s * a) (s * b) (1 + s * t) (1 + s * k))
      (dX * a2 x + x * (D2 * dX) + ((-(h * h / 2) * k + h * (-q + σ * a)) * a1 x + -(h * h / 2) * (D1 * dX))) 0 := by
    have := ((hX.fun_mul e2).const_add 1).fun_add ((hk.fun_mul hA).fun_mul e1)
    refine this.congr_deriv ?_
    rw [X0]
    simp only [pp, zero_mul, mul_zero, add_zero, zero_add, one_mul]
    ring
  have hN : HasDerivAt (fun s : ℝ => pp h (s * q) + (1 + s * k) * h *
        a1 (XX h σ (pp h (s * q)) √(R + s * r - (s * q) ^ 2) (s * a) (s * b) (1 + s * t) (1 + s * k)) *
          yw σ (pp h (s * q)) √(R + s * r - (s * q) ^ 2) (s * a) (s * b) + ((1 + s * k) * h) ^ 2 *
        a2 (XX h σ (pp h (s * q)) √(R + s * r - (s * q) ^ 2) (s * a) (s * b) (1 + s * t) (1 + s * k)) *
          (-pp h (s * q) + σ * (s * a)) * yw σ (pp h (s * q)) √(R + s * r - (s * q) ^ 2) (s * a) (s * b))
      (q + (h * k * a1 x * y0 h R + h * (D1 * dX) * y0 h R + h * a1 x * (-(h * q) + h * σ / 2 * a - r + σ * √R * b)) +
        (2 * h ^ 2 * k * a2 x * -(h / 2) * y0 h R + h ^ 2 * (D2 * dX) * -(h / 2) * y0 h R + h ^ 2 * a2 x * (-q + σ * a) * y0 h
            R +
          h ^ 2 * a2 x * -(h / 2) * (-(h * q) + h * σ / 2 * a - r + σ * √R * b))) 0 := by
    have := (hp.fun_add ((hk.fun_mul e1).fun_mul hy)).fun_add ((((hk.fun_pow 2).fun_mul e2).fun_mul hA).fun_mul hy)
    refine this.congr_deriv ?_
    rw [X0, Y0]
    simp only [pp, zero_mul, mul_zero, add_zero, zero_add, one_mul]
    norm_num
    ring
  have Zz : ZD h σ (pp h (0 * q)) √(R + 0 * r - (0 * q) ^ 2) (0 * a) (0 * b) (1 + 0 * t) (1 + 0 * k) = Zv h σ R := by
    rw [ZD, X0, Ze, ← hx]
    simp only [pp, zero_mul, mul_zero, add_zero, zero_add, one_mul]
    ring
  -- the value of the numerator
  have Nz : h / 2 + h * a1 x * y0 h R + h ^ 2 * a2 x * -(h / 2) * y0 h R = -(h / 2) * Zv h σ R := by
    have l := eD_limit (h := h) (σ := σ) (R := R) (Q := 0) h0 hσ (by simpa using hR.le)
    rw [he] at l
    have X1 : XX h σ (pp h 0) √(R - 0 ^ 2) 0 0 1 1 = x := by
      have := X0
      simp only [zero_mul, add_zero] at this
      exact this
    have Z1 : ZD h σ (pp h 0) √(R - 0 ^ 2) 0 0 1 1 = Zv h σ R := by
      have := Zz
      simp only [zero_mul, add_zero] at this
      exact this
    have Y1 : yw σ (pp h 0) √(R - 0 ^ 2) 0 0 = y0 h R := by
      have := Y0
      simp only [zero_mul, add_zero] at this
      exact this
    rw [eD, X1, Z1, Y1, div_eq_iff Z0] at l
    rw [← l]
    simp only [pp]; ring
  have key := hN.fun_div hZ (by rw [Zz]; exact Z0)
  refine key.congr_deriv ?_
  rw [Zz, X0, Y0]
  simp only [pp, zero_mul, mul_zero, add_zero, zero_add, one_mul]
  have Nz' : h / 2 + h * a1 x * y0 h R + h ^ 2 * a2 x * -(h / 2) * y0 h R = -(h / 2) * Zv h σ R := Nz
  rw [Nz', cR, cQ, ca, cb, ct, ck, GG, HH, ← hx, ← hD1, ← hD2, hdX]
  field_simp
  ring

/-- The kick as a function of `(R, Q, a, b, τ, κ)`. -/
noncomputable def eS (h σ : ℝ) (v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  eD h σ (pp h v.2.1) √(v.1 - v.2.1 ^ 2) v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2

section smooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v₀ : V}

theorem quot_diff {P K A Y A₁ A₂ X : V → ℝ} (h : ℝ) (dP : DifferentiableAt ℝ P v₀) (dK : DifferentiableAt ℝ K v₀)
    (dA : DifferentiableAt ℝ A v₀) (dY : DifferentiableAt ℝ Y v₀) (d1 : DifferentiableAt ℝ A₁ v₀) (d2 : DifferentiableAt ℝ A₂ v₀)
    (dX : DifferentiableAt ℝ X v₀) (hz : 1 + X v₀ * A₂ v₀ + K v₀ * h * A v₀ * A₁ v₀ ≠ 0) :
    DifferentiableAt ℝ (fun v => (P v + K v * h * A₁ v * Y v + (K v * h) ^ 2 * A₂ v * A v * Y v) /
      (1 + X v * A₂ v + K v * h * A v * A₁ v)) v₀ := by
  have a : DifferentiableAt ℝ (fun v => P v + K v * h * A₁ v * Y v + (K v * h) ^ 2 * A₂ v * A v * Y v) v₀ := by fun_prop
  have b : DifferentiableAt ℝ (fun v => 1 + X v * A₂ v + K v * h * A v * A₁ v) v₀ := by fun_prop
  simp only [div_eq_mul_inv]
  exact DifferentiableAt.fun_mul a (DifferentiableAt.fun_inv b hz)

variable {p w a b τ κ : V → ℝ}

theorem XX_diff (h σ : ℝ) (dp : DifferentiableAt ℝ p v₀) (dw : DifferentiableAt ℝ w v₀) (da : DifferentiableAt ℝ a v₀)
    (db : DifferentiableAt ℝ b v₀) (dt : DifferentiableAt ℝ τ v₀) (dk : DifferentiableAt ℝ κ v₀) :
    DifferentiableAt ℝ (fun v => XX h σ (p v) (w v) (a v) (b v) (τ v) (κ v)) v₀ := by
  unfold XX WW; fun_prop

theorem yw_diff (σ : ℝ) (dp : DifferentiableAt ℝ p v₀) (dw : DifferentiableAt ℝ w v₀) (da : DifferentiableAt ℝ a v₀)
    (db : DifferentiableAt ℝ b v₀) : DifferentiableAt ℝ (fun v => yw σ (p v) (w v) (a v) (b v)) v₀ := by
  unfold yw; fun_prop

/-- The kick depends differentiably on differentiable arguments. -/
theorem eD_diff (h0 : 0 < h) (hσ : 0 < σ) (dp : DifferentiableAt ℝ p v₀) (dw : DifferentiableAt ℝ w v₀)
    (da : DifferentiableAt ℝ a v₀)
    (db : DifferentiableAt ℝ b v₀) (dt : DifferentiableAt ℝ τ v₀) (dk : DifferentiableAt ℝ κ v₀) (t0 : 0 < τ v₀)
        (k0 : 0 < κ v₀) :
    DifferentiableAt ℝ (fun v => eD h σ (p v) (w v) (a v) (b v) (τ v) (κ v)) v₀ := by
  have x0 : 0 < XX h σ (p v₀) (w v₀) (a v₀) (b v₀) (τ v₀) (κ v₀) := XX_pos h0 hσ t0 k0
  have dX := XX_diff h σ dp dw da db dt dk
  have d1 : DifferentiableAt ℝ (fun v => a1 (XX h σ (p v) (w v) (a v) (b v) (τ v) (κ v))) v₀ :=
    DifferentiableAt.comp (g := a1) v₀ ((contDiffAt_a1 x0).differentiableAt one_ne_zero) dX
  have d2 : DifferentiableAt ℝ (fun v => a2 (XX h σ (p v) (w v) (a v) (b v) (τ v) (κ v))) v₀ :=
    DifferentiableAt.comp (g := a2) v₀ ((contDiffAt_a2 x0).differentiableAt one_ne_zero) dX
  have z0 := (ZD_pos (p := p v₀) (q := w v₀) (a := a v₀) (b := b v₀) h0 hσ t0 k0).ne'
  have dA : DifferentiableAt ℝ (fun v => -p v + σ * a v) v₀ := by fun_prop
  unfold eD ZD
  unfold ZD at z0
  exact quot_diff h dp dk dA (yw_diff σ dp dw da db) d1 d2 dX z0

end smooth

theorem eS_diff (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) : DifferentiableAt ℝ (eS h σ) (R, 0, 0, 0, 1, 1) := by
  have dp : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => pp h v.2.1) (R, 0, 0, 0, 1, 1) := by unfold pp; fun_prop
  have dw : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => √(v.1 - v.2.1 ^ 2)) (R, 0, 0, 0, 1, 1) :=
    DifferentiableAt.sqrt (by fun_prop) (by simpa using hR.ne')
  have d3 : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.1) (R, 0, 0, 0, 1, 1) := by fun_prop
  have d4 : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.2.1) (R, 0, 0, 0, 1, 1) := by fun_prop
  have d5 : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.2.2.1) (R, 0, 0, 0, 1, 1) := by fun_prop
  have d6 : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.2.2.2) (R, 0, 0, 0, 1, 1) := by fun_prop
  have := eD_diff h0 hσ dp dw d3 d4 d5 d6 one_pos one_pos
  exact this

/-- **The Fréchet derivative of the kick** at the fixed point. -/
theorem total (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) (he : ee h (σ ^ 2 * h ^ 2) R 0 = -(h / 2)) :
    ∃ L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (eS h σ) L (R, 0, 0, 0, 1, 1) ∧
      ∀ r q a b t k : ℝ, L (r, q, a, b, t, k) =
        cR h σ R * r + cQ h σ R * q + ca h σ R * a + cb h σ R * b + ct h σ R * t + ck h σ R * k := by
  refine ⟨_, (eS_diff h0 hσ hR).hasFDerivAt, fun r q a b t k => ?_⟩
  have l : HasDerivAt (fun s : ℝ => ((R, 0, 0, 0, 1, 1) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) + s • (r, q, a, b, t, k)) (r, q, a, b, t, k)
      0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const ((r, q, a, b, t, k) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)).const_add
      ((R, 0, 0, 0, 1, 1) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
    rw [one_smul] at this
    exact this
  have f : HasFDerivAt (eS h σ) (fderiv ℝ (eS h σ) (R, 0, 0, 0, 1, 1))
      (((R, 0, 0, 0, 1, 1) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) + (0 : ℝ) • (r, q, a, b, t, k)) := by
    rw [zero_smul, add_zero]; exact (eS_diff h0 hσ hR).hasFDerivAt
  have c := f.comp_hasDerivAt (0 : ℝ) l
  refine c.unique ((line h0 hσ hR he r q a b t k).congr_of_eventuallyEq (.of_forall fun s => ?_))
  simp only [Function.comp_apply, eS, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, zero_add]

/-! ### Small steps -/

/-- The derivatives of `a1` and `a2` are bounded near zero. -/
theorem deriv_bdd {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : |deriv a1 x| ≤ 2 ∧ |deriv a2 x| ≤ 2 := by
  have ev : ∀ᶠ y in 𝓝 x, 0 < y ∧ y ≤ 1 := by
    filter_upwards [lt_mem_nhds hx, gt_mem_nhds hx1] with y a b using ⟨a, b.le⟩
  constructor
  · rw [← Real.norm_eq_abs]
    refine norm_deriv_le_of_lip' (f := a1) (C := 2) (by norm_num) ?_
    filter_upwards [ev] with y hy using lip_a1 hy.1 hy.2 hx hx1.le
  · rw [← Real.norm_eq_abs]
    refine norm_deriv_le_of_lip' (f := a2) (C := 2) (by norm_num) ?_
    filter_upwards [ev] with y hy using lip_a2 hy.1 hy.2 hx hx1.le

/-- **The coefficients for small steps** at fixed friction rates. -/
theorem coeff_limits {γn γr : ℝ} {h σ T R : ℕ → ℝ} (H : LimitLinear.Regime γn γr h σ T R) :
    Tendsto (fun j => cR (h j) (σ j) (R j) / h j) atTop (𝓝 (-1)) ∧
        Tendsto (fun j => (cQ (h j) (σ j) (R j) - 1) / h j) atTop (𝓝 (-γn)) ∧
      Tendsto (fun j => ca (h j) (σ j) (R j) ^ 2 / h j) atTop (𝓝 0) ∧
      Tendsto (fun j => cb (h j) (σ j) (R j) ^ 2 / h j) atTop (𝓝 (2 * γn)) ∧
      Tendsto (fun j => ct (h j) (σ j) (R j) ^ 2 / h j) atTop (𝓝 0) := by
  have hl := H.h_lim
  have ex : ∀ j, xs (h j) (σ j) (R j) = h j * (h j * (R j + h j ^ 2 / 4) + 2 * γn) := fun j => by
    rw [xs, ← H.noise j]; ring
  have lx0 : Tendsto (fun j => xs (h j) (σ j) (R j)) atTop (𝓝 0) := by
    simp only [ex]
    have := hl.mul ((hl.mul (H.R_lim.add ((hl.pow 2).div_const 4))).add_const (2 * γn))
    simpa using this
  have xp : ∀ j, 0 < xs (h j) (σ j) (R j) := fun j => xs_pos (H.h_pos j) (H.R_pos j)
  have lx1 : Tendsto (fun j => xs (h j) (σ j) (R j)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨lx0, .of_forall xp⟩
  have l1 : Tendsto (fun j => a1 (xs (h j) (σ j) (R j))) atTop (𝓝 1) := lim_a.1.comp lx1
  have l2 : Tendsto (fun j => a2 (xs (h j) (σ j) (R j))) atTop (𝓝 (1 / 2)) := lim_a.2.comp lx1
  have zp : ∀ j, Zv (h j) (σ j) (R j) ≠ 0 := fun j => (Zv_pos (H.h_pos j) (H.R_pos j) (H.s_pos j)).ne'
  obtain ⟨la, -, lb, -⟩ := limits H
  have lz1 : Tendsto (fun j => Zv (h j) (σ j) (R j)) atTop (𝓝 1) := by
    have := lb.inv₀ one_ne_zero
    rw [inv_one] at this
    refine this.congr fun j => ?_
    rw [lv, one_div, inv_inv]
  have lz : Tendsto (fun j => (Zv (h j) (σ j) (R j) - 1) / h j) atTop (𝓝 γn) := by
    have := (la.mul lz1).neg
    rw [mul_one, neg_neg] at this
    refine this.congr fun j => ?_
    have := (H.h_pos j).ne'
    have := zp j
    rw [lv]; field_simp; ring
  have ly : Tendsto (fun j => y0 (h j) (R j)) atTop (𝓝 (-1)) := by
    have := (H.R_lim.add ((hl.pow 2).div_const 4)).neg
    simpa [y0] using this
  -- the variation of the argument does not enter
  have lG : Tendsto (fun j => GG (h j) (σ j) (R j)) atTop (𝓝 0) := by
    have b : Tendsto (fun j => h j * (|y0 (h j) (R j)| * 2 + h j ^ 2 / 2 * |y0 (h j) (R j)| * 2 +
        1 / 2 * (|a2 (xs (h j) (σ j) (R j))| + xs (h j) (σ j) (R j) * 2 + h j ^ 2 / 2 * 2))) atTop (𝓝 0) := by
      have := hl.mul (((ly.abs.mul_const 2).add ((((hl.pow 2).div_const 2).mul ly.abs).mul_const 2)).add
        (((l2.abs.add (lx0.mul_const 2)).add (((hl.pow 2).div_const 2).mul_const 2)).const_mul (1 / 2)))
      simpa using this
    refine squeeze_zero_norm' ?_ b
    filter_upwards [lx0.eventually_lt_const one_pos] with j hj
    obtain ⟨b1, b2⟩ := deriv_bdd (xp j) hj
    have h0 := H.h_pos j
    have x0 := xp j
    obtain ⟨x, hx⟩ : ∃ x, x = xs (h j) (σ j) (R j) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = y0 (h j) (R j) := ⟨_, rfl⟩
    rw [← hx] at x0 b1 b2 ⊢
    rw [← hy]
    have e : GG (h j) (σ j) (R j) = h j * (y * deriv a1 x - h j ^ 2 / 2 * y * deriv a2 x + 1 / 2 * (a2 x + x * deriv a2 x -
        h j ^ 2 / 2 * deriv a1 x)) := by rw [GG, ← hx, ← hy]; ring
    have n1 : |y * deriv a1 x| ≤ |y| * 2 := by rw [abs_mul]; gcongr
    have n2 : |h j ^ 2 / 2 * y * deriv a2 x| ≤ h j ^ 2 / 2 * |y| * 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h j ^ 2 / 2)]; gcongr
    have n3 : |x * deriv a2 x| ≤ x * 2 := by rw [abs_mul, abs_of_pos x0]; gcongr
    have n4 : |h j ^ 2 / 2 * deriv a1 x| ≤ h j ^ 2 / 2 * 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h j ^ 2 / 2)]; gcongr
    have n5 : |y * deriv a1 x - h j ^ 2 / 2 * y * deriv a2 x + 1 / 2 * (a2 x + x * deriv a2 x - h j ^ 2 / 2 * deriv a1 x)| ≤
        |y| * 2 + h j ^ 2 / 2 * |y| * 2 + 1 / 2 * (|a2 x| + x * 2 + h j ^ 2 / 2 * 2) := by
      have m1 := abs_le.mp n1; have m2 := abs_le.mp n2; have m3 := abs_le.mp n3; have m4 := abs_le.mp n4
      have m5 := neg_abs_le (a2 x); have m6 := le_abs_self (a2 x)
      rw [abs_le]; constructor <;> linarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2]
    rw [e, norm_mul, Real.norm_of_nonneg h0.le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left n5 h0.le
  have lH : Tendsto (fun j => HH (h j) (σ j) (R j) / h j) atTop (𝓝 1) := by
    have := l1.sub (((hl.pow 2).div_const 2).mul l2)
    rw [show (1 : ℝ) - 0 ^ 2 / 2 * (1 / 2) = 1 by norm_num] at this
    refine this.congr fun j => ?_
    have := (H.h_pos j).ne'
    rw [HH]; field_simp
  have hn := H.noise
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := ((lG.mul hl).sub lH).div lz1 one_ne_zero
    rw [show ((0 : ℝ) * 0 - 1) / 1 = -1 by norm_num] at this
    refine this.congr fun j => ?_
    have := (H.h_pos j).ne'
    have := zp j
    simp only [Pi.div_apply]
    rw [cR]; field_simp
  · have := ((((((lG.mul (hl.pow 2)).sub (lH.mul hl)).sub ((hl.mul l2).mul ly)).sub ((hl.mul l1).div_const 2)).sub lz)).div lz1
        one_ne_zero
    rw [show ((0 : ℝ) * 0 ^ 2 - 1 * 0 - 0 * (1 / 2) * -1 - 0 * 1 / 2 - γn) / 1 = -γn by ring] at this
    refine this.congr fun j => ?_
    have := (H.h_pos j).ne'
    have := zp j
    simp only [Pi.div_apply]
    rw [cQ]; field_simp; ring
  · have := (((((lH.mul hl).div_const 2).sub (lG.mul (hl.pow 2))).add ((hl.mul l2).mul ly)).add ((hl.mul l1).div_const 2)).div
        lz1
      one_ne_zero
    have := (this.pow 2).const_mul (2 * γn)
    rw [show 2 * γn * (((1 : ℝ) * 0 / 2 - 0 * 0 ^ 2 + 0 * (1 / 2) * -1 + 0 * 1 / 2) / 1) ^ 2 = 0 by ring] at this
    refine this.congr fun j => ?_
    have := (H.h_pos j).ne'
    have := zp j
    simp only [Pi.div_apply]
    rw [ca, ← hn j]; field_simp
  · have := ((lH.sub ((lG.mul hl).const_mul 2)).div lz1 one_ne_zero)
    have := ((this.pow 2).mul H.R_lim).const_mul (2 * γn)
    rw [show 2 * γn * ((((1 : ℝ) - 2 * (0 * 0)) / 1) ^ 2 * 1) = 2 * γn by ring] at this
    refine this.congr fun j => ?_
    have := (H.h_pos j).ne'
    have := zp j
    have ws := Real.sq_sqrt (H.R_pos j).le
    simp only [Pi.div_apply]
    rw [cb, ← hn j, div_pow, div_pow, mul_pow, mul_pow, ws]; field_simp
  · have := ((lG.pow 2).mul hl).mul_const ((2 * γn) ^ 2)
    have := this.div (lz1.pow 2) (by norm_num)
    rw [show ((0 : ℝ) ^ 2 * 0 * (2 * γn) ^ 2) / 1 ^ 2 = 0 by ring] at this
    refine this.congr fun j => ?_
    have := (H.h_pos j).ne'
    have := zp j
    simp only [Pi.div_apply]
    rw [ct, ← hn j]; field_simp

end RTS.RadiusKick
