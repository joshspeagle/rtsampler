import RTS.Dynamics.Step.StepInPlane
import RTS.Concentration.LimitMap.LimitMapFixedPoint

/-!
# The planar step in the form of `e:planar`, and smoothness of the limit map (paper: `lem:apx-reduced`(i), (iii))
-/

open Real

namespace RTS.PlanarForm

open LyapunovStep PlanarStep NoisyStep LimitMap

variable {h σ : ℝ}

/-- `e:planar`: with `g = |w|`, `Y = (p w_u + q w_n)/g`, `c = w_u/g` and the rapidity `κ h g`. -/
theorem planar (h0 : 0 < h) (hσ : 0 < σ) {p q a b τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) {g Y c : ℝ}
    (hg : g = √((-p + σ * a) ^ 2 + (-q + σ * b) ^ 2 + σ ^ 2 * τ))
    (hY : Y = (p * (-p + σ * a) + q * (-q + σ * b)) / g) (hc : c = (-p + σ * a) / g) :
    eD h σ p q a b τ κ = Y + (p - c * Y - (1 - c) * Y * exp (-(κ * h * g))) /
      (cosh (κ * h * g) + c * sinh (κ * h * g)) := by
  have W0 : 0 < (-p + σ * a) ^ 2 + (-q + σ * b) ^ 2 + σ ^ 2 * τ := by positivity
  have g0 : 0 < g := by rw [hg]; exact sqrt_pos.mpr W0
  have g2 : g ^ 2 = (-p + σ * a) ^ 2 + (-q + σ * b) ^ 2 + σ ^ 2 * τ := by rw [hg]; exact sq_sqrt W0.le
  have x0 := XX_pos (p := p) (q := q) (a := a) (b := b) h0 hσ hτ hκ
  have z0 := ZD_pos (p := p) (q := q) (a := a) (b := b) h0 hσ hτ hκ
  have hX : XX h σ p q a b τ κ = (κ * h * g) ^ 2 := by rw [XX, WW, ← g2]; ring
  have k0 : 0 < κ * h * g := by positivity
  have hs : √(XX h σ p q a b τ κ) = κ * h * g := by rw [hX]; exact sqrt_sq k0.le
  obtain ⟨e1, e2⟩ := cosh_form x0
  rw [hs] at e1 e2
  rw [hX] at e1 e2
  have wu : -p + σ * a = c * g := by rw [hc]; field_simp
  have hyw : yw σ p q a b = Y * g := by rw [yw, hY]; field_simp
  have hZ : ZD h σ p q a b τ κ = cosh (κ * h * g) + c * sinh (κ * h * g) := by
    rw [ZD, hX, wu, ← e1, ← e2]; ring
  rw [hZ] at z0
  rw [eD, hZ, hX, hyw, wu, div_eq_iff z0.ne', add_mul, div_mul_cancel₀ _ z0.ne', ← cosh_sub_sinh]
  linear_combination Y * e2 + c * Y * e1

theorem smooth_a1 {n : WithTop ℕ∞} {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ n a1 x :=
  (contDiff_sinh.contDiffAt.comp x (contDiffAt_sqrt hx.ne')).div (contDiffAt_sqrt hx.ne') (sqrt_pos.mpr hx).ne'

theorem smooth_a2 {n : WithTop ℕ∞} {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ n a2 x :=
  ((contDiff_cosh.contDiffAt.comp x (contDiffAt_sqrt hx.ne')).sub contDiffAt_const).div contDiffAt_id hx.ne'

set_option maxHeartbeats 1000000 in
/-- The normalizer `Z` and the value `e` of the limit map are smooth of every order on `{Q² ≤ R}`. -/
theorem ee_smooth {s : ℝ} (h0 : 0 < h) (hs : 0 < s) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun z : ℝ × ℝ => ee h s z.1 z.2) z := by
  have x0 := xx_pos' (h := h) hs hz
  have cX : ContDiffAt ℝ n (fun z : ℝ × ℝ => xx h s z.1 z.2) z := by
    unfold xx rr; fun_prop
  have c1 := (smooth_a1 (n := n) x0).comp z cX
  have c2 := (smooth_a2 (n := n) x0).comp z cX
  have c3 := (contDiff_cosh.contDiffAt.comp _ (contDiffAt_sqrt (n := n) x0.ne')).comp z cX
  simp only [Function.comp_def] at c1 c2 c3
  have cp : ContDiffAt ℝ n (fun z : ℝ × ℝ => pp h z.2) z := by unfold pp; fun_prop
  have cz : ContDiffAt ℝ n (fun z : ℝ × ℝ => ZZ h s z.1 z.2) z := by
    unfold ZZ
    exact c3.sub ((contDiffAt_const.mul cp).mul c1)
  have cm : ContDiffAt ℝ n (fun z : ℝ × ℝ => h * (z.1 - z.2 ^ 2)) z := by fun_prop
  unfold ee
  exact cp.sub (((cm.mul c1).add ((contDiffAt_const.mul c2).mul cp)).div cz (ZZ_pos' h0 hs hz).ne')

/-- `lem:apx-reduced`(iii): the limit map is smooth of every order at every point of `{Q² ≤ R}`. -/
theorem Fl_smooth (h0 : 0 < h) (hσ : 0 < σ) {T : ℝ} {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (Fl h σ T) z := by
  have hs : 0 < σ ^ 2 * h ^ 2 := by positivity
  have ce := ee_smooth h0 hs hz n
  have cr : ContDiffAt ℝ n (fun z : ℝ × ℝ => rr h z.1 z.2) z := by unfold rr; fun_prop
  unfold Fl F1 F2
  exact ((cr.add (contDiffAt_const.mul ce)).add contDiffAt_const).prodMk (contDiffAt_const.mul (ce.add contDiffAt_const))

end RTS.PlanarForm
