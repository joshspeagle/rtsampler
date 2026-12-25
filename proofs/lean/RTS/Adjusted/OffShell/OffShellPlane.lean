import RTS.Concentration.UniformStep.KickInvariantVariables
import RTS.Bias.RandomLength.MixedSchemeTrajectories
import RTS.Bias.Shadow.ShadowGaussianFourthOrder

/-!
# Trajectories on the Gaussian and the plane (paper: `prop:off-shell`(i))

On the standard normal target a drift and an exact kick change `R = |x|²/(D-1)` and `b = x·u/√(D-1)` by maps that depend on the
dimension only through the scaled step `h/√(D-1)` (`reduce`). So the energy error of every list of drifts and kicks in dimension
`D` is `D - 1` times the energy error of the same list in the plane, with the step `h/√(D-1)` and with a start that has the same
`R` and `b` (`plane`). This is an identity for every `D ≥ 2`.
-/

open MeasureTheory Real Set
open scoped RealInnerProductSpace

namespace RTS.ShelPlane

open Sampler FlowSteps ShadowThm ShadowDensity ShadowGauss MixtWord DstarSmooth
open GaussianStart (L0)

/-! ### The recursion for `(R, b)` -/

/-- One sub-move in the reduced variables. -/
noncomputable def rstep : Sub → ℝ × ℝ → ℝ × ℝ
  | .drift a, p => (p.1 + 2 * a * p.2 + a ^ 2, p.2 + a)
  | .kick a, p => (p.1, p.2 * At (-(a * p.2)) (a ^ 2 * p.1) - a * p.1 * Bt (-(a * p.2)) (a ^ 2 * p.1))

/-- Its `log Z`. -/
noncomputable def rlog : Sub → ℝ × ℝ → ℝ
  | .drift _, _ => 0
  | .kick a, p => log (Zt (-(a * p.2)) (a ^ 2 * p.1))

/-- A list of sub-moves in the reduced variables. -/
noncomputable def rrun : List Sub → ℝ × ℝ → ℝ × ℝ
  | [], p => p
  | m :: T, p => rrun T (rstep m p)

/-- The sum of its `log Z`. -/
noncomputable def rtot : List Sub → ℝ × ℝ → ℝ
  | [], _ => 0
  | m :: T, p => rlog m p + rtot T (rstep m p)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalizer of a kick in invariant variables. -/
theorem ZK_eq (W : E) (u : Dir E) : ZK W u = Zt ⟪(u : E), W⟫ (‖W‖ ^ 2) := by
  rcases eq_or_ne W 0 with rfl | hW
  · simp [ZK, Z, Zt]
  have d0 : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have x0 : 0 < ‖W‖ ^ 2 := by positivity
  have hs : √(‖W‖ ^ 2) = ‖W‖ := sqrt_sq d0.le
  rw [ZK, Z, Zt, S_one x0, S_two x0, LyapunovStep.a1, LyapunovStep.a2, hs, inner_smul_right]
  field_simp; ring

variable [FiniteDimensional ℝ E]

/-- `(|x|²/(D-1), x·u/√(D-1))`. -/
noncomputable def red (z : Phase E) : ℝ × ℝ := (‖z.1‖ ^ 2 / (cod E : ℝ), ⟪z.1, (z.2 : E)⟫ / √(cod E : ℝ))

variable (hn : 0 < (cod E : ℝ))
include hn

/-- One sub-move. -/
theorem reduce_one (m : Sub) (h : ℝ) (z : Phase E) :
    red (act (fun _ : Unit => fld (scr (L0 : E → ℝ))) (scale h m, ()) z) = rstep (scale (h / √(cod E : ℝ)) m) (red z) ∧
      lz (fun _ : Unit => fld (scr (L0 : E → ℝ))) (scale h m, ()) z = rlog (scale (h / √(cod E : ℝ)) m) (red z) := by
  obtain ⟨n, hN⟩ : ∃ n, n = (cod E : ℝ) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = √n := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk, hN]; exact sqrt_pos.mpr hn
  have kk : n = k ^ 2 := by rw [hk, sq_sqrt (by rw [hN]; exact hn.le)]
  cases m with
  | drift a =>
    refine ⟨?_, rfl⟩
    have e1 := (split_sq z.1 (h * a) z.2).1
    have e2 := (split_sq z.1 (h * a) z.2).2
    change (‖z.1 + (h * a) • (z.2 : E)‖ ^ 2 / (cod E : ℝ), ⟪z.1 + (h * a) • (z.2 : E), (z.2 : E)⟫ / √(cod E : ℝ)) = _
    rw [e1, e2]
    simp only [scale, rstep, red, ← hN, ← hk]
    rw [kk]
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp
  | kick a =>
    have w1 : (h * a) • fld (scr (L0 : E → ℝ)) z.1 = (-(h * a / n)) • z.1 := by
      rw [fld, scr_L0, ← hN, smul_neg, smul_neg, smul_smul, neg_smul]; congr 2
    have i1 : ⟪(z.2 : E), (-(h * a / n)) • z.1⟫ = -(h * a / n) * ⟪z.1, (z.2 : E)⟫ := by
      rw [inner_smul_right, real_inner_comm]
    have i2 : ‖(-(h * a / n)) • z.1‖ ^ 2 = (h * a / n) ^ 2 * ‖z.1‖ ^ 2 := by
      rw [norm_smul, mul_pow, norm_neg, Real.norm_eq_abs, sq_abs]
    have i3 : ⟪z.1, (-(h * a / n)) • z.1⟫ = -(h * a / n) * ‖z.1‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have a1 : -(h * a / n) * ⟪z.1, (z.2 : E)⟫ = -(h / k * a * (⟪z.1, (z.2 : E)⟫ / k)) := by rw [kk]; field_simp
    have a2 : (h * a / n) ^ 2 * ‖z.1‖ ^ 2 = (h / k * a) ^ 2 * (‖z.1‖ ^ 2 / n) := by rw [kk]; field_simp
    constructor
    · change (‖z.1‖ ^ 2 / (cod E : ℝ), ⟪z.1, (KK ((h * a) • fld (scr (L0 : E → ℝ)) z.1) z.2 : E)⟫ / √(cod E : ℝ)) = _
      rw [w1, DstarMoments.inner_KK, i1, i2, i3, a1, a2]
      simp only [scale, rstep, red, ← hN, ← hk]
      refine Prod.ext rfl ?_
      simp only
      rw [kk]
      field_simp
      ring
    · change log (ZK ((h * a) • fld (scr (L0 : E → ℝ)) z.1) z.2) = _
      rw [w1, ZK_eq, i1, i2, a1, a2]
      simp only [scale, rlog, red, ← hN, ← hk]

/-- **The reduction.** The pair `(R, b)` along a list of drifts and exact kicks, and the sum of the `log Z`, depend on the
dimension only through the scaled step. -/
theorem reduce (T : List Sub) (h : ℝ) (z : Phase E) :
    red (st (fld (scr (L0 : E → ℝ))) (T.map (scale h)) z) = rrun (T.map (scale (h / √(cod E : ℝ)))) (red z) ∧
      lt (fld (scr (L0 : E → ℝ))) (T.map (scale h)) z = rtot (T.map (scale (h / √(cod E : ℝ)))) (red z) := by
  induction T generalizing z with
  | nil => exact ⟨rfl, rfl⟩
  | cons m T ih =>
    obtain ⟨a, b⟩ := reduce_one hn m h z
    obtain ⟨c, d⟩ := ih (act (fun _ : Unit => fld (scr (L0 : E → ℝ))) (scale h m, ()) z)
    constructor
    · change red (st (fld (scr (L0 : E → ℝ))) (T.map (scale h)) (act (fun _ : Unit => fld (scr (L0 : E → ℝ))) (scale h m, ()) z)) = _
      rw [c, a]; rfl
    · change lz (fun _ : Unit => fld (scr (L0 : E → ℝ))) (scale h m, ()) z +
        lt (fld (scr (L0 : E → ℝ))) (T.map (scale h)) (act (fun _ : Unit => fld (scr (L0 : E → ℝ))) (scale h m, ()) z) = _
      rw [d, a, b]; rfl

variable [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem en_red (T : List Sub) (h : ℝ) (z : Phase E) : en L0 (T.map (scale h)) z =
    cod E * (((rrun (T.map (scale (h / √(cod E : ℝ)))) (red z)).1 - (red z).1) / 2 +
      rtot (T.map (scale (h / √(cod E : ℝ)))) (red z)) := by
  obtain ⟨a, b⟩ := reduce hn T h z
  have c := congrArg Prod.fst a
  have n0 := hn.ne'
  rw [en, b, ← c]
  simp only [red, L0]
  field_simp
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The energy error in dimension `D` is `D - 1` times an energy error in the plane.** The start `y` in the plane has
`|y|² = |x|²/(D-1)` and `y·v = x·u/√(D-1)`, and the step is `h/√(D-1)`. -/
theorem plane {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] (hP : cod P = 1)
    (T : List Sub) (h : ℝ) (z : Phase E) (y : Phase P) (h1 : ‖y.1‖ ^ 2 = ‖z.1‖ ^ 2 / (cod E : ℝ))
    (h2 : ⟪y.1, (y.2 : P)⟫ = ⟪z.1, (z.2 : E)⟫ / √(cod E : ℝ)) :
    en L0 (T.map (scale h)) z = cod E * en L0 (T.map (scale (h / √(cod E : ℝ)))) y := by
  have p1 : (cod P : ℝ) = 1 := by rw [hP]; norm_num
  have r : red y = red z := by
    refine Prod.ext ?_ ?_ <;> simp only [red, p1, sqrt_one, div_one] <;> assumption
  rw [en_red hn, en_red (E := P) (by rw [p1]; exact one_pos), p1, sqrt_one, div_one, one_mul, r]

end RTS.ShelPlane
