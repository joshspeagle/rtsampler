import RTS.Langevin.RadialOscillator.RadialLangevinLimit
import RTS.Langevin.CoordinateTimes.FixedLagCovariances

/-!
# The kick is strictly differentiable at the fixed point (paper: `thm:observable-times`(i), minorization)

After the kick `y·u₁/√D` is `eS` of six scalars and `√D u₁·e` is `√D SS` of five scalars. Both functions are strictly differentiable at the
limits of the scalars (`eS_strict`, `SS_strict`). `scaled` is strict differentiability at the scale `1/√D`. The coefficient of the noise in
the radial direction does not vanish for small steps (`cb_ne`).
-/

open Real Filter Topology

namespace RTS.ObsStrict

open LyapunovStep PlanarStep NoisyStep LimitLinear RadiusKick CoordStep CoordStable

/-- **Strict differentiability at the scale `1/d`.** -/
theorem scaled {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} {L : V →L[ℝ] ℝ} {p₀ : V}
    (H : HasStrictFDerivAt f L p₀) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ d : ℝ, D₀ ≤ d → ∀ p p' : V, ‖p - p₀‖ ≤ C / d →
      ‖p' - p₀‖ ≤ C / d → |d * (f p - f p') - d * L (p - p')| ≤ ε * (d * ‖p - p'‖) := by
  have o := H.isLittleO.def hε
  rw [nhds_prod_eq] at o
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp (by rw [← nhds_prod_eq] at o; exact o)
  refine ⟨(|C| + 1) / r, by positivity, fun d hd p p' hp hp' => ?_⟩
  have d0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have small : ∀ q : V, ‖q - p₀‖ ≤ C / d → dist q p₀ < r := fun q hq => by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt hq ?_
    rw [div_lt_iff₀ d0]
    have := (div_le_iff₀ r0).mp hd
    linarith [le_abs_self C]
  have := @hr (p, p') (by rw [Prod.dist_eq]; exact max_lt (small p hp) (small p' hp'))
  simp only [Real.norm_eq_abs] at this
  rw [← mul_sub, abs_mul, abs_of_pos d0]
  calc d * |f p - f p' - L (p - p')| ≤ d * (ε * ‖p - p'‖) := mul_le_mul_of_nonneg_left this d0.le
    _ = _ := by ring

variable {h σ R T : ℝ}

theorem eS_cont (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) : ContDiffAt ℝ 1 (eS h σ) (R, 0, 0, 0, 1, 1) := by
  have cw : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => √(v.1 - v.2.1 ^ 2)) (R, 0, 0, 0, 1, 1) :=
    ContDiffAt.sqrt (by fun_prop) (by simpa using hR.ne')
  have cp : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => pp h v.2.1) (R, 0, 0, 0, 1, 1) := by unfold pp; fun_prop
  have x0 : 0 < XX h σ (pp h 0) √(R - 0 ^ 2) 0 0 1 1 := XX_pos h0 hσ one_pos one_pos
  have cX : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => XX h σ (pp h v.2.1) √(v.1 - v.2.1 ^ 2) v.2.2.1 v.2.2.2.1 v.2.2.2.2.1
      v.2.2.2.2.2) (R, 0, 0, 0, 1, 1) := by unfold XX WW; fun_prop
  have c1 : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => a1 (XX h σ (pp h v.2.1) √(v.1 - v.2.1 ^ 2) v.2.2.1 v.2.2.2.1 v.2.2.2.2.1
      v.2.2.2.2.2)) (R, 0, 0, 0, 1, 1) := ContDiffAt.comp (g := a1) _ (contDiffAt_a1 x0) cX
  have c2 : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => a2 (XX h σ (pp h v.2.1) √(v.1 - v.2.1 ^ 2) v.2.2.1 v.2.2.2.1 v.2.2.2.2.1
      v.2.2.2.2.2)) (R, 0, 0, 0, 1, 1) := ContDiffAt.comp (g := a2) _ (contDiffAt_a2 x0) cX
  unfold eS eD
  refine ContDiffAt.div ?_ ?_ (ZD_pos h0 hσ one_pos one_pos).ne'
  · unfold yw; fun_prop
  · unfold ZD; fun_prop

/-- **The kick in the radial direction** is strictly differentiable at the fixed point. -/
theorem eS_strict (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) (he : ee h (σ ^ 2 * h ^ 2) R 0 = -(h / 2)) :
    ∃ L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ, HasStrictFDerivAt (eS h σ) L (R, 0, 0, 0, 1, 1) ∧
      ∀ r q a b t k : ℝ, L (r, q, a, b, t, k) =
        cR h σ R * r + cQ h σ R * q + ca h σ R * a + cb h σ R * b + ct h σ R * t + ck h σ R * k := by
  obtain ⟨L, hL, e⟩ := total h0 hσ hR he
  exact ⟨L, (eS_cont h0 hσ hR).hasStrictFDerivAt' hL one_ne_zero, e⟩

/-- The value of the kick at the fixed point. -/
theorem eS_base (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) (he : ee h (σ ^ 2 * h ^ 2) R 0 = -(h / 2)) :
    eS h σ (R, 0, 0, 0, 1, 1) = -(h / 2) := by
  have := eD_limit (R := R) (Q := 0) h0 hσ (by simpa using hR.le)
  simp only [eS]; rw [this, he]

/-- The coordinate of the velocity after the kick, in units of `1/√D`. -/
noncomputable def SS (p : (ℝ × ℝ × ℝ) × ℝ × ℝ) : ℝ := Lc p.1 * p.2.1 + Bc p.1 * p.2.2

theorem LB_cont (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) :
    ContDiffAt ℝ 1 Lc (h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)) ∧ ContDiffAt ℝ 1 Bc (h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)) := by
  have x0 : 0 < h ^ 2 * (R + h ^ 2 / 4 + σ ^ 2) := by positivity
  have cX : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => q.1 ^ 2 * q.2.1) (h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)) := by fun_prop
  have c1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => a1 (q.1 ^ 2 * q.2.1)) (h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)) :=
    ContDiffAt.comp (g := a1) _ (contDiffAt_a1 x0) cX
  have c2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => a2 (q.1 ^ 2 * q.2.1)) (h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)) :=
    ContDiffAt.comp (g := a2) _ (contDiffAt_a2 x0) cX
  have cs : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => √(q.1 ^ 2 * q.2.1)) (h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)) := cX.sqrt x0.ne'
  have cc : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => cosh √(q.1 ^ 2 * q.2.1)) (h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)) := cs.cosh
  have cZ : ContDiffAt ℝ 1 Zc (h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)) := by unfold Zc; fun_prop
  have z0 : Zc (h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)) ≠ 0 := by rw [Zc_t0 h0]; exact (Zv_pos h0 hR hσ).ne'
  constructor
  · unfold Lc; exact contDiffAt_const.div cZ z0
  · unfold Bc; exact ContDiffAt.div (by fun_prop) cZ z0

/-- **The kick in a fixed direction** is strictly differentiable at the fixed point. -/
theorem SS_strict (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) :
    ∃ L : (ℝ × ℝ × ℝ) × ℝ × ℝ →L[ℝ] ℝ, HasStrictFDerivAt SS L ((h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)), 0, 0) ∧
      ∀ q a b, L (q, a, b) = lv h σ R * a + bv h σ R * b := by
  obtain ⟨cl, cb⟩ := LB_cont h0 hσ hR
  obtain ⟨q₀, hq⟩ : ∃ q₀ : ℝ × ℝ × ℝ, q₀ = (h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)) := ⟨_, rfl⟩
  rw [← hq] at cl cb ⊢
  have l0 : Lc q₀ = lv h σ R := by rw [hq, Lc, Zc_t0 h0, lv]
  have b0 : Bc q₀ = bv h σ R := by
    have := congrArg (fun c : ℝ × ℝ × ℝ × ℝ => c.2.1) (coef_t0 (σ := σ) (T := 0) h0 hR le_rfl)
    rw [hq]; exact this
  have f1 : HasStrictFDerivAt (fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)) (q₀, 0, 0) :=
    hasStrictFDerivAt_fst
  have f2 : HasStrictFDerivAt (fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ))) (q₀, 0, 0) :=
    hasStrictFDerivAt_snd.fst
  have f3 : HasStrictFDerivAt (fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ))) (q₀, 0, 0) :=
    hasStrictFDerivAt_snd.snd
  have g1 : HasStrictFDerivAt (fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => Lc p.1) _ (q₀, 0, 0) :=
    HasStrictFDerivAt.comp (g := Lc) (q₀, (0 : ℝ), (0 : ℝ))
      (cl.hasStrictFDerivAt' (cl.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero) f1
  have g2 : HasStrictFDerivAt (fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => Bc p.1) _ (q₀, 0, 0) :=
    HasStrictFDerivAt.comp (g := Bc) (q₀, (0 : ℝ), (0 : ℝ))
      (cb.hasStrictFDerivAt' (cb.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero) f1
  refine ⟨_, (g1.fun_mul f2).fun_add (g2.fun_mul f3), fun q a b => ?_⟩
  simp [l0, b0]

theorem SS_base (q : ℝ × ℝ × ℝ) : SS (q, 0, 0) = 0 := by simp [SS]

/-- **The radial noise coefficient does not vanish** for small steps. -/
theorem cb_ne {γn γr : ℝ} (hγ : 0 < γn) (C : ℝ) : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h σ T R : ℝ, CoordNoisy.Scaled γn γr h σ T → h ≤ h₁ → 0 < R →
    |R - 1| ≤ C * h → cb h σ R ≠ 0 := by
  by_contra hc
  push Not at hc
  have c : ∀ j : ℕ, ∃ h σ T R, CoordNoisy.Scaled γn γr h σ T ∧ h ≤ 1 / ((j : ℝ) + 1) ∧ 0 < R ∧ |R - 1| ≤ C * h ∧ cb h σ R = 0 :=
    fun j => hc _ (by positivity)
  choose h σ T R a b c e f using c
  have l : Tendsto h atTop (𝓝 0) := squeeze_zero (fun j => (a j).h0.le) b tendsto_one_div_add_atTop_nhds_zero_nat
  have H : LimitLinear.Regime γn γr h σ T R := {
    h_pos := fun j => (a j).h0
    h_lim := l
    s_pos := fun j => (a j).hσ
    noise := fun j => (a j).noise
    T_nonneg := fun j => (a j).hT
    refresh := fun j => by rw [rf]; exact (a j).refresh
    R_pos := c
    R_lim := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun j => norm_nonneg _) e ?_)
      simpa using l.const_mul C }
  have t := (coeff_limits H).2.2.2.1
  have z : (fun j => cb (h j) (σ j) (R j) ^ 2 / h j) = fun _ => (0 : ℝ) := funext fun j => by rw [f j]; simp
  rw [z] at t
  have := tendsto_nhds_unique t tendsto_const_nhds
  linarith

end RTS.ObsStrict
