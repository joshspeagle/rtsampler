import RTS.Bias.NoisySchemes.NoisyRandomStepErgodic
import RTS.Bias.NoisySchemes.NoisyWordsNearFlow
import RTS.Adjusted.FarStarts.FarAdjustedChain

/-!
# Trajectories that start far from the mode with a kick (paper: `prop:kdk-ergodic`)

A trajectory is a list of drifts and kicks with nonnegative arcs and the same total arc `ℓ ≤ S` of the drifts and of the kicks.
Far from the mode the field is almost constant along the trajectory, `s ≈ σ e` with a large `σ`. Let `Δ` be the displacement.

* `dpass`: the deficit `ℓ - Δ · e` is at most the first deficit `1 - u · e` times the weight `lag`, up to `O(1/σ)`.
* `lag_word`, `lag_kick`: `lag` is at most `t + 1/β` for steps of size `t`, where `β` is proportional to `σ`, and at most
  `(1 + 1/b)/β` if the first step starts with a kick of arc `b t`. The second bound does not depend on `t`.
* `en_up`: the energy error is at most `σ (ℓ - Δ · e)` plus a constant. So it is bounded if the first step starts with a kick,
  uniformly in the step size (`far_move`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.KergFar

open Sampler FlowSteps ShadowThm ShadowDensity BiasTame BiasDrift BiasKernel MixtWord NmixErg

section words

/-- The sub-moves of a trajectory of length at most `S`: all arcs are nonnegative, and the drifts and the kicks have the same
total arc. -/
structure Traj (S : ℝ) (T : List Sub) : Prop where
  pos : Pos T
  eq : ksum T = dsum T
  le : dsum T ≤ S

theorem Traj.len {S : ℝ} {T : List Sub} (h : Traj S T) : darc T = dsum T ∧ karc T = dsum T ∧ 0 ≤ dsum T :=
  ⟨h.pos.dsum, by rw [karc_pos h.pos, h.eq], by rw [← h.pos.dsum]; exact darc_nonneg T⟩

theorem decay (y : ℝ) : (1 + y) * exp (-y) ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp y) (exp_pos (-y)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h1
  linarith

theorem decay_mul {β t : ℝ} (β0 : 0 < β) : exp (-(β * t)) * (t + 1 / β) ≤ 1 / β := by
  have h2 := mul_le_mul_of_nonneg_right (decay (β * t)) (by positivity : 0 ≤ 1 / β)
  have h3 : exp (-(β * t)) * (t + 1 / β) = (1 + β * t) * exp (-(β * t)) * (1 / β) := by field_simp; ring
  linarith

variable {J : Type*} {l : J → List Sub}

/-- The steps of a trajectory have the total arcs `n t`. -/
theorem traj_word (hl : ∀ j, Pos (l j)) (hd : ∀ j, dsum (l j) = 1) (hk : ∀ j, ksum (l j) = 1) {t : ℝ} (t0 : 0 ≤ t) (w : List J) :
    Pos (mw l t w) ∧ dsum (mw l t w) = w.length * t ∧ ksum (mw l t w) = w.length * t := by
  have p : Pos (mw l t w) := by
    induction w with
    | nil => trivial
    | cons j w ih => rw [mw_cons]; exact NmixMerge.pos_app.mpr ⟨NmixNear.pos_scale t0 (hl j), ih⟩
  refine ⟨p, ?_, ?_⟩
  · rw [← p.dsum, darc_mw t0 (fun j => by rw [(hl j).dsum, hd])]
  · rw [← karc_pos p, karc_mw t0 (fun j => by rw [karc_pos (hl j), hk])]

/-- The weight of the first deficit for steps of size `t`. -/
theorem lag_word (hl : ∀ j, Pos (l j)) (hd : ∀ j, dsum (l j) = 1) (hk : ∀ j, ksum (l j) = 1) {β t : ℝ} (β0 : 0 < β) (t0 : 0 ≤ t)
    (w : List J) : lag β (mw l t w) ≤ t + 1 / β := by
  induction w with
  | nil => simp only [mw_nil, lag]; positivity
  | cons j w ih =>
    have p := NmixNear.pos_scale t0 (hl j)
    rw [mw_cons]
    refine (lag_app β0.le p (traj_word hl hd hk t0 w).1).trans ?_
    rw [darc_scale t0, (hl j).dsum, hd, ksum_scale, hk, mul_one]
    have h1 := mul_le_mul_of_nonneg_left ih (exp_pos (-(β * t))).le
    have h2 := decay_mul (t := t) β0
    linarith

/-- **The weight of the first deficit if the first step starts with a kick.** The bound does not depend on the step size. -/
theorem lag_kick (hl : ∀ j, Pos (l j)) (hd : ∀ j, dsum (l j) = 1) (hk : ∀ j, ksum (l j) = 1) {β t : ℝ} (β0 : 0 < β) (t0 : 0 ≤ t)
    {j : J} {b : ℝ} {R : List Sub} (hj : l j = .kick b :: R) (b0 : 0 < b) (w : List J) :
    lag β (mw l t (j :: w)) ≤ (1 + 1 / b) / β := by
  have pR : Pos R := by have := hl j; rw [hj] at this; exact this.2
  have dR : dsum R = 1 := by have := hd j; rw [hj] at this; exact this
  have kR : ksum R = 1 - b := by have := hk j; rw [hj] at this; simp only [FlowSteps.ksum] at this; linarith
  have p := NmixNear.pos_scale t0 pR
  have a := lag_app β0.le p (traj_word hl hd hk t0 w).1
  rw [darc_scale t0, pR.dsum, dR, ksum_scale, kR, mul_one] at a
  rw [mw_cons, hj]
  simp only [List.map_cons, scale, List.cons_append, lag]
  have e1 : exp (-(β * (t * b))) * exp (-(β * (t * (1 - b)))) = exp (-(β * t)) := by rw [← exp_add]; congr 1; ring
  have h1 := mul_le_mul_of_nonneg_left a (exp_pos (-(β * (t * b)))).le
  have h2 := mul_le_mul_of_nonneg_left (lag_word hl hd hk β0 t0 w) (exp_pos (-(β * t))).le
  have h3 := decay_mul (t := t) β0
  have h4 : exp (-(β * (t * b))) * t ≤ 1 / (β * b) := by
    have := decay_mul (β := β * b) (t := t) (by positivity)
    rw [show β * b * t = β * (t * b) by ring] at this
    have q := mul_nonneg (exp_pos (-(β * (t * b)))).le (by positivity : 0 ≤ 1 / (β * b))
    linarith
  have h5 : (1 + 1 / b) / β = 1 / β + 1 / (β * b) := by field_simp
  have h6 : exp (-(β * (t * b))) * (t + exp (-(β * (t * (1 - b)))) * lag β (mw l t w)) =
      exp (-(β * (t * b))) * t + exp (-(β * t)) * lag β (mw l t w) := by rw [← e1]; ring
  rw [mul_comm t b] at h1 h4 h6 ⊢
  linarith

end words

section pass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The displacement in the direction of a strong field.** -/
theorem dpass {e x₀ : E} (he : ‖e‖ = 1) {c σ₀ G κ S : ℝ} (c0 : 0 ≤ c) (s0 : 0 < σ₀) (κ0 : 0 ≤ κ) {F : E → E}
    (hF : ∀ y : E, ‖y - x₀‖ ≤ S → ∃ d, ‖d‖ ≤ G ∧ F y = c • (σ₀ • e + d)) (l : List Sub) (hl : Pos l) :
    ∀ z : Phase E, ‖z.1 - x₀‖ + darc l ≤ S → dv e z.2 + c * G ^ 2 / (2 * σ₀) * ksum l ≤ 2 - κ →
      darc l - ⟪(st F l z).1 - z.1, e⟫ ≤ lag (c * σ₀ * κ / 2) l * dv e z.2 + darc l * (c * G ^ 2 / (2 * σ₀) * ksum l) := by
  obtain ⟨β, hβ⟩ : ∃ β, β = c * σ₀ * κ / 2 := ⟨_, rfl⟩
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  obtain ⟨w, hw⟩ : ∃ w, w = c * G ^ 2 / (2 * σ₀) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  rw [← hβ, ← hw]
  induction l with
  | nil =>
    intro z _ _
    have e0 : st F [] z = z := rfl
    rw [e0]; simp [darc, lag]
  | cons s l ih =>
    intro z h1 h2
    cases s with
    | drift a =>
      obtain ⟨a0, hl'⟩ := hl
      have Y0 : 0 ≤ w * FlowSteps.ksum l := mul_nonneg w0 hl'.ksum
      simp only [darc, abs_of_nonneg a0, FlowSteps.ksum, lag] at h1 h2 ⊢
      have e1 : st F (.drift a :: l) z = st F l (z.1 + a • (z.2 : E), z.2) := rfl
      have n1 : ‖a • (z.2 : E)‖ = a := by rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg a0]
      have i := ih hl' (z.1 + a • (z.2 : E), z.2) (by
        have e2 : z.1 + a • (z.2 : E) - x₀ = (z.1 - x₀) + a • (z.2 : E) := by abel
        change ‖z.1 + a • (z.2 : E) - x₀‖ + darc l ≤ S
        rw [e2]
        have := norm_add_le (z.1 - x₀) (a • (z.2 : E))
        rw [n1] at this; linarith) h2
      rw [e1]
      have e3 : (st F l (z.1 + a • (z.2 : E), z.2)).1 - z.1 =
          ((st F l (z.1 + a • (z.2 : E), z.2)).1 - (z.1 + a • (z.2 : E))) + a • (z.2 : E) := by abel
      rw [e3, inner_add_left, real_inner_smul_left]
      have e4 : ⟪(z.2 : E), e⟫ = 1 - dv e z.2 := by unfold dv; ring
      rw [e4]
      have p := mul_nonneg a0 Y0
      simp only at i
      linarith
    | kick b =>
      obtain ⟨b0, hl'⟩ := hl
      have Y0 : 0 ≤ w * FlowSteps.ksum l := mul_nonneg w0 hl'.ksum
      simp only [darc, FlowSteps.ksum, lag] at h1 h2 ⊢
      have e1 : st F (.kick b :: l) z = st F l (z.1, KK (b • F z.1) z.2) := rfl
      obtain ⟨d, hd, eF⟩ := hF z.1 (by have := darc_nonneg l; linarith)
      have ew : b • F z.1 = (b * c) • (σ₀ • e + d) := by rw [eF, smul_smul]
      have ε0 : 0 ≤ w * b := mul_nonneg w0 b0
      have ee : b * c * G ^ 2 / (2 * σ₀) = w * b := by rw [hw]; ring
      have eb : b * c * σ₀ * κ / 2 = β * b := by rw [hβ]; ring
      rw [mul_add] at h2 ⊢
      obtain ⟨j1, j2⟩ := kick_al he (by positivity : 0 ≤ b * c) s0 hd κ0 z.2 (by rw [ee]; linarith)
      rw [← ew, ee] at j1 j2
      rw [eb] at j2
      have i := ih hl' (z.1, KK (b • F z.1) z.2) h1 (by simp only; linarith)
      rw [e1]
      simp only at i
      refine i.trans ?_
      have x1 := mul_le_mul_of_nonneg_left j2 (lag_nonneg β hl')
      have x2 := mul_le_mul_of_nonneg_right (lag_le β0 hl') ε0
      linarith

end pass

section energy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The unit vector in the direction of the score. -/
noncomputable def hs (L : E → ℝ) (x : E) : E := ‖scr L x‖⁻¹ • scr L x

/-- **The energy error is bounded by the deficit of the displacement.** -/
theorem en_up (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S : ℝ} (S0 : 0 ≤ S) {T : List Sub} (hT : Traj S T) (x : E)
    (u : Dir E) (sx : 0 < ‖scr L x‖) : en L T (x, u) ≤
      ‖scr L x‖ * (dsum T - ⟪(st (fld (scr L)) T (x, u)).1 - x, hs L x⟫) + 3 / 2 * M * S ^ 2 := by
  have M0 := h.M0
  have cn := cod_ne hD
  have c0 : (0 : ℝ) < cod E := by positivity
  obtain ⟨d1, d2, d3⟩ := hT.len
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (st (fld (scr L)) T (x, u)).1 - x := ⟨_, rfl⟩
  have nΔ : ‖Δ‖ ≤ S := by rw [hΔ]; exact (st_move _ T (x, u)).trans (by rw [d1]; exact hT.le)
  have ip : ‖scr L x‖ * ⟪Δ, hs L x⟫ = ⟪scr L x, Δ⟫ := by
    rw [hs, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ sx.ne', one_mul, real_inner_comm]
  have e1 : L (st (fld (scr L)) T (x, u)).1 - L x ≤ -⟪scr L x, Δ⟫ + M * S ^ 2 / 2 := by
    have gr : ∀ x, HasFDerivAt L (-(innerSL ℝ (scr L x))) x := fun y => by
      have := (h.score.grad y).hasFDerivAt
      refine this.congr_fderiv ?_
      ext v; simp
    have t := (abs_le.mp (FarChain.taylor gr h.lip x Δ)).2
    have ex : x + Δ = (st (fld (scr L)) T (x, u)).1 := by rw [hΔ]; abel
    rw [ex] at t
    have : M * ‖Δ‖ ^ 2 / 2 ≤ M * S ^ 2 / 2 := by gcongr
    linarith
  have e2 : cod E * lt (fld (scr L)) T (x, u) ≤ dsum T * ‖scr L x‖ + M * S ^ 2 := by
    have := lt_crude (F := fld (scr L)) (B := (cod E : ℝ)⁻¹ * (‖scr L x‖ + M * S)) (by positivity) zero_le_one T (x, u)
      fun y hy => by
      rw [fld, norm_smul, norm_inv, Real.norm_of_nonneg c0.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [one_mul, d1] at hy
      have h1 := h.lip y x
      have h2 : M * ‖y - x‖ ≤ M * S := by gcongr; exact hy.trans hT.le
      have h3 := norm_le_norm_add_norm_sub' (scr L y) (scr L x)
      linarith
    rw [scale_one, one_mul, d2] at this
    have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans this) c0.le
    have h2 : (cod E : ℝ) * (dsum T * ((cod E : ℝ)⁻¹ * (‖scr L x‖ + M * S))) = dsum T * (‖scr L x‖ + M * S) := by field_simp
    have h3 : dsum T * (M * S) ≤ S * (M * S) := mul_le_mul_of_nonneg_right hT.le (by positivity)
    rw [h2] at h1
    linarith
  have e3 : en L T (x, u) = (L (st (fld (scr L)) T (x, u)).1 - L x) + cod E * lt (fld (scr L)) T (x, u) := rfl
  rw [e3, ← hΔ, mul_sub, ip]
  linarith

/-- **Far from the mode**, for all trajectories of length at most `S` and all directions outside a cap: the deficit of the
displacement and the energy error are controlled by the weight `lag`. -/
theorem far_lag (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S : ℝ} (S0 : 0 < S) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ κ R : ℝ, 0 < κ → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ x : E, R₀ ≤ ‖x‖ → R ≤ ‖scr L x‖ ∧ 0 < ‖scr L x‖ ∧
      ‖hs L x‖ = 1 ∧ ⟪x, hs L x⟫ ≤ -(min 1 (m / (4 * M)) * ‖x‖) ∧ ∀ T, Traj S T → ∀ u : Dir E, dv (hs L x) u ≤ 2 - 2 * κ →
        dsum T - ⟪(st (fld (scr L)) T (x, u)).1 - x, hs L x⟫ ≤ 2 * lag (c * ‖scr L x‖ * κ) T + C / ‖scr L x‖ ∧
          en L T (x, u) ≤ ‖scr L x‖ * (2 * lag (c * ‖scr L x‖ * κ) T) + C := by
  have m0 := h.m0
  have M0 := h.M0
  have b0 := h.b0
  have cn := cod_ne hD
  obtain ⟨c, hc⟩ : ∃ c, c = (cod E : ℝ)⁻¹ := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = c * (M * S) ^ 2 / 2 := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  refine ⟨c / 2, S * (Q * S) + 3 / 2 * M * S ^ 2, by positivity, by positivity, fun κ R κ0 => ?_⟩
  have s0 := norm_nonneg (scr L 0)
  have y1 : 0 ≤ 4 * b / m := by positivity
  have y2 : 0 ≤ ‖scr L 0‖ / M := by positivity
  have y4 : 0 ≤ 2 * (Q * S / κ + |R|) / m := by positivity
  refine ⟨1 + 4 * b / m + ‖scr L 0‖ / M + 2 * (Q * S / κ + |R|) / m, by linarith, fun x hx => ?_⟩
  have r1 : 1 ≤ ‖x‖ := by linarith
  have r2 : 4 * b / m ≤ ‖x‖ := by linarith
  have r3 : ‖scr L 0‖ / M ≤ ‖x‖ := by linarith
  have r5 : 2 * (Q * S / κ + |R|) / m ≤ ‖x‖ := by linarith
  rw [div_le_iff₀ m0] at r2 r5
  rw [div_le_iff₀ M0] at r3
  obtain ⟨g3, xe⟩ := far h r1 r2 r3 (lt_min one_pos (by positivity)) (min_le_right _ _)
  have q1 : 0 ≤ Q * S / κ := by positivity
  have R0 := abs_nonneg R
  have mr : 0 < m * ‖x‖ := by positivity
  have σp : 0 < ‖scr L x‖ := by linarith
  have ne : ‖hs L x‖ = 1 := by rw [hs, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ σp.ne']
  refine ⟨by linarith [le_abs_self R], σp, ne, xe, fun T hT u hu => ?_⟩
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ = ‖scr L x‖ := ⟨_, rfl⟩
  have es : scr L x = σ₀ • hs L x := by rw [hs, smul_smul, hσ₀, mul_inv_cancel₀ σp.ne', one_smul]
  obtain ⟨d1, d2, d3⟩ := hT.len
  have hF : ∀ y : E, ‖y - x‖ ≤ S → ∃ d, ‖d‖ ≤ M * S ∧ fld (scr L) y = c • (σ₀ • hs L x + d) := fun y hy => by
    refine ⟨scr L y - scr L x, (h.lip y x).trans (mul_le_mul_of_nonneg_left hy M0.le), ?_⟩
    rw [← es, fld, ← hc]; congr 1; abel
  have eQ : c * (M * S) ^ 2 / (2 * σ₀) = Q / σ₀ := by rw [hQ]; field_simp
  have g4 : Q * S / κ ≤ σ₀ := by rw [hσ₀]; linarith
  have σp' : 0 < σ₀ := by rw [hσ₀]; exact σp
  have Y1 : Q / σ₀ * FlowSteps.ksum T ≤ Q / σ₀ * S := by rw [hT.eq]; exact mul_le_mul_of_nonneg_left hT.le (by positivity)
  have Y2 : Q / σ₀ * S ≤ κ := by
    rw [div_le_iff₀ κ0] at g4
    rw [div_mul_eq_mul_div, div_le_iff₀ σp']; linarith
  have tr := dpass ne (S := S) c0.le σp' κ0.le hF T hT.pos (x, u)
    (by simp only [sub_self, norm_zero, zero_add]; rw [d1]; exact hT.le)
    (by rw [eQ]; simp only; linarith)
  rw [eQ, d1] at tr
  simp only at tr
  have eβ : c * σ₀ * κ / 2 = c / 2 * ‖scr L x‖ * κ := by rw [hσ₀]; ring
  rw [eβ] at tr
  have l0 := lag_nonneg (c / 2 * ‖scr L x‖ * κ) hT.pos
  have k1 : lag (c / 2 * ‖scr L x‖ * κ) T * dv (hs L x) u ≤ 2 * lag (c / 2 * ‖scr L x‖ * κ) T := by
    have := mul_le_mul_of_nonneg_left (dv_le ne u) l0; linarith
  have k2 : dsum T * (Q / σ₀ * FlowSteps.ksum T) ≤ S * (Q * S) / σ₀ := by
    calc dsum T * (Q / σ₀ * FlowSteps.ksum T) ≤ S * (Q / σ₀ * S) := mul_le_mul hT.le Y1 (by have := hT.pos.ksum; positivity) S0.le
      _ = _ := by ring
  have df : dsum T - ⟪(st (fld (scr L)) T (x, u)).1 - x, hs L x⟫ ≤ 2 * lag (c / 2 * ‖scr L x‖ * κ) T + S * (Q * S) / σ₀ :=
    by linarith
  have p3 : 0 ≤ 3 / 2 * M * S ^ 2 := by positivity
  refine ⟨df.trans ?_, (en_up h hD S0.le hT x u σp).trans ?_⟩
  · rw [← hσ₀]
    have : S * (Q * S) / σ₀ ≤ (S * (Q * S) + 3 / 2 * M * S ^ 2) / σ₀ := by gcongr; linarith
    linarith
  · have := mul_le_mul_of_nonneg_left df σp.le
    have e1 : ‖scr L x‖ * (2 * lag (c / 2 * ‖scr L x‖ * κ) T + S * (Q * S) / σ₀) =
        ‖scr L x‖ * (2 * lag (c / 2 * ‖scr L x‖ * κ) T) + S * (Q * S) := by rw [hσ₀]; field_simp
    linarith

/-- **Trajectories that start far from the mode.** Outside a cap of directions, a trajectory with a length in `[s₁, S]` ends
closer to the origin by a fixed amount if `lag` is small, and its energy error is bounded if `lag` is of the order of the
inverse of the score. The first condition holds for all small steps, the second one for all trajectories that start with a kick.
-/
theorem far_move (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S s₁ A : ℝ} (S0 : 0 < S) (s0 : 0 < s₁) (A0 : 0 ≤ A) :
    ∃ δ h₀ : ℝ, 0 < δ ∧ 0 < h₀ ∧ ∀ κ : ℝ, 0 < κ → ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 ≤ C ∧ ∀ x : E, R₀ ≤ ‖x‖ → ‖hs L x‖ = 1 ∧
      ∀ T, Traj S T → ∀ u : Dir E, dv (hs L x) u ≤ 2 - 2 * κ →
        (s₁ ≤ dsum T → (∀ β, 0 < β → lag β T ≤ h₀ + A / β) → ‖(st (fld (scr L)) T (x, u)).1‖ ≤ ‖x‖ - δ) ∧
          ((∀ β, 0 < β → lag β T ≤ A / β) → en L T (x, u) ≤ C) := by
  have m0 := h.m0
  have M0 := h.M0
  obtain ⟨c, C, c0, C0, H⟩ := far_lag h hD S0
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min 1 (m / (4 * M)) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; exact lt_min one_pos (by positivity)
  have μ1 : μ ≤ 1 := by rw [hμ]; exact min_le_left _ _
  refine ⟨s₁ * μ / 4, s₁ * μ ^ 2 / 128, by positivity, by positivity, fun κ κ0 => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * (A / (c * κ)) + C := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨R₀, R0, H⟩ := H κ (64 * B / (s₁ * μ ^ 2)) κ0
  have Sμ : 0 < S / μ := by positivity
  refine ⟨R₀ + S / μ, B, by positivity, B0.le, fun x hx => ?_⟩
  obtain ⟨h1, σp, ne, xe, H⟩ := H x (by linarith)
  rw [← hμ] at xe
  refine ⟨ne, fun T hT u hu => ?_⟩
  obtain ⟨d1, d2, d3⟩ := hT.len
  obtain ⟨i1, i2⟩ := H T hT u hu
  have β0 : 0 < c * ‖scr L x‖ * κ := by positivity
  have eA : A / (c * ‖scr L x‖ * κ) = A / (c * κ) / ‖scr L x‖ := by field_simp
  refine ⟨fun hs' hl => ?_, fun hl => ?_⟩
  · have l1 := hl _ β0
    rw [eA] at l1
    have h2 : B / ‖scr L x‖ ≤ s₁ * μ ^ 2 / 64 := by
      rw [div_le_iff₀ (by positivity)] at h1
      rw [div_le_iff₀ σp]; linarith
    have h3 : B / ‖scr L x‖ = 2 * (A / (c * κ) / ‖scr L x‖) + C / ‖scr L x‖ := by rw [hB]; ring
    have def' : dsum T - ⟪(st (fld (scr L)) T (x, u)).1 - x, hs L x⟫ ≤ dsum T * μ ^ 2 / 32 := by
      have : s₁ * μ ^ 2 ≤ dsum T * μ ^ 2 := by gcongr
      linarith
    have disp : ‖(st (fld (scr L)) T (x, u)).1 - x‖ ≤ dsum T := by rw [← d1]; exact st_move _ T (x, u)
    have fin := shorten (x := x) ne (s0.trans_le hs') μ0 μ1 (by
      have : dsum T / μ ≤ S / μ := by gcongr; exact hT.le
      linarith) xe disp def'
    rw [add_sub_cancel] at fin
    have : s₁ * μ ≤ dsum T * μ := by gcongr
    linarith
  · have l1 := hl _ β0
    rw [eA] at l1
    have h2 := mul_le_mul_of_nonneg_left l1 σp.le
    have h3 : ‖scr L x‖ * (A / (c * κ) / ‖scr L x‖) = A / (c * κ) := by field_simp
    rw [h3] at h2
    rw [hB]; linarith

end energy

end RTS.KergFar
