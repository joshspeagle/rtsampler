import RTS.Adjusted.GeneralAcceptance.KickRadialPart
import RTS.Adjusted.GeneralAcceptance.ScoreSecondDifference

/-!
# Gradients on the sphere of directions at a midpoint (paper: `thm:acceptance`)

Let `y` be the midpoint of a step and `u` the direction after half of the kick. The kick has the axis `e` and the rapidity `δ`, with
`r s(y) = d δ e`.

* `pot U r y e δ n u = U (y + r kick δ e u) + n log (Z δ e u)` is the potential on the sphere of directions (`AccDefs.av`, with `n = d`).
  `pot_grad`: its derivatives along the sphere are at most `(33/20) M r² + 3 d δ²`.
* The energy error is `pot u - pot (-u)`. `split`: it is the sum of the radial part `d rad e u δ` of `AccKickRad` and of
  `cur U s r y e δ u`, the part that comes from the curvature of the potential.
* `cur_grad`: the derivatives of `cur` along the sphere are at most `r² ∫₀¹ |B_θ(u) u| dθ + (23/5) M r² δ`, with the matrix `B_θ` of `AccPointSeg`.
-/

open MeasureTheory Measure Real Set
open scoped RealInnerProductSpace

namespace RTS.AccPointGrad

open Sampler AccDefs AccKick AccKickRad AccPointKey AccPointSeg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {M N : ℝ} {e u y : E} {δ r : ℝ}

/-- The potential on the sphere of directions, as a function on the whole space. -/
noncomputable def pot (U : E → ℝ) (r : ℝ) (y e : E) (δ n : ℝ) (u : E) : ℝ := U (y + r • kick δ e u) + n * log (Z δ e u)

/-- The part of the energy error that comes from the curvature of the potential. It vanishes if `U` is linear. -/
noncomputable def cur (U : E → ℝ) (s : E → E) (r : ℝ) (y e : E) (δ : ℝ) (u : E) : ℝ :=
  U (y + r • kick δ e u) - U (y + r • kick δ e (-u)) + r * ⟪s y, kick δ e u - kick δ e (-u)⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cur_neg (u : E) : cur U s r y e δ (-u) = -cur U s r y e δ u := by
  simp only [cur, neg_neg, inner_sub_right]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The energy error of a step with the midpoint `y`** is the radial part plus the part of the curvature. -/
theorem split {n : ℝ} (hs : r • s y = (n * δ) • e) (u : E) :
    pot U r y e δ n u - pot U r y e δ n (-u) = n * rad e u δ + cur U s r y e δ u := by
  have h : r * ⟪s y, kick δ e u - kick δ e (-u)⟫ = n * δ * ⟪kick δ e u - kick δ e (-u), e⟫ := by
    rw [← real_inner_smul_left, hs, real_inner_smul_left, real_inner_comm]
  rw [pot, pot, rad, cur, h]; ring

/-! ### Derivatives -/

theorem contDiff_pot (T : Smo U s M N) : ContDiff ℝ 1 U := by
  have h : ∀ x, HasFDerivAt U (-(innerSL ℝ (s x))) x := fun x => (T.grad x).hasFDerivAt.congr_fderiv (by ext w; simp)
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨fun x => -(innerSL ℝ (s x)), ?_, h⟩
  exact ((innerSL ℝ).continuous.comp T.cont).neg

/-- The derivative of the potential along a map `k`. -/
theorem fderiv_comp (T : Smo U s M N) {k : E → E} (hk : ContDiffAt ℝ 1 k u) :
    HasFDerivAt (fun u => U (y + r • k u)) (-(r • (innerSL ℝ (s (y + r • k u))).comp (fderiv ℝ k u))) u := by
  have h := (T.grad (y + r • k u)).hasFDerivAt.comp u (((hk.differentiableAt one_ne_zero).hasFDerivAt.const_smul r).const_add y)
  refine h.congr_fderiv ?_
  ext v; simp

theorem smooth_cur (T : Smo U s M N) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) : ContDiffAt ℝ 1 (cur U s r y e δ) u := by
  have c1 : ContDiffAt ℝ 1 (kick δ e) u := KickMore.contDiffAt_kick δ he hu
  have c2 : ContDiffAt ℝ 1 (fun u => kick δ e (-u)) u := contDiffAt_kick_neg δ he hu
  have g : ∀ {k : E → E}, ContDiffAt ℝ 1 k u → ContDiffAt ℝ 1 (fun u => U (y + r • k u)) u := fun hk =>
    (contDiff_pot T).contDiffAt.comp u (contDiffAt_const.add (contDiffAt_const.smul hk))
  exact ((g c1).sub (g c2)).add (contDiffAt_const.mul (contDiffAt_const.inner ℝ (c1.sub c2)))

theorem smooth_pot (T : Smo U s M N) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (n : ℝ) : ContDiffAt ℝ 1 (pot U r y e δ n) u := by
  have c1 : ContDiffAt ℝ 1 (kick δ e) u := KickMore.contDiffAt_kick δ he hu
  have c3 : ContDiffAt ℝ 1 (Z δ e) u := contDiffAt_const.add ((contDiffAt_id.inner ℝ contDiffAt_const).mul contDiffAt_const)
  exact ((contDiff_pot T).contDiffAt.comp u (contDiffAt_const.add (contDiffAt_const.smul c1))).add
    (contDiffAt_const.mul (c3.log (Z_pos δ he hu).ne'))

/-- The derivative of the part of the curvature: only differences of scores appear. -/
theorem fderiv_cur (T : Smo U s M N) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (v : E) :
    fderiv ℝ (cur U s r y e δ) u v = r * (⟪s y - s (y + r • kick δ e u), dkick δ e u v⟫ + ⟪s y - s (y + r • kick δ e (-u)), dkick (-δ) e u v⟫) := by
  have c1 : ContDiffAt ℝ 1 (kick δ e) u := KickMore.contDiffAt_kick δ he hu
  have c2 : ContDiffAt ℝ 1 (fun u => kick δ e (-u)) u := contDiffAt_kick_neg δ he hu
  have h3 : HasFDerivAt (fun u => r * ⟪s y, kick δ e u - kick δ e (-u)⟫)
      (r • (innerSL ℝ (s y)).comp (fderiv ℝ (kick δ e) u - fderiv ℝ (fun u => kick δ e (-u)) u)) u :=
    ((innerSL ℝ (s y)).hasFDerivAt.comp u ((c1.differentiableAt one_ne_zero).hasFDerivAt.sub (c2.differentiableAt one_ne_zero).hasFDerivAt)).const_mul r
  have h := ((fderiv_comp (r := r) (y := y) T c1).sub (fderiv_comp (r := r) (y := y) T c2)).add h3
  have e1 : fderiv ℝ (cur U s r y e δ) u = _ := h.fderiv
  rw [e1]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    fderiv_kick δ he hu, fderiv_kick_neg δ he hu, inner_sub_left, inner_sub_right, inner_neg_right]
  ring

/-- The change of the score over half a step. -/
theorem score_le (T : Smo U s M N) (r0 : 0 ≤ r) {v : E} (hv : ‖v‖ = 1) : ‖s y - s (y + r • v)‖ ≤ M * r := by
  refine (T.lip _ _).trans_eq ?_
  rw [sub_add_cancel_left, norm_neg, norm_smul, hv, Real.norm_eq_abs, abs_of_nonneg r0, mul_one]

/-- **The gradient of the part of the curvature.** The first term is the matrix term, whose mean square is small by the key estimate. -/
theorem cur_grad (T : Smo U s M N) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (r0 : 0 ≤ r) (δ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) {v : E} (hv : ⟪u, v⟫ = 0) :
    |fderiv ℝ (cur U s r y e δ) u v| ≤ (r ^ 2 * (∫ θ in (0 : ℝ)..1, ‖bt s r y e δ θ u‖) + 23 / 5 * M * r ^ 2 * δ) * ‖v‖ := by
  have M0 := T.M0.le
  have hu' : ‖-u‖ = 1 := by rwa [norm_neg]
  have a := abs_of_nonneg δ0
  rw [fderiv_cur T he hu]
  obtain ⟨p, hp⟩ : ∃ p, p = s y - s (y + r • kick δ e u) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = s y - s (y + r • kick δ e (-u)) := ⟨_, rfl⟩
  have p1 : ‖p‖ ≤ M * r := by rw [hp]; exact score_le T r0 (norm_kick δ he hu)
  have q1 : ‖q‖ ≤ M * r := by rw [hq]; exact score_le T r0 (norm_kick δ he hu')
  have pq : ‖p + q‖ ≤ r * (∫ θ in (0 : ℝ)..1, ‖bt s r y e δ θ u‖) + r * (M * (δ + δ)) := by
    have h := second_diff T r0 y (kick δ e u) (kick δ e (-u)) u
    have k1 := norm_kick_sub δ he hu
    have k2 := norm_kick_neg_add δ he hu
    rw [a] at k1 k2
    have e1 : p + q = -((s (y + r • kick δ e u) - s y) + (s (y + r • kick δ e (-u)) - s y)) := by rw [hp, hq]; abel
    rw [e1, norm_neg]
    refine h.trans ?_
    unfold bt
    gcongr
  have j1 : ‖dkick δ e u v - v‖ ≤ 13 / 10 * δ * ‖v‖ := by
    refine (norm_dkick_sub δ he hu hv).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [a]; exact exp_sub_one_le δ0 hδ
  have j2 : ‖dkick (-δ) e u v - v‖ ≤ 13 / 10 * δ * ‖v‖ := by
    refine (norm_dkick_sub (-δ) he hu hv).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [abs_neg, a]; exact exp_sub_one_le δ0 hδ
  rw [← hp, ← hq]
  have e2 : ⟪p, dkick δ e u v⟫ + ⟪q, dkick (-δ) e u v⟫ = ⟪p + q, v⟫ + ⟪p, dkick δ e u v - v⟫ + ⟪q, dkick (-δ) e u v - v⟫ := by
    simp only [inner_add_left, inner_sub_right]; ring
  have b1 := (abs_real_inner_le_norm (p + q) v).trans (mul_le_mul_of_nonneg_right pq (norm_nonneg _))
  have b2 := (abs_real_inner_le_norm p (dkick δ e u v - v)).trans (mul_le_mul p1 j1 (norm_nonneg _) (by positivity))
  have b3 := (abs_real_inner_le_norm q (dkick (-δ) e u v - v)).trans (mul_le_mul q1 j2 (norm_nonneg _) (by positivity))
  rw [abs_mul, abs_of_nonneg r0, e2]
  calc r * |⟪p + q, v⟫ + ⟪p, dkick δ e u v - v⟫ + ⟪q, dkick (-δ) e u v - v⟫|
      ≤ r * ((r * (∫ θ in (0 : ℝ)..1, ‖bt s r y e δ θ u‖) + r * (M * (δ + δ))) * ‖v‖ + M * r * (13 / 10 * δ * ‖v‖) + M * r * (13 / 10 * δ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left ((abs_add_three _ _ _).trans (add_le_add (add_le_add b1 b2) b3)) r0
    _ = _ := by ring

/-- **The gradient of the potential on the sphere of directions.** -/
theorem pot_grad (T : Smo U s M N) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (r0 : 0 ≤ r) (δ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) {n : ℝ} (n0 : 0 ≤ n)
    (hs : r • s y = (n * δ) • e) {v : E} (hv : ⟪u, v⟫ = 0) :
    |fderiv ℝ (pot U r y e δ n) u v| ≤ (33 / 20 * M * r ^ 2 + 3 * (n * δ ^ 2)) * ‖v‖ := by
  have M0 := T.M0.le
  have a := abs_of_nonneg δ0
  have c1 : ContDiffAt ℝ 1 (kick δ e) u := KickMore.contDiffAt_kick δ he hu
  have h := (fderiv_comp (r := r) (y := y) T c1).add ((hasFDerivAt_log_Z δ he hu).const_mul n)
  have e1 : fderiv ℝ (pot U r y e δ n) u = _ := h.fderiv
  have e2 : r * ⟪s y, dkick δ e u v⟫ = n * δ * ((Z δ e u)⁻¹ ^ 2 * ⟪v, e⟫) := by
    rw [← real_inner_smul_left, hs, real_inner_smul_left, real_inner_comm, inner_dkick δ he hu]
  have e3 : fderiv ℝ (pot U r y e δ n) u v = r * ⟪s y - s (y + r • kick δ e u), dkick δ e u v⟫ +
      n * ((sinh δ * (Z δ e u)⁻¹ - δ * (Z δ e u)⁻¹ ^ 2) * ⟪v, e⟫) := by
    rw [e1]
    simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, fderiv_kick δ he hu,
      inner_sub_left, mul_sub, e2, real_inner_comm v e]
    ring
  have b1 : |⟪s y - s (y + r • kick δ e u), dkick δ e u v⟫| ≤ M * r * (33 / 20 * ‖v‖) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (score_le T r0 (norm_kick δ he hu)) ?_ (norm_nonneg _) (by positivity))
    exact (norm_dkick_le δ he hu hv).trans (mul_le_mul_of_nonneg_right (exp_le (a.trans_le hδ)) (norm_nonneg _))
  have b2 : |(sinh δ * (Z δ e u)⁻¹ - δ * (Z δ e u)⁻¹ ^ 2) * ⟪v, e⟫| ≤ 3 * δ ^ 2 * ‖v‖ := by
    rw [abs_mul]
    refine mul_le_mul (rad_grad he hu δ0 hδ) ?_ (abs_nonneg _) (by positivity)
    simpa [he] using abs_real_inner_le_norm v e
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg r0, abs_of_nonneg n0]
  calc r * _ + n * _ ≤ r * (M * r * (33 / 20 * ‖v‖)) + n * (3 * δ ^ 2 * ‖v‖) :=
        add_le_add (mul_le_mul_of_nonneg_left b1 r0) (mul_le_mul_of_nonneg_left b2 n0)
    _ = _ := by ring

end RTS.AccPointGrad
