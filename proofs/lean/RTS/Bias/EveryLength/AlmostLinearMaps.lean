import RTS.Bias.RandomLength.TrajectorySecondDifferences
import RTS.Bias.RandomLength.RefreshAsReversal

/-!
# Maps that are almost linear on a ball (paper: `thm:every-length`, common part)

A map that differs from an invertible linear map by a small Lipschitz map covers a ball, and the part of a set in that ball is not much larger than its preimage (`cover`). A function
on a ball that is small and has bounded second differences has small first differences (`flat`). The normalization of a vector has bounded second differences near a direction (`nrm_dd`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ClasSlice

open Sampler NoisyStep ZigSec

section vol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The volume of the image under a Lipschitz map. -/
theorem vol_lip {f : E → E} {K : ℝ≥0} {s : Set E} (h : LipschitzOnWith K f s) : volume (f '' s) ≤ (K : ℝ≥0∞) ^ Module.finrank ℝ E * volume s := by
  haveI : IsAddHaarMeasure (μH[Module.finrank ℝ E] : Measure E) := isAddHaarMeasure_hausdorffMeasure
  have e : (volume : Measure E) = addHaarScalarFactor (volume : Measure E) (μH[Module.finrank ℝ E] : Measure E) • (μH[Module.finrank ℝ E] : Measure E) :=
    isAddLeftInvariant_eq_smul _ _
  have key := h.hausdorffMeasure_image_le (d := Module.finrank ℝ E) (by positivity)
  rw [ENNReal.rpow_natCast] at key
  rw [e, Measure.smul_apply, Measure.smul_apply]
  simp only [ENNReal.smul_def, smul_eq_mul]
  calc _ ≤ _ := mul_le_mul' le_rfl key
    _ = _ := by ring

/-- **A map close to an invertible linear map** covers a ball and does not lose volume. -/
theorem cover (Λ : E ≃L[ℝ] E) {κ : ℝ} (κ0 : 0 ≤ κ) {G : E → E} {r : ℝ} (r0 : 0 ≤ r)
    (hG : ∀ a, ‖a‖ ≤ r → ∀ a', ‖a'‖ ≤ r → ‖G a - G a' - Λ (a - a')‖ ≤ κ * ‖a - a'‖) (A : Set E) :
    volume (A ∩ closedBall (G 0) ((‖(Λ.symm : E →L[ℝ] E)‖⁻¹ - κ) * r)) ≤
      ENNReal.ofReal ((‖(Λ : E →L[ℝ] E)‖ + κ) ^ Module.finrank ℝ E) * volume {a | ‖a‖ ≤ r ∧ G a ∈ A} := by
  have ap : ApproximatesLinearOn G (Λ : E →L[ℝ] E) (closedBall 0 r) ⟨κ, κ0⟩ := fun a ha a' ha' =>
    hG a (mem_closedBall_zero_iff.mp ha) a' (mem_closedBall_zero_iff.mp ha')
  have sj := ap.surjOn_closedBall_of_nonlinearRightInverse Λ.toNonlinearRightInverse r0 subset_rfl
  have nn : ((Λ.toNonlinearRightInverse.nnnorm : ℝ≥0) : ℝ) = ‖(Λ.symm : E →L[ℝ] E)‖ := rfl
  rw [nn] at sj
  have sub : A ∩ closedBall (G 0) ((‖(Λ.symm : E →L[ℝ] E)‖⁻¹ - κ) * r) ⊆ G '' {a | ‖a‖ ≤ r ∧ G a ∈ A} := by
    rintro y ⟨yA, hy⟩
    obtain ⟨a, ha, rfl⟩ := sj hy
    exact ⟨a, ⟨mem_closedBall_zero_iff.mp ha, yA⟩, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, K = ⟨‖(Λ : E →L[ℝ] E)‖ + κ, by positivity⟩ := ⟨_, rfl⟩
  have lip : LipschitzOnWith K G {a | ‖a‖ ≤ r ∧ G a ∈ A} := LipschitzOnWith.of_dist_le_mul fun a ha a' ha' => by
    have h1 := hG a ha.1 a' ha'.1
    have h2 := (Λ : E →L[ℝ] E).le_opNorm (a - a')
    have e : G a - G a' = (G a - G a' - Λ (a - a')) + Λ (a - a') := by abel
    rw [dist_eq_norm, dist_eq_norm, e, hK]
    refine (norm_add_le _ _).trans ?_
    change _ ≤ (‖(Λ : E →L[ℝ] E)‖ + κ) * ‖a - a'‖
    rw [add_mul]
    change ‖Λ (a - a')‖ ≤ _ at h2
    linarith
  refine (measure_mono sub).trans ((vol_lip lip).trans (le_of_eq ?_))
  congr 1
  rw [ENNReal.ofReal_pow (by positivity), hK]
  congr 1
  rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (by positivity)]
  rfl

end vol

section flat

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The size of the second difference of three points, plus the squares of the first differences. -/
noncomputable def Qd (lm : ℝ) (a₀ a₁ a₂ : V) : ℝ := ‖dd lm a₀ a₁ a₂‖ + (‖a₂ - a₀‖ ^ 2 + lm * ‖a₁ - a₀‖ ^ 2)

theorem Qd_nonneg {lm : ℝ} (l0 : 0 ≤ lm) (a₀ a₁ a₂ : V) : 0 ≤ Qd lm a₀ a₁ a₂ := by unfold Qd; positivity

/-- **Small functions with bounded second differences** on a ball have small first differences. -/
theorem flat {A : V → W} {C ε r : ℝ} (C0 : 0 ≤ C) (ε0 : 0 < ε) (εr : ε ≤ r) (h0 : ∀ a, ‖a‖ ≤ 2 * r → ‖A a‖ ≤ ε ^ 2)
    (h2 : ∀ lm : ℝ, 0 ≤ lm → ∀ a₀ a₁ a₂ : V, ‖a₀‖ ≤ 2 * r → ‖a₁‖ ≤ 2 * r → ‖a₂‖ ≤ 2 * r → ‖dd lm (A a₀) (A a₁) (A a₂)‖ ≤ C * Qd lm a₀ a₁ a₂)
    (a₀ a₁ : V) (r0 : ‖a₀‖ ≤ r) (r1 : ‖a₁‖ ≤ r) : ‖A a₁ - A a₀‖ ≤ (2 + 2 * C) * ε * ‖a₁ - a₀‖ := by
  have rp : 0 < r := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = ‖a₁ - a₀‖ := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have tr : ‖A a₁ - A a₀‖ ≤ 2 * ε ^ 2 := (norm_sub_le _ _).trans (by linarith [h0 a₁ (by linarith), h0 a₀ (by linarith)])
  rw [← hd]
  rcases le_or_gt ε d with hdε | hdε
  · refine tr.trans ?_
    have h1 : ε * ε ≤ ε * d := mul_le_mul_of_nonneg_left hdε ε0.le
    have h2 : 0 ≤ C * (ε * d) := by positivity
    calc 2 * ε ^ 2 = 2 * (ε * ε) := by ring
      _ ≤ 2 * (ε * d) + 2 * (C * (ε * d)) := by linarith
      _ = _ := by ring
  rcases d0.eq_or_lt with hd0 | hd0
  · have : a₁ = a₀ := sub_eq_zero.mp (norm_eq_zero.mp (by linarith))
    rw [this, sub_self, norm_zero, ← hd0, mul_zero]
  obtain ⟨lm, hlm⟩ : ∃ lm, lm = ε / d := ⟨_, rfl⟩
  have ld : lm * d = ε := by rw [hlm]; field_simp
  have l0 : 0 ≤ lm := by rw [hlm]; positivity
  obtain ⟨a₂, ha₂⟩ : ∃ a₂, a₂ = a₀ + lm • (a₁ - a₀) := ⟨_, rfl⟩
  have n1 : ‖a₂ - a₀‖ = ε := by
    have : a₂ - a₀ = lm • (a₁ - a₀) := by rw [ha₂]; abel
    rw [this, norm_smul, Real.norm_of_nonneg l0, ← hd, ld]
  have r2 : ‖a₂‖ ≤ 2 * r := by
    have := norm_add_le (a₂ - a₀) a₀
    rw [sub_add_cancel] at this; linarith
  have q1 : lm * d ^ 2 ≤ ε ^ 2 := by
    have : lm * d ^ 2 = ε * d := by rw [← ld]; ring
    rw [this, sq]; exact mul_le_mul_of_nonneg_left hdε.le ε0.le
  have P : Qd lm a₀ a₁ a₂ ≤ 2 * ε ^ 2 := by
    have e1 : dd lm a₀ a₁ a₂ = 0 := by rw [dd, ha₂]; abel
    rw [Qd, e1, norm_zero, n1, ← hd]; linarith
  have key := h2 lm l0 a₀ a₁ a₂ (by linarith) (by linarith) r2
  have e : lm • (A a₁ - A a₀) = (A a₂ - A a₀) - dd lm (A a₀) (A a₁) (A a₂) := by simp only [dd]; abel
  have n := norm_sub_le (A a₂ - A a₀) (dd lm (A a₀) (A a₁) (A a₂))
  rw [← e, norm_smul, Real.norm_of_nonneg l0] at n
  have t2 : ‖A a₂ - A a₀‖ ≤ 2 * ε ^ 2 := (norm_sub_le _ _).trans (by linarith [h0 a₂ r2, h0 a₀ (by linarith)])
  have t3 := mul_le_mul_of_nonneg_left P C0
  have b : lm * ‖A a₁ - A a₀‖ ≤ (2 + 2 * C) * ε ^ 2 := by linarith
  have b' := mul_le_mul_of_nonneg_right b d0
  have e3 : lm * ‖A a₁ - A a₀‖ * d = ε * ‖A a₁ - A a₀‖ := by rw [← ld]; ring
  rw [e3] at b'
  refine le_of_mul_le_mul_left ?_ ε0
  linarith

/-- An affine change of the argument. -/
theorem Qd_lin (P : V →L[ℝ] W) (w : W) {lm : ℝ} (l0 : 0 ≤ lm) (a₀ a₁ a₂ : V) :
    Qd lm (w + P a₀) (w + P a₁) (w + P a₂) ≤ (‖P‖ + ‖P‖ ^ 2) * Qd lm a₀ a₁ a₂ := by
  have e1 : dd lm (w + P a₀) (w + P a₁) (w + P a₂) = P (dd lm a₀ a₁ a₂) := by simp only [dd, map_sub, map_smul]; module
  have e2 : (w + P a₂) - (w + P a₀) = P (a₂ - a₀) := by rw [map_sub]; abel
  have e3 : (w + P a₁) - (w + P a₀) = P (a₁ - a₀) := by rw [map_sub]; abel
  have h1 := P.le_opNorm (dd lm a₀ a₁ a₂)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm (a₂ - a₀)) 2
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm (a₁ - a₀)) 2) l0
  rw [Qd, e1, e2, e3, Qd]
  have p0 := norm_nonneg P
  have q1 : 0 ≤ ‖P‖ ^ 2 * ‖dd lm a₀ a₁ a₂‖ := by positivity
  have q2 : 0 ≤ ‖P‖ * (‖a₂ - a₀‖ ^ 2 + lm * ‖a₁ - a₀‖ ^ 2) := by positivity
  nlinarith

end flat

section unit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The normalized vector `u + v`** for `|v| ≤ 1/2`: Lipschitz bound and second differences. -/
theorem nrm_dd (u : Dir E) : ∃ C, 0 ≤ C ∧ (∀ v v' : E, ‖v‖ ≤ 1 / 2 → ‖v'‖ ≤ 1 / 2 → ‖(nrm u (u + v) : E) - nrm u (u + v')‖ ≤ C * ‖v - v'‖) ∧
    ∀ lm : ℝ, 0 ≤ lm → ∀ v₀ v₁ v₂ : E, ‖v₀‖ ≤ 1 / 2 → ‖v₁‖ ≤ 1 / 2 → ‖v₂‖ ≤ 1 / 2 →
      ‖dd lm (nrm u (u + v₀) : E) (nrm u (u + v₁)) (nrm u (u + v₂))‖ ≤ C * Qd lm v₀ v₁ v₂ := by
  obtain ⟨F, hF⟩ : ∃ F : E → E, F = fun v => ‖(u : E) + v‖⁻¹ • ((u : E) + v) := ⟨_, rfl⟩
  have ne : ∀ v ∈ ball (0 : E) 1, (u : E) + v ≠ 0 := fun v hv h => by
    have h1 := norm_dir u
    rw [eq_neg_of_add_eq_zero_left h, norm_neg] at h1
    rw [mem_ball_zero_iff] at hv; linarith
  have eq : ∀ v ∈ ball (0 : E) 1, (nrm u (u + v) : E) = F v := fun v hv => by rw [nrm_coe (ne v hv), hF]
  have cd : ContDiffOn ℝ 2 F (ball 0 1) := fun v hv => by
    have c1 : ContDiffAt ℝ 2 (fun v : E => (u : E) + v) v := contDiffAt_const.add contDiffAt_id
    rw [hF]
    exact (((c1.norm ℝ (ne v hv)).inv (norm_ne_zero_iff.mpr (ne v hv))).smul c1).contDiffWithinAt
  have sub : closedBall (0 : E) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have cf : ContDiffOn ℝ 1 (fderiv ℝ F) (ball 0 1) := cd.fderiv_of_isOpen isOpen_ball (by norm_num)
  have cc : IsCompact (closedBall (0 : E) (1 / 2)) := isCompact_closedBall _ _
  obtain ⟨C₁, hC₁⟩ := cc.exists_bound_of_continuousOn (cf.continuousOn.mono sub)
  obtain ⟨C₂, hC₂⟩ := cc.exists_bound_of_continuousOn ((cf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono sub)
  have d1 : ∀ v ∈ closedBall (0 : E) (1 / 2), HasFDerivAt F (fderiv ℝ F v) v := fun v hv =>
    ((cd.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (sub hv))).hasFDerivAt
  have d2 : ∀ v ∈ closedBall (0 : E) (1 / 2), DifferentiableAt ℝ (fderiv ℝ F) v := fun v hv =>
    (cf.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (sub hv))
  have cv : Convex ℝ (closedBall (0 : E) (1 / 2)) := convex_closedBall _ _
  obtain ⟨C, hC⟩ : ∃ C, C = max (max C₁ C₂) 0 := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; exact le_max_right _ _
  have b1 : ∀ v ∈ closedBall (0 : E) (1 / 2), ‖fderiv ℝ F v‖ ≤ C := fun v hv => (hC₁ v hv).trans (by rw [hC]; exact (le_max_left _ _).trans (le_max_left _ _))
  have b2 : ∀ v ∈ closedBall (0 : E) (1 / 2), ∀ v' ∈ closedBall (0 : E) (1 / 2), ‖fderiv ℝ F v - fderiv ℝ F v'‖ ≤ C * ‖v - v'‖ := fun v hv v' hv' =>
    cv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) d2 (fun w hw => (hC₂ w hw).trans (by rw [hC]; exact (le_max_right _ _).trans (le_max_left _ _))) hv' hv
  have mem : ∀ v : E, ‖v‖ ≤ 1 / 2 → v ∈ closedBall (0 : E) (1 / 2) := fun v hv => mem_closedBall_zero_iff.mpr hv
  refine ⟨C, C0, fun v v' hv hv' => ?_, fun lm l0 v₀ v₁ v₂ h0 h1 h2 => ?_⟩
  · rw [eq v (sub (mem v hv)), eq v' (sub (mem v' hv'))]
    exact cv.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (fun w hw => (d1 w hw).hasFDerivWithinAt) b1 (mem v' hv') (mem v hv)
  · rw [eq v₀ (sub (mem v₀ h0)), eq v₁ (sub (mem v₁ h1)), eq v₂ (sub (mem v₂ h2))]
    exact fun_dd cv d1 b1 b2 l0 (mem v₀ h0) (mem v₁ h1) (mem v₂ h2)

end unit

end RTS.ClasSlice
