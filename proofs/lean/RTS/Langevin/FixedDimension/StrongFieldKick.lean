import RTS.Bias.NoisyChain.NoRefreshChain
import RTS.Bias.AveragedStep.NoisyKickMeanContinued
/-!
# One kick with a strong field (tool for `res:finiteD`(i))

`w = -L e + t` with a unit vector `e` and noise `t`. `up e v = 1 - e·v` and `dn e v = 1 + e·v` measure the distance to the
unstable and the stable point of the kick.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDKick
open Sampler AvgKick AvgMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The distance to `e`. -/
noncomputable def up (e v : E) : ℝ := 1 - ⟪e, v⟫
/-- The distance to `-e`. -/
noncomputable def dn (e v : E) : ℝ := 1 + ⟪e, v⟫

theorem up_eq {e v : E} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) : up e v = ‖e - v‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, he, hv, up]; ring

theorem dn_eq {e v : E} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) : dn e v = ‖e + v‖ ^ 2 / 2 := by
  rw [norm_add_sq_real, he, hv, dn]; ring

theorem up_nonneg {e v : E} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) : 0 ≤ up e v := by rw [up_eq he hv]; positivity
theorem dn_nonneg {e v : E} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) : 0 ≤ dn e v := by rw [dn_eq he hv]; positivity
theorem up_add_dn (e v : E) : up e v + dn e v = 2 := by rw [up, dn]; ring
theorem dn_le {e v : E} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) : dn e v ≤ 2 := by linarith [up_nonneg he hv, up_add_dn e v]
theorem up_le {e v : E} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) : up e v ≤ 2 := by linarith [dn_nonneg he hv, up_add_dn e v]

theorem sq_tri (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := norm_add_le a b
  have h1 := pow_le_pow_left₀ (norm_nonneg _) this 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem dn_tri {e e' v : E} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hv : ‖v‖ = 1) : dn e v ≤ 2 * dn e' v + ‖e - e'‖ ^ 2 := by
  rw [dn_eq he hv, dn_eq he' hv]
  have := sq_tri (e' + v) (e - e')
  rw [show e' + v + (e - e') = e + v by abel] at this
  linarith

theorem up_tri {e e' v : E} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hv : ‖v‖ = 1) : up e v ≤ 2 * up e' v + ‖e - e'‖ ^ 2 := by
  rw [up_eq he hv, up_eq he' hv]
  have := sq_tri (e' - v) (e - e')
  rw [show e' - v + (e - e') = e - v by abel] at this
  linarith

/-- The kick in the frame of its own direction. -/
theorem kick_frame {w : E} (hw : w ≠ 0) (u : Dir E) : ∃ Z : ℝ, 0 < Z ∧ Z = exp (-‖w‖) + up (-(‖w‖⁻¹ • w)) (u : E) * sinh ‖w‖ ∧
    up (-(‖w‖⁻¹ • w)) (KK w u : E) = up (-(‖w‖⁻¹ • w)) (u : E) * exp ‖w‖ / Z ∧
    dn (-(‖w‖⁻¹ • w)) (KK w u : E) = dn (-(‖w‖⁻¹ • w)) (u : E) * exp (-‖w‖) / Z := by
  set f := ‖w‖⁻¹ • w with hf
  have hf1 : ‖f‖ = 1 := (polar hw).1
  have hu := norm_dir u
  have i1 : ⟪f, (KK w u : E)⟫ = (⟪f, (u : E)⟫ * cosh ‖w‖ + sinh ‖w‖) / Z ‖w‖ f u := by
    rw [real_inner_comm, real_inner_comm (u : E) f]; exact inner_kick ‖w‖ hf1
  have Zp := Z_pos ‖w‖ hf1 hu
  have hc : cosh ‖w‖ = (exp ‖w‖ + exp (-‖w‖)) / 2 := Real.cosh_eq _
  have hs : sinh ‖w‖ = (exp ‖w‖ - exp (-‖w‖)) / 2 := Real.sinh_eq _
  have hZ : Z ‖w‖ f u = cosh ‖w‖ + ⟪f, (u : E)⟫ * sinh ‖w‖ := by rw [real_inner_comm]; rfl
  refine ⟨Z ‖w‖ f u, Zp, ?_, ?_, ?_⟩
  · rw [hZ, up, inner_neg_left, hc, hs]; ring
  · rw [eq_div_iff Zp.ne', up, up, inner_neg_left, inner_neg_left, i1]
    field_simp
    rw [hZ, hc, hs]; ring
  · rw [eq_div_iff Zp.ne', dn, dn, inner_neg_left, inner_neg_left, i1]
    field_simp
    rw [hZ, hc, hs]; ring

/-- The direction of the field and `-e` are close when the noise is small. -/
theorem dir_close {e t : E} (he : ‖e‖ = 1) {L : ℝ} (L0 : 0 < L) (hw : -(L • e) + t ≠ 0) :
    ‖e - -(‖-(L • e) + t‖⁻¹ • (-(L • e) + t))‖ ≤ 2 * (‖t‖ / L) := by
  set w := -(L • e) + t with hwd
  have W0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 : L • (e - -(‖w‖⁻¹ • w)) = t + (L * ‖w‖⁻¹ - 1) • w := by
    rw [sub_neg_eq_add, smul_add, smul_smul, sub_smul, one_smul]
    have : L • e = t - w := by rw [hwd]; abel
    rw [this]; abel
  have h2 : |L - ‖w‖| ≤ ‖t‖ := by
    have : ‖-(L • e)‖ = L := by rw [norm_neg, norm_smul, he, norm_eq_abs, abs_of_pos L0, mul_one]
    have h := abs_norm_sub_norm_le (-(L • e)) w
    rw [this, show -(L • e) - w = -t by rw [hwd]; abel, norm_neg] at h
    exact h
  have h3 : ‖(L * ‖w‖⁻¹ - 1) • w‖ = |L - ‖w‖| := by
    rw [norm_smul, norm_eq_abs, ← abs_of_pos W0, ← abs_mul, abs_of_pos W0]
    congr 1; field_simp
  have h4 : L * ‖e - -(‖w‖⁻¹ • w)‖ ≤ 2 * ‖t‖ := by
    have := norm_smul L (e - -(‖w‖⁻¹ • w))
    rw [norm_eq_abs, abs_of_pos L0] at this
    rw [← this, h1]
    refine (norm_add_le _ _).trans ?_
    rw [h3]; linarith
  rw [← mul_div_assoc, le_div_iff₀ L0]; linarith

/-- **Away from the unstable point** a strong kick brings the direction close to `-e`. -/
theorem far_mid (e u : Dir E) (t : E) {L : ℝ} (L1 : 1 ≤ L) (hv : 1 / 32 ≤ up (e : E) u) :
    dn (e : E) (KK (-(L • (e : E)) + t) u : E) ≤ 1024 * exp (-(L / 2)) * dn (e : E) u + 8192 * (‖t‖ / L) ^ 2 := by
  have L0 : 0 < L := by linarith
  have he := norm_dir e
  have hu := norm_dir u
  set w := -(L • (e : E)) + t with hwd
  have hK := norm_dir (KK w u)
  set r := ‖t‖ / L with hr
  have r0 : 0 ≤ r := by positivity
  have p0 := dn_nonneg he hu
  rcases le_total (1 / 64) r with h | h
  · have : (1 / 64 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    have := dn_le he hK
    have : 0 ≤ 1024 * exp (-(L / 2)) * dn (e : E) u := by positivity
    linarith
  have ht : ‖t‖ ≤ L / 64 := by rw [hr, div_le_iff₀ L0] at h; linarith
  have nL : ‖-(L • (e : E))‖ = L := by rw [norm_neg, norm_smul, he, norm_eq_abs, abs_of_pos L0, mul_one]
  have hW : L / 2 ≤ ‖w‖ := by
    have := norm_sub_norm_le (-(L • (e : E))) (-t)
    rw [sub_neg_eq_add, norm_neg t, nL] at this
    linarith
  have hw : w ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨Z, Z0, hZ, -, h2⟩ := kick_frame hw u
  set e' := -(‖w‖⁻¹ • w) with he'
  have he1 : ‖e'‖ = 1 := by rw [he', norm_neg]; exact (polar hw).1
  have hd : ‖(e : E) - e'‖ ≤ 2 * r := dir_close he L0 hw
  have hd2 : ‖(e : E) - e'‖ ^ 2 ≤ 4 * r ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hd 2; linarith
  have r2 : r ^ 2 ≤ 1 / 4096 := by have := pow_le_pow_left₀ r0 h 2; norm_num at this ⊢; exact this
  have a1 := dn_tri he he1 hK
  have a2 := up_tri he he1 hu
  have a3 := dn_tri he1 he hu
  rw [norm_sub_rev] at a3
  have a4 : 1 / 128 ≤ up e' (u : E) := by linarith
  have sh : 1 / 2 ≤ sinh ‖w‖ := by
    have := self_le_sinh_iff.mpr (norm_nonneg w); linarith
  have Z1 : 1 / 256 ≤ Z := by
    have : 1 / 128 * (1 / 2) ≤ up e' (u : E) * sinh ‖w‖ := mul_le_mul a4 sh (by norm_num) (by linarith)
    have := exp_pos (-‖w‖); linarith
  have a5 : dn e' (KK w u : E) ≤ 256 * (dn e' (u : E) * exp (-(L / 2))) := by
    rw [h2, div_le_iff₀ Z0]
    have q0 : 0 ≤ dn e' (u : E) * exp (-(L / 2)) := mul_nonneg (dn_nonneg he1 hu) (exp_pos _).le
    have : dn e' (u : E) * exp (-‖w‖) ≤ dn e' (u : E) * exp (-(L / 2)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (dn_nonneg he1 hu)
    nlinarith [mul_le_mul_of_nonneg_left Z1 q0]
  have e1 : exp (-(L / 2)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have e0 := exp_pos (-(L / 2))
  have a6 : dn e' (u : E) * exp (-(L / 2)) ≤ 2 * dn (e : E) u * exp (-(L / 2)) + 4 * r ^ 2 := by
    have := mul_le_mul_of_nonneg_right (a3.trans (by linarith : _ ≤ 2 * dn (e : E) u + 4 * r ^ 2)) e0.le
    have : 4 * r ^ 2 * exp (-(L / 2)) ≤ 4 * r ^ 2 := mul_le_of_le_one_right (by positivity) e1
    linarith
  have : 0 ≤ r ^ 2 := by positivity
  have a7 : dn (e : E) (KK w u : E) ≤ 512 * (2 * dn (e : E) u * exp (-(L / 2)) + 4 * r ^ 2) + 4 * r ^ 2 := by linarith
  have a8 : 1024 * exp (-(L / 2)) * dn (e : E) u = 512 * (2 * dn (e : E) u * exp (-(L / 2))) := by ring
  linarith

/-- **Near the unstable point** a strong kick moves the direction away from `e` on the half space `t_⊥ · u ≥ 0` of the noise. -/
theorem far_pole (e u : Dir E) (t : E) {L : ℝ} (L4 : 4 ≤ L) (hv : up (e : E) u ≤ 1 / 32) (ht : ‖t‖ ≤ L / 8)
    (hh : 0 ≤ ⟪t - ⟪t, (e : E)⟫ • (e : E), (u : E)⟫) :
    min (3 / 8) (8 * up (e : E) u + exp L * (‖t‖ ^ 2 - ⟪t, (e : E)⟫ ^ 2) / (128 * L ^ 2)) ≤
      up (e : E) (KK (-(L • (e : E)) + t) u : E) := by
  have L0 : 0 < L := by linarith
  have he := norm_dir e
  have hu := norm_dir u
  set w := -(L • (e : E)) + t with hwd
  have hK := norm_dir (KK w u)
  set r := ‖t‖ / L with hr
  have r0 : 0 ≤ r := by positivity
  have r1 : r ≤ 1 / 8 := by rw [hr, div_le_iff₀ L0]; linarith
  have v0 := up_nonneg he hu
  have nL : ‖-(L • (e : E))‖ = L := by rw [norm_neg, norm_smul, he, norm_eq_abs, abs_of_pos L0, mul_one]
  have hW : L / 2 ≤ ‖w‖ := by
    have := norm_sub_norm_le (-(L • (e : E))) (-t)
    rw [sub_neg_eq_add, norm_neg t, nL] at this
    linarith
  have hW2 : ‖w‖ ≤ 2 * L := by
    have := norm_add_le (-(L • (e : E))) t
    rw [nL] at this; linarith
  have W0 : 0 < ‖w‖ := by linarith
  have hw : w ≠ 0 := norm_pos_iff.mp W0
  obtain ⟨Z, Z0, hZ, h2, -⟩ := kick_frame hw u
  set e' := -(‖w‖⁻¹ • w) with he'
  have he1 : ‖e'‖ = 1 := by rw [he', norm_neg]; exact (polar hw).1
  have hd : ‖(e : E) - e'‖ ≤ 2 * r := dir_close he L0 hw
  have ve : up (e : E) e' ≤ 1 / 32 := by
    rw [up_eq he he1]
    have := pow_le_pow_left₀ (norm_nonneg _) hd 2
    have := pow_le_pow_left₀ r0 r1 2
    linarith
  -- the position of `e'`
  set a := ⟪t, (e : E)⟫ with ha
  set q := ‖t‖ ^ 2 - a ^ 2 with hq
  have hee : ⟪(e : E), (e : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have i1 : ⟪(e : E), e'⟫ = (L - a) / ‖w‖ := by
    rw [he', inner_neg_right, inner_smul_right, hwd, inner_add_right, inner_neg_right, inner_smul_right, hee,
      real_inner_comm, ← ha]
    field_simp; ring
  have nw : ‖w‖ ^ 2 = (L - a) ^ 2 + q := by
    rw [hwd, norm_add_sq_real, nL, inner_neg_left, inner_smul_left, real_inner_comm, ← ha, hq]
    simp; ring
  have q0 : 0 ≤ q := by
    have := abs_real_inner_le_norm t (e : E)
    rw [he, mul_one] at this
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at this
    rw [hq]; linarith
  have al : a ≤ L / 8 := by
    have := (le_abs_self _).trans (abs_real_inner_le_norm t (e : E))
    rw [he, mul_one] at this; linarith
  have v1 : q / (8 * L ^ 2) ≤ up (e : E) e' := by
    rw [up, i1, div_le_iff₀ (by positivity)]
    have h1 : (1 - (L - a) / ‖w‖) * ‖w‖ ^ 2 = ‖w‖ * (‖w‖ - (L - a)) := by field_simp
    have h2 : (L - a) ≤ ‖w‖ := by
      by_contra hc
      push Not at hc
      nlinarith
    have h3 : q ≤ 2 * (‖w‖ * (‖w‖ - (L - a))) := by nlinarith
    have h4 : 0 ≤ 1 - (L - a) / ‖w‖ := by rw [sub_nonneg, div_le_one W0]; exact h2
    have h5 : ‖w‖ ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    calc q ≤ 2 * ((1 - (L - a) / ‖w‖) * ‖w‖ ^ 2) := by rw [h1]; exact h3
      _ ≤ 2 * ((1 - (L - a) / ‖w‖) * (4 * L ^ 2)) := by gcongr
      _ = _ := by ring
  have v2 : up (e : E) u + up (e : E) e' / 2 ≤ up e' (u : E) := by
    have h1 : ⟪e', (u : E)⟫ = (L - a) / ‖w‖ * ⟪(e : E), (u : E)⟫ - ‖w‖⁻¹ * ⟪t - a • (e : E), (u : E)⟫ := by
      rw [he', inner_neg_left, inner_smul_left, hwd, inner_add_left, inner_neg_left, inner_smul_left, inner_sub_left,
        inner_smul_left]
      simp; field_simp; ring
    have h2 : 0 ≤ ‖w‖⁻¹ * ⟪t - a • (e : E), (u : E)⟫ := mul_nonneg (by positivity) hh
    have h3 : (L - a) / ‖w‖ = 1 - up (e : E) e' := by rw [up, i1]; ring
    have h4 : ⟪(e : E), (u : E)⟫ = 1 - up (e : E) u := by rw [up]; ring
    have v3 := up_nonneg he he1
    rw [h3, h4] at h1
    have : up e' (u : E) = 1 - ⟪e', (u : E)⟫ := rfl
    rw [this, h1]
    nlinarith
  have v3 := up_nonneg he he1
  -- after the kick
  have a1 := up_tri he1 he hK
  rw [norm_sub_rev] at a1
  have a2 : ‖(e : E) - e'‖ ^ 2 = 2 * up (e : E) e' := by rw [up_eq he he1]; ring
  have p1 := exp_pos ‖w‖
  have p2 := exp_pos (-‖w‖)
  have sh : sinh ‖w‖ ≤ exp ‖w‖ / 2 := by rw [Real.sinh_eq]; linarith
  have u0 := up_nonneg he1 hu
  have Z1 : Z ≤ exp (-‖w‖) + up e' (u : E) * (exp ‖w‖ / 2) := by rw [hZ]; gcongr
  rcases le_total (exp (-‖w‖)) (up e' (u : E) * (exp ‖w‖ / 2)) with h | h
  · refine (min_le_left _ _).trans ?_
    have : 1 ≤ up e' (KK w u : E) := by rw [h2, le_div_iff₀ Z0]; linarith
    linarith
  · refine (min_le_right _ _).trans ?_
    have b1 : up e' (u : E) * exp L / 2 ≤ up e' (KK w u : E) := by
      rw [h2, div_le_div_iff₀ (by norm_num) Z0]
      have e1 : exp L * exp (-‖w‖) ≤ exp ‖w‖ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
      calc _ ≤ up e' (u : E) * exp L * (2 * exp (-‖w‖)) := by gcongr; linarith
        _ = up e' (u : E) * (exp L * exp (-‖w‖)) * 2 := by ring
        _ ≤ _ := by gcongr
    have e2 : (32 : ℝ) ≤ exp L := by
      have h1 : exp 4 ≤ exp L := exp_le_exp.mpr L4
      have h2 : (2.7 : ℝ) ^ 4 ≤ exp 4 := by
        have := pow_le_pow_left₀ (by norm_num) (exp_one_gt_d9.le.trans' (by norm_num : (2.7 : ℝ) ≤ 2.7182818283)) 4
        rwa [← exp_nat_mul, Nat.cast_ofNat, mul_one] at this
      norm_num at h2; linarith
    have b2 : exp L * (up (e : E) u + up (e : E) e' / 2) ≤ up e' (u : E) * exp L := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right v2 (exp_pos _).le
    have b3 : exp L * q / (128 * L ^ 2) ≤ exp L * up (e : E) e' / 16 := by
      have := mul_le_mul_of_nonneg_left v1 (exp_pos L).le
      calc _ = exp L * (q / (8 * L ^ 2)) / 16 := by field_simp; ring
        _ ≤ _ := by linarith
    have b4 := mul_le_mul_of_nonneg_right e2 v0
    have b5 := mul_le_mul_of_nonneg_right e2 v3
    linarith

end RTS.FinDKick
