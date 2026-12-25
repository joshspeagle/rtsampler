import RTS.Collapse.RankTwoThree.StrongScoreGenerator

/-!
# The bounded test function (paper: `res:collapse-three`, unbounded data scores)

`F = 1 / (1 + V^β (1 + η e^{θΨ}))` with `V = U + δ`. The power is cut off below `δ / 2`, so that `F` is smooth on all of `E × E`.
`test_gen`: if the generator maps `U` to `γ L` and `Ψ` to `γ M`, then it maps `F` to at least `- γ F² V^{β-1} Y`, where `Y` is the sum in
`RankStrongStar.starI`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RankStrongTest

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried RankJet RankFrame RankThree RankStrongReal RankStrongFrame

/-- The power `t^β`, cut off below `δ / 2`. -/
noncomputable def pw (β δ t : ℝ) : ℝ := Real.smoothTransition (4 * t / δ - 1) * t ^ β

theorem pw_eq {β δ t : ℝ} (δ0 : 0 < δ) (h : δ / 2 ≤ t) : pw β δ t = t ^ β := by
  rw [pw, Real.smoothTransition.one_of_one_le, one_mul]
  have : 2 ≤ 4 * t / δ := by rw [le_div_iff₀ δ0]; linarith
  linarith

theorem pw_nonneg {β δ : ℝ} (δ0 : 0 < δ) (t : ℝ) : 0 ≤ pw β δ t := by
  rcases le_total t 0 with h | h
  · rw [pw, Real.smoothTransition.zero_of_nonpos, zero_mul]
    have : 4 * t / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) δ0.le
    linarith
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.rpow_nonneg h _)

theorem contDiff_pw {β δ : ℝ} (δ0 : 0 < δ) : ContDiff ℝ 3 (pw β δ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (δ / 4) with h | h
  · have e : pw β δ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with t ht
      rw [pw, Real.smoothTransition.zero_of_nonpos, zero_mul]
      have : 4 * t / δ ≤ 1 := by rw [div_le_one δ0]; linarith
      linarith
    exact contDiffAt_const.congr_of_eventuallyEq e
  · have t0 : t ≠ 0 := by linarith
    have h1 : ContDiff ℝ 3 fun t : ℝ => Real.smoothTransition (4 * t / δ - 1) :=
      (Real.smoothTransition.contDiff (n := 3)).comp (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)
    exact h1.contDiffAt.mul (Real.contDiffAt_rpow_const_of_ne t0)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}

/-- The test function built from `U` and `Ψ`. -/
noncomputable def tst (β δ η : ℝ) (fU fΨ : E × E → ℝ) (w : E × E) : ℝ :=
  (1 + pw β δ (fU w + δ) * (1 + η * Real.exp (1 / 48 * fΨ w)))⁻¹

theorem tst_pos {β δ η : ℝ} (δ0 : 0 < δ) (η0 : 0 ≤ η) (fU fΨ : E × E → ℝ) (w : E × E) :
    0 < 1 + pw β δ (fU w + δ) * (1 + η * Real.exp (1 / 48 * fΨ w)) := by
  have := pw_nonneg (β := β) δ0 (fU w + δ)
  positivity

theorem contDiff_tst {β δ η : ℝ} (δ0 : 0 < δ) (η0 : 0 ≤ η) {fU fΨ : E × E → ℝ} (hU : ContDiff ℝ 3 fU) (hΨ : ContDiff ℝ 3 fΨ) :
    ContDiff ℝ 3 (tst β δ η fU fΨ) := by
  have h1 : ContDiff ℝ 3 fun w => 1 + pw β δ (fU w + δ) * (1 + η * Real.exp (1 / 48 * fΨ w)) :=
    contDiff_const.add (((contDiff_pw δ0).comp (hU.add contDiff_const)).mul
      (contDiff_const.add (contDiff_const.mul (contDiff_const.mul hΨ).exp)))
  exact h1.inv fun w => (tst_pos δ0 η0 fU fΨ w).ne'

theorem tst_bound {β δ η : ℝ} (δ0 : 0 < δ) (η0 : 0 ≤ η) (fU fΨ : E × E → ℝ) (w : E × E) : |tst β δ η fU fΨ w| ≤ 1 := by
  have h := pw_nonneg (β := β) δ0 (fU w + δ)
  have h1 : 1 ≤ 1 + pw β δ (fU w + δ) * (1 + η * Real.exp (1 / 48 * fΨ w)) := by
    have : 0 ≤ pw β δ (fU w + δ) * (1 + η * Real.exp (1 / 48 * fΨ w)) := by positivity
    linarith
  rw [tst, abs_of_pos (inv_pos.mpr (by linarith))]
  exact inv_le_one_of_one_le₀ h1

variable {c τ r : ℝ} {s : E → E} {z : Phase E} {S2 q a : ℝ}

/-- **The generator on the test function.** -/
theorem test_gen (F : Fr V c τ r s z S2 q a) (hS : 0 ≤ S2) (ha : 0 ≤ a) (hq : q ^ 2 ≤ S2 * a) {β δ η : ℝ} (δ0 : 0 < δ)
    (η0 : 0 < η) {fU fΨ : E × E → ℝ} {U L A B Ψ M A' B' e : ℝ} (hU : K V c τ r s z fU U L A B)
    (hΨ : K V c τ r s z fΨ Ψ M A' B') (U0 : 0 ≤ U) (he : e = η * Real.exp (1 / 48 * Ψ)) {Y : ℝ}
    (hY : β * (1 + e) * (L - (1 - β) * gq S2 q a A B A B / (U + δ)) +
      (U + δ) * (e / 48) * (M + 1 / 48 * gq S2 q a A' B' A' B') + 2 * β * (e / 48) * gq S2 q a A B A' B' ≤ Y) :
    rate c τ r * (-((1 + (U + δ) ^ β * (1 + e)) ^ 2)⁻¹ * ((U + δ) ^ (β - 1) * Y)) ≤
      gen (1 / 2) c τ s (fun _ => r • V.starProjection) (tst β δ η fU fΨ) (up z) := by
  have V0 : 0 < U + δ := by linarith
  have V1 : (U + δ) ^ (β - 1) = (U + δ) ^ β / (U + δ) := Real.rpow_sub_one V0.ne' _
  have V2 : (U + δ) ^ (β - 1 - 1) = (U + δ) ^ (β - 1) / (U + δ) := Real.rpow_sub_one V0.ne' _
  obtain ⟨p, hp⟩ : ∃ p, p = (U + δ) ^ (β - 1) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; exact Real.rpow_pos_of_pos V0 _
  have V3 : (U + δ) ^ β = p * (U + δ) := by rw [hp, V1]; field_simp
  have e0 : 0 < e := by rw [he]; positivity
  -- the power
  have near : ∀ᶠ t in 𝓝 (U + δ), δ / 2 < t := lt_mem_nhds (by linarith)
  have h1 : ∀ᶠ t in 𝓝 (U + δ), HasDerivAt (pw β δ) (β * t ^ (β - 1)) t := by
    filter_upwards [near] with t ht
    refine (Real.hasDerivAt_rpow_const (Or.inl (by linarith))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with t' ht'
    exact pw_eq δ0 ht'.le
  have h2 : HasDerivAt (fun t : ℝ => β * t ^ (β - 1)) (β * ((β - 1) * (U + δ) ^ (β - 1 - 1))) (U + δ) :=
    (Real.hasDerivAt_rpow_const (Or.inl V0.ne')).const_mul β
  have k1 := (hU.add (K.const δ)).comp F ((contDiff_pw (β := β) δ0).of_le (by norm_num)).contDiffAt h1 h2
  have k1' : K V c τ r s z (fun w => pw β δ (fU w + δ)) (p * (U + δ))
      (p * (β * (L - (1 - β) * gq S2 q a A B A B / (U + δ)))) (p * (β * A)) (p * (β * B)) := by
    refine k1.of_eq (by rw [pw_eq δ0 (by linarith), V3]) ?_ (by rw [← hp]; ring) (by rw [← hp]; ring)
    rw [V2, ← hp, add_zero, add_zero, add_zero]; field_simp; ring
  -- the exponential
  have k2 := (((K.smul (1 / 48) hΨ).comp F Real.contDiff_exp.contDiffAt (.of_forall fun t => Real.hasDerivAt_exp t)
    (Real.hasDerivAt_exp _)).smul η)
  have k2' : K V c τ r s z (fun w => 1 + η * Real.exp (1 / 48 * fΨ w)) (1 + e)
      (e / 48 * (M + 1 / 48 * gq S2 q a A' B' A' B')) (e / 48 * A') (e / 48 * B') := by
    refine ((K.const 1).add k2).of_eq (by rw [he]) ?_ (by rw [he]; ring) (by rw [he]; ring)
    rw [he, gq, gq]; ring
  have k3 := (K.const 1).add (k1'.mul F k2')
  -- the reciprocal
  obtain ⟨f, hf⟩ : ∃ f, f = 1 + p * (U + δ) * (1 + e) := ⟨_, rfl⟩
  have f0 : 0 < f := by rw [hf]; positivity
  have d1 : ∀ᶠ t in 𝓝 f, HasDerivAt (fun t : ℝ => t⁻¹) (-(t ^ 2)⁻¹) t := by
    filter_upwards [lt_mem_nhds f0] with t ht
    exact hasDerivAt_inv ht.ne'
  have d2 : HasDerivAt (fun t : ℝ => -(t ^ 2)⁻¹) (2 / f ^ 3) f := by
    refine ((hasDerivAt_pow 2 f).fun_inv (pow_ne_zero 2 f0.ne')).fun_neg.congr_deriv ?_
    push_cast; field_simp
  have k4 := k3.comp F (φ := fun t => t⁻¹) (φ' := fun t => -(t ^ 2)⁻¹) (d := 2 / f ^ 3)
    (by rw [← hf]; exact contDiffAt_inv ℝ f0.ne') (by rw [← hf]; exact d1) (by rw [← hf]; exact d2)
  have g := k4.gen
  have g' : gen (1 / 2) c τ s (fun _ => r • V.starProjection) (tst β δ η fU fΨ) (up z) = _ := g
  rw [g', V3, ← hf, ← hp]
  refine mul_le_mul_of_nonneg_left ?_ F.γ0.le
  have G0 := gq_nonneg hS ha hq (0 + (p * (U + δ) * (e / 48 * A') + (1 + e) * (p * (β * A))))
    (0 + (p * (U + δ) * (e / 48 * B') + (1 + e) * (p * (β * B))))
  have G1 : 0 ≤ 2 / f ^ 3 * gq S2 q a (0 + (p * (U + δ) * (e / 48 * A') + (1 + e) * (p * (β * A))))
    (0 + (p * (U + δ) * (e / 48 * B') + (1 + e) * (p * (β * B)))) (0 + (p * (U + δ) * (e / 48 * A') + (1 + e) * (p * (β * A))))
    (0 + (p * (U + δ) * (e / 48 * B') + (1 + e) * (p * (β * B)))) := mul_nonneg (by positivity) G0
  have G2 : 0 + (p * (U + δ) * (e / 48 * (M + 1 / 48 * gq S2 q a A' B' A' B')) +
      (1 + e) * (p * (β * (L - (1 - β) * gq S2 q a A B A B / (U + δ)))) +
        2 * gq S2 q a (p * (β * A)) (p * (β * B)) (e / 48 * A') (e / 48 * B')) ≤ p * Y := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hY p0.le)
    have : gq S2 q a (p * (β * A)) (p * (β * B)) (e / 48 * A') (e / 48 * B') = p * (β * (e / 48) * gq S2 q a A B A' B') := by
      rw [gq, gq]; ring
    rw [this]; ring
  have G3 := mul_le_mul_of_nonneg_left G2 (by positivity : 0 ≤ (f ^ 2)⁻¹)
  linarith

end RTS.RankStrongTest
