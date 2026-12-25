import RTS.Directional.OtherKicks.StationaryMeans

/-!
# Skewed errors move the posterior means of mCCAdL and NOGIN (paper on the thermostat: `sec:relation`, online appendix: `sec:s-skewed`)

The target is `N(m, H⁻¹)`, the errors `ε` of the scores do not depend on the position, and they have mean zero and finite third moments.
`k = E[ε |ε|²]` is their third moment and `B` the batch size. For small steps the mean position of a stationary law with finite first moments is

* `mccadl_mean`: `m - (h² / (2 B²)) H⁻¹ k + o(h²)` for mCCAdL with a fixed scalar friction,
* `nogin_mean`: `m - (h² / (4 B²)) H⁻¹ k + o(h²)` for NOGIN.

`HalfDamping.position` is the common part of the two proofs. It solves the equations of `StationaryMeans` for the mean position.
-/

open MeasureTheory Measure Filter Topology Asymptotics
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.OtherKicks

open CoordPath (Stat)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If the matrices `T h` tend to `2 I` and `T h (u h)` has a limit, then `u h` tends to one half of this limit. -/
theorem solve_limit {l : Filter ℝ} {T : ℝ → E →L[ℝ] E} {u : ℝ → E} {w : E} (hT : Tendsto (fun h => ‖T h - (2 : ℝ) • 1‖) l (𝓝 0))
    (hw : Tendsto (fun h => T h (u h)) l (𝓝 w)) : Tendsto u l (𝓝 ((1 / 2 : ℝ) • w)) := by
  have d : ∀ h, ‖(2 : ℝ) • u h - T h (u h)‖ ≤ ‖T h - (2 : ℝ) • 1‖ * ‖u h‖ := fun h => by
    rw [norm_sub_rev]; exact (T h - (2 : ℝ) • 1).le_opNorm (u h)
  have z : Tendsto (fun h => (2 : ℝ) • u h - T h (u h)) l (𝓝 0) := by
    have b : Tendsto (fun h => ‖T h - (2 : ℝ) • 1‖ * ‖T h (u h)‖) l (𝓝 0) := by simpa using hT.mul hw.norm
    refine squeeze_zero_norm' ?_ b
    filter_upwards [hT.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with h h1
    have c : ‖u h‖ ≤ ‖T h (u h)‖ := by
      have e : ‖(2 : ℝ) • u h‖ ≤ ‖(2 : ℝ) • u h - T h (u h)‖ + ‖T h (u h)‖ := by
        simpa using norm_add_le ((2 : ℝ) • u h - T h (u h)) (T h (u h))
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at e
      nlinarith [norm_nonneg (u h), d h]
    exact (d h).trans (mul_le_mul_of_nonneg_left c (norm_nonneg _))
  have s := (z.add hw).const_smul (1 / 2 : ℝ)
  simp only [sub_add_cancel, zero_add, smul_smul] at s
  norm_num at s
  simpa using s

variable {J : Type*} [Fintype J] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E}

/-- **From the equation for the mean score to the mean position.** The matrices `F h ε` are `I - Ẑ/2` up to terms of higher order, and the numbers
`c h` and `b h` tend to `1` and `b₀`. -/
theorem HalfDamping.position {F : ℝ → (J → E) → E →L[ℝ] E} {a q : ℝ → ℝ} (D : HalfDamping F a q) (hν : ErrorLaw ν) (hB : 2 ≤ Fintype.card J)
    (H : E ≃L[ℝ] E) (m : E) {c b : ℝ → ℝ} {b₀ : ℝ} (hc : Tendsto c (𝓝[>] 0) (𝓝 1)) (hb : Tendsto b (𝓝[>] 0) (𝓝 b₀)) {x : ℝ → E}
    (eq : ∀ᶠ h in 𝓝[>] 0, H (m - x h) + c h • (∫ ε, F h ε ∂batch J ν) (H (m - x h)) = -(b h • ∫ ε, F h ε (mean ε) ∂batch J ν)) :
    (fun h => x h - m + (b₀ * h ^ 2 / (4 * Fintype.card J ^ 2)) • H.symm (skew ν)) =o[𝓝[>] 0] fun h : ℝ => h ^ 2 := by
  let T : ℝ → E →L[ℝ] E := fun h => 1 + c h • ∫ ε, F h ε ∂batch J ν
  have hT : Tendsto (fun h => ‖T h - (2 : ℝ) • 1‖) (𝓝[>] 0) (𝓝 0) := by
    have t := (((tendsto_const_nhds (x := (1 : E →L[ℝ] E))).add (hc.smul (D.average hν))).sub_const ((2 : ℝ) • 1)).norm
    have e : ‖(1 : E →L[ℝ] E) + (1 : ℝ) • (1 : E →L[ℝ] E) - (2 : ℝ) • 1‖ = 0 := by rw [norm_eq_zero]; module
    rwa [e] at t
  have hw : Tendsto (fun h => T h ((h ^ 2)⁻¹ • H (m - x h))) (𝓝[>] 0) (𝓝 ((b₀ * (1 / (2 * Fintype.card J ^ 2))) • skew ν)) := by
    have t := (hb.smul (D.noise hν hB)).neg
    rw [smul_neg, neg_neg, smul_smul] at t
    refine t.congr' ?_
    filter_upwards [eq] with h hh
    change -(b h • (h ^ 2)⁻¹ • ∫ ε, F h ε (mean ε) ∂batch J ν) =
      (h ^ 2)⁻¹ • H (m - x h) + c h • (∫ ε, F h ε ∂batch J ν) ((h ^ 2)⁻¹ • H (m - x h))
    rw [map_smul, smul_comm (c h), ← smul_add, hh, smul_neg, smul_comm (b h)]
  have s := (H.symm.continuous.tendsto _).comp (solve_limit hT hw)
  have B0 : (Fintype.card J : ℝ) ≠ 0 := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this.ne'
  refine isLittleO_of_tendsto 2 (g := fun h => -((h ^ 2)⁻¹ • (m - x h))) (w := -((b₀ / (4 * Fintype.card J ^ 2)) • H.symm (skew ν))) ?_ ?_
  · refine Tendsto.neg ?_
    have e : H.symm ((1 / 2 : ℝ) • (b₀ * (1 / (2 * Fintype.card J ^ 2))) • skew ν) = (b₀ / (4 * Fintype.card J ^ 2)) • H.symm (skew ν) := by
      rw [map_smul, map_smul, smul_smul]; congr 1; field_simp; ring
    rw [e] at s
    refine s.congr fun h => ?_
    rw [Function.comp_apply, map_smul, ContinuousLinearEquiv.symm_apply_apply]
  · filter_upwards [self_mem_nhdsWithin] with h h0
    have h0 : h ≠ 0 := (h0 : 0 < h).ne'
    rw [smul_sub, smul_neg, smul_neg, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 h0), smul_smul]
    match_scalars <;> field_simp

/-! ### The two samplers -/

/-- **Skewed errors move the mean of mCCAdL.** The target is `N(m, H⁻¹)`, and the errors do not depend on the position. The scalar friction `γ` is
fixed. For every family of stationary laws `μ h` with finite first moments, the mean position is `m - (h² / (2 B²)) H⁻¹ k + o(h²)` for `h → 0`, with
`k = E[ε |ε|²]`. -/
theorem mccadl_mean (H : E ≃L[ℝ] E) (m : E) (γ : ℝ) (hν : ErrorLaw ν) (hB : 2 ≤ Fintype.card J) {μ : ℝ → Measure (E × E)}
    (st : ∀ᶠ h in 𝓝[>] 0, IsProbabilityMeasure (μ h) ∧ Stat (mccadl (J := J) (H : E →L[ℝ] E) m γ h) (mccadlDraws J ν) (μ h) ∧
      Integrable (fun z => z) (μ h)) :
    (fun h => ∫ z, z.1 ∂μ h - m + (h ^ 2 / (2 * Fintype.card J ^ 2)) • H.symm (skew ν)) =o[𝓝[>] 0] fun h : ℝ => h ^ 2 := by
  have hc : Tendsto (fun h : ℝ => Real.exp (-(γ * h))) (𝓝[>] 0) (𝓝 1) := by
    have c : Continuous fun h : ℝ => Real.exp (-(γ * h)) := by fun_prop
    have t := c.tendsto 0
    simp only [mul_zero, neg_zero, Real.exp_zero] at t
    exact t.mono_left nhdsWithin_le_nhds
  have hb : Tendsto (fun h : ℝ => 2 * Real.exp (-(γ * h))) (𝓝[>] 0) (𝓝 2) := by simpa using hc.const_mul 2
  refine (exp_damping.position hν hB H m hc hb (x := fun h => ∫ z, z.1 ∂μ h) ?_).congr_left fun h => ?_
  · filter_upwards [st, self_mem_nhdsWithin] with h hh h0
    have := hh.1
    exact (mccadl_equation hν hB h0 hh.2.1 hh.2.2).2
  · congr 2; ring

/-- **Skewed errors move the mean of NOGIN**, by half as much: for every family of stationary laws `μ h` with finite first moments, the mean
position is `m - (h² / (4 B²)) H⁻¹ k + o(h²)` for `h → 0`. -/
theorem nogin_mean (H : E ≃L[ℝ] E) (m : E) {γ : ℝ} (hγ : 0 ≤ γ) (hν : ErrorLaw ν) (hB : 2 ≤ Fintype.card J) {μ : ℝ → Measure (E × E)}
    (st : ∀ᶠ h in 𝓝[>] 0, IsProbabilityMeasure (μ h) ∧ Stat (nogin (J := J) (H : E →L[ℝ] E) m γ h) (noginDraws J ν) (μ h) ∧
      Integrable (fun z => z) (μ h)) :
    (fun h => ∫ z, z.1 ∂μ h - m + (h ^ 2 / (4 * Fintype.card J ^ 2)) • H.symm (skew ν)) =o[𝓝[>] 0] fun h : ℝ => h ^ 2 := by
  refine ((nogin_damping hγ).position hν hB H m tendsto_const_nhds (tendsto_const_nhds (x := (1 : ℝ))) (x := fun h => ∫ z, z.1 ∂μ h)
    ?_).congr_left fun h => ?_
  · filter_upwards [st, self_mem_nhdsWithin] with h hh h0
    have := hh.1
    rw [one_smul, one_smul]
    exact (nogin_equation hγ hν hB h0 hh.2.1 hh.2.2).2
  · rw [one_mul]

end RTS.OtherKicks
