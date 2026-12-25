import RTS.Dynamics.GaussianEnergy.OptimalAcceptance
import RTS.Adjusted.NoisyTests.NoisyTestChain

/-!
# The efficiency of one coordinate as a function of the trajectory angle (paper: running text after `prop:tuning`)

With `G(ϑ) = sin²(ϑ/√2)/18`, the maximal efficiency `E*(ϑ) = C (1 - cos ϑ) / (ϑ G(ϑ)^{1/4})` tends to infinity at `ϑ = √2
π`, the first positive zero of `G` (`diverges`, `zeros`). A stationary chain has `E (x₁' - x₁)² ≤ 4` for a coordinate of
variance one, so a trajectory of `K` gradients has at most `4/K` squared jump per gradient, and the divergence is not
attained (`jump_le_four`).
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace RTS.TextAdjProfiles

/-- The profile of the ray tracer. -/
noncomputable def GRT (ϑ : ℝ) : ℝ := sin (ϑ / √2) ^ 2 / 18

/-- `G_RT` vanishes exactly at the multiples of `√2 π`. -/
theorem zeros (ϑ : ℝ) : GRT ϑ = 0 ↔ ∃ k : ℤ, ϑ = k * (√2 * π) := by
  have s2 : √2 ≠ 0 := by positivity
  rw [GRT, div_eq_zero_iff, or_iff_left (by norm_num : ¬ (18 : ℝ) = 0), pow_eq_zero_iff two_ne_zero, sin_eq_zero_iff]
  refine exists_congr fun k => ?_
  rw [eq_div_iff s2]
  constructor <;> intro h <;> linarith

/-- `E*(ϑ)` tends to infinity at the radial period `ϑ = √2 π`, for every constant `C > 0`. -/
theorem diverges {C : ℝ} (hC : 0 < C) :
    Tendsto (fun ϑ => C * (1 - cos ϑ) / (ϑ * GRT ϑ ^ (1 / 4 : ℝ))) (𝓝[≠] (√2 * π)) atTop := by
  have s2 : 0 < √2 := by positivity
  have p0 : 0 < √2 * π := by positivity
  have c1 : cos (√2 * π) < 1 := by
    refine lt_of_le_of_ne (cos_le_one _) fun h => ?_
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp h
    have : √2 = 2 * k := by
      have := mul_right_cancel₀ pi_ne_zero (by linarith : √2 * π = (2 * k) * π); exact this
    exact irrational_sqrt_two ⟨2 * k, by push_cast; linarith⟩
  have num : Tendsto (fun ϑ => C * (1 - cos ϑ)) (𝓝[≠] (√2 * π)) (𝓝 (C * (1 - cos (√2 * π)))) :=
    ((continuous_const.mul (continuous_const.sub continuous_cos)).tendsto _).mono_left nhdsWithin_le_nhds
  have cG : Continuous GRT := by unfold GRT; fun_prop
  have G0 : GRT (√2 * π) = 0 := (zeros _).mpr ⟨1, by simp⟩
  have cd : Continuous fun ϑ => ϑ * GRT ϑ ^ (1 / 4 : ℝ) := continuous_id.mul (cG.rpow_const fun _ => Or.inr (by norm_num))
  have den : Tendsto (fun ϑ => ϑ * GRT ϑ ^ (1 / 4 : ℝ)) (𝓝[≠] (√2 * π)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := cd.tendsto (√2 * π)
      rw [G0, zero_rpow (by norm_num), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have near : ∀ᶠ ϑ in 𝓝[≠] (√2 * π), 0 < ϑ ∧ ϑ < 2 * (√2 * π) := by
        refine nhdsWithin_le_nhds (Ioo_mem_nhds p0 (by linarith))
      filter_upwards [near, self_mem_nhdsWithin] with ϑ h hne
      have g : 0 < GRT ϑ := by
        refine lt_of_le_of_ne (by unfold GRT; positivity) fun e => hne ?_
        obtain ⟨k, hk⟩ := (zeros ϑ).mp e.symm
        have k0 : 0 < (k : ℝ) := by
          by_contra hc; push_neg at hc; nlinarith [h.1]
        have k2 : (k : ℝ) < 2 := by by_contra hc; push_neg at hc; nlinarith [h.2]
        have : k = 1 := by have a : 0 < k := by exact_mod_cast k0
                           have b : k < 2 := by exact_mod_cast k2
                           omega
        rw [hk, this]; simp
      exact mul_pos h.1 (rpow_pos_of_pos g _)
  have := num.pos_mul_atTop (mul_pos hC (by linarith)) (tendsto_inv_nhdsGT_zero.comp den)
  exact this.congr fun ϑ => by simp [div_eq_mul_inv]

/-- At stationarity a coordinate of variance one has an expected squared jump of at most `4` per trajectory. -/
theorem jump_le_four {X : Type*} [MeasurableSpace X] {P : Kernel X X} [IsMarkovKernel P] {π' : Measure X}
    [IsProbabilityMeasure π']
    (h : P.Invariant π') {f : X → ℝ} (hf : MemLp f 2 π') (hv : Var[f; π'] = 1) :
    ∫ z, (f z.2 - f z.1) ^ 2 ∂(π' ⊗ₘ P) ≤ 4 := by
  rw [ReversibleChain.sq_jump h hf, ReversibleChain.norm_cen, hv]
  have a := abs_real_inner_le_norm (ReversibleChain.cen hf) (ReversibleChain.op h (ReversibleChain.cen hf))
  have n1 := ReversibleChain.norm_op h (ReversibleChain.cen hf)
  have n2 := ReversibleChain.norm_cen hf
  rw [hv] at n2
  have n3 : ‖ReversibleChain.cen hf‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg (ReversibleChain.cen hf)), n2, Real.sqrt_one]
  rw [n3, one_mul] at a
  rw [n3] at n1
  have := neg_abs_le (inner ℝ (ReversibleChain.cen hf) (ReversibleChain.op h (ReversibleChain.cen hf)))
  linarith

end RTS.TextAdjProfiles
