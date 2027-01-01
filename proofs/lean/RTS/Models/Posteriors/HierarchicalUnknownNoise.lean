import RTS.Models.Posteriors.HierarchicalNonCentered
import RTS.Models.Posteriors.UnknownNoiseModels

/-!
# Hierarchical linear models with unknown noise levels (paper: `prop:models`)

The observation `y s` is normal. Its mean is the linear predictor `MdlHier.pred X Z grp s` with the effects `exp (τ) z` in non-centered form, and
its variance is `u s + exp (2 λ (h s))`. The number `u s ≥ 0` is the known variance of the measurement error, which may be zero, and `exp (λ g)`
is an unknown standard deviation, such as the noise level of an instrument or the intrinsic scatter of a population of galaxies.
* `desc`: the conditions of the general theorem `MdlNetSigma.model`. They follow from `MdlHier.pred_err`.
Linear regression without random effects is `MdlNetNoise.linear_desc`.
-/

open Real Finset Filter Topology WithLp
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlHierScatter

open MdlDefs MdlNetBase MdlNetPrior MdlHierField MdlHier MdlNetSigmaField MdlNetSigma

variable {A R G H S : Type*} [Fintype A] [Fintype R] [Fintype G] [Fintype H] [Fintype S]

/-- Along the field `(μ, z, clip(τ) / (1 + |(μ, z)|))` the predictors change at a rate between `1` and `2` times their value, up to a constant. -/
theorem desc (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) (M : A ⊕ R ⊕ G → ℝ) {V : A ⊕ R ⊕ G → ℝ} (V0 : ∀ j, 0 < V j) :
    Desc (hfld 1 1) (nprior M V) (pred X Z grp) := by
  obtain ⟨ρ, C, ρ0, C0, low, desc⟩ := nprior_desc M V0
  obtain ⟨D, D0, hD⟩ := pred_err X Z grp
  have hV : ∀ x : Par A R G, 0 ≤ 1 + ‖x‖ ^ 2 := fun x => by positivity
  have low' : ∀ x : Par A R G, 1 * ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 + 0 := fun x => by linarith
  have co : ∀ j : A ⊕ R ⊕ G, Sm (fun x : Par A R G => 1 + ‖x‖ ^ 2) fun x => x j := fun j =>
    quad_lin (EuclideanSpace.proj j : Par A R G →L[ℝ] ℝ)
  have ps : ∀ s, Sm (fun x : Par A R G => 1 + ‖x‖ ^ 2) (pred X Z grp s) := fun s =>
    (Sm.sum univ hV fun a _ => (Sm.const hV (X s a)).mul hV (co (.inl a))).add
      (Sm.sum univ hV fun r _ => (Sm.const hV (Z s r)).mul hV (Sm.mul hV
        (by have h := exp_sm hV one_pos low' 1 (.inr (.inr (grp r))); simp only [one_mul] at h; exact h) (co (.inr (.inl r)))))
  refine ⟨lip one_pos le_rfl zero_le_one, hfld_size one_pos le_rfl zero_le_one, grow one_pos le_rfl zero_le_one, ⟨ρ, C, ρ0, low, fun x => ?_⟩,
    Sm.temp hV (temp_nprior M V) (quad_lin (ContinuousLinearMap.id ℝ (Par A R G))), ps, 2, D, fun s x => ?_⟩
  · rw [inner_hfld]
    exact desc x _ _ (mlt_mem one_pos le_rfl zero_le_one x) (hfld_eq 1 1 x)
  · obtain ⟨d, d1, d2⟩ := hD s x 1 one_pos
    have κ0 := fac_pos one_pos zero_le_one x
    have κ1 := fac_le one_pos le_rfl zero_le_one x
    refine ⟨1 + 1 / (1 + 1 * ‖eff x‖), by linarith, by linarith, ?_⟩
    rw [fderiv_of_line ((ps s).1.differentiable (by simp) x) d1]
    simpa only [norm_eq_abs, smul_eq_mul, one_mul] using d2

end RTS.MdlHierScatter
