import RTS.Models.Posteriors.HierarchicalNonCentered
import RTS.Models.Posteriors.UnknownNoiseModels

/-!
# Hierarchical linear models with unknown noise levels are models (paper: `prop:models`)

The observation `y s` is normal. Its mean is the linear predictor `MdlHier.pred X Z grp s` with the effects `exp (τ) z` in non-centered form, and
its variance is `u s + exp (2 λ (h s))`. The number `u s ≥ 0` is the known variance of the measurement error, which may be zero, and `exp (λ g)`
is an unknown standard deviation, such as the noise level of an instrument or the intrinsic scatter of a population of galaxies.
* `desc`: the conditions of the general theorem `MdlNetSigma.model`. They follow from `MdlHier.pred_err`.
* `model`: the potential of the posterior is a model.
* `random_effects`: the normal model with random effects, where the standard deviations between and within the groups are unknown.
Linear regression without random effects is `MdlNetNoise.linear`.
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

/-- **Hierarchical linear models with unknown noise levels are models**, if the constant `c` is large enough. The observation `y s` is normal with
the mean `pred X Z grp s` and the variance `u s + exp (2 λ (h s))`, where the number `u s ≥ 0` is known. The priors are `μ a ~ N(m a, v a)`,
`z r ~ N(0, 1)`, `τ g ~ N(t g, w g)` and `λ g ~ N(t' g, w' g)`, all independent. The loss of every single observation is slow relative to the
potential. -/
theorem model (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) (h : S → H) (y : S → ℝ) {u : S → ℝ} (u0 : ∀ s, 0 ≤ u s) (m : A → ℝ) {v : A → ℝ}
    (v0 : ∀ a, 0 < v a) (t : G → ℝ) {w : G → ℝ} (w0 : ∀ g, 0 < w g) (t' : H → ℝ) {w' : H → ℝ} (w0' : ∀ g, 0 < w' g) : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c →
    Model (fun x : WithLp 2 (Par A R G × EuclideanSpace ℝ H) => c + ∑ s, loss (u s) (y s) (pred X Z grp s x.fst) (x.snd (h s)) +
      (∑ a, (mu x.fst a - m a) ^ 2 / (2 * v a) + ∑ r, ze x.fst r ^ 2 / 2 + ∑ g, (ta x.fst g - t g) ^ 2 / (2 * w g) +
        ∑ g, (x.snd g - t' g) ^ 2 / (2 * w' g))) (nfld (hfld 1 1)) ∧
    ∀ s, Sm (fun x : WithLp 2 (Par A R G × EuclideanSpace ℝ H) => c + ∑ s, loss (u s) (y s) (pred X Z grp s x.fst) (x.snd (h s)) +
      (∑ a, (mu x.fst a - m a) ^ 2 / (2 * v a) + ∑ r, ze x.fst r ^ 2 / 2 + ∑ g, (ta x.fst g - t g) ^ 2 / (2 * w g) +
        ∑ g, (x.snd g - t' g) ^ 2 / (2 * w' g))) fun x => loss (u s) (y s) (pred X Z grp s x.fst) (x.snd (h s)) := by
  have V0 : ∀ j, 0 < (Sum.elim v (Sum.elim (fun _ => 1) w) : A ⊕ R ⊕ G → ℝ) j := by rintro (a | r | g); exacts [v0 a, one_pos, w0 g]
  have e : ∀ x : Par A R G, ∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, (ta x g - t g) ^ 2 / (2 * w g) =
      nprior (Sum.elim m (Sum.elim (fun _ => 0) t)) (Sum.elim v (Sum.elim (fun _ => 1) w)) x := fun x => by
    rw [nprior_par]; simp only [sub_zero, mul_one]
  simp only [e]
  exact MdlNetSigma.model (desc X Z grp _ V0) h y u0 t' w0'

/-- **The normal model with random effects.** The observation `y s` belongs to the group `g s` and has the distribution
`N(μ + exp (τ) z (g s), exp (λ)²)`. The standard deviation `exp τ` between the groups and the standard deviation `exp λ` within the groups are
unknown. The priors are `μ ~ N(m, v)`, `z j ~ N(0, 1)`, `τ ~ N(t, w)` and `λ ~ N(t', w')`. -/
theorem random_effects {J : Type*} [Fintype J] (g : S → J) (y : S → ℝ) (m : ℝ) {v : ℝ} (v0 : 0 < v) (t : ℝ) {w : ℝ} (w0 : 0 < w) (t' : ℝ)
    {w' : ℝ} (w0' : 0 < w') : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → Model (fun x : WithLp 2 (Par Unit J Unit × EuclideanSpace ℝ Unit) => c +
      ∑ s, ((mu x.fst () + exp (ta x.fst ()) * ze x.fst (g s) - y s) ^ 2 / (2 * exp (2 * x.snd ())) + x.snd ()) +
      ((mu x.fst () - m) ^ 2 / (2 * v) + ∑ j, ze x.fst j ^ 2 / 2 + (ta x.fst () - t) ^ 2 / (2 * w) + (x.snd () - t') ^ 2 / (2 * w')))
        (nfld (hfld 1 1)) := by
  classical
  obtain ⟨c₀, h⟩ := model (A := Unit) (G := Unit) (H := Unit) (fun (_ : S) _ => 1) (fun s j => if g s = j then 1 else 0) (fun _ => ())
    (fun _ => ()) y (u := fun _ => 0) (fun _ => le_rfl) (fun _ => m) (fun _ => v0) (fun _ => t) (fun _ => w0) (fun _ => t') (fun _ => w0')
  refine ⟨c₀, fun c hc => ?_⟩
  have h1 := (h c hc).1
  have e : ∀ a : ℝ, 2 * a / 2 = a := fun a => by ring
  simpa [pred, loss, e] using h1

end RTS.MdlHierScatter
