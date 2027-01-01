import RTS.Models.Posteriors.UnknownNoiseRegression

/-!
# Networks with shared weights (paper: `prop:models`)

In `MdlNet` every weight is a parameter of its own. Here the weights and biases of layer `k` are any linear functions of the parameters of layer `k`.
This is the class `Arch` of `MdlNetLayer`, so the proofs are the same.
* `model`: the potential of the posterior is a model, for the activation functions of the class `Act` and all losses of the class `Loss`.
-/

open Real Finset Filter Topology WithLp
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlNetShare

open MdlDefs MdlNetBase MdlNetBlock MdlNetAct MdlNetLoss MdlNetPrior MdlNetLayer MdlNetSigmaField MdlNetSigma

variable {J S H : Type*} [Fintype J] [Fintype S] [Fintype H] {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {l : ℕ} {lay : J → ℕ} {σ : ℝ → ℝ} {κ : ℝ}

/-- **Networks with shared weights are models.** The parameter `p` belongs to the layer `lay p`, and by `N.Local` the weights and biases of the layer
`k` are linear functions of the parameters of this layer. The parameters have independent priors `N(m p, v p)`. The data point `s` has the input `x s`
and the loss `ℓ s`, a function of the output of the network. The loss of every single data point is slow relative to the potential. -/
theorem model {N : Arch (EuclideanSpace ℝ J) ι} (hN : N.Local (blk lay) l) (hl : ∀ p, lay p ≤ l) (hσ : Act σ κ) (x : S → ι 0 → ℝ)
    {ℓ : S → (ι (l + 1) → ℝ) → ℝ} (hℓ : ∀ s, Loss (ℓ s)) (m : J → ℝ) {v : J → ℝ} (v0 : ∀ p, 0 < v p) {c : ℝ} (c1 : 1 ≤ c) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      Model (fun θ => c + ∑ s, ℓ s (N.out σ l θ (x s)) + ∑ p, (θ p - m p) ^ 2 / (2 * v p)) (fld (blk lay) l ε)) ∧
    ∀ s, Sm (fun θ => c + ∑ s, ℓ s (N.out σ l θ (x s)) + ∑ p, (θ p - m p) ^ 2 / (2 * v p)) fun θ => ℓ s (N.out σ l θ (x s)) :=
  MdlNetData.model (η := fun s θ => N.out σ l θ (x s)) hl hℓ (fun s => out_temp hσ.temperate (x s))
    (fun s θ => out_last hN (hσ.temperate.1.differentiable (by simp)) θ (x s))
    (fun k hk => by
      obtain ⟨C, C0, h⟩ := out_err hN hσ hk
      exact ⟨κ ^ (l - k), C, pow_nonneg hσ.nonneg _, C0, fun s θ => h θ (x s)⟩) m v0 c1

end RTS.MdlNetShare
