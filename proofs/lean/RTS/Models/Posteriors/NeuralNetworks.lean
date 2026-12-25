import RTS.Models.Posteriors.LayeredPosteriors
import RTS.Models.Posteriors.NetworkLayers
import RTS.Models.Posteriors.ClassificationRobustLosses

/-!
# Bayesian neural networks are models (paper: `prop:models`)

A fully connected network with `l` hidden layers of any widths. `ι k` is the set of units of layer `k`, where layer `0` is the input and
layer `l + 1` the output. The parameter vector `θ` contains all weights and biases, and they have independent normal priors.
* `model`: the potential of the posterior is a model in the sense of `MdlDefs.Model`, for every activation function of the class `Act`
  and all losses of the class `Loss`.
* `regression`, `classification`, `counts`: a normal likelihood with `tanh`, a softmax likelihood with the sigmoid linear unit, and a
  Poisson likelihood with `softplus`.

The proof is in `MdlNetBlock` and `MdlNetField` (the field), `MdlNetLayer` (derivatives of the network) and `MdlNetData` (layered models).
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlNet

open MdlDefs MdlNetBase MdlNetBlock MdlNetAct MdlNetLoss MdlNetMore MdlNetPrior MdlNetLayer

/-- The weights and biases of a network with `l` hidden layers. The index `⟨k, i, some j⟩` belongs to the weight from the unit `j` of
layer `k` to the unit `i` of layer `k + 1`, and `⟨k, i, none⟩` to the bias of this unit. -/
abbrev Wts (ι : ℕ → Type*) (l : ℕ) := Σ k : Fin (l + 1), ι (k + 1) × Option (ι k)

variable {ι : ℕ → Type*} {l : ℕ}

/-- The weight from the unit `j` of layer `k` to the unit `i` of layer `k + 1`. -/
def weight (θ : EuclideanSpace ℝ (Wts ι l)) (k : ℕ) (i : ι (k + 1)) (j : ι k) : ℝ :=
  if h : k < l + 1 then θ ⟨⟨k, h⟩, i, some j⟩ else 0

/-- The bias of the unit `i` of layer `k + 1`. -/
def bias (θ : EuclideanSpace ℝ (Wts ι l)) (k : ℕ) (i : ι (k + 1)) : ℝ :=
  if h : k < l + 1 then θ ⟨⟨k, h⟩, i, none⟩ else 0

/-- The layer to which a weight or bias belongs. -/
def lay (w : Wts ι l) : ℕ := w.1

variable [∀ k, Fintype (ι k)]

/-- The output of the hidden layer `k` for the input `x`. -/
def hidden (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Wts ι l)) (x : ι 0 → ℝ) : (k : ℕ) → ι k → ℝ
  | 0 => x
  | k + 1 => fun i => σ (∑ j, weight θ k i j * hidden σ θ x k j + bias θ k i)

/-- **The output of the network** for the input `x`. -/
def net (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Wts ι l)) (x : ι 0 → ℝ) (i : ι (l + 1)) : ℝ :=
  ∑ j, weight θ l i j * hidden σ θ x l j + bias θ l i

/-- **The descent field of a network.** Let `θ_k` be the weights and biases between the layers `k` and `k + 1`, and let
`s_k = (1 + |θ|²)^(2^(-k-1))`. The field leaves the output layer `θ_l` as it is and multiplies `θ_k` for `k < l` by
`ε s_k / ((s_k + |θ_k|) ∏_{k < j ≤ l} (s_j + |θ_j|))`. -/
noncomputable def field (ε : ℝ) : EuclideanSpace ℝ (Wts ι l) → EuclideanSpace ℝ (Wts ι l) := fld (blk lay) l ε

section proof

/-- The network in the general form of `MdlNetLayer`. -/
noncomputable def full (ι : ℕ → Type*) [∀ k, Fintype (ι k)] (l : ℕ) : Arch (EuclideanSpace ℝ (Wts ι l)) ι where
  wt k i j := if h : k < l + 1 then EuclideanSpace.proj ⟨⟨k, h⟩, i, some j⟩ else 0
  bias k i := if h : k < l + 1 then EuclideanSpace.proj ⟨⟨k, h⟩, i, none⟩ else 0

theorem wt_eq (θ : EuclideanSpace ℝ (Wts ι l)) (k : ℕ) (i : ι (k + 1)) (j : ι k) : (full ι l).wt k i j θ = weight θ k i j := by
  unfold full weight
  by_cases h : k < l + 1
  · simp only [dif_pos h]; rfl
  · simp only [dif_neg h]; rfl

theorem bias_eq (θ : EuclideanSpace ℝ (Wts ι l)) (k : ℕ) (i : ι (k + 1)) : (full ι l).bias k i θ = bias θ k i := by
  unfold full bias
  by_cases h : k < l + 1
  · simp only [dif_pos h]; rfl
  · simp only [dif_neg h]; rfl

theorem hidden_eq (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Wts ι l)) (x : ι 0 → ℝ) (k : ℕ) :
    (full ι l).layer σ θ x k = hidden σ θ x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    change σ ((full ι l).pre θ k ((full ι l).layer σ θ x k) i) = σ (∑ j, weight θ k i j * hidden σ θ x k j + bias θ k i)
    rw [ih, Arch.pre]
    simp only [wt_eq, bias_eq]

theorem net_eq (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Wts ι l)) (x : ι 0 → ℝ) : (full ι l).out σ l θ x = net σ θ x := by
  funext i
  rw [Arch.out, net, Arch.pre, hidden_eq]
  simp only [wt_eq, bias_eq]

theorem lay_le (w : Wts ι l) : lay w ≤ l := Nat.lt_succ_iff.1 w.1.2

theorem full_local : (full ι l).Local (blk lay) l := fun k hk m _ θ => by
  have h : k < l + 1 := by omega
  constructor
  · intro i j
    rw [wt_eq, wt_eq, weight, weight, dif_pos h, dif_pos h, blk_apply]
    exact if_congr eq_comm rfl rfl
  · intro i
    rw [bias_eq, bias_eq, bias, bias, dif_pos h, dif_pos h, blk_apply]
    exact if_congr eq_comm rfl rfl

end proof

variable {S : Type*} [Fintype S]

/-- **Bayesian neural networks are models.** The network has `l` hidden layers with any numbers of units and the activation function
`σ`. The data point `s` has the input `x s` and the loss `ℓ s`, a function of the output of the network. The weights and biases have
independent priors `N(m w, v w)`. Then `c + ∑ s, ℓ s (net σ θ (x s)) + ∑ w, (θ w - m w)² / (2 v w)` is a model with the field
`field ε`, for every small `ε`. The loss of every single data point is smooth and slow relative to this potential. -/
theorem model {σ : ℝ → ℝ} {κ : ℝ} (hσ : Act σ κ) (x : S → ι 0 → ℝ) {ℓ : S → (ι (l + 1) → ℝ) → ℝ} (hℓ : ∀ s, Loss (ℓ s))
    (m : Wts ι l → ℝ) {v : Wts ι l → ℝ} (v0 : ∀ w, 0 < v w) {c : ℝ} (c1 : 1 ≤ c) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      Model (fun θ => c + ∑ s, ℓ s (net σ θ (x s)) + ∑ w, (θ w - m w) ^ 2 / (2 * v w)) (field ε)) ∧
    ∀ s, Sm (fun θ => c + ∑ s, ℓ s (net σ θ (x s)) + ∑ w, (θ w - m w) ^ 2 / (2 * v w)) fun θ => ℓ s (net σ θ (x s)) := by
  have h := MdlNetData.model (lay := lay) (η := fun s θ => (full ι l).out σ l θ (x s)) lay_le hℓ
    (fun s => out_temp hσ.temperate (x s))
    (fun s θ => out_last full_local (hσ.temperate.1.differentiable (by simp)) θ (x s))
    (fun k hk => by
      obtain ⟨C, C0, h⟩ := out_err (N := full ι l) full_local hσ hk
      exact ⟨κ ^ (l - k), C, pow_nonneg hσ.nonneg _, C0, fun s θ => h θ (x s)⟩) m v0 c1
  simp only [net_eq] at h
  exact h

/-- The prior with equal variances `1 / lam` is the weight decay `lam / 2 |θ|²`. -/
theorem decay {J : Type*} [Fintype J] (lam : ℝ) (θ : EuclideanSpace ℝ J) :
    ∑ w, (θ w - 0) ^ 2 / (2 * (1 / lam)) = lam / 2 * ‖θ‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [sub_zero, div_eq_mul_inv, mul_inv, one_div, inv_inv]; ring

section examples
variable (x : S → ι 0 → ℝ) {lam : ℝ} (l0 : 0 < lam)
include l0

/-- **Regression** with the activation function `tanh`, normal noise with standard deviation `sd`, and weight decay. The value `y s` is an
observation of the output unit `o s`. -/
theorem regression (o : S → ι (l + 1)) (y : S → ℝ) (sd : ℝ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
    Model (fun θ : EuclideanSpace ℝ (Wts ι l) => 1 + ∑ s, (net tanh θ (x s) (o s) - y s) ^ 2 / (2 * sd ^ 2) + lam / 2 * ‖θ‖ ^ 2)
      (field ε) := by
  have h := (model (l := l) act_tanh x (ℓ := fun s f => (f (o s) - y s) ^ 2 / (2 * sd ^ 2)) (fun s => unit (normal (y s) sd) (o s))
    (fun _ => 0) (v := fun _ => 1 / lam) (fun _ => by positivity) le_rfl).1
  simpa only [decay] using h

/-- **Classification** with the sigmoid linear unit, the softmax likelihood and weight decay. The class of the data point `s` is `y s`. -/
theorem classification (y : S → ι (l + 1)) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
    Model (fun θ : EuclideanSpace ℝ (Wts ι l) =>
      1 + ∑ s, (log (∑ j, exp (net silu θ (x s) j)) - net silu θ (x s) (y s)) + lam / 2 * ‖θ‖ ^ 2) (field ε) := by
  have h := (model (l := l) act_silu x (ℓ := fun s f => log (∑ j, exp (f j)) - f (y s)) (fun s => softmax (y s))
    (fun _ => 0) (v := fun _ => 1 / lam) (fun _ => by positivity) le_rfl).1
  simpa only [decay] using h

/-- **Counts** with the softplus function, the Poisson likelihood with the log link, and weight decay. -/
theorem counts (o : S → ι (l + 1)) (n : S → ℕ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
    Model (fun θ : EuclideanSpace ℝ (Wts ι l) => 1 + ∑ s, (exp (net softplus θ (x s) (o s)) - n s * net softplus θ (x s) (o s) +
      log (n s).factorial) + lam / 2 * ‖θ‖ ^ 2) (field ε) := by
  have h := (model (l := l) act_softplus x (ℓ := fun s f => exp (f (o s)) - n s * f (o s) + log (n s).factorial)
    (fun s => unit (poisson (n s)) (o s)) (fun _ => 0) (v := fun _ => 1 / lam) (fun _ => by positivity) le_rfl).1
  simpa only [decay] using h

end examples

end RTS.MdlNet
