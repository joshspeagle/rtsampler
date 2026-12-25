import RTS.Models.Posteriors.UnknownNoiseRegression

/-!
# Networks with shared weights, for example convolutional networks (paper: `prop:models`)

In `MdlNet` every weight is a parameter of its own. Here the weights and biases of layer `k` are any linear functions of the parameters of layer `k`.
This is the class `Arch` of `MdlNetLayer`, so the proofs are the same.
* `model`: the potential of the posterior is a model, for the activation functions of the class `Act` and all losses of the class `Loss`.
* `noise`: the same for normal observations with unknown noise levels.
* `conv_model`: convolutional networks with any windows, strides and numbers of channels. A layer whose window contains all positions is fully connected.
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

/-- **Networks with shared weights and unknown noise levels.** The value `y s` is an observation of the output unit `o s` for the input `x s`. It is
normal with the variance `u s + exp (2 λ (h s))`, where the number `u s ≥ 0` is known, and `λ g ~ N(t g, w g)`. -/
theorem noise {N : Arch (EuclideanSpace ℝ J) ι} (hN : N.Local (blk lay) l) (hl : ∀ p, lay p ≤ l) (hσ : Act σ κ) (x : S → ι 0 → ℝ)
    (o : S → ι (l + 1)) (h : S → H) (y : S → ℝ) {u : S → ℝ} (u0 : ∀ s, 0 ≤ u s) (m : J → ℝ) {v : J → ℝ} (v0 : ∀ p, 0 < v p) (t : H → ℝ)
    {w : H → ℝ} (w0 : ∀ g, 0 < w g) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c →
    Model (fun z : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H) =>
      c + ∑ s, loss (u s) (y s) (N.out σ l z.fst (x s) (o s)) (z.snd (h s)) +
        (∑ p, (z.fst p - m p) ^ 2 / (2 * v p) + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g))) (nfld (fld (blk lay) l ε)) ∧
    ∀ s, Sm (fun z : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H) =>
      c + ∑ s, loss (u s) (y s) (N.out σ l z.fst (x s) (o s)) (z.snd (h s)) +
        (∑ p, (z.fst p - m p) ^ 2 / (2 * v p) + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g)))
          fun z => loss (u s) (y s) (N.out σ l z.fst (x s) (o s)) (z.snd (h s)) := by
  refine MdlNetSigma.model (MdlNetNoise.layered (η := fun s θ => N.out σ l θ (x s) (o s)) hl
    (fun s => pre_temp (layer_temp hσ.temperate (x s) l) (o s))
    (fun s θ => hasDerivAt_pi.1 (out_last hN (hσ.temperate.1.differentiable (by simp)) θ (x s)) (o s))
    (fun k hk => ?_) m v0 ε0 ε1) h y u0 t w0
  obtain ⟨C, C0, h⟩ := out_err hN hσ hk
  refine ⟨κ ^ (l - k), C, pow_nonneg hσ.nonneg _, C0, fun s θ => ?_⟩
  obtain ⟨d, d1, d2⟩ := h θ (x s)
  exact ⟨d (o s), hasDerivAt_pi.1 d1 (o s), (norm_le_pi_norm _ (o s)).trans d2⟩

section convolution
variable {A K D : ℕ → Type*}

/-- The parameters of a convolutional network with `l` hidden layers. The index `⟨k, a, some (d, b)⟩` belongs to the entry `d` of the filter from the
channel `b` of layer `k` to the channel `a` of layer `k + 1`, and `⟨k, a, none⟩` to the bias of the channel `a`. -/
abbrev Filt (K D : ℕ → Type*) (l : ℕ) := Σ k : Fin (l + 1), K (k + 1) × Option (D k × K k)

/-- The entry `d` of the filter from the channel `b` of layer `k` to the channel `a` of layer `k + 1`. -/
def filt (θ : EuclideanSpace ℝ (Filt K D l)) (k : ℕ) (a : K (k + 1)) (d : D k) (b : K k) : ℝ :=
  if h : k < l + 1 then θ ⟨⟨k, h⟩, a, some (d, b)⟩ else 0

/-- The bias of the channel `a` of layer `k + 1`. -/
def shift (θ : EuclideanSpace ℝ (Filt K D l)) (k : ℕ) (a : K (k + 1)) : ℝ := if h : k < l + 1 then θ ⟨⟨k, h⟩, a, none⟩ else 0

/-- The layer to which a parameter belongs. -/
def layf (p : Filt K D l) : ℕ := p.1

variable [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (K k)] [∀ k, Fintype (D k)] (nb : (k : ℕ) → A (k + 1) → D k → A k)

/-- The hidden layer `k` of a convolutional network. A unit has a position and a channel. The window of the position `q` of layer `k + 1` consists of the
positions `nb k q d` of layer `k`. -/
def feat (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Filt K D l)) (x : A 0 × K 0 → ℝ) : (k : ℕ) → A k × K k → ℝ
  | 0 => x
  | k + 1 => fun i => σ (∑ d, ∑ b, filt θ k i.2 d b * feat σ θ x k (nb k i.1 d, b) + shift θ k i.2)

/-- **The output of a convolutional network.** -/
def conv (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Filt K D l)) (x : A 0 × K 0 → ℝ) (i : A (l + 1) × K (l + 1)) : ℝ :=
  ∑ d, ∑ b, filt θ l i.2 d b * feat nb σ θ x l (nb l i.1 d, b) + shift θ l i.2

/-- The convolutional network in the general form of `MdlNetLayer`. -/
noncomputable def arch (l : ℕ) : Arch (EuclideanSpace ℝ (Filt K D l)) fun k => A k × K k where
  wt k i j := if h : k < l + 1 then ∑ d, if nb k i.1 d = j.1 then EuclideanSpace.proj ⟨⟨k, h⟩, i.2, some (d, j.2)⟩ else 0 else 0
  bias k i := if h : k < l + 1 then EuclideanSpace.proj ⟨⟨k, h⟩, i.2, none⟩ else 0

theorem wt_eq (θ : EuclideanSpace ℝ (Filt K D l)) (k : ℕ) (i : A (k + 1) × K (k + 1)) (j : A k × K k) :
    (arch nb l).wt k i j θ = ∑ d, if nb k i.1 d = j.1 then filt θ k i.2 d j.2 else 0 := by
  unfold arch filt
  by_cases h : k < l + 1
  · simp only [dif_pos h]
    refine (map_sum (ContinuousLinearMap.apply ℝ ℝ θ) _ _).trans (sum_congr rfl fun d _ => ?_)
    split_ifs <;> rfl
  · simp only [dif_neg h, ite_self, sum_const_zero]; rfl

theorem bias_eq (θ : EuclideanSpace ℝ (Filt K D l)) (k : ℕ) (i : A (k + 1) × K (k + 1)) : (arch nb l).bias k i θ = shift θ k i.2 := by
  unfold arch shift
  by_cases h : k < l + 1
  · simp only [dif_pos h]; rfl
  · simp only [dif_neg h]; rfl

theorem pre_eq (θ : EuclideanSpace ℝ (Filt K D l)) (k : ℕ) (z : A k × K k → ℝ) (i : A (k + 1) × K (k + 1)) :
    (arch nb l).pre θ k z i = ∑ d, ∑ b, filt θ k i.2 d b * z (nb k i.1 d, b) + shift θ k i.2 := by
  rw [Arch.pre, bias_eq]
  simp only [wt_eq, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [sum_ite_eq, mem_univ, if_true]

theorem feat_eq (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Filt K D l)) (x : A 0 × K 0 → ℝ) (k : ℕ) :
    (arch nb l).layer σ θ x k = feat nb σ θ x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    change σ ((arch nb l).pre θ k ((arch nb l).layer σ θ x k) i) = _
    rw [ih, pre_eq]; rfl

theorem conv_eq (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Filt K D l)) (x : A 0 × K 0 → ℝ) : (arch nb l).out σ l θ x = conv nb σ θ x := by
  funext i
  rw [Arch.out, feat_eq, pre_eq]; rfl

theorem arch_local : (arch (K := K) nb l).Local (blk (layf : Filt K D l → ℕ)) l := fun k hk m _ θ => by
  have h : k < l + 1 := by omega
  constructor
  · intro i j
    rw [wt_eq, wt_eq]
    by_cases hm : m = k
    · subst hm
      rw [if_pos rfl]
      refine sum_congr rfl fun d _ => ?_
      simp only [filt, dif_pos h, blk_apply, layf, if_true]
    · rw [if_neg hm]
      refine sum_eq_zero fun d _ => ?_
      simp only [filt, dif_pos h, blk_apply, layf]
      by_cases h1 : nb k i.1 d = j.1
      · rw [if_pos h1]; exact if_neg (Ne.symm hm)
      · exact if_neg h1
  · intro i
    rw [bias_eq, bias_eq, shift, shift, dif_pos h, dif_pos h, blk_apply]
    exact if_congr eq_comm rfl rfl

/-- **Bayesian convolutional networks are models**, with any windows, strides and numbers of channels, for the activation functions of the class `Act` and
all losses of the class `Loss`. The entries of the filters and the biases have independent priors `N(m p, v p)`. -/
theorem conv_model (hσ : Act σ κ) (x : S → A 0 × K 0 → ℝ) {ℓ : S → (A (l + 1) × K (l + 1) → ℝ) → ℝ} (hℓ : ∀ s, Loss (ℓ s))
    (m : Filt K D l → ℝ) {v : Filt K D l → ℝ} (v0 : ∀ p, 0 < v p) {c : ℝ} (c1 : 1 ≤ c) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      Model (fun θ => c + ∑ s, ℓ s (conv nb σ θ (x s)) + ∑ p, (θ p - m p) ^ 2 / (2 * v p)) (fld (blk layf) l ε)) ∧
    ∀ s, Sm (fun θ => c + ∑ s, ℓ s (conv nb σ θ (x s)) + ∑ p, (θ p - m p) ^ 2 / (2 * v p)) fun θ => ℓ s (conv nb σ θ (x s)) := by
  have h := model (ι := fun k => A k × K k) (arch_local (K := K) (l := l) nb) (fun p => Nat.lt_succ_iff.1 p.1.2) hσ x hℓ m v0 c1
  simp only [conv_eq] at h
  exact h

end convolution

end RTS.MdlNetShare
