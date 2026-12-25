import RTS.Models.Posteriors.NeuralNetworks
import RTS.Models.Posteriors.UnknownNoiseModels

/-!
# Regression with unknown noise levels: linear models and networks (paper: `prop:models`)

The observation `y s` is normal with the mean `η s x` and the variance `u s + exp (2 λ (h s))`. The number `u s ≥ 0` is known, and `exp (λ g)` is
the unknown standard deviation of the noise in the group `g` of observations. `MdlNetSigma.model` reduces the claim to the conditions `Desc` on
the means and the prior of `x`, which this module verifies.
* `linear`: linear regression.
* `layered`: the conditions `Desc` for the layered models of `MdlNetData`.
* `network`: fully connected networks of any depth. `tanh_regression` is the example with one unknown noise level.
-/

open Real Finset Filter Topology WithLp
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlNetNoise

open MdlDefs MdlNetBase MdlNetBlock MdlNetAct MdlNetPrior MdlNetLayer MdlNet MdlNetSigmaField MdlNetSigma

variable {J H S : Type*} [Fintype J] [Fintype H] [Fintype S]

theorem inner_mul {x w : EuclideanSpace ℝ J} {a : J → ℝ} (h : ∀ j, w j = a j * x j) : ⟪x, w⟫ = ∑ j, a j * x j ^ 2 := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [h]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem temp_quad {f : EuclideanSpace ℝ J → ℝ} (hf : f.HasTemperateGrowth) : Sm (fun x => 1 + ‖x‖ ^ 2) f :=
  Sm.temp (fun x => by positivity) hf (quad_lin (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ J)))

theorem linear_temp (X : S → J → ℝ) (s : S) : (fun β : EuclideanSpace ℝ J => ∑ a, X s a * β a).HasTemperateGrowth :=
  Function.HasTemperateGrowth.sum fun a _ => (Function.HasTemperateGrowth.const (X s a)).fun_mul (temp_coord a)

/-- Linear regression satisfies the conditions `Desc` with the field `β`. -/
theorem linear_desc (X : S → J → ℝ) (m : J → ℝ) {v : J → ℝ} (v0 : ∀ a, 0 < v a) :
    Desc (fun β : EuclideanSpace ℝ J => β) (nprior m v) (fun s β => ∑ a, X s a * β a) := by
  obtain ⟨ρ, C, ρ0, C0, low, desc⟩ := nprior_desc m v0
  refine ⟨⟨1, fun x y => by rw [one_mul]⟩, fun x => (real_inner_self_eq_norm_sq x).ge, fun K => ⟨1 + |K|, fun x hx => ?_⟩,
    ⟨ρ, C, ρ0, low, fun x => ?_⟩, temp_quad (temp_nprior m v), fun s => temp_quad (linear_temp X s), 1, 0,
    fun s x => ⟨1, le_rfl, le_rfl, ?_⟩⟩
  · rw [real_inner_self_eq_norm_sq] at hx
    nlinarith [le_abs_self K, abs_nonneg K, norm_nonneg x]
  · have h1 : ∀ j, x j = (fun _ => (1 : ℝ)) j * x j := fun j => (one_mul _).symm
    rw [inner_mul h1]
    exact desc x x _ (fun _ => ⟨zero_le_one, le_rfl⟩) h1
  · have h1 := HasDerivAt.fun_sum fun a (_ : a ∈ (univ : Finset J)) => (coord_line x x a).const_mul (X s a)
    rw [fderiv_of_line ((linear_temp X s).1.differentiable (by simp) x) h1, one_mul, sub_self, abs_zero]

/-- **Linear regression with unknown noise levels.** The mean of the observation `y s` is `∑ a, X s a * β a`, and its variance is
`u s + exp (2 λ (h s))` with a known number `u s ≥ 0`. The priors are `β a ~ N(m a, v a)` and `λ g ~ N(t g, w g)`. The potential of the posterior of
`(β, λ)` is a model, if the constant `c` is large enough. -/
theorem linear (X : S → J → ℝ) (h : S → H) (y : S → ℝ) {u : S → ℝ} (u0 : ∀ s, 0 ≤ u s) (m : J → ℝ) {v : J → ℝ} (v0 : ∀ a, 0 < v a)
    (t : H → ℝ) {w : H → ℝ} (w0 : ∀ g, 0 < w g) : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c →
    Model (fun z : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H) =>
      c + ∑ s, loss (u s) (y s) (∑ a, X s a * z.fst a) (z.snd (h s)) +
        (∑ a, (z.fst a - m a) ^ 2 / (2 * v a) + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g))) (nfld fun β => β) ∧
    ∀ s, Sm (fun z : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H) =>
      c + ∑ s, loss (u s) (y s) (∑ a, X s a * z.fst a) (z.snd (h s)) +
        (∑ a, (z.fst a - m a) ^ 2 / (2 * v a) + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g)))
          fun z => loss (u s) (y s) (∑ a, X s a * z.fst a) (z.snd (h s)) :=
  MdlNetSigma.model (linear_desc X m v0) h y u0 t w0

/-- The field of `MdlNetBlock` multiplies every coordinate by a number between `0` and `1`. -/
theorem fld_mul {l : ℕ} {lay : J → ℕ} (hl : ∀ j, lay j ≤ l) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (x : EuclideanSpace ℝ J) :
    ∃ a : J → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) ∧ ∀ j, fld (blk lay) l ε x j = a j * x j := by
  refine ⟨fun j => if lay j = l then 1 else ε * wgt (blk lay) l x (lay j), fun j => ?_, fun j => ?_⟩
  · change 0 ≤ (if lay j = l then 1 else ε * wgt (blk lay) l x (lay j)) ∧ (if lay j = l then 1 else ε * wgt (blk lay) l x (lay j)) ≤ 1
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨mul_nonneg ε0.le (wgt_nonneg _ _), mul_le_one₀ ε1 (wgt_nonneg _ _) (wgt_le_one _ _)⟩
  · have h1 : fld (blk lay) l ε x j = (if lay j = l then x j else 0) +
        ε * ∑ k ∈ range l, wgt (blk lay) l x k * (if lay j = k then x j else 0) := by
      simp [fld, WithLp.ofLp_sum, Finset.sum_apply]
    rw [h1]
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_range]
    have h2 := hl j
    by_cases h3 : lay j = l
    · simp [h3]
    · rw [if_neg h3, if_neg h3, if_pos (by omega)]; ring

/-- **Layered models** in the sense of `MdlNetData` satisfy the conditions `Desc`. Along the field the mean changes at the rate
`1 + ε ∑ k, a k W k` times its value, where `W k` is the weight of the block `k`, up to a constant. -/
theorem layered {l : ℕ} {lay : J → ℕ} (hl : ∀ j, lay j ≤ l) {η : S → EuclideanSpace ℝ J → ℝ} (tη : ∀ s, (η s).HasTemperateGrowth)
    (last : ∀ s x, HasDerivAt (fun t : ℝ => η s (x + t • blk lay l x)) (η s x) 0)
    (inner : ∀ k < l, ∃ a D : ℝ, 0 ≤ a ∧ 0 ≤ D ∧ ∀ s x, ∃ d, HasDerivAt (fun t : ℝ => η s (x + t • blk lay k x)) d 0 ∧
      ‖d - a • η s x‖ ≤ D * ∏ j ∈ Ioc k l, (1 + ‖blk lay j x‖))
    (m : J → ℝ) {v : J → ℝ} (v0 : ∀ j, 0 < v j) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) : Desc (fld (blk lay) l ε) (nprior m v) η := by
  have hP := blocks hl
  obtain ⟨ρ, C, ρ0, C0, low, desc⟩ := nprior_desc m v0
  refine ⟨fld_lip hP, hP.fld_size ε0.le ε1, MdlNetField.grow hP ε0 ε1, ⟨ρ, C, ρ0, low, fun x => ?_⟩, temp_quad (temp_nprior m v),
    fun s => temp_quad (tη s), ?_⟩
  · obtain ⟨a, ha, hw⟩ := fld_mul hl ε0 ε1 x
    rw [inner_mul hw]
    exact desc x _ _ ha hw
  · choose! a D h using inner
    have a0 : ∀ k ∈ range l, 0 ≤ a k := fun k hk => (h k (mem_range.1 hk)).1
    have D0 : ∀ k ∈ range l, 0 ≤ D k := fun k hk => (h k (mem_range.1 hk)).2.1
    refine ⟨1 + ∑ k ∈ range l, a k, ∑ k ∈ range l, D k, fun s x => ⟨1 + ε * ∑ k ∈ range l, wgt (blk lay) l x k * a k, ?_, ?_, ?_⟩⟩
    · exact le_add_of_nonneg_right (mul_nonneg ε0.le (sum_nonneg fun k hk => mul_nonneg (wgt_nonneg _ _) (a0 k hk)))
    · have h1 : ∑ k ∈ range l, wgt (blk lay) l x k * a k ≤ ∑ k ∈ range l, a k :=
        sum_le_sum fun k hk => mul_le_of_le_one_left (a0 k hk) (wgt_le_one _ _)
      have h2 : 0 ≤ ∑ k ∈ range l, wgt (blk lay) l x k * a k := sum_nonneg fun k hk => mul_nonneg (wgt_nonneg _ _) (a0 k hk)
      linarith [mul_le_of_le_one_left h2 ε1]
    · have dη : DifferentiableAt ℝ (η s) x := (tη s).1.differentiable (by simp) x
      have e1 : fderiv ℝ (η s) x (blk lay l x) = η s x := fderiv_of_line dη (last s x)
      have e2 : ∀ k ∈ range l, |wgt (blk lay) l x k * (fderiv ℝ (η s) x (blk lay k x) - a k * η s x)| ≤ D k := fun k hk => by
        obtain ⟨d, d1, d2⟩ := (h k (mem_range.1 hk)).2.2 s x
        rw [norm_eq_abs, smul_eq_mul] at d2
        rw [fderiv_of_line dη d1, abs_mul, abs_of_nonneg (wgt_nonneg _ _)]
        have h1 := mul_le_mul_of_nonneg_left d2 (wgt_nonneg (P := blk lay) (l := l) x k)
        have h2 := mul_le_mul_of_nonneg_left (wgt_prod (P := blk lay) (l := l) x k) (D0 k hk)
        linarith
      have e3 : ∑ k ∈ range l, wgt (blk lay) l x k * (a k * η s x) = (∑ k ∈ range l, wgt (blk lay) l x k * a k) * η s x := by
        rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
      have e4 : fderiv ℝ (η s) x (fld (blk lay) l ε x) - (1 + ε * ∑ k ∈ range l, wgt (blk lay) l x k * a k) * η s x =
          ε * ∑ k ∈ range l, wgt (blk lay) l x k * (fderiv ℝ (η s) x (blk lay k x) - a k * η s x) := by
        rw [fld, map_add, map_smul, map_sum, e1, smul_eq_mul]
        simp only [map_smul, smul_eq_mul, mul_sub, sum_sub_distrib]
        rw [e3]; ring
      rw [e4, abs_mul, abs_of_pos ε0]
      exact (mul_le_of_le_one_left (abs_nonneg _) ε1).trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum e2))

section networks
variable {ι : ℕ → Type*} {l : ℕ} [∀ k, Fintype (ι k)]

/-- Networks satisfy the conditions `Desc` with the field of `MdlNet`. The means are the values of the output units `o s`. -/
theorem network_desc {σ : ℝ → ℝ} {κ : ℝ} (hσ : Act σ κ) (x : S → ι 0 → ℝ) (o : S → ι (l + 1)) (m : Wts ι l → ℝ) {v : Wts ι l → ℝ}
    (v0 : ∀ i, 0 < v i) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) : Desc (field ε) (nprior m v) fun s θ => net σ θ (x s) (o s) := by
  have hD := layered (lay := lay) (η := fun s θ => (full ι l).out σ l θ (x s) (o s)) lay_le
    (fun s => pre_temp (layer_temp hσ.temperate (x s) l) (o s))
    (fun s θ => hasDerivAt_pi.1 (out_last full_local (hσ.temperate.1.differentiable (by simp)) θ (x s)) (o s))
    (fun k hk => by
      obtain ⟨C, C0, h⟩ := out_err (N := full ι l) full_local hσ hk
      refine ⟨κ ^ (l - k), C, pow_nonneg hσ.nonneg _, C0, fun s θ => ?_⟩
      obtain ⟨d, d1, d2⟩ := h θ (x s)
      exact ⟨d (o s), hasDerivAt_pi.1 d1 (o s), (norm_le_pi_norm _ (o s)).trans d2⟩) m v0 ε0 ε1
  simp only [net_eq] at hD
  exact hD

/-- **Regression with a neural network and unknown noise levels.** The network has `l` hidden layers with any numbers of units and the
activation function `σ`. The value `y s` is an observation of the output unit `o s` for the input `x s`. It is normal with the variance
`u s + exp (2 λ (h s))`, where the number `u s ≥ 0` is known. The weights and biases have the priors `N(m i, v i)`, and the logarithms of the noise
levels have the priors `λ g ~ N(t g, w g)`. Then the potential of the posterior of `(θ, λ)` is a model, if the constant `c` is large enough. -/
theorem network {σ : ℝ → ℝ} {κ : ℝ} (hσ : Act σ κ) (x : S → ι 0 → ℝ) (o : S → ι (l + 1)) (h : S → H) (y : S → ℝ) {u : S → ℝ}
    (u0 : ∀ s, 0 ≤ u s) (m : Wts ι l → ℝ) {v : Wts ι l → ℝ} (v0 : ∀ i, 0 < v i) (t : H → ℝ) {w : H → ℝ} (w0 : ∀ g, 0 < w g) {ε : ℝ}
    (ε0 : 0 < ε) (ε1 : ε ≤ 1) : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c →
    Model (fun z : WithLp 2 (EuclideanSpace ℝ (Wts ι l) × EuclideanSpace ℝ H) =>
      c + ∑ s, loss (u s) (y s) (net σ z.fst (x s) (o s)) (z.snd (h s)) +
        (∑ i, (z.fst i - m i) ^ 2 / (2 * v i) + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g))) (nfld (field ε)) ∧
    ∀ s, Sm (fun z : WithLp 2 (EuclideanSpace ℝ (Wts ι l) × EuclideanSpace ℝ H) =>
      c + ∑ s, loss (u s) (y s) (net σ z.fst (x s) (o s)) (z.snd (h s)) +
        (∑ i, (z.fst i - m i) ^ 2 / (2 * v i) + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g)))
          fun z => loss (u s) (y s) (net σ z.fst (x s) (o s)) (z.snd (h s)) :=
  MdlNetSigma.model (network_desc hσ x o m v0 ε0 ε1) h y u0 t w0

/-- **Regression with a `tanh` network and one unknown noise level**: `y s ~ N(net(x s), exp (λ)²)`, weight decay `lam / 2 |θ|²`, and the prior
`λ ~ N(t, w)`. -/
theorem tanh_regression (x : S → ι 0 → ℝ) (o : S → ι (l + 1)) (y : S → ℝ) {lam : ℝ} (l0 : 0 < lam) (t : ℝ) {w : ℝ} (w0 : 0 < w) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → Model (fun z : WithLp 2 (EuclideanSpace ℝ (Wts ι l) × EuclideanSpace ℝ Unit) =>
      c + ∑ s, ((net tanh z.fst (x s) (o s) - y s) ^ 2 / (2 * exp (2 * z.snd ())) + z.snd ()) +
        (lam / 2 * ‖z.fst‖ ^ 2 + (z.snd () - t) ^ 2 / (2 * w))) (nfld (field 1)) := by
  obtain ⟨c₀, h⟩ := network (ι := ι) (l := l) (H := Unit) act_tanh x o (fun _ => ()) y (u := fun _ => 0) (fun _ => le_rfl) (fun _ => 0)
    (v := fun _ => 1 / lam) (fun _ => by positivity) (fun _ => t) (fun _ => w0) one_pos le_rfl
  refine ⟨c₀, fun c hc => ?_⟩
  have h1 := (h c hc).1
  simp only [decay, loss, zero_add, log_exp, univ_unique, sum_singleton] at h1
  have e : ∀ a : ℝ, 2 * a / 2 = a := fun a => by ring
  simpa only [e] using h1

end networks

end RTS.MdlNetNoise
