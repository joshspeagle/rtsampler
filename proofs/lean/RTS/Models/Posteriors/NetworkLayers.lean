import RTS.Models.Posteriors.ActivationFunctions

/-!
# Feed-forward networks: the derivative along one layer of weights

`Arch` describes a feed-forward network on an abstract parameter space. The weights and biases of layer `k` are linear functions of the
block `P k θ` of the parameters. Fully connected layers, convolutions and layers with shared weights are of this form.
* `layer_err`: the derivative of a later layer in the direction `P m θ` is `κ^(k-m)` times this layer up to an error that is bounded by the
  product of `1 + |P j θ|` over the layers `j` in between. The reason is `u σ'(u) = κ σ(u) + O(1)`.
* `out_last`, `out_err`: the same for the output.
* `out_temp`: the output is a smooth function of the parameters whose derivatives are bounded by polynomials.
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlNetLayer

open MdlNetAct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A feed-forward network. The weight `wt k i j` from the unit `j` of layer `k` to the unit `i` of layer `k + 1` and the bias `bias k i`
of this unit are linear functions of the parameters. -/
structure Arch (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ι : ℕ → Type*) where
  wt : (k : ℕ) → ι (k + 1) → ι k → E →L[ℝ] ℝ
  bias : (k : ℕ) → ι (k + 1) → E →L[ℝ] ℝ

variable {ι : ℕ → Type*} [∀ k, Fintype (ι k)]

/-- The input of the units of layer `k + 1` if `z` is the output of layer `k`. -/
def Arch.pre (N : Arch E ι) (θ : E) (k : ℕ) (z : ι k → ℝ) (i : ι (k + 1)) : ℝ := ∑ j, N.wt k i j θ * z j + N.bias k i θ

/-- The output of layer `k`. The layer `0` is the input `x` of the network. -/
def Arch.layer (N : Arch E ι) (σ : ℝ → ℝ) (θ : E) (x : ι 0 → ℝ) : (k : ℕ) → ι k → ℝ
  | 0 => x
  | k + 1 => fun i => σ (N.pre θ k (N.layer σ θ x k) i)

/-- **The output of a network with `l` hidden layers.** The last layer has no activation function. -/
def Arch.out (N : Arch E ι) (σ : ℝ → ℝ) (l : ℕ) (θ : E) (x : ι 0 → ℝ) : ι (l + 1) → ℝ := N.pre θ l (N.layer σ θ x l)

/-- The weights and biases of layer `k` depend on the block `P k θ` alone. -/
def Arch.Local (N : Arch E ι) (P : ℕ → E →L[ℝ] E) (l : ℕ) : Prop :=
  ∀ k ≤ l, ∀ m ≤ l, ∀ θ, (∀ i j, N.wt k i j (P m θ) = if m = k then N.wt k i j θ else 0) ∧
    ∀ i, N.bias k i (P m θ) = if m = k then N.bias k i θ else 0

variable {N : Arch E ι} {P : ℕ → E →L[ℝ] E} {l : ℕ} {σ : ℝ → ℝ} {κ : ℝ}

theorem pre_block (hN : N.Local P l) {k m : ℕ} (hk : k ≤ l) (hm : m ≤ l) (θ : E) (z : ι k → ℝ) (i : ι (k + 1)) :
    N.pre (P m θ) k z i = if m = k then N.pre θ k z i else 0 := by
  obtain ⟨h1, h2⟩ := hN k hk m hm θ
  unfold Arch.pre
  by_cases h : m = k
  · simp only [h1, h2, if_pos h]
  · simp [h1, h2, if_neg h]

/-- The weights and biases of layer `k` are bounded by the size of the block. -/
theorem wt_le (hN : N.Local P l) {k : ℕ} (hk : k ≤ l) : ∃ W : ℝ, 0 ≤ W ∧ ∀ θ, (∀ i j, |N.wt k i j θ| ≤ W * ‖P k θ‖) ∧
    ∀ i, |N.bias k i θ| ≤ W * ‖P k θ‖ := by
  have n1 : 0 ≤ ∑ i, ∑ j, ‖N.wt k i j‖ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  have n2 : 0 ≤ ∑ i, ‖N.bias k i‖ := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨∑ i, ∑ j, ‖N.wt k i j‖ + ∑ i, ‖N.bias k i‖, add_nonneg n1 n2, fun θ => ?_⟩
  obtain ⟨h1, h2⟩ := hN k hk k hk θ
  constructor
  · intro i j
    have h3 := h1 i j
    rw [if_pos rfl] at h3
    rw [← h3]
    refine ((N.wt k i j).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h4 := single_le_sum (f := fun j => ‖N.wt k i j‖) (fun _ _ => norm_nonneg _) (mem_univ j)
    have h5 := single_le_sum (f := fun i => ∑ j, ‖N.wt k i j‖) (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i)
    exact (h4.trans h5).trans (le_add_of_nonneg_right n2)
  · intro i
    have h3 := h2 i
    rw [if_pos rfl] at h3
    rw [← h3]
    refine ((N.bias k i).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h4 := single_le_sum (f := fun i => ‖N.bias k i‖) (fun _ _ => norm_nonneg _) (mem_univ i)
    exact h4.trans (le_add_of_nonneg_left n1)

/-- One layer along a line in the parameter space. -/
theorem pre_deriv {k : ℕ} {Z : ℝ → ι k → ℝ} {d : ι k → ℝ} (hZ : ∀ j, HasDerivAt (fun t => Z t j) (d j) 0) (θ v : E)
    (i : ι (k + 1)) : HasDerivAt (fun t : ℝ => N.pre (θ + t • v) k (Z t) i)
      (N.pre v k (Z 0) i + ∑ j, N.wt k i j θ * d j) 0 := by
  have lin : ∀ T : E →L[ℝ] ℝ, HasDerivAt (fun t : ℝ => T (θ + t • v)) (T v) 0 := fun T => by
    simpa using! ((hasDerivAt_id (0 : ℝ)).mul_const (T v)).const_add (T θ)
  have h1 := (HasDerivAt.fun_sum fun j (_ : j ∈ (univ : Finset (ι k))) => (lin (N.wt k i j)).mul (hZ j)).add (lin (N.bias k i))
  refine h1.congr_deriv ?_
  simp only [zero_smul, add_zero, sum_add_distrib, Arch.pre]
  ring

/-- The layers up to the block do not depend on it. -/
theorem layer_zero (hN : N.Local P l) {m : ℕ} (hm : m ≤ l) (dσ : Differentiable ℝ σ) (θ : E) (x : ι 0 → ℝ) (k : ℕ) (hk : k ≤ m) :
    ∀ i, HasDerivAt (fun t : ℝ => N.layer σ (θ + t • P m θ) x k i) 0 0 := by
  induction k with
  | zero => exact fun i => hasDerivAt_const _ _
  | succ k ih =>
    intro i
    have h1 := pre_deriv (N := N) (ih (by omega)) θ (P m θ) i
    rw [pre_block hN (by omega) hm, if_neg (by omega)] at h1
    have h2 := HasDerivAt.comp (h₂ := σ) 0 (dσ _).hasDerivAt h1
    simpa using! h2

/-- **The derivative of a later layer along the block `m`.** -/
theorem layer_err (hN : N.Local P l) (hσ : Act σ κ) {m : ℕ} {k : ℕ} (hk : m + 1 ≤ k) : k ≤ l → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (θ : E) (x : ι 0 → ℝ), ∃ d : ι k → ℝ, (∀ i, HasDerivAt (fun t : ℝ => N.layer σ (θ + t • P m θ) x k i) (d i) 0) ∧
      ∀ i, |d i - κ ^ (k - m) * N.layer σ θ x k i| ≤ C * ∏ j ∈ Ico (m + 1) k, (1 + ‖P j θ‖) := by
  have dσ : Differentiable ℝ σ := hσ.temperate.1.differentiable (by simp)
  obtain ⟨C₂, h₂⟩ := hσ.homog
  obtain ⟨C₁, h₁⟩ := hσ.slope
  have C10 : 0 ≤ C₁ := (abs_nonneg _).trans (h₁ 0)
  have C20 : 0 ≤ C₂ := (abs_nonneg _).trans (h₂ 0)
  have κ0 := hσ.nonneg
  induction k, hk using Nat.le_induction with
  | base =>
    intro hl
    refine ⟨C₂, C20, fun θ x => ⟨fun i => deriv σ (N.pre θ m (N.layer σ θ x m) i) * N.pre θ m (N.layer σ θ x m) i,
      fun i => ?_, fun i => ?_⟩⟩
    · have h3 := pre_deriv (N := N) (layer_zero hN (by omega : m ≤ l) dσ θ x m le_rfl) θ (P m θ) i
      rw [pre_block hN (by omega) (by omega), if_pos rfl] at h3
      have h4 := HasDerivAt.comp (h₂ := σ) 0 (dσ _).hasDerivAt h3
      simpa using! h4
    · rw [Ico_self, prod_empty, mul_one, show m + 1 - m = 1 by omega, pow_one]
      change |deriv σ (N.pre θ m (N.layer σ θ x m) i) * N.pre θ m (N.layer σ θ x m) i -
        κ * σ (N.pre θ m (N.layer σ θ x m) i)| ≤ C₂
      rw [mul_comm (deriv σ _)]
      exact h₂ _
  | succ k hk ih =>
    intro hl
    obtain ⟨C, C0, hC⟩ := ih (by omega)
    obtain ⟨W, W0, hW⟩ := wt_le hN (show k ≤ l by omega)
    refine ⟨C₁ * (Fintype.card (ι k) * W * C) + κ ^ (k - m) * C₂ + κ ^ (k - m) * (C₁ * W), by positivity, fun θ x => ?_⟩
    obtain ⟨d, d1, d2⟩ := hC θ x
    obtain ⟨w1, w2⟩ := hW θ
    set z := N.layer σ θ x k with hz
    set Q := ∏ j ∈ Ico (m + 1) k, (1 + ‖P j θ‖) with hQ
    have Q1 : 1 ≤ Q := one_le_prod₀ fun j _ => by linarith [norm_nonneg (P j θ)]
    refine ⟨fun i => deriv σ (N.pre θ k z i) * ∑ j, N.wt k i j θ * d j, fun i => ?_, fun i => ?_⟩
    · have h3 := pre_deriv (N := N) d1 θ (P m θ) i
      rw [pre_block hN (by omega) (by omega), if_neg (by omega), zero_add] at h3
      have h4 := HasDerivAt.comp (h₂ := σ) 0 (dσ _).hasDerivAt h3
      simpa using! h4
    · set u := N.pre θ k z i with hu
      have e1 : N.layer σ θ x (k + 1) i = σ u := rfl
      have e2 : ∑ j, N.wt k i j θ * d j - κ ^ (k - m) * (u - N.bias k i θ) = ∑ j, N.wt k i j θ * (d j - κ ^ (k - m) * z j) := by
        rw [hu, Arch.pre, add_sub_cancel_right, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      have b1 : |∑ j, N.wt k i j θ * (d j - κ ^ (k - m) * z j)| ≤ Fintype.card (ι k) * W * C * (‖P k θ‖ * Q) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have h3 : ∀ j ∈ (univ : Finset (ι k)), |N.wt k i j θ * (d j - κ ^ (k - m) * z j)| ≤ W * ‖P k θ‖ * (C * Q) := fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (w1 i j) (d2 j) (abs_nonneg _) (by positivity)
        refine (sum_le_sum h3).trans (le_of_eq ?_)
        rw [sum_const, card_univ, nsmul_eq_mul]; ring
      have e3 : deriv σ u * ∑ j, N.wt k i j θ * d j - κ ^ (k + 1 - m) * N.layer σ θ x (k + 1) i =
          deriv σ u * (∑ j, N.wt k i j θ * (d j - κ ^ (k - m) * z j)) + κ ^ (k - m) * (u * deriv σ u - κ * σ u) -
            κ ^ (k - m) * (deriv σ u * N.bias k i θ) := by
        rw [← e2, e1, show k + 1 - m = k - m + 1 by omega, pow_succ]; ring
      rw [e3, prod_Ico_succ_top hk, ← hQ]
      have a1 : |deriv σ u * ∑ j, N.wt k i j θ * (d j - κ ^ (k - m) * z j)| ≤
          C₁ * (Fintype.card (ι k) * W * C) * (‖P k θ‖ * Q) := by
        rw [abs_mul, mul_assoc C₁]
        exact mul_le_mul (h₁ u) b1 (abs_nonneg _) C10
      have a2 : |κ ^ (k - m) * (u * deriv σ u - κ * σ u)| ≤ κ ^ (k - m) * C₂ := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg κ0 _)]
        exact mul_le_mul_of_nonneg_left (h₂ u) (pow_nonneg κ0 _)
      have a3 : |κ ^ (k - m) * (deriv σ u * N.bias k i θ)| ≤ κ ^ (k - m) * (C₁ * W) * ‖P k θ‖ := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg κ0 _), abs_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg κ0 _)
        rw [mul_assoc]
        exact mul_le_mul (h₁ u) (w2 i) (abs_nonneg _) C10
      have p0 := norm_nonneg (P k θ)
      have q1 : ‖P k θ‖ * Q ≤ Q * (1 + ‖P k θ‖) := by nlinarith
      have q2 : 1 ≤ Q * (1 + ‖P k θ‖) := one_le_mul_of_one_le_of_one_le Q1 (by linarith)
      have q3 : ‖P k θ‖ ≤ Q * (1 + ‖P k θ‖) := by nlinarith
      have r1 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ C₁ * (Fintype.card (ι k) * W * C) by positivity)
      have r2 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ κ ^ (k - m) * C₂ by positivity)
      have r3 := mul_le_mul_of_nonneg_left q3 (show 0 ≤ κ ^ (k - m) * (C₁ * W) by positivity)
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      linarith

/-- **The derivative of the output along the last layer** is the output. -/
theorem out_last (hN : N.Local P l) (dσ : Differentiable ℝ σ) (θ : E) (x : ι 0 → ℝ) :
    HasDerivAt (fun t : ℝ => N.out σ l (θ + t • P l θ) x) (N.out σ l θ x) 0 := by
  refine hasDerivAt_pi.2 fun i => ?_
  have h1 := pre_deriv (N := N) (layer_zero hN le_rfl dσ θ x l le_rfl) θ (P l θ) i
  rw [pre_block hN le_rfl le_rfl, if_pos rfl] at h1
  simpa using! h1

/-- **The derivative of the output along a hidden layer** is a nonnegative multiple of the output up to a bounded multiple of the
product of `1 + |P j θ|` over the later layers. -/
theorem out_err (hN : N.Local P l) (hσ : Act σ κ) {m : ℕ} (hm : m < l) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ : E) (x : ι 0 → ℝ),
    ∃ d : ι (l + 1) → ℝ, HasDerivAt (fun t : ℝ => N.out σ l (θ + t • P m θ) x) d 0 ∧
      ‖d - κ ^ (l - m) • N.out σ l θ x‖ ≤ C * ∏ j ∈ Ioc m l, (1 + ‖P j θ‖) := by
  have κ0 := hσ.nonneg
  obtain ⟨C, C0, hC⟩ := layer_err hN hσ (show m + 1 ≤ l from hm) le_rfl
  obtain ⟨W, W0, hW⟩ := wt_le hN (le_refl l)
  refine ⟨Fintype.card (ι l) * W * C + κ ^ (l - m) * W, by positivity, fun θ x => ?_⟩
  obtain ⟨d, d1, d2⟩ := hC θ x
  obtain ⟨w1, w2⟩ := hW θ
  set z := N.layer σ θ x l with hz
  set Q := ∏ j ∈ Ico (m + 1) l, (1 + ‖P j θ‖) with hQ
  have Q1 : 1 ≤ Q := one_le_prod₀ fun j _ => by linarith [norm_nonneg (P j θ)]
  have eI : Ioc m l = Ico (m + 1) (l + 1) := by ext j; simp only [mem_Ioc, mem_Ico]; omega
  refine ⟨fun i => ∑ j, N.wt l i j θ * d j, hasDerivAt_pi.2 fun i => ?_, ?_⟩
  · have h3 := pre_deriv (N := N) d1 θ (P m θ) i
    rw [pre_block hN le_rfl hm.le, if_neg hm.ne, zero_add] at h3
    exact h3
  · rw [eI, prod_Ico_succ_top (show m + 1 ≤ l from hm), ← hQ]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have e2 : ∑ j, N.wt l i j θ * d j - κ ^ (l - m) * N.pre θ l z i =
        ∑ j, N.wt l i j θ * (d j - κ ^ (l - m) * z j) - κ ^ (l - m) * N.bias l i θ := by
      have h4 : ∑ j, N.wt l i j θ * (d j - κ ^ (l - m) * z j) =
          ∑ j, N.wt l i j θ * d j - κ ^ (l - m) * ∑ j, N.wt l i j θ * z j := by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
      rw [h4, Arch.pre]; ring
    have b1 : |∑ j, N.wt l i j θ * (d j - κ ^ (l - m) * z j)| ≤ Fintype.card (ι l) * W * C * (‖P l θ‖ * Q) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h3 : ∀ j ∈ (univ : Finset (ι l)), |N.wt l i j θ * (d j - κ ^ (l - m) * z j)| ≤ W * ‖P l θ‖ * (C * Q) := fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (w1 i j) (d2 j) (abs_nonneg _) (by positivity)
      refine (sum_le_sum h3).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]; ring
    have b2 : |κ ^ (l - m) * N.bias l i θ| ≤ κ ^ (l - m) * W * ‖P l θ‖ := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg κ0 _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (w2 i) (pow_nonneg κ0 _)
    change |∑ j, N.wt l i j θ * d j - κ ^ (l - m) * N.pre θ l z i| ≤ _
    rw [e2]
    have p0 := norm_nonneg (P l θ)
    have q1 : ‖P l θ‖ * Q ≤ Q * (1 + ‖P l θ‖) := by nlinarith
    have q3 : ‖P l θ‖ ≤ Q * (1 + ‖P l θ‖) := by nlinarith
    have r1 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ Fintype.card (ι l) * W * C by positivity)
    have r3 := mul_le_mul_of_nonneg_left q3 (show 0 ≤ κ ^ (l - m) * W by positivity)
    exact (abs_sub _ _).trans (by linarith)

section growth

/-- A map into a finite product has temperate growth if its components do. -/
theorem temp_pi {F I : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I] {f : F → I → ℝ}
    (h : ∀ i, (fun x => f x i).HasTemperateGrowth) : f.HasTemperateGrowth := by
  classical
  have h1 := Function.HasTemperateGrowth.sum (s := univ) fun i (_ : i ∈ (univ : Finset I)) =>
    (ContinuousLinearMap.single ℝ (fun _ : I => ℝ) i).hasTemperateGrowth.comp (h i)
  refine (congrArg Function.HasTemperateGrowth ?_).mp h1
  funext x j
  simp [Finset.sum_apply, Pi.single_apply]

theorem pre_temp {k : ℕ} {z : E → ι k → ℝ} (hz : ∀ j, (fun θ => z θ j).HasTemperateGrowth) (i : ι (k + 1)) :
    (fun θ => N.pre θ k (z θ) i).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.sum fun j _ => (N.wt k i j).hasTemperateGrowth.fun_mul (hz j)).fun_add (N.bias k i).hasTemperateGrowth

theorem layer_temp (hσ : σ.HasTemperateGrowth) (x : ι 0 → ℝ) (k : ℕ) : ∀ i, (fun θ => N.layer σ θ x k i).HasTemperateGrowth := by
  induction k with
  | zero => exact fun i => .const _
  | succ k ih => exact fun i => hσ.comp (pre_temp ih i)

/-- **The output is smooth**, and its derivatives with respect to the parameters are bounded by polynomials. -/
theorem out_temp (hσ : σ.HasTemperateGrowth) (x : ι 0 → ℝ) : (fun θ => N.out σ l θ x).HasTemperateGrowth :=
  temp_pi fun i => pre_temp (layer_temp hσ x l) i

end growth

end RTS.MdlNetLayer
