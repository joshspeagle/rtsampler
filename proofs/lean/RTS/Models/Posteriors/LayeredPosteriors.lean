import RTS.Models.Posteriors.PosteriorPotentials

/-!
# Posteriors of layered models

The parameters are divided into blocks, the last block is `l`, and all parameters have independent normal priors. The output for the data
point `s` is a function `η s x` of the parameters. `model` applies the block theorem `MdlNetField.model` under two conditions.
* The derivative of the output along the last block is the output itself. This holds if the output is linear in the last block.
* The derivative of the output along a block `k < l` is a nonnegative multiple of the output, up to a bounded multiple of the product of
  `1 + |P j x|` over the later blocks `j`.
The networks of `MdlNet` and the hierarchical models of `MdlHierHalf` satisfy both.
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlNetData

open MdlDefs MdlNetBase MdlNetBlock MdlNetField MdlNetLoss MdlNetPrior MdlNetPost

variable {J H S : Type*} [Fintype J] [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype S] {l : ℕ} {lay : J → ℕ}
  {ℓ : S → H → ℝ} {η : S → EuclideanSpace ℝ J → H}

/-- **Posteriors of layered models are models.** The loss of every single data point is slow relative to the potential. -/
theorem model (hl : ∀ j, lay j ≤ l) (hℓ : ∀ s, Loss (ℓ s)) (tη : ∀ s, (η s).HasTemperateGrowth)
    (last : ∀ s x, HasDerivAt (fun t : ℝ => η s (x + t • blk lay l x)) (η s x) 0)
    (inner : ∀ k < l, ∃ a D : ℝ, 0 ≤ a ∧ 0 ≤ D ∧ ∀ s x, ∃ d, HasDerivAt (fun t : ℝ => η s (x + t • blk lay k x)) d 0 ∧
      ‖d - a • η s x‖ ≤ D * ∏ j ∈ Ioc k l, (1 + ‖blk lay j x‖))
    (m : J → ℝ) {v : J → ℝ} (v0 : ∀ j, 0 < v j) {c : ℝ} (c1 : 1 ≤ c) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → Model (fun x => c + ∑ s, ℓ s (η s x) + nprior m v x) (fld (blk lay) l ε)) ∧
      ∀ s, Sm (fun x => c + ∑ s, ℓ s (η s x) + nprior m v x) fun x => ℓ s (η s x) := by
  obtain ⟨ρ, C, ρ0, C0, low, desc⟩ := nprior_desc m v0
  have tR := temp_nprior m v
  have R0 := nprior_nonneg (m := m) v0
  have dη : ∀ s, Differentiable ℝ (η s) := fun s => (tη s).1.differentiable (by simp)
  have d0 : ∀ x, 0 ≤ ∑ s, ℓ s (η s x) := fun x => sum_nonneg fun s _ => (hℓ s).nonneg _
  have one : ∀ x, 1 ≤ c + ∑ s, ℓ s (η s x) + nprior m v x := fun x => by linarith [d0 x, R0 x]
  have hV : ∀ x, 0 ≤ c + ∑ s, ℓ s (η s x) + nprior m v x := fun x => zero_le_one.trans (one x)
  have low' : ∀ x, ρ * ‖x‖ ^ 2 ≤ c + ∑ s, ℓ s (η s x) + nprior m v x + C := fun x => (low x).trans (by linarith [d0 x])
  have hi := Sm.lin hV (Sl.of_sq hV ρ0 low') (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ J))
  obtain ⟨terms, sL⟩ := post_sm hℓ (by linarith) R0 (fun s => Sm.temp hV (tη s) hi) (Sm.temp hV tR hi)
  refine ⟨?_, terms⟩
  obtain ⟨K, K0, hK⟩ := descent hℓ dη c
  have h₂ : ∀ k, ∃ D : ℝ, 0 ≤ D ∧ (k < l → ∀ x, -(D * (1 + ∑ s, ‖fderiv ℝ (ℓ s) (η s x)‖) * ∏ j ∈ Ioc k l, (1 + ‖blk lay j x‖)) ≤
      fderiv ℝ (fun x => c + ∑ s, ℓ s (η s x)) x (blk lay k x)) := fun k => by
    by_cases hk : k < l
    · obtain ⟨a, D, a0, D0, h⟩ := inner k hk
      refine ⟨a * K + D, by positivity, fun _ x => ?_⟩
      choose d d1 d2 using fun s => h s x
      refine le_trans ?_ (hK x _ d a _ a0 d1 d2)
      have q1 : 1 ≤ ∏ j ∈ Ioc k l, (1 + ‖blk lay j x‖) := one_le_prod₀ fun j _ => by linarith [norm_nonneg (blk lay j x)]
      have g0 : 0 ≤ ∑ s, ‖fderiv ℝ (ℓ s) (η s x)‖ := sum_nonneg fun _ _ => norm_nonneg _
      generalize ∏ j ∈ Ioc k l, (1 + ‖blk lay j x‖) = Q at q1 ⊢
      generalize ∑ s, ‖fderiv ℝ (ℓ s) (η s x)‖ = A at g0 ⊢
      have e0 : 0 ≤ a * K := by positivity
      have e1 : a * K ≤ a * K * ((1 + A) * Q) := le_mul_of_one_le_right e0 (one_le_mul_of_one_le_of_one_le (by linarith) q1)
      have e2 : 0 ≤ a * A := by positivity
      have e3 : 0 ≤ D * Q := by positivity
      linarith
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose D D0 hD using h₂
  have S0 : 0 ≤ ∑ k ∈ range l, D k := sum_nonneg fun k _ => D0 k
  have p : 0 < 1 + l * (C + K + ∑ k ∈ range l, D k) := by positivity
  refine ⟨1 / (1 + l * (C + K + ∑ k ∈ range l, D k)), by positivity, fun ε ε0 ε1 => ?_⟩
  have ε2 : ε * (1 + l * (C + K + ∑ k ∈ range l, D k)) ≤ 1 := (le_div_iff₀ p).1 ε1
  have ε3 : 0 ≤ ε * (l * (C + K + ∑ k ∈ range l, D k)) := by positivity
  refine MdlNetField.model (blocks hl) (Φ := fun x => c + ∑ s, ℓ s (η s x)) (R := nprior m v)
    (A := fun x => ∑ s, ‖fderiv ℝ (ℓ s) (η s x)‖) (C := C + K + ∑ k ∈ range l, D k) ρ0 (by positivity) sL one
    ((Differentiable.fun_sum fun s _ => ((hℓ s).smooth.differentiable (by simp)).comp (dη s)).const_add c)
    (tR.1.differentiable (by simp)) (fun x => (low' x).trans (by linarith)) (fun x => sum_nonneg fun _ _ => norm_nonneg _)
    (fun x => ?_) (fun k hk x => ?_) (fun k _ x => (nprior_blk desc k x).trans (by linarith)) ε0 (by linarith) (by linarith)
  · have h1 := hK x (blk lay l x) (fun s => η s x) 1 0 zero_le_one (fun s => last s x) fun s => by simp
    linarith
  · refine le_trans (neg_le_neg ?_) (hD k hk x)
    have h1 := single_le_sum (f := D) (fun k _ => D0 k) (mem_range.2 hk)
    have g0 : 0 ≤ ∑ s, ‖fderiv ℝ (ℓ s) (η s x)‖ := sum_nonneg fun _ _ => norm_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      (prod_nonneg fun j _ => by positivity)

end RTS.MdlNetData
