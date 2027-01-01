import RTS.Models.Posteriors.NeuralNetworks
import RTS.Models.Posteriors.UnknownNoiseModels

/-!
# Regression with unknown noise levels: linear models and networks (paper: `prop:models`)

The observation `y s` is normal with the mean `η s x` and the variance `u s + exp (2 λ (h s))`. The number `u s ≥ 0` is known, and `exp (λ g)` is
the unknown standard deviation of the noise in the group `g` of observations. `MdlNetSigma.model` reduces the claim to the conditions `Desc` on
the means and the prior of `x`, which this module verifies.
* `linear_desc`: linear regression.
* `layered`: the conditions `Desc` for the layered models of `MdlNetData`.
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

end RTS.MdlNetNoise
