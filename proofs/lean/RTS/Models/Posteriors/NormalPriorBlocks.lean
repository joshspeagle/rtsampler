import RTS.Models.Posteriors.TriangularBlockModels

/-!
# Independent normal priors, and blocks of coordinates

The parameter vector is an element of `EuclideanSpace ℝ J` for a finite set `J` of parameters.
* `nprior m v`: the potential of the prior `x j ~ N(m j, v j)`, independent over `j`, up to a constant.
* `blk lay k x`: the vector `x` with all coordinates outside the layer `k` replaced by zero. `lay j` is the layer of the parameter `j`.
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlNetPrior

open MdlDefs MdlNetBase MdlNetBlock

section line
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative in the direction `w` from the derivative along the line. -/
theorem fderiv_of_line {f : E → G} {x w : E} {d : G} (hf : DifferentiableAt ℝ f x)
    (h : HasDerivAt (fun t : ℝ => f (x + t • w)) d 0) : fderiv ℝ f x w = d := by
  have h1 : HasDerivAt (fun t : ℝ => f (x + t • w)) (fderiv ℝ f x w) 0 := hf.hasFDerivAt.hasLineDerivAt w
  exact h1.unique h

end line

variable {J : Type*} [Fintype J]

/-- Every coordinate is bounded by the norm. -/
theorem coord_le (x : EuclideanSpace ℝ J) (j : J) : |x j| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x j

theorem norm_le_sum (x : EuclideanSpace ℝ J) : ‖x‖ ≤ ∑ j, |x j| := by
  refine le_of_sq_le_sq ?_ (sum_nonneg fun _ _ => abs_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, sq (∑ j, |x j|), sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ j)) (abs_nonneg _)

/-- The coordinate `j` along a line. -/
theorem coord_line (x w : EuclideanSpace ℝ J) (j : J) : HasDerivAt (fun t : ℝ => (x + t • w) j) (w j) 0 := by
  simpa using! ((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (x j)

/-- **The potential of independent normal priors** `x j ~ N(m j, v j)`, up to a constant. -/
noncomputable def nprior (m v : J → ℝ) (x : EuclideanSpace ℝ J) : ℝ := ∑ j, (x j - m j) ^ 2 / (2 * v j)

theorem temp_coord (j : J) : (fun x : EuclideanSpace ℝ J => x j).HasTemperateGrowth :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ).hasTemperateGrowth

theorem temp_nprior (m v : J → ℝ) : (nprior m v).HasTemperateGrowth := by
  have e : nprior m v = fun x : EuclideanSpace ℝ J => ∑ j, (x j - m j) ^ 2 * (2 * v j)⁻¹ :=
    funext fun x => sum_congr rfl fun j _ => div_eq_mul_inv _ _
  rw [e]
  refine Function.HasTemperateGrowth.sum fun j _ => ?_
  have := temp_coord j
  fun_prop

theorem nprior_nonneg {m v : J → ℝ} (v0 : ∀ j, 0 < v j) (x : EuclideanSpace ℝ J) : 0 ≤ nprior m v x :=
  sum_nonneg fun j _ => by have := v0 j; positivity

theorem fderiv_nprior (m v : J → ℝ) (x w : EuclideanSpace ℝ J) : fderiv ℝ (nprior m v) x w = ∑ j, (x j - m j) * w j / v j := by
  refine fderiv_of_line ((temp_nprior m v).1.differentiable (by simp) x) ?_
  have h1 : ∀ j ∈ (univ : Finset J), HasDerivAt (fun t : ℝ => (x j + t * w j - m j) ^ 2 / (2 * v j)) ((x j - m j) * w j / v j) 0 :=
    fun j _ => by
      have h2 : HasDerivAt (fun t : ℝ => x j + t * w j - m j) (w j) 0 := by
        simpa using! (((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (x j)).sub_const (m j)
      refine ((h2.pow 2).div_const (2 * v j)).congr_deriv ?_
      simp only [zero_mul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]
  refine (HasDerivAt.fun_sum h1).congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp [nprior]

/-- **The prior increases** along every vector whose coordinates are `a j x j` with `0 ≤ a j ≤ 1`, and it grows quadratically. -/
theorem nprior_desc (m : J → ℝ) {v : J → ℝ} (v0 : ∀ j, 0 < v j) : ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
    (∀ x, ρ * ‖x‖ ^ 2 ≤ nprior m v x + C) ∧ ∀ (x w : EuclideanSpace ℝ J) (a : J → ℝ), (∀ j, 0 ≤ a j ∧ a j ≤ 1) →
      (∀ j, w j = a j * x j) → ρ * ∑ j, a j * x j ^ 2 ≤ fderiv ℝ (nprior m v) x w + C := by
  have V0 : 0 ≤ ∑ j, v j := sum_nonneg fun j _ => (v0 j).le
  have vV : ∀ j, v j ≤ ∑ j, v j := fun j => single_le_sum (fun j _ => (v0 j).le) (mem_univ j)
  have key : ∀ j, 1 / (4 * (∑ j, v j + 1)) ≤ 1 / (4 * v j) := fun j =>
    one_div_le_one_div_of_le (by have := v0 j; positivity) (by linarith [vV j])
  have c0 : ∀ j, 0 ≤ m j ^ 2 / (2 * v j) := fun j => by have := v0 j; positivity
  refine ⟨1 / (4 * (∑ j, v j + 1)), ∑ j, m j ^ 2 / (2 * v j), by positivity, sum_nonneg fun j _ => c0 j, fun x => ?_,
    fun x w a ha hw => ?_⟩
  · rw [EuclideanSpace.real_norm_sq_eq, mul_sum, nprior, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have h1 := v0 j
    refine (mul_le_mul_of_nonneg_right (key j) (sq_nonneg _)).trans ?_
    rw [← add_div, one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg h1.le (sq_nonneg (x j - 2 * m j))]
  · rw [fderiv_nprior, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have h1 := v0 j
    obtain ⟨a0, a1⟩ := ha j
    have h2 : 1 / (4 * (∑ j, v j + 1)) * x j ^ 2 ≤ (x j - m j) * x j / v j + m j ^ 2 / (2 * v j) := by
      refine (mul_le_mul_of_nonneg_right (key j) (sq_nonneg _)).trans ?_
      rw [div_add_div _ _ h1.ne' (by positivity), one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg h1.le h1.le) (sq_nonneg (x j - m j)), mul_nonneg (mul_nonneg h1.le h1.le) (sq_nonneg (x j)),
        mul_nonneg (mul_nonneg h1.le h1.le) (sq_nonneg (x j - 2 * m j))]
    rw [hw]
    calc _ = a j * (1 / (4 * (∑ j, v j + 1)) * x j ^ 2) := by ring
      _ ≤ a j * ((x j - m j) * x j / v j + m j ^ 2 / (2 * v j)) := mul_le_mul_of_nonneg_left h2 a0
      _ = (x j - m j) * (a j * x j) / v j + a j * (m j ^ 2 / (2 * v j)) := by ring
      _ ≤ _ := by linarith [mul_le_of_le_one_left (c0 j) a1]

/-- The exponentials of the coordinates are slow relative to every potential that grows at least quadratically. -/
theorem exp_sm {L : EuclideanSpace ℝ J → ℝ} (hL : ∀ x, 0 ≤ L x) {ρ C : ℝ} (ρ0 : 0 < ρ) (low : ∀ x, ρ * ‖x‖ ^ 2 ≤ L x + C) (k : ℝ)
    (j : J) : Sm L fun x => exp (k * x j) := by
  have h1 : Sm L fun x : EuclideanSpace ℝ J => x j :=
    Sm.lin hL (Sl.of_sq hL ρ0 low) (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ)
  refine Sm.exp hL ((Sm.const hL k).mul hL h1) (Sl.exp_of_sq (C := C) ρ0 (fun x => le_trans ?_ (low x)) k)
  exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (coord_le x j)).1 (abs_le.1 (coord_le x j)).2) ρ0.le

section blocks

/-- The coordinates in the layer `k`, and zero elsewhere. -/
noncomputable def blk (lay : J → ℕ) (k : ℕ) : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun j => if lay j = k then x j else 0
      map_add' := fun x y => by ext j; by_cases h : lay j = k <;> simp [h]
      map_smul' := fun c x => by ext j; by_cases h : lay j = k <;> simp [h] }

@[simp] theorem blk_apply (lay : J → ℕ) (k : ℕ) (x : EuclideanSpace ℝ J) (j : J) :
    blk lay k x j = if lay j = k then x j else 0 := rfl

theorem blocks {lay : J → ℕ} {l : ℕ} (h : ∀ j, lay j ≤ l) : Blocks (blk lay) l where
  sum x := by
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [blk_apply]
    rw [sum_ite_eq, if_pos (mem_range.2 (by have := h j; omega))]
  orth j k hjk x y := by
    rw [PiLp.inner_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [blk_apply, blk_apply]
    by_cases h1 : lay i = j
    · rw [if_neg (show lay i ≠ k from fun h2 => hjk (h1.symm.trans h2)), inner_zero_right]
    · rw [if_neg h1, inner_zero_left]

/-- The prior increases along every block. -/
theorem nprior_blk {lay : J → ℕ} {m v : J → ℝ} {ρ C : ℝ}
    (h : ∀ (x w : EuclideanSpace ℝ J) (a : J → ℝ), (∀ j, 0 ≤ a j ∧ a j ≤ 1) → (∀ j, w j = a j * x j) →
      ρ * ∑ j, a j * x j ^ 2 ≤ fderiv ℝ (nprior m v) x w + C) (k : ℕ) (x : EuclideanSpace ℝ J) :
    ρ * ‖blk lay k x‖ ^ 2 ≤ fderiv ℝ (nprior m v) x (blk lay k x) + C := by
  have h1 := h x (blk lay k x) (fun j => if lay j = k then 1 else 0) (fun j => by split_ifs <;> norm_num) fun j => by
    rw [blk_apply]; split_ifs <;> simp
  refine le_trans (le_of_eq ?_) h1
  rw [EuclideanSpace.real_norm_sq_eq]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [blk_apply]; split_ifs <;> simp

end blocks

end RTS.MdlNetPrior
