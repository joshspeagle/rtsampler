import RTS.Models.Posteriors.LossFunctions
import RTS.Models.Posteriors.NormalPriorBlocks

/-!
# More loss functions: classification with several classes, and robust regression

* `softmax`: the negative logarithm of the probability of the class `y` if the probabilities of the classes are proportional to
  `exp (f j)`.
* `student`: the Student likelihood. This loss is not convex.
* `Loss.unit`: a loss of one output unit is a loss of the vector of all outputs.
-/

open Real Finset Filter Topology
open scoped ContDiff

namespace RTS.MdlNetMore

open MdlNetBase MdlNetAct MdlNetLoss MdlNetPrior

variable {ι : Type*} [Fintype ι]

/-- A loss of one output unit. -/
theorem unit {ℓ : ℝ → ℝ} (h : Loss ℓ) (o : ι) : Loss fun f : ι → ℝ => ℓ (f o) :=
  h.lin (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) o)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by simpa using norm_le_pi_norm f o)

theorem temp_proj (j : ι) : (fun f : ι → ℝ => f j).HasTemperateGrowth :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).hasTemperateGrowth

/-- The logarithm of a sum of exponentials has temperate growth. -/
theorem temp_lse {s : Finset ι} (hs : s.Nonempty) : (fun f : ι → ℝ => log (∑ j ∈ s, exp (f j))).HasTemperateGrowth := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using temp_proj a
  | cons a s ha hs ih =>
    have e : (fun f : ι → ℝ => log (∑ j ∈ s.cons a ha, exp (f j))) =
        fun f => f a + softplus (log (∑ j ∈ s, exp (f j)) - f a) := by
      funext f
      have p : 0 < ∑ j ∈ s, exp (f j) := sum_pos (fun _ _ => exp_pos _) hs
      rw [sum_cons, softplus, exp_sub, exp_log p]
      have h1 : exp (f a) + ∑ j ∈ s, exp (f j) = exp (f a) * (1 + (∑ j ∈ s, exp (f j)) / exp (f a)) := by
        have := (exp_pos (f a)).ne'
        field_simp
      rw [h1, log_mul (exp_pos _).ne' (by positivity), log_exp]
    rw [e]
    exact (temp_proj a).fun_add (temp_softplus.comp (ih.fun_sub (temp_proj a)))

theorem mul_exp_ge (a : ℝ) : -1 ≤ exp a * a := by
  have h1 := add_one_le_exp (-a)
  have h2 : exp a * exp (-a) = 1 := by rw [← exp_add]; simp
  nlinarith [exp_pos a]

/-- **The softmax likelihood** of the class `y`. -/
theorem softmax (y : ι) : Loss fun f : ι → ℝ => log (∑ j, exp (f j)) - f y := by
  have ne : (univ : Finset ι).Nonempty := ⟨y, mem_univ y⟩
  have p : ∀ f : ι → ℝ, 0 < ∑ j, exp (f j) := fun f => sum_pos (fun _ _ => exp_pos _) ne
  have h0 : ∀ f : ι → ℝ, 0 ≤ log (∑ j, exp (f j)) - f y := fun f => by
    have h1 := log_le_log (exp_pos (f y)) (single_le_sum (f := fun j => exp (f j)) (fun _ _ => (exp_pos _).le) (mem_univ y))
    rw [log_exp] at h1
    linarith
  have hT : (fun f : ι → ℝ => log (∑ j, exp (f j)) - f y).HasTemperateGrowth := (temp_lse ne).fun_sub (temp_proj y)
  have fd : ∀ f w : ι → ℝ, fderiv ℝ (fun f : ι → ℝ => log (∑ j, exp (f j)) - f y) f w =
      (∑ j, exp (f j) * w j) / (∑ j, exp (f j)) - w y := fun f w => by
    refine fderiv_of_line (hT.1.differentiable (by simp) f) ?_
    have h1 : ∀ j, HasDerivAt (fun t : ℝ => (f + t • w) j) (w j) 0 := fun j => by
      simpa using! ((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (f j)
    have h2 : HasDerivAt (fun t : ℝ => ∑ j, exp ((f + t • w) j)) (∑ j, exp (f j) * w j) 0 :=
      HasDerivAt.fun_sum fun j _ => by simpa using (h1 j).exp
    have h3 := (h2.log (by simpa using (p f).ne')).sub (h1 y)
    simpa using! h3
  refine ⟨hT.1, h0, ⟨2 + Fintype.card ι, fun f => ?_⟩, Gw.of_temp h0 hT⟩
  have a1 : ‖fderiv ℝ (fun f : ι → ℝ => log (∑ j, exp (f j)) - f y) f‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun w => ?_
    rw [fd, norm_eq_abs]
    have b1 : |(∑ j, exp (f j) * w j) / (∑ j, exp (f j))| ≤ ‖w‖ := by
      rw [abs_div, abs_of_pos (p f), div_le_iff₀ (p f), mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_exp, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm w j) (exp_pos _).le
    have b2 : |w y| ≤ ‖w‖ := norm_le_pi_norm w y
    exact (abs_sub _ _).trans (by linarith)
  have a2 : -(Fintype.card ι : ℝ) ≤ fderiv ℝ (fun f : ι → ℝ => log (∑ j, exp (f j)) - f y) f f := by
    have b1 : exp (f y) ≤ ∑ j, exp (f j) := single_le_sum (f := fun j => exp (f j)) (fun _ _ => (exp_pos _).le) (mem_univ y)
    have b2 : (∑ j, exp (f j) * f j) / (∑ j, exp (f j)) - f y = (∑ j, exp (f j) * (f j - f y)) / ∑ j, exp (f j) := by
      have := (p f).ne'
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      field_simp
    rw [fd, b2, le_div_iff₀ (p f)]
    have b3 : ∀ j ∈ (univ : Finset ι), -exp (f y) ≤ exp (f j) * (f j - f y) := fun j _ => by
      have h1 := mul_exp_ge (f j - f y)
      have h2 : exp (f j) = exp (f y) * exp (f j - f y) := by rw [← exp_add]; ring_nf
      rw [h2, mul_assoc]
      nlinarith [exp_pos (f y)]
    have b4 := sum_le_sum b3
    rw [sum_const, card_univ, nsmul_eq_mul] at b4
    refine le_trans ?_ b4
    have := mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    linarith
  linarith

/-- **The Student likelihood** with `ν` degrees of freedom and scale `s`: `a = (ν + 1) / 2` and `b = 1 / (ν s²)`. -/
theorem student (y : ℝ) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) : Loss fun t : ℝ => a * log (1 + b * (t - y) ^ 2) := by
  have q : ∀ t : ℝ, 0 < 1 + b * (t - y) ^ 2 := fun t => by positivity
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a * log (1 + b * (t - y) ^ 2))
      (2 * a * b * (t - y) * (1 + ‖√b * (t - y)‖ ^ 2) ^ (-1 : ℝ)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => 1 + b * (t - y) ^ 2) (b * (2 * (t - y))) t := by
      simpa using ((((hasDerivAt_id t).sub_const y).pow 2).const_mul b).const_add 1
    refine ((h1.log (q t).ne').const_mul a).congr_deriv ?_
    rw [rpow_neg_one, norm_eq_abs, sq_abs, mul_pow, sq_sqrt b0]
    ring
  have hT' : (fun t : ℝ => 2 * a * b * (t - y) * (1 + ‖√b * (t - y)‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth := by
    have h1 : (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth := Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1)
    have h2 : (fun t : ℝ => √b * (t - y)).HasTemperateGrowth := by fun_prop
    have h3 := h1.comp h2
    have h4 : (fun t : ℝ => 2 * a * b * (t - y)).HasTemperateGrowth := by fun_prop
    exact h4.mul h3
  have h0 : ∀ t : ℝ, 0 ≤ a * log (1 + b * (t - y) ^ 2) := fun t =>
    mul_nonneg a0 (log_nonneg (by have : 0 ≤ b * (t - y) ^ 2 := by positivity
                                  linarith))
  have hT : (fun t : ℝ => a * log (1 + b * (t - y) ^ 2)).HasTemperateGrowth :=
    temp_of_deriv (C := a * b * (1 + |y|) ^ 2) (k := 2) hd hT' fun t => by
      rw [abs_of_nonneg (h0 t)]
      have h1 : log (1 + b * (t - y) ^ 2) ≤ b * (t - y) ^ 2 := by linarith [log_le_sub_one_of_pos (q t)]
      have h2 : (t - y) ^ 2 ≤ ((1 + |y|) * (1 + |t|)) ^ 2 := by
        rw [← sq_abs (t - y)]
        refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
        nlinarith [abs_nonneg t, abs_nonneg y]
      calc a * log (1 + b * (t - y) ^ 2) ≤ a * (b * ((1 + |y|) * (1 + |t|)) ^ 2) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 b0)) a0
        _ = _ := by ring
  refine Loss.of_deriv hT.1 h0 ⟨2 * a * b * y ^ 2, fun t => ?_⟩ (Gw.of_temp h0 hT)
  rw [(hd t).deriv, rpow_neg_one]
  have p1 : 1 ≤ 1 + ‖√b * (t - y)‖ ^ 2 := by linarith [sq_nonneg ‖√b * (t - y)‖]
  have p2 := inv_le_one_of_one_le₀ p1
  have p3 : 0 < (1 + ‖√b * (t - y)‖ ^ 2)⁻¹ := by positivity
  have h1 : -(y ^ 2) ≤ t * (t - y) := by nlinarith [sq_nonneg (t - y / 2), sq_nonneg y]
  have h2 : -(y ^ 2) ≤ t * (t - y) * (1 + ‖√b * (t - y)‖ ^ 2)⁻¹ := by
    rcases le_total 0 (t * (t - y)) with h | h
    · exact (neg_nonpos.2 (sq_nonneg y)).trans (mul_nonneg h p3.le)
    · exact h1.trans (by nlinarith)
  have h3 : 0 ≤ 2 * a * b := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

end RTS.MdlNetMore
