import RTS.Models.Posteriors.ActivationFunctions

/-!
# Loss functions

A loss is the negative logarithm of the likelihood of one observation, as a function of the output `t` of the model. The class `Loss`
is the assumption on the data in all theorems on models: `MdlNetConvex`, `MdlHier`, `MdlNet`. The derivatives may be as large as a
power of the loss itself. This includes the Poisson likelihood with the log link, where the loss grows exponentially.
* `Loss.of_convex`: convex functions `≥ 0` satisfy the second condition of the class.
* `normal`, `logistic`, `poisson`: the usual likelihoods. The module `MdlNetMore` adds `softmax` and `student`.
* `Loss.sm`: the loss of a slow output is slow relative to every potential that contains it.
-/

open Real Finset Filter Topology
open scoped ContDiff Nat

namespace RTS.MdlNetLoss

open MdlNetBase MdlNetAct

variable {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup H'] [NormedSpace ℝ H']

/-- The derivatives of `f` are bounded by polynomials in `|t|` and `ℓ t`. -/
def Gw (ℓ f : H → ℝ) : Prop :=
  ∀ k : ℕ, ∃ (A : ℝ) (m : ℕ), ∀ t, ‖iteratedFDeriv ℝ k f t‖ ≤ A * (1 + ‖t‖ + ℓ t) ^ m

/-- **A loss function.** It is smooth and nonnegative, it increases along rays from the origin up to a constant, and its derivatives are
bounded by polynomials in `|t|` and in the loss itself. -/
structure Loss (ℓ : H → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ℓ
  nonneg : ∀ t, 0 ≤ ℓ t
  inward : ∃ C, ∀ t, ‖fderiv ℝ ℓ t‖ ≤ fderiv ℝ ℓ t t + C
  growth : Gw ℓ ℓ

section general

theorem Gw.nonneg {ℓ f : H → ℝ} (h0 : ∀ t, 0 ≤ ℓ t) (h : Gw ℓ f) (k : ℕ) :
    ∃ (A : ℝ) (m : ℕ), 0 ≤ A ∧ ∀ t, ‖iteratedFDeriv ℝ k f t‖ ≤ A * (1 + ‖t‖ + ℓ t) ^ m := by
  obtain ⟨A, m, hA⟩ := h k
  exact ⟨|A|, m, abs_nonneg _, fun t => (hA t).trans (mul_le_mul_of_nonneg_right (le_abs_self A)
    (by have := h0 t; positivity))⟩

theorem Gw.add {ℓ ℓ₁ ℓ₂ f g : H → ℝ} (h1 : ∀ t, 0 ≤ ℓ₁ t) (h2 : ∀ t, 0 ≤ ℓ₂ t) (l1 : ∀ t, ℓ₁ t ≤ ℓ t) (l2 : ∀ t, ℓ₂ t ≤ ℓ t)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (gf : Gw ℓ₁ f) (gg : Gw ℓ₂ g) : Gw ℓ fun t => f t + g t := fun k => by
  obtain ⟨A, m, A0, hA⟩ := gf.nonneg h1 k
  obtain ⟨B, n, B0, hB⟩ := gg.nonneg h2 k
  refine ⟨A + B, m + n, fun t => ?_⟩
  have e : iteratedFDeriv ℝ k (fun t => f t + g t) t = iteratedFDeriv ℝ k f t + iteratedFDeriv ℝ k g t :=
    iteratedFDeriv_add_apply (hf.contDiffAt.of_le (mod_cast le_top)) (hg.contDiffAt.of_le (mod_cast le_top))
  have b1 : 1 + ‖t‖ + ℓ₁ t ≤ 1 + ‖t‖ + ℓ t := by linarith [l1 t]
  have b2 : 1 + ‖t‖ + ℓ₂ t ≤ 1 + ‖t‖ + ℓ t := by linarith [l2 t]
  have b0 : 1 ≤ 1 + ‖t‖ + ℓ t := by linarith [norm_nonneg t, h1 t, l1 t]
  have c1 : (1 + ‖t‖ + ℓ₁ t) ^ m ≤ (1 + ‖t‖ + ℓ t) ^ (m + n) :=
    (pow_le_pow_left₀ (by have := h1 t; positivity) b1 m).trans (pow_le_pow_right₀ b0 (by omega))
  have c2 : (1 + ‖t‖ + ℓ₂ t) ^ n ≤ (1 + ‖t‖ + ℓ t) ^ (m + n) :=
    (pow_le_pow_left₀ (by have := h2 t; positivity) b2 n).trans (pow_le_pow_right₀ b0 (by omega))
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((hA t).trans (mul_le_mul_of_nonneg_left c1 A0))
    ((hB t).trans (mul_le_mul_of_nonneg_left c2 B0)))

theorem Gw.of_temp {ℓ f : H → ℝ} (h0 : ∀ t, 0 ≤ ℓ t) (hf : f.HasTemperateGrowth) : Gw ℓ f := fun k => by
  obtain ⟨m, C, hC⟩ := hf.2 k
  refine ⟨|C|, m, fun t => (hC t).trans ?_⟩
  have := h0 t
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) m) (abs_nonneg _))

/-- The first order condition of convexity. -/
theorem convex_first {f : H → ℝ} (hc : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f) (x y : H) :
    f x + fderiv ℝ f x (y - x) ≤ f y := by
  have h1 : ConvexOn ℝ Set.univ (f ∘ AffineMap.lineMap (k := ℝ) x y) := hc.comp_affineMap (AffineMap.lineMap x y)
  have h2 : HasDerivAt (f ∘ AffineMap.lineMap (k := ℝ) x y) (fderiv ℝ f x (y - x)) 0 := by
    have h3 : HasDerivAt (AffineMap.lineMap (k := ℝ) x y) (y - x) 0 := AffineMap.hasDerivAt_lineMap
    have h4 : HasFDerivAt f (fderiv ℝ f x) (AffineMap.lineMap (k := ℝ) x y 0) := by
      rw [AffineMap.lineMap_apply_zero]; exact (hf x).hasFDerivAt
    exact h4.comp_hasDerivAt 0 h3
  have h5 := h1.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one h2
  simp only [slope_def_field, Function.comp, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero, div_one] at h5
  linarith

/-- **Convex functions `≥ 0` satisfy the second condition.** -/
theorem inward_of_convex [FiniteDimensional ℝ H] {ℓ : H → ℝ} (hd : Differentiable ℝ ℓ) (h0 : ∀ t, 0 ≤ ℓ t)
    (hc : ConvexOn ℝ Set.univ ℓ) : ∃ C, ∀ t, ‖fderiv ℝ ℓ t‖ ≤ fderiv ℝ ℓ t t + C := by
  haveI : ProperSpace H := FiniteDimensional.proper_real H
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : H) 1).exists_bound_of_continuousOn hd.continuous.continuousOn
  have key : ∀ t v : H, ‖v‖ ≤ 1 → fderiv ℝ ℓ t v ≤ fderiv ℝ ℓ t t + C := fun t v hv => by
    have h1 := convex_first hc hd t v
    have h2 := (le_abs_self _).trans (hC v (by simpa using hv))
    rw [map_sub] at h1
    linarith [h0 t]
  refine ⟨C, fun t => ?_⟩
  have p : 0 ≤ fderiv ℝ ℓ t t + C := by simpa using key t 0 (by simp)
  refine ContinuousLinearMap.opNorm_le_bound _ p fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have nv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 := key t (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nv.ne'])
  have h2 := key t (-(‖v‖⁻¹ • v)) (by rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nv.ne'])
  rw [map_neg] at h2
  rw [map_smul, smul_eq_mul] at h1 h2
  rw [norm_eq_abs, abs_le]
  have e : fderiv ℝ ℓ t v = ‖v‖ * (‖v‖⁻¹ * fderiv ℝ ℓ t v) := by field_simp
  constructor <;> rw [e] <;> nlinarith

/-- **Convex losses.** -/
theorem Loss.of_convex [FiniteDimensional ℝ H] {ℓ : H → ℝ} (hs : ContDiff ℝ ∞ ℓ) (h0 : ∀ t, 0 ≤ ℓ t)
    (hc : ConvexOn ℝ Set.univ ℓ) (hg : Gw ℓ ℓ) : Loss ℓ :=
  ⟨hs, h0, inward_of_convex (hs.differentiable (by simp)) h0 hc, hg⟩

/-- **Losses of one variable.** The second condition says that `t ℓ'(t)` is bounded below. -/
theorem Loss.of_deriv {ℓ : ℝ → ℝ} (hs : ContDiff ℝ ∞ ℓ) (h0 : ∀ t, 0 ≤ ℓ t) (hl : ∃ C, ∀ t, -C ≤ t * deriv ℓ t)
    (hg : Gw ℓ ℓ) : Loss ℓ := by
  refine ⟨hs, h0, ?_, hg⟩
  obtain ⟨C, hC⟩ := hl
  have cd : Continuous (deriv ℓ) := hs.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn cd.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  refine ⟨2 * |C| + M, fun t => ?_⟩
  rw [← norm_deriv_eq_norm_fderiv, fderiv_eq_smul_deriv, smul_eq_mul, norm_eq_abs]
  have h1 := hC t
  have h2 := le_abs_self C
  have h3 := abs_nonneg C
  rcases le_total |t| 1 with h | h
  · have := hM t (abs_le.1 h)
    rw [norm_eq_abs] at this
    linarith
  · have h4 : |deriv ℓ t| ≤ |t * deriv ℓ t| := by
      rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) h
    rcases le_total 0 (t * deriv ℓ t) with h5 | h5
    · rw [abs_of_nonneg h5] at h4; linarith
    · rw [abs_of_nonpos h5] at h4; linarith

/-- The loss of a linear function of the output. -/
theorem Loss.lin {ℓ : H → ℝ} (h : Loss ℓ) (T : H' →L[ℝ] H) (hT : ‖T‖ ≤ 1) : Loss fun t => ℓ (T t) := by
  have fd : ∀ t, fderiv ℝ (fun t => ℓ (T t)) t = (fderiv ℝ ℓ (T t)).comp T := fun t =>
    ((h.smooth.differentiable (by simp) (T t)).hasFDerivAt.comp t T.hasFDerivAt).fderiv
  have nT : ∀ t, ‖T t‖ ≤ ‖t‖ := fun t => (T.le_opNorm t).trans (mul_le_of_le_one_left (norm_nonneg t) hT)
  refine ⟨h.smooth.comp T.contDiff, fun t => h.nonneg _, ?_, fun k => ?_⟩
  · obtain ⟨C, hC⟩ := h.inward
    refine ⟨C, fun t => ?_⟩
    rw [fd]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hT)).trans (hC (T t))
  · obtain ⟨A, m, A0, hA⟩ := h.growth.nonneg h.nonneg k
    refine ⟨A, m, fun t => ?_⟩
    have h1 : ‖iteratedFDeriv ℝ k (fun t => ℓ (T t)) t‖ ≤ ‖iteratedFDeriv ℝ k ℓ (T t)‖ * ∏ _i : Fin k, ‖T‖ := by
      change ‖iteratedFDeriv ℝ k (ℓ ∘ T) t‖ ≤ _
      rw [T.iteratedFDeriv_comp_right h.smooth t (i := k) (mod_cast le_top)]
      exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    have p := h.nonneg (T t)
    refine (h1.trans ?_).trans ((hA (T t)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith [nT t]) m) A0))
    rw [prod_const]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hT)

/-- Independent observations: sums of losses. -/
theorem Loss.add {ℓ₁ ℓ₂ : H → ℝ} (h1 : Loss ℓ₁) (h2 : Loss ℓ₂) : Loss fun t => ℓ₁ t + ℓ₂ t := by
  refine ⟨h1.smooth.add h2.smooth, fun t => add_nonneg (h1.nonneg t) (h2.nonneg t), ?_,
    Gw.add h1.nonneg h2.nonneg (fun t => by linarith [h2.nonneg t]) (fun t => by linarith [h1.nonneg t]) h1.smooth h2.smooth
      h1.growth h2.growth⟩
  obtain ⟨C, hC⟩ := h1.inward
  obtain ⟨D, hD⟩ := h2.inward
  refine ⟨C + D, fun t => ?_⟩
  rw [fderiv_fun_add (h1.smooth.differentiable (by simp) t) (h2.smooth.differentiable (by simp) t)]
  refine (norm_add_le _ _).trans ?_
  have e : (fderiv ℝ ℓ₁ t + fderiv ℝ ℓ₂ t) t = fderiv ℝ ℓ₁ t t + fderiv ℝ ℓ₂ t t := rfl
  rw [e]
  linarith [hC t, hD t]

theorem Loss.zero : Loss fun _ : H => (0 : ℝ) :=
  ⟨contDiff_const, fun _ => le_rfl, ⟨0, fun t => by simp⟩, Gw.of_temp (fun _ => le_rfl) (.const 0)⟩

theorem Loss.sum {ι : Type*} (s : Finset ι) {ℓ : ι → H → ℝ} (h : ∀ i ∈ s, Loss (ℓ i)) : Loss fun t => ∑ i ∈ s, ℓ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Loss.zero
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- **The loss of a slow output is slow** relative to every potential `V` that is at least as large as this loss. -/
theorem Loss.sm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {V : Z → ℝ} (hV : ∀ x, 0 ≤ V x) {ℓ : H → ℝ} (h : Loss ℓ)
    {f : Z → H} (hf : Sm V f) (hl : ∀ x, ℓ (f x) ≤ V x) : Sm V fun x => ℓ (f x) := by
  refine Sm.comp hV h.smooth hf fun k => ?_
  obtain ⟨A, m, A0, hA⟩ := h.growth.nonneg h.nonneg k
  refine ((Sl.const hV A).mul ((((Sl.const hV 1).add hf.norm).add (Sl.self hV)).pow hV m)).mono fun x => ?_
  have p := h.nonneg (f x)
  rw [abs_of_nonneg (norm_nonneg _)]
  exact ((hA (f x)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [hl x]) m) A0)).trans
    (le_abs_self _)

end general

section examples

/-- **The normal likelihood** with standard deviation `s`. -/
theorem normal (y s : ℝ) : Loss fun t : ℝ => (t - y) ^ 2 / (2 * s ^ 2) := by
  have e : (fun t : ℝ => (t - y) ^ 2 / (2 * s ^ 2)) = fun t => (t - y) ^ 2 * (2 * s ^ 2)⁻¹ := funext fun t => div_eq_mul_inv _ _
  have h0 : ∀ t : ℝ, 0 ≤ (t - y) ^ 2 / (2 * s ^ 2) := fun t => by positivity
  have hT : (fun t : ℝ => (t - y) ^ 2 / (2 * s ^ 2)).HasTemperateGrowth := by rw [e]; fun_prop
  refine Loss.of_deriv hT.1 h0 ⟨y ^ 2 / (2 * s ^ 2), fun t => ?_⟩ (Gw.of_temp h0 hT)
  have h1 : HasDerivAt (fun t : ℝ => (t - y) ^ 2 / (2 * s ^ 2)) (2 * (t - y) / (2 * s ^ 2)) t := by
    simpa using (((hasDerivAt_id t).sub_const y).pow 2).div_const (2 * s ^ 2)
  rw [h1.deriv, ← mul_div_assoc, ← neg_div]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (t - y), sq_nonneg t]) (by positivity)

/-- **The logistic likelihood** of the label `y`, for example `y = 1` or `y = -1`. -/
theorem logistic (y : ℝ) : Loss fun t : ℝ => log (1 + exp (-(y * t))) := by
  have hT : (fun t : ℝ => softplus (-(y * t))).HasTemperateGrowth := by
    have := temp_softplus
    fun_prop
  have h0 : ∀ t : ℝ, 0 ≤ softplus (-(y * t)) := fun t => softplus_nonneg _
  refine Loss.of_deriv hT.1 h0 ⟨1, fun t => ?_⟩ (Gw.of_temp h0 hT)
  have h2 : HasDerivAt (fun t : ℝ => -(y * t)) (-y) t := by simpa using! ((hasDerivAt_id t).const_mul y).neg
  have h1 : HasDerivAt (fun t : ℝ => softplus (-(y * t))) (sigmoid (-(y * t)) * -y) t :=
    HasDerivAt.comp (h₂ := softplus) t (hasDerivAt_softplus (-(y * t))) h2
  have e : (fun t : ℝ => log (1 + exp (-(y * t)))) = fun t => softplus (-(y * t)) := rfl
  rw [e, h1.deriv]
  rcases le_total 0 (y * t) with h | h
  · have := mul_sigmoid_le (show -(y * t) ≤ 0 by linarith)
    linarith
  · nlinarith [sigmoid_nonneg (-(y * t))]

/-- The Poisson loss is convex. -/
theorem poisson_convex (n : ℕ) : ConvexOn ℝ Set.univ fun t : ℝ => exp t - n * t + log n ! := by
  have e : (fun t : ℝ => exp t - n * t + log n !) = fun t => exp t + (-(n * t) + log n !) := by funext t; ring
  rw [e]
  refine convexOn_exp.add ⟨convex_univ, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  linear_combination (-log (n ! : ℝ)) * hab

/-- **The Poisson likelihood** of the count `n` with the log link: the mean is `e^t`. -/
theorem poisson (n : ℕ) : Loss fun t : ℝ => exp t - n * t + log n ! := by
  have f0 : (0 : ℝ) < n ! := mod_cast n.factorial_pos
  have h0 : ∀ t : ℝ, 0 ≤ exp t - n * t + log n ! := fun t => by
    have h1 := pow_div_factorial_le_exp (exp t) (exp_pos t).le n
    have h2 := log_le_log (by positivity) h1
    rw [log_exp, log_div (by positivity) f0.ne', log_pow, log_exp] at h2
    linarith
  have hT : (fun t : ℝ => -(n * t) + log n !).HasTemperateGrowth := by fun_prop
  have e : (fun t : ℝ => exp t - n * t + log n !) = fun t => exp t + (-(n * t) + log n !) := by funext t; ring
  have hs : ContDiff ℝ ∞ fun t : ℝ => exp t - n * t + log n ! := by rw [e]; exact contDiff_exp.add hT.1
  refine Loss.of_convex hs h0 (poisson_convex n) ?_
  · have g1 : Gw (fun t : ℝ => exp t - n * t + log n !) exp := fun k => by
      refine ⟨1 + n, 1, fun t => ?_⟩
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_exp, norm_eq_abs, abs_exp, pow_one]
      have h1 : (0 : ℝ) ≤ log n ! := log_nonneg (mod_cast n.factorial_pos)
      have h2 := h0 t
      have h3 : (n : ℝ) * t ≤ n * |t| := mul_le_mul_of_nonneg_left (le_abs_self t) (Nat.cast_nonneg n)
      have h4 : (0 : ℝ) ≤ n * (exp t - n * t + log n !) := by positivity
      rw [norm_eq_abs]
      nlinarith [abs_nonneg t, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have := Gw.add (ℓ := fun t : ℝ => exp t - n * t + log n !) h0 h0 (fun _ => le_rfl) (fun _ => le_rfl) contDiff_exp hT.1 g1
      (Gw.of_temp h0 hT)
    simpa only [← e] using this

end examples

end RTS.MdlNetLoss
