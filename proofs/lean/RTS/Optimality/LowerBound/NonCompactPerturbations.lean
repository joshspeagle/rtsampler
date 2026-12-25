import RTS.Optimality.LowerBound.BoundOnePerturbation

/-!
# Perturbations without compact support (paper: `thm:info`)

`approx`: let `w` be a smooth function, square integrable together with its gradient. There are smooth functions `ψ_n` with compact support
such that `Cov (f, ψ_n) → Cov (f, w)` and `E |B ∇ψ_n|² → E |B ∇w|²`. They are the products of `w` and the cut-offs `χ(x / R)`. The value of
the information bound is a supremum over functions with compact support, and `approx` shows that `w` belongs to its closure.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoCutoff

open InfoOracle InfoTilt InfoDirection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth cut-off functions with bounded gradients that are one on growing balls. -/
theorem cutoffs : ∃ φ : ℕ → E → ℝ, ∃ C : ℝ, 0 ≤ C ∧ (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧ (∀ n, HasCompactSupport (φ n)) ∧
    (∀ n x, |φ n x| ≤ 1) ∧ (∀ n x, ‖fderiv ℝ (φ n) x‖ ≤ C) ∧ ∀ x, ∀ᶠ n in atTop, φ n x = 1 ∧ fderiv ℝ (φ n) x = 0 := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have cb : ContDiff ℝ (⊤ : ℕ∞) b := b.contDiff
  obtain ⟨C, hC⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous (cb.continuous_fderiv (by simp))
  have c0 : ∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  have c1 : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  refine ⟨fun n x => b (((n : ℝ) + 1)⁻¹ • x), C, (norm_nonneg _).trans (hC 0), fun n => cb.comp (contDiff_const_smul _),
    fun n => b.hasCompactSupport.comp_smul (c0 n).ne', fun n x => ?_, fun n x => ?_, fun x => ?_⟩
  · rw [abs_of_nonneg b.nonneg]; exact b.le_one
  · rw [fderiv_comp_smul, norm_smul, norm_eq_abs, abs_of_pos (c0 n)]
    calc _ ≤ 1 * C := mul_le_mul (c1 n) (hC _) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : ((n : ℝ) + 1)⁻¹ • x ∈ Metric.ball (0 : E) b.rIn := by
      rw [mem_ball_zero_iff, norm_smul, norm_eq_abs, abs_of_pos (c0 n), inv_mul_lt_iff₀ (by positivity)]
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      change ‖x‖ < ((n : ℝ) + 1) * 1
      linarith
    have ev := b.eventuallyEq_one_of_mem_ball h
    refine ⟨ev.eq_of_nhds, ?_⟩
    rw [fderiv_comp_smul, ev.fderiv_eq]
    simp

theorem norm_gradient (ψ : E → ℝ) (x : E) : ‖gradient ψ x‖ = ‖fderiv ℝ ψ x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

theorem grad_mul {φ w : E → ℝ} {x : E} (hφ : DifferentiableAt ℝ φ x) (hw : DifferentiableAt ℝ w x) :
    gradient (fun x => φ x * w x) x = φ x • gradient w x + w x • gradient φ x := by
  rw [gradient, fderiv_fun_mul hφ hw, map_add, map_smulₛₗ, map_smulₛₗ]
  simp [gradient]

variable [MeasurableSpace E] [BorelSpace E]

/-- **Approximation by functions with compact support.** -/
theorem approx {μ : Measure E} [IsProbabilityMeasure μ] {w f : E → ℝ} (cw : ContDiff ℝ (⊤ : ℕ∞) w) (w2 : MemLp w 2 μ)
    (d2 : MemLp (gradient w) 2 μ) (f2 : MemLp f 2 μ) {B : E → E →L[ℝ] E} (cB : Continuous B) {K : ℝ} (hB : ∀ x, ‖B x‖ ≤ K) :
    ∃ ψ : ℕ → E → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧ (∀ n, HasCompactSupport (ψ n)) ∧
      Tendsto (fun n => cov[f, ψ n; μ]) atTop (𝓝 cov[f, w; μ]) ∧
      Tendsto (fun n => ∫ x, ‖B x (gradient (ψ n) x)‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖B x (gradient w x)‖ ^ 2 ∂μ)) := by
  obtain ⟨φ, C, C0, cφ, sφ, bφ, dφ, eφ⟩ := cutoffs (E := E)
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hB 0)
  have cψ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) fun x => φ n x * w x := fun n => (cφ n).mul cw
  have sψ : ∀ n, HasCompactSupport fun x => φ n x * w x := fun n => (sφ n).mul_right
  have le : ∀ n x, |φ n x * w x| ≤ |w x| := fun n x => by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (bφ n x)
  have one : ∀ x, ∀ᶠ n in atTop, φ n x * w x = w x := fun x => (eφ x).mono fun n h => by rw [h.1, one_mul]
  have w1 : Integrable w μ := w2.integrable one_le_two
  refine ⟨fun n x => φ n x * w x, cψ, sψ, ?_, ?_⟩
  · have p2 : ∀ n, MemLp (fun x => φ n x * w x) 2 μ := fun n =>
      w2.mono (cψ n).continuous.aestronglyMeasurable (.of_forall fun x => by rw [norm_eq_abs, norm_eq_abs]; exact le n x)
    have e : ∀ n, cov[f, fun x => φ n x * w x; μ] = ∫ x, f x * (φ n x * w x) ∂μ - (∫ x, f x ∂μ) * ∫ x, φ n x * w x ∂μ := fun n =>
      covariance_eq_sub f2 (p2 n)
    simp only [e]
    rw [covariance_eq_sub f2 w2]
    refine Tendsto.sub ?_ (Tendsto.const_mul _ ?_)
    · refine tendsto_integral_of_dominated_convergence (fun x => ‖f x * w x‖)
        (fun n => f2.aestronglyMeasurable.mul (cψ n).continuous.aestronglyMeasurable) (f2.integrable_mul w2).norm
        (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
      · rw [norm_mul, norm_mul (f x) (w x)]; exact mul_le_mul_of_nonneg_left (le n x) (norm_nonneg _)
      · exact tendsto_const_nhds.congr' ((one x).mono fun n h => by beta_reduce; rw [h]; rfl)
    · refine tendsto_integral_of_dominated_convergence (fun x => ‖w x‖) (fun n => (cψ n).continuous.aestronglyMeasurable) w1.norm
        (fun n => .of_forall fun x => le n x) (.of_forall fun x => ?_)
      exact tendsto_const_nhds.congr' ((one x).mono fun n h => by beta_reduce; rw [h])
  · have g : ∀ n x, gradient (fun x => φ n x * w x) x = φ n x • gradient w x + w x • gradient (φ n) x := fun n x =>
      grad_mul ((cφ n).differentiable (by simp) x) (cw.differentiable (by simp) x)
    have bd : ∀ n x, ‖gradient (fun x => φ n x * w x) x‖ ≤ ‖gradient w x‖ + C * ‖w x‖ := fun n x => by
      rw [g]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_gradient (φ n), mul_comm C]
      gcongr
      · exact mul_le_of_le_one_left (norm_nonneg _) (bφ n x)
      · exact dφ n x
    have m2 : MemLp (fun x => ‖gradient w x‖ + C * ‖w x‖) 2 μ := d2.norm.add (w2.norm.const_mul C)
    refine tendsto_integral_of_dominated_convergence (fun x => K ^ 2 * (‖gradient w x‖ + C * ‖w x‖) ^ 2) (fun n => ?_)
      (m2.integrable_sq.const_mul _) (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · exact ((cB.clm_apply (continuous_gradient ((cψ n).of_le (by simp)))).norm.pow 2).aestronglyMeasurable
    · rw [norm_pow, norm_norm, ← mul_pow]
      gcongr
      exact ((B x).le_opNorm _).trans (mul_le_mul (hB x) (bd n x) (norm_nonneg _) K0)
    · refine tendsto_const_nhds.congr' ((eφ x).mono fun n h => ?_)
      have : gradient (φ n) x = 0 := by rw [gradient, h.2, map_zero]
      beta_reduce
      rw [g, h.1, this, one_smul, smul_zero, add_zero]

end RTS.InfoCutoff
