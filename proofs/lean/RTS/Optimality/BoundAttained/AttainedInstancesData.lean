import RTS.Optimality.BoundAttained.AttainedConstantPositive
import RTS.Optimality.LowerBound.BoundMatchesCost
import RTS.Optimality.LowerBound.BoundGaussianLinear

/-!
# Data for the instances of the final theorem (paper: `thm:optimal`)

* `bd_root`: every covariance `Σ(x)` of the class has a root `A(x)` with bounded derivatives. So the condition on the root in `LamMain.minimax` is no
  restriction of the covariance.
* `exists_step`: there are steps `h` and numbers `n` of steps with `h ≤ δ`, `n h ≥ 1 / δ` and `n h³ ≤ δ`.
* `linear_growth`, `moment_dirac`: linear functions and start laws at one point satisfy the conditions of the theorem.
* `normal_target`, `cov_one`, `normal_val`: the standard normal target with errors of the covariance `σ₁² I`. For `f(x) = e · x` the constant is `|e|²`.
The instances are in the module `LamEx`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamExData

open InfoValue OptField
open CutSharp (BD)
open OverDeriv (Cx)
open FripRoot (Csp factor)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {S P : E → E →L[ℝ] E} {g₀ Λ : ℝ}

/-- **Every covariance of the class has a root with bounded derivatives.** It comes from the Cholesky factorization. -/
theorem bd_root (C : Cov S P g₀ Λ) : ∃ A : E → E →L[ℝ] E, BD A ∧ ∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = S x a := by
  obtain ⟨Q, R, bQ, -, hR, e⟩ := factor C.bS C.sym C.g0 C.lo
  obtain ⟨i, hi⟩ : ∃ i : E ≃ₗᵢ[ℝ] Csp E, i = (stdOrthonormalBasis ℝ E).repr := ⟨_, rfl⟩
  refine ⟨fun x => Q x ∘L (i.toContinuousLinearEquiv : E →L[ℝ] Csp E), ?_, fun x a => ?_⟩
  · exact bQ.clm ((ContinuousLinearMap.compL ℝ E (Csp E) E).flip (i.toContinuousLinearEquiv : E →L[ℝ] Csp E))
  · have q : S x a = Q x (ContinuousLinearMap.adjoint (Q x) a) := by rw [← e]; rfl
    have k : i (ContinuousLinearMap.adjoint (Q x ∘L (i.toContinuousLinearEquiv : E →L[ℝ] Csp E)) a) = ContinuousLinearMap.adjoint (Q x) a := by
      refine ext_inner_left ℝ fun c => ?_
      obtain ⟨b, rfl⟩ := i.surjective c
      rw [i.inner_map_map, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]; rfl
    rw [q, ← k]; rfl

/-- **The regime of the theorem is not empty**: for every `δ > 0` there are a small step and a number of steps with a long time `n h` and a small `n h³`. -/
theorem exists_step {δ : ℝ} (δ0 : 0 < δ) : ∃ (h : ℝ) (n : ℕ), 0 < h ∧ h ≤ δ ∧ 1 ≤ δ * (n * h) ∧ n * h * h ^ 2 ≤ δ := by
  obtain ⟨h, hh⟩ : ∃ h, h = min δ (min 1 (δ ^ 2 / (1 + δ))) := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have h1 : h ≤ 1 := by rw [hh]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h2 : h * (1 + δ) ≤ δ ^ 2 := by
    rw [← le_div_iff₀ (by positivity), hh]; exact (min_le_right _ _).trans (min_le_right _ _)
  have a := Nat.le_ceil (1 / (δ * h))
  have b := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / (δ * h))).le
  refine ⟨h, ⌈1 / (δ * h)⌉₊, h0, by rw [hh]; exact min_le_left _ _, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)] at a; linarith
  · have c : (⌈1 / (δ * h)⌉₊ : ℝ) * h ≤ 1 / δ + h := by
      calc (⌈1 / (δ * h)⌉₊ : ℝ) * h ≤ (1 / (δ * h) + 1) * h := mul_le_mul_of_nonneg_right b h0.le
        _ = 1 / δ + h := by field_simp
    calc (⌈1 / (δ * h)⌉₊ : ℝ) * h * h ^ 2 ≤ (1 / δ + h) * h ^ 2 := mul_le_mul_of_nonneg_right c (by positivity)
      _ ≤ (1 / δ + 1) * h ^ 2 := by gcongr
      _ = h * (h * (1 + δ)) / δ := by field_simp
      _ ≤ 1 * δ ^ 2 / δ := by gcongr
      _ = δ := by field_simp

omit [FiniteDimensional ℝ E] in
/-- A linear function has polynomial growth. -/
theorem linear_growth (e x : E) : |⟪e, x⟫| ≤ ‖e‖ * (1 + ‖x‖ ^ 2) ^ 1 := by
  have a := abs_real_inner_le_norm e x
  have b : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  rw [pow_one]
  exact a.trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

/-- The covariance `I`. -/
theorem cov_one : Cov (fun _ : E => ContinuousLinearMap.id ℝ E) (fun _ => ContinuousLinearMap.id ℝ E) 1 1 where
  g0 := one_pos
  bS := BD.const _
  smooth := contDiff_const
  sym x a b := real_inner_comm _ _
  lo x a := by rw [one_mul, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  hi x := ContinuousLinearMap.norm_id_le
  inv x a := rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- A start at one point satisfies the condition on the start law. -/
theorem moment_dirac (z₀ : E × E) : ∃ θ : ℝ, 0 < θ ∧ ∫⁻ z, ENNReal.ofReal (exp (θ * ‖z‖ ^ 2)) ∂(dirac z₀) < ⊤ :=
  ⟨1, one_pos, by rw [lintegral_dirac]; exact ENNReal.ofReal_lt_top⟩

/-- **The standard normal target** `U(x) = |x|² / 2` belongs to class (b). -/
theorem normal_target : Target (fun x : E => ‖x‖ ^ 2 / 2) fun x => -x := by
  have h := InfoGauss.target (E := E) (H := ContinuousLinearMap.id ℝ E) (p := 0) (m := 1) (fun _ _ => rfl) one_pos fun x => by
    rw [one_mul, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  simpa only [sub_zero, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] using h

/-- **The constant of the information bound** for the standard normal target, errors with the covariance `σ₁² I` and `f(x) = e · x` is `|e|²`. -/
theorem normal_val {e : E} (he : e ≠ 0) : val (fun x : E => ‖x‖ ^ 2 / 2) (fun x => ⟪e, x⟫) (fun _ => ContinuousLinearMap.id ℝ E) = ‖e‖ ^ 2 := by
  have iA : IsUnit (ContinuousLinearMap.id ℝ E) := isUnit_one
  have a := InfoGauss.V_gauss (E := E) (H := ContinuousLinearMap.id ℝ E) (p := 0) (m := 1) (A := ContinuousLinearMap.id ℝ E) (b := e) (fun _ _ => rfl)
    one_pos (fun x => by rw [one_mul, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]) iA (by simpa using he)
  have b := OptAll.V_eq (normal_target (E := E)) cov_one (CovaMain.cx_mean e) (σ₁ := 1) (A := fun _ => ContinuousLinearMap.id ℝ E) (fun _ => iA) one_pos
    fun x a => by simp
  simp only [sub_zero, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_id] at a
  rw [a, one_pow, one_mul] at b
  exact ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (val_nonneg cov_one)).mp b).symm

end RTS.LamExData
