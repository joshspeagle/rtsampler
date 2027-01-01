import RTS.Basics.Gaussian.CramerRaoCore

/-!
# Estimates for the chi-square information (paper: `lem:chi2`, `prop:cramer-rao`)

* `lintegral_exp_gaussian`: `exp (a z - a²/2)` has mean one for a standard normal `z`.
* `integral_abs_le_sqrt`: the mean of `|X|` is at most the square root of the mean of `X²`.
* `exp_sub_bounds`: `0 ≤ e^x - 1 - x ≤ x² e^x` for `x ≥ 0`.
-/

open MeasureTheory Filter Topology ProbabilityTheory Real Finset
open scoped ENNReal

namespace RTS

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem lintegral_exp_gaussian (a : ℝ) :
    ∫⁻ z, ENNReal.ofReal (exp (a * z - a ^ 2 / 2)) ∂(gaussianReal 0 1) = 1 := by
  have hi : Integrable (fun z => exp (a * z)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal a
  have hm : ∫ z, exp (a * z) ∂(gaussianReal 0 1) = exp (a ^ 2 / 2) := by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
    simpa [mgf] using this
  have e : ∀ z, exp (a * z - a ^ 2 / 2) = exp (a * z) * exp (-(a ^ 2 / 2)) := fun z => by
    rw [← exp_add, sub_eq_add_neg]
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mul_const _)
    (.of_forall fun _ => by positivity), integral_mul_const, hm, ← exp_add]
  simp

variable {ℱ : Filtration ℕ m0} {s ζ : ℕ → Ω → ℝ}

theorem integral_abs_le_sqrt {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ∫ ω, |X ω| ∂P ≤ √(∫ ω, X ω ^ 2 ∂P) := by
  have h1 : MemLp (fun ω => |X ω|) 2 P := hX.abs
  have h2 := variance_nonneg (fun ω => |X ω|) P
  rw [variance_eq_sub h1] at h2
  refine le_sqrt_of_sq_le ?_
  have : ∫ ω, ((fun ω => |X ω|) ^ 2) ω ∂P = ∫ ω, X ω ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω => by simp)
  linarith [this]

theorem exp_sub_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ exp x - 1 - x ∧ exp x - 1 - x ≤ x ^ 2 * exp x := by
  have h1 := add_one_le_exp x
  have h2 : exp x - 1 ≤ x * exp x := by
    have := add_one_le_exp (-x)
    have h3 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos x]
  constructor
  · linarith
  · nlinarith

end RTS
