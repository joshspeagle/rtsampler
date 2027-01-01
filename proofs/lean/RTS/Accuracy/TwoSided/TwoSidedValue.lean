import RTS.Accuracy.TwoSided.TwoSidedWholeSpace

/-!
# The lower bound `V(f)` for every test function (paper: `prop:two-sided`)

`value U f` is `V(f)`, the supremum of `(E_π [(f - E_π f) u])² / E_π |∇u|²` over the functions `u(x)` of the class.
* `cov_le`, `bdd`: the supremum is finite, by the Poincaré inequality for `u`.
* `le_value`, `value_le`: `V(f)` is the smallest number that bounds every test function.
* `value_eq`: if `Λψ = f - c` has a solution `ψ` in the class, then `V(f) = E_π |∇ψ|²`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.DuoValue

open DerivNorm StepExpansion CurveTaylor RandomStep KineticRefresh StepSplitting BiasTerm BiasFormula ExplGrad GrowExpand
  HypoBoch HypoGrad HypoSize DuoForm DuoBound DuoSpace
open ChainGenerator (gen)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {η lam γ : ℝ} {φ : E × E → ℝ} {f u ψ F : E → ℝ} {c : ℝ}

/-- The target `π ∝ exp (- U)`. -/
local notation "π[" U "]" => Measure.tilted volume fun x => -U x

/-- **The value `V(f)`**: the supremum of `(E_π [(f - E_π f) u])² / E_π |∇u|²` over the functions `u(x)` of the class. A constant `u`
contributes the number zero. -/
noncomputable def value (U f : E → ℝ) : ℝ :=
  sSup {q | ∃ u : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => u z.1) ∧
    q = (∫ x, (f x - ∫ y, f y ∂π[U]) * u x ∂π[U]) ^ 2 / ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂π[U]}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem grad_nonneg [NormedSpace ℝ E] {μ : Measure E} (u : E → ℝ) : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := integral_nonneg fun _ => by positivity

/-- A function of mean zero against `u`, with the Poincaré inequality for `u`. -/
theorem cov_le (T : Target U s η lam) (hF : MemLp F 2 π[U]) (F0 : ∫ x, F x ∂π[U] = 0)
    (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => u z.1) :
    |∫ x, F x * u x ∂π[U]| ≤ √(∫ x, F x ^ 2 ∂π[U]) * (√lam)⁻¹ * √(∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂π[U]) := by
  have P := (setting T).1
  have := P.prob
  have mu := mem1 quadN P t.1
  have e : ∫ x, F x * u x ∂π[U] = ∫ x, F x * (u x - ∫ y, u y ∂π[U]) ∂π[U] := by
    have i1 : Integrable (fun x => F x * u x) π[U] := hF.integrable_mul mu
    simp only [mul_sub]
    rw [integral_sub i1 ((hF.integrable (by norm_num)).mul_const _), integral_mul_const, F0, zero_mul, sub_zero]
  rw [e, mul_assoc]
  refine (GapSmall.cs hF (mem_center mu _)).2.trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
  rw [← sqrt_inv, ← sqrt_mul (by have := T.pos; positivity)]
  refine sqrt_le_sqrt ((T.poinc u t).trans (le_of_eq ?_))
  rw [inv_mul_eq_div]

section value
variable (T : Target U s η lam) (tf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1)
include T tf

/-- The centered function is square integrable and has mean zero. -/
theorem center_facts : MemLp (fun x => f x - ∫ y, f y ∂π[U]) 2 π[U] ∧ ∫ x, (f x - ∫ y, f y ∂π[U]) ∂π[U] = 0 := by
  have P := (setting T).1
  have := P.prob
  refine ⟨mem_center (mem1 quadN P tf.1) _, ?_⟩
  rw [integral_sub (int1 P tf.1) (integrable_const _)]; simp

/-- Every quotient is at most `Var f / lam`. -/
theorem quot_le (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => u z.1) :
    (∫ x, (f x - ∫ y, f y ∂π[U]) * u x ∂π[U]) ^ 2 ≤
      (∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U]) / lam * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂π[U] := by
  obtain ⟨m, z⟩ := center_facts T tf
  have k := pow_le_pow_left₀ (abs_nonneg _) (cov_le T m z t) 2
  rwa [sq_abs, mul_pow, mul_pow, inv_pow, sq_sqrt T.pos.le, sq_sqrt (grad_nonneg u), sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    ← div_eq_mul_inv] at k

theorem bdd : BddAbove {q | ∃ u : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => u z.1) ∧
    q = (∫ x, (f x - ∫ y, f y ∂π[U]) * u x ∂π[U]) ^ 2 / ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂π[U]} := by
  refine ⟨(∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U]) / lam, ?_⟩
  rintro q ⟨u, t, rfl⟩
  exact div_le_of_le_mul₀ (grad_nonneg u) (div_nonneg (integral_nonneg fun _ => sq_nonneg _) T.pos.le) (quot_le T tf t)

/-- `V(f)` bounds every test function. -/
theorem le_value (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => u z.1) :
    (∫ x, (f x - ∫ y, f y ∂π[U]) * u x ∂π[U]) ^ 2 ≤ value U f * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂π[U] := by
  rcases (grad_nonneg (μ := π[U]) u).eq_or_lt with z | z
  · have := quot_le T tf t
    rw [← z, mul_zero] at this ⊢; exact this
  · rw [← div_le_iff₀ z]; exact le_csSup (bdd T tf) ⟨u, t, rfl⟩

omit T tf in
/-- `V(f)` is the smallest number that bounds every test function. -/
theorem value_le {W : ℝ} (W0 : 0 ≤ W) (h : ∀ u : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => u z.1) →
    (∫ x, (f x - ∫ y, f y ∂π[U]) * u x ∂π[U]) ^ 2 ≤ W * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂π[U]) : value U f ≤ W := by
  refine Real.sSup_le ?_ W0
  rintro q ⟨u, t, rfl⟩
  exact div_le_of_le_mul₀ (grad_nonneg u) W0 (h u t)

omit T tf in
theorem value_nonneg : 0 ≤ value U f := by
  refine Real.sSup_nonneg ?_
  rintro q ⟨u, t, rfl⟩
  exact div_nonneg (sq_nonneg _) (grad_nonneg u)

/-- **The value of a solution.** If `Λψ = f - c` then `V(f) = E_π |∇ψ|²`. -/
theorem value_eq (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => ψ z.1) (l : ∀ x, OverStep.gen s ψ x = f x - c) :
    value U f = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂π[U] := by
  obtain ⟨a, b⟩ := dual_max T t l
  have cf := mean_right T t l
  refine le_antisymm (value_le (grad_nonneg ψ) fun u hu => by rw [cf]; exact b u hu) ?_
  have k := le_value T tf t
  rw [cf] at k
  have a' : (∫ x, (f x - c) * ψ x ∂π[U]) ^ 2 = (∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂π[U]) ^ 2 := by rw [a, neg_sq]
  rw [a'] at k
  rcases (grad_nonneg (μ := π[U]) ψ).eq_or_lt with z | z
  · rw [← z]; exact value_nonneg
  · nlinarith

end value

end RTS.DuoValue
