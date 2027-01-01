import RTS.Accuracy.BiasSize.BiasSizeBetter

/-!
# The lower bound of the two-sided bound as a maximum (paper: `prop:two-sided`)

The target `π ∝ exp (-U)` with the score `s` satisfies `HypoSize.Target U s η lam`: bounded derivatives of `s` of order one and higher,
an inward drift, `Hess U ≥ η`, and the Poincaré constant `lam`. Let `ψ` solve the Poisson equation of overdamped Langevin dynamics,
`Δψ + s · ∇ψ = f - c`. Write `V = E_π |∇ψ|²`.
* `dual_max`: `V = - E_π [(f - c) ψ]`, and `(E_π [(f - c) u])² ≤ V E_π |∇u|²` for every `u` in the class. So `V` is the largest value of
  `(E_π [(f - c) u])² / E_π |∇u|²`, and it does not depend on `ψ`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.DuoSpace

open DerivNorm StepExpansion CurveTaylor RandomStep KineticRefresh StepSplitting BiasTerm BiasFormula ExplGrad GrowExpand
  HypoBoch HypoGrad HypoSize DuoForm DuoBound
open ChainBounds (Force)
open ChainGenerator (gen)
open OverDeriv (Cx)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {η lam γ : ℝ} {φ : E × E → ℝ} {f ψ : E → ℝ} {c : ℝ}

/-- The hypotheses of the general theorems hold on the whole space. -/
theorem setting (T : Target U s η lam) : Prd (Nz : E × E → ℝ) {0} s (volume.tilted fun x => -U x) ∧
    SC (Nz : E × E → ℝ) (fun z : E × E => s z.1) ∧ (∀ g ∈ ({0} : Set E), ∀ x, s (x + g) = s x) ∧ ContDiff ℝ ∞ s := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  exact ⟨GrowTheorem.prd_space one_pos T.smooth T.grad hs α0 inw, scs_space hs,
    fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero], hs.smooth⟩

/-- The mean of the right side is zero. -/
theorem mean_right (T : Target U s η lam) (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => ψ z.1)
    (l : ∀ x, OverStep.gen s ψ x = f x - c) : ∫ y, f y ∂(volume.tilted fun x => -U x) = c := by
  obtain ⟨P, scs, ps, -⟩ := setting T
  have := P.prob
  have m := mean_L quadN P scs t
  have i : Integrable (fun x => f x - c) (volume.tilted fun x => -U x) := (int1 P (test_L quadN scs ps t).1).congr (.of_forall l)
  have i' : Integrable f (volume.tilted fun x => -U x) :=
    (i.add (integrable_const c)).congr (.of_forall fun x => sub_add_cancel (f x) c)
  simp only [l] at m
  rw [integral_sub i' (integrable_const _)] at m
  simp only [integral_const, probReal_univ, one_smul] at m
  linarith

/-- **The lower bound `V` as a maximum.** `V = - E_π [(f - c) ψ]`, and no test function `u` gives more than `V`. -/
theorem dual_max (T : Target U s η lam) (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => ψ z.1)
    (l : ∀ x, OverStep.gen s ψ x = f x - c) :
    ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) = -∫ x, (f x - c) * ψ x ∂(volume.tilted fun x => -U x) ∧
      ∀ u : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => u z.1) →
        (∫ x, (f x - c) * u x ∂(volume.tilted fun x => -U x)) ^ 2 ≤
          (∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂(volume.tilted fun x => -U x) := by
  obtain ⟨P, scs, ps, -⟩ := setting T
  have V0 := (quadN (E := E)).nonneg
  constructor
  · have b := ibp quadN P scs t t
    simp only [l, ← pow_two, norm_d] at b
    have i1 := int1 P (F := fun x => ‖fderiv ℝ ψ x‖ ^ 2) (d2_sc V0 t)
    have i2 : Integrable (fun x => ψ x * (f x - c)) (volume.tilted fun x => -U x) := by
      simpa only [l] using int1 P (F := fun x => ψ x * OverStep.gen s ψ x) (SC_mul V0 t.1 (test_L quadN scs ps t).1)
    rw [integral_add i1 i2] at b
    simp only [mul_comm (f _ - c)]
    linarith
  · intro u hu
    have k := pow_le_pow_left₀ (abs_nonneg _) (cs_d quadN P scs ps hu t) 2
    rw [sq_abs, mul_pow, sq_sqrt (integral_nonneg fun _ => by positivity), sq_sqrt (integral_nonneg fun _ => by positivity)] at k
    simp only [l] at k
    simp only [mul_comm (f _ - c)]
    linarith

end RTS.DuoSpace
