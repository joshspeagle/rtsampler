import RTS.Accuracy.BiasSize.BiasSizeBetter

/-!
# The two-sided bound on the whole space (paper: `prop:two-sided`)

The target `π ∝ exp (-U)` with the score `s` satisfies `HypoSize.Target U s η lam`: bounded derivatives of `s` of order one and higher,
an inward drift, `Hess U ≥ η`, and the Poincaré constant `lam`. Let `φ` solve the Poisson equation of kinetic Langevin dynamics,
`gen s γ φ = f - c`, and let `ψ` solve the one of overdamped Langevin dynamics, `Δψ + s · ∇ψ = f - c`. Write `V = E_π |∇ψ|²`.
* `two_sided`: `V ≤ E |∇_v φ|² ≤ V + E_π |∇²ψ|² / γ²`, `E_π |∇²ψ|² ≤ Var f - η V` and `V ≤ Var f / lam`.
* `two_sided_var`: `V ≤ E |∇_v φ|² ≤ V + (Var f - η V) / γ²`.
* `dual_max`: `V = - E_π [(f - c) ψ]`, and `(E_π [(f - c) u])² ≤ V E_π |∇u|²` for every `u` in the class. So `V` is the largest value of
  `(E_π [(f - c) u])² / E_π |∇u|²`, and it does not depend on `ψ`.
* `low_all`: `(E_π [(f - c) u])² ≤ E |∇_v φ|² E_π |∇u|²` for every `f` and `u` in the class, and `var_low` is the case `u = f`. These
  two do not use `ψ`.
* `solve_cx`, `both_exist`: `φ` and `ψ` exist for every `f` whose derivatives grow at most exponentially.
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

/-- **The two-sided bound on the whole space**, at every friction `γ > 0`. -/
theorem two_sided (T : Target U s η lam) (γ0 : 0 < γ) (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (e : ∀ z, gen s γ φ z = f z.1 - c) (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => ψ z.1)
    (l : ∀ x, OverStep.gen s ψ x = f x - c) :
    ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) ≤ ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ∧
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
      ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) + (∫ x, hs2 ψ x ∂(volume.tilted fun x => -U x)) / γ ^ 2 ∧
    ∫ x, hs2 ψ x ∂(volume.tilted fun x => -U x) ≤
      ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) -
        η * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) ∧
    ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) ≤
      (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x)) / lam := by
  obtain ⟨P, scs, ps, cs⟩ := setting T
  obtain ⟨a, b⟩ := DuoBound.two_sided quadN P scs ps γ0 h e t l
  have k1 := boch_low (H := fun x => -fderiv ℝ s x) quadN P scs ps
    (fun x => by rw [neg_neg]; exact (cs.differentiable (by simp)).differentiableAt.hasFDerivAt) cs
    (η := η) (fun x w => by simpa using T.hess x w) t
  have k2 := grad_le quadN P scs ps T.pos (fun g hg => (T.poinc g hg).trans_eq (by rw [div_eq_inv_mul])) t
  simp only [l] at k1 k2
  rw [mean_right T t l]
  exact ⟨a, b, by linarith, k2.trans_eq (by rw [div_eq_inv_mul])⟩

/-- **The two-sided bound with the variance of `f`.** -/
theorem two_sided_var (T : Target U s η lam) (γ0 : 0 < γ) (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (e : ∀ z, gen s γ φ z = f z.1 - c) (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => ψ z.1)
    (l : ∀ x, OverStep.gen s ψ x = f x - c) :
    ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) ≤ ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ∧
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤ ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) +
      (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) -
        η * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x)) / γ ^ 2 := by
  obtain ⟨a, b, d, -⟩ := two_sided T γ0 h e t l
  exact ⟨a, b.trans (by gcongr)⟩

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

/-- **The lower bound for every function in the class**, without the solution `ψ`. -/
theorem low_all (T : Target U s η lam) (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (e : ∀ z, gen s γ φ z = f z.1 - c)
    {u : E → ℝ} (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => u z.1) :
    (∫ x, (f x - c) * u x ∂(volume.tilted fun x => -U x)) ^ 2 ≤
      (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) *
        ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂(volume.tilted fun x => -U x) := by
  obtain ⟨P, scs, ps, -⟩ := setting T
  exact low_bound quadN P scs ps h e t

/-- **An explicit lower bound.** `(Var f)² ≤ E |∇_v φ|² E_π |∇f|²` at every friction. -/
theorem var_low (T : Target U s η lam) (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (e : ∀ z, gen s γ φ z = f z.1 - c)
    (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1) :
    (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x)) ^ 2 ≤
      (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) *
        ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(volume.tilted fun x => -U x) := by
  obtain ⟨P, scs, ps, -⟩ := setting T
  have := P.prob
  have V0 := (quadN (E := E)).nonneg
  have mf := int1 P t.1
  have cf : ∫ y, f y ∂(volume.tilted fun x => -U x) = c := by
    have m := mean_gen quadN P scs h γ
    simp only [e] at m
    rw [mean_fst P fun x => f x - c, integral_sub mf (integrable_const _)] at m
    simp only [integral_const, probReal_univ, one_smul] at m; linarith
  have k := low_all T h e t
  have i1 : Integrable (fun x => (f x - c) * f x) (volume.tilted fun x => -U x) :=
    int1 P (F := fun x => (f x - c) * f x) (SC_mul V0 (t.1.add (SC.const V0 (-c))) t.1)
  have q : ∫ x, (f x - c) * f x ∂(volume.tilted fun x => -U x) = ∫ x, (f x - c) ^ 2 ∂(volume.tilted fun x => -U x) := by
    have i2 : Integrable (fun x => (f x - c) * c) (volume.tilted fun x => -U x) := (mf.sub (integrable_const c)).mul_const c
    have r : ∀ x, (f x - c) ^ 2 = (f x - c) * f x - (f x - c) * c := fun x => by ring
    simp only [r]
    rw [integral_sub i1 i2, integral_mul_const, integral_sub mf (integrable_const _), cf]
    simp
  rw [cf, ← q]; exact k

/-- **The Poisson equation of overdamped Langevin dynamics** has a solution in the class for every `f` whose derivatives grow at most
exponentially. -/
theorem solve_cx (T : Target U s η lam) (hf : Cx f) :
    ∃ ψ : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => ψ z.1) ∧
      ∀ x, OverStep.gen s ψ x = f x - ∫ y, f y ∂(volume.tilted fun x => -U x) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨S0, gw⟩ := force_growth hs
  obtain ⟨ψ, a, cψ, e⟩ := OverLimit.poisson hs (fun θ₀ h0 => OverDrift.drift_exists S0 α0 (le_max_right ζ 0) (norm_nonneg (s 0)) gw
    (fun x => by have := inw x; have := le_max_left ζ 0; linarith) h0) hf
  exact ⟨ψ, test_cx cψ, fun x => by rw [mean_right T (test_cx cψ) e, e]⟩

/-- **Both Poisson equations have solutions** in the class at every friction, for every `f` whose derivatives grow at most
exponentially. So the hypotheses of `two_sided` hold for these functions. -/
theorem both_exist (T : Target U s η lam) (γ0 : 0 < γ) (hf : Cx f) :
    (∃ φ : E × E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧
      ∀ z, gen s γ φ z = f z.1 - ∫ y, f y ∂(volume.tilted fun x => -U x)) ∧
    ∃ ψ : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => ψ z.1) ∧
      ∀ x, OverStep.gen s ψ x = f x - ∫ y, f y ∂(volume.tilted fun x => -U x) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  have P := (setting T).1
  obtain ⟨φ, t, e⟩ := MinibatchInstances.poisson_space γ0 T.smooth T.grad hs α0 inw _ (test_cx hf)
  exact ⟨⟨φ, t, fun z => by rw [e, mean_fst P f]⟩, solve_cx T hf⟩

end RTS.DuoSpace
