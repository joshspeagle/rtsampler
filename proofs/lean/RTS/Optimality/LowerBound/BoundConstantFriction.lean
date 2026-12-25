import RTS.Optimality.LowerBound.BoundMatchesCost

/-!
# The constant of the lower bound at every friction (paper: `prop:optimal-constant`(ii))

`OptAll.every_friction` is about covariances of errors with finitely many values. Here `Σ(x)` is any covariance of the class `OptField.Cov`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.OptConst

open StepExpansion StepSplitting ExplGrad DuoMatrix InfoValue OptField
open CutSharp (BD)
open OverDeriv (Cx)
open GrowExpand (Nz)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {U f : E → ℝ} {s : E → E} {S P : E → E →L[ℝ] E} {g₀ Λ : ℝ}

/-- **No friction gives a smaller constant.** `φ` solves the kinetic Poisson equation with the friction matrix `γr + γn Σ(x)`. The mean of
`∇_v φ · (γr + γn Σ) ∇_v φ` is at least `γn` times the constant of the information bound. -/
theorem friction (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) {γr γn : ℝ} (g1 : 0 ≤ γr) (g2 : 0 < γn) {φ : E × E → ℝ} {c : ℝ}
    (t : Test (Nz : E × E → ℝ) {0} φ) (e : ∀ z, genM s (fun x => γr • ContinuousLinearMap.id ℝ E + γn • S x) φ z = f z.1 - c) :
    γn * val U f P ≤ ∫ z, ⟪gv φ z, (γr • ContinuousLinearMap.id ℝ E + γn • S z.1) (gv φ z)⟫ ∂(volume.tilted fun x => -U x).prod (stdGaussian E) := by
  have V0 : ∀ z : E × E, 0 ≤ Nz z := (ExplSize.quadN (E := E)).nonneg
  have bG : BD fun x => γr • ContinuousLinearMap.id ℝ E + γn • S x := (BD.const _).add (C.bS.smul γn)
  have k := le_energy T C hf (BlkAlgo.SC_bd bG) t e
  have sv := SC_gv V0 t.1
  have i1 : Integrable (fun z : E × E => ⟪gv φ z, S z.1 (gv φ z)⟫) ((volume.tilted fun x => -U x).prod (stdGaussian E)) :=
    T.prd.int _ (ExplGrad.SC_inner V0 sv (SC.app (BlkAlgo.SC_bd C.bS) sv))
  have i2 : Integrable (fun z : E × E => ⟪gv φ z, (γr • ContinuousLinearMap.id ℝ E + γn • S z.1) (gv φ z)⟫)
      ((volume.tilted fun x => -U x).prod (stdGaussian E)) := T.prd.int _ (ExplGrad.SC_inner V0 sv (SC.app (BlkAlgo.SC_bd bG) sv))
  refine (mul_le_mul_of_nonneg_left k g2.le).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (i1.const_mul γn) i2 fun z => ?_
  simp only [_root_.add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have : 0 ≤ γr * ‖gv φ z‖ ^ 2 := by positivity
  linarith

/-- The constant is finite: the quotients in its definition are bounded. -/
theorem bdd (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) :
    BddAbove {v | ∃ ψ : E → ℝ, CS ψ ∧ 0 < frm U P ψ ψ ∧ v = cov[f, ψ; volume.tilted fun x => -U x] ^ 2 / frm U P ψ ψ} := by
  obtain ⟨K, _, h⟩ := cov_bdd T C hf
  refine ⟨K, ?_⟩
  rintro v ⟨ψ, hψ, p, rfl⟩
  exact (div_le_iff₀ p).2 (h ψ hψ)

end RTS.OptConst
