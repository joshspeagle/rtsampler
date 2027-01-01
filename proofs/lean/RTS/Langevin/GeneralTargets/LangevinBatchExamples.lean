import RTS.Langevin.GeneralTargets.ProductCoordinates
import RTS.Accuracy.Contraction.LogisticContraction
import RTS.Bias.RadialTargets.RegularTargets
/-!
# A Gaussian target and logistic regression (paper: `thm:langevin-general`)

The hypotheses of `GelMain.main` hold for the standard normal law and for the posterior of logistic regression. The constants do not contain the
dimension.

* `gauss`: the standard normal law in every dimension.
* `logTar`: logistic regression with a Gaussian prior.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GelEx
open Sampler GelScore GelRay GelRef GelRun GelMain GelCoord GrowRuns RateExample
open CostSequential (draws)

section general
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {M γ h : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- **The standard normal target.** Both chains start in equilibrium. The constant contains the friction and the length of time only. -/
theorem gauss (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {n : ℕ} (hn : n * h ≤ T₀) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (ray (fun x : E => -x) h √(2 * γ / h)) q.1 ω n) (run (ref (fun x : E => -x) γ h) (GelMain.start q) ω n))
      ∂draws (stdGaussian E) ∂((stdGaussian E).prod (unif E)).prod (stdGaussian E) ≤ ENNReal.ofReal (cst 1 γ T₀ * (1 / dd + h ^ 2)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have := main (gauss_tar (E := E)) hD g0 h0 h1 hn (κ := 1) (μ := (stdGaussian E).prod (unif E)) (by rw [gauss_law, one_smul])
  rwa [one_mul] at this

variable {ι : Type*} [Fintype ι]

/-- **Logistic regression.** The prior is normal with mean `μ₀` and precision `p`. The vector `b i` is the row `i` of the design matrix times the
sign of its label, and `Λ` is an upper bound for the eigenvalues of `∑ i, b i (b i)ᵀ`. The Lipschitz constant of the score is `p + Λ/4`. -/
theorem logTar {p Λ : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (Λ0 : 0 ≤ Λ) :
    Tar (pot p μ₀ b) (scr p μ₀ b) (p + Λ / 4) where
  grad := pot_grad p μ₀ b
  C1 := by
    unfold scr
    refine ((contDiff_id.sub contDiff_const).const_smul p).neg.add (ContDiff.sum fun i _ => ?_)
    exact ((contDiff_sigmoid.of_le le_top).comp (contDiff_const.inner ℝ contDiff_id).neg).smul contDiff_const
  M0 := by positivity
  lip x y := by rw [norm_sub_rev x y]; exact (tgt p0 μ₀ b hΛ Λ0).lip y x
  int := by
    have i := (BiasTame.expint_aux (E := E) (half_pos p0) 0).comp_sub_right μ₀
    have c : Continuous (pot p μ₀ b) := continuous_iff_continuousAt.mpr fun x => (pot_grad p μ₀ b x).continuousAt
    refine i.mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    refine exp_le_exp.mpr ?_
    have : 0 ≤ ∑ i, log (1 + exp (-⟪b i, x⟫)) := Finset.sum_nonneg fun i _ => log_nonneg (by linarith [exp_pos (-⟪b i, x⟫)])
    unfold pot; linarith

end general

end RTS.GelEx
