import RTS.Bias.RandomLength.MixedSchemeEnergy
import RTS.Bias.NoisyChain.NoiseTempers
import RTS.Bias.SmallArcs.SmallArcBias

/-!
# The Poisson equation for the mean of several schemes (paper: `prop:random-scheme`)

* `pot_mean`: the mean of the solutions solves the equation with the mean of the sources.
* `dk`, `coin`: DKD with probability `p` and KDK with probability `1 - p`.
* `src_gauss`: on the Gaussian the source of a scheme is `12 β₂` times that of DKD.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.MixtBias

open FlowSteps hiding Pot
open Sampler FlowMap ShadowThm ShadowDensity ShadowWord ShadowGauss BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain
  BiasTame BiasSource BiasErgodic BiasPot BiasClean BiasDrift BiasGauss BiasExp GaussianStart MixtWord MixtLimit
open BiasNoise (Pot)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {L : E → ℝ} {l : J → List Sub} {m b M Γ γ : ℝ}

section general

variable [Nontrivial E] (P : Measure J) [IsProbabilityMeasure P]

/-- A solution is integrable against every test function. -/
theorem pot_int (h : Tame L m b M Γ γ) {S lam : ℝ} {q a : E → ℝ} (ha : Pot L S lam q a) {f : E → ℝ} (mf : Measurable f)
    (hf : ∀ x, |f x| ≤ wt lam x) :
    Integrable a (pos L) ∧ Integrable (fun x => a x * f x) (pos L) := by
  obtain ⟨A, hA⟩ := ha.bd
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA 0)) (wt_pos _ _)
  refine ⟨((wt_int h lam).const_mul A).mono' ha.cont.aestronglyMeasurable (.of_forall hA), ?_⟩
  refine ((h.expint (2 * lam)).const_mul A).mono' (ha.cont.measurable.mul mf).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |a x| * |f x| ≤ (A * wt lam x) * wt lam x := mul_le_mul (hA x) (hf x) (abs_nonneg _) (mul_nonneg A0 (wt_pos _ _).le)
    _ = A * exp (2 * lam * ‖x‖) := by rw [mul_assoc]; simp only [wt]; rw [← exp_add]; congr 2; ring

/-- The mean of the solutions solves the equation with the mean of the sources. -/
theorem pot_mean (h : Tame L m b M Γ γ) {S lam : ℝ} (l0 : 0 < lam) {q a : J → E → ℝ} (ha : ∀ j, Pot L S lam (q j) (a j)) :
    Pot L S lam (fun x => ∑ j, P.real {j} * q j x) fun x => ∑ j, P.real {j} * a j x := by
  choose A hA using fun j => (ha j).bd
  refine ⟨continuous_finsetSum _ fun j _ => continuous_const.mul (ha j).cont, ⟨∑ j, P.real {j} * A j, fun x => ?_⟩,
      fun x => ?_, ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_nonneg measureReal_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA j x) measureReal_nonneg
  · have mm : Measurable fun x => ∑ j, P.real {j} * a j x :=
        (continuous_finsetSum _ fun j _ => continuous_const.mul (ha j).cont).measurable
    have c : ∀ j, Continuous fun u : Dir E => a j (fl L S (x, u)).1 := fun j =>
      (ha j).cont.comp (continuous_fst.comp ((cont_fl h S).comp (Continuous.prodMk_right x)))
    have i : ∀ j, Integrable (fun u : Dir E => a j (fl L S (x, u)).1) (unif E) := fun j => by
      obtain ⟨N, hN⟩ := (isCompact_univ (X := Dir E)).exists_bound_of_continuousOn (c j).continuousOn
      exact Integrable.of_bound (c j).aestronglyMeasurable N (.of_forall fun u => hN u (mem_univ u))
    rw [int_Pk h S mm x, integral_finsetSum _ fun j _ => (i j).const_mul _, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, ← mul_sub, ← int_Pk h S (ha j).cont.measurable x, (ha j).eq x]
  · have i : ∀ j, Integrable (a j) (pos L) :=
        fun j => (pot_int h (ha j) measurable_const (f := fun _ => 0) (fun x => by simpa using (wt_pos lam x).le)).1
    rw [integral_finsetSum _ fun j _ => (i j).const_mul _]
    exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, (ha j).mean, mul_zero]

end general

/-! ### DKD or KDK -/

/-- DKD for `true` and KDK for `false`. -/
noncomputable def dk (c : Bool) : List Sub := if c then DKD 1 else KDK 1

/-- The law of a coin that shows `true` with probability `p`. -/
noncomputable def coin (p : ℝ) : Measure Bool := ENNReal.ofReal p • dirac true + ENNReal.ofReal (1 - p) • dirac false

theorem coin_prob {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : IsProbabilityMeasure (coin p) := by
  constructor
  simp only [coin, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add p0 (by linarith)]; simp

theorem coin_true {p : ℝ} (p0 : 0 ≤ p) : (coin p).real {true} = p ∧ (p ≤ 1 → (coin p).real {false} = 1 - p) := by
  constructor
  · simp [coin, Measure.real, ENNReal.toReal_ofReal p0]
  · intro p1
    simp [coin, Measure.real, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]

/-- On the Gaussian the source of a scheme is `12 β₂` times that of DKD. -/
theorem src_gauss (l : List Sub) (S : ℝ) (x : E) : src (L0 : E → ℝ) l S x = 12 * beta l * src L0 (DKD 1) S x := by
  have e : ∀ z : Phase E, ph (L0 : E → ℝ) l z = 12 * beta l * ph L0 (DKD 1) z + (alpha l + beta l / 2) := fun z => by
    rw [ph, ph, CleanSeries.phiW_eq, CleanSeries.phiW_eq, const_DKD.1, const_DKD.2]; ring
  rw [src, src, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [e]; ring

end RTS.MixtBias
