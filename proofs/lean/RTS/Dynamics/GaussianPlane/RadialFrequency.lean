import RTS.Dynamics.Flow.BouguerInvariant
import RTS.Basics.Analysis.PartialDerivatives
import RTS.Basics.Gaussian.ReferenceSamplerLaws
import RTS.Dynamics.PolarGaussian.GaussianPolarStart

/-!
# The radial frequency (paper: `prop:radial-freq`)

`linearization`, `solution`: near the circular orbit the radius oscillates with the frequency `√(2c)`.
`absCont`: the standard Gaussian law is absolutely continuous.
-/

open Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.RadialFreq

variable {c : ℝ}

/-- `prop:radial-freq`: the partial derivatives of the reduced field `(2q, 1 - c (R - q²))` at the
circular orbit `(1/c, 0)`. -/
theorem linearization (hc : c ≠ 0) :
    D2 (fun z => 2 * z.2) 0 2 (1 / c, 0) ∧ D2 (fun z => 1 - c * (z.1 - z.2 ^ 2)) (-c) 0 (1 / c, 0) := by
  constructor
  · exact ((D2.const 2).mul D2.snd).cg (by simp) (by simp)
  · have h2 : D2 (fun z => z.2 ^ 2) 0 0 (1 / c, 0) :=
      (D2.comp (f := fun w => w.2) (φ := fun x => x ^ 2) (hasDerivAt_pow 2 _) D2.snd).cg (by simp) (by simp)
    exact ((D2.const 1).sub ((D2.const c).mul (D2.fst.sub h2))).cg (by simp) (by simp)

/-- Every solution of the linearized equations has the frequency `√(2c)`. -/
theorem solution (hc : 0 < c) {y p : ℝ → ℝ} (hy : ∀ t, HasDerivAt y (2 * p t) t)
    (hp : ∀ t, HasDerivAt p (-c * y t) t) (t : ℝ) :
    y t = y 0 * cos (√(2 * c) * t) + 2 * p 0 / √(2 * c) * sin (√(2 * c) * t) := by
  set w := √(2 * c)
  have w2 : w ^ 2 = 2 * c := sq_sqrt (by linarith)
  have w0 : w ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  -- two conserved combinations
  have lin : ∀ t, HasDerivAt (fun t => w * t) w t := fun t => by
    simpa using (hasDerivAt_id' t).const_mul w
  have dc : ∀ t, HasDerivAt (fun t => cos (w * t)) (-(w * sin (w * t))) t := fun t =>
    ((hasDerivAt_cos _).comp t (lin t)).congr_deriv (by ring)
  have ds : ∀ t, HasDerivAt (fun t => sin (w * t)) (w * cos (w * t)) t := fun t =>
    ((hasDerivAt_sin _).comp t (lin t)).congr_deriv (by ring)
  have a : ∀ t, HasDerivAt (fun t => y t * cos (w * t) - 2 * p t / w * sin (w * t)) 0 t := fun t => by
    refine (((hy t).mul (dc t)).sub ((((hp t).const_mul 2).div_const w).mul (ds t))).congr_deriv ?_
    field_simp; linear_combination (-(y t) * sin (w * t)) * w2
  have b : ∀ t, HasDerivAt (fun t => y t * sin (w * t) + 2 * p t / w * cos (w * t)) 0 t := fun t => by
    refine (((hy t).mul (ds t)).add ((((hp t).const_mul 2).div_const w).mul (dc t))).congr_deriv ?_
    field_simp; linear_combination (y t * cos (w * t)) * w2
  have a' := is_const_of_deriv_eq_zero (fun t => (a t).differentiableAt) (fun t => (a t).deriv) t 0
  have b' := is_const_of_deriv_eq_zero (fun t => (b t).differentiableAt) (fun t => (b t).deriv) t 0
  simp only [mul_zero, cos_zero, sin_zero, mul_one, sub_zero, add_zero, zero_add] at a' b'
  have hsc := sin_sq_add_cos_sq (w * t)
  linear_combination cos (w * t) * a' + sin (w * t) * b' - y t * hsc

section hmc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem absCont [FiniteDimensional ℝ E] : stdGaussian E ≪ (volume : Measure E) := by
  rw [← GaussianStart.withDensity_L0]; exact withDensity_absolutelyContinuous _ _

end hmc

end RTS.RadialFreq
