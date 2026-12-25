import RTS.Paper.Thermostat.Algorithm

/-!
# The posterior and the estimates of the score

The definitions of `sec:heating` that the theorems on the bias, on many data and on the cost share.

There are `N` observations and `D` parameters `x`. The posterior density is proportional to `e^{-L(x)}` with `L = ∑_i L_i`, where `L_i` is
the negative log likelihood of observation `i` plus the share `1/N` of the negative log prior. The estimate of the score `-∇L(x)` from the
observation `i` is `-N ∇L_i(x)`.

**Notation.** The observations are the elements of a finite set `ι`, so `N` is `Fintype.card ι`. The parameters `x` belong to a Euclidean
space `E`.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- **The functions `L_i`.** The negative log likelihood `ℓ i` of the observation `i` plus the share `1/N` of the negative log prior
`R`. -/
noncomputable def withPrior (ℓ : ι → E → ℝ) (R : E → ℝ) (i : ι) (x : E) : ℝ := ℓ i x + R x / Fintype.card ι

/-- The function `L = L_1 + … + L_N`. -/
noncomputable def total (loss : ι → E → ℝ) (x : E) : ℝ := ∑ i, loss i x

variable [FiniteDimensional ℝ E]

/-- The estimate `-N ∇L_i(x)` of the score from the observation `i`. -/
noncomputable def dataScore (loss : ι → E → ℝ) (i : ι) (x : E) : E := -(Fintype.card ι : ℝ) • gradient (loss i) x

/-- **The posterior** with a density proportional to `e^{-L}`. -/
noncomputable def posterior [MeasurableSpace E] [BorelSpace E] (L : E → ℝ) : Measure E := volume.tilted fun x => -L x

end Definitions

section Lemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem total_withPrior [Nonempty ι] (ℓ : ι → E → ℝ) (R : E → ℝ) (x : E) : total (withPrior ℓ R) x = ∑ i, ℓ i x + R x := by
  have n0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [total, withPrior, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  congr 1; field_simp

variable [FiniteDimensional ℝ E]

/-- A constant that is added to `L` does not change the posterior. -/
theorem posterior_const_add [MeasurableSpace E] [BorelSpace E] (c : ℝ) (L : E → ℝ) : posterior (fun x => c + L x) = posterior L := by
  have e : ∀ x, exp (-(c + L x)) = exp (-c) * exp (-L x) := fun x => by rw [← exp_add]; congr 1; ring
  have c0 : exp (-c) ≠ 0 := (exp_pos _).ne'
  unfold posterior Measure.tilted
  congr 1
  funext x
  simp only [e, integral_const_mul]
  rw [mul_div_mul_left _ _ c0]

theorem gradient_total {loss : ι → E → ℝ} (h : ∀ i, ContDiff ℝ 1 (loss i)) (x : E) :
    gradient (total loss) x = ∑ i, gradient (loss i) x := by
  have : fderiv ℝ (total loss) x = ∑ i, fderiv ℝ (loss i) x :=
    fderiv_fun_sum fun i _ => ((h i).differentiable (by norm_num)).differentiableAt
  simp only [gradient, this, map_sum]

theorem gradient_continuous {f : E → ℝ} (h : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (h.continuous_fderiv (by norm_num))

/-- The estimate of the score from the observation `i`, written with its negative log likelihood and the negative log prior. -/
theorem dataScore_withPrior [Nonempty ι] {ℓ : ι → E → ℝ} {R : E → ℝ} (hℓ : ∀ i, Differentiable ℝ (ℓ i)) (hR : Differentiable ℝ R)
    (i : ι) (x : E) : dataScore (withPrior ℓ R) i x = -gradient R x - (Fintype.card ι : ℝ) • gradient (ℓ i) x := by
  have n0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have g : HasGradientAt (withPrior ℓ R i) (gradient (ℓ i) x + (Fintype.card ι : ℝ)⁻¹ • gradient R x) x := by
    have a := ((hℓ i) x).hasGradientAt.hasFDerivAt
    have b := (hR x).hasGradientAt.hasFDerivAt.const_mul (Fintype.card ι : ℝ)⁻¹
    have c := a.add b
    refine HasGradientAt.congr_of_eventuallyEq (f := fun y => ℓ i y + (Fintype.card ι : ℝ)⁻¹ * R y) ?_ (.of_forall fun y => ?_)
    · rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul]; exact c
    · change ℓ i y + R y / Fintype.card ι = _; rw [div_eq_inv_mul]
  rw [dataScore, g.gradient, smul_add, smul_smul, neg_mul, mul_inv_cancel₀ n0, neg_smul, neg_smul, one_smul]
  abel

end Lemmas

end RTS.Paper.Thermostat
