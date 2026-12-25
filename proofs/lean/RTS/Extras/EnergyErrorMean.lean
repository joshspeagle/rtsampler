import Mathlib

/-!
# Mean energy error of a bijection (paper: `thm:jacobian`(iii))

`E e^{-W} = 1` needs only the change of variables, no reversal pairing. The mean of `W` is stated as the
comparison of the means of its positive and negative parts, since `E W` may be infinite.
-/

open MeasureTheory Real
open scoped ENNReal

namespace RTS.EnergyMean

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `E e^{-W} = 1` for a map with Jacobian `J > 0` and `W = -log (ρ(Ψ z) J(z) / ρ(z))`. -/
theorem exp_W {μ : Measure Ω} {Ψ : Ω → Ω} {ρ J : Ω → ℝ} (mΨ : Measurable Ψ) (mρ : Measurable ρ) (mJ : Measurable J)
    (ρ0 : ∀ z, 0 < ρ z) (J0 : ∀ z, 0 < J z) (h1 : ∫⁻ z, ENNReal.ofReal (ρ z) ∂μ = 1)
    (cov : ∀ f : Ω → ℝ≥0∞, Measurable f → ∫⁻ z, f (Ψ z) * ENNReal.ofReal (J z) ∂μ = ∫⁻ z, f z ∂μ) :
    ∫⁻ z, ENNReal.ofReal (exp (-(-log (ρ (Ψ z) * J z / ρ z)))) ∂(μ.withDensity fun z => ENNReal.ofReal (ρ z)) = 1 := by
  have m1 : Measurable fun z => ENNReal.ofReal (exp (-(-log (ρ (Ψ z) * J z / ρ z)))) :=
    (((((mρ.comp mΨ).mul mJ).div mρ).log.neg.neg).exp).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ mρ.ennreal_ofReal m1, ← h1, ← cov _ mρ.ennreal_ofReal]
  refine lintegral_congr fun z => ?_
  have p : 0 < ρ (Ψ z) * J z / ρ z := div_pos (mul_pos (ρ0 _) (J0 _)) (ρ0 _)
  rw [Pi.mul_apply, neg_neg, exp_log p, ← ENNReal.ofReal_mul (ρ0 z).le, ← ENNReal.ofReal_mul (ρ0 _).le,
    mul_div_cancel₀ _ (ρ0 z).ne']

/-- `E W ∈ [0, ∞]`, with `E W = 0` exactly when `W = 0` almost everywhere. -/
theorem mean_W {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (mW : Measurable W)
    (h : ∫⁻ z, ENNReal.ofReal (exp (-W z)) ∂P = 1) :
    ∫⁻ z, ENNReal.ofReal (-W z) ∂P ≤ 1 ∧ ∫⁻ z, ENNReal.ofReal (-W z) ∂P ≤ ∫⁻ z, ENNReal.ofReal (W z) ∂P ∧
      (∫⁻ z, ENNReal.ofReal (W z) ∂P = ∫⁻ z, ENNReal.ofReal (-W z) ∂P ↔ W =ᵐ[P] 0) := by
  have ph : ∀ x : ℝ, 0 ≤ exp (-x) - 1 + x := fun x => by linarith [add_one_le_exp (-x)]
  have pt : ∀ z, ENNReal.ofReal (exp (-W z)) + ENNReal.ofReal (W z) =
      1 + (ENNReal.ofReal (-W z) + ENNReal.ofReal (exp (-W z) - 1 + W z)) := fun z => by
    rcases le_total 0 (W z) with h0 | h0
    · rw [ENNReal.ofReal_of_nonpos (by linarith : -W z ≤ 0), zero_add, ← ENNReal.ofReal_add (exp_pos _).le h0,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (ph _)]
      congr 1; ring
    · rw [ENNReal.ofReal_of_nonpos h0, add_zero, ← ENNReal.ofReal_add (by linarith) (ph _), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (add_nonneg (by linarith) (ph _))]
      congr 1; ring
  have n1 : ∫⁻ z, ENNReal.ofReal (-W z) ∂P ≤ 1 := by
    rw [← h]; exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (-W z)])
  have sum : ∫⁻ z, ENNReal.ofReal (W z) ∂P = ∫⁻ z, ENNReal.ofReal (-W z) ∂P + ∫⁻ z, ENNReal.ofReal (exp (-W z) - 1 + W z) ∂P := by
    have e := lintegral_congr (μ := P) pt
    rw [lintegral_add_left (by fun_prop), h, lintegral_add_left measurable_const, lintegral_add_left (by fun_prop),
      lintegral_one, measure_univ] at e
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp e
  refine ⟨n1, by rw [sum]; exact le_self_add, ?_⟩
  have fin : ∫⁻ z, ENNReal.ofReal (-W z) ∂P ≠ ∞ := (n1.trans_lt ENNReal.one_lt_top).ne
  rw [sum]
  constructor
  · intro e
    have z0 : ∫⁻ z, ENNReal.ofReal (exp (-W z) - 1 + W z) ∂P = 0 := by
      have : ∫⁻ z, ENNReal.ofReal (-W z) ∂P + ∫⁻ z, ENNReal.ofReal (exp (-W z) - 1 + W z) ∂P =
          ∫⁻ z, ENNReal.ofReal (-W z) ∂P + 0 := by rw [e, add_zero]
      exact (ENNReal.add_right_inj fin).mp this
    rw [lintegral_eq_zero_iff (by fun_prop)] at z0
    filter_upwards [z0] with z hz
    have hz : exp (-W z) - 1 + W z ≤ 0 := ENNReal.ofReal_eq_zero.mp hz
    by_contra hne
    have := add_one_lt_exp (neg_ne_zero.mpr hne)
    linarith
  · intro e
    have : ∫⁻ z, ENNReal.ofReal (exp (-W z) - 1 + W z) ∂P = 0 := by
      rw [lintegral_eq_zero_iff (by fun_prop)]
      filter_upwards [e] with z hz
      rw [hz]; simp
    rw [this, add_zero]

end RTS.EnergyMean
