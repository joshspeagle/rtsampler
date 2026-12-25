import RTS.Cost.Sghmc.SghmcMoments
import RTS.Directional.OtherKicks.SmallStepLaw

/-!
# SGHMC has exactly one stationary law at small steps (paper on the ray tracer, online appendix: `prop:f-sghmc`(i))

`SghmcMoments.midpoint_variance` gives the variance of the midpoints in every stationary law with finite second moments. This file shows that such laws
exist, for every law of the errors with mean zero and the covariance matrix `I`.

* `step_near`: one step moves the difference `w` of two states with the same errors along the linear dynamics with friction, up to a vector of length
  `h² |w|`.
* `one_law`: for all small steps there is exactly one stationary law, and its second moments are finite. The size `σ` of the errors may depend on the
  step size.
* `balanced_law`: if the friction balances the errors, `γ = σ² h / 2`, then the variance of every coordinate at the midpoints is one in this law.
-/

open MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.SghmcCost

open CoordPath (Stat)
open OtherKicks (flow)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ}

theorem one_eval (x : E) : (1 : E →L[ℝ] E) x = x := rfl

/-- **SGHMC and the linear dynamics with friction.** -/
theorem step_near (h γ σ : ℝ) (m : E) (z z' : E × E) (ζ : E) :
    ‖step h γ σ m (z, ζ) - step h γ σ m (z', ζ) - ((z - z') + h • flow (1 : E →L[ℝ] E) γ (z - z'))‖ ≤ h ^ 2 * ‖z - z'‖ := by
  have e : step h γ σ m (z, ζ) - step h γ σ m (z', ζ) - ((z - z') + h • flow (1 : E →L[ℝ] E) γ (z - z')) =
      (0, -(h ^ 2 • (z.2 - z'.2))) := by
    refine Prod.ext ?_ ?_
    · simp only [step, flow, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.snd_sub]
      module
    · simp only [step, flow, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, Prod.fst_sub, one_eval]
      module
  rw [e]
  refine max_le ?_ ?_
  · change ‖(0 : E)‖ ≤ _
    rw [norm_zero]; positivity
  · change ‖-(h ^ 2 • (z.2 - z'.2))‖ ≤ _
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg h)]
    exact mul_le_mul_of_nonneg_left (norm_snd_le (z - z')) (sq_nonneg h)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E}

/-- A step from the state `(m, 0)` has finite second moments. -/
theorem noise_memLp (hν : Errors ν) (h γ σ : ℝ) (m : E) : MemLp (fun ζ : E => step h γ σ m ((m, 0), ζ)) 2 ν := by
  have := hν.prob
  have e : (fun ζ : E => step h γ σ m ((m, 0), ζ)) = fun ζ => ((m, 0) : E × E) + ((h * σ) • ContinuousLinearMap.inr ℝ E E) ζ := by
    funext ζ
    refine Prod.ext ?_ ?_
    · simp [step]
    · simp [step, mul_smul]
  rw [e]
  exact (memLp_const _).add (((h * σ) • ContinuousLinearMap.inr ℝ E E).comp_memLp' hν.square)

/-- **SGHMC has exactly one stationary law at small steps**, and its second moments are finite. The target is `N(m, I)`, the friction `γ > 0` is fixed,
and the errors are `σ ζ`, where `ζ` has any law with mean zero and the covariance matrix `I`. Their size `σ` may depend on the step size. -/
theorem one_law (hγ : 0 < γ) (hν : Errors ν) (m : E) (σ : ℝ → ℝ) : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∃ μ : Measure (E × E),
    IsProbabilityMeasure μ ∧ Stat (step h γ (σ h) m) ν μ ∧ MemLp (fun z => z) 2 μ ∧
      ∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Stat (step h γ (σ h) m) ν μ' → μ' = μ := by
  have := hν.prob
  refine OtherKicks.one_law (N := ν) (H := (1 : E →L[ℝ] E)) (a := 1) (φ := fun _ _ => 0) (K := 1) (h₀ := 1)
    (Φ := fun h => step h γ (σ h) m) (fun x y => rfl) one_pos (fun x => ?_) hγ one_pos zero_le_one (fun _ _ => ⟨le_rfl, zero_le_one⟩)
    (fun _ => integrable_const _) (fun h _ _ => ?_) (fun h _ _ => step_meas h γ (σ h) m) (fun h _ _ z z' ζ => ?_) (m, 0)
    (fun h _ _ => noise_memLp hν h γ (σ h) m)
  · rw [one_eval, real_inner_self_eq_norm_sq, one_mul]
  · simp only [integral_const, smul_zero]
    positivity
  · have s := step_near h γ (σ h) m z z' ζ
    simpa only [one_mul, add_zero] using s

/-- **A friction that balances the errors.** For the errors `σ ζ` with `σ² h / 2 = γ`, that is `σ = √(2 γ / h)`, and for all small steps the one stationary
law has the mean `m` and the variance one in every direction at the midpoints. So the hypotheses of `midpoint_variance` can hold for every law of `ζ` with
mean zero and the covariance matrix `I`. -/
theorem balanced_law (hγ : 0 < γ) (hν : Errors ν) (m : E) : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∃ μ : Measure (E × E),
    IsProbabilityMeasure μ ∧ Stat (step h γ (√(2 * γ / h)) m) ν μ ∧ MemLp (fun z => z) 2 μ ∧
      ∀ e : E, ‖e‖ = 1 → ∫ z, ⟪e, z.1 + (h / 2) • z.2⟫ ∂μ = ⟪e, m⟫ ∧ Var[fun z => ⟪e, z.1 + (h / 2) • z.2⟫; μ] = 1 := by
  obtain ⟨h₁, p, q⟩ := one_law hγ hν m fun h => √(2 * γ / h)
  refine ⟨h₁, p, fun h h0 hh => ?_⟩
  obtain ⟨μ, pm, st, mem, -⟩ := q h h0 hh
  refine ⟨μ, pm, st, mem, fun e he => ?_⟩
  obtain ⟨a, b⟩ := midpoint_variance h0 hγ hν he st mem
  refine ⟨a, b.trans ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  field_simp

end RTS.SghmcCost
