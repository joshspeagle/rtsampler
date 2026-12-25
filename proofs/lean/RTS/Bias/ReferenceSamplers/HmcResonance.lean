import RTS.Basics.Gaussian.ReferenceSamplerLaws

/-!
# HMC at resonance from any start (paper: `thm:hmc`, last statement)
-/

open MeasureTheory ProbabilityTheory Real Finset

local notation "⟪" x ", " y "⟫" => inner ℝ x y

namespace RTS.Resonance

open Reference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem memLp_std (e : E) : MemLp (fun x : E => ⟪e, x⟫) 2 (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).const_inner e

/-- The variance along `e` of one step of the linear chain. -/
theorem var_arStep (a c : ℝ) (μ : Measure E) [IsProbabilityMeasure μ] (e : E) (h : MemLp (fun x : E => ⟪e, x⟫) 2 μ) :
    MemLp (fun x : E => ⟪e, x⟫) 2 (arStep a c μ) ∧
      Var[fun x : E => ⟪e, x⟫; arStep a c μ] = a ^ 2 * Var[fun x : E => ⟪e, x⟫; μ] + c ^ 2 * ‖e‖ ^ 2 := by
  have hv : Var[fun x : E => ⟪e, x⟫; stdGaussian E] = ‖e‖ ^ 2 := by
    have := variance_dual_stdGaussian (innerSL ℝ e)
    rwa [innerSL_apply_norm] at this
  have m1 : MemLp (fun p : E × E => a * ⟪e, p.1⟫) 2 (μ.prod (stdGaussian E)) :=
    (h.comp_measurePreserving measurePreserving_fst).const_mul a
  have m2 : MemLp (fun p : E × E => c * ⟪e, p.2⟫) 2 (μ.prod (stdGaussian E)) :=
    ((memLp_std e).comp_measurePreserving measurePreserving_snd).const_mul c
  have me : Measurable fun p : E × E => a • p.1 + c • p.2 := by fun_prop
  have mi : Measurable fun x : E => ⟪e, x⟫ := by fun_prop
  have ec : (fun x : E => ⟪e, x⟫) ∘ (fun p : E × E => a • p.1 + c • p.2) = (fun p : E × E => a * ⟪e, p.1⟫) + fun p => c * ⟪e, p.2⟫ := by
    funext p; simp [inner_add_right, inner_smul_right]
  constructor
  · rw [arStep, memLp_map_measure_iff mi.aestronglyMeasurable me.aemeasurable, ec]
    exact m1.add m2
  · rw [arStep, variance_map mi.aemeasurable me.aemeasurable, ec]
    have ind : IndepFun (fun p : E × E => a * ⟪e, p.1⟫) (fun p : E × E => c * ⟪e, p.2⟫) (μ.prod (stdGaussian E)) :=
      (indepFun_prod (μ := μ) (ν := stdGaussian E) (X := fun x => a * ⟪e, x⟫) (Y := fun x => c * ⟪e, x⟫) (by fun_prop) (by fun_prop))
    rw [ind.variance_add m1 m2, variance_const_mul, variance_const_mul]
    have q1 := (measurePreserving_fst (μ := μ) (ν := stdGaussian E)).variance_fun_comp (f := fun x : E => ⟪e, x⟫) (by fun_prop)
    have q2 := (measurePreserving_snd (μ := μ) (ν := stdGaussian E)).variance_fun_comp (f := fun x : E => ⟪e, x⟫) (by fun_prop)
    rw [q1, q2, hv]

/-- `thm:hmc` at `sin Θ = 0`: from any start with finite second moment the endpoint variance along any direction grows by
the same amount `σ² h² K / 2` in every trajectory. -/
theorem linear_growth {h φ χ : ℝ} (hs : sin (φ / 2) = h / 2) (hc : cos (φ / 2) = χ) (hφ : sin φ ≠ 0) (σ : ℝ)
    (K : ℕ) (hΘ : sin (K * φ) = 0) (μ : Measure E) [IsProbabilityMeasure μ] {e : E} (he : ‖e‖ = 1)
    (hμ : MemLp (fun x : E => ⟪e, x⟫) 2 μ) (n : ℕ) :
    Var[fun x : E => ⟪e, x⟫; (hmcStep h σ K)^[n] μ] = Var[fun x : E => ⟪e, x⟫; μ] + n * (σ ^ 2 * h ^ 2 * K / 2) := by
  have hS : ∑ k ∈ range K, sin ((K - k - 1 / 2 : ℝ) * φ) ^ 2 = K / 2 := by
    have := sum_sin_sq φ K
    rw [sin_two_mul, hΘ] at this
    refine mul_left_cancel₀ (mul_ne_zero four_ne_zero hφ) ?_
    linarith
  have hcos : cos (K * φ) ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq (K * φ)]
  have key : ∀ n : ℕ, IsProbabilityMeasure ((hmcStep h σ K)^[n] μ) ∧ MemLp (fun x : E => ⟪e, x⟫) 2 ((hmcStep h σ K)^[n] μ) ∧
      Var[fun x : E => ⟪e, x⟫; (hmcStep h σ K)^[n] μ] = Var[fun x : E => ⟪e, x⟫; μ] + n * (σ ^ 2 * h ^ 2 * K / 2) := by
    intro n
    induction n with
    | zero => exact ⟨inferInstanceAs (IsProbabilityMeasure μ), hμ, by simp⟩
    | succ n ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      rw [Function.iterate_succ_apply', hmcStep_eq hs hc σ K (c := √((σ * h) ^ 2 * (K / 2))) (by
        rw [sq_sqrt (by positivity), hS, hΘ]; ring)]
      obtain ⟨j1, j2⟩ := var_arStep (cos (K * φ)) √((σ * h) ^ 2 * (K / 2)) _ e i2
      refine ⟨inferInstance, j1, ?_⟩
      rw [j2, i3, hcos, sq_sqrt (by positivity), he]; push_cast; ring
  exact (key n).2.2

end RTS.Resonance
