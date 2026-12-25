import RTS.Optimality.LowerBound.LocalMinimax

/-!
# Means under tilted targets (paper: `thm:info`)

For a law `μ` and a bounded function `ψ` let `μ_ε ∝ exp (-ε ψ) μ`. The mean of an integrable function `f` under `μ_ε` is a continuously
differentiable function of `ε` with the derivative `-Cov_{μ_ε} (f, ψ)` (`hasDerivAt_mean`, `slope_eq`). With `μ = π ∝ exp (-L)` the law
`μ_ε` is `π_ε ∝ exp (-L - ε ψ)` (`tilt_tilt`), and its score is `s - ε ∇ψ` (`score_tilt`).

The module `InfoDirection` applies the local minimax bound to these means.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal ContDiff

namespace RTS.InfoTilt

section mean
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g ψ : X → ℝ} {C : ℝ}

/-- The law `μ_ε ∝ exp (-ε ψ) μ`. -/
noncomputable def tilt (μ : Measure X) (ψ : X → ℝ) (ε : ℝ) : Measure X := μ.tilted fun x => -(ε * ψ x)

/-- The mean of `f` under `μ_ε`. -/
noncomputable def mean (μ : Measure X) (ψ f : X → ℝ) (ε : ℝ) : ℝ := ∫ x, f x ∂tilt μ ψ ε

theorem int_exp (ig : Integrable g μ) (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) (ε : ℝ) :
    Integrable (fun x => g x * exp (-(ε * ψ x))) μ := by
  refine ig.mul_bdd (c := exp (|ε| * C)) (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_eq_abs, abs_exp]
  refine exp_le_exp.mpr ?_
  calc -(ε * ψ x) ≤ |ε * ψ x| := neg_le_abs _
    _ = |ε| * |ψ x| := abs_mul _ _
    _ ≤ |ε| * C := by gcongr; exact hC x

theorem int_mul (ig : Integrable g μ) (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) : Integrable (fun x => g x * ψ x) μ :=
  ig.mul_bdd (c := C) mψ.aestronglyMeasurable (.of_forall hC)

theorem deriv_exp (ig : Integrable g μ) (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) (ε : ℝ) :
    HasDerivAt (fun ε => ∫ x, g x * exp (-(ε * ψ x)) ∂μ) (-∫ x, g x * ψ x * exp (-(ε * ψ x)) ∂μ) ε := by
  have i1 := int_exp ig mψ hC
  have i2 := int_exp (int_mul ig mψ hC) mψ hC
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun ε x => g x * exp (-(ε * ψ x)))
    (F' := fun ε x => -(g x * ψ x * exp (-(ε * ψ x)))) (bound := fun x => ‖g x * ψ x‖ * exp ((|ε| + 1) * C))
    (Metric.ball_mem_nhds ε one_pos) (.of_forall fun e => (i1 e).aestronglyMeasurable) (i1 ε) (i2 ε).neg.aestronglyMeasurable
    (.of_forall fun x e he => ?_) ((int_mul ig mψ hC).norm.mul_const _) (.of_forall fun x e _ => ?_)).2
  · rw [norm_neg, norm_mul, norm_eq_abs (exp _), abs_exp]
    gcongr
    have C0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
    have h1 : |e| ≤ |ε| + 1 := by
      have := abs_sub_abs_le_abs_sub e ε
      rw [Metric.mem_ball, Real.dist_eq] at he; linarith
    calc -(e * ψ x) ≤ |e * ψ x| := neg_le_abs _
      _ = |e| * |ψ x| := abs_mul _ _
      _ ≤ (|ε| + 1) * C := by gcongr; exact hC x
  · have h : HasDerivAt (fun e : ℝ => -(e * ψ x)) (-ψ x) e :=
      ((hasDerivAt_id e).mul_const (ψ x)).neg.congr_deriv (by simp)
    refine (h.exp.const_mul (g x)).congr_deriv ?_
    ring

variable [IsProbabilityMeasure μ]

theorem int_one (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) (ε : ℝ) : Integrable (fun x => exp (-(ε * ψ x))) μ := by
  simpa using int_exp (g := fun _ => 1) (integrable_const (1 : ℝ)) mψ hC ε

theorem norm_pos (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) (ε : ℝ) : 0 < ∫ x, exp (-(ε * ψ x)) ∂μ :=
  integral_exp_pos (int_one mψ hC ε)

theorem prob_tilt (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) (ε : ℝ) : IsProbabilityMeasure (tilt μ ψ ε) :=
  isProbabilityMeasure_tilted (int_one mψ hC ε)

theorem int_tilt (ig : Integrable g μ) (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) (ε : ℝ) : Integrable g (tilt μ ψ ε) := by
  refine (integrable_tilted_iff (int_one mψ hC ε) g).mpr ((int_exp ig mψ hC ε).congr (.of_forall fun x => ?_))
  simp [mul_comm]

omit [IsProbabilityMeasure μ] in
theorem mean_eq (ε : ℝ) : mean μ ψ g ε = (∫ x, g x * exp (-(ε * ψ x)) ∂μ) / ∫ x, exp (-(ε * ψ x)) ∂μ := by
  rw [mean, tilt, integral_tilted, ← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [smul_eq_mul]; ring

/-- The derivative of the mean of `f` under `μ_ε`. -/
noncomputable def slope (μ : Measure X) (ψ f : X → ℝ) (ε : ℝ) : ℝ :=
  -(mean μ ψ (fun x => f x * ψ x) ε - mean μ ψ f ε * mean μ ψ ψ ε)

/-- **The derivative of the mean** of an integrable function under the tilted laws. -/
theorem hasDerivAt_mean (ig : Integrable f μ) (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) (ε : ℝ) :
    HasDerivAt (mean μ ψ f) (slope μ ψ f ε) ε := by
  have h1 := deriv_exp ig mψ hC ε
  have h2 := deriv_exp (μ := μ) (g := fun _ => 1) (integrable_const (1 : ℝ)) mψ hC ε
  simp only [one_mul] at h2
  have p := (norm_pos (μ := μ) mψ hC ε).ne'
  have e : mean μ ψ f = fun ε => (∫ x, f x * exp (-(ε * ψ x)) ∂μ) / ∫ x, exp (-(ε * ψ x)) ∂μ := funext fun ε => mean_eq ε
  rw [e]
  refine (h1.div h2 p).congr_deriv ?_
  rw [slope, mean_eq, mean_eq, mean_eq]
  generalize (∫ x, f x * ψ x * exp (-(ε * ψ x)) ∂μ) = a
  generalize (∫ x, f x * exp (-(ε * ψ x)) ∂μ) = b
  generalize (∫ x, ψ x * exp (-(ε * ψ x)) ∂μ) = d
  generalize (∫ x, exp (-(ε * ψ x)) ∂μ) = z at p ⊢
  field_simp; ring

theorem continuous_mean (ig : Integrable f μ) (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) : Continuous (mean μ ψ f) :=
  continuous_iff_continuousAt.mpr fun ε => (hasDerivAt_mean ig mψ hC ε).continuousAt

theorem int_psi (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) : Integrable ψ μ := by
  simpa using int_mul (g := fun _ => 1) (integrable_const (1 : ℝ)) mψ hC

theorem continuous_slope (ig : Integrable f μ) (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) : Continuous (slope μ ψ f) :=
  ((continuous_mean (int_mul ig mψ hC) mψ hC).sub ((continuous_mean ig mψ hC).mul (continuous_mean (int_psi mψ hC) mψ hC))).neg

/-- The covariance of an integrable and a bounded function. -/
theorem cov_eq (ig : Integrable f μ) (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) :
    cov[f, ψ; μ] = ∫ x, f x * ψ x ∂μ - (∫ x, f x ∂μ) * ∫ x, ψ x ∂μ := by
  have i1 := int_mul ig mψ hC
  have i2 := int_psi (μ := μ) mψ hC
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ x, f x ∂μ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ x, ψ x ∂μ := ⟨_, rfl⟩
  rw [covariance, ← ha, ← hb]
  have e : ∀ x, (f x - a) * (ψ x - b) = f x * ψ x - (b * f x + a * ψ x - a * b) := fun x => by ring
  have i3 : Integrable (fun x => b * f x + a * ψ x) μ := (ig.const_mul b).add (i2.const_mul a)
  have i4 : Integrable (fun x => b * f x + a * ψ x - a * b) μ := i3.sub (integrable_const _)
  simp only [e]
  rw [integral_sub i1 i4, integral_sub i3 (integrable_const _), integral_add (ig.const_mul b) (i2.const_mul a), integral_const_mul,
    integral_const_mul, ← ha, ← hb]
  simp; ring

/-- The derivative is minus the covariance of `f` and `ψ` under the tilted law. -/
theorem slope_eq (ig : Integrable f μ) (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) (ε : ℝ) :
    slope μ ψ f ε = -cov[f, ψ; tilt μ ψ ε] := by
  have := prob_tilt (μ := μ) mψ hC ε
  rw [cov_eq (int_tilt ig mψ hC ε) mψ hC]; rfl

omit [IsProbabilityMeasure μ] in
theorem tilt_zero [IsProbabilityMeasure μ] : tilt μ ψ 0 = μ := by simp [tilt]

theorem slope_zero (ig : Integrable f μ) (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) : slope μ ψ f 0 = -cov[f, ψ; μ] := by
  rw [slope_eq ig mψ hC, tilt_zero]

end mean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The tilted target `π_ε ∝ exp (-L - ε ψ)`. -/
theorem tilt_tilt {L ψ : E → ℝ} (iL : Integrable fun x => exp (-L x)) (ε : ℝ) :
    tilt (volume.tilted fun x => -L x) ψ ε = volume.tilted fun x => -(L x + ε * ψ x) := by
  rw [tilt, tilted_tilted iL]
  congr 1; ext x; simp; ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The score of the tilted target is `s - ε ∇ψ`. -/
theorem score_tilt {L ψ : E → ℝ} (dL : Differentiable ℝ L) (dψ : Differentiable ℝ ψ) (ε : ℝ) (x : E) :
    -gradient (fun x => L x + ε * ψ x) x = -gradient L x - ε • gradient ψ x := by
  have h := (dL x).hasGradientAt.hasFDerivAt.add ((dψ x).hasGradientAt.hasFDerivAt.const_smul ε)
  have k : HasGradientAt (fun x => L x + ε * ψ x) (gradient L x + ε • gradient ψ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smulₛₗ, conj_trivial]; exact h
  rw [k.gradient]; abel

end RTS.InfoTilt
