import RTS.Paper.Thermostat.Calibration
import RTS.Paper.Thermostat.MeanEigenvalues

/-!
# Finite-step variance guarantee (`thm:rule`, Theorem 6)

The paper (writing `x_⋆` for the Gaussian mean and `γ_r` for refresh friction, called `m` and `γ` in the Lean definitions below):

> **Theorem 6 (Finite-step variance guarantee).** Let `π = N(x_⋆, H⁻¹)`, and let the per-observation gradient errors have mean zero, finite
> second moments, and a distribution that does not depend on the position. Fix even `B ≥ 4` and `γ_r > 0`, and let `λ₁` and `λ̄` be the largest
> eigenvalues of `X₁` and `(1/2) (X₁ + X₂)` for one batch. If `h > 0` satisfies
>
> `h² λ_max(H) ≤ 0.16`, `E[λ̄] ≤ 0.4`, `E[max {λ₁ - 3/2, 0}] ≤ 0.41 tanh (γ_r h/2)`,
>
> then Algorithm 1 has exactly one stationary distribution. Its mean is `(x_⋆, 0)`, and its covariance matrices `S` of the positions and `S_v`
> of the velocities satisfy
>
> `0.841 H⁻¹ ≼ S ≼ 1.146 H⁻¹`, `0.841 I ≼ S_v ≼ 1.363 I`.
>
> From every initial state with finite second moments, the means and covariance matrices of the positions and velocities converge to these
> stationary values. The same conclusions hold under the weaker conditions
>
> `(19/16) E[λ̄] + h² λ_max(H) ≤ 0.636`, `E[max {λ₁ - 3/2, 0}] ≤ 0.413 tanh (γ_r h/2)`.

**Where to look.** `step_rule_separate` is the theorem with the three conditions, which stand in `StepRule`. `step_rule` is its last sentence,
with the two weaker conditions in `JointRule`. The conclusion of both is `Calibrated` in the file `Calibration.lean`. `step_rule_general` gives
the bounds as functions of the numbers in the conditions, and `stable_every_noise` needs the bound for the curvature alone (`eq:a-stable`). The
assumptions on the posterior and on the errors stand in `Setting` in the file `NormalPosterior.lean`. The algorithm is `state` in the file
`Algorithm.lean`.

**Notation.** The matrix `Hinv` is `H⁻¹`. For symmetric matrices `A ≤ A'` is the order `A ≼ A'`, that is `u · A u ≤ u · A' u` for all `u`.
The errors take the value `ζ i` if the random index `i` has the distribution `p`. `MemLp ζ 2 p` says that the errors have finite second
moments, and `MemLp id 2 start` says it of the start.

**Differences from the paper.**
* `Measurable ζ` says that the error is a random vector.
* The means and the covariance matrices converge geometrically.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J ι : Type*} [Fintype J] [MeasurableSpace ι] {p : Measure ι} [IsProbabilityMeasure p] {H Hinv : E →L[ℝ] E} {ζ : ι → E} {γ h : ℝ}

/-- **The two conditions of the step rule** (26), `eq:rule-joint`. `excess h` is the number `max {λ₁ - 3/2, 0}` for the first half of
the batch `b`. -/
structure JointRule (J : Type*) [Fintype J] (p : Measure ι) (H : E →L[ℝ] E) (ζ : ι → E) (γ h : ℝ) : Prop where
  /-- `(19/16) E λ̄ + h² λ_max(H) ≤ 0.636` -/
  joint : 19 / 16 * ∫ b, meanEigenvalue h ζ b ∂batchLaw J p + h ^ 2 * largestEigenvalue H ≤ 0.636
  /-- `E max {λ₁ - 3/2, 0} ≤ 0.413 tanh (γh/2)` -/
  tail : ∫ b, excess h (fun j => ζ (b.1 j)) ∂batchLaw J p ≤ 0.413 * tanh (γ * h / 2)

/-- **The band for a given noise in the form of a matrix.** The number `q` bounds `(19/16) E X̂₁ + h² H`, and the refresh pays for the mean
excess of `λ₁` over the cap. -/
theorem calibrated_of_excess {q a : ℝ} (setting : Setting J p H Hinv ζ γ) (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) (m : E) (h0 : 0 < h)
    (q0 : 0 < q) (q4 : q < 4)
    (noise : ∀ x, 19 / 16 * ∫ β : J → ι, ⟪cut (halfCov h fun j => ζ (β j)) x, x⟫ ∂(Measure.pi fun _ : J => p) + h ^ 2 * ⟪H x, x⟫ ≤
      q * ‖x‖ ^ 2)
    (tail : ∫ b, excess h (fun j => ζ (b.1 j)) ∂batchLaw J p ≤ 4 * (1 - q / 4) ^ 2 * (a - 1) * tanh (γ * h / 2))
    (ha : 1 ≤ a * (19 / 16 - 1083 / 4096 / (1 - q / 4))) :
    ∃ μ, Calibrated J p H Hinv m ζ γ h (min (1 - q / 4) 0.94) a (a / (1 - q / 4)) μ :=
  calibrated_of_forms setting mζ hζ m h0 q0 q4 noise one_pos (integral_nonneg fun b => le_max_right _ _)
    (fun x => by rw [one_mul]; exact (halfCov_cut_mean mζ hζ h x).2) (ha.trans (le_of_eq (by unfold CutSharp.Gu; ring))) tail

/-- **The band as a function of the noise and the curvature.** The number `q` bounds `(19/16) E λ̄ + h² λ_max(H)`, and `r` bounds the mean
excess of `λ₁` over the cap in units of `tanh (γh/2)`. The upper factor `a` is any number with `1 / a ≤ 19/16 - (1083/4096) / (1 - q/4)` and
`a ≥ 1 + r / (4 (1 - q/4)²)`. The lower factor is `min {1 - q/4, 0.94}`, and the velocities have the upper factor `a / (1 - q/4)`. -/
theorem step_rule_general {q r a : ℝ} (setting : Setting J p H Hinv ζ γ) (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) (m : E) (h0 : 0 < h)
    (q0 : 0 < q) (q4 : q < 4)
    (joint : 19 / 16 * ∫ b, meanEigenvalue h ζ b ∂batchLaw J p + h ^ 2 * largestEigenvalue H ≤ q)
    (tail : ∫ b, excess h (fun j => ζ (b.1 j)) ∂batchLaw J p ≤ r * tanh (γ * h / 2))
    (ha : 1 ≤ a * (19 / 16 - 1083 / 4096 / (1 - q / 4))) (hr : r ≤ 4 * (1 - q / 4) ^ 2 * (a - 1)) :
    ∃ μ, Calibrated J p H Hinv m ζ γ h (min (1 - q / 4) 0.94) a (a / (1 - q / 4)) μ := by
  have tp : 0 < tanh (γ * h / 2) := SafeStep.tanh_pos (by have := setting.friction; positivity)
  refine calibrated_of_excess setting mζ hζ m h0 q0 q4 (fun x => ?_) (tail.trans (mul_le_mul_of_nonneg_right hr tp.le)) ha
  linarith [(halfCov_cut_mean (J := J) mζ hζ h x).1, form_le_largest setting.symm (sq_nonneg h) le_rfl x,
    mul_le_mul_of_nonneg_right joint (sq_nonneg ‖x‖)]

/-- **Theorem 6** (`thm:rule`). For errors with any law with mean zero and finite second moments, the two conditions of `JointRule` imply
that the chain has exactly one stationary distribution. Its mean is `(m, 0)`, its covariance matrix of the positions lies between `0.841
H⁻¹` and `1.146 H⁻¹`, and that of the velocities between `0.841 I` and `1.363 I`. The means and covariance matrices converge
geometrically to these from every start with finite second moments. -/
theorem step_rule (setting : Setting J p H Hinv ζ γ) (mζ : Measurable ζ) (finite : MemLp ζ 2 p) (m : E) (hh : 0 < h)
    (rule : JointRule J p H ζ γ h) :
    ∃ μ, Calibrated J p H Hinv m ζ γ h 0.841 1.146 1.363 μ := by
  obtain ⟨μ, k⟩ := step_rule_general (q := 0.636) (r := 0.413) (a := 1.146) setting mζ finite m hh (by norm_num)
      (by norm_num) rule.joint rule.tail (by norm_num) (by norm_num)
  exact ⟨μ, k.mono setting (by norm_num) le_rfl (by norm_num)⟩

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure p] in
/-- The three separate conditions imply the two conditions. -/
theorem StepRule.joint (rule : StepRule J p H ζ γ h) (hγ : 0 < γ) (hh : 0 < h) : JointRule J p H ζ γ h :=
  ⟨by linarith [rule.heat, rule.curvature],
      rule.tail.trans (mul_le_mul_of_nonneg_right (by norm_num) (SafeStep.tanh_pos (by positivity)).le)⟩

/-- **Theorem 6 with its three separate conditions**, one for the curvature, one for the noise, and one for the cap. -/
theorem step_rule_separate (setting : Setting J p H Hinv ζ γ) (mζ : Measurable ζ) (finite : MemLp ζ 2 p) (m : E) (hh : 0 < h)
    (rule : StepRule J p H ζ γ h) : ∃ μ, Calibrated J p H Hinv m ζ γ h 0.841 1.146 1.363 μ :=
  step_rule setting mζ finite m hh (rule.joint setting.friction hh)

/-- **Stability for every noise** (`eq:a-stable`). If only `h² λ_max(H) ≤ 0.16` holds, the chain still has exactly one stationary distribution, with an
exact mean. The upper factor for the covariance matrix of the positions is then `max {1.485, 1 + 0.944 r}`, where `r` is the mean excess of
`λ₁` over the cap divided by `tanh (γh/2)`. -/
theorem stable_every_noise (setting : Setting J p H Hinv ζ γ) (mζ : Measurable ζ) (finite : MemLp ζ 2 p) (m : E) (hh : 0 < h)
    (curvature : h ^ 2 * largestEigenvalue H ≤ 0.16) {a : ℝ}
    (ha : a = max 1.485 (1 + 0.944 * ((∫ b, excess h (fun j => ζ (b.1 j)) ∂batchLaw J p) / tanh (γ * h / 2)))) :
    ∃ μ, Calibrated J p H Hinv m ζ γ h 0.514 a (a / 0.514) μ := by
  have tp : 0 < tanh (γ * h / 2) := SafeStep.tanh_pos (by have := setting.friction; positivity)
  have r0 : 0 ≤ (∫ b, excess h (fun j => ζ (b.1 j)) ∂batchLaw J p) / tanh (γ * h / 2) :=
    div_nonneg (integral_nonneg fun b => le_max_right _ _) tp.le
  have a1 : 1.485 ≤ a := by rw [ha]; exact le_max_left _ _
  have a2 : 1 + 0.944 * ((∫ b, excess h (fun j => ζ (b.1 j)) ∂batchLaw J p) / tanh (γ * h / 2)) ≤ a := by
    rw [ha]; exact le_max_right _ _
  obtain ⟨μ, k⟩ := calibrated_of_excess (q := 1.94125) (a := a) setting mζ finite m hh (by norm_num) (by norm_num) (fun x => by
      linarith [form_le_largest setting.symm (sq_nonneg h) curvature x, cut_mean_le (J := J) (p := p) mζ h x])
    ((div_le_iff₀ tp).mp (by linarith)) (by linarith)
  refine ⟨μ, k.mono setting (by norm_num) le_rfl ?_⟩
  exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)

/-! ### The assumptions can hold -/

/-- **Every small step satisfies the conditions**, whatever the posterior and the errors are. -/
theorem small_steps (setting : Setting J p H Hinv ζ γ) (finite : MemLp ζ 2 p) : ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
    StepRule J p H ζ γ h := by
  have iF := halfCov_integrable (J := J) finite 1
  have lF := fun β : J → ι => CutSharp.lmax_nonneg (halfCov_sym 1 fun j => ζ (β j)) (halfCov_nonneg 1 _)
  have iL := largestEigenvalue_integrable iF (fun β => halfCov_sym 1 _) fun β => halfCov_nonneg 1 _
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ b, meanEigenvalue 1 ζ b ∂batchLaw J p := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ β : J → ι, largestEigenvalue (halfCov 1 fun j => ζ (β j)) ∂(Measure.pi fun _ : J => p) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact integral_nonneg fun b => meanEigenvalue_nonneg 1 ζ b
  have B0 : 0 ≤ B := by rw [hB]; exact integral_nonneg lF
  obtain ⟨h₀, h00, small⟩ := small_step (|largestEigenvalue H| + A + B) (c := 0.16) (r := 0.41) (by norm_num) (by norm_num) setting.friction
  refine ⟨h₀, h00, fun h h0 le => ?_⟩
  obtain ⟨k1, k2⟩ := small h h0 le
  have s := sq_nonneg h
  have n := mul_nonneg s (abs_nonneg (largestEigenvalue H))
  have nA := mul_nonneg s A0
  have nB := mul_nonneg s B0
  rw [mul_add, mul_add] at k1 k2
  refine ⟨by linarith [mul_le_mul_of_nonneg_left (le_abs_self (largestEigenvalue H)) s], ?_, ?_⟩
  · simp only [meanEigenvalue_scale h]
    rw [integral_const_mul, ← hA]; linarith
  · rw [excess_first]
    have le : ∫ β : J → ι, max (largestEigenvalue (halfCov h fun j => ζ (β j)) - 3 / 2) 0 ∂(Measure.pi fun _ : J => p) ≤ h ^ 2 * B := by
      rw [hB, ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun β => le_max_right _ _) (iL.const_mul _) (.of_forall fun β => ?_)
      beta_reduce
      rw [halfCov_scale h, largestEigenvalue_smul (halfCov_sym 1 _) (halfCov_nonneg 1 _) s]
      exact max_le (by linarith) (mul_nonneg s (lF β))
    linarith

/-- The two parameters of `sec:heating`: the posterior is standard normal, and the batches push along the first coordinate alone, by `1` or
by `-1` with equal probability. A batch has four observations. -/
theorem two_directions_setting : Setting (Fin 2) (uniformOn (Set.univ : Set Bool))
    (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 1 (fun b => (if b then 1 else -1 : ℝ) • EuclideanSpace.single 0 1)
    0.7 where
  symm := fun x y => rfl
  pos := fun x hx => by
    change 0 < ⟪x, x⟫
    rw [real_inner_self_eq_norm_sq]; have := norm_pos_iff.mpr hx; positivity
  inverse := one_mul 1
  mean_zero := by
    have e : ∀ b : Bool, (uniformOn (Set.univ : Set Bool)).real {b} = 1 / 2 := fun b => by
      rw [measureReal_def, uniformOn_univ, Measure.count_singleton]; simp
    rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool, e, e]
    simp
  batch := by simp
  friction := by norm_num

/-- **Errors with a normal distribution** satisfy the assumptions too. The posterior is standard normal, and the error is a standard normal
number times the first of two coordinates. -/
theorem normal_errors_setting : Setting (Fin 2) (gaussianReal 0 1) (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 1
    (fun x : ℝ => x • EuclideanSpace.single 0 1) 0.7 ∧
        Measurable (fun x : ℝ => x • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) ∧
    MemLp (fun x : ℝ => x • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 2 (gaussianReal 0 1) := by
  have g : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  refine ⟨⟨fun x y => rfl, fun x hx => ?_, one_mul 1, ?_, by simp, by norm_num⟩, by fun_prop, ?_⟩
  · change 0 < ⟪x, x⟫
    rw [real_inner_self_eq_norm_sq]; have := norm_pos_iff.mpr hx; positivity
  · rw [integral_smul_const, integral_id_gaussianReal, zero_smul]
  · exact (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))).comp_memLp' g

end RTS.Paper.Thermostat
