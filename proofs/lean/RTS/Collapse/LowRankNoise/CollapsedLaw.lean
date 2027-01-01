import RTS.Collapse.LowRankNoise.StationaryOnManifold

/-!
# The law on `𝓜`, and the factors of an example (paper: `prop:collapse`, `res:collapse`)

`law_on`: if the null score vanishes only at `x₀`, a probability law carried by `𝓜` is the image of a probability
law on the phase space of `V`. The factors of the example are a Student-t density on `V` and a Gaussian density on
the complement. `example_params` gives numbers that satisfy the conditions of the example.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoCollapsed

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried AnisoRestrict

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}
  [MeasurableSpace E] [BorelSpace E]

theorem closed_emb (x₀ : Vᗮ) : IsClosedEmbedding (emb V (x₀ : E)) := by
  have h1 : IsClosedEmbedding (up ∘ emb V (x₀ : E)) := (closed_embE x₀).comp closed_up
  exact (closed_up.of_comp_iff).mp h1

/-- A law carried by `𝓜` is the image of a law on the phase space of `V` when the null score vanishes only at `x₀`. -/
theorem law_on {sn : Vᗮ → Vᗮ} {x₀ : Vᗮ} (h0 : ∀ x, sn x = 0 → x = x₀) {μ : Measure (Phase E)} [IsProbabilityMeasure μ]
    (h : ∀ᵐ z ∂μ, z ∈ man V sn) : ∃ μ' : Measure (Phase V), IsProbabilityMeasure μ' ∧ μ = μ'.map (emb V (x₀ : E)) := by
  have me : MeasurableEmbedding (emb V (x₀ : E)) := (closed_emb x₀).measurableEmbedding
  have r : ∀ᵐ z ∂μ, z ∈ Set.range (emb V (x₀ : E)) := by
    filter_upwards [h] with z hz
    obtain ⟨x, hx, w, rfl⟩ := mem_man.mp hz
    exact ⟨w, by rw [h0 x hx]⟩
  have e : (μ.comap (emb V (x₀ : E))).map (emb V (x₀ : E)) = μ := by
    rw [me.map_comap, Measure.restrict_eq_self_of_ae_mem r]
  refine ⟨μ.comap (emb V (x₀ : E)), ⟨?_⟩, e.symm⟩
  have h1 : ((μ.comap (emb V (x₀ : E))).map (emb V (x₀ : E))) Set.univ = 1 := by rw [e, measure_univ]
  rwa [Measure.map_apply me.measurable MeasurableSet.univ, Set.preimage_univ] at h1

/-! ### The factors of the example -/

section example_
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem student_grad (A : ℝ) (x w : F) :
    fderiv ℝ (fun x : F => A * log (1 + ‖x‖ ^ 2)) x w = -⟪(-(2 * A / (1 + ‖x‖ ^ 2))) • x, w⟫ := by
  have p : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun x : F => 1 + ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  rw [((h1.log p).const_mul A).fderiv, real_inner_smul_left]
  change A * ((1 + ‖x‖ ^ 2)⁻¹ * (2 • ⟪x, w⟫)) = _
  rw [nsmul_eq_mul]; push_cast; field_simp

theorem student_bound {A : ℝ} (hA : 0 ≤ A) (x : F) : ‖(-(2 * A / (1 + ‖x‖ ^ 2))) • x‖ ≤ A := by
  have p : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ p]
  nlinarith [mul_nonneg hA (sq_nonneg (‖x‖ - 1))]

theorem student_diff {n : WithTop ℕ∞} (A : ℝ) : ContDiff ℝ n fun x : F => A * log (1 + ‖x‖ ^ 2) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun x => by positivity)

theorem gauss_grad (x w : F) : fderiv ℝ (fun x : F => ‖x‖ ^ 2 / 2) x w = -⟪-x, w⟫ := by
  have h : HasFDerivAt (fun x : F => ‖x‖ ^ 2 / 2) ((2 : ℝ)⁻¹ • (2 • (innerSL ℝ x))) x := by
    have := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (2 : ℝ)⁻¹
    refine this.congr_of_eventuallyEq (.of_forall fun y => ?_)
    change ‖y‖ ^ 2 / 2 = (2 : ℝ)⁻¹ * ‖y‖ ^ 2
    ring
  rw [h.fderiv, inner_neg_left, neg_neg]
  change (2 : ℝ)⁻¹ * (2 • ⟪x, w⟫) = ⟪x, w⟫
  rw [nsmul_eq_mul]; push_cast; ring

end example_

/-- `e^{-L} dx ⊗ Unif` is finite when `e^{-L}` is integrable. -/
theorem rho_fin [Nontrivial E] {L : E → ℝ} (cL : Continuous L) (i : Integrable (fun x => exp (-L x)) volume) :
    rho L Set.univ ≠ ⊤ := by
  have h := lintegral_rho cL.measurable (E := E) (f := fun _ => 1) measurable_const
  rw [lintegral_one] at h
  have m : Measurable fun x : E => ENNReal.ofReal (exp (-L x)) := by fun_prop
  have h2 := lintegral_prod_mul (μ := (volume : Measure E)) (ν := unif E) m.aemeasurable
    (measurable_const (a := (1 : ENNReal))).aemeasurable
  rw [h, h2, lintegral_one, measure_univ, mul_one,
    ← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => (exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

theorem prob_prob [Nontrivial E] {L : E → ℝ} (cL : Continuous L) (fin : rho L Set.univ ≠ ⊤) : IsProbabilityMeasure (prob L) :=
  ⟨by rw [prob, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (rho_ne_zero cL) fin]⟩

theorem student_int {b : ℝ} (hb : (Module.finrank ℝ E : ℝ) < 2 * b) :
    Integrable (fun x : E => exp (-(b * log (1 + ‖x‖ ^ 2)))) volume := by
  refine (integrable_rpow_neg_one_add_norm_sq hb).congr (.of_forall fun x => ?_)
  have p : 0 < 1 + ‖x‖ ^ 2 := by positivity
  beta_reduce
  rw [Real.rpow_def_of_pos p]
  congr 1; ring

/-- The score of the Student-t factor on `V` and of the standard Gaussian factor on the complement. -/
noncomputable def student (A : ℝ) (x : V) : V := (-(2 * A / (1 + ‖x‖ ^ 2))) • x

/-- For every `k ≥ 4` and `c > 0` there are `A` and `τ` that satisfy the conditions of the example. -/
theorem example_params {c : ℝ} (hc : 0 < c) {k : ℕ} (h4 : 4 ≤ k) :
    ∃ A τ : ℝ, (k : ℝ) < 2 * (c * ((k - 1 : ℕ) : ℝ) * A) ∧ c * A < rate c τ 1 * (k - 3) := by
  have k1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have k3 : (0 : ℝ) < (k : ℝ) - 3 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast h4
    linarith
  have k0 : (0 : ℝ) < k := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = (k : ℝ) / (c * ((k - 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  refine ⟨A, sqrt (4 * A / (c * (k - 3))), ?_, ?_⟩
  · have : c * ((k - 1 : ℕ) : ℝ) * A = k := by rw [hA]; field_simp
    rw [this]; linarith
  · have : rate c (sqrt (4 * A / (c * (k - 3)))) 1 * (k - 3) = 2 * (c * A) := by
      rw [rate, mul_pow, sq_sqrt (by positivity)]
      field_simp; ring
    rw [this]
    have := mul_pos hc A0
    linarith

end RTS.AnisoCollapsed
