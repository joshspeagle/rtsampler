import RTS.Dynamics.Flow.FlowInvariance
import RTS.Dynamics.Flow.FlowReversal
import RTS.Dynamics.PolarGaussian.GaussianDirectionMoments

/-!
# Reversal of the flow on the Gaussian (paper: `lem:VarW-reversal`)

`G x = -x/(D-1)` is the field of the flow for `π = N(0, I_D)`. The pair `(m(z₀), m(φ_S z₀))` with
`m = |x|² - (x·u)²` is exchangeable under `ρ₀`, so `Δm = m(φ_S z₀) - m(z₀)` has vanishing first and third
moments, and `E (Δm)² = 4 (D-1) (1 - r_m(S))`.
-/

open MeasureTheory Measure Real Set ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FlowVarW

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance RTS.GaussianStart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The score of `N(0, I_D)` is `-x`. -/
theorem score_L0 : Score (L0 : E → ℝ) fun x => -x where
  lip := (contDiff_neg : ContDiff ℝ 1 fun x : E => -x).locallyLipschitz
  grad x := by
    have h1 : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h2 := (h1.mul_const (1 / 2 : ℝ)).add_const (Module.finrank ℝ E / 2 * log (2 * π))
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h2.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_fderiv ?_
    · simp only [L0]; ring
    · ext v
      simp [InnerProductSpace.toDual_apply_apply]

variable (E) in
/-- The field of the flow for `N(0, I_D)`. -/
noncomputable def G (x : E) : E := (cod E : ℝ)⁻¹ • -x

omit [MeasurableSpace E] [BorelSpace E] in
theorem lip_G : LocallyLipschitz (G E) := lip_smul _ score_L0.lip

theorem flow_G (hD : 2 ≤ Module.finrank ℝ E) (t : ℝ) :
    MeasurePreserving (flow (G E) t) (rho (L0 : E → ℝ)) (rho L0) := flow_target score_L0 hD t

theorem measurable_mm : Measurable (mm : Phase E → ℝ) := measurable_snd.comp measurable_qm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mm_flip (z : Phase E) : mm (Sampler.flip z) = mm z := by simp [mm, qq, Sampler.flip]

theorem mm_bounds (z : Phase E) : 0 ≤ mm z ∧ mm z ≤ ‖z.1‖ ^ 2 := by
  refine ⟨ChiMoments.across_nonneg (norm_dir z.2) z.1, ?_⟩
  unfold mm; linarith [sq_nonneg (qq z)]

/-- All moments of `m` are finite. -/
theorem integrable_mm [Nontrivial E] (k : ℕ) : Integrable (fun z : Phase E => mm z ^ k) (rho L0) := by
  rw [rho_L0]
  have h : Integrable (fun z : Phase E => ‖z.1‖ ^ (2 * k)) ((stdGaussian E).prod (unif E)) :=
    (ChiMoments.integrable_norm (2 * k)).comp_fst _
  refine h.mono (measurable_mm.pow_const k).aestronglyMeasurable (.of_forall fun z => ?_)
  obtain ⟨a, b⟩ := mm_bounds z
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_mul]
  gcongr

theorem memLp_mm [Nontrivial E] (k : ℕ) (hk : k ≠ 0) : MemLp (mm : Phase E → ℝ) k (rho L0) := by
  rw [← integrable_norm_rpow_iff measurable_mm.aestronglyMeasurable (by exact_mod_cast hk) (by simp)]
  refine (integrable_mm (E := E) k).congr (.of_forall fun z => ?_)
  simp [abs_of_nonneg (mm_bounds z).1]

/-- `prop:reduction`(ii): `m(z₀) ∼ χ²_{D-1}` has mean `D - 1` and variance `2 (D - 1)`. -/
theorem moments_mm [Nontrivial E] {n : ℕ} (hn : Module.finrank ℝ E = n + 1) :
    ∫ z, mm z ∂rho (L0 : E → ℝ) = n ∧ Var[(mm : Phase E → ℝ); rho L0] = 2 * n := by
  have : IsProbabilityMeasure (rho (L0 : E → ℝ)) := by rw [rho_L0]; infer_instance
  have i1 : Integrable (mm : Phase E → ℝ) (rho L0) := by simpa using integrable_mm (E := E) 1
  have i2 := integrable_mm (E := E) 2
  have e1 : ∫ z, mm z ∂rho (L0 : E → ℝ) = n := by
    rw [rho_L0] at i1 ⊢
    rw [integral_prod_symm _ i1]
    have : ∀ u : Dir E, ∫ x : E, mm (x, u) ∂stdGaussian E = n := fun u =>
      (ChiMoments.across hn (norm_dir u)).1
    simp [this]
  refine ⟨e1, ?_⟩
  rw [variance_eq_integral measurable_mm.aemeasurable, e1]
  have i3 : Integrable (fun z : Phase E => (mm z - n) ^ 2) (rho L0) := by
    have := (i2.sub (i1.const_mul (2 * (n : ℝ)))).add (integrable_const ((n : ℝ) ^ 2))
    refine this.congr (.of_forall fun z => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [rho_L0] at i3 ⊢
  rw [integral_prod_symm _ i3]
  have : ∀ u : Dir E, ∫ x : E, (mm (x, u) - n) ^ 2 ∂stdGaussian E = 2 * n := fun u =>
    (ChiMoments.across hn (norm_dir u)).2
  simp [this]

/-- `lem:VarW-reversal`: `(m(z₀), m(φ_S z₀))` and `(m(φ_S z₀), m(z₀))` have the same law under `ρ₀`. -/
theorem law_reversal (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) :
    (rho (L0 : E → ℝ)).map (fun z => (mm z, mm (flow (G E) S z))) =
      (rho L0).map fun z => (mm (flow (G E) S z), mm z) :=
  FlowReversal.exchangeable flip_rho (flow_G hD S) (flow_flip_flow lip_G S) measurable_mm mm_flip

/-- The autocorrelation `r_m(S)` of `m` along the flow. -/
noncomputable def rm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (S : ℝ) : ℝ :=
  cov[fun z => mm (flow (G E) S z), mm; rho (L0 : E → ℝ)] / Var[(mm : Phase E → ℝ); rho L0]

/-- `lem:VarW-reversal`: with `Δm = m(φ_S z₀) - m(z₀)`, all moments are finite, `E Δm = E (Δm)³ = 0` and
`E (Δm)² = 4 (D-1) (1 - r_m(S))`. -/
theorem reversal (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) :
    (∀ k : ℕ, Integrable (fun z => (mm (flow (G E) S z) - mm z) ^ k) (rho (L0 : E → ℝ))) ∧
    ∫ z, (mm (flow (G E) S z) - mm z) ∂rho (L0 : E → ℝ) = 0 ∧
    ∫ z, (mm (flow (G E) S z) - mm z) ^ 3 ∂rho (L0 : E → ℝ) = 0 ∧
    ∫ z, (mm (flow (G E) S z) - mm z) ^ 2 ∂rho (L0 : E → ℝ) =
      4 * ((Module.finrank ℝ E : ℝ) - 1) * (1 - rm E S) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : IsProbabilityMeasure (rho (L0 : E → ℝ)) := by rw [rho_L0]; infer_instance
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have mp := flow_G hD S
  obtain ⟨a, b⟩ := FlowReversal.mean_and_cube flip_rho mp (flow_flip_flow lip_G S) measurable_mm mm_flip
  have v := (moments_mm hn).2
  refine ⟨fun k => ?_, a, b, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using integrable_const (1 : ℝ)
    have h1 := memLp_mm (E := E) k hk.ne'
    have h2 := ((h1.comp_measurePreserving mp).sub h1).integrable_norm_pow hk.ne'
    have mΔ : Measurable fun z : Phase E => (mm (flow (G E) S z) - mm z) ^ k :=
      ((measurable_mm.comp mp.measurable).sub measurable_mm).pow_const k
    refine h2.mono mΔ.aestronglyMeasurable (.of_forall fun z => ?_)
    simp
  · have := FlowReversal.second_moment (r := rm E S) mp measurable_mm (memLp_mm 2 two_ne_zero) (by
      rw [rm, div_mul_cancel₀]; rw [v]; positivity)
    rw [this, v, hn]; push_cast; ring

end RTS.FlowVarW
