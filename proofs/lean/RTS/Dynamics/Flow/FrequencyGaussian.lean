import RTS.Dynamics.Flow.FrequencyLaplacian
import RTS.Dynamics.Flow.FlowReversalGaussian
import RTS.Dynamics.Flow.RadialTargetFlow

/-!
# The collective frequency of the standard normal (paper: `thm:omega-L`)

On `N(0, I_D)` with `D ≥ 2` the derivatives of `L` along the flow are `q`, `1 - c m` and `-2 c² q m`.
All hypotheses of `thm:omega-L` hold, `Ω_L² = 2/D`, and the anharmonicity ratio is `1/(D-1)`.
-/

open MeasureTheory Measure ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.FlowOmegaGauss

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance RTS.FlowOmega RTS.FlowLaplace RTS.GaussianStart
open RTS.FlowVarW RTS.FlowRadial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_L0 : ContDiff ℝ 3 (L0 : E → ℝ) := by
  unfold L0; exact ((contDiff_norm_sq ℝ).div_const _).add contDiff_const

theorem grad_L0 (x : E) : gradient (L0 : E → ℝ) x = x := by
  have := (score_L0.grad x).gradient
  simpa using this

theorem fld_L0 : fld (L0 : E → ℝ) = G E := by
  funext x; rw [fld, grad_L0, G]

/-- The derivatives of `L` along the flow in the reduced variables. -/
theorem iter_G (z : Phase E) :
    (iteratedDeriv 1 (fun t => L0 (flow (G E) t z).1) = fun t => qq (flow (G E) t z)) ∧
    (iteratedDeriv 2 (fun t => L0 (flow (G E) t z).1) =
      fun t => 1 - (cod E : ℝ)⁻¹ * mm (flow (G E) t z)) ∧
    iteratedDeriv 3 (fun t => L0 (flow (G E) t z).1) =
      fun t => -(2 * (cod E : ℝ)⁻¹ ^ 2) * (qq (flow (G E) t z) * mm (flow (G E) t z)) := by
  have hG : G E = fun x => (cod E : ℝ)⁻¹ • rs (fun _ => 1 / 2) x := by
    funext x; simp [G, rs]
  have dg : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r / 2) ((fun _ => 1 / 2 : ℝ → ℝ) r) r := fun r => by
    simpa using (hasDerivAt_id r).div_const 2
  have hg' : LocallyLipschitz (fun _ => 1 / 2 : ℝ → ℝ) := LocallyLipschitz.const _
  obtain ⟨-, dR, dq, -⟩ := radial_targets (c := (cod E : ℝ)⁻¹) dg hg' z
    (φ := fun t => flow (G E) t z) (by rw [hG])
  have d1 : ∀ t, HasDerivAt (fun t => L0 (flow (G E) t z).1) (qq (flow (G E) t z)) t := fun t => by
    have := ((dR t).div_const 2).add_const (Module.finrank ℝ E / 2 * log (2 * π))
    refine this.congr_deriv ?_
    simp [qq]
  have d2 : ∀ t, HasDerivAt (fun t => qq (flow (G E) t z))
      (1 - (cod E : ℝ)⁻¹ * mm (flow (G E) t z)) t := fun t => by
    refine (dq t).congr_deriv ?_
    simp only [mm, qq]; ring
  have dm : ∀ t, HasDerivAt (fun t => mm (flow (G E) t z))
      (2 * (cod E : ℝ)⁻¹ * (qq (flow (G E) t z) * mm (flow (G E) t z))) t := fun t => by
    have := (dR t).fun_sub ((d2 t).fun_pow 2)
    refine this.congr_deriv ?_
    simp only [qq]; push_cast; ring
  have d3 : ∀ t, HasDerivAt (fun t => 1 - (cod E : ℝ)⁻¹ * mm (flow (G E) t z))
      (-(2 * (cod E : ℝ)⁻¹ ^ 2) * (qq (flow (G E) t z) * mm (flow (G E) t z))) t := fun t =>
    (((dm t).const_mul (cod E : ℝ)⁻¹).const_sub 1).congr_deriv (by ring)
  have e1 : iteratedDeriv 1 (fun t => L0 (flow (G E) t z).1) = fun t => qq (flow (G E) t z) := by
    rw [iteratedDeriv_one]; exact funext fun t => (d1 t).deriv
  have e2 : iteratedDeriv 2 (fun t => L0 (flow (G E) t z).1) =
      fun t => 1 - (cod E : ℝ)⁻¹ * mm (flow (G E) t z) := by
    rw [iteratedDeriv_succ, e1]; exact funext fun t => (d2 t).deriv
  refine ⟨e1, e2, ?_⟩
  rw [iteratedDeriv_succ, e2]; exact funext fun t => (d3 t).deriv

theorem dots (z : Phase E) :
    dot (fld L0) L0 0 z = L0 z.1 ∧ dot (fld L0) L0 1 z = qq z ∧
      dot (fld L0) L0 2 z = 1 - (cod E : ℝ)⁻¹ * mm z ∧
      dot (fld L0) L0 3 z = -(2 * (cod E : ℝ)⁻¹ ^ 2) * (qq z * mm z) := by
  obtain ⟨e1, e2, e3⟩ := iter_G z
  rw [fld_L0]
  unfold dot
  rw [e1, e2, e3, iteratedDeriv_zero]
  simp only [flow_zero (lip_G (E := E)), and_self]

theorem memLp_norm_pow [Nontrivial E] (k : ℕ) :
    MemLp (fun z : Phase E => ‖z.1‖ ^ k) 2 (rho (L0 : E → ℝ)) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop), rho_L0]
  have : Integrable (fun z : Phase E => ‖z.1‖ ^ (k * 2)) ((stdGaussian E).prod (unif E)) :=
    (ChiMoments.integrable_norm (k * 2)).comp_fst _
  simpa only [pow_mul] using this

theorem abs_qq (z : Phase E) : |qq z| ≤ ‖z.1‖ := by
  have := abs_real_inner_le_norm z.1 (z.2 : E)
  rwa [norm_dir, mul_one] at this

/-- The moment hypotheses of `thm:omega-L` hold on the standard normal. -/
theorem memLp_dots (hD : 2 ≤ Module.finrank ℝ E) :
    ∀ k ≤ 3, MemLp (dot (fld (L0 : E → ℝ)) L0 k) 2 (rho L0) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  haveI : IsProbabilityMeasure (rho (L0 : E → ℝ)) := by rw [rho_L0]; infer_instance
  have mq : Measurable (qq : Phase E → ℝ) := measurable_fst.comp measurable_qm
  have mL : Measurable fun z : Phase E => L0 z.1 := measurable_L0.comp measurable_fst
  intro k hk
  interval_cases k
  · rw [show dot (fld (L0 : E → ℝ)) L0 0 = _ from funext fun z => (dots z).1]
    have := ((memLp_norm_pow (E := E) 2).const_mul (1 / 2)).add
      (memLp_const (Module.finrank ℝ E / 2 * log (2 * π)))
    refine this.congr_norm mL.aestronglyMeasurable (.of_forall fun z => ?_)
    simp only [Pi.add_apply, L0]; congr 1; ring
  · rw [show dot (fld (L0 : E → ℝ)) L0 1 = _ from funext fun z => (dots z).2.1]
    refine (memLp_norm_pow (E := E) 1).mono mq.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_eq_abs, pow_one, norm_norm]; exact abs_qq z
  · rw [show dot (fld (L0 : E → ℝ)) L0 2 = _ from funext fun z => (dots z).2.2.1]
    exact (memLp_const 1).sub ((memLp_mm 2 two_ne_zero).const_mul _)
  · rw [show dot (fld (L0 : E → ℝ)) L0 3 = _ from funext fun z => (dots z).2.2.2]
    refine MemLp.const_mul ?_ _
    refine (memLp_norm_pow (E := E) 3).mono (mq.mul measurable_mm).aestronglyMeasurable
      (.of_forall fun z => ?_)
    obtain ⟨a, b⟩ := mm_bounds z
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg a, norm_pow, norm_norm]
    calc |qq z| * mm z ≤ ‖z.1‖ * ‖z.1‖ ^ 2 := mul_le_mul (abs_qq z) b a (norm_nonneg _)
      _ = _ := by ring

theorem piL_L0 : piL (L0 : E → ℝ) = stdGaussian E := withDensity_L0

theorem var_L0 [Nontrivial E] : Var[(L0 : E → ℝ); piL L0] = Module.finrank ℝ E / 2 := by
  have m4 : MemLp (fun x : E => ‖x‖ ^ 2) 2 (stdGaussian E) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa only [← pow_mul] using ChiMoments.integrable_norm (E := E) (2 * 2)
  obtain ⟨a, b⟩ := SphereMoments.norm_moments (E := E)
  have v : Var[fun x : E => ‖x‖ ^ 2; stdGaussian E] = 2 * Module.finrank ℝ E := by
    rw [variance_eq_sub m4, a]
    have : ∫ x : E, ((fun x : E => ‖x‖ ^ 2) ^ 2) x ∂stdGaussian E = ∫ x : E, ‖x‖ ^ 4 ∂stdGaussian E :=
      integral_congr_ae (.of_forall fun x => by simp only [Pi.pow_apply]; ring)
    rw [this, b]; ring
  have e : (L0 : E → ℝ) = fun x => 1 / 2 * ‖x‖ ^ 2 + Module.finrank ℝ E / 2 * log (2 * π) := by
    funext x; unfold L0; ring
  rw [piL_L0, e, variance_add_const (by fun_prop), variance_const_mul, v]
  ring

/-- `Ω_L² = 2/D`, `Ω_{F,L}⁴ = 4/(D(D-1))`, and the anharmonicity ratio is `1/(D-1)`. -/
theorem gaussian_values (hD : 2 ≤ Module.finrank ℝ E) :
    om2 (L0 : E → ℝ) = 2 / Module.finrank ℝ E ∧
      om4 (L0 : E → ℝ) = 4 / (Module.finrank ℝ E * (Module.finrank ℝ E - 1)) ∧
      om4 (L0 : E → ℝ) / om2 (L0 : E → ℝ) ^ 2 - 1 = 1 / ((Module.finrank ℝ E : ℝ) - 1) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  haveI : IsProbabilityMeasure (rho (L0 : E → ℝ)) := by rw [rho_L0]; infer_instance
  have hD' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have hn : Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1 := by omega
  have hc : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = Module.finrank ℝ E - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have v := var_L0 (E := E)
  rw [← var_pi contDiff_L0 hD] at v
  obtain ⟨-, -, -, e1⟩ := laplace_form contDiff_L0 hD (memLp_dots (E := E) hD)
  simp_rw [grad_L0] at e1
  rw [piL_L0, (SphereMoments.norm_moments (E := E)).1] at e1
  have q1 : ∫ z, dot (fld L0) L0 1 z ^ 2 ∂rho (L0 : E → ℝ) = 1 := by
    have : (Module.finrank ℝ E : ℝ) ≠ 0 := by linarith
    field_simp at e1; linarith
  have q2 : ∫ z, dot (fld L0) L0 2 z ^ 2 ∂rho (L0 : E → ℝ) = 2 / (Module.finrank ℝ E - 1) := by
    obtain ⟨m1, m2⟩ := moments_mm (E := E) hn
    rw [variance_eq_integral measurable_mm.aemeasurable, m1] at m2
    have : ∀ z : Phase E, dot (fld L0) L0 2 z ^ 2 =
        ((Module.finrank ℝ E : ℝ) - 1)⁻¹ ^ 2 * (mm z - (Module.finrank ℝ E - 1 : ℕ)) ^ 2 := fun z => by
      have h0 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
      rw [(dots z).2.2.1, cod, hc]; field_simp; ring
    simp_rw [this]
    rw [integral_const_mul, m2, hc]
    have h0 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have h0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by linarith
  have h1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  have a : om2 (L0 : E → ℝ) = 2 / Module.finrank ℝ E := by rw [om2, q1, v]; field_simp
  have b : om4 (L0 : E → ℝ) = 4 / (Module.finrank ℝ E * (Module.finrank ℝ E - 1)) := by
    rw [om4, q2, v]; field_simp; norm_num
  refine ⟨a, b, ?_⟩
  rw [a, b]; field_simp; ring

/-- `thm:omega-L`(iii) on the standard normal. -/
theorem gaussian_corr (hD : 2 ≤ Module.finrank ℝ E) :
    (∀ S, |corr (L0 : E → ℝ) S - cos (√(2 / Module.finrank ℝ E) * S)| ≤
      √(2 / Module.finrank ℝ E) * |S| * √(1 / ((Module.finrank ℝ E : ℝ) - 1))) ∧
    1 - corr (L0 : E → ℝ) (2 * π / √(2 / Module.finrank ℝ E)) ≤
      2 * π ^ 2 * (1 / ((Module.finrank ℝ E : ℝ) - 1)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  haveI : IsProbabilityMeasure (rho (L0 : E → ℝ)) := by rw [rho_L0]; infer_instance
  have hD' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  obtain ⟨a, b, c⟩ := gaussian_values (E := E) hD
  obtain ⟨-, -, h⟩ := omega_L contDiff_L0 hD (memLp_dots (E := E) hD)
    (by rw [var_L0]; linarith)
  rwa [c, a] at h

end RTS.FlowOmegaGauss
