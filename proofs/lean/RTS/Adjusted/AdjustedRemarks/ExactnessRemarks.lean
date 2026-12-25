import RTS.Dynamics.ProductTargets.GaussianEnergyLimitMean
import RTS.Adjusted.Exactness.FullPartialRefresh
import RTS.Bias.Shadow.ShadowGaussianFourthOrder
import RTS.Dynamics.Flow.FlowReversalGaussian
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# Sentences around the exactness theorem and the energy error (paper: running text of section 4 and appendix D)

* `density_condition`: the sentence after `def:paired` on densities and Jacobians.
* `flip_overwritten`: under full refreshes the flip of a rejected move has no effect on the next state.
* `fluct_normal`: `N(t²/2, t²)` satisfies the fluctuation relation for every `t ≥ 0`.
* `var_increment`, `shadow_variance`: the variance of `φ(φ_S z₀) - φ(z₀)`, and its value on `N(0, I_D)`.
* `coupling_moment`: along a stationary trajectory `E (u·s)² = E |s|² / D` at every time.
-/

open MeasureTheory Measure Real Set ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.TextAdjBasic

open Sampler

/-! ### Densities and Jacobians -/

/-- The sentence after `def:paired`: if `ϱ` has the density `p > 0` with respect to `μ` and `Ψ` has the Jacobian `J > 0`, the
third condition of `eq:paired` holds with `W(z) = -log (p(Ψ z) J(z) / p(z))`. -/
theorem density_condition {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {p J : Y → ℝ} {Ψ : Y → Y} (hΨ : Measurable Ψ)
    (hp : Measurable p) (hJ : Measurable J) (p0 : ∀ z, 0 < p z) (J0 : ∀ z, 0 < J z)
    (cv : ∀ f : Y → ℝ≥0∞, Measurable f → ∫⁻ z, f (Ψ z) * ENNReal.ofReal (J z) ∂μ = ∫⁻ z, f z ∂μ)
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    let W := fun z => -log (p (Ψ z) * J z / p z)
    ∫⁻ z, f (Ψ z) * ENNReal.ofReal (exp (-W z)) ∂μ.withDensity (fun z => ENNReal.ofReal (p z)) =
      ∫⁻ z, f z ∂μ.withDensity (fun z => ENNReal.ofReal (p z)) := by
  intro W
  have mp : Measurable fun z => ENNReal.ofReal (p z) := hp.ennreal_ofReal
  have mW : Measurable W := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ mp (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ mp hf,
    ← cv _ (mp.mul hf)]
  refine lintegral_congr fun z => ?_
  have h : 0 < p (Ψ z) * J z / p z := div_pos (mul_pos (p0 _) (J0 z)) (p0 z)
  have e : p z * (p (Ψ z) * J z / p z) = p (Ψ z) * J z := by field_simp [(p0 z).ne']
  simp only [Pi.mul_apply, W]
  rw [neg_neg, exp_log h, mul_left_comm, ← ENNReal.ofReal_mul (p0 z).le, e, ENNReal.ofReal_mul (p0 _).le]
  ring

/-! ### Rejections before a full refresh -/

section Flip

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E]

/-- After the full refresh, a state and its flip have the same law. -/
theorem refresh_flip (z : Phase E) :
    Refreshes.lift (Kernel.const (Dir E) (unif E)) (Sampler.flip z) = Refreshes.lift (Kernel.const (Dir E) (unif E)) z := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Refreshes.lintegral_lift _ hf, Refreshes.lintegral_lift _ hf]
  rfl

/-- Under full boundary refreshes the flip of a rejected move is overwritten by the next draw: the move that accepts `Ψ z` with
probability `a` and otherwise flips the direction, and the move that otherwise stays, lead to the same law after the refresh. -/
theorem flip_overwritten (a : ℝ≥0∞) (z z' : Phase E) :
    let O := Refreshes.lift (Kernel.const (Dir E) (unif E))
    a • O z' + (1 - a) • O (Sampler.flip z) = a • O z' + (1 - a) • O z := by
  intro O
  rw [refresh_flip]

end Flip

/-! ### The fluctuation relation of the normal law -/

/-- The sentence after the definition of the relation: `N(t²/2, t²)` satisfies it for every `t ≥ 0`. -/
theorem fluct_normal (t : NNReal) : Acceptance.Fluct (gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · intro f hf
    have : gaussianReal ((((0 : NNReal) : ℝ)) ^ 2 / 2) (0 ^ 2) = dirac 0 := by simp
    rw [this, lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ hf]
    simp
  · exact Acceptance.fluct_gaussian ht

/-! ### The variance of an increment along the flow -/

section Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E]

open FlowMap FlowInvariance GaussianStart FlowVarW ShadowThm ShadowGauss KdkGeneral

/-- `Var[φ(φ_S z₀) - φ(z₀)] = 2 Var φ (1 - Corr(φ(z₀), φ(φ_S z₀)))` for the flow of any score, started in `ρ₀`. -/
theorem var_increment {L : E → ℝ} {s : E → E} (h : Score L s) (hD : 2 ≤ Module.finrank ℝ E) [IsProbabilityMeasure (rho L)]
    {φ : Phase E → ℝ} (hφ : MemLp φ 2 (rho L)) (hv : Var[φ; rho L] ≠ 0) (S : ℝ) :
    let T := flow (fun x => (cod E : ℝ)⁻¹ • s x) S
    Var[fun z => φ (T z) - φ z; rho L] = 2 * Var[φ; rho L] * (1 - cov[fun z => φ (T z), φ; rho L] / Var[φ; rho L]) := by
  intro T
  have mp : MeasurePreserving T (rho L) (rho L) := flow_target h hD S
  have hT : MemLp (fun z => φ (T z)) 2 (rho L) := hφ.comp_measurePreserving mp
  have e : Var[fun z => φ (T z); rho L] = Var[φ; rho L] := by
    have := variance_map (X := φ) (Y := T) (μ := rho L) (by rw [mp.map_eq]; exact hφ.aestronglyMeasurable.aemeasurable)
      mp.measurable.aemeasurable
    rw [mp.map_eq] at this
    exact this.symm
  have := variance_sub hT hφ
  rw [show (fun z => φ (T z) - φ z) = (fun z => φ (T z)) - φ from rfl, this, e]
  field_simp
  ring

/-- The shadow function on `N(0, I_D)`: `Var φ = 1/(72 (D-1))`, so `2 h⁴ Var φ = h⁴/(36 (D-1))`, the correlation of `φ` over
an arc is `r_m`, and the leading term `-h² (φ(φ_S z₀) - φ(z₀))` of the energy error has the variance `h⁴ (1 - r_m(S)) / (36
(D-1))`. -/
theorem shadow_variance (hD : 2 ≤ Module.finrank ℝ E) (S h : ℝ) :
    let φ := fun z : Phase E => phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2
    let T := flow (G E) S
    Var[φ; rho L0] = 1 / (72 * ((Module.finrank ℝ E : ℝ) - 1)) ∧
      2 * h ^ 4 * Var[φ; rho L0] = h ^ 4 / (36 * ((Module.finrank ℝ E : ℝ) - 1)) ∧
      cov[fun z => φ (T z), φ; rho L0] / Var[φ; rho L0] = rm E S ∧
      Var[fun z => -h ^ 2 * (φ (T z) - φ z); rho L0] = h ^ 4 / (36 * ((Module.finrank ℝ E : ℝ) - 1)) * (1 - rm E S) := by
  intro φ T
  have : IsProbabilityMeasure (rho (L0 : E → ℝ)) := by rw [rho_L0]; infer_instance
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have c : (cod E : ℝ) = n := by unfold cod; rw [hn]; simp
  have eD : (Module.finrank ℝ E : ℝ) - 1 = n := by rw [hn]; push_cast; ring
  have mp : MeasurePreserving T (rho L0) (rho L0) := flow_G hD S
  have hm : MemLp (mm : Phase E → ℝ) 2 (rho L0) := memLp_mm 2 two_ne_zero
  have hmT : MemLp (fun z => mm (T z)) 2 (rho (L0 : E → ℝ)) := hm.comp_measurePreserving mp
  have eφ : φ = fun z => -(1 / 24) + (n : ℝ)⁻¹ / 12 * mm z := funext fun z => by
    simp only [φ]; rw [phiD_L0, c]
  have vm := (moments_mm hn).2
  have a1 : Var[φ; rho L0] = 1 / (72 * n) := by
    rw [eφ, variance_const_add (by exact (measurable_mm.const_mul _).aestronglyMeasurable), variance_const_mul, vm]
    field_simp; norm_num
  have a3 : cov[fun z => φ (T z), φ; rho L0] = ((n : ℝ)⁻¹ / 12) ^ 2 * cov[fun z => mm (T z), mm; rho L0] := by
    simp only [eφ]
    rw [covariance_const_add_left (hmT.integrable one_le_two |>.const_mul _),
      covariance_const_add_right (hm.integrable one_le_two |>.const_mul _), covariance_const_mul_left,
          covariance_const_mul_right]
    ring
  have a4 : Var[fun z => mm (T z) - mm z; rho L0] = 4 * n * (1 - rm E S) := by
    obtain ⟨-, i1, -, i2⟩ := reversal hD S
    have mΔ : Measurable fun z : Phase E => mm (T z) - mm z := (measurable_mm.comp mp.measurable).sub measurable_mm
    rw [variance_eq_integral mΔ.aemeasurable, i1]
    simp only [sub_zero]
    rw [i2, eD]
  rw [eD]
  refine ⟨a1, ?_, ?_, ?_⟩
  · rw [a1]; field_simp; ring
  · rw [a3, a1, rm, vm]; field_simp; ring
  · have : (fun z => -h ^ 2 * (φ (T z) - φ z)) = fun z => (-h ^ 2 * ((n : ℝ)⁻¹ / 12)) * (mm (T z) - mm z) := funext fun z => by
      simp only [eφ]; ring
    rw [this, variance_const_mul, a4]
    field_simp; ring

/-- The coupling of the coordinates along a stationary trajectory: `E (u_t·s(x_t))² = E |s|² / D` at every `t`. -/
theorem coupling_moment {L : E → ℝ} {s : E → E} (h : Score L s) (hD : 2 ≤ Module.finrank ℝ E) [IsProbabilityMeasure (rho L)]
    (hi : Integrable (fun x => ‖s x‖ ^ 2) ((volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x)))) (t : ℝ) :
    let z' := flow (fun x => (cod E : ℝ)⁻¹ • s x) t
    ∫ z, ⟪((z' z).2 : E), s (z' z).1⟫ ^ 2 ∂rho L =
      (∫ x, ‖s x‖ ^ 2 ∂(volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x))) / Module.finrank ℝ E := by
  intro z'
  have mp : MeasurePreserving z' (rho L) (rho L) := flow_target h hD t
  have cs : Continuous s := h.lip.continuous
  have m : Measurable fun z : Phase E => ⟪(z.2 : E), s z.1⟫ ^ 2 := by fun_prop
  have e : ∫ z, ⟪((z' z).2 : E), s (z' z).1⟫ ^ 2 ∂rho L = ∫ z : Phase E, ⟪(z.2 : E), s z.1⟫ ^ 2 ∂rho L := by
    conv_rhs => rw [← mp.map_eq]
    rw [integral_map mp.measurable.aemeasurable m.aestronglyMeasurable]
  rw [e, rho]
  have i : Integrable (fun z : Phase E => ⟪(z.2 : E), s z.1⟫ ^ 2)
      (((volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x))).prod (unif E)) := by
    refine (hi.comp_fst (unif E)).mono m.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq_le_sq, abs_norm]
    exact (abs_real_inner_le_norm _ _).trans (by rw [norm_dir, one_mul])
  rw [integral_prod _ i]
  simp only [SphereMoments.second]
  rw [integral_div]

end Flow

end RTS.TextAdjBasic
