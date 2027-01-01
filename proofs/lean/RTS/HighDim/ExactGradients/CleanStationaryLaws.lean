import RTS.HighDim.ExactGradients.CleanRadiusStatement
import RTS.HighDim.ExactGradients.PolarLaws
import RTS.Bias.ReferenceSamplers.ConstantFrictionChain
import RTS.Bias.Shadow.RayTracerFlows

/-!
# Stationary laws of the refreshed chain with exact gradients

For `h ≤ h₀`, `ϑ₀ ≤ K h ≤ ϑ₁ < π/√2` and large `D` the refreshed DKD chain on `N(0, I_D)` has a stationary law that is invariant
under rotations (`exists_stationary`).
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusMean

open Sampler RadialChain RadiusStep RadiusAttract RadiusRate RadiusChain RadiusExact RadiusPolar RadiusHyp

section maps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem continuous_act {B : Type*} (c : ℝ) (m : Sub × B) : Continuous (act (fun _ : B => (pull c : E → E)) m) := by
  obtain ⟨m, b⟩ := m
  cases m with
  | drift a =>
    change Continuous fun z : Phase E => (z.1 + a • (z.2 : E), z.2)
    fun_prop
  | kick a =>
    change Continuous fun z : Phase E => (z.1, KK (a • pull c z.1) z.2)
    exact continuous_fst.prodMk (ShadowDensity.continuous_KK (by unfold pull; fun_prop) continuous_snd)

theorem continuous_run {B : Type*} (c : ℝ) (l : List (Sub × B)) : Continuous (run (fun _ : B => (pull c : E → E)) l) := by
  induction l with
  | nil => exact continuous_id
  | cons m l ih => exact ih.comp (continuous_act c m)

theorem ray_continuous (ε : ℝ) (K : ℕ) : Continuous (ray E ε K) := continuous_run _ _

omit [FiniteDimensional ℝ E] in
theorem ray_equiv (ε : ℝ) (K : ℕ) : Equiv (ray E ε K) := fun g z => run_rot _ _ g z

end maps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem invariant_of_push [Nontrivial E] {Ψ : Phase E → Phase E} (hΨ : Measurable Ψ) {μ : Measure E} [IsProbabilityMeasure μ]
    (h : ConstFrictionChain.push (fun p : E × Dir E => (Ψ p).1) (unif E) μ = μ) : (ends Ψ).Invariant μ := by
  change μ.bind (ends Ψ) = μ
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_bind (ends Ψ).aemeasurable hf.aemeasurable]
  conv_rhs => rw [← h, ConstFrictionChain.lint_push (F := fun p : E × Dir E => (Ψ p).1) (measurable_fst.comp hΨ) hf]
  exact lintegral_congr fun x => RadiusPolar.lint_ends hΨ hf x

theorem push_of_invariant [Nontrivial E] {Ψ : Phase E → Phase E} (hΨ : Measurable Ψ) {μ : Measure E} [IsProbabilityMeasure μ]
    (h : (ends Ψ).Invariant μ) : (μ.prod (unif E)).map (fun p : E × Dir E => (Ψ p).1) = μ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [invariant_lintegral h hf]
  have := ConstFrictionChain.lint_push (F := fun p : E × Dir E => (Ψ p).1) (γ := unif E) (μ := μ) (measurable_fst.comp hΨ) hf
  rw [ConstFrictionChain.push] at this
  rw [this]
  exact (lintegral_congr fun x => RadiusPolar.lint_ends hΨ hf x).symm

/-- The Lyapunov function has compact level sets. -/
theorem level_compact {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    IsCompact {x : E | ENNReal.ofReal (exp (t * √(rad s x))) ≤ r} := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have w0 : 0 < √s := sqrt_pos.mpr hs
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine isClosed_le ?_ continuous_const
    unfold rad
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  · refine (Metric.isBounded_closedBall (x := (0 : E)) (r := r.toReal * √s / t)).subset fun x hx => ?_
    have h1 : exp (t * √(rad s x)) ≤ r.toReal := (ENNReal.ofReal_le_iff_le_toReal hr).mp hx
    have h2 := add_one_le_exp (t * √(rad s x))
    have h3 : √(rad s x) = ‖x‖ / √s := by rw [rad, sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg x)]
    rw [h3] at h1 h2
    rw [mem_closedBall_zero_iff, le_div_iff₀ ht]
    have h4 : t * (‖x‖ / √s) ≤ r.toReal := by linarith
    rw [mul_div_assoc', div_le_iff₀ w0] at h4
    linarith

/-- **Existence.** For large `D` the refreshed chain has a stationary law that is invariant under rotations. -/
theorem exists_stationary {ϑ₀ ϑ₁ : ℝ} (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) (hϑ₁ : ϑ₁ * √2 < π) :
    ∃ h₀, 0 < h₀ ∧ ∃ D₀ : ℕ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], D₀ ≤ Module.finrank ℝ E → ∀ (h : ℝ) (K : ℕ), 0 < h → h ≤ h₀ →
      ϑ₀ ≤ K * h → K * h ≤ ϑ₁ →
      ∃ μ : Measure E, IsProbabilityMeasure μ ∧ (ends (ray E (√(Module.finrank ℝ E) * h) K)).Invariant μ ∧ Rot μ := by
  obtain ⟨ϑ, M₀, M, M₁, Λ, θ, N, Rs, ϑp, hM₀, sM, M0, hM, hM₁, Λ0, θ0, hN, h₀, h00, h08, H⟩ := setup hϑ h01 hϑ₁
  obtain ⟨D₀, h480, hD⟩ := H 0
  refine ⟨h₀, h00, D₀, ?_⟩
  intro E _ _ _ _ _ hE h K h0 hh k0 k1
  obtain ⟨D, eD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D480 : 480 ≤ D := by rw [eD]; exact_mod_cast h480.trans hE
  have hfin : 480 ≤ Module.finrank ℝ E := h480.trans hE
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨q1, q2, q3, q4, At⟩, r1, r2, r3⟩ := hD D (by rw [eD]; exact_mod_cast hE) h K h0 hh k0 k1
  rw [← eD]
  obtain ⟨h', eh⟩ : ∃ h', h' = √D * h / √(D - 1) := ⟨_, rfl⟩
  rw [← eh] at q1 q2 q3 q4 At
  have s0 : 0 < D - 1 := by linarith
  have w0 : 0 < √(D - 1) := sqrt_pos.mpr s0
  have eε : √D * h = √(D - 1) * h' := by rw [eh]; field_simp
  rw [eε]
  have es : D - 1 = (Module.finrank ℝ E : ℝ) - 1 := by rw [eD]
  obtain ⟨t, ht⟩ : ∃ t, t = θ * D := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = exp (t * (√M₀ + ϑ)) := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by rw [hB]; exact one_le_exp (by positivity)
  have mR := ray_measurable (E := E) (√(D - 1) * h') K
  obtain ⟨μ, pμ, inv⟩ := ConstFrictionChain.exists_stationary (F := fun p : E × Dir E => (ray E (√(D - 1) * h') K p).1)
    (measurable_fst.comp mR) (fun u => (continuous_fst.comp (ray_continuous _ _)).comp
        (by fun_prop : Continuous fun x : E => (x, u)))
    (γ := unif E) (V := fun x => ENNReal.ofReal (exp (t * √(rad (D - 1) x))))
    (by have := rad_measurable (E := E) (D - 1); fun_prop) (fun r hr => level_compact s0 t0 hr)
    (q := ENNReal.ofReal (1 / 2)) (b := ENNReal.ofReal B) (K := ENNReal.ofReal (2 * B))
    (fun x => by
      have := drift_step At hM₀ es s0 q1 q3 t0.le (by rw [ht]; exact r2) (by rw [ht, ← eD]; exact r3) x
      rw [RadiusPolar.lint_ends mR (by have := rad_measurable (E := E) (D - 1); fun_prop), ← hB] at this
      exact this)
    (by rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by linarith) (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith))
    ENNReal.ofReal_ne_top (x₀ := 0)
    (ENNReal.ofReal_le_ofReal (by simp only [rad, norm_zero]; norm_num; linarith))
  have i2 := spin_invariant mR (ray_equiv _ _) (invariant_of_push mR inv)
  exact ⟨spin μ, inferInstance, i2, spin_rot μ⟩

end RTS.RadiusMean
