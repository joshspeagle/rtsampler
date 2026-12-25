import RTS.Langevin.FixedDimension.FixedDimensionStatement
/-!
# `res:finiteD`(i) in the coordinates of the sampler

`dkd a σ z ζ` is one DKD step (`Sampler.DKD`, `Sampler.run`) of arc `a` from `z = (x, u)` on `N(0, I_D)`, with the noisy score
`-y + σ ζ` and the coupling `1/(D-1)`. `Stat a σ ρ` says that the law `ρ` of `(x, u)` is stationary when every step draws a new
standard Gaussian `ζ`. `stat_iff` shows that these laws are the laws `Stationary h σ √D (D/(D-1)) 0` of `(x/√D, u)` for the arc
`a = h √D`. `finiteD_sampler` is `res:finiteD`(i) and `one_law_sampler` is `lem:fd-unique`, both for this chain. `finiteD_first`
is the statement for the first coordinate of `ℝ^D`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDSampler
open Sampler NoisyStep StepMoments Existence FinDBase FinDThm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- One DKD step of the sampler, of arc `a`, on `N(0, I_D)` with score noise `σ ζ`. -/
noncomputable def dkd (a σ : ℝ) (z : Phase E) (ζ : E) : Phase E :=
  Sampler.run (fun (ζ : E) (y : E) => (dd - 1)⁻¹ • (-y + σ • ζ)) ((DKD a).map fun m => (m, ζ)) z

/-- Change of the unit of length. -/
noncomputable def scl (r : ℝ) (z : Phase E) : Phase E := (r • z.1, z.2)

theorem scl_scl {r : ℝ} (r0 : r ≠ 0) (z : Phase E) : scl r (scl r⁻¹ z) = z := by
  simp [scl, smul_smul, mul_inv_cancel₀ r0]

theorem scl_scl' {r : ℝ} (r0 : r ≠ 0) (z : Phase E) : scl r⁻¹ (scl r z) = z := by
  simp [scl, smul_smul, inv_mul_cancel₀ r0]

/-- **The step of the sampler** in the variables `(x/√D, u)`. -/
theorem dkd_scl (hE : 2 ≤ Module.finrank ℝ E) (h σ : ℝ) (s : Phase E) (ζ : E) :
    dkd (h * √dd) σ (scl √dd s) ζ = scl √dd (stp h (dd / (dd - 1) * h * (σ / √dd)) (dd / (dd - 1) * h) s ζ) := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hE
  have d1 : dd - 1 ≠ 0 := by linarith
  have s0 : √dd ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  have ss : √dd * √dd = dd := mul_self_sqrt (by linarith)
  have e1 : √dd • s.1 + (h * √dd / 2) • (s.2 : E) = √dd • md h s := by
    rw [md, smul_add, smul_smul]; congr 2; ring
  have e2 : (h * √dd) • ((dd - 1)⁻¹ • (-(√dd • md h s) + σ • ζ)) =
      -((dd / (dd - 1) * h) • md h s) + (dd / (dd - 1) * h * (σ / √dd)) • ζ := by
    simp only [smul_add, smul_neg, smul_smul]
    congr 2
    · congr 1
      rw [div_eq_mul_inv]; linear_combination (h * (dd - 1)⁻¹) * ss
    · field_simp
      rw [sq, ss]
  simp only [dkd, DKD, List.map_cons, List.map_nil, Sampler.run, act, scl, e1, e2]
  rw [stp, nd]
  refine Prod.ext ?_ rfl
  simp only [smul_add, smul_smul]
  congr 2; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `ρ` is a stationary law of the chain whose steps are `dkd a σ` with independent standard Gaussian vectors `ζ`. -/
def Stat (a σ : ℝ) (ρ : Measure (Phase E)) : Prop := (ρ.prod (stdGaussian E)).map (fun p => dkd a σ p.1 p.2) = ρ

theorem measurable_scl (r : ℝ) : Measurable (scl r : Phase E → Phase E) := by
  have : Continuous (scl r : Phase E → Phase E) := by unfold scl; fun_prop
  exact this.measurable

theorem prob_scl (r : ℝ) (ρ : Measure (Phase E)) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (ρ.map (scl r)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_scl r).aemeasurable).mpr inferInstance

theorem map_scl {r : ℝ} (r0 : r ≠ 0) (ρ : Measure (Phase E)) : (ρ.map (scl r⁻¹)).map (scl r) = ρ := by
  rw [Measure.map_map (measurable_scl _) (measurable_scl _)]
  have : (scl r ∘ scl r⁻¹ : Phase E → Phase E) = id := funext fun z => scl_scl r0 z
  rw [this, Measure.map_id]

theorem map_scl' {r : ℝ} (r0 : r ≠ 0) (ρ : Measure (Phase E)) : (ρ.map (scl r)).map (scl r⁻¹) = ρ := by
  rw [Measure.map_map (measurable_scl _) (measurable_scl _)]
  have : (scl r⁻¹ ∘ scl r : Phase E → Phase E) = id := funext fun z => scl_scl' r0 z
  rw [this, Measure.map_id]

theorem PK_map (h τ b : ℝ) (μ : Measure (E × Dir E)) [SFinite μ] :
    (μ.prod (stdGaussian E)).map (fun p => stp h τ b p.1 p.2) = PK E h τ b ∘ₘ μ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m0 : Measurable fun p : (E × Dir E) × E => f (stp h τ b p.1 p.2) := hf.comp (measurable_stp h τ b)
  rw [lintegral_map hf (measurable_stp h τ b), Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    lintegral_prod _ m0.aemeasurable]
  exact lintegral_congr fun s => (lint_PK h τ b hf s).symm

/-- **Stationary laws in both coordinates.** -/
theorem stat_iff (hE : 2 ≤ Module.finrank ℝ E) (h σ : ℝ) (μ : Measure (E × Dir E)) [SFinite μ] :
    Stationary h σ √dd (dd / (dd - 1)) 0 μ ↔ Stat (h * √dd) σ (μ.map (scl √dd)) := by
  have s0 : √dd ≠ 0 := (sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Module.finrank ℝ E))).ne'
  set τ := dd / (dd - 1) * h * (σ / √dd) with hτ
  set b := dd / (dd - 1) * h with hb
  have ms := measurable_scl (E := E) √dd
  have mst := measurable_stp (E := E) h τ b
  have key : ((μ.map (scl √dd)).prod (stdGaussian E)).map (fun p => dkd (h * √dd) σ p.1 p.2) = (PK E h τ b ∘ₘ μ).map
      (scl √dd) := by
    have e : (fun p : Phase E × E => dkd (h * √dd) σ p.1 p.2) =
        scl √dd ∘ (fun p : Phase E × E => stp h τ b p.1 p.2) ∘ Prod.map (scl (√dd)⁻¹) id := by
      funext p
      simp only [Function.comp, Prod.map, id]
      rw [← dkd_scl hE, scl_scl s0]
    have m1 : Measurable (Prod.map (scl (√dd)⁻¹) id : Phase E × E → Phase E × E) := (measurable_scl _).prodMap measurable_id
    have e2 : (μ.map (scl √dd)).prod (stdGaussian E) = (μ.prod (stdGaussian E)).map (Prod.map (scl √dd) id) := by
      conv_lhs => rw [← Measure.map_id (μ := stdGaussian E)]
      exact Measure.map_prod_map _ _ ms measurable_id
    rw [e, ← PK_map, Measure.map_map ms mst, e2, Measure.map_map (ms.comp (mst.comp m1)) (ms.prodMap measurable_id)]
    congr 1
    funext p
    simp only [Function.comp, Prod.map, id]
    rw [scl_scl' s0]
  rw [stationary_iff, Stat, key]
  refine ⟨fun H => by rw [H], fun H => ?_⟩
  have := congrArg (Measure.map (scl (√dd)⁻¹)) H
  rwa [map_scl' s0, map_scl' s0] at this

theorem inv_scl {μ : Measure (E × Dir E)} (H : Inv μ) (r : ℝ) : Inv (μ.map (scl r)) := fun g => by
  have mg := (continuous_rotS g).measurable
  have e : (rotS g ∘ scl r : Phase E → Phase E) = scl r ∘ rotS g := by funext z; simp [rotS, scl]
  rw [Measure.map_map mg (measurable_scl r), e, ← Measure.map_map (measurable_scl r) mg, H g]

/-- **At most one stationary law** of the sampler without refreshment on `N(0, I_D)`, for every arc and every noise level,
`D ≥ 2`. -/
theorem one_law_sampler (hE : 2 ≤ Module.finrank ℝ E) {a σ : ℝ} (a0 : 0 < a) (σ0 : 0 < σ) {ρ : Measure (Phase E)}
    [IsProbabilityMeasure ρ]
    (hρ : Stat a σ ρ) : Inv ρ ∧ ∀ ρ' : Measure (Phase E), IsProbabilityMeasure ρ' → Stat a σ ρ' → ρ' = ρ := by
  have sp : 0 < √dd := sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Module.finrank ℝ E))
  have ea : a / √dd * √dd = a := div_mul_cancel₀ _ sp.ne'
  have tr : ∀ ρ' : Measure (Phase E), IsProbabilityMeasure ρ' → Stat a σ ρ' →
      Stationary (a / √dd) σ √dd (dd / (dd - 1)) 0 (ρ'.map (scl (√dd)⁻¹)) := fun ρ' _ H => by
    have := prob_scl (√dd)⁻¹ ρ'
    rw [stat_iff hE, ea, map_scl sp.ne']; exact H
  have p1 := prob_scl (√dd)⁻¹ ρ
  obtain ⟨i, uq⟩ := one_law hE (div_pos a0 sp) σ0 (tr ρ inferInstance hρ)
  refine ⟨by simpa only [map_scl sp.ne'] using inv_scl i √dd, fun ρ' pρ' H => ?_⟩
  have p2 := prob_scl (√dd)⁻¹ ρ'
  have := congrArg (Measure.map (scl √dd)) (uq _ p2 (tr ρ' pρ' H))
  rwa [map_scl sp.ne', map_scl sp.ne'] at this

/-- **`res:finiteD`(i) for the sampler.** The chain of DKD steps of arc `h √D` on `N(0, I_D)` with score noise `σ ζ`, at friction
`σ² h = 2 γ_n`, in a fixed dimension `D ≥ 2`. -/
theorem finiteD_sampler (hE : 2 ≤ Module.finrank ℝ E) {γn : ℝ} (γ0 : 0 < γn) : ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧ ∀ h σ : ℝ, 0 < h →
    h ≤ h₀ →
    0 < σ → σ ^ 2 * h = 2 * γn → ∃ ρ : Measure (Phase E), IsProbabilityMeasure ρ ∧ Stat (h * √dd) σ ρ ∧
      (∀ ρ' : Measure (Phase E), IsProbabilityMeasure ρ' → Stat (h * √dd) σ ρ' → ρ' = ρ) ∧ Inv ρ ∧
      |(∫ z, ‖z.1‖ ^ 2 ∂ρ) / dd - (1 + dd / (dd - 1) * (γn * h / 6))| ≤ C * h ^ 2 ∧
      ∀ e : E, ‖e‖ = 1 → |Var[fun z : Phase E => ⟪z.1, e⟫; ρ] - (1 + dd / (dd - 1) * (γn * h / 6))| ≤ C * h ^ 2 := by
  have dp : 0 < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have sp : 0 < √dd := sqrt_pos.mpr dp
  obtain ⟨h₀, C, h00, C0, H⟩ := finiteD hE γ0
  refine ⟨h₀, C, h00, C0, fun h σ h0 hh σ0 hσ => ?_⟩
  obtain ⟨μ, pμ, sμ, -, iμ, -, b1, b2⟩ := H h σ h0 hh σ0 hσ
  have ms := measurable_scl (E := E) √dd
  have p1 : IsProbabilityMeasure (μ.map (scl √dd)) := prob_scl √dd μ
  have st := (stat_iff hE h σ μ).mp sμ
  refine ⟨μ.map (scl √dd), p1, st, (one_law_sampler hE (by positivity) σ0 st).2, inv_scl iμ _, ?_, fun e he => ?_⟩
  · have mn : Measurable fun z : Phase E => ‖z.1‖ ^ 2 := by fun_prop
    rw [integral_map ms.aemeasurable mn.aestronglyMeasurable]
    have e : ∀ s : Phase E, ‖(scl √dd s).1‖ ^ 2 = dd * ‖s.1‖ ^ 2 := fun s => by
      rw [scl, norm_smul, mul_pow, norm_eq_abs, sq_abs, sq_sqrt dp.le]
    simp only [e]
    rw [integral_const_mul, mul_div_cancel_left₀ _ dp.ne']
    exact b1
  · have mi : Measurable fun z : Phase E => ⟪z.1, e⟫ := by fun_prop
    rw [variance_map mi.aemeasurable ms.aemeasurable]
    have e2 : ((fun z : Phase E => ⟪z.1, e⟫) ∘ scl √dd) = fun s : Phase E => √dd * ⟪s.1, e⟫ := by
      funext s; simp [scl, real_inner_smul_left]
    rw [e2]
    exact b2 e he

/-- **`res:finiteD`(i) as in the paper**, on `ℝ^D` with `D ≥ 2` and for the first coordinate `x₁`. -/
theorem finiteD_first {D : ℕ} (hD : 2 ≤ D) {γn : ℝ} (γ0 : 0 < γn) : ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧ ∀ h σ : ℝ, 0 < h → h ≤ h₀ →
    0 < σ →
    σ ^ 2 * h = 2 * γn → ∃ ρ : Measure (Phase (EuclideanSpace ℝ (Fin D))), IsProbabilityMeasure ρ ∧ Stat (h * √D) σ ρ ∧
      (∀ ρ' : Measure (Phase (EuclideanSpace ℝ (Fin D))), IsProbabilityMeasure ρ' → Stat (h * √D) σ ρ' → ρ' = ρ) ∧ Inv ρ ∧
      |Var[fun z => z.1 ⟨0, by omega⟩; ρ] - (1 + (D : ℝ) / (D - 1) * (γn * h / 6))| ≤ C * h ^ 2 := by
  have e : Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) = D := by simp
  obtain ⟨h₀, C, h00, C0, H⟩ := finiteD_sampler (E := EuclideanSpace ℝ (Fin D)) (by rw [e]; exact hD) γ0
  rw [e] at H
  refine ⟨h₀, C, h00, C0, fun h σ h0 hh σ0 hσ => ?_⟩
  obtain ⟨ρ, pρ, sρ, uρ, iρ, -, v⟩ := H h σ h0 hh σ0 hσ
  refine ⟨ρ, pρ, sρ, uρ, iρ, ?_⟩
  have := v (EuclideanSpace.single ⟨0, by omega⟩ 1) (by simp)
  simpa [EuclideanSpace.inner_single_right] using this

end RTS.FinDSampler
