import RTS.Concentration.FixedStep.ConcentrationStatement
import RTS.Concentration.FixedStep.OrbitRadiusExpansion
import RTS.Concentration.FixedStep.RotationalSymmetry

/-!
# Sequences of chains (paper: `thm:concentration`(ii), `res:finiteD`(ii))

`Seq` is a sequence of chains as in the theorem: state spaces of dimension `D → ∞`, refresh levels with `ν² D → T`, and any
stationary laws. `exists_seq` gives such sequences. `var_coord`: under a law that is invariant under rotations every coordinate
of `x` has the variance `E|x|²/D`. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.NfxConc

open Sampler NoisyStep StepMoments StepDrift Existence

/-- A sequence of chains as in `thm:concentration`. States are `(x/√D, u)`, and for large `n` the law `μ n` is stationary for
the step with `d = √D` and `κ = D / (D - 1)`. -/
structure Seq (h σ T : ℝ) (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] (ν : ℕ → ℝ)
    (μ : ∀ n, Measure (E n × Dir (E n))) : Prop where
  dim : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop
  nonneg : ∀ n, 0 ≤ ν n
  refr : Tendsto (fun n => ν n ^ 2 * (Module.finrank ℝ (E n) : ℝ)) atTop (𝓝 T)
  law : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n) ∧ Stationary h σ √(Module.finrank ℝ (E n) : ℝ)
    ((Module.finrank ℝ (E n) : ℝ) / ((Module.finrank ℝ (E n) : ℝ) - 1)) (ν n) (μ n)

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The parameters of one chain of dimension `D ≥ 16`. -/
theorem par {h σ T ν : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hD : 16 ≤ Module.finrank ℝ E) (hν : 0 ≤ ν)
    (c : |ν ^ 2 * (Module.finrank ℝ E : ℝ) - T| ≤ 1) :
    Par E h σ T √(Module.finrank ℝ E : ℝ) ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) ν := by
  have sq : √(Module.finrank ℝ E : ℝ) ^ 2 = Module.finrank ℝ E := sq_sqrt (Nat.cast_nonneg _)
  exact ⟨h0, hσ, hT, sqrt_nonneg _, sq, hD, by rw [sq], hν, by rwa [sq]⟩

/-- Under a law that is invariant under rotations the coordinate `x·e = √D (x/√D)·e` has variance `E |x|² / D`. -/
theorem var_coord [Nontrivial E] {μ : Measure (E × Dir E)} [IsProbabilityMeasure μ] (hμ : Inv μ)
    (h2 : Integrable (fun s : E × Dir E => ‖s.1‖ ^ 2) μ) {e : E} (he : ‖e‖ = 1) :
    Var[fun s : E × Dir E => √(Module.finrank ℝ E : ℝ) * ⟪s.1, e⟫; μ] = ∫ s, ‖s.1‖ ^ 2 ∂μ := by
  have m1 : AEMeasurable (Prod.fst : E × Dir E → E) μ := measurable_fst.aemeasurable
  have pr : IsProbabilityMeasure (μ.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff m1).mpr inferInstance
  have rot : ∀ g : E ≃ₗᵢ[ℝ] E, (μ.map Prod.fst).map g = μ.map Prod.fst := fun g => by
    conv_rhs => rw [← hμ g]
    rw [Measure.map_map g.continuous.measurable measurable_fst, Measure.map_map measurable_fst (continuous_rotS g).measurable]
    rfl
  have i : Integrable (fun x : E => ‖x‖ ^ 2) (μ.map Prod.fst) :=
    (integrable_map_measure (by fun_prop) m1).mpr h2
  have k := (TextNoiseSym.coord_moments rot i he).2.2
  rw [variance_map (by fun_prop) m1, integral_map m1 (by fun_prop)] at k
  rw [variance_const_mul, sq_sqrt (Nat.cast_nonneg _)]
  change _ * Var[(fun x : E => ⟪x, e⟫) ∘ Prod.fst; μ] = _
  have D0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [k]; field_simp

end one

/-- **Such sequences exist** for every step, noise level and refresh level, with stationary laws that are invariant under
rotations. -/
theorem exists_seq {h σ T : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) :
    ∃ (ν : ℕ → ℝ) (μ : ∀ n, Measure (EuclideanSpace ℝ (Fin n) × Dir (EuclideanSpace ℝ (Fin n)))),
      Seq h σ T (fun n => EuclideanSpace ℝ (Fin n)) ν μ ∧ ∀ᶠ n in atTop, Inv (μ n) := by
  obtain ⟨D₀, H⟩ := exists_stationary h0 hσ hT
  have f : ∀ n : ℕ, Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := fun n => finrank_euclideanSpace_fin
  have e : ∀ n : ℕ, 0 < n → √(T / n) ^ 2 * (n : ℝ) = T := fun n hn => by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [sq_sqrt (by positivity)]; field_simp
  have K : ∀ n : ℕ, ∃ μ : Measure (EuclideanSpace ℝ (Fin n) × Dir (EuclideanSpace ℝ (Fin n))), 16 ≤ n → D₀ ≤ √(n : ℝ) →
      IsProbabilityMeasure μ ∧ Stationary h σ √(n : ℝ) ((n : ℝ) / ((n : ℝ) - 1)) √(T / n) μ ∧ Inv μ := fun n => by
    by_cases c : 16 ≤ n ∧ D₀ ≤ √(n : ℝ)
    · have P := par (E := EuclideanSpace ℝ (Fin n)) (ν := √(T / n)) h0 hσ hT (by rw [f]; exact c.1) (sqrt_nonneg _)
        (by rw [f, e n (by omega)]; simp)
      rw [f] at P
      obtain ⟨μ, a⟩ := H _ _ _ _ P c.2
      exact ⟨μ, fun _ _ => a⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ c⟩
  choose μ hμ using K
  have large : ∀ᶠ n : ℕ in atTop, 16 ≤ n ∧ D₀ ≤ √(n : ℝ) :=
    (eventually_ge_atTop 16).and ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop D₀)
  refine ⟨fun n => √(T / n), μ, ⟨?_, fun n => sqrt_nonneg _, ?_, ?_⟩, large.mono fun n c => (hμ n c.1 c.2).2.2⟩
  · simp only [f]; exact tendsto_id
  · simp only [f]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (e n hn).symm
  · filter_upwards [large] with n c
    rw [f]
    exact ⟨(hμ n c.1 c.2).1, (hμ n c.1 c.2).2.1⟩

end RTS.NfxConc
