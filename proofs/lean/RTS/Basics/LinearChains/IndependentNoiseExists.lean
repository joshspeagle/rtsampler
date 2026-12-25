import RTS.Basics.LinearChains.GaussianLinearChain
import RTS.Basics.LinearChains.BrownianMotionExists

/-!
# Independent standard normals and a Brownian motion on explicit probability spaces

The theorems on the noisy linear chain (`LinChain`, `LinChainFdd`, `LangevinLimit`) assume `LinChain.Noise w P`, and those on
the Langevin equation assume `IsBrownianReal B P`. This module shows that both hypotheses can hold, on separate spaces or on
one space.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RTS.NoiseExists

/-- The countable product of standard normal laws. -/
noncomputable def normals (m : ℕ) : Measure (ℕ × Fin m → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance (m : ℕ) : IsProbabilityMeasure (normals m) := by unfold normals; infer_instance

/-- The coordinates under the product measure are independent standard normals. -/
theorem noise_coord (m : ℕ) : LinChain.Noise (fun p (ω : ℕ × Fin m → ℝ) => ω p) (normals m) where
  law p := (measurePreserving_eval_infinitePi (fun _ : ℕ × Fin m => gaussianReal 0 1) p).hasLaw
  ind := iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id

/-- An i.i.d. family of standard normals indexed by `ℕ × Fin m` exists: `LinChain.Noise w P` holds for the coordinates of
`ℕ × Fin m → ℝ` under `normals m`. -/
theorem exists_noise (m : ℕ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (w : ℕ × Fin m → Ω → ℝ),
    IsProbabilityMeasure P ∧ LinChain.Noise w P :=
  ⟨ℕ × Fin m → ℝ, inferInstance, normals m, _, inferInstance, noise_coord m⟩

/-- A Brownian motion and an i.i.d. family of standard normals exist on one probability space, independent of each other. The
space is the product of the two canonical spaces. -/
theorem exists_brownian_noise (m : ℕ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (w : ℕ × Fin m → Ω → ℝ), IsProbabilityMeasure P ∧ IsBrownianReal B P ∧ LinChain.Noise w P ∧
      IndepFun (fun ω t => B t ω) (fun ω p => w p ω) P := by
  obtain ⟨Ω, _, P, B, _, hB, -, mB⟩ := BrownianExists.exists_brownian_continuous
  have h1 : MeasurePreserving Prod.fst (P.prod (normals m)) P := measurePreserving_fst
  have h2 : MeasurePreserving Prod.snd (P.prod (normals m)) (normals m) := measurePreserving_snd
  have law : ∀ p, HasLaw (fun ω : Ω × (ℕ × Fin m → ℝ) => ω.2 p) (gaussianReal 0 1) (P.prod (normals m)) := fun p =>
    ((noise_coord m).law p).comp h2.hasLaw
  refine ⟨Ω × (ℕ × Fin m → ℝ), inferInstance, P.prod (normals m), fun t ω => B t ω.1, fun p ω => ω.2 p, inferInstance,
    ⟨⟨fun I => (hB.hasLaw I).comp h1.hasLaw⟩, h1.quasiMeasurePreserving.ae hB.cont⟩, ⟨law, ?_⟩, ?_⟩
  · exact (iIndepFun_iff_hasLaw_Pi_infinitePi law measurable_snd.aemeasurable).2 h2.hasLaw
  · exact indepFun_prod (X := fun ω t => B t ω) (Y := fun y : ℕ × Fin m → ℝ => y) (measurable_pi_iff.2 mB) measurable_id

end RTS.NoiseExists
