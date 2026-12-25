import RTS.Concentration.Coordinates.AnisotropicNoiseMoments
import RTS.Basics.LinearChains.ObservableLimits
import RTS.Basics.LinearChains.LinearChainLaw

/-!
# Independent copies (paper: `thm:limit`(i))

The noise seen by orthonormal directions is a family of independent standard normal variables. A map that acts on each component
of a tuple with its own input keeps product laws, and the laws of its paths are products of the laws of the component paths.
-/

open MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordInput

open CoordNoise CoordPath CoordWeak StepMoments

section gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ}

/-- The components of a standard normal vector along orthonormal directions. -/
theorem gauss_coords {f : Fin k → E} (hf : Orthonormal ℝ f) :
    (stdGaussian E).map (fun ζ j => ⟪f j, ζ⟫) = Measure.pi fun _ : Fin k => gaussianReal 0 1 := by
  have mg : Measurable fun (ζ : E) (j : Fin k) => ⟪f j, ζ⟫ := measurable_pi_iff.mpr fun j => by fun_prop
  haveI : IsProbabilityMeasure ((stdGaussian E).map fun (ζ : E) (j : Fin k) => ⟪f j, ζ⟫) :=
    (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance
  have hb : LinearLaw.block ℝ (1 : Matrix (Fin k) (Fin k) ℝ) = Measure.pi fun _ : Fin k => gaussianReal 0 1 := by
    have e : ⇑(LinearLaw.act (E := ℝ) (1 : Matrix (Fin k) (Fin k) ℝ)) = id := by
      funext z i; simp [LinearLaw.act_apply, Matrix.one_apply]
    rw [LinearLaw.block, e, Measure.map_id, std_real]
  rw [← hb]
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [LinearLaw.charFunDual_block, charFunDual_apply, integral_map mg.aemeasurable (by fun_prop)]
  have e1 : ∀ ζ : E, L (fun j => ⟪f j, ζ⟫) = ⟪ζ, ∑ j, LinearLaw.rep L j • f j⟫ := fun ζ => by
    rw [LinearLaw.rep_apply, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, real_inner_comm ζ]
    simp [mul_comm]
  simp only [e1]
  rw [← charFun_apply, charFun_stdGaussian]
  have e2 : ‖∑ j, LinearLaw.rep L j • f j‖ ^ 2 = ∑ i, ∑ j,
      ((1 : Matrix (Fin k) (Fin k) ℝ) * (1 : Matrix (Fin k) (Fin k) ℝ).transpose) i j *
      ⟪LinearLaw.rep L i, LinearLaw.rep L j⟫ := by
    rw [← real_inner_self_eq_norm_sq, hf.inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.one_apply, hj.symm]) (by simp)]
    simp [sq]
  rw [← e2]
  congr 1
  push_cast
  ring

theorem vec_meas {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => (![f ω, g ω] : Fin 2 → ℝ) := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact hf
  · exact hg

theorem vec_law : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun x : ℝ × ℝ => (![x.1, x.2] : Fin 2 → ℝ)) =
    Measure.pi fun _ : Fin 2 => gaussianReal 0 1 := by
  have h := (measurePreserving_finTwoArrow (gaussianReal 0 1)).symm.map_eq
  rw [← h]; rfl

/-- **The noise of `k` coordinates.** -/
theorem inputs_law {f e : Fin k → E} (hf : Orthonormal ℝ f) (he : Orthonormal ℝ e) :
    (NL E).map (fun ω j => (![⟪f j, ω.1⟫, ⟪e j, ω.2⟫] : Fin 2 → ℝ)) =
      Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin 2 => gaussianReal 0 1 := by
  have mf : ∀ {f : Fin k → E}, Measurable fun (ζ : E) (j : Fin k) => ⟪f j, ζ⟫ := fun {f} => measurable_pi_iff.mpr fun j =>
    by fun_prop
  have mv : Measurable fun x : ℝ × ℝ => (![x.1, x.2] : Fin 2 → ℝ) := vec_meas measurable_fst measurable_snd
  have mV : Measurable fun (p : (Fin k → ℝ) × (Fin k → ℝ)) (j : Fin k) => (![p.1 j, p.2 j] : Fin 2 → ℝ) :=
    measurable_pi_iff.mpr fun j => vec_meas ((measurable_pi_apply j).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)
  have e0 : (fun (ω : E × E) (j : Fin k) => (![⟪f j, ω.1⟫, ⟪e j, ω.2⟫] : Fin 2 → ℝ)) =
      (fun (p : (Fin k → ℝ) × (Fin k → ℝ)) (j : Fin k) => (![p.1 j, p.2 j] : Fin 2 → ℝ)) ∘
        Prod.map (fun (ζ : E) (j : Fin k) => ⟪f j, ζ⟫) (fun (ζ : E) (j : Fin k) => ⟪e j, ζ⟫) := rfl
  have hA := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k) (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  rw [e0, ← Measure.map_map mV (mf.prodMap mf), NL, ← Measure.map_prod_map _ _ mf mf, gauss_coords hf, gauss_coords he,
    ← hA.map_eq, Measure.map_map mV hA.measurable]
  have e1 : (fun (p : (Fin k → ℝ) × (Fin k → ℝ)) (j : Fin k) => (![p.1 j, p.2 j] : Fin 2 → ℝ)) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)) = fun (q : Fin k → ℝ × ℝ) j => (![(q j).1, (q j).2] : Fin 2 → ℝ) :=
        rfl
  haveI : ∀ _ : Fin k, SigmaFinite (((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun x : ℝ × ℝ =>
    (![x.1, x.2] : Fin 2 → ℝ)) :=
    fun _ => by rw [vec_law]; infer_instance
  rw [e1, Measure.pi_map_pi (μ := fun _ : Fin k => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (f := fun _ (x : ℝ × ℝ) => (![x.1, x.2] : Fin 2 → ℝ)) fun _ => mv.aemeasurable]
  congr 1
  funext _
  exact vec_law

end gauss

section product

variable {k : ℕ} {F Θ : Type*} [MeasurableSpace F] [MeasurableSpace Θ] {g : Fin k → F × Θ → F} {κ : Measure Θ}
    [IsProbabilityMeasure κ]
  {l : Fin k → Measure F} [∀ j, IsProbabilityMeasure (l j)]

/-- A map that acts on each component with its own input. -/
def prodG (g : Fin k → F × Θ → F) (p : (Fin k → F) × (Fin k → Θ)) (j : Fin k) : F := g j (p.1 j, p.2 j)

theorem measurable_prodG (mg : ∀ j, Measurable (g j)) : Measurable (prodG g) :=
  measurable_pi_iff.mpr fun j => (mg j).comp (((measurable_pi_apply j).comp measurable_fst).prodMk
    ((measurable_pi_apply j).comp measurable_snd))

theorem run_prodG (z : Fin k → F) (t : ℕ → Fin k → Θ) (m : ℕ) (j : Fin k) :
    run (prodG g) z t m j = run (g j) (z j) (fun n => t n j) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change g j (run (prodG g) z t m j, t m j) = g j (run (g j) (z j) (fun n => t n j) m, t m j)
    rw [ih]

/-- Products of stationary laws are stationary. -/
theorem stat_prod (mg : ∀ j, Measurable (g j)) (h : ∀ j, Stat (g j) κ (l j)) :
    Stat (prodG g) (Measure.pi fun _ => κ) (Measure.pi l) := by
  have hA := measurePreserving_arrowProdEquivProdArrow F Θ (Fin k) l (fun _ => κ)
  rw [Stat, law, ← hA.map_eq, Measure.map_map (measurable_prodG mg) hA.measurable]
  have e1 : prodG g ∘ (MeasurableEquiv.arrowProdEquivProdArrow F Θ (Fin k)) = fun (q : Fin k → F × Θ) j => g j (q j) := rfl
  haveI : ∀ j, SigmaFinite (((l j).prod κ).map (g j)) := fun j => by
    have : ((l j).prod κ).map (g j) = l j := h j
    rw [this]; infer_instance
  rw [e1, Measure.pi_map_pi (μ := fun j => (l j).prod κ) (f := g) fun j => (mg j).aemeasurable]
  congr 1
  funext j
  exact h j

theorem measurable_swap : Measurable fun (t : ℕ → Fin k → Θ) (j : Fin k) (m : ℕ) => t m j :=
  measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun m => (measurable_pi_apply j).comp (measurable_pi_apply m)

/-- Exchange of time and component for independent inputs. -/
theorem swap_law : (seqL (Measure.pi fun _ : Fin k => κ)).map (fun t j m => t m j) = Measure.pi fun _ : Fin k => seqL κ := by
  have h1 := Measure.infinitePi_map_curry (ι := ℕ) (κ := Fin k) (X := Θ) fun _ _ => κ
  have h2 := Measure.infinitePi_map_curry (ι := Fin k) (κ := ℕ) (X := Θ) fun _ _ => κ
  have h3 := Measure.infinitePi_map_piCongrLeft (X := fun _ : Fin k × ℕ => Θ) (fun _ => κ) (Equiv.prodComm ℕ (Fin k))
  have e1 : seqL (Measure.pi fun _ : Fin k => κ) = Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Fin k => κ := by
    rw [seqL]; congr 1; funext _; rw [Measure.infinitePi_eq_pi]
  have e2 : (Measure.pi fun _ : Fin k => seqL κ) = Measure.infinitePi fun _ : Fin k => Measure.infinitePi fun _ : ℕ => κ := by
    rw [Measure.infinitePi_eq_pi]; rfl
  rw [e1, e2, ← h1, ← h2, ← h3, Measure.map_map measurable_swap (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- The start and the inputs of each component. -/
theorem prod_swap : ((Measure.pi l).prod (seqL (Measure.pi fun _ : Fin k => κ))).map (fun p j => (p.1 j, fun m => p.2 m j)) =
    Measure.pi fun j => (l j).prod (seqL κ) := by
  have hA := (measurePreserving_arrowProdEquivProdArrow F (ℕ → Θ) (Fin k) l (fun _ => seqL κ)).symm
  have e : (fun (p : (Fin k → F) × (ℕ → Fin k → Θ)) (j : Fin k) => (p.1 j, fun m => p.2 m j)) =
      (MeasurableEquiv.arrowProdEquivProdArrow F (ℕ → Θ) (Fin k)).symm ∘ Prod.map id fun (t : ℕ → Fin k → Θ) j m => t m j := rfl
  rw [e, ← Measure.map_map hA.measurable (measurable_id.prodMap measurable_swap), ← Measure.map_prod_map _ _ measurable_id
    measurable_swap, Measure.map_id, swap_law, hA.map_eq]

/-- **The component paths are independent.** -/
theorem paths_prod (mg : ∀ j, Measurable (g j)) (n : ℕ) :
    ((Measure.pi l).prod (seqL (Measure.pi fun _ : Fin k => κ))).map (fun p j (m : Fin (n + 1)) => run (prodG g) p.1 p.2 m j) =
      Measure.pi fun j => ((l j).prod (seqL κ)).map (path (g j) id n) := by
  have mP : ∀ j, Measurable (path (g j) id n) := fun j => measurable_path (mg j) measurable_id n
  have m1 : Measurable fun (p : (Fin k → F) × (ℕ → Fin k → Θ)) (j : Fin k) => (p.1 j, fun m => p.2 m j) :=
    measurable_pi_iff.mpr fun j => ((measurable_pi_apply j).comp measurable_fst).prodMk (measurable_pi_iff.mpr fun m => by
      have h : Measurable fun p : (Fin k → F) × (ℕ → Fin k → Θ) => p.2 m := (measurable_pi_apply m).comp measurable_snd
      exact (measurable_pi_apply j).comp h)
  have m2 : Measurable fun (q : Fin k → F × (ℕ → Θ)) (j : Fin k) => path (g j) id n (q j) :=
    measurable_pi_iff.mpr fun j => (mP j).comp (measurable_pi_apply j)
  have e : (fun (p : (Fin k → F) × (ℕ → Fin k → Θ)) (j : Fin k) (m : Fin (n + 1)) => run (prodG g) p.1 p.2 m j) =
      (fun (q : Fin k → F × (ℕ → Θ)) j => path (g j) id n (q j)) ∘ fun p j => (p.1 j, fun m => p.2 m j) := by
    funext p j m
    exact run_prodG p.1 p.2 m j
  haveI : ∀ j, SigmaFinite (((l j).prod (seqL κ)).map (path (g j) id n)) := fun j => by
    haveI : IsProbabilityMeasure (((l j).prod (seqL κ)).map (path (g j) id n)) :=
      (Measure.isProbabilityMeasure_map_iff (mP j).aemeasurable).mpr inferInstance
    infer_instance
  rw [e, ← Measure.map_map m2 m1, prod_swap,
    Measure.pi_map_pi (μ := fun j => (l j).prod (seqL κ)) (f := fun j => path (g j) id n) fun j => (mP j).aemeasurable]

end product

end RTS.CoordInput
