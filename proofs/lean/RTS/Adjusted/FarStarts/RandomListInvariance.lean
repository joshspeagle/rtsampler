import RTS.Adjusted.FarStarts.KdkDriftMinorization
import RTS.Bias.RandomLength.MixedSchemeTrajectories
import RTS.Adjusted.RadialLimit.AdjustedLimitChain

/-!
# The target is stationary for the adjusted chain with a random list of steps (paper: `prop:kdk-ergodic`, `thm:exactness`)

The trajectory uses the sub-moves `T i`, where `i` is drawn from `P` independently of the position and the velocity. If the list
`T i` read backwards is `T (r i)` for an involution `r` that preserves `P`, then the maps satisfy the conditions of
`thm:exactness` (`paired`), the adjusted chain of the positions is the position part of the chain of that theorem after a full
refresh (`link`), and it preserves the target (`stat`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.KergRev

open Sampler FlowSteps ShadowThm ShadowDensity BiasTame BiasSource BiasKernel MixtWord KergAcc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} {L : E → ℝ} {T : ι → List Sub}

/-- The end of the trajectory with the sub-moves `T i` from `x` with the velocity `u`. Here `p = (x, (u, i))`. -/
noncomputable def wF (L : E → ℝ) (T : ι → List Sub) (p : E × (Dir E × ι)) : E := (st (fld (scr L)) (T p.2.2) (p.1, p.2.1)).1

/-- The energy error of this trajectory. -/
noncomputable def wW (L : E → ℝ) (T : ι → List Sub) (p : E × (Dir E × ι)) : ℝ := en L (T p.2.2) (p.1, p.2.1)

theorem lt_flip (F : E → E) (T : List Sub) (z : Phase E) : lt F T.reverse (Sampler.flip (st F T z)) = -lt F T z := by
  have := tot_reverse (g := fun _ : Unit => F) (T.map fun m => (m, ())) z
  rw [← List.map_reverse] at this
  exact this

/-- The energy error of the reversed trajectory. -/
theorem en_flip (T : List Sub) (z : Phase E) : en L T.reverse (Sampler.flip (st (fld (scr L)) T z)) = -en L T z := by
  unfold en
  rw [st_flip, lt_flip]
  change L z.1 - L (st (fld (scr L)) T z).1 + _ = _
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] {m b M Γ γ : ℝ}

/-- The law `P` of the list of sub-moves does not change when the list is reversed. -/
structure Sym (P : Measure ι) (T : ι → List Sub) (r : ι → ι) : Prop where
  rev : ∀ i, T (r i) = (T i).reverse
  inv : ∀ i, r (r i) = i
  pres : MeasurePreserving r P P

variable [Countable ι] [MeasurableSingletonClass ι]

theorem meas_z (h : Tame L m b M Γ γ) (T : ι → List Sub) : (Measurable fun q : Phase E × ι => st (fld (scr L)) (T q.2) q.1) ∧
    Measurable fun q : Phase E × ι => en L (T q.2) q.1 :=
  ⟨measurable_from_prod_countable_left fun i => (meas_word h (T i)).1, measurable_from_prod_countable_left fun i =>
    (meas_word h (T i)).2⟩

theorem meas_w (h : Tame L m b M Γ γ) (T : ι → List Sub) : Measurable (wF L T) ∧ Measurable (wW L T) := by
  have ma : Measurable fun p : E × (Dir E × ι) => (((p.1, p.2.1) : Phase E), p.2.2) := by fun_prop
  exact ⟨measurable_fst.comp ((meas_z h T).1.comp ma), (meas_z h T).2.comp ma⟩

/-- The trajectories satisfy the conditions of `thm:exactness`. -/
theorem paired (h : Tame L m b M Γ γ) {P : Measure ι} {r : ι → ι} (hr : Sym P T r) :
    Paired (rho L) P (fun i => st (fld (scr L)) (T i)) Sampler.flip r (fun i => en L (T i)) where
  measΨ := (meas_z h T).1
  measW := (meas_z h T).2
  flip := flip_flip
  flipρ := flip_rho
  ι_invol := hr.inv
  ιΞ := hr.pres
  pair i z := by rw [hr.rev]; exact st_flip _ _ z
  odd i z := by rw [hr.rev]; exact en_flip _ z
  cov i f hf := by
    have mL : Measurable L := h.smooth.continuous.measurable
    have mg : Measurable fun p : E × Unit => (fun _ : Unit => fld (scr L)) p.2 p.1 :=
      (fld_lip h).continuous.measurable.comp measurable_fst
    exact lintegral_energy (g := fun _ : Unit => fld (scr L)) mg mL ((T i).map fun m => (m, ())) hf

variable [Nontrivial E]

/-- One iteration of the adjusted ray tracer with a full refresh, seen in the position: the trajectory uses the sub-moves `T i`
with `i ~ P`. -/
noncomputable def Ka (h : Tame L m b M Γ γ) (P : Measure ι) (T : ι → List Sub) : Kernel E E :=
  ak ((unif E).prod P) (meas_w h T).1 (meas_w h T).2

variable {P : Measure ι} [IsProbabilityMeasure P]

theorem lint_Ka (h : Tame L m b M Γ γ) {f : E → ℝ≥0∞} (hf : Measurable f) (x : E) :
    ∫⁻ y, f y ∂Ka h P T x =
      ∫⁻ q : Dir E × ι, (acc (wW L T) (x, q) * f (wF L T (x, q)) + (1 - acc (wW L T) (x, q)) * f x) ∂(unif E).prod P :=
  lint_ak _ _ hf x

theorem markov_Ka (h : Tame L m b M Γ γ) : IsMarkovKernel (Ka h P T) := markov_ak _ _

/-- **The target is stationary.** -/
theorem stat (h : Tame L m b M Γ γ) {r : ι → ι} (hr : Sym P T r) : Ka h P T ∘ₘ pos L = pos L := by
  haveI := h.prob
  haveI : IsProbabilityMeasure (rho L) := by rw [rho_eq]; infer_instance
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have mA := measurable_acc (meas_w h T).2
  have m1 : Measurable fun p : E × (Dir E × ι) => acc (wW L T) p * g (wF L T p) + (1 - acc (wW L T) p) * g p.1 :=
    (mA.mul (hg.comp (meas_w h T).1)).add ((measurable_const.sub mA).mul (hg.comp measurable_fst))
  rw [Measure.lintegral_bind (Ka h P T).aemeasurable hg.aemeasurable]
  simp only [lint_Ka h hg]
  rw [← lintegral_prod _ m1.aemeasurable]
  have pa : MeasurePreserving (MeasurableEquiv.prodAssoc : (E × Dir E) × ι ≃ᵐ E × (Dir E × ι)) (((pos L).prod (unif E)).prod P)
      ((pos L).prod ((unif E).prod P)) := measurePreserving_prodAssoc _ _ _
  rw [← pa.lintegral_comp m1, ← rho_eq]
  have e := batch_chain_invariant (paired h hr) (g := fun z : Phase E => g z.1) (hg.comp measurable_fst)
  refine Eq.trans ?_ (e.trans ?_)
  · rfl
  · rw [rho_eq, lintegral_prod (fun z : Phase E => g z.1) (hg.comp measurable_fst).aemeasurable]
    simp

/-- **The link to the chain of `thm:exactness`**: after a full refresh its position moves by the kernel `Ka`. -/
theorem link (h : Tame L m b M Γ γ) {r : ι → ι} (hr : Sym P T r) [IsProbabilityMeasure (rho L)] (z : Phase E) :
    ((ExactChain.adjusted (paired h hr) ∘ₖ LargeRadialChain.refr (unif E)) z).map Prod.fst = Ka h P T z.1 := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg1 : Measurable fun p : Phase E => g p.1 := hg.comp measurable_fst
  have mA := measurable_acc (meas_w h T).2
  have mA' : Measurable fun q : Phase E => ∫⁻ z', g z'.1 ∂ExactChain.adjusted (paired h hr) q := hg1.lintegral_kernel
  have m1 : Measurable fun q : Dir E × ι => acc (wW L T) (z.1, q) * g (wF L T (z.1, q)) + (1 - acc (wW L T) (z.1, q)) * g z.1 :=
    ((mA.mul (hg.comp (meas_w h T).1)).add ((measurable_const.sub mA).mul (hg.comp measurable_fst))).comp measurable_prodMk_left
  rw [lintegral_map hg measurable_fst, Kernel.lintegral_comp _ _ _ hg1, LargeRadialChain.lintegral_refr mA', lint_Ka h hg,
    lintegral_prod _ m1.aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [ExactChain.adjusted, ExactChain.lintegral_draw _ _ _ hg1]
  rfl

end RTS.KergRev
