import RTS.Basics.Metropolis.PairedMapsExactness
import RTS.Adjusted.Exactness.ExactnessInstances

/-!
# The adjusted chain as a Markov kernel (paper: `thm:exactness`, `thm:general`(i))

`adjusted h` draws `ω`, moves `z` to `Ψ_ω z` with probability `min {1, e^{-W}}` and to `R z` otherwise.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped ENNReal

namespace RTS.ExactChain

variable {Z B : Type*} [MeasurableSpace Z] [MeasurableSpace B]

/-! ### Kernels that choose between two maps -/

/-- Move to `f y` with probability `a y` and to `g y` otherwise. -/
noncomputable def pick {Y : Type*} [MeasurableSpace Y] (a : Y → ℝ≥0∞) (f g : Y → Z) (ha : Measurable a) (hf : Measurable f)
    (hg : Measurable g) : Kernel Y Z where
  toFun y := a y • dirac (f y) + (1 - a y) • dirac (g y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    exact (ha.mul ((measurable_one.indicator hs).comp hf)).add
      ((measurable_const.sub ha).mul ((measurable_one.indicator hs).comp hg))

section Pick
variable {Y : Type*} [MeasurableSpace Y] {a : Y → ℝ≥0∞} {f g : Y → Z} (ha : Measurable a) (hf : Measurable f) (hg : Measurable g)

theorem lintegral_pick {G : Z → ℝ≥0∞} (hG : Measurable G) (y : Y) :
    ∫⁻ z, G z ∂pick a f g ha hf hg y = a y * G (f y) + (1 - a y) * G (g y) := by
  change ∫⁻ z, G z ∂(a y • dirac (f y) + (1 - a y) • dirac (g y)) = _
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hG, lintegral_dirac' _ hG]
  rfl

theorem markov_pick (a1 : ∀ y, a y ≤ 1) : IsMarkovKernel (pick a f g ha hf hg) :=
  ⟨fun y => ⟨by
    have := lintegral_pick ha hf hg (G := fun _ => 1) measurable_const y
    rw [lintegral_one] at this
    rw [this, mul_one, mul_one, add_tsub_cancel_of_le (a1 y)]⟩⟩
end Pick

/-- Draw `ω` from `Ξ` afresh and choose. -/
noncomputable def draw (Ξ : Measure B) (a : Z × B → ℝ≥0∞) (f g : Z × B → Z) (ha : Measurable a) (hf : Measurable f)
    (hg : Measurable g) : Kernel Z Z := pick a f g ha hf hg ∘ₖ (Kernel.id ×ₖ Kernel.const Z Ξ)

variable {Ξ : Measure B} [IsProbabilityMeasure Ξ]

theorem lintegral_draw {a : Z × B → ℝ≥0∞} {f g : Z × B → Z} (ha : Measurable a) (hf : Measurable f) (hg : Measurable g)
    {G : Z → ℝ≥0∞} (hG : Measurable G) (z : Z) :
    ∫⁻ z', G z' ∂draw Ξ a f g ha hf hg z = ∫⁻ ω, (a (z, ω) * G (f (z, ω)) + (1 - a (z, ω)) * G (g (z, ω))) ∂Ξ := by
  have m : Measurable fun p : Z × B => a p * G (f p) + (1 - a p) * G (g p) :=
    (ha.mul (hG.comp hf)).add ((measurable_const.sub ha).mul (hG.comp hg))
  rw [draw, Kernel.lintegral_comp _ _ _ hG]
  simp only [lintegral_pick ha hf hg hG]
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, lintegral_prod _ m.aemeasurable]
  exact lintegral_dirac' _ m.lintegral_prod_right'

theorem markov_draw {a : Z × B → ℝ≥0∞} {f g : Z × B → Z} (ha : Measurable a) (hf : Measurable f) (hg : Measurable g)
    (a1 : ∀ y, a y ≤ 1) : IsMarkovKernel (draw Ξ a f g ha hf hg) := by
  have := markov_pick ha hf hg a1
  unfold draw; infer_instance

theorem lintegral_joint {a : Z × B → ℝ≥0∞} {f g : Z × B → Z} (ha : Measurable a) (hf : Measurable f) (hg : Measurable g)
    (a1 : ∀ y, a y ≤ 1) {ρ : Measure Z} [IsProbabilityMeasure ρ] {H : Z × Z → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p, H p ∂(ρ ⊗ₘ draw Ξ a f g ha hf hg) = ∫⁻ p, (a p * H (p.1, f p) + (1 - a p) * H (p.1, g p)) ∂(ρ.prod Ξ) := by
  have := markov_draw (Ξ := Ξ) ha hf hg a1
  have m : Measurable fun p : Z × B => a p * H (p.1, f p) + (1 - a p) * H (p.1, g p) :=
    (ha.mul (hH.comp (measurable_fst.prodMk hf))).add ((measurable_const.sub ha).mul (hH.comp (measurable_fst.prodMk hg)))
  rw [Measure.lintegral_compProd hH, lintegral_prod _ m.aemeasurable]
  refine lintegral_congr fun z => ?_
  exact lintegral_draw ha hf hg (hH.comp measurable_prodMk_left) z

/-! ### The chain of a reversal-paired family -/

variable {ρ : Measure Z} [IsProbabilityMeasure ρ] {Ψ : B → Z → Z} {R : Z → Z} {ι : B → B} {V : B → Z → ℝ}

/-- `P` of `thm:exactness` and `thm:general`(i): to `Ψ_ω z` with probability `min {1, e^{-W}}`, else to `R z`. -/
noncomputable def adjusted (h : Paired ρ Ξ Ψ R ι V) : Kernel Z Z :=
  draw Ξ (acc fun p : Z × B => V p.2 p.1) (fun p => Ψ p.2 p.1) (fun p => R p.1) (measurable_acc h.measW) h.measΨ
    (h.flipρ.measurable.comp measurable_fst)

theorem markov_adjusted (h : Paired ρ Ξ Ψ R ι V) : IsMarkovKernel (adjusted h) := markov_draw _ _ _ fun p => acc_le_one p

/-- `P` preserves `ρ`. -/
theorem invariant (h : Paired ρ Ξ Ψ R ι V) : (adjusted h).Invariant ρ := by
  have := markov_adjusted h
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [Measure.lintegral_bind (adjusted h).aemeasurable hg.aemeasurable, ← batch_chain_invariant h hg]
  have ha := measurable_acc h.measW
  have m : Measurable fun p : Z × B => acc (fun p : Z × B => V p.2 p.1) p * g (Ψ p.2 p.1) +
      (1 - acc (fun p : Z × B => V p.2 p.1) p) * g (R p.1) :=
    (ha.mul (hg.comp h.measΨ)).add ((measurable_const.sub ha).mul (hg.comp (h.flipρ.measurable.comp measurable_fst)))
  rw [lintegral_prod _ m.aemeasurable]
  exact lintegral_congr fun z => lintegral_draw _ _ _ hg z

/-- `ρ(dz) P(z, dz') = ρ(dz') P(R z', d(R z))`. -/
theorem skew (h : Paired ρ Ξ Ψ R ι V) : (ρ ⊗ₘ adjusted h).map (fun p => (R p.2, R p.1)) = ρ ⊗ₘ adjusted h := by
  have mR := h.flipρ.measurable
  have mF : Measurable fun p : Z × Z => (R p.2, R p.1) := (mR.comp measurable_snd).prodMk (mR.comp measurable_fst)
  refine Measure.ext_of_lintegral _ fun H hH => ?_
  have hF : Measurable fun p : Z × Z => H (R p.2, R p.1) := hH.comp mF
  rw [lintegral_map hH mF, adjusted, lintegral_joint _ _ _ (fun p => acc_le_one p) hF,
    lintegral_joint _ _ _ (fun p => acc_le_one p) hH]
  exact (batch_chain_skew h hH).symm

end RTS.ExactChain
