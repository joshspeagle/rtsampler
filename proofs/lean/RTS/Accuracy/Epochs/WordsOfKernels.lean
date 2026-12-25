import RTS.Directional.MiniBatchStep.StepExpansions

/-!
# Words of kernels and their mixtures (paper: `thm:epochs`)

An epoch of a mini-batch chain is a word: a list of batches, used one after the other. `wk P w` does the steps `P b` for the
letters `b` of `w`, the first letter first. `mx p k` draws `ω` with the weight `p ω` and then uses the kernel `k ω`. An epoch
with a random order of the batches is `mx p fun ω => wk P (W ω)`.
-/

open MeasureTheory Measure ProbabilityTheory Finset
open scoped ENNReal

namespace RTS.EpoWord

variable {X β Ω : Type*} [MeasurableSpace X]

/-- The steps of a word, the first letter first. -/
noncomputable def wk (P : β → Kernel X X) : List β → Kernel X X
  | [] => Kernel.id
  | b :: w => wk P w ∘ₖ P b

section word
variable {P : β → Kernel X X}

theorem wk_markov (hP : ∀ b, IsMarkovKernel (P b)) : ∀ w, IsMarkovKernel (wk P w)
  | [] => by unfold wk; infer_instance
  | b :: w => by
    have := hP b
    have := wk_markov hP w
    unfold wk; infer_instance

theorem wk_append (w w' : List β) : wk P (w ++ w') = wk P w' ∘ₖ wk P w := by
  induction w with
  | nil => rw [List.nil_append, wk, Kernel.comp_id]
  | cons b w ih => rw [List.cons_append, wk, ih, wk, Kernel.comp_assoc]

theorem wk_map {β' : Type*} (f : β' → β) (w : List β') : wk P (w.map f) = wk (fun b => P (f b)) w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.map_cons, wk, wk, ih]

theorem lint_cons (b : β) (w : List β) {f : X → ℝ≥0∞} (mf : Measurable f) (z : X) :
    ∫⁻ y, f y ∂wk P (b :: w) z = ∫⁻ x, ∫⁻ y, f y ∂wk P w x ∂P b z := by rw [wk, Kernel.lintegral_comp _ _ _ mf]

/-- If `P b` and `Q b` are exchanged by `O`, then so are the words. -/
theorem wk_swap {Q : β → Kernel X X} {O : Kernel X X} (h : ∀ b, P b ∘ₖ O = O ∘ₖ Q b) (w : List β) :
    wk P w ∘ₖ O = O ∘ₖ wk Q w := by
  induction w with
  | nil => rw [wk, wk, Kernel.comp_id, Kernel.id_comp]
  | cons b w ih => rw [wk, wk, Kernel.comp_assoc, h, ← Kernel.comp_assoc, ih, Kernel.comp_assoc]

/-- A property of functions that every step keeps is kept by the words. -/
theorem wk_keep {I : (X → ℝ≥0∞) → Prop} (h : ∀ b f, Measurable f → I f → I fun z => ∫⁻ y, f y ∂P b z) (w : List β)
    {f : X → ℝ≥0∞} (mf : Measurable f) (hf : I f) : I fun z => ∫⁻ y, f y ∂wk P w z := by
  induction w with
  | nil =>
    have : (fun z => ∫⁻ y, f y ∂wk P [] z) = f := funext fun z => by rw [wk, Kernel.id_apply, lintegral_dirac' _ mf]
    rwa [this]
  | cons b w ih => simp only [lint_cons b w mf]; exact h b _ mf.lintegral_kernel ih

end word

section mixture
variable [Fintype Ω]

/-- Weights of a probability on a finite set. -/
structure Wt (p : Ω → ℝ) : Prop where
  nn : ∀ ω, 0 ≤ p ω
  one : ∑ ω, p ω = 1

variable {p : Ω → ℝ}

theorem Wt.en (hp : Wt p) : ∑ ω, ENNReal.ofReal (p ω) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => hp.nn ω, hp.one, ENNReal.ofReal_one]

theorem Wt.pos (hp : Wt p) : ∃ ω, 0 < p ω := by
  by_contra hh; push Not at hh
  have : ∑ ω, p ω ≤ 0 := Finset.sum_nonpos fun ω _ => hh ω
  rw [hp.one] at this; linarith

/-- Draw `ω` with the weight `p ω`, then use the kernel `k ω`. -/
noncomputable def mx (p : Ω → ℝ) (k : Ω → Kernel X X) : Kernel X X where
  toFun z := ∑ ω, ENNReal.ofReal (p ω) • k ω z
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    exact Finset.measurable_fun_sum _ fun ω _ => (Kernel.measurable_coe _ hA).const_mul _

variable {k : Ω → Kernel X X}

theorem mx_apply (z : X) : mx p k z = ∑ ω, ENNReal.ofReal (p ω) • k ω z := rfl

theorem lint_mx (f : X → ℝ≥0∞) (z : X) :
    ∫⁻ y, f y ∂mx p k z = ∑ ω, ENNReal.ofReal (p ω) * ∫⁻ y, f y ∂k ω z := by
  rw [mx_apply, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun ω _ => lintegral_smul_measure _ _

theorem mx_markov (hp : Wt p) (hk : ∀ ω, IsMarkovKernel (k ω)) : IsMarkovKernel (mx p k) := ⟨fun z => ⟨by
  have := lint_mx (p := p) (k := k) (fun _ => 1) z
  simp only [lintegral_one, measure_univ, mul_one] at this
  rw [this, hp.en]⟩⟩

theorem mx_comp (O : Kernel X X) : O ∘ₖ mx p k = mx p fun ω => O ∘ₖ k ω := by
  refine Kernel.ext_fun fun z f mf => ?_
  rw [Kernel.lintegral_comp _ _ _ mf, lint_mx, lint_mx]
  exact Finset.sum_congr rfl fun ω _ => by rw [Kernel.lintegral_comp _ _ _ mf]

theorem comp_mx (O : Kernel X X) : mx p k ∘ₖ O = mx p fun ω => k ω ∘ₖ O := by
  refine Kernel.ext_fun fun z f mf => ?_
  rw [Kernel.lintegral_comp _ _ _ mf, lint_mx]
  simp only [lint_mx]
  rw [lintegral_finsetSum _ fun ω _ => mf.lintegral_kernel.const_mul _]
  exact Finset.sum_congr rfl fun ω _ => by rw [lintegral_const_mul _ mf.lintegral_kernel, Kernel.lintegral_comp _ _ _ mf]

/-- Two draws give `ω` twice with the product of the weights. -/
theorem two_le (ω : Ω) (z : X) :
    (ENNReal.ofReal (p ω) * ENNReal.ofReal (p ω)) • (k ω ∘ₖ k ω) z ≤ (mx p k ∘ₖ mx p k) z := by
  refine Measure.le_iff.mpr fun A hA => ?_
  have one : ∀ y, ENNReal.ofReal (p ω) * k ω y A ≤ mx p k y A := fun y => by
    rw [mx_apply, Measure.finsetSum_apply]
    exact Finset.single_le_sum (f := fun ω => (ENNReal.ofReal (p ω) • k ω y) A) (fun _ _ => zero_le) (mem_univ ω)
  rw [Measure.smul_apply, Kernel.comp_apply' _ _ _ hA, Kernel.comp_apply' _ _ _ hA, lint_mx, smul_eq_mul, mul_assoc]
  refine le_trans ?_ (Finset.single_le_sum (f := fun ω => ENNReal.ofReal (p ω) * ∫⁻ y, mx p k y A ∂k ω z)
    (fun _ _ => zero_le) (mem_univ ω))
  gcongr
  rw [← lintegral_const_mul _ (Kernel.measurable_coe _ hA)]
  exact lintegral_mono one

end mixture

end RTS.EpoWord
