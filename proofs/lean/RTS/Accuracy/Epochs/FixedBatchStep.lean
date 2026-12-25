import RTS.Accuracy.GrowingNoise.GrowthKernels

/-!
# One step with a given batch (paper: `thm:epochs`)

In an epoch the batches are not independent, so every step has to be studied for a fixed batch `b`. The step is the one of
`thm:minibatch` with the law `dirac b` for the batch. `Reg` has the conditions on the errors `n b`, the estimates `S b` and the
dampings `Kh h b` of single batches. It assumes nothing about their means over the batches.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.EpoStep

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep ChainStep StationaryLaw GrowKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E} {β : Type*} {Cv : ℝ}
  {s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R γ : ℝ}

/-- The conditions on single batches: score `s`, errors `n b`, estimates `S b`, dampings `Kh h b = 1 - h²/2 S b + O(h⁴)`. -/
structure Reg (V : E × E → ℝ) (Γ : Set E) (s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E)
    (Kh : ℝ → β → E → E →L[ℝ] E) (h₀ R : ℝ) : Prop where
  R0 : 0 ≤ R
  scs : SC V fun z : E × E => s z.1
  scn : ∀ b, SC V fun z : E × E => n b z.1
  scS : ∀ b, SC V fun z : E × E => S b z.1
  ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x
  pn : ∀ b, ∀ g ∈ Γ, ∀ x, n b (x + g) = n b x
  pS : ∀ b, ∀ g ∈ Γ, ∀ x, S b (x + g) = S b x
  bs : ∀ z : E × E, ‖s z.1‖ ^ 2 ≤ R * (1 + V z)
  bn : ∀ b x, ‖n b x‖ ≤ R
  bS : ∀ b x, ‖S b x‖ ≤ R
  damp : ∀ h, 0 < h → h ≤ h₀ → ∀ b x, ‖Kh h b x - (1 - (h ^ 2 / 2) • S b x)‖ ≤ R * h ^ 4
  mK : ∀ h b, Continuous (Kh h b)

namespace Reg

theorem kf (hV : ∀ z, 0 ≤ V z) (H : Reg V Γ s n S Kh h₀ R) : Fld V Γ (kf s) :=
  ⟨SC.up hV H.scs, fun g hg z => by simp [StepSplitting.kf, H.ps g hg]⟩

theorem ka (hV : ∀ z, 0 ≤ V z) (H : Reg V Γ s n S Kh h₀ R) (b : β) : Fld V Γ (ka s n b) :=
  ⟨SC.up hV (H.scs.add (H.scn b)), fun g hg z => by simp [StepSplitting.ka, H.ps g hg, H.pn b g hg]⟩

theorem kb (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (b : β) : Fld V Γ (kb S b) :=
  ⟨SC.up Q.nonneg ((SC.app (H.scS b) (SC_snd Q)).smul _), fun g hg z => by simp [StepSplitting.kb, H.pS b g hg]⟩

theorem fields (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) :
    Fields V Γ (velN E) (StepSplitting.ka s n) (StepSplitting.kb S) (2 * R + 2 * R ^ 2 + R ^ 2 * Cv) := by
  have R0 := H.R0
  have C0 := Q.C0
  refine ⟨by positivity, fun b => (H.ka Q.nonneg b).sc, fun b => (H.kb Q b).sc,
    fun b => (H.ka Q.nonneg b).inv, fun b => (H.kb Q b).inv, fun b z => rfl, fun b z => rfl,
    fun b z w hw => ?_, fun b z => ?_, fun b z => ?_⟩
  · have : w.1 = 0 := hw
    simp [StepSplitting.ka, this]
  · have v := Q.nonneg z
    rw [StepSplitting.ka, norm_up]
    have a := H.bs z
    have c := H.bn b z.1
    calc _ ≤ (‖s z.1‖ + ‖n b z.1‖) ^ 2 := by gcongr; exact norm_add_le _ _
      _ ≤ 2 * ‖s z.1‖ ^ 2 + 2 * ‖n b z.1‖ ^ 2 := by nlinarith [sq_nonneg (‖s z.1‖ - ‖n b z.1‖)]
      _ ≤ 2 * (R * (1 + V z)) + 2 * R ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg R) v, mul_nonneg (mul_nonneg (sq_nonneg R) C0) (by linarith : 0 ≤ 1 + V z)]
  · have v := Q.nonneg z
    rw [StepSplitting.kb, norm_up, norm_smul]
    have a : ‖S b z.1 z.2‖ ≤ R * ‖z.2‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact H.bS b z.1)
    have c := Q.vel z
    have e : ‖(-(1 / 2 : ℝ))‖ ≤ 1 := by norm_num
    calc _ ≤ (1 * (R * ‖z.2‖)) ^ 2 := by gcongr
      _ = R ^ 2 * ‖z.2‖ ^ 2 := by ring
      _ ≤ R ^ 2 * (Cv * (1 + V z)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * R + 2 * R ^ 2) (by linarith : 0 ≤ 1 + V z)]

/-- The damping is close to the identity. -/
theorem near (H : Reg V Γ s n S Kh h₀ R) {h : ℝ} (h0 : 0 < h) (hh : h ≤ h₀) (h1 : h ≤ 1) (b : β) (x : E) :
    ‖Kh h b x - (1 : E →L[ℝ] E)‖ ≤ 2 * R * h ^ 2 := by
  have R0 := H.R0
  have h4 : h ^ 4 ≤ h ^ 2 := by nlinarith [pow_nonneg h0.le 2, pow_le_one₀ (n := 2) h0.le h1]
  have a := H.damp h h0 hh b x
  have c := H.bS b x
  have e : Kh h b x - (1 : E →L[ℝ] E) = (Kh h b x - (1 - (h ^ 2 / 2) • S b x)) - (h ^ 2 / 2) • S b x := by abel
  rw [e]
  calc _ ≤ ‖Kh h b x - (1 - (h ^ 2 / 2) • S b x)‖ + ‖(h ^ 2 / 2) • S b x‖ := norm_sub_le _ _
    _ ≤ R * h ^ 4 + h ^ 2 / 2 * R := by
        refine add_le_add a ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h4 R0, mul_nonneg R0 (sq_nonneg h)]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem msr (H : Reg V Γ s n S Kh h₀ R) (h : ℝ) : Msr s n (Kh h) := by
  have i : Continuous fun x : E => ((x, 0) : E × E) := by fun_prop
  exact ⟨(H.scs.1.continuous.comp i).measurable, fun b => ((H.scn b).1.continuous.comp i).measurable,
    fun b => (((H.mK h b).comp continuous_fst).clm_apply continuous_snd).measurable⟩

end Reg

section kernels
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- **One step with the batch `b` on functions.** -/
theorem lint_Pb (H : Reg V Γ s n S Kh h₀ R) (h : ℝ) (b : β) {f : E × E → ℝ≥0∞} (mf : Measurable f) (z : E × E) :
    ∫⁻ y, f y ∂Pk s n (dirac b) Kh γ h z = ∫⁻ ξ, f (mv (GG s n Kh h b z) (ca γ h) (cs γ h) ξ) ∂stdGaussian E := by
  rw [GrowKernel.lint_Pk (H.msr h) γ mf, Finset.sum_eq_single b, dirac_apply_of_mem (Set.mem_singleton b), mul_one]
  · intro c _ hc
    rw [dirac_apply' _ (measurableSet_singleton c), Set.indicator_of_notMem (by simpa using hc.symm), mul_zero]
  · intro hb; exact (hb (mem_univ b)).elim

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- The position moves with the translations and the velocity does not see them. -/
theorem GG_shift (H : Reg V Γ s n S Kh h₀ R) {h : ℝ} (pK : ∀ b, ∀ g ∈ Γ, ∀ x, Kh h b (x + g) = Kh h b x) (b : β) {g : E}
    (hg : g ∈ Γ) (z : E × E) : GG s n Kh h b (z + (g, 0)) = GG s n Kh h b z + (g, 0) := by
  have m : mid h (z + (g, 0)) = mid h z + g := by simp only [mid, Prod.fst_add, Prod.snd_add, add_zero]; abel
  have v : nv s n Kh h b (z + (g, 0)) = nv s n Kh h b z := by
    simp only [nv, m, pK b g hg, H.ps g hg, H.pn b g hg, Prod.snd_add, add_zero]
  refine Prod.ext ?_ ?_
  · simp only [GG, m, v, Prod.fst_add]; abel
  · simp only [GG, v, Prod.snd_add, add_zero]

theorem inv_Pb (H : Reg V Γ s n S Kh h₀ R) {h : ℝ} (pK : ∀ b, ∀ g ∈ Γ, ∀ x, Kh h b (x + g) = Kh h b x) (b : β)
    {f : E × E → ℝ≥0∞} (mf : Measurable f) (hf : InvE Γ f) : InvE Γ fun z => ∫⁻ y, f y ∂Pk s n (dirac b) Kh γ h z :=
  fun g hg z => by
    beta_reduce
    rw [lint_Pb H h b mf, lint_Pb H h b mf, GG_shift H pK b hg]
    refine lintegral_congr fun ξ => ?_
    rw [← hf g hg (mv (GG s n Kh h b z) (ca γ h) (cs γ h) ξ)]; congr 1
    exact Prod.ext (by simp [mv]) (by simp [mv])

/-- Half a drift, the kick with the batch `b`, half a drift, as a map. -/
theorem lint_Mb (H : Reg V Γ s n S Kh h₀ R) (h : ℝ) (b : β) {f : E × E → ℝ≥0∞} (mf : Measurable f) (z : E × E) :
    ∫⁻ y, f y ∂Mk s n (dirac b) Kh h z = f (GG s n Kh h b z) := by
  rw [GrowKernel.lint_M (H.msr h) mf, Finset.sum_eq_single b, dirac_apply_of_mem (Set.mem_singleton b), mul_one]
  · intro c _ hc
    rw [dirac_apply' _ (measurableSet_singleton c), Set.indicator_of_notMem (by simpa using hc.symm), mul_zero]
  · intro hb; exact (hb (mem_univ b)).elim

theorem inv_Mb (H : Reg V Γ s n S Kh h₀ R) {h : ℝ} (pK : ∀ b, ∀ g ∈ Γ, ∀ x, Kh h b (x + g) = Kh h b x) (b : β)
    {f : E × E → ℝ≥0∞} (mf : Measurable f) (hf : InvE Γ f) : InvE Γ fun z => ∫⁻ y, f y ∂Mk s n (dirac b) Kh h z :=
  fun g hg z => by
    beta_reduce
    rw [lint_Mb H h b mf, lint_Mb H h b mf, GG_shift H pK b hg, hf g hg]

omit [Fintype β] [MeasurableSingletonClass β] in
/-- The palindromic step: half a refresh, the moves, half a refresh. -/
theorem Qk_eq (γ h : ℝ) (b : β) : Qk s n (dirac b) Kh γ h =
    (refresh E (γ / 2) h ∘ₖ Mk s n (dirac b) Kh h) ∘ₖ refresh E (γ / 2) h := by
  rw [Qk, Mk]; simp only [Kernel.comp_assoc]

/-- Two half refreshes make one refresh. -/
theorem half (hγ : 0 < γ) {h : ℝ} (hh : 0 < h) : refresh E (γ / 2) h ∘ₖ refresh E (γ / 2) h = refresh E γ h :=
  Kernel.ext_fun fun z f mf => by rw [Kernel.lintegral_comp _ _ _ mf]; exact half_half hγ hh mf z

omit [Fintype β] [MeasurableSingletonClass β] in
/-- **The two forms of the step** are exchanged by half a refresh. -/
theorem swap (hγ : 0 < γ) {h : ℝ} (hh : 0 < h) (b : β) :
    Pk s n (dirac b) Kh γ h ∘ₖ refresh E (γ / 2) h = refresh E (γ / 2) h ∘ₖ Qk s n (dirac b) Kh γ h := by
  rw [Qk_eq, ← Kernel.comp_assoc, ← Kernel.comp_assoc, half hγ hh]; rfl

end kernels

end RTS.EpoStep
