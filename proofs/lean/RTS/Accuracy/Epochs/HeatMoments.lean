import RTS.Accuracy.Epochs.StatesInsideEpoch
import RTS.Accuracy.Epochs.HeatResponse

/-!
# Heat of shuffled epochs, part 2: second moments through steps and epochs (paper: `prop:epoch-heat`)

The plain chain for the target `N(0, I)` has the kernel `ChainStep.Pk` with the score `-x`, errors `a b` of the batches that do not depend
on the position, and no damping. For a row `L` let `lin u L (x, v) = L₀ u.x + L₁ u.v`. One step turns `lin u L` into `lin u (L M)`, plus the
response to the error of the batch, plus normal noise (`lin_step`). So the mean of `(lin u L)²` is followed exactly through a step
(`step_sq`), a word of batches (`word_sq`) and an epoch with a random word (`epoch_sq`). `hit` is the sum of the responses to the errors of a
word and `warm` the contribution of the refreshes. The shift `t` in `(lin u L + t)²` also gives the means.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Matrix
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoHeat

open ChainStep StepSplitting SplitStep KineticRefresh RefreshExpansion EpoWord EpoLaw EpoRec

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The functional `L₀ u.x + L₁ u.v` of a state. -/
noncomputable def lin (u : E) (L : Fin 2 → ℝ) (z : E × E) : ℝ := L 0 * ⟪u, z.1⟫ + L 1 * ⟪u, z.2⟫

variable {β : Type*} {a : β → E} {γ h : ℝ} {u : E} {L : Fin 2 → ℝ}

/-- One step on the functionals `lin u L`. -/
theorem lin_step (b : β) (z : E × E) (ξ : E) :
    lin u L (mv (GG (fun x : E => -x) (fun b _ => a b) (fun _ _ _ => 1) h b z) (ca γ h) (cs γ h) ξ) =
      lin u (L ᵥ* stepM γ h) z + respL γ h L 0 * ⟪u, a b⟫ + L 1 * cs γ h * ⟪u, ξ⟫ := by
  have e1 : (mv (GG (fun x : E => -x) (fun b _ => a b) (fun _ _ _ => 1) h b z) (ca γ h) (cs γ h) ξ).1 =
      z.1 + (h / 2) • z.2 + (h / 2) • (z.2 + h • (-(z.1 + (h / 2) • z.2) + a b)) := rfl
  have e2 : (mv (GG (fun x : E => -x) (fun b _ => a b) (fun _ _ _ => 1) h b z) (ca γ h) (cs γ h) ξ).2 =
      ca γ h • (z.2 + h • (-(z.1 + (h / 2) • z.2) + a b)) + cs γ h • ξ := rfl
  rw [lin, lin, e1, e2, row_zero, row_one, respL_zero]
  simp only [inner_add_right, inner_smul_right, inner_neg_right]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem lin_meas (u : E) (L : Fin 2 → ℝ) : Measurable (lin u L) := by unfold lin; fun_prop

theorem sq_meas (u : E) (L : Fin 2 → ℝ) (t : ℝ) : Measurable fun z => ENNReal.ofReal ((lin u L z + t) ^ 2) :=
  (((lin_meas u L).add_const t).pow_const 2).ennreal_ofReal

/-- The second moment of a normal variable. -/
theorem gauss (d c : ℝ) (u : E) :
    ∫⁻ ξ, ENNReal.ofReal ((d + c * ⟪u, ξ⟫) ^ 2) ∂stdGaussian E = ENNReal.ofReal (d ^ 2 + c ^ 2 * ‖u‖ ^ 2) := by
  have hm : MemLp (fun x : E => ⟪u, x⟫) 2 (stdGaussian E) := (IsGaussian.memLp_two_id (μ := stdGaussian E)).const_inner u
  have h0 : ∫ x : E, ⟪u, x⟫ ∂stdGaussian E = 0 := by simpa using integral_strongDual_stdGaussian (innerSL ℝ u)
  have h1 : ∫ x : E, ⟪u, x⟫ ^ 2 ∂stdGaussian E = ‖u‖ ^ 2 := by
    have := variance_dual_stdGaussian (innerSL ℝ u)
    rw [innerSL_apply_norm, variance_eq_integral (by fun_prop), integral_strongDual_stdGaussian] at this
    simpa using this
  have i1 : Integrable (fun x : E => ⟪u, x⟫) (stdGaussian E) := hm.integrable (by norm_num)
  have i2 : Integrable (fun x : E => ⟪u, x⟫ ^ 2) (stdGaussian E) := hm.integrable_sq
  have e : ∀ x : E, (d + c * ⟪u, x⟫) ^ 2 = d ^ 2 + 2 * d * c * ⟪u, x⟫ + c ^ 2 * ⟪u, x⟫ ^ 2 := fun x => by ring
  have i3 : Integrable (fun x : E => d ^ 2 + 2 * d * c * ⟪u, x⟫) (stdGaussian E) := (integrable_const _).add (i1.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal (by simp only [e]; exact i3.add (i2.const_mul _)) (.of_forall fun x => sq_nonneg _)]
  simp only [e]
  rw [integral_add i3 (i2.const_mul _), integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, integral_const_mul, h0, h1]
  simp

section kernels
variable [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

omit [FiniteDimensional ℝ E] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem msr (a : β → E) : GrowKernel.Msr (fun x : E => -x) (fun b _ => a b) (fun _ _ => (1 : E →L[ℝ] E)) :=
  ⟨measurable_neg, fun _ => measurable_const, fun _ => measurable_snd⟩

/-- One step with the batch `b`. -/
theorem step_sq (b : β) (t : ℝ) (z : E × E) :
    ∫⁻ y, ENNReal.ofReal ((lin u L y + t) ^ 2) ∂Pk (fun x : E => -x) (fun b _ => a b) (dirac b) (fun _ _ _ => 1) γ h z =
      ENNReal.ofReal ((lin u (L ᵥ* stepM γ h) z + respL γ h L 0 * ⟪u, a b⟫ + t) ^ 2 + cs γ h ^ 2 * ‖u‖ ^ 2 * L 1 ^ 2) := by
  rw [GrowKernel.lint_Pk (msr a) γ (sq_meas u L t), Finset.sum_eq_single b, dirac_apply_of_mem (Set.mem_singleton b), mul_one]
  · have e : ∀ ξ : E, lin u (L ᵥ* stepM γ h) z + respL γ h L 0 * ⟪u, a b⟫ + L 1 * cs γ h * ⟪u, ξ⟫ + t =
        lin u (L ᵥ* stepM γ h) z + respL γ h L 0 * ⟪u, a b⟫ + t + L 1 * cs γ h * ⟪u, ξ⟫ := fun ξ => by ring
    simp only [lin_step, e]
    rw [gauss]; congr 1; ring
  · intro c _ hc
    rw [dirac_apply' _ (measurableSet_singleton c), Set.indicator_of_notMem (by simpa using hc.symm), mul_zero]
  · intro hb; exact (hb (mem_univ b)).elim

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- The sum of the responses to the errors of a word of batches. -/
noncomputable def hit (γ h : ℝ) (a : β → E) (u : E) (L : Fin 2 → ℝ) : List β → ℝ
  | [] => 0
  | b :: w => respL γ h L w.length * ⟪u, a b⟫ + hit γ h a u L w

/-- The contribution of `k` refreshes. -/
noncomputable def warm (γ h : ℝ) (u : E) (L : Fin 2 → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, cs γ h ^ 2 * ‖u‖ ^ 2 * (L ᵥ* stepM γ h ^ i) 1 ^ 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem warm_nonneg (k : ℕ) : 0 ≤ warm γ h u L k := sum_nonneg fun _ _ => by positivity

/-- The steps of a word. -/
theorem word_sq (w : List β) : ∀ (t : ℝ) (z : E × E), ∫⁻ y, ENNReal.ofReal ((lin u L y + t) ^ 2)
      ∂wk (fun b => Pk (fun x : E => -x) (fun b _ => a b) (dirac b) (fun _ _ _ => 1) γ h) w z =
    ENNReal.ofReal ((lin u (L ᵥ* stepM γ h ^ w.length) z + hit γ h a u L w + t) ^ 2 + warm γ h u L w.length) := by
  induction w with
  | nil =>
    intro t z
    rw [wk, Kernel.id_apply, lintegral_dirac' _ (sq_meas u L t)]
    simp [hit, warm]
  | cons b w ih =>
    intro t z
    rw [lint_cons b w (sq_meas u L t)]
    simp only [ih]
    have e : ∀ y : E × E, ENNReal.ofReal ((lin u (L ᵥ* stepM γ h ^ w.length) y + hit γ h a u L w + t) ^ 2 + warm γ h u L w.length) =
        ENNReal.ofReal ((lin u (L ᵥ* stepM γ h ^ w.length) y + (hit γ h a u L w + t)) ^ 2) + ENNReal.ofReal (warm γ h u L w.length) :=
      fun y => by rw [add_assoc, ENNReal.ofReal_add (sq_nonneg _) (warm_nonneg _)]
    simp only [e]
    have mk := GrowKernel.Pk_markov (ν := dirac b) (h := h) (Kh := fun _ _ _ => 1) (msr a) γ
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, step_sq,
      ← ENNReal.ofReal_add (by positivity) (warm_nonneg _), respL_pow, Matrix.vecMul_vecMul, ← pow_succ, List.length_cons, hit]
    congr 1
    rw [warm, warm, sum_range_succ, add_zero]
    ring

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {w : Ω → List β}

/-- An epoch with a random word, when the responses have mean zero. -/
theorem epoch_sq (hp : Wt p) {k : ℕ} (hw : ∀ ω, (w ω).length = k) (m0 : ∑ ω, p ω * hit γ h a u L (w ω) = 0) (t : ℝ) (z : E × E) :
    ∫⁻ y, ENNReal.ofReal ((lin u L y + t) ^ 2) ∂epoch (fun x : E => -x) (fun b _ => a b) (fun _ _ _ => 1) γ p w h z =
      ENNReal.ofReal ((lin u (L ᵥ* stepM γ h ^ k) z + t) ^ 2) +
        ENNReal.ofReal (∑ ω, p ω * hit γ h a u L (w ω) ^ 2 + warm γ h u L k) := by
  rw [epoch, lint_mx]
  simp only [word_sq, hw]
  have c0 : 0 ≤ ∑ ω, p ω * hit γ h a u L (w ω) ^ 2 := sum_nonneg fun ω _ => mul_nonneg (hp.nn ω) (sq_nonneg _)
  have w0 := warm_nonneg (γ := γ) (h := h) (u := u) (L := L) k
  rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  simp only [← ENNReal.ofReal_mul (hp.nn _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => mul_nonneg (hp.nn ω) (by positivity)]
  congr 1
  obtain ⟨d, hd⟩ : ∃ d, d = lin u (L ᵥ* stepM γ h ^ k) z := ⟨_, rfl⟩
  have e : ∀ ω, p ω * ((d + hit γ h a u L (w ω) + t) ^ 2 + warm γ h u L k) =
      p ω * ((d + t) ^ 2 + warm γ h u L k) + 2 * (d + t) * (p ω * hit γ h a u L (w ω)) + p ω * hit γ h a u L (w ω) ^ 2 := fun ω => by ring
  rw [← hd]
  simp only [e]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hp.one, ← mul_sum, m0]
  ring

end kernels

end RTS.EpoHeat
