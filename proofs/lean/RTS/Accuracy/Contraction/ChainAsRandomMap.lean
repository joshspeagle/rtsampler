import RTS.Accuracy.Contraction.EnergyExponentialMoment
import RTS.Accuracy.Contraction.OneStationaryLawReached

/-!
# The chain of the paper as a random map (paper: `thm:contraction`)

`Pk_eq` writes the kernel `ChainStep.Pk` as one random map `Fs` of the state, the batch and the refresh noise, so that two copies can use
the same randomness. `zero_exists` gives the mode of the target.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateKernel

open RateForm RateTarget RatePair RateEnergy KineticRefresh ChainStep RandomStep SplitStep StepSplitting RefreshExpansion

section target

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {s : E → E} {m M : ℝ}

/-- The score has a zero, the mode of the target. -/
theorem zero_exists (T : Tgt s m M) : ∃ x, s x = 0 := by
  have m0 := T.m0
  have M0 := T.M0
  have q0 : 0 ≤ 1 - m / M := by rw [sub_nonneg, div_le_one M0]; exact T.mM
  have q1 : √(1 - m / M) < 1 := by
    rw [Real.sqrt_lt' one_pos]; have : 0 < m / M := by positivity
    linarith
  have L : LipschitzWith (√(1 - m / M)).toNNReal fun x => x + (1 / M) • s x := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.coe_toNNReal _ (sqrt_nonneg _), dist_eq_norm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt q0]
    have e : x + (1 / M) • s x - (y + (1 / M) • s y) = (x - y) - (1 / M) • (s y - s x) := by module
    have a := T.mono x y
    have b := T.coco x y
    rw [e, norm_sub_sq_real, norm_smul, mul_pow, norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_comm]
    have b' : (1 / M) ^ 2 * ‖s y - s x‖ ^ 2 ≤ 1 / M * ⟪s y - s x, x - y⟫ := by
      calc _ ≤ (1 / M) ^ 2 * (M * ⟪s y - s x, x - y⟫) := by gcongr
        _ = _ := by field_simp
    have a' : 1 / M * (m * ‖x - y‖ ^ 2) ≤ 1 / M * ⟪s y - s x, x - y⟫ := by gcongr
    have : (1 - m / M) * ‖x - y‖ ^ 2 = ‖x - y‖ ^ 2 - 1 / M * (m * ‖x - y‖ ^ 2) := by ring
    linarith
  have C : ContractingWith (√(1 - m / M)).toNNReal fun x => x + (1 / M) • s x := ⟨by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (sqrt_nonneg _)]; exact q1, L⟩
  have f := C.fixedPoint_isFixedPt
  refine ⟨ContractingWith.fixedPoint _ C, ?_⟩
  have h2 : (1 / M) • s (ContractingWith.fixedPoint _ C) = 0 := by
    have : ContractingWith.fixedPoint _ C + (1 / M) • s (ContractingWith.fixedPoint _ C) = ContractingWith.fixedPoint _ C := f
    simpa using this
  exact (smul_eq_zero.mp h2).resolve_left (by positivity)

end target

section kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {s : E → E} {n : β → E → E} {K : β → E → E →L[ℝ] E}
  {h c σ γ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem Fs_cont (cs : Continuous s) (cn : ∀ b, Continuous (n b)) (cK : ∀ b, Continuous (K b)) (b : β) :
    Continuous fun q : (E × E) × E => Fs s n K h c σ (q.1, (b, q.2)) := by
  have m1 : Continuous fun q : (E × E) × E => mid h q.1 := by unfold mid; fun_prop
  have v1 : Continuous fun q : (E × E) × E => vk s n K h b (mid h q.1) q.1.2 := by
    unfold vk
    exact (((cK b).comp m1).clm_apply (continuous_snd.comp continuous_fst)).add (((cs.comp m1).add ((cn b).comp m1)).const_smul h)
  have : Continuous fun q : (E × E) × E => ((mid h q.1 + (h / 2) • vk s n K h b (mid h q.1) q.1.2,
      c • vk s n K h b (mid h q.1) q.1.2 + σ • q.2) : E × E) :=
    (m1.add (v1.const_smul _)).prodMk ((v1.const_smul _).add (continuous_snd.const_smul _))
  exact this

theorem Fs_meas (cs : Continuous s) (cn : ∀ b, Continuous (n b)) (cK : ∀ b, Continuous (K b)) : Measurable (Fs s n K h c σ) := by
  have : Measurable fun q : β × ((E × E) × E) => Fs s n K h c σ (q.2.1, (q.1, q.2.2)) :=
    measurable_from_prod_countable_right fun b => (Fs_cont cs cn cK b).measurable
  exact this.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

/-- The mean of a function after one step. -/
theorem lint_F (cs : Continuous s) (cn : ∀ b, Continuous (n b)) (cK : ∀ b, Continuous (K b)) {ν : Measure β} [IsProbabilityMeasure ν]
    {f : E × E → ℝ≥0∞} (mf : Measurable f) (z : E × E) :
    ∫⁻ y, f y ∂rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) z = ∑ b, ν {b} * ∫⁻ ζ, f (Fs s n K h c σ (z, (b, ζ))) ∂stdGaussian E := by
  have mF := Fs_meas (h := h) (c := c) (σ := σ) cs cn cK
  have m : Measurable fun o : β × E => f (Fs s n K h c σ (z, o)) := mf.comp (mF.comp measurable_prodMk_left)
  rw [lint_rk mF mf, lintegral_prod _ m.aemeasurable, lintegral_fintype]
  exact sum_congr rfl fun b _ => mul_comm _ _

/-- **The chain of the paper is the random map `Fs`.** -/
theorem Pk_eq {Kh : ℝ → β → E → E →L[ℝ] E} (cs : Continuous s) (cn : ∀ b, Continuous (n b)) (cK : ∀ b, Continuous (Kh h b))
    (ν : Measure β) [IsProbabilityMeasure ν] :
    Pk s n ν Kh γ h = rk (ν.prod (stdGaussian E)) (Fs s n (Kh h) h (ca γ h) (RefreshExpansion.cs γ h)) := by
  have mk : Measurable (kF s n Kh h) := by
    have : Measurable fun q : β × (E × E) => kF s n Kh h (q.2, q.1) := by
      refine measurable_from_prod_countable_right fun b => ?_
      have c1 : Continuous fun z : E × E => s z.1 := cs.comp continuous_fst
      have c2 : Continuous fun z : E × E => n b z.1 := (cn b).comp continuous_fst
      have : Continuous fun z : E × E => ((z.1, Kh h b z.1 z.2 + h • (s z.1 + n b z.1)) : E × E) :=
        continuous_fst.prodMk ((((cK b).comp continuous_fst).clm_apply continuous_snd).add ((c1.add c2).const_smul h))
      exact this.measurable
    exact this.comp measurable_swap
  refine Kernel.ext fun z => Measure.ext_of_lintegral _ fun f mf => ?_
  have m1 : Measurable fun z => ∫⁻ y, f y ∂refresh E γ h z := mf.lintegral_kernel
  have m2 : Measurable fun z => ∫⁻ y, (∫⁻ y, f y ∂refresh E γ h y) ∂drK E h z := m1.lintegral_kernel
  have m3 : Measurable fun z => ∫⁻ y, (∫⁻ y, (∫⁻ y, f y ∂refresh E γ h y) ∂drK E h y) ∂kK s n ν Kh h z := m2.lintegral_kernel
  rw [lint_F cs cn cK mf, Pk, Kernel.lintegral_comp _ _ _ mf, Kernel.lintegral_comp _ _ _ m1, Kernel.lintegral_comp _ _ _ m2,
    lint_drK h m3, kK, lint_rk mk m2, lintegral_fintype]
  refine sum_congr rfl fun b _ => ?_
  rw [lint_drK h m1, refresh, lint_rk (mv_meas2 _ _) mf, mul_comm]
  rfl

end kernel

end RTS.RateKernel
