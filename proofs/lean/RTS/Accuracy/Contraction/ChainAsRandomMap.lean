import RTS.Accuracy.Contraction.EnergyExponentialMoment
import RTS.Accuracy.Contraction.OneStationaryLawReached

/-!
# The random map of the chain (paper: `thm:contraction`)

One step of the chain is one random map `Fs` of the state, the batch and the refresh noise, so that two copies can use the same randomness.
`lint_F` is the mean of a function after one step. `zero_exists` gives the mode of the target.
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

end kernel

end RTS.RateKernel
