import RTS.LargeData.WarmUp.WarmUpRuleBounds
import RTS.Paper.Thermostat.NormalPosterior

/-!
# The mean and the covariance of the states on a normal posterior

Nothing in this file is needed to read the statements. The archive proves that the second moments of the state around the mode `m`
converge. The paper speaks of covariance matrices. This file shows that the mean of the state converges to the mode, so the two limits
agree.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A sequence tends to zero if its squares do. -/
theorem tendsto_of_sq {l : ℕ → ℝ} (h : Tendsto (fun k => l k ^ 2) atTop (𝓝 0)) : Tendsto l atTop (𝓝 0) := by
  have := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at this
  exact (tendsto_zero_iff_abs_tendsto_zero l).mpr (this.congr fun k => Real.sqrt_sq_eq_abs _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι]

/-- **The mean of the state converges to the mode**, for the distribution of the archive. -/
theorem mean_converges {w : ι → ℝ} {ζ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ : ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (mean0 : ∑ i, w i • ζ i = 0) (hB : 2 ≤ Fintype.card J) (symm : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (pos : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (h0 : 0 < h) (hγ : 0 < γ) (hh : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ ‖x‖ ^ 2) {X : Measure (E × E)} (hX : NoiseLimit.Fin2 m X)
    (z : E × E) : Tendsto (fun k => ∫ q, NoiseLimit.lin m z q ∂HalvesRule.run J w ζ H m h γ X k) atTop (𝓝 0) := by
  have T := CutSharp.half_batch (J := J) (h := h) w0 w1 mean0 hB
  have S := T.pair (ω := 3 / 2) (by norm_num)
  have cap : ∀ x, ⟪CutSharp.Cm (BatchVar.pr w) (CutSharp.Rb ζ h) (3 / 2) x, x⟫ ≤ 3 / 2 * ‖x‖ ^ 2 := fun x => by
    rw [← S.m1 x, sum_inner]
    calc _ ≤ ∑ b, CutSharp.pp (BatchVar.pr w) b * (3 / 2 * ‖x‖ ^ 2) := sum_le_sum fun b _ => by
          rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left (S.l1 b x) (S.p0 b)
      _ = _ := by rw [← sum_mul, S.p1, one_mul]
  obtain ⟨A, I, V, D, hχ⟩ := WarmBounds.half_step T symm pos h0 hγ (q := 2.8) (by norm_num) (by norm_num)
      (fun x => by linarith [cap x, hh x, sq_nonneg ‖x‖])
    (by unfold CutSharp.Gu; norm_num)
  obtain ⟨G, ρ, G0, ρ0, ρ1, dec⟩ := WarmBounds.means_sq D (AlgoTwo.refresh hγ h0).2 hχ T.noise_mean hX
  refine tendsto_of_sq (squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) (g := fun k => G * ρ ^ k * DampCov.Gs I V z) ?_)
  · rw [HalvesRule.run_eq hB]; exact dec k z
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0.le ρ1).const_mul G).mul_const (DampCov.Gs I V z)

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p] {H Hinv : E →L[ℝ] E} {ζ : ι → E}
  {γ h : ℝ} {m : E}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A start with finite second moments. -/
theorem fin2 {X : Measure (E × E)} [IsProbabilityMeasure X] (hX : MemLp id 2 X) : NoiseLimit.Fin2 m X :=
  ⟨inferInstance, fun z => ((hX.fst.sub (memLp_const m)).const_inner z.1).add (hX.snd.const_inner z.2)⟩

end RTS.Paper.Thermostat
