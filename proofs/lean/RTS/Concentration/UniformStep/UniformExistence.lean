import RTS.Concentration.UniformStep.UniformDimensionRate
import RTS.Concentration.FixedStep.RotationInvariantStationary

/-!
# A one-step drift gives a stationary law that is invariant under rotations (`thm:uniform`(i))

`exists_inv` is the averaging argument for a function `G` with a one-step drift. `StepUMain.moments` applies it.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal BoundedContinuousFunction

namespace RTS.DstarExist

open Sampler NoisyStep StepMoments StepDrift Existence Concentration DstarState DstarFarDrift

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {h σ T d κ ν : ℝ}

set_option maxHeartbeats 1000000 in
/-- If `E G(s₁) ≤ θ G(s) + b` at every state, `θ A + b ≤ A`, `G ≤ A` at `x = 0`, and the sets `{G < n}` are bounded, then
the chain has a stationary law that is invariant under rotations. -/
theorem exists_inv [Nontrivial E] (P : Par E h σ T d κ ν) {G : E × Dir E → ℝ≥0∞} (mG : Measurable G) {θ b A : ℝ≥0∞} (Af : A ≠ ∞)
    (PG : ∀ s, PP h σ d κ ν G s ≤ θ * G s + b) (hA : θ * A + b ≤ A) (A0 : ∀ s, s.1 = 0 → G s ≤ A)
    (cpt : ∀ n : ℕ, ∃ r : ℝ, ∀ s : E × Dir E, G s < n → ‖s.1‖ ≤ r) :
    ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stationary h σ d κ ν μ ∧ Inv μ := by
  obtain ⟨μ₀, pμ₀, iμ₀, zμ₀⟩ := start (E := E)
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → Measure (E × Dir E), μ = fun n => (Pm h σ d κ ν)^[n] μ₀ := ⟨_, rfl⟩
  have μs : ∀ n, μ (n + 1) = Pm h σ d κ ν (μ n) := fun n => by
    rw [hμ]; exact Function.iterate_succ_apply' _ _ _
  have μ0 : μ 0 = μ₀ := by rw [hμ]; rfl
  have pr : ∀ n, IsProbabilityMeasure (μ n) ∧ Inv (μ n) := by
    intro n; induction n with
    | zero => rw [μ0]; exact ⟨pμ₀, iμ₀⟩
    | succ n ih => have := ih.1; rw [μs]; exact ⟨inferInstance, Pm_inv ih.2⟩
  have prI := fun n => (pr n).1
  -- uniform moment bound
  have bound : ∀ n, ∫⁻ s, G s ∂μ n ≤ A := by
    intro n; induction n with
    | zero =>
      rw [μ0]
      calc _ ≤ ∫⁻ _, A ∂μ₀ := by
            refine lintegral_mono_ae ?_
            filter_upwards [zμ₀] with s hs using A0 s hs
        _ = _ := by simp
    | succ n ih =>
      rw [μs, Pm_lintegral mG]
      calc _ ≤ ∫⁻ s, (θ * G s + b) ∂μ n := lintegral_mono PG
        _ = θ * ∫⁻ s, G s ∂μ n + b := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ mG]; simp
        _ ≤ θ * A + b := by gcongr
        _ ≤ A := hA
  -- averages
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Measure (E × Dir E), V = fun n =>
    ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n + 1), μ k := ⟨_, rfl⟩
  have c1 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞) = 1 := fun n =>
    ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)
  have Vl : ∀ n (f : E × Dir E → ℝ≥0∞), ∫⁻ s, f s ∂V n =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫⁻ s, f s ∂μ k := fun n f => by
    rw [hV]; simp only
    rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  have Vp : ∀ n, IsProbabilityMeasure (V n) := fun n => ⟨by
    have := Vl n 1
    simp only [Pi.one_apply, lintegral_one, measure_univ, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at this
    rw [this, c1]⟩
  have Vb : ∀ n, ∫⁻ s, G s ∂V n ≤ A := fun n => by
    rw [Vl]
    calc _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), A := by
          gcongr with k; exact bound k
      _ = A := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, c1, one_mul]
  have Vi : ∀ n, Inv (V n) := fun n g => by
    have mg := (continuous_rotS g).measurable
    rw [hV]; simp only
    rw [Measure.map_smul _ mg.aemeasurable]
    congr 1
    ext s hs
    rw [Measure.map_apply mg hs, Measure.finsetSum_apply, Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Measure.map_apply mg hs, (pr k).2 g]
  let W : ℕ → ProbabilityMeasure (E × Dir E) := fun n => ⟨V n, Vp n⟩
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure (E × Dir E)) : Measure (E × Dir E)) |
      μ ∈ Set.range W} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top Af hε.ne')
    have N0 : (N : ℝ≥0∞) ≠ 0 := (lt_of_le_of_lt zero_le hN).ne'
    obtain ⟨r, hr⟩ := cpt N
    refine ⟨Metric.closedBall 0 r ×ˢ Set.univ, (isCompact_closedBall _ _).prod isCompact_univ, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have sub : (Metric.closedBall (0 : E) r ×ˢ (Set.univ : Set (Dir E)))ᶜ ⊆ {s | (N : ℝ≥0∞) ≤ G s} := by
      intro s hs
      have hs : r < ‖s.1‖ := by simpa using hs
      by_contra hc
      exact absurd (hr s (not_le.mp hc)) (not_le.mpr hs)
    calc V n _ ≤ V n {s | (N : ℝ≥0∞) ≤ G s} := measure_mono sub
      _ ≤ (∫⁻ s, G s ∂V n) / N := meas_ge_le_lintegral_div mG.aemeasurable N0 (ENNReal.natCast_ne_top _)
      _ ≤ A / N := by gcongr; exact Vb n
      _ ≤ ε := by
          rw [ENNReal.div_le_iff N0 (ENNReal.natCast_ne_top _), mul_comm]
          exact (ENNReal.div_le_iff_le_mul (.inl hε.ne') (.inr N0)).mp hN.le
  obtain ⟨μ', -, lim⟩ := (isCompact_closure_of_isTightMeasureSet tight).ultrafilter_le_nhds
    ((hyperfilter ℕ).map W) (by
      rw [le_principal_iff]
      exact Filter.mem_of_superset (Filter.range_mem_map) subset_closure)
  have lim : Tendsto W (hyperfilter ℕ : Filter ℕ) (𝓝 μ') := lim
  have hy : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  refine ⟨μ', inferInstance, ?_, fun g => ?_⟩
  · refine ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := Pm h σ d κ ν (μ' : Measure (E × Dir E)))
      fun f => ?_
    rw [Pm_integral P f]
    have l1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim (Pf P f)
    have l2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim f
    have l3 : Tendsto (fun n => ∫ s, Pf P f s ∂V n - ∫ s, f s ∂V n) atTop (𝓝 0) := by
      have iv : ∀ n (f : (E × Dir E) →ᵇ ℝ), ∫ s, f s ∂V n =
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫ s, f s ∂μ k := fun n f => by
        rw [hV]; simp only
        rw [integral_smul_measure, integral_finsetSum_measure fun k _ => f.integrable _,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
      have e : ∀ n, ∫ s, Pf P f s ∂V n - ∫ s, f s ∂V n =
          ((n + 1 : ℕ) : ℝ)⁻¹ * (∫ s, f s ∂μ (n + 1) - ∫ s, f s ∂μ 0) := fun n => by
        rw [iv, iv, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_range_sub (fun n => ∫ s, f s ∂μ n) (n + 1)]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [μs, Pm_integral P f]
      simp only [e]
      refine squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1) * (2 * ‖f‖)) (fun n => ?_) ?_
      · rw [norm_mul, norm_inv, Real.norm_natCast, ← one_div]; push_cast
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have k : ∀ n, ‖∫ s, f s ∂μ n‖ ≤ ‖f‖ := fun n => by
          simpa using norm_integral_le_of_norm_le_const (μ := μ n)
            (.of_forall fun s => f.norm_coe_le_norm s)
        exact (norm_sub_le _ _).trans (by linarith [k (n + 1), k 0])
      · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (2 * ‖f‖)
    have := tendsto_nhds_unique (l1.sub l2) (l3.mono_left hy)
    linarith
  · have cg := continuous_rotS g
    have l := (ProbabilityMeasure.continuous_map cg).continuousAt.tendsto.comp lim
    have e : (fun ν => ProbabilityMeasure.map ν (rotS g)) ∘ W = W := by
      funext n
      apply Subtype.ext
      exact Vi n g
    rw [e] at l
    have := congrArg (fun m : ProbabilityMeasure (E × Dir E) => (m : Measure (E × Dir E)))
      (tendsto_nhds_unique l lim)
    exact this

end

end RTS.DstarExist
