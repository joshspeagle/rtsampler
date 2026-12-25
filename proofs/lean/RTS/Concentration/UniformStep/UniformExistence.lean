import RTS.Concentration.UniformStep.UniformDimensionRate
import RTS.Concentration.FixedStep.RotationInvariantStationary

/-!
# Stationary laws exist for every step below `h₀` and every dimension above `D₀` (`thm:uniform`(i))

`exists_inv` is the averaging argument for a function `G` with a one-step drift. `exists_stationary` applies it to
`f = cosh((|Y| + C₂ ph - l₀)₊)`. Here `D₀` does not depend on the step.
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

set_option maxHeartbeats 1000000 in
/-- **Existence with constants that do not depend on the step.** At fixed frictions there are `h₀` and `D₀` such that the
noisy ray tracer has a rotation-invariant stationary law for every `h ≤ h₀` and every `D ≥ D₀`. -/
theorem exists_stationary {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ h₀ D₀ : ℝ, 0 < h₀ ∧ ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h σ d κ ν : ℝ),
    Reg E γn Γ h σ d κ ν → h ≤ h₀ → D₀ ≤ d ^ 2 →
      ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stationary h σ d κ ν μ ∧ Inv μ := by
  obtain ⟨C₂, l₀, C, h₁, C20, hl, C0, h10, h11, H⟩ := far_drift hγ hΓ
  have l6 : 6 ≤ l₀ := by linarith
  refine ⟨min h₁ (1 / (64 * (C + 1))), 64 * (C + 1), by positivity, ?_⟩
  intro E _ _ _ _ _ h σ d κ ν P hh hD
  have h0 := P.par.h0
  have hh1 : h ≤ h₁ := hh.trans (min_le_left _ _)
  have h1 : h ≤ 1 := hh1.trans h11
  have D0 : 0 < d ^ 2 := by linarith [P.d16]
  have c1 : C * h ≤ 1 / 64 := by
    have := hh.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have c2 : C * (1 / d ^ 2) ≤ 1 / 64 := by
    rw [mul_one_div, div_le_iff₀ D0]; linarith
  have nt : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.par.h16)
  -- the drift in one line
  have dr : ∀ s : E × Dir E, ∫ ω, ff C₂ l₀ h (step h σ d κ ν s ω) ∂NL E ≤ (1 - h / 32) * ff C₂ l₀ h s + 3 := fun s => by
    have b := (H E h σ d κ ν P hh1 s).2
    have f1 := DstarGlue.ff_ge C₂ l₀ h s
    have y0 := yp_nonneg C₂ l₀ h s
    have hfc : ff C₂ l₀ h s = cosh (yp C₂ l₀ h s) := rfl
    have e : C * (h ^ 2 + h / d ^ 2) * ff C₂ l₀ h s = (C * h + C * (1 / d ^ 2)) * (h * ff C₂ l₀ h s) := by ring
    have hf0 : 0 ≤ h * ff C₂ l₀ h s := mul_nonneg h0.le (by linarith)
    have b1 : C * (h ^ 2 + h / d ^ 2) * ff C₂ l₀ h s ≤ 1 / 32 * (h * ff C₂ l₀ h s) := by
      rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) hf0
    rcases le_total 1 (yp C₂ l₀ h s) with hy | hy
    · have s1 := DstarGlue.half_cosh_le hy
      rw [← hfc] at s1
      have s2 := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ h / 8)
      linarith
    · have s1 : 0 ≤ sinh (yp C₂ l₀ h s) := sinh_nonneg_iff.mpr y0
      have s2 : 0 ≤ h / 8 * sinh (yp C₂ l₀ h s) := by positivity
      have f2 : ff C₂ l₀ h s ≤ 2 := DstarGlue.cosh_le_two y0 hy
      have f3 : h * ff C₂ l₀ h s ≤ 1 * 2 := mul_le_mul h1 f2 (by linarith) zero_le_one
      linarith
  have mf := measurable_ff (E := E) C₂ l₀ h
  have q0 : 0 ≤ 1 - h / 32 := by linarith
  refine exists_inv P.par (G := fun s => ENNReal.ofReal (ff C₂ l₀ h s)) mf.ennreal_ofReal (θ := ENNReal.ofReal (1 - h / 32))
    (b := ENNReal.ofReal 3) (A := ENNReal.ofReal (96 / h)) ENNReal.ofReal_ne_top (fun s => ?_) ?_ (fun s hs => ?_) fun n => ?_
  · have m : Measurable fun ω : E × E => step h σ d κ ν s ω := measurable_step.comp measurable_prodMk_left
    have f0 : ∀ s : E × Dir E, 0 ≤ ff C₂ l₀ h s := fun s => (cosh_pos _).le
    have e : PP h σ d κ ν (fun s => ENNReal.ofReal (ff C₂ l₀ h s)) s =
        ENNReal.ofReal (∫ ω, ff C₂ l₀ h (step h σ d κ ν s ω) ∂NL E) := by
      rw [ofReal_integral_eq_lintegral_ofReal (H E h σ d κ ν P hh1 s).1 (.of_forall fun ω => f0 _)]
      exact (lintegral_prod _ ((mf.comp m).ennreal_ofReal).aemeasurable).symm
    rw [e, ← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add (mul_nonneg q0 (f0 s)) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (dr s)
  · rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add (mul_nonneg q0 (by positivity)) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp; ring
  · refine ENNReal.ofReal_le_ofReal ?_
    have a1 := (mid_norm h0.le s.1 s.2).2
    have a2 := LL_le C20 (mid h s.1 s.2) s.2
    have nx : ‖s.1‖ = 0 := by rw [hs, norm_zero]
    have a3 : yp C₂ l₀ h s = 0 := max_eq_right (by linarith)
    rw [ff, a3, cosh_zero, le_div_iff₀ h0]; linarith
  · refine ⟨n + l₀ + 1, fun s hs => ?_⟩
    have a1 := (mid_norm h0.le s.1 s.2).1
    have a2 := LL_ge C20 (mid h s.1 s.2) s.2
    have a4 : DstarRadial.LL C₂ (mid h s.1 s.2) s.2 - l₀ ≤ yp C₂ l₀ h s := le_max_left _ _
    have a5 : ff C₂ l₀ h s < n := by
      rw [← ENNReal.ofReal_natCast] at hs; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (cosh_pos _).le).mp hs
    have a6 : yp C₂ l₀ h s ≤ ff C₂ l₀ h s :=
      (self_le_sinh_iff.mpr (yp_nonneg C₂ l₀ h s)).trans (sinh_lt_cosh _).le
    linarith

end RTS.DstarExist
