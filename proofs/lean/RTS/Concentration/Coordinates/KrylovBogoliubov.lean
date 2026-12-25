import RTS.Basics.LinearChains.StationaryChainLimits

/-!
# Existence of a stationary law (paper: `ass:C`(ii), (iii))

`exists_stat` is the Krylov-Bogoliubov argument for a chain that is continuous at every state for almost every value of the
noise and has a Lyapunov function with relatively compact sublevel sets.
-/

open MeasureTheory Measure Filter Topology
open scoped ENNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace RTS.CoordExist

open CoordPath

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} [IsProbabilityMeasure N]

theorem measurable_Op_iter (mΦ : Measurable Φ) {f : S → ℝ≥0∞} (hf : Measurable f) (n : ℕ) : Measurable ((Op Φ N)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_Op mΦ ih

theorem Op_iter_mono {f g : S → ℝ≥0∞} (h : f ≤ g) (n : ℕ) : (Op Φ N)^[n] f ≤ (Op Φ N)^[n] g := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact Op_mono ih

theorem Op_iter_affine (mΦ : Measurable Φ) {a c : ℝ≥0∞} (hc : c ≠ ∞) {f : S → ℝ≥0∞} (n : ℕ) :
    (Op Φ N)^[n] (fun s => a + c * f s) = fun s => a + c * (Op Φ N)^[n] f s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext s
    rw [Op_affine a hc, Function.iterate_succ_apply']

/-- Iterates of the drift inequality from one state. -/
theorem iter_bound (mΦ : Measurable Φ) {G : S → ℝ≥0∞} {m : ℕ} (hm : m ≠ 0) {b : ℝ≥0∞}
    (dr : ∀ s, (Op Φ N)^[m] G s ≤ b + 2⁻¹ * G s) (s₀ : S) (n : ℕ) :
    (Op Φ N)^[n] G s₀ ≤ ∑ j ∈ Finset.range m, (Op Φ N)^[j] G s₀ + 2 * b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with h | h
    · refine le_add_right ?_
      exact Finset.single_le_sum (f := fun j => (Op Φ N)^[j] G s₀) (fun _ _ => zero_le) (Finset.mem_range.mpr h)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      have k1 := ih k (by omega)
      have k2 : (Op Φ N)^[k + m] G s₀ ≤ b + 2⁻¹ * (Op Φ N)^[k] G s₀ := by
        rw [Function.iterate_add_apply]
        refine (Op_iter_mono (fun s => dr s) k s₀).trans_eq ?_
        rw [Op_iter_affine mΦ (by simp)]
      refine k2.trans ?_
      calc _ ≤ b + 2⁻¹ * (∑ j ∈ Finset.range m, (Op Φ N)^[j] G s₀ + 2 * b) := by gcongr
        _ = 2⁻¹ * ∑ j ∈ Finset.range m, (Op Φ N)^[j] G s₀ + 2 * b := by
            rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul, add_left_comm, two_mul]
        _ ≤ _ := by
            gcongr
            exact mul_le_of_le_one_left' (by simp)

variable [MetricSpace S] [BorelSpace S] [SecondCountableTopology S]

set_option maxHeartbeats 1000000 in
/-- **Krylov-Bogoliubov.** -/
theorem exists_stat (mΦ : Measurable Φ) (ct : ∀ s, ∀ᵐ ω ∂N, ContinuousAt (fun s => Φ (s, ω)) s) {G : S → ℝ≥0∞}
    (mG : Measurable G) (cpt : ∀ n : ℕ, ∃ K : Set S, IsCompact K ∧ ∀ s, G s < n → s ∈ K) {m : ℕ} (hm : m ≠ 0) {b : ℝ≥0∞}
    (hb : b ≠ ∞) (dr : ∀ s, (Op Φ N)^[m] G s ≤ b + 2⁻¹ * G s) (s₀ : S) (fin : ∀ j < m, (Op Φ N)^[j] G s₀ ≠ ∞) :
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ Stat Φ N μ := by
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ j ∈ Finset.range m, (Op Φ N)^[j] G s₀ + 2 * b := ⟨_, rfl⟩
  have Af : A ≠ ∞ := by
    rw [hA]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun j hj => fin j (Finset.mem_range.mp hj),
      ENNReal.mul_ne_top (by simp) hb⟩
  -- the operator on bounded continuous functions
  let Pf : (S →ᵇ ℝ) → (S →ᵇ ℝ) := fun f =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun s => ∫ ω, f (Φ (s, ω)) ∂N)
      (continuous_iff_continuousAt.mpr fun s => by
        refine continuousAt_of_dominated (bound := fun _ => ‖f‖)
          (.of_forall fun s => (f.continuous.measurable.comp (mΦ.comp measurable_prodMk_left)).aestronglyMeasurable)
          (.of_forall fun s => .of_forall fun ω => f.norm_coe_le_norm _) (integrable_const _) ?_
        filter_upwards [ct s] with ω hω using f.continuous.continuousAt.comp hω)
      ‖f‖ (fun s => by
        have := norm_integral_le_of_norm_le_const (μ := N) (.of_forall fun ω => f.norm_coe_le_norm (Φ (s, ω)))
        simpa using this)
  have PI : ∀ (μ : Measure S) [IsProbabilityMeasure μ] (f : S →ᵇ ℝ), ∫ s, f s ∂law Φ N μ = ∫ s, Pf f s ∂μ := by
    intro μ _ f
    rw [law, integral_map mΦ.aemeasurable f.continuous.aestronglyMeasurable, integral_prod]
    · rfl
    · exact Integrable.of_bound (f.continuous.measurable.comp mΦ).aestronglyMeasurable ‖f‖
        (.of_forall fun p => f.norm_coe_le_norm _)
  -- the laws of the chain from `s₀`
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → Measure S, μ = fun n => (law Φ N)^[n] (dirac s₀) := ⟨_, rfl⟩
  have μs : ∀ n, μ (n + 1) = law Φ N (μ n) := fun n => by rw [hμ]; exact Function.iterate_succ_apply' _ _ _
  have pr : ∀ n, IsProbabilityMeasure (μ n) := fun n => by rw [hμ]; exact prob_iter mΦ n
  have bound : ∀ n, ∫⁻ s, G s ∂μ n ≤ A := fun n => by
    rw [hμ, hA]
    simp only
    rw [lint_iter mΦ mG, lintegral_dirac' _ (measurable_Op_iter mΦ mG n)]
    exact iter_bound mΦ hm dr s₀ n
  -- averages
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Measure S, V = fun n => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n + 1), μ k := ⟨_, rfl⟩
  have c1 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞) = 1 := fun n =>
    ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)
  have Vl : ∀ n (f : S → ℝ≥0∞), ∫⁻ s, f s ∂V n = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫⁻ s, f s ∂μ k :=
    fun n f => by rw [hV]; simp only; rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  have Vp : ∀ n, IsProbabilityMeasure (V n) := fun n => ⟨by
    have := Vl n 1
    simp only [Pi.one_apply, lintegral_one, measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    rw [this, c1]⟩
  have Vb : ∀ n, ∫⁻ s, G s ∂V n ≤ A := fun n => by
    rw [Vl]
    calc _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), A := by gcongr with k; exact bound k
      _ = A := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, c1, one_mul]
  let W : ℕ → ProbabilityMeasure S := fun n => ⟨V n, Vp n⟩
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure S) : Measure S) | μ ∈ Set.range W} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top Af hε.ne')
    have n0 : (n : ℝ≥0∞) ≠ 0 := (lt_of_le_of_lt zero_le hn).ne'
    obtain ⟨K, hK, KG⟩ := cpt n
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have sub : Kᶜ ⊆ {s | (n : ℝ≥0∞) ≤ G s} := fun s hs => not_lt.mp fun h => hs (KG s h)
    calc V i _ ≤ V i {s | (n : ℝ≥0∞) ≤ G s} := measure_mono sub
      _ ≤ (∫⁻ s, G s ∂V i) / n := meas_ge_le_lintegral_div mG.aemeasurable n0 (ENNReal.natCast_ne_top _)
      _ ≤ A / n := by gcongr; exact Vb i
      _ ≤ ε := by
          rw [ENNReal.div_le_iff n0 (ENNReal.natCast_ne_top _), mul_comm]
          exact (ENNReal.div_le_iff_le_mul (.inl hε.ne') (.inr n0)).mp hn.le
  obtain ⟨μ', -, lim⟩ := (isCompact_closure_of_isTightMeasureSet tight).ultrafilter_le_nhds
    ((hyperfilter ℕ).map W) (by
      rw [le_principal_iff]
      exact Filter.mem_of_superset (Filter.range_mem_map) subset_closure)
  have lim : Tendsto W (hyperfilter ℕ : Filter ℕ) (𝓝 μ') := lim
  have hy : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  refine ⟨μ', inferInstance, ?_⟩
  have := prob_law (N := N) (μ := (μ' : Measure S)) mΦ
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := law Φ N (μ' : Measure S)) fun f => ?_
  rw [PI _ f]
  have l1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim (Pf f)
  have l2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim f
  have l3 : Tendsto (fun n => ∫ s, Pf f s ∂V n - ∫ s, f s ∂V n) atTop (𝓝 0) := by
    have iv : ∀ n (f : S →ᵇ ℝ), ∫ s, f s ∂V n = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫ s, f s ∂μ k := fun n f => by
      rw [hV]; simp only
      rw [integral_smul_measure, integral_finsetSum_measure fun k _ => f.integrable _, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, smul_eq_mul]
    have e : ∀ n, ∫ s, Pf f s ∂V n - ∫ s, f s ∂V n = ((n + 1 : ℕ) : ℝ)⁻¹ * (∫ s, f s ∂μ (n + 1) - ∫ s, f s ∂μ 0) := fun n => by
      rw [iv, iv, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_range_sub (fun n => ∫ s, f s ∂μ n) (n + 1)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [μs, PI _ f]
    simp only [e]
    refine squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1) * (2 * ‖f‖)) (fun n => ?_) ?_
    · rw [norm_mul, norm_inv, Real.norm_natCast, ← one_div]; push_cast
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have k : ∀ n, ‖∫ s, f s ∂μ n‖ ≤ ‖f‖ := fun n => by
        simpa using norm_integral_le_of_norm_le_const (μ := μ n) (.of_forall fun s => f.norm_coe_le_norm s)
      exact (norm_sub_le _ _).trans (by linarith [k (n + 1), k 0])
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (2 * ‖f‖)
  have := tendsto_nhds_unique (l1.sub l2) (l3.mono_left hy)
  linarith

end RTS.CoordExist
