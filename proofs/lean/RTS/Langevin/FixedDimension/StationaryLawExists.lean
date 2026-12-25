import RTS.Langevin.FixedDimension.FarDriftChain
import RTS.Concentration.FixedStep.RotationInvariantStationary
/-!
# Existence of a stationary law for the chain without refreshment (part of `res:finiteD`(i))

Averages of the laws started from a rotation-invariant law have uniformly bounded exponential moments, so they are tight, and
every limit is stationary and rotation invariant (`kb`, `exist`). The dimension is any `D ≥ 2` and the friction is fixed.
-/
open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal BoundedContinuousFunction

namespace RTS.FinDExist
open Sampler NoisyStep StepMoments Existence FinDBase FinDDrift BiasHarris

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The transition operator maps bounded continuous functions to bounded continuous functions. -/
theorem feller (h τ b : ℝ) (f : (E × Dir E) →ᵇ ℝ) : Continuous fun s => ∫ y, f y ∂PK E h τ b s := by
  have e : (fun s => ∫ y, f y ∂PK E h τ b s) = fun s => ∫ ζ, f (stp h τ b s ζ) ∂stdGaussian E := by
    funext s; exact int_PK h τ b f.continuous.measurable s
  rw [e]
  have c : Continuous fun p : (E × Dir E) × E => f (stp h τ b p.1 p.2) := f.continuous.comp (continuous_stp h τ b)
  refine continuous_of_dominated (bound := fun _ => ‖f‖) (fun s => ?_) (fun s => .of_forall fun ζ => f.norm_coe_le_norm _)
    (integrable_const _) (.of_forall fun ζ => ?_)
  · have h1 : Continuous fun ζ : E => (s, ζ) := Continuous.prodMk_right s
    exact (c.comp h1).aestronglyMeasurable
  · have h1 : Continuous fun s : E × Dir E => (s, ζ) := Continuous.prodMk_left ζ
    exact c.comp h1

/-- **Limits of averages.** -/
theorem kb [Nontrivial E] {P : Kernel (E × Dir E) (E × Dir E)} [IsMarkovKernel P]
    (fe : ∀ f : (E × Dir E) →ᵇ ℝ, Continuous fun s => ∫ y, f y ∂P s)
    (hi : ∀ (g : E ≃ₗᵢ[ℝ] E) (s : E × Dir E), P (rotS g s) = (P s).map (rotS g)) {t : ℝ} (t0 : 0 < t) {A : ℝ≥0∞} (Af : A ≠ ∞)
    (bound : ∀ (k : ℕ) (s : E × Dir E), s.1 = 0 → ∫⁻ y, ENNReal.ofReal (exp (t * ‖y.1‖)) ∂(P ^ k) s ≤ A) :
    ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ P ∘ₘ μ = μ ∧ Inv μ := by
  obtain ⟨G, hG⟩ : ∃ G : E × Dir E → ℝ≥0∞, G = fun s => ENNReal.ofReal (exp (t * ‖s.1‖)) := ⟨_, rfl⟩
  have mG : Measurable G := by rw [hG]; fun_prop
  obtain ⟨μ₀, pμ₀, iμ₀, zμ₀⟩ := start (E := E)
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → Measure (E × Dir E), μ = fun n => (P ^ n : Kernel (E × Dir E) (E × Dir E)) ∘ₘ μ₀ := ⟨_, rfl⟩
  have μs : ∀ n, μ (n + 1) = P ∘ₘ μ n := fun n => by
    rw [hμ]; simp only
    rw [pow_succ']; exact (Measure.comp_assoc (μ := μ₀) (κ := P ^ n) (η := P)).symm
  have μ0 : μ 0 = μ₀ := by rw [hμ]; simp only [pow_zero]; exact Measure.id_comp
  have pr : ∀ n, IsProbabilityMeasure (μ n) ∧ Inv (μ n) := by
    intro n; induction n with
    | zero => rw [μ0]; exact ⟨pμ₀, iμ₀⟩
    | succ n ih =>
      have := ih.1
      rw [μs]
      refine ⟨inferInstance, fun g => ?_⟩
      have mg := (continuous_rotS g).measurable
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      have m1 : Measurable fun s => f (rotS g s) := hf.comp mg
      have m2 : Measurable fun s => ∫⁻ y, f y ∂P s := hf.lintegral_kernel
      rw [lintegral_map hf mg, lintegral_bind (Kernel.aemeasurable _) m1.aemeasurable,
          lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
      conv_rhs => rw [← ih.2 g]
      rw [lintegral_map m2 mg]
      refine lintegral_congr fun s => ?_
      rw [hi g s, lintegral_map hf mg]
  have prI := fun n => (pr n).1
  have bd : ∀ n, ∫⁻ s, G s ∂μ n ≤ A := fun n => by
    rw [hμ]; simp only
    rw [lintegral_bind (Kernel.aemeasurable _) mG.aemeasurable]
    calc _ ≤ ∫⁻ _, A ∂μ₀ := by
          refine lintegral_mono_ae ?_
          filter_upwards [zμ₀] with s hs
          rw [hG]; exact bound n s hs
      _ = A := by simp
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
          gcongr with k; exact bd k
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
    refine ⟨Metric.closedBall 0 (N / t) ×ˢ Set.univ, (isCompact_closedBall _ _).prod isCompact_univ, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have sub : (Metric.closedBall (0 : E) (N / t) ×ˢ (Set.univ : Set (Dir E)))ᶜ ⊆
        {s | (N : ℝ≥0∞) ≤ G s} := by
      intro s hs
      have hs : N / t < ‖s.1‖ := by simpa using hs
      rw [div_lt_iff₀' t0] at hs
      show (N : ℝ≥0∞) ≤ G s
      rw [hG, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hs.le.trans (by linarith [add_one_le_exp (t * ‖s.1‖)]))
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
  -- the transition operator on bounded continuous functions
  let Pf : ((E × Dir E) →ᵇ ℝ) → ((E × Dir E) →ᵇ ℝ) := fun f =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun s => ∫ y, f y ∂P s) (fe f) ‖f‖ fun s => by
      simpa using norm_integral_le_of_norm_le_const (μ := P s) (.of_forall fun s => f.norm_coe_le_norm s)
  have Pi : ∀ (μ : Measure (E × Dir E)) [IsProbabilityMeasure μ] (f : (E × Dir E) →ᵇ ℝ), ∫ y, f y ∂(P ∘ₘ μ) = ∫ s, Pf f s ∂μ :=
    fun μ _ f => RateStationary.int_comp P μ (f.integrable _)
  refine ⟨μ', inferInstance, ?_, fun g => ?_⟩
  · refine ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := P ∘ₘ (μ' : Measure (E × Dir E))) fun f => ?_
    rw [Pi _ f]
    have l1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim (Pf f)
    have l2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim f
    have l3 : Tendsto (fun n => ∫ s, Pf f s ∂V n - ∫ s, f s ∂V n) atTop (𝓝 0) := by
      have iv : ∀ n (f : (E × Dir E) →ᵇ ℝ), ∫ s, f s ∂V n =
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫ s, f s ∂μ k := fun n f => by
        rw [hV]; simp only
        rw [integral_smul_measure, integral_finsetSum_measure fun k _ => f.integrable _,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
      have e : ∀ n, ∫ s, Pf f s ∂V n - ∫ s, f s ∂V n =
          ((n + 1 : ℕ) : ℝ)⁻¹ * (∫ s, f s ∂μ (n + 1) - ∫ s, f s ∂μ 0) := fun n => by
        rw [iv, iv, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_range_sub (fun n => ∫ s, f s ∂μ n) (n + 1)]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [μs, Pi _ f]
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

/-- **A rotation-invariant stationary law exists.** -/
theorem exist (hE : 2 ≤ Module.finrank ℝ E) {g κ : ℝ} (g0 : 0 < g) (κ0 : 0 < κ) : ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
    ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ PK E h √(g * h) (κ * h) ∘ₘ μ = μ ∧ Inv μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨T, lam, h₀, q, K, S, T0, l0, h00, -, q0, q1, K0, S1, H⟩ := over_time hE g0 κ0
  refine ⟨h₀, h00, fun h hh hh₀ => ?_⟩
  obtain ⟨H1, H2⟩ := H h hh hh₀
  set P := PK E h √(g * h) (κ * h) with hP
  set L := ⌈T / h⌉₊ with hL
  have L0 : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have mW := measurable_W (E := E) lam
  have D : Drift (P ^ L) (W lam) q K := ⟨mW, fun z => one_le_exp (by positivity), q0, q1, K0, H1⟩
  refine kb (feller h _ _) (fun g s => PK_inv g h _ _ s) l0
      (A := ENNReal.ofReal (S * (1 + K / (1 - q)))) ENNReal.ofReal_ne_top fun k s hs => ?_
  have W1 : W lam s = 1 := by rw [W, hs, norm_zero, mul_zero, exp_zero]
  have e : k = k % L + L * (k / L) := (Nat.mod_add_div k L).symm
  have S0 : 0 ≤ S := by linarith
  have q2 : 0 < 1 - q := by linarith
  show ∫⁻ y, ENNReal.ofReal (W lam y) ∂(P ^ k) s ≤ _
  rw [e, pow_add_apply, pow_mul, lintegral_bind (Kernel.aemeasurable _) (mW.ennreal_ofReal.aemeasurable)]
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (S * W lam z) ∂((P ^ L) ^ (k / L)) s := lintegral_mono fun z => H2 _ (Nat.mod_lt k L0).le z
    _ = ENNReal.ofReal S * ∫⁻ z, ENNReal.ofReal (W lam z) ∂((P ^ L) ^ (k / L)) s := by
      simp only [ENNReal.ofReal_mul S0]
      rw [lintegral_const_mul _ mW.ennreal_ofReal]
    _ ≤ ENNReal.ofReal S * ENNReal.ofReal (q ^ (k / L) * W lam s + K / (1 - q)) := by gcongr; exact D.pow _ s
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul S0, W1]
      refine ENNReal.ofReal_le_ofReal ?_
      have : q ^ (k / L) ≤ 1 := pow_le_one₀ q0 q1.le
      gcongr; linarith

end RTS.FinDExist
