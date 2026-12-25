import RTS.Models.ModelAlgorithm.CheckedDrift
import RTS.Models.ModelAlgorithm.CheckedExpansion
import RTS.Directional.Harris.HarrisExplicitRate

/-!
# The stationary law of the second chain (paper: `thm:models`)

`law`: for every step `h ≤ h₀` the second chain has exactly one stationary law. It integrates `exp ((L(x) + |v|²) / 128)` with a bound
that does not depend on `h`, and the palindromic version has a stationary law with the same positions. Existence and uniqueness
come from `minor`: whatever the state is, the refresh leaves the region with a probability that is bounded below at fixed `h`, and
the next step then starts from `z₀`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunLaw

open MdlDefs StepExpansion StepBias RandomStep KineticRefresh RefreshExpansion StepSplitting SplitStep ChainStep
  StationaryLaw MdlRunVel MdlRunLevel MdlRunReset MdlRunRegion MdlRunChain MdlRunWeight MdlRunDrift MdlRunFall
open GrowKernel (Msr)
open HarrisKernel (Har)
open BiasHarris (Drift)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Without a symmetry, a stationary law is a law that the kernel leaves unchanged. -/
theorem stat_bind {k : Kernel (E × E) (E × E)} {μ : Measure (E × E)} : Stat {0} k μ ↔ k ∘ₘ μ = μ := by
  constructor
  · intro H
    refine Measure.ext_of_lintegral _ fun f mf => ?_
    rw [Measure.lintegral_bind k.aemeasurable mf.aemeasurable]
    refine H f mf fun g hg z => ?_
    have e : z + (g, (0 : E)) = z := by rw [Set.mem_singleton_iff.mp hg]; exact add_zero z
    rw [e]
  · intro H f mf _
    rw [← Measure.lintegral_bind k.aemeasurable mf.aemeasurable, H]

/-- **The palindromic version of a chain** has a stationary law with the same positions. -/
theorem palin {γ h : ℝ} (g : 0 < γ) (h0 : 0 < h) {M : Kernel (E × E) (E × E)} [IsMarkovKernel M] {μ : Measure (E × E)}
    [IsProbabilityMeasure μ] (st : (refresh E γ h ∘ₖ M) ∘ₘ μ = μ) :
    (refresh E (γ / 2) h ∘ₖ (M ∘ₖ refresh E (γ / 2) h)) ∘ₘ ((refresh E (γ / 2) h ∘ₖ M) ∘ₘ μ) =
      (refresh E (γ / 2) h ∘ₖ M) ∘ₘ μ ∧
    ∀ f : E → ℝ≥0∞, Measurable f → ∫⁻ z, f z.1 ∂((refresh E (γ / 2) h ∘ₖ M) ∘ₘ μ) = ∫⁻ z, f z.1 ∂μ := by
  have two : refresh E (γ / 2) h ∘ₖ refresh E (γ / 2) h = refresh E γ h := by
    refine Kernel.ext_fun fun z f mf => ?_
    rw [Kernel.lintegral_comp _ _ _ mf]
    exact half_half g h0 mf z
  constructor
  · rw [Measure.comp_assoc]
    have : refresh E (γ / 2) h ∘ₖ (M ∘ₖ refresh E (γ / 2) h) ∘ₖ (refresh E (γ / 2) h ∘ₖ M) =
        (refresh E (γ / 2) h ∘ₖ M) ∘ₖ (refresh E γ h ∘ₖ M) := by
      rw [← two]; simp only [Kernel.comp_assoc]
    rw [this, ← Measure.comp_assoc, st]
  · intro f mf
    have mf1 : Measurable fun z : E × E => f z.1 := mf.comp measurable_fst
    have fr : ∀ γ' y, ∫⁻ x, f x.1 ∂refresh E γ' h y = f y.1 := fun γ' y => by
      rw [lint_O γ' h mf1]; simp [mv]
    have one : ∀ γ', ∫⁻ z, f z.1 ∂((refresh E γ' h ∘ₖ M) ∘ₘ μ) = ∫⁻ z, ∫⁻ y, f y.1 ∂M z ∂μ := fun γ' => by
      rw [Measure.lintegral_bind (Kernel.aemeasurable _) mf1.aemeasurable]
      refine lintegral_congr fun z => ?_
      rw [Kernel.lintegral_comp _ _ _ mf1]
      simp only [fr]
    rw [one, ← one γ, st]

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {L M : E → ℝ} {F s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν]
  {Kh : ℝ → β → E → E →L[ℝ] E} {A : E → ℝ} {κ : ℝ} {γ ℓ C α a ε h₀ : ℝ} {l : ℝ → ℝ} {z₀ : E × E}

/-- **The common part of two steps**: with a probability bounded below the second step starts from `z₀`. -/
theorem minor (D : Data L M F s n S ν Kh A κ) (W : Wgt L F γ ℓ C α a) (g : 0 < γ) (e1 : ε ≤ 1 / 100)
    (X : Lev L M F s n S Kh A l z₀ ε h₀) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ h₀) : ∃ η : Measure (E × E), η ≠ 0 ∧ ∀ z,
      η ≤ (Pr s n ν Kh D.sM.continuous l z₀ γ h ∘ₖ Pr s n ν Kh D.sM.continuous l z₀ γ h) z := by
  have cM := D.sM.continuous
  have R := X.good h h0 h1
  have mk := Pr_markov (ν := ν) (l := l) (z₀ := z₀) D.msr cM γ h
  obtain ⟨P, hP⟩ : ∃ P, P = Pr s n ν Kh cM l z₀ γ h := ⟨_, rfl⟩
  rw [← hP] at mk ⊢
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- a space with one point
    refine ⟨P z₀, IsProbabilityMeasure.ne_zero _, fun z => le_of_eq (Measure.ext fun A _ => ?_)⟩
    rcases A.eq_empty_or_nonempty with rfl | k
    · simp
    · rw [Subsingleton.eq_univ_of_nonempty k, measure_univ, measure_univ]
  obtain ⟨H, hH⟩ : ∃ H, H = h ^ (-(1 / 16 : ℝ)) := ⟨_, rfl⟩
  rw [← hH] at R
  have σ0 := cs_pos g h0
  obtain ⟨u₀, hu₀⟩ := exists_norm_eq E (by positivity : 0 ≤ √|l h| + 1)
  obtain ⟨c, c0, hc⟩ := gauss_minor (E := E) σ0 (H + H) (√|l h| + 2)
  let T : Set (E × E) := {y | l h < Nm M y}
  have mT : MeasurableSet T := measurableSet_lt measurable_const (vel_Nm' cM).measurable
  let O : Set E := {u | l h < ‖u‖ ^ 2} ∩ Metric.ball 0 (√|l h| + 2)
  have oO : IsOpen O := (isOpen_lt continuous_const (by fun_prop)).inter Metric.isOpen_ball
  have O0 : volume O ≠ 0 := by
    refine (oO.measure_pos volume ⟨u₀, ?_, ?_⟩).ne'
    · have a1 := sq_sqrt (abs_nonneg (l h))
      have a2 := sqrt_nonneg |l h|
      have a3 := le_abs_self (l h)
      simp only [Set.mem_setOf_eq, hu₀]; nlinarith
    · rw [mem_ball_zero_iff, hu₀]; linarith
  have O1 : volume O ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  -- the probability of leaving the region
  have leave : ∀ z, c * volume O ≤ P z T := fun z => by
    obtain ⟨z', hz'⟩ : ∃ z', z' = restart (Nm M) (l h) z₀ z := ⟨_, rfl⟩
    have b0 : Nm M z' ≤ l h := by rw [hz']; exact restart_le (X.start h h0 h1) z
    have mI : Measurable (T.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator mT
    have mJ : Measurable (({u : E | l h < ‖u‖ ^ 2}).indicator fun _ => (1 : ℝ≥0∞)) :=
      measurable_const.indicator (measurableSet_lt measurable_const (by fun_prop))
    rw [← lintegral_indicator_one mT]
    change _ ≤ ∫⁻ y, T.indicator (fun _ => (1 : ℝ≥0∞)) y ∂P z
    rw [hP, lint_Pr D.msr cM γ h mI, ← hz']
    have one : ∀ b, c * volume O ≤
        ∫⁻ ξ, T.indicator (fun _ => (1 : ℝ≥0∞)) (mv (GG s n Kh h b z') (ca γ h) (cs γ h) ξ) ∂stdGaussian E := fun b => by
      obtain ⟨w, e, env, Y⟩ := stp D W g e1 R b0 b
      have nm : ‖ca γ h • (GG s n Kh h b z').2‖ ≤ H + H := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg Y.c0]
        refine (mul_le_of_le_one_left (norm_nonneg _) Y.c1).trans ?_
        change ‖nv s n Kh h b z'‖ ≤ _
        rw [env]
        exact (norm_add_le _ _).trans (add_le_add Y.bv Y.bw')
      refine le_trans ?_ ((hc _ nm _ mJ).trans (lintegral_mono fun ξ => ?_))
      · gcongr
        rw [lintegral_indicator_const (measurableSet_lt measurable_const (by fun_prop)), one_mul,
          Measure.restrict_apply (measurableSet_lt measurable_const (by fun_prop))]
        exact measure_mono (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)
      · by_cases k : ca γ h • (GG s n Kh h b z').2 + cs γ h • ξ ∈ {u : E | l h < ‖u‖ ^ 2}
        · have k' : mv (GG s n Kh h b z') (ca γ h) (cs γ h) ξ ∈ T := by
            have k1 : l h < ‖ca γ h • (GG s n Kh h b z').2 + cs γ h • ξ‖ ^ 2 := k
            have k2 := D.M0 (GG s n Kh h b z').1
            change l h < M (GG s n Kh h b z').1 + ‖ca γ h • (GG s n Kh h b z').2 + cs γ h • ξ‖ ^ 2
            linarith
          rw [Set.indicator_of_mem k, Set.indicator_of_mem k']
        · rw [Set.indicator_of_notMem k]; exact bot_le
    calc c * volume O = ∑ b, c * volume O * ν {b} := by
          rw [← mul_sum, sum_measure_singleton]; simp
      _ ≤ _ := sum_le_sum fun b _ => by gcongr; exact one b
  -- outside the region the step starts from `z₀`
  have same : ∀ y ∈ T, P y = P z₀ := fun y hy => by
    have : ∀ y, P y = (refresh E γ h ∘ₖ Mk s n ν Kh h) (restart (Nm M) (l h) z₀ y) := fun y => by
      rw [hP, Pr, Kernel.comp_apply, Kernel.comp_apply, Mr_apply]
    rw [this, this z₀, restart_out (show l h < Nm M y from hy), restart_in (X.start h h0 h1)]
  refine ⟨(c * volume O) • P z₀, fun k => ?_, fun z => Measure.le_iff.mpr fun B mB => ?_⟩
  · have := congrArg (fun m : Measure (E × E) => m Set.univ) k
    simp [c0, O0] at this
  · rw [Kernel.comp_apply' _ _ _ mB]
    calc _ = c * volume O * P z₀ B := by simp
      _ ≤ P z T * P z₀ B := by gcongr; exact leave z
      _ = ∫⁻ y in T, P y B ∂P z := by
          rw [setLIntegral_congr_fun mT fun y hy => by rw [same y hy], setLIntegral_const, mul_comm]
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **The stationary law of the second chain.** For every step `h ≤ h₀` there is exactly one. Its moment and the moment of the law of
the palindromic version are bounded uniformly in `h`, and both laws have the same positions. -/
theorem law (D : Data L M F s n S ν Kh A κ) (W : Wgt L F γ ℓ C α a) (g : 0 < γ) (e1 : ε ≤ 1 / 100) (e2 : ε * Big E γ ℓ α a ≤ 1)
    (X : Lev L M F s n S Kh A l z₀ ε h₀) (X' : Lev L M F s n S Kh A l z₀ (1 / 100) h₀) :
    ∃ B η B' : ℝ, 0 ≤ B ∧ 0 < η ∧ 0 ≤ B' ∧ ∀ h, 0 < h → h ≤ h₀ → ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧
      Stat {0} (Pr s n ν Kh D.sM.continuous l z₀ γ h) μ ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Stat {0} (Pr s n ν Kh D.sM.continuous l z₀ γ h) μ' → μ' = μ) ∧
      ∫⁻ z, ENNReal.ofReal (exp (1 / 128 * Nm L z)) ∂μ ≤ ENNReal.ofReal B ∧
      ∃ μ' : Measure (E × E), IsProbabilityMeasure μ' ∧ Stat {0} (Qr s n ν Kh D.sM.continuous l z₀ γ h) μ' ∧
        ∫⁻ z, ENNReal.ofReal (exp (η * Nm L z)) ∂μ' ≤ ENNReal.ofReal B' ∧
        ∀ f : E → ℝ≥0∞, Measurable f → ∫⁻ z, f z.1 ∂μ' = ∫⁻ z, f z.1 ∂μ := by
  have cM := D.sM.continuous
  have cV := W.cont D.model.smooth.continuous
  have cN := vel_Nm' D.model.smooth.continuous
  obtain ⟨K, K0, dr⟩ := drift D W g e1 e2 X (θ := 1 / 32) (by norm_num) le_rfl
  obtain ⟨η, A', η0, A'0, tm⟩ := MdlRunExpand.tame (γ := γ / 2) D X' (half_pos g) (1 / 128) (by norm_num)
  refine ⟨32 * (K + 1), η, A' * (32 * (K + 1)), by positivity, η0, by positivity, fun h h0 h1 => ?_⟩
  have hh := h1.trans X.h1
  have mk := Pr_markov (ν := ν) (l := l) (z₀ := z₀) D.msr cM γ h
  have mM := Mr_markov (ν := ν) (l := l) (z₀ := z₀) D.msr cM h
  have V0 : ∀ z, 0 ≤ Vh L F a z := fun z =>
    (div_nonneg (MdlCutLaw.Nm_nonneg D.model.one z) (by norm_num)).trans (W.two D.model.one z).1
  have Dr : Drift (Pr s n ν Kh cM l z₀ γ h) (fun z => exp (1 / 32 * Vh L F a z)) (1 - 1 / 32 * h) ((K + 1) * h) :=
    ⟨by fun_prop, fun z => one_le_exp (mul_nonneg (by norm_num) (V0 z)), by linarith, by linarith, by positivity, fun z =>
      (dr h h0 h1 z).trans (ENNReal.ofReal_le_ofReal (by nlinarith))⟩
  -- existence and uniqueness
  obtain ⟨ζ, ζ0, hζ⟩ := minor D W g e1 X h0 h1
  have two : (Pr s n ν Kh cM l z₀ γ h) ^ 2 = Pr s n ν Kh cM l z₀ γ h ∘ₖ Pr s n ν Kh cM l z₀ γ h := by rw [pow_two]; rfl
  have har : Har (Pr s n ν Kh cM l z₀ γ h ∘ₖ Pr s n ν Kh cM l z₀ γ h) (fun z => exp (1 / 32 * Vh L F a z)) ((1 - 1 / 32 * h) ^ 2)
      ((K + 1) * h / (1 - (1 - 1 / 32 * h))) (4 * ((K + 1) * h / (1 - (1 - 1 / 32 * h))) / (1 - (1 - 1 / 32 * h) ^ 2) + 1) ζ := by
    refine ⟨Dr.meas, Dr.one, by positivity, by nlinarith, ?_, fun z => ?_, le_rfl, fun z _ => hζ z, ζ0⟩
    · have : 0 < 1 - (1 - 1 / 32 * h) := by linarith
      positivity
    · rw [← two]; exact Dr.pow 2 z
  obtain ⟨μ, pμ, sμ, uμ⟩ := HarrisLaw.stationary_two har
  have m1 : ∫⁻ z, ENNReal.ofReal (exp (1 / 128 * Nm L z)) ∂μ ≤ ENNReal.ofReal (32 * (K + 1)) := by
    refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_).trans ((Dr.moment sμ).trans (le_of_eq ?_))
    · exact exp_le_exp.mpr (by have := (W.two D.model.one z).1; linarith)
    · congr 1
      rw [div_eq_iff (by intro q; linarith)]; ring
  refine ⟨μ, pμ, stat_bind.mpr sμ, fun μ' p' s' => uμ μ' p' (stat_bind.mp s'), m1, ?_⟩
  -- the palindromic version
  obtain ⟨q1, q2⟩ := palin g h0 (M := Mr s n ν Kh cM l z₀ h) sμ
  refine ⟨_, inferInstance, stat_bind.mpr q1, ?_, q2⟩
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) (by fun_prop)]
  calc _ ≤ ∫⁻ z, ENNReal.ofReal A' * ENNReal.ofReal (exp (1 / 128 * Nm L z)) ∂μ :=
        lintegral_mono fun z => (tm h h0 h1 z).trans (le_of_eq (ENNReal.ofReal_mul A'0))
    _ ≤ ENNReal.ofReal A' * ENNReal.ofReal (32 * (K + 1)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
    _ = _ := (ENNReal.ofReal_mul A'0).symm

end RTS.MdlRunLaw
