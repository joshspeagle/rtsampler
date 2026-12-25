import RTS.Collapse.RankTwoThree.OneSidedTestFunctions

/-!
# Test functions with an error that tends to zero pointwise (paper: `res:collapse-three`, unbounded data scores)

`null_of_family`: let a finite law `μ` be annihilated by the generator on `C³` functions with compact support, and let `W ≥ 0` be
continuous. Suppose that for every `i` there is a `C³` function `f`, bounded on the phase space, with `𝓛 f ≥ W - e i`, where the
continuous errors `e i ≥ 0` have a common bound and tend to zero at every point. Then `W = 0` almost surely under `μ`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RankFamily

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried RankJet RankTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem null_of_family {lam c τ : ℝ} {s : E → E} {K : E → E →L[ℝ] E} (hs : Continuous s) (hK : Continuous K)
    {μ : Measure (Phase E)} [IsFiniteMeasure μ]
    (ann : ∀ f : E × E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f → ∫ z, gen lam c τ s K f (up z) ∂μ = 0)
    {W : Phase E → ℝ} (cW : Continuous W) (W0 : ∀ z, 0 ≤ W z)
    {e : ℕ → Phase E → ℝ} (ce : ∀ i, Continuous (e i)) (e0 : ∀ i z, 0 ≤ e i z) {D : ℝ} (eD : ∀ i z, e i z ≤ D)
    (el : ∀ z, Tendsto (fun i => e i z) atTop (𝓝 0))
    (hF : ∀ i, ∃ f : E × E → ℝ, ContDiff ℝ 3 f ∧ (∃ B, ∀ z : Phase E, |f (up z)| ≤ B) ∧
      ∀ z : Phase E, W z - e i z ≤ gen lam c τ s K f (up z)) : ∀ᵐ z ∂μ, W z = 0 := by
  have ie : ∀ i, Integrable (e i) μ := fun i => (integrable_const D).mono' (ce i).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_of_nonneg (e0 i z)]; exact eD i z)
  have le : Tendsto (fun i => ∫ z, e i z ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ) (F := e) (f := fun _ => 0) (fun _ => D)
      (fun i => (ce i).aestronglyMeasurable) (integrable_const D)
      (fun i => .of_forall fun z => by rw [Real.norm_of_nonneg (e0 i z)]; exact eD i z) (.of_forall el)
    rwa [integral_zero] at this
  obtain ⟨θ, t1, t2, t3, t4, t5, C, C0, t6⟩ := bump (E := E)
  have key : ∀ n : ℕ, ∀ᵐ z ∂μ, ‖z.1‖ ≤ n → W z = 0 := fun n => by
    obtain ⟨S, hS⟩ : ∃ S : Set (Phase E), S = {z | ‖z.1‖ ≤ n} := ⟨_, rfl⟩
    have cS : IsClosed S := by rw [hS]; exact isClosed_le continuous_fst.norm continuous_const
    have kS : IsCompact S := by
      have : S = (Metric.closedBall (0 : E) n) ×ˢ (Set.univ : Set (Dir E)) := by
        ext z; simp [hS]
      rw [this]; exact (isCompact_closedBall _ _).prod isCompact_univ
    have iS : IntegrableOn W S μ := cW.continuousOn.integrableOn_compact kS
    have bd : ∀ η : ℝ, 0 < η → ∫ z in S, W z ∂μ ≤ η + η * μ.real Set.univ := fun η hη => by
      obtain ⟨i, hi⟩ := (le.eventually (gt_mem_nhds hη)).exists
      obtain ⟨f, f1, ⟨B, f2⟩, f3⟩ := hF i
      obtain ⟨B', hB'⟩ : ∃ B', B' = |B| := ⟨_, rfl⟩
      have B0 : 0 ≤ B' := by rw [hB']; exact abs_nonneg _
      have f2' : ∀ z : Phase E, |f (up z)| ≤ B' := fun z => (f2 z).trans (by rw [hB']; exact le_abs_self _)
      obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min (1 / ((n : ℝ) + 1)) (η / (C * B' + 1)) := ⟨_, rfl⟩
      have CB : 0 ≤ C * B' := mul_nonneg C0 B0
      have ρ0 : 0 < ρ := by rw [hρ]; positivity
      have ρ1 : ρ * n ≤ 1 := by
        have h1 : ρ ≤ 1 / ((n : ℝ) + 1) := by rw [hρ]; exact min_le_left _ _
        calc ρ * n ≤ 1 / ((n : ℝ) + 1) * n := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
      have ρ2 : ρ * (C * B') ≤ η := by
        have h1 : ρ ≤ η / (C * B' + 1) := by rw [hρ]; exact min_le_right _ _
        calc ρ * (C * B') ≤ η / (C * B' + 1) * (C * B' + 1) := mul_le_mul h1 (by linarith) CB (by positivity)
          _ = η := by field_simp
      have cθ : ContDiff ℝ 3 fun x => θ (ρ • x) := t1.comp (contDiff_id.const_smul ρ)
      have hf : ContDiff ℝ 3 fun z : E × E => θ (ρ • z.1) * (f z * θ ((1 / 2 : ℝ) • z.2)) :=
        (cθ.comp contDiff_fst).mul (f1.mul (t1.comp (contDiff_snd.const_smul _)))
      have kf : HasCompactSupport fun z : E × E => θ (ρ • z.1) * (f z * θ ((1 / 2 : ℝ) • z.2)) := by
        refine HasCompactSupport.intro ((isCompact_closedBall (0 : E) (2 / ρ)).prod (isCompact_closedBall (0 : E) 4))
          fun z hz => ?_
        rw [Set.mem_prod, mem_closedBall_zero_iff, mem_closedBall_zero_iff, not_and_or, not_le, not_le] at hz
        rcases hz with hz | hz
        · rw [div_lt_iff₀ ρ0] at hz
          rw [t5 (ρ • z.1) (by rw [norm_smul, Real.norm_of_nonneg ρ0.le]; linarith), zero_mul]
        · rw [t5 ((1 / 2 : ℝ) • z.2) (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith), mul_zero, mul_zero]
      have i1 := integrable_gen (lam := lam) (c := c) (τ := τ) hs hK (hf.of_le (by norm_num)) kf μ
      have ct := t1.continuous
      have cF : Continuous fun z : Phase E => θ (ρ • z.1) * W z := by fun_prop
      have iF : Integrable (fun z : Phase E => θ (ρ • z.1) * W z) μ := by
        refine cF.integrable_of_hasCompactSupport (HasCompactSupport.intro
          ((isCompact_closedBall (0 : E) (2 / ρ)).prod (isCompact_univ (X := Dir E))) fun z hz => ?_)
        rw [Set.mem_prod, mem_closedBall_zero_iff, not_and_or, not_le] at hz
        rcases hz with hz | hz
        · rw [div_lt_iff₀ ρ0] at hz
          rw [t5 (ρ • z.1) (by rw [norm_smul, Real.norm_of_nonneg ρ0.le]; linarith), zero_mul]
        · exact absurd (Set.mem_univ _) hz
      have low : ∀ z : Phase E, θ (ρ • z.1) * W z - (e i z + η) ≤
          gen lam c τ s K (fun z => θ (ρ • z.1) * (f z * θ ((1 / 2 : ℝ) • z.2))) (up z) := fun z => by
        rw [gen_cut lam c τ s K f1 cθ t4 z]
        have d1 : HasFDerivAt (fun x => θ (ρ • x)) ((fderiv ℝ θ (ρ • z.1)).comp (ρ • ContinuousLinearMap.id ℝ E)) z.1 :=
          ((t1.differentiable three_ne_zero) (ρ • z.1)).hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).const_smul ρ)
        have d2 : fderiv ℝ (fun x => θ (ρ • x)) z.1 (z.2 : E) = ρ * fderiv ℝ θ (ρ • z.1) (z.2 : E) := by
          rw [d1.fderiv]
          change fderiv ℝ θ (ρ • z.1) (ρ • (z.2 : E)) = _
          rw [map_smul, smul_eq_mul]
        have h1 := (fderiv ℝ θ (ρ • z.1)).le_opNorm (z.2 : E)
        rw [norm_dir, mul_one] at h1
        have h2 : |f (up z) * (ρ * fderiv ℝ θ (ρ • z.1) (z.2 : E))| ≤ η := by
          rw [abs_mul, abs_mul, abs_of_pos ρ0]
          calc |f (up z)| * (ρ * |fderiv ℝ θ (ρ • z.1) (z.2 : E)|) ≤ B' * (ρ * C) :=
                mul_le_mul (f2' z) (mul_le_mul_of_nonneg_left (h1.trans (t6 _)) ρ0.le) (by positivity) B0
            _ = ρ * (C * B') := by ring
            _ ≤ η := ρ2
        have h3 := mul_le_mul_of_nonneg_left (f3 z) (t2 (ρ • z.1))
        have h4 : θ (ρ • z.1) * e i z ≤ e i z := by nlinarith [t3 (ρ • z.1), e0 i z]
        rw [d2]
        nlinarith [(abs_le.mp h2).1]
      have iE : Integrable (fun z => e i z + η) μ := (ie i).add (integrable_const _)
      have h1 : ∫ z, (θ (ρ • z.1) * W z - (e i z + η)) ∂μ ≤ _ := integral_mono (iF.sub iE) i1 low
      rw [ann _ hf kf, integral_sub iF iE, integral_add (ie i) (integrable_const _),
        integral_const, smul_eq_mul] at h1
      have h2 : ∫ z in S, W z ∂μ ≤ ∫ z, θ (ρ • z.1) * W z ∂μ := by
        rw [← integral_indicator cS.measurableSet]
        refine integral_mono (iS.integrable_indicator cS.measurableSet) iF fun z => ?_
        beta_reduce
        by_cases hz : z ∈ S
        · have h3 : ‖z.1‖ ≤ n := by rw [hS] at hz; exact hz
          rw [Set.indicator_of_mem hz, t4, one_mul]
          rw [norm_smul, Real.norm_of_nonneg ρ0.le]
          exact (mul_le_mul_of_nonneg_left h3 ρ0.le).trans ρ1
        · rw [Set.indicator_of_notMem hz]
          exact mul_nonneg (t2 _) (W0 _)
      linarith
    have le0 : ∫ z in S, W z ∂μ ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have m0 : 0 ≤ μ.real Set.univ := measureReal_nonneg
      have h := bd (ε / (μ.real Set.univ + 1)) (by positivity)
      have h1 : ε / (μ.real Set.univ + 1) + ε / (μ.real Set.univ + 1) * μ.real Set.univ = ε := by field_simp; ring
      linarith
    have e3 : ∫ z in S, W z ∂μ = 0 := le_antisymm le0 (integral_nonneg W0)
    have h1 := (integral_eq_zero_iff_of_nonneg W0 iS).mp e3
    filter_upwards [(ae_restrict_iff' cS.measurableSet).mp h1] with z hz h2
    exact hz (by rw [hS]; exact h2)
  filter_upwards [ae_all_iff.mpr key] with z hz
  obtain ⟨n, hn⟩ := exists_nat_ge ‖z.1‖
  exact hz n hn

end RTS.RankFamily
