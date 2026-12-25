import RTS.Collapse.RankTwoThree.SecondOrderCalculus

/-!
# Test functions with a one-sided generator bound (paper: `res:collapse-three`, ranks below four)

`null_of_lyap`: let a finite law `μ` be annihilated by the generator on `C³` functions with compact support. If `W ≥ 0` is
continuous and for every `η > 0` there is a `C³` function `f`, bounded on the phase space, with `𝓛 f ≥ W - η`, then `W = 0`
almost surely under `μ`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RankTest

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried RankJet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The generator on a function that is cut off in the position and far from the sphere of directions. -/
theorem gen_cut (lam c τ : ℝ) (s : E → E) (K : E → E →L[ℝ] E) {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) {η θ : E → ℝ}
    (hη : ContDiff ℝ 3 η) (t4 : ∀ x, ‖x‖ ≤ 1 → θ x = 1) (z : Phase E) :
    gen lam c τ s K (fun z => η z.1 * (f z * θ ((1 / 2 : ℝ) • z.2))) (up z) =
      η z.1 * gen lam c τ s K f (up z) + f (up z) * fderiv ℝ η z.1 (z.2 : E) := by
  have e : (fun z : E × E => η z.1 * (f z * θ ((1 / 2 : ℝ) • z.2))) =ᶠ[𝓝 (z.1, (z.2 : E))] fun z => η z.1 * f z := by
    have hb : (Prod.snd : E × E → E) ⁻¹' Metric.ball (0 : E) 2 ∈ 𝓝 (z.1, (z.2 : E)) :=
      (Metric.isOpen_ball.preimage continuous_snd).mem_nhds (by
        rw [Set.mem_preimage, mem_ball_zero_iff, norm_dir]; norm_num)
    filter_upwards [hb] with v hv
    rw [Set.mem_preimage, mem_ball_zero_iff] at hv
    rw [t4, mul_one]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have h := (((jet_pos (hη.of_le (by norm_num))).mul (Jet.self (hf.of_le (by norm_num)).contDiffAt)).congr e :
    Jet ((z.2 : E), c • proj (z.2 : E) (s z.1) + (c * τ) ^ 2 • ∑ j, quad lam (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j)))
      (fun j => ((0 : E), proj (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j)))) ((c * τ) ^ 2 / 2) (z.1, (z.2 : E)) _ _ _)
  have h1 := h.val
  simp only [zero_mul, sum_const_zero, mul_zero, add_zero] at h1
  exact h1

variable [MeasurableSpace E] [BorelSpace E]

theorem null_of_lyap {lam c τ : ℝ} {s : E → E} {K : E → E →L[ℝ] E} (hs : Continuous s) (hK : Continuous K)
    {μ : Measure (Phase E)} [IsFiniteMeasure μ]
    (ann : ∀ f : E × E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f → ∫ z, gen lam c τ s K f (up z) ∂μ = 0)
    {W : Phase E → ℝ} (cW : Continuous W) (W0 : ∀ z, 0 ≤ W z)
    (hF : ∀ η : ℝ, 0 < η → ∃ f : E × E → ℝ, ContDiff ℝ 3 f ∧ (∃ B, ∀ z : Phase E, |f (up z)| ≤ B) ∧
      ∀ z : Phase E, W z - η ≤ gen lam c τ s K f (up z)) : ∀ᵐ z ∂μ, W z = 0 := by
  obtain ⟨θ, t1, t2, t3, t4, t5, C, C0, t6⟩ := bump (E := E)
  have key : ∀ n : ℕ, ∀ᵐ z ∂μ, ‖z.1‖ ≤ n → W z = 0 := fun n => by
    obtain ⟨S, hS⟩ : ∃ S : Set (Phase E), S = {z | ‖z.1‖ ≤ n} := ⟨_, rfl⟩
    have cS : IsClosed S := by rw [hS]; exact isClosed_le continuous_fst.norm continuous_const
    have kS : IsCompact S := by
      have : S = (Metric.closedBall (0 : E) n) ×ˢ (Set.univ : Set (Dir E)) := by
        ext z; simp [hS]
      rw [this]; exact (isCompact_closedBall _ _).prod isCompact_univ
    have iS : IntegrableOn W S μ := cW.continuousOn.integrableOn_compact kS
    have bd : ∀ η : ℝ, 0 < η → ∫ z in S, W z ∂μ ≤ 2 * η * μ.real Set.univ := fun η hη => by
      obtain ⟨f, f1, ⟨B, f2⟩, f3⟩ := hF η hη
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
      have low : ∀ z : Phase E, θ (ρ • z.1) * W z - 2 * η ≤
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
        have h4 : θ (ρ • z.1) * η ≤ η := by nlinarith [t3 (ρ • z.1)]
        rw [d2]
        nlinarith [(abs_le.mp h2).1]
      have h1 : ∫ z, (θ (ρ • z.1) * W z - 2 * η) ∂μ ≤ _ := integral_mono (iF.sub (integrable_const _)) i1 low
      rw [ann _ hf kf, integral_sub iF (integrable_const _), integral_const, smul_eq_mul] at h1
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
      have h := bd (ε / (2 * (μ.real Set.univ + 1))) (by positivity)
      have h1 : 2 * (ε / (2 * (μ.real Set.univ + 1))) * μ.real Set.univ ≤ ε := by
        have : 2 * (ε / (2 * (μ.real Set.univ + 1))) * μ.real Set.univ =
          ε * (μ.real Set.univ / (μ.real Set.univ + 1)) := by field_simp
        rw [this]
        have h2 : μ.real Set.univ / (μ.real Set.univ + 1) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        nlinarith
      linarith
    have e0 : ∫ z in S, W z ∂μ = 0 := le_antisymm le0 (integral_nonneg W0)
    have h1 := (integral_eq_zero_iff_of_nonneg W0 iS).mp e0
    filter_upwards [(ae_restrict_iff' cS.measurableSet).mp h1] with z hz h2
    exact hz (by rw [hS]; exact h2)
  filter_upwards [ae_all_iff.mpr key] with z hz
  obtain ⟨n, hn⟩ := exists_nat_ge ‖z.1‖
  exact hz n hn

end RTS.RankTest
