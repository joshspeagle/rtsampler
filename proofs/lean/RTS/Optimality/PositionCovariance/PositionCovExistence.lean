import RTS.Optimality.PositionCovariance.PositionCovAlgorithm
import RTS.Optimality.StrongBatchNoise.StrongNoiseExistence

/-!
# Existence of a stationary law when the covariance of the errors depends on the position (paper: `thm:strong-general`)

`whole_drift` is the contraction of the weight for a target on the whole space, without the Poisson equation. `exists_law` applies the
Krylov-Bogoliubov argument `StrnStat.exists_weight` to Algorithm 2 with the friction matrix `γr + γn Σ(x)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.CovaStat

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds MinibatchBias MinibatchTheorem MinibatchInstances
  CutSharp BatchVar GrowData GrowKernel GrowRuns GrowBatch GrowScores GrowWeight StrnBatch StrnAlgo StrnStat CovaStep CovaKit CovaAlgo
  StrnExpand
open StepLyap (Vq Vq_nonneg Vq_cont)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section drift

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {U : E → ℝ} {s : E → E} {S : ℕ → ℝ} {γr c Am : ℝ}
  {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {M : ℕ → ℝ}
  {h₀ R α ζ g₀ : ℝ} {A : E → E →L[ℝ] E}

/-- **The weight contracts** for a target on the whole space and a uniformly positive friction matrix `frc γr c A`. -/
theorem whole_drift (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (B : BatchP ({0} : Set E) n Sh ν Kh M h₀ R)
    (cv : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = A x w) (hA : ∀ x, ‖A x‖ ≤ Am) (g0 : 0 < g₀)
    (lo : ∀ x b, g₀ * ‖b‖ ^ 2 ≤ ⟪b, frc γr c A x b⟫) (g1 : 0 ≤ γr) (c0 : 0 < c) :
    ∃ (W : E → ℝ) (a d : ℝ), 0 < d ∧ (∀ z, 0 ≤ Vq a W z) ∧ Continuous (Vq a W) ∧ (∀ z : E × E, ‖z‖ ^ 2 ≤ d * (1 + Vq a W z)) ∧
      ∃ θ₀, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ e₁, 0 < e₁ ∧ e₁ ≤ 1 ∧ ∃ c₁, 0 < c₁ ∧ ∃ D, 0 ≤ D ∧ ∀ e, 0 < e → e ≤ e₁ →
      ∀ z, ∫⁻ y, ENNReal.ofReal (wt θ (e ^ 2) (Vq a W y)) ∂Sk s n ν (small h₀ Kh) c γr e z ≤
        ENNReal.ofReal ((1 - c₁ * e ^ 2) * wt θ (e ^ 2) (Vq a W z) + D * e ^ 2) := by
  obtain ⟨u, g, W, a, κ, K, L, C, d, T, hd, -, q2, ds⟩ := whole hU gr hs α0 inw hA g0 lo g1
  obtain ⟨R', l, N, Li, hl⟩ := noiseP T B
  exact ⟨W, a, d, hd, Vq_nonneg T.conf, Vq_cont T.conf, q2,
    CovaKick.Sk_drift T.conf N (lt_min B.h0 one_pos) cv hA T.conf.κ0 T.conf.K0 ds Li.l0 hl g1 c0⟩

end drift

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {s : E → E} {ξ : ι → E → E}
  [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))}
  [IsProbabilityMeasure ν] {κ γr γn : ℝ}

/-- **A stationary law exists** for every small step, with the hypotheses of `CovaAlgo.algo` except the Poisson equation. The refresh friction
may be zero. -/
theorem exists_law {w : ι → ℝ} {U : E → ℝ} {S : ℕ → ℝ} {α ζ g₀ : ℝ} (g1 : 0 ≤ γr) (g2 : 0 < γn) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w i • ξ i x = 0)
    (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, fric w ξ γr γn x a⟫) (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    ∃ h₂, 0 < h₂ ∧ ∀ h, 0 < h → h ≤ h₂ → ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧
      Stat {0} (Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h) μ := by
  obtain ⟨M, h₀, R, B, ib⟩ := CovaAlgo.batch (J := J) (κ := κ) κ0 hN w0 w1 hξ m0 hν
  have fe := frc_eq (J := J) (by omega) g2 w ξ γr
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 * (2 * Fintype.card J) * γn) := ⟨_, rfl⟩
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  have c0 : 0 < c := by rw [hc]; positivity
  rw [← hc] at fe
  obtain ⟨Am, hA⟩ := cov_le w hξ (1 / (2 * Fintype.card J) : ℝ)
  obtain ⟨W, a, d, hd, V0, cV, q2, θ, θ0, H⟩ := whole_drift hU gr hs α0 inw B ib hA g0 (by rw [fe]; exact lo) g1 c0
  obtain ⟨e₁, e10, e11, c₁, c10, D, D0, dr⟩ := H θ θ0 le_rfl
  have h00 := B.h0
  obtain ⟨e₂, he₂⟩ : ∃ e, e = min (min (h₀ / c) e₁) (1 / (c₁ + 1)) := ⟨_, rfl⟩
  have e20 : 0 < e₂ := by rw [he₂]; positivity
  refine ⟨e₂ ^ 2, by positivity, fun h h0 h1 => ?_⟩
  have s0 : 0 < √h := sqrt_pos.mpr h0
  have q : √h ^ 2 = h := sq_sqrt h0.le
  have s1 : √h ≤ e₂ := by rw [← sqrt_sq e20.le]; exact sqrt_le_sqrt h1
  have s2 : √h ≤ h₀ / c := s1.trans (by rw [he₂]; exact (min_le_left _ _).trans (min_le_left _ _))
  have s3 : √h ≤ e₁ := s1.trans (by rw [he₂]; exact (min_le_left _ _).trans (min_le_right _ _))
  have s4 : c₁ * h ≤ 1 := by
    have a1 : √h ≤ 1 / (c₁ + 1) := s1.trans (by rw [he₂]; exact min_le_right _ _)
    have a2 := (le_div_iff₀ (by positivity)).mp a1
    have a3 := s3.trans e11
    calc c₁ * h = c₁ * √h * √h := by rw [mul_assoc, ← sq, q]
      _ ≤ 1 * 1 := by gcongr; nlinarith
      _ = 1 := one_mul 1
  have cl : ∀ i, Continuous (loud J γn ξ h i) := fun i => (hξ i).1.continuous.const_smul _
  have ms := msr_cont (J := J) hs.smooth.continuous cl κ h
  have mm := move_meas (γ := γr) (ξ := fun _ => loud J γn ξ h) hN ms
  -- the kernel of the algorithm
  have ek : Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h = StrnExpand.Sk s (nB ξ) ν (small h₀ (KB κ fun _ => ξ)) c γr √h := by
    rw [loud_eq g2, ← hc, Pk_big h0]
    unfold StrnExpand.Sk; rw [small_eq (by positivity) (by have := (le_div_iff₀ c0).mp s2; linarith)]
  have kt : ∀ (z : E × E) {F : E × E → ℝ≥0∞}, Measurable F →
      ∫⁻ y, F y ∂Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h z =
        ∫⁻ x, F (move h γr κ (fun i y => s y + loud J γn ξ h i y) z x) ∂ν.prod (stdGaussian E) := fun z F mF => by
    rw [← GrowMain.trans_eq (ν := ν) (γ := γr) (ξ := fun _ => loud J γn ξ h) hN ms]
    exact lintegral_map mF (mm.comp (measurable_const.prodMk measurable_id))
  have mW : Measurable fun z => wt θ h (Vq a W z) := (wt_meas θ h).comp cV.measurable
  -- the sets on which the weight is small are bounded
  have cpt : ∀ n : ℕ, ∃ K : Set (E × E), IsCompact K ∧ ∀ z, wt θ h (Vq a W z) < n → z ∈ K := fun n => by
    refine ⟨Metric.closedBall 0 (√(d * (1 + (n : ℝ) ^ (h / θ) / h))), isCompact_closedBall _ _, fun z hz => ?_⟩
    rw [mem_closedBall_zero_iff]
    refine le_sqrt_of_sq_le ((q2 z).trans ?_)
    have v := V0 z
    have b1 : 1 + h * Vq a W z ≤ (n : ℝ) ^ (h / θ) := by
      have : (1 + h * Vq a W z) = (wt θ h (Vq a W z)) ^ (h / θ) := by
        unfold wt; rw [← rpow_mul (by positivity), div_mul_div_cancel₀ h0.ne', div_self θ0.ne', rpow_one]
      rw [this]; exact rpow_le_rpow (wt_pos h0 v).le hz.le (by positivity)
    have b2 : Vq a W z ≤ (n : ℝ) ^ (h / θ) / h := by rw [le_div_iff₀ h0]; nlinarith
    gcongr
  have dr' : ∀ z, ∫⁻ x, ENNReal.ofReal (wt θ h (Vq a W (move h γr κ (fun i y => s y + loud J γn ξ h i y) z x)))
      ∂ν.prod (stdGaussian E) ≤ ENNReal.ofReal ((1 - c₁ * h) * wt θ h (Vq a W z) + D * h) := fun z => by
    have := dr √h s0 s3 z
    rw [← ek, q, kt z mW.ennreal_ofReal] at this
    exact this
  obtain ⟨μ, hμ, sμ⟩ := exists_weight (N := ν.prod (stdGaussian E)) mm
    (fun x => move_cont hN hs.smooth.continuous cl h γr κ x) mW (fun z => (wt_pos h0 (V0 z)).le) cpt
    (ρ := 1 - c₁ * h) (D := D * h) (by linarith) (by nlinarith) (by positivity) dr' 0
  refine ⟨μ, hμ, fun f mf _ => ?_⟩
  rw [sμ.lint mm mf]
  exact lintegral_congr fun z => kt z mf

end RTS.CovaStat
