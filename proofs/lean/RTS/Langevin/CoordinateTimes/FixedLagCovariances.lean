import RTS.Langevin.CoordinateTimes.MeanPositionDecay
import RTS.Concentration.Coordinates.CoordinatesNoFullRefresh
import RTS.Concentration.FixedStep.ConcentrationStatement

/-!
# Covariances of the position at a fixed lag (paper: `thm:chain-times`)

`Setup h σ T R` collects the facts about one step size that the proofs use: the fixed point `(R, 0)` of the limit map, the
uniform convergence of its orbits, and the existence, the exponential moments and the concentration of the stationary laws.
`setup` proves them for small steps. `near_lin` is a version in the mean of the comparison with the limit linear chain, for a
direction `w` of any length. With `w = X_0` it gives `lag`: `(X_0·X_k, X_0·u_k)` converges in the mean to `M^k (R, 0)` as `D →
∞`, uniformly over the stationary laws.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.IatLag

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift Existence CoordNoise CoordPath CoordExist AdaptedDistance
  LimitLinear LimitMap CoordStable CoordStep CoordMoment CoordNoisy IatPath IatNear IatSpan IatDecay

/-- What is known about the chains with one set of parameters `h, σ, T`. The stationary laws are those of all chains with large
`D`. -/
structure Setup (h σ T R : ℝ) : Prop where
  h0 : 0 < h
  hσ : 0 < σ
  hT : 0 ≤ T
  hR : 0 < R
  fix : Fl h σ T (R, 0) = (R, 0)
  half : Half h σ T R
  ex : ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d →
      ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stationary h σ d κ ν μ ∧ Inv μ
  exp : ∀ t : ℝ, 0 < t → ∃ B D₀ : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν →
      D₀ ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
        ∫⁻ s, ENNReal.ofReal (exp (t * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal B
  conc : ∀ p : ℕ, p ≠ 0 → ∃ Cp, 0 ≤ Cp ∧ ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
      Stationary h σ d κ ν μ → ∫⁻ s, ENNReal.ofReal (dist (obs s) (R, 0) ^ p) ∂μ ≤
        ENNReal.ofReal (Cp * (1 / d + |ν ^ 2 * d ^ 2 - T|) ^ p)

/-- **For small steps all of this holds**, and `R` is close to one. -/
theorem setup {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∃ C, 0 ≤ C ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 →
    ∃ R, Setup h σ T R ∧ |R - 1| ≤ C * h := by
  obtain ⟨h1, h10, H1⟩ := orbit_unique hγ hr
  obtain ⟨h2, h20, C2, C20, H2⟩ := AdaptedDistance.halving hγ hr
  obtain ⟨h3, h30, C3, C30, H3⟩ := ConcentrationTheorem.concentration hγ hr
  refine ⟨min h1 (min h2 h3), lt_min h10 (lt_min h20 h30), C2, C20, fun h σ T S hh => ?_⟩
  have l1 := hh.trans (min_le_left _ _)
  have l2 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l3 := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨R, R0, R1, F, HF⟩ := H2 h σ T S.h0 l2 S.hσ S.noise S.hT S.refresh
  obtain ⟨R', R'0, -, F', ex, ep, co, -⟩ := H3 h σ T S.h0 l3 S.hσ S.noise S.hT S.refresh
  obtain rfl : R' = R := H1 h σ T S l1 R' R R'0.le R0.le F' F
  exact ⟨R', ⟨S.h0, S.hσ, S.hT, R0, F, HF, ex, ep, co⟩, R1⟩

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem co_norm' {d : ℝ} (hd : 0 ≤ d) (w : E) (s : E × Dir E) : ‖co d w s‖ ≤ d * (‖w‖ * (1 + ‖s.1‖)) := by
  have n1 := norm_nonneg w
  have n2 := norm_nonneg s.1
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  fin_cases i
  · change ‖d * ⟪w, s.1⟫‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg hd]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm w s.1).trans ?_) hd
    nlinarith
  · change ‖d * ⟪w, (s.2 : E)⟫‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg hd]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm w (s.2 : E)).trans ?_) hd
    rw [norm_dir]
    nlinarith

theorem inp_smul [FiniteDimensional ℝ E] (a : ℝ) (w : E) (ω : E × E) :
    inp (1 : E →L[ℝ] E) (a • w) ω = a • inp (1 : E →L[ℝ] E) w ω := by
  funext i
  fin_cases i
  · change ⟪a • w, (1 : E →L[ℝ] E) ω.1⟫ = a * ⟪w, (1 : E →L[ℝ] E) ω.1⟫
    rw [real_inner_smul_left]
  · change ⟪a • w, ω.2⟫ = a * ⟪w, ω.2⟫
    rw [real_inner_smul_left]

end one

/-- The mean size of the noise in a direction `w`. -/
theorem inp_mean : ∃ c : ℝ, 0 ≤ c ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (w : E),
    ∫⁻ ω, ENNReal.ofReal ‖inp (1 : E →L[ℝ] E) w ω‖ ∂NL E ≤ ENNReal.ofReal (c * ‖w‖) := by
  obtain ⟨C3, hC3⟩ : ∃ C3, C3 = 24 * (2 * exp (4 * 1) + 2 * exp (4 * 1)) := ⟨_, rfl⟩
  have C30 : 0 ≤ C3 := by rw [hC3]; positivity
  refine ⟨1 + C3, by positivity, fun E _ _ _ _ _ w => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · have e : ∀ ω, inp (1 : E →L[ℝ] E) (0 : E) ω = 0 := fun ω => by
      have := inp_smul (0 : ℝ) (0 : E) ω
      rwa [zero_smul, zero_smul] at this
    simp [e]
  have n0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  obtain ⟨w1, h1⟩ : ∃ w1, w1 = ‖w‖⁻¹ • w := ⟨_, rfl⟩
  have u1 : ‖w1‖ = 1 := by rw [h1, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  have e1 : w = ‖w‖ • w1 := by rw [h1, smul_smul, mul_inv_cancel₀ n0, one_smul]
  have i1 := inp_moment (e := w1) (nrm_one (E := E)) u1
  rw [← hC3] at i1
  have pt : ∀ ω, ENNReal.ofReal ‖inp (1 : E →L[ℝ] E) w ω‖ ≤
      ENNReal.ofReal ‖w‖ * (1 + ENNReal.ofReal (‖inp (1 : E →L[ℝ] E) w1 ω‖ ^ 4)) := fun ω => by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e2 : inp (1 : E →L[ℝ] E) w ω = ‖w‖ • inp (1 : E →L[ℝ] E) w1 ω := by rw [← inp_smul, ← e1]
    rw [e2, norm_smul, norm_norm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [sq_nonneg (‖inp (1 : E →L[ℝ] E) w1 ω‖ ^ 2 - 1), sq_nonneg (‖inp (1 : E →L[ℝ] E) w1 ω‖ - 1),
      sq_nonneg ‖inp (1 : E →L[ℝ] E) w1 ω‖]
  have mw : Measurable fun ω : E × E => ENNReal.ofReal (‖inp (1 : E →L[ℝ] E) w1 ω‖ ^ 4) :=
    (measurable_inp.norm.pow_const 4).ennreal_ofReal
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_const_mul _ (mw.const_add 1), lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine (mul_le_mul_right (add_le_add_right i1 _) _).trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one C30, ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]

variable {h σ T R : ℝ}

set_option maxHeartbeats 1000000 in
/-- **One step in the direction `w`**, compared in the mean with the limit linear chain. -/
theorem near_lin (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ K η D₀ : ℝ, 0 ≤ K ∧ 0 < η ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ η →
    ∀ (w : E) (s : E × Dir E),
      ∫⁻ ω, ENNReal.ofReal (‖co d w (Φ h σ d κ ν (s, ω)) - M h σ T R *ᵥ co d w s‖ / d) ∂NL E ≤
        ENNReal.ofReal (‖w‖ * (1 + ‖s.1‖)) * (ENNReal.ofReal (ε + K / d) +
          ENNReal.ofReal K * {s : E × Dir E | η ≤ dist (obs s) (R, 0)}.indicator 1 s) := by
  obtain ⟨n, hn⟩ : ∃ n, n = CoordStable.rate (N h σ T R 1) 1 := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by rw [hn]; exact CoordStable.rate_nonneg _ _
  obtain ⟨mm, hmm⟩ : ∃ mm, mm = CoordStable.rate (M h σ T R) 1 := ⟨_, rfl⟩
  have mm0 : 0 ≤ mm := by rw [hmm]; exact CoordStable.rate_nonneg _ _
  obtain ⟨η, η0, D1, Hn⟩ := near h0 hσ hT hR hε
  obtain ⟨C2, C20, Hb⟩ := bad_le (h := h) (σ := σ) (T := T) η0 1 1
  obtain ⟨c, cc0, Hc⟩ := inp_mean
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = 1 + h + mm := ⟨_, rfl⟩
  have K20 : 0 ≤ K2 := by rw [hK2]; positivity
  refine ⟨(n + ε) * c + K2 * (1 + C2), η, max D1 (4 * 1), by positivity, η0, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hν w s
  have hd1 := (le_max_left _ _).trans hd
  have hd2 := (le_max_right _ _).trans hd
  have d0 : 0 < d := by linarith [P.d4]
  have x0 := norm_nonneg s.1
  have w0 := norm_nonneg w
  obtain ⟨y, hy⟩ : ∃ y, y = ‖w‖ * (1 + ‖s.1‖) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have yw : ‖w‖ ≤ y := by rw [hy]; nlinarith
  let bad : Set (E × E) := {ω | ¬ Good h σ d κ R η (1 : E →L[ℝ] E) (s, ω)}
  have pt : ∀ ω : E × E, ENNReal.ofReal (‖co d w (Φ h σ d κ ν (s, ω)) - M h σ T R *ᵥ co d w s‖ / d) ≤
      ENNReal.ofReal (ε * y) + (ENNReal.ofReal ((n + ε) / d) * ENNReal.ofReal ‖inp (1 : E →L[ℝ] E) w ω‖ +
        bad.indicator (fun _ => ENNReal.ofReal (K2 * y)) ω) := fun ω => by
    have i0 := norm_nonneg (inp (1 : E →L[ℝ] E) w ω)
    have cs := co_norm' d0.le w s
    rw [← hy] at cs
    by_cases G : ω ∈ bad
    · refine le_add_left (le_add_left ?_)
      rw [Set.indicator_of_mem G]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ d0]
      have a := co_norm' d0.le w (Φ h σ d κ ν (s, ω))
      have b : ‖(Φ h σ d κ ν (s, ω)).1‖ ≤ ‖s.1‖ + h := (step_radius h0 s ω).1
      have e : ‖w‖ * (1 + ‖(Φ h σ d κ ν (s, ω)).1‖) ≤ (1 + h) * y := by
        calc _ ≤ ‖w‖ * ((1 + h) * (1 + ‖s.1‖)) := by
              refine mul_le_mul_of_nonneg_left ?_ w0
              nlinarith
          _ = _ := by rw [hy]; ring
      have k := mulVec_le' (M h σ T R) (co d w s)
      rw [← hmm] at k
      calc _ ≤ ‖co d w (Φ h σ d κ ν (s, ω))‖ + ‖M h σ T R *ᵥ co d w s‖ := norm_sub_le _ _
        _ ≤ d * ((1 + h) * y) + mm * (d * y) :=
          add_le_add (a.trans (mul_le_mul_of_nonneg_left e d0.le)) (k.trans (mul_le_mul_of_nonneg_left cs mm0))
        _ = _ := by rw [hK2]; ring
    · rw [Set.indicator_of_notMem G, add_zero, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have g : ‖co d w (Φ h σ d κ ν (s, ω)) - lin h σ (c0 h σ T R) (co d w s) (inp (1 : E →L[ℝ] E) w ω)‖ ≤
          ε * (‖co d w s‖ + ‖inp (1 : E →L[ℝ] E) w ω‖) := Hn E d κ ν 1 P hd1 hν (s, ω) (not_not.mp G) w
      rw [lin_eq] at g
      have k := mulVec_le' (N h σ T R 1) (inp (1 : E →L[ℝ] E) w ω)
      rw [← hn] at k
      have t : ‖co d w (Φ h σ d κ ν (s, ω)) - M h σ T R *ᵥ co d w s‖ ≤
          ε * (d * y) + (n + ε) * ‖inp (1 : E →L[ℝ] E) w ω‖ := by
        have e1 : co d w (Φ h σ d κ ν (s, ω)) - M h σ T R *ᵥ co d w s = (co d w (Φ h σ d κ ν (s, ω)) -
          (M h σ T R *ᵥ co d w s + N h σ T R 1 *ᵥ inp (1 : E →L[ℝ] E) w ω)) + N h σ T R 1 *ᵥ inp (1 : E →L[ℝ] E) w ω := by abel
        rw [e1]
        refine (norm_add_le _ _).trans ((add_le_add g k).trans ?_)
        have := mul_le_mul_of_nonneg_left cs hε.le
        linarith
      rw [div_le_iff₀ d0]
      refine t.trans (le_of_eq ?_)
      field_simp
  have mw : Measurable fun ω : E × E => ENNReal.ofReal ‖inp (1 : E →L[ℝ] E) w ω‖ := measurable_inp.norm.ennreal_ofReal
  have pb : NL E bad ≤ {s : E × Dir E | η ≤ dist (obs s) (R, 0)}.indicator 1 s + ENNReal.ofReal (C2 * (1 / d) ^ 1) := by
    have b := Hb E d κ ν 1 P nrm_one hd2 R (dirac s) inferInstance
    have mo : MeasurableSet {s : E × Dir E | η ≤ dist (obs s) (R, 0)} :=
      measurableSet_le measurable_const (measurable_obs.dist measurable_const)
    rw [Measure.dirac_apply' _ mo, Measure.dirac_prod] at b
    refine le_trans ?_ b
    exact Measure.le_map_apply (μ := NL E) (f := Prod.mk s) measurable_prodMk_left.aemeasurable
      {q | ¬ Good h σ d κ R η (1 : E →L[ℝ] E) q}
  obtain ⟨I, hI⟩ : ∃ I, I = {s : E × Dir E | η ≤ dist (obs s) (R, 0)}.indicator (1 : E × Dir E → ℝ≥0∞) s := ⟨_, rfl⟩
  rw [← hI] at pb ⊢
  have m1 : Measurable fun ω : E × E => ENNReal.ofReal ((n + ε) / d) * ENNReal.ofReal ‖inp (1 : E →L[ℝ] E) w ω‖ := mw.const_mul _
  rw [← hy]
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (ε * y) + (ENNReal.ofReal ((n + ε) / d) * ENNReal.ofReal ‖inp (1 : E →L[ℝ] E) w ω‖ +
        bad.indicator (fun _ => ENNReal.ofReal (K2 * y)) ω)) ∂NL E := lintegral_mono pt
    _ ≤ ENNReal.ofReal (ε * y) + (ENNReal.ofReal ((n + ε) / d) * ENNReal.ofReal (c * ‖w‖) +
        ENNReal.ofReal (K2 * y) * (I + ENNReal.ofReal (C2 * (1 / d) ^ 1))) := by
      rw [lintegral_add_left measurable_const, lintegral_add_left m1, lintegral_const_mul _ mw, lintegral_const, measure_univ,
        mul_one]
      refine add_le_add_right (add_le_add (mul_le_mul_right (Hc E w) _) ?_) _
      exact (lintegral_indicator_const_le _ _).trans (mul_le_mul_right pb _)
    _ ≤ _ := by
      have p1 : ENNReal.ofReal (ε * y) = ENNReal.ofReal y * ENNReal.ofReal ε := by rw [mul_comm, ENNReal.ofReal_mul y0]
      have p2 : ENNReal.ofReal ((n + ε) / d) * ENNReal.ofReal (c * ‖w‖) ≤
          ENNReal.ofReal y * ENNReal.ofReal ((n + ε) * c / d) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul y0]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (n + ε) / d * (c * ‖w‖) ≤ (n + ε) / d * (c * y) := by gcongr
          _ = _ := by ring
      have p3 : ENNReal.ofReal (K2 * y) = ENNReal.ofReal y * ENNReal.ofReal K2 := by rw [mul_comm, ENNReal.ofReal_mul y0]
      have p4 : ENNReal.ofReal K2 * ENNReal.ofReal (C2 * (1 / d) ^ 1) = ENNReal.ofReal (K2 * C2 / d) := by
        rw [← ENNReal.ofReal_mul K20]; congr 1; ring
      have p5 : ENNReal.ofReal (ε + ((n + ε) * c + K2 * (1 + C2)) / d) = ENNReal.ofReal ε + ENNReal.ofReal ((n + ε) * c / d) +
          ENNReal.ofReal (K2 * C2 / d) + ENNReal.ofReal (K2 / d) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      have p6 : ENNReal.ofReal K2 ≤ ENNReal.ofReal ((n + ε) * c + K2 * (1 + C2)) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg K20 C20, mul_nonneg (add_nonneg n0 hε.le) cc0])
      rw [p1, p3, mul_assoc, mul_add (ENNReal.ofReal K2), p4, p5]
      calc _ ≤ ENNReal.ofReal y * ENNReal.ofReal ε + (ENNReal.ofReal y * ENNReal.ofReal ((n + ε) * c / d) + ENNReal.ofReal y *
              (ENNReal.ofReal ((n + ε) * c + K2 * (1 + C2)) * I + ENNReal.ofReal (K2 * C2 / d))) := by gcongr
        _ = ENNReal.ofReal y * (ENNReal.ofReal ε + ENNReal.ofReal ((n + ε) * c / d) + ENNReal.ofReal (K2 * C2 / d) +
              ENNReal.ofReal ((n + ε) * c + K2 * (1 + C2)) * I) := by ring
        _ ≤ _ := mul_le_mul_right (add_le_add_left le_self_add _) _

/-- The state at time `m` and the noise of the next step are independent, from a fixed state. -/
theorem lint_noise {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {F : S × Ω → S} {N : Measure Ω} [IsProbabilityMeasure N]
    (hF : Measurable F) (s : S) (m : ℕ) {G : S × Ω → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ ω, G (run F s ω m, ω m) ∂seqL N = ∫⁻ ω, ∫⁻ w, G (run F s ω m, w) ∂N ∂seqL N := by
  have p := prob_iter (N := N) (μ := dirac s) hF m
  have h := run_law (N := N) (μ := dirac s) hF m
  have m0 : Measurable fun q : S × (ℕ → Ω) => (run F q.1 q.2 m, q.2 m) :=
    (measurable_run hF m).prodMk ((measurable_pi_apply m).comp measurable_snd)
  rw [Measure.dirac_prod, Measure.map_map m0 measurable_prodMk_left] at h
  have e1 := lintegral_map (μ := seqL N) mG (m0.comp (measurable_prodMk_left (x := s)))
  rw [h, lintegral_prod _ mG.aemeasurable, ← map_state hF s m,
    lintegral_map mG.lintegral_prod_right' (measurable_from hF s m)] at e1
  exact e1.symm

set_option maxHeartbeats 2000000 in
/-- **Covariances at a fixed lag.** Under every stationary law `(X_0·X_k, X_0·u_k)` is close in the mean to `M^k (R, 0)` when `D`
is large. -/
theorem lag (H : Setup h σ T R) (k : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ D₀ δ : ℝ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν →
    D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
      ∫⁻ p, ENNReal.ofReal ‖d⁻¹ • co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 k) - (M h σ T R ^ k) *ᵥ ![R, 0]‖ ∂μ.prod (seqL (NL E)) ≤
        ENNReal.ofReal ε := by
  obtain ⟨C1, C10, D1, H1⟩ := H.conc 1 one_ne_zero
  induction k with
  | zero =>
    intro ε hε
    obtain ⟨D2, δ, D20, δ0, S2⟩ := small C10 hε
    refine ⟨max D1 D2, δ, δ0, fun E _ _ _ _ _ d κ ν P hd hν μ pμ hμ => ?_⟩
    have d0 : 0 < d := by linarith [P.d4]
    have c := H1 E d κ ν P ((le_max_left _ _).trans hd) μ pμ hμ
    simp only [pow_one] at c
    have e : ∀ p : (E × Dir E) × (ℕ → E × E), ‖d⁻¹ • co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 0) - (M h σ T R ^ 0) *ᵥ ![R, 0]‖ =
        dist (obs p.1) (R, 0) := fun p => by
      have v : d⁻¹ • co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 0) - (M h σ T R ^ 0) *ᵥ ![R, 0] =
          ![(obs p.1).1 - R, (obs p.1).2 - 0] := by
        rw [pow_zero, one_mulVec]
        funext i
        fin_cases i
        · change d⁻¹ * (d * ⟪p.1.1, p.1.1⟫) - R = ‖p.1.1‖ ^ 2 - R
          rw [real_inner_self_eq_norm_sq, inv_mul_cancel_left₀ d0.ne']
        · change d⁻¹ * (d * ⟪p.1.1, (p.1.2 : E)⟫) - 0 = ⟪p.1.1, (p.1.2 : E)⟫ - 0
          rw [inv_mul_cancel_left₀ d0.ne']
      rw [v, two_norm, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [e]
    have mf : Measurable fun s : E × Dir E => ENNReal.ofReal (dist (obs s) (R, 0)) :=
      (measurable_obs.dist measurable_const).ennreal_ofReal
    have t := lintegral_map (μ := μ.prod (seqL (NL E))) mf measurable_fst
    rw [Measure.map_fst_prod, measure_univ, one_smul] at t
    rw [← t]
    exact c.trans (ENNReal.ofReal_le_ofReal (S2 d _ ((le_max_right _ _).trans hd) hν))
  | succ k ih =>
    intro ε hε
    obtain ⟨mm, hmm⟩ : ∃ mm, mm = CoordStable.rate (M h σ T R) 1 := ⟨_, rfl⟩
    have mm0 : 0 ≤ mm := by rw [hmm]; exact CoordStable.rate_nonneg _ _
    obtain ⟨B₀, D2, H2⟩ := H.exp 1 one_pos
    obtain ⟨B, hB⟩ : ∃ B, B = |B₀| + 1 := ⟨_, rfl⟩
    have B0 : 0 < B := by rw [hB]; positivity
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 + k * h) ^ 4 * (24 * exp 1) := ⟨_, rfl⟩
    have h0 := H.h0
    have cc : 0 < c := by rw [hc]; positivity
    obtain ⟨K, η, D3, K0, η0, H3⟩ := near_lin H.h0 H.hσ H.hT H.hR (show 0 < ε / (8 * (c * B)) by positivity)
    obtain ⟨t, ht⟩ : ∃ t, t = ε / (8 * ((K + 1) * (c * B))) := ⟨_, rfl⟩
    have t0 : 0 < t := by rw [ht]; positivity
    obtain ⟨D4, δ4, D40, δ40, S4⟩ := small (B := K * (c * B) + K / (4 * t) * (1 / η * C1)) (c := ε / 4)
      (by positivity) (by positivity)
    obtain ⟨D5, δ5, δ50, H5⟩ := ih (ε / (2 * (mm + 1))) (by positivity)
    refine ⟨max D1 (max D2 (max D3 (max D4 D5))), min η (min δ4 δ5), lt_min η0 (lt_min δ40 δ50),
      fun E _ _ _ _ _ d κ ν P hd hν μ pμ hμ => ?_⟩
    simp only [max_le_iff] at hd
    simp only [le_min_iff] at hν
    obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := hd
    obtain ⟨hν3, hν4, hν5⟩ := hν
    have d0 : 0 < d := by linarith [P.d4]
    have IH := H5 E d κ ν P hd5 hν5 μ pμ hμ
    have ex := H2 E d κ ν P hd2 μ pμ hμ
    have co1 := H1 E d κ ν P hd1 μ pμ hμ
    have s4 := S4 d _ hd4 hν4
    obtain ⟨x, hx⟩ : ∃ x, x = 1 / d + |ν ^ 2 * d ^ 2 - T| := ⟨_, rfl⟩
    have x0 : 0 ≤ x := by rw [hx]; positivity
    have x1 : 1 / d ≤ x := by rw [hx]; linarith [abs_nonneg (ν ^ 2 * d ^ 2 - T)]
    rw [← hx] at s4 co1
    simp only [pow_one, one_mul] at co1 ex
    have mr : ∀ j, Measurable fun p : (E × Dir E) × (ℕ → E × E) => run (Φ h σ d κ ν) p.1 p.2 j := measurable_run measurable_Φ
    let bad : Set (E × Dir E) := {s | η ≤ dist (obs s) (R, 0)}
    have mb : MeasurableSet bad := measurableSet_le measurable_const (measurable_obs.dist measurable_const)
    -- the two parts of the error
    let G : (E × Dir E) × (ℕ → E × E) → ℝ≥0∞ := fun p => ENNReal.ofReal (‖co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 (k + 1)) -
      M h σ T R *ᵥ co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 k)‖ / d)
    have mco : ∀ j, Measurable fun p : (E × Dir E) × (ℕ → E × E) => co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 j) := fun j => by
      have a : Continuous fun q : E × (E × Dir E) => co d q.1 q.2 := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · change Continuous fun q : E × (E × Dir E) => d * ⟪q.1, q.2.1⟫
          fun_prop
        · change Continuous fun q : E × (E × Dir E) => d * ⟪q.1, (q.2.2 : E)⟫
          fun_prop
      exact a.measurable.comp ((measurable_fst.comp measurable_fst).prodMk (mr j))
    have cM : Continuous fun z : Fin 2 → ℝ => M h σ T R *ᵥ z := Continuous.matrix_mulVec continuous_const continuous_id
    have mG : Measurable G := (((mco (k + 1)).sub (cM.measurable.comp (mco k))).norm.div_const d).ennreal_ofReal
    have pt : ∀ p : (E × Dir E) × (ℕ → E × E),
        ENNReal.ofReal ‖d⁻¹ • co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 (k + 1)) - (M h σ T R ^ (k + 1)) *ᵥ ![R, 0]‖ ≤
        G p + ENNReal.ofReal mm *
          ENNReal.ofReal ‖d⁻¹ • co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 k) - (M h σ T R ^ k) *ᵥ ![R, 0]‖ := fun p => by
      rw [← ENNReal.ofReal_mul mm0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨a, ha⟩ : ∃ a, a = co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 (k + 1)) := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 k) := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, v = (M h σ T R ^ k) *ᵥ ![R, 0] := ⟨_, rfl⟩
      have e : d⁻¹ • a - (M h σ T R ^ (k + 1)) *ᵥ ![R, 0] = d⁻¹ • (a - M h σ T R *ᵥ b) + M h σ T R *ᵥ (d⁻¹ • b - v) := by
        rw [hv, pow_succ', ← mulVec_mulVec, mulVec_sub, mulVec_smul, smul_sub]; abel
      rw [← ha, ← hb, ← hv, e]
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (by rw [hmm]; exact mulVec_le' _ _))
      rw [norm_smul, norm_inv, Real.norm_of_nonneg d0.le, inv_mul_eq_div]
    -- the first part
    have first : ∫⁻ p, G p ∂μ.prod (seqL (NL E)) ≤ ENNReal.ofReal (ε / 2) := by
      let bd : (E × Dir E) × (ℕ → E × E) → ℝ≥0∞ := fun p =>
        ENNReal.ofReal ((ε / (8 * (c * B)) + K / d + K * t) * c) * ENNReal.ofReal (exp ‖p.1.1‖) +
          ENNReal.ofReal (K / (4 * t)) * bad.indicator 1 (run (Φ h σ d κ ν) p.1 p.2 k)
      have mex : Measurable fun s : E × Dir E => ENNReal.ofReal (exp ‖s.1‖) :=
        (measurable_exp.comp (measurable_norm.comp measurable_fst)).ennreal_ofReal
      have m2 : Measurable fun p : (E × Dir E) × (ℕ → E × E) => ENNReal.ofReal (exp ‖p.1.1‖) := mex.comp measurable_fst
      have m3 : Measurable fun p : (E × Dir E) × (ℕ → E × E) =>
          bad.indicator (1 : E × Dir E → ℝ≥0∞) (run (Φ h σ d κ ν) p.1 p.2 k) := (measurable_one.indicator mb).comp (mr k)
      have mbd : Measurable bd := (m2.const_mul _).add (m3.const_mul _)
      have inner : ∀ s : E × Dir E, ∫⁻ ω, G (s, ω) ∂seqL (NL E) ≤ ∫⁻ ω, bd (s, ω) ∂seqL (NL E) := fun s => by
        let G' : (E × Dir E) × (E × E) → ℝ≥0∞ := fun q =>
          ENNReal.ofReal (‖co d s.1 (Φ h σ d κ ν q) - M h σ T R *ᵥ co d s.1 q.1‖ / d)
        have mG' : Measurable G' := ((((measurable_co (d := d) (e := s.1)).comp measurable_Φ).sub
          (cM.measurable.comp ((measurable_co (d := d) (e := s.1)).comp measurable_fst))).norm.div_const d).ennreal_ofReal
        have e := lint_noise (F := Φ h σ d κ ν) (N := NL E) measurable_Φ s k mG'
        have e2 : ∀ ω, G (s, ω) = G' (run (Φ h σ d κ ν) s ω k, ω k) := fun ω => rfl
        simp only [e2]
        rw [e]
        refine lintegral_mono fun ω => ?_
        obtain ⟨s', hs'⟩ : ∃ s', s' = run (Φ h σ d κ ν) s ω k := ⟨_, rfl⟩
        have r1 : ‖s'.1‖ ≤ ‖s.1‖ + k * h := by rw [hs']; exact run_radius h0 s ω k
        have NLs := H3 E d κ ν P hd3 hν3 s.1 s'
        change ∫⁻ w, G' (run (Φ h σ d κ ν) s ω k, w) ∂NL E ≤ ENNReal.ofReal ((ε / (8 * (c * B)) + K / d + K * t) * c) *
          ENNReal.ofReal (exp ‖s.1‖) + ENNReal.ofReal (K / (4 * t)) * bad.indicator 1 (run (Φ h σ d κ ν) s ω k)
        rw [← hs']
        refine NLs.trans ?_
        obtain ⟨a, ha⟩ : ∃ a, a = ε / (8 * (c * B)) + K / d := ⟨_, rfl⟩
        have a0 : 0 ≤ a := by rw [ha]; positivity
        rw [← ha]
        have n0 := norm_nonneg s.1
        have n1 := norm_nonneg s'.1
        have kh : 0 ≤ (k : ℝ) * h := by positivity
        obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + ‖s.1‖ + k * h) ^ 2 := ⟨_, rfl⟩
        have Y1 : 1 ≤ Y := by rw [hY]; nlinarith
        have yY : ‖s.1‖ * (1 + ‖s'.1‖) ≤ Y := by
          rw [hY, sq]
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        have Y2 : Y ^ 2 ≤ c * exp ‖s.1‖ := by
          have f := four_le_exp n0
          have q : 1 + ‖s.1‖ + k * h ≤ (1 + k * h) * (1 + ‖s.1‖) := by nlinarith
          calc Y ^ 2 = (1 + ‖s.1‖ + k * h) ^ 4 := by rw [hY]; ring
            _ ≤ ((1 + k * h) * (1 + ‖s.1‖)) ^ 4 := pow_le_pow_left₀ (by positivity) q 4
            _ = (1 + k * h) ^ 4 * (1 + ‖s.1‖) ^ 4 := by ring
            _ ≤ (1 + k * h) ^ 4 * (24 * exp 1 * exp ‖s.1‖) := mul_le_mul_of_nonneg_left f (by positivity)
            _ = _ := by rw [hc]; ring
        have Y3 : Y ≤ Y ^ 2 := by nlinarith
        have Y4 : Y ≤ t * Y ^ 2 + 1 / (4 * t) := by
          have q : 0 ≤ (2 * t * Y - 1) ^ 2 / (4 * t) := by positivity
          have : (2 * t * Y - 1) ^ 2 / (4 * t) = t * Y ^ 2 - Y + 1 / (4 * t) := by field_simp; ring
          linarith
        by_cases B' : s' ∈ bad
        · rw [Set.indicator_of_mem B', Pi.one_apply, mul_one, mul_one, ← ENNReal.ofReal_add a0 K0,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖s.1‖ * (1 + ‖s'.1‖) * (a + K) ≤ Y * (a + K) := mul_le_mul_of_nonneg_right yY (by positivity)
            _ = a * Y + K * Y := by ring
            _ ≤ a * Y ^ 2 + K * (t * Y ^ 2 + 1 / (4 * t)) :=
              add_le_add (mul_le_mul_of_nonneg_left Y3 a0) (mul_le_mul_of_nonneg_left Y4 K0)
            _ = (a + K * t) * Y ^ 2 + K / (4 * t) := by ring
            _ ≤ (a + K * t) * (c * exp ‖s.1‖) + K / (4 * t) := by gcongr
            _ = _ := by ring
        · rw [Set.indicator_of_notMem B', mul_zero, mul_zero, add_zero, add_zero, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have Kt : 0 ≤ K * t := by positivity
          calc ‖s.1‖ * (1 + ‖s'.1‖) * a ≤ Y * a := mul_le_mul_of_nonneg_right yY a0
            _ ≤ Y ^ 2 * (a + K * t) := mul_le_mul Y3 (by linarith) a0 (by positivity)
            _ ≤ (c * exp ‖s.1‖) * (a + K * t) := mul_le_mul_of_nonneg_right Y2 (by positivity)
            _ = _ := by ring
      have q1 : ∫⁻ p : (E × Dir E) × (ℕ → E × E), ENNReal.ofReal (exp ‖p.1.1‖) ∂μ.prod (seqL (NL E)) ≤ ENNReal.ofReal B := by
        have t := lintegral_map (μ := μ.prod (seqL (NL E))) mex measurable_fst
        rw [Measure.map_fst_prod, measure_univ, one_smul] at t
        rw [← t]
        exact ex.trans (ENNReal.ofReal_le_ofReal (by rw [hB]; linarith [le_abs_self B₀]))
      have q2 : ∫⁻ p : (E × Dir E) × (ℕ → E × E), bad.indicator 1 (run (Φ h σ d κ ν) p.1 p.2 k) ∂μ.prod (seqL (NL E)) ≤
          ENNReal.ofReal (1 / η * C1 * x) := by
        have law1 : (μ.prod (seqL (NL E))).map (fun p => run (Φ h σ d κ ν) p.1 p.2 k) = μ := by
          have := congrArg (Measure.map Prod.fst) (stat_shift (N := NL E) measurable_Φ hμ k)
          rw [Measure.map_map measurable_fst (measurable_pair measurable_Φ k), Measure.map_fst_prod, measure_univ,
            one_smul] at this
          exact this
        have t := lintegral_map (μ := μ.prod (seqL (NL E))) 
          (measurable_one.indicator mb : Measurable (bad.indicator (1 : E × Dir E → ℝ≥0∞)))
          (mr k)
        rw [law1, lintegral_indicator_one mb] at t
        rw [← t]
        have sub : bad ⊆ {s : E × Dir E | ENNReal.ofReal η ≤ ENNReal.ofReal (dist (obs s) (R, 0))} := fun s hs =>
          ENNReal.ofReal_le_ofReal hs
        have me : Measurable fun s : E × Dir E => ENNReal.ofReal (dist (obs s) (R, 0)) :=
          (measurable_obs.dist measurable_const).ennreal_ofReal
        refine (measure_mono sub).trans
          ((meas_ge_le_lintegral_div me.aemeasurable (by positivity) ENNReal.ofReal_ne_top).trans ?_)
        refine (ENNReal.div_le_div_right co1 _).trans ?_
        rw [← ENNReal.ofReal_div_of_pos η0]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
      calc ∫⁻ p, G p ∂μ.prod (seqL (NL E)) = ∫⁻ s, ∫⁻ ω, G (s, ω) ∂seqL (NL E) ∂μ := lintegral_prod _ mG.aemeasurable
        _ ≤ ∫⁻ s, ∫⁻ ω, bd (s, ω) ∂seqL (NL E) ∂μ := lintegral_mono inner
        _ = ∫⁻ p, bd p ∂μ.prod (seqL (NL E)) := (lintegral_prod _ mbd.aemeasurable).symm
        _ ≤ ENNReal.ofReal ((ε / (8 * (c * B)) + K / d + K * t) * c) * ENNReal.ofReal B +
            ENNReal.ofReal (K / (4 * t)) * ENNReal.ofReal (1 / η * C1 * x) := by
          change ∫⁻ p, (ENNReal.ofReal ((ε / (8 * (c * B)) + K / d + K * t) * c) * ENNReal.ofReal (exp ‖p.1.1‖) +
            ENNReal.ofReal (K / (4 * t)) * bad.indicator 1 (run (Φ h σ d κ ν) p.1 p.2 k)) ∂μ.prod (seqL (NL E)) ≤ _
          rw [lintegral_add_left (m2.const_mul _), lintegral_const_mul _ m2, lintegral_const_mul _ m3]
          exact add_le_add (mul_le_mul_right q1 _) (mul_le_mul_right q2 _)
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have a1 : ε / (8 * (c * B)) * c * B = ε / 8 := by field_simp
          have a2 : K * t * c * B ≤ ε / 8 := by
            calc K * t * c * B ≤ (K + 1) * t * c * B := by gcongr; linarith
              _ = ε / 8 := by rw [ht]; field_simp
          have a3 : K / d * c * B ≤ K * (c * B) * x := by
            calc K / d * c * B = K * (c * B) * (1 / d) := by ring
              _ ≤ _ := by gcongr
          calc _ = ε / (8 * (c * B)) * c * B + K / d * c * B + K * t * c * B + K / (4 * t) * (1 / η * C1) * x := by ring
            _ ≤ ε / 8 + K * (c * B) * x + ε / 8 + K / (4 * t) * (1 / η * C1) * x := by linarith
            _ = ε / 4 + (K * (c * B) + K / (4 * t) * (1 / η * C1)) * x := by ring
            _ ≤ ε / 2 := by linarith
    have m4 : Measurable fun p : (E × Dir E) × (ℕ → E × E) =>
        ENNReal.ofReal ‖d⁻¹ • co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 k) - (M h σ T R ^ k) *ᵥ ![R, 0]‖ :=
      (((mco k).const_smul d⁻¹).sub measurable_const).norm.ennreal_ofReal
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_add_left mG, lintegral_const_mul _ m4]
    refine (add_le_add first (mul_le_mul_right IH _)).trans ?_
    rw [← ENNReal.ofReal_mul mm0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : mm * (ε / (2 * (mm + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

end RTS.IatLag
