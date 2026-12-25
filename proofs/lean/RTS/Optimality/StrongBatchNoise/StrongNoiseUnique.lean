import RTS.Optimality.StrongBatchNoise.StrongNoiseExistence
import RTS.Optimality.StrongBatchNoise.StrongNoiseMinorization
import RTS.Directional.Harris.HarrisExistence

/-!
# The stationary law with strong noise is unique when there is a refresh (paper: `thm:strong-general`)

For `γr > 0` one batch whose draws coincide has no damping, and the refresh spreads the velocity. The laws after two steps from all
starts of a bounded set then have a common part (`StrnMinor.minor`). Together with the contraction of the weight (`StrnKick.Sk_drift`)
this gives exactly one stationary law for every small step.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnUniq

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds MinibatchBias MinibatchTheorem MinibatchInstances
  CutSharp BatchVar GrowData GrowKernel GrowRuns GrowBatch GrowScores GrowWeight StrnBatch StrnSpace StrnAlgo StrnStat
open StepLyap (Vq)
open HarrisKernel (Har)

/-- **A drift of a weight and a common part after two steps give one stationary law.** -/
theorem unique_of {X : Type*} [MeasurableSpace X] [Nonempty X] {P : Kernel X X} [IsMarkovKernel P] {w : X → ℝ} (mw : Measurable w)
    (w1 : ∀ z, 1 ≤ w z) {c D h : ℝ} (h0 : 0 < h) (c0 : 0 < c) (D0 : 0 ≤ D) (ch : c * h < 1)
    (d1 : ∀ z, ∫⁻ y, ENNReal.ofReal (w y) ∂P z ≤ ENNReal.ofReal ((1 - c * h) * w z + D * h))
    (sm : ∃ η : Measure X, η ≠ 0 ∧ ∀ z, w z ≤ 8 * (D + 1) / c + 1 → η ≤ (P ∘ₖ P) z) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ P ∘ₘ μ = μ ∧
      ∀ μ' : Measure X, IsProbabilityMeasure μ' → P ∘ₘ μ' = μ' → μ' = μ := by
  have mE : Measurable fun z => ENNReal.ofReal (w z) := mw.ennreal_ofReal
  have w0 : ∀ z, 0 ≤ w z := fun z => zero_le_one.trans (w1 z)
  have q0 : 0 ≤ 1 - c * h := by linarith
  have chp : 0 < c * h := by positivity
  have d2 : ∀ z, ∫⁻ y, ENNReal.ofReal (w y) ∂(P ∘ₖ P) z ≤
      ENNReal.ofReal ((1 - c * h) ^ 2 * w z + 2 * (D + 1) * h) := fun z => by
    rw [Kernel.lintegral_comp _ _ _ mE]
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (1 - c * h) * ENNReal.ofReal (w x) + ENNReal.ofReal (D * h) ∂P z := by
          refine lintegral_mono fun x => (d1 x).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_add (mul_nonneg q0 (w0 x)) (by positivity), ENNReal.ofReal_mul q0]
      _ = ENNReal.ofReal (1 - c * h) * ∫⁻ x, ENNReal.ofReal (w x) ∂P z + ENNReal.ofReal (D * h) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ mE, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (1 - c * h) * ENNReal.ofReal ((1 - c * h) * w z + D * h) + ENNReal.ofReal (D * h) := by
          gcongr; exact d1 z
      _ = ENNReal.ofReal ((1 - c * h) * ((1 - c * h) * w z + D * h) + D * h) := by
          rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add (mul_nonneg q0 (add_nonneg (mul_nonneg q0 (w0 z)) (by positivity)))
            (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ c * h * (D * h) := by positivity
          nlinarith
  obtain ⟨η, η0, hη⟩ := sm
  have har : Har (P ∘ₖ P) w ((1 - c * h) ^ 2) (2 * (D + 1) * h) (8 * (D + 1) / c + 1) η := by
    refine ⟨mw, w1, by positivity, by nlinarith, by positivity, d2, ?_, hη, η0⟩
    have e : 1 - (1 - c * h) ^ 2 = c * h * (2 - c * h) := by ring
    have k : 4 * (2 * (D + 1) * h) / (1 - (1 - c * h) ^ 2) ≤ 8 * (D + 1) / c := by
      rw [e, div_le_div_iff₀ (by nlinarith) c0]
      have : 0 ≤ (D + 1) * (c * h) * (1 - c * h) := by positivity
      nlinarith
    linarith
  exact HarrisLaw.stationary_two har

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {s : E → E} {ξ : ι → E → E}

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

variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))}
  [IsProbabilityMeasure ν] {κ γr γn : ℝ}

/-- **Exactly one stationary law** for every small step, with the hypotheses of `StrnAlgo.algo` and a positive refresh friction. -/
theorem unique_law {w : ι → ℝ} {U : E → ℝ} {S : ℕ → ℝ} {α ζ : ℝ} (g1 : 0 < γr) (g2 : 0 < γn) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w i • ξ i x = 0)
    (iso : ∀ x e, ∑ i, w i • ⟪ξ i x, e⟫ • ξ i x = e) (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    ∃ h₂, 0 < h₂ ∧ ∀ h, 0 < h → h ≤ h₂ → ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧
      Stat {0} (Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h) μ ∧
      ∀ μ' : Measure (E × E), IsProbabilityMeasure μ' →
        Stat {0} (Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h) μ' → μ' = μ := by
  obtain ⟨M, h₀, R, B, ib⟩ := StrnAlgo.batch (J := J) κ0 hN w0 w1 hξ m0 iso hν
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 * (2 * Fintype.card J) * γn) := ⟨_, rfl⟩
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨u, g, W, S', a, κ', K, L, C, d, T, hd, q1, q2⟩ := good_space (γ := γr + c ^ 2 * (1 / (2 * Fintype.card J)) / 2)
    (by positivity) hU gr hs α0 inw
  obtain ⟨e₀, ce, P, -, X⟩ := kit T B ib (by positivity) g1.le c0 (.inl rfl)
  obtain ⟨θ, θ0, H⟩ := X.drift
  obtain ⟨e₁, e10, e11, c₁, c10, D, D0, dr⟩ := H θ θ0 le_rfl
  have V0 := X.V0
  -- a batch whose draws coincide
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra k
    push Not at k
    simp [k] at w1
  obtain ⟨b, hb⟩ : ∃ b : (J → ι) × (J → ι), b = (fun _ => i, fun _ => i) := ⟨_, rfl⟩
  have νb : ν {b} ≠ 0 := fun hz => by
    have := hν b
    rw [Measure.real, hz, ENNReal.toReal_zero, hb] at this
    simp only [pp, pr, prod_const, zero_eq_mul, pow_eq_zero_iff', ne_eq] at this
    tauto
  obtain ⟨l, l0, hl⟩ : ∃ l, 0 ≤ l ∧ ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖ :=
    ⟨max (S 1) 0, le_max_right _ _, lip_of hs.smooth fun x => (hs.bound 1 le_rfl x).trans (le_max_left _ _)⟩
  obtain ⟨lx, lx0, hlx⟩ := (hξ i).lip
  obtain ⟨Cx, Cx0, hCx⟩ := (hξ i).bound
  -- the ball that contains the small set
  obtain ⟨Rw, hRw⟩ : ∃ Rw, Rw = 8 * (D + 1) / c₁ + 1 := ⟨_, rfl⟩
  have Rw1 : 1 ≤ Rw := by rw [hRw]; have : 0 ≤ 8 * (D + 1) / c₁ := by positivity
                          linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * log Rw / θ := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; have := log_nonneg Rw1; positivity
  obtain ⟨ρ', ρ'0, δ, δ0, mi⟩ := StrnMinor.minor (E := E) (β := (J → ι) × (J → ι)) (ν := ν) g1 (sqrt_nonneg (d * (1 + Q)))
    (Cg := ‖s 0‖ + l + c * Cx) (by positivity)
  obtain ⟨e₂, he₂⟩ : ∃ e, e = min (min e₀ e₁) (min (min (1 / (c₁ + 1)) (1 / (Q + 1))) (min (δ / (l + c * lx + 1)) (1 / 2))) := ⟨_, rfl⟩
  have e20 : 0 < e₂ := by rw [he₂]; have := X.e0; positivity
  refine ⟨e₂ ^ 2, by positivity, fun h h0 h1 => ?_⟩
  have s0 : 0 < √h := sqrt_pos.mpr h0
  have q : √h ^ 2 = h := sq_sqrt h0.le
  have s1 : √h ≤ e₂ := by rw [← sqrt_sq e20.le]; exact sqrt_le_sqrt h1
  have s2 : √h ≤ e₀ := s1.trans (by rw [he₂]; exact (min_le_left _ _).trans (min_le_left _ _))
  have s3 : √h ≤ e₁ := s1.trans (by rw [he₂]; exact (min_le_left _ _).trans (min_le_right _ _))
  have a1 : √h ≤ 1 / (c₁ + 1) := s1.trans (by rw [he₂]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have a2 : √h ≤ 1 / (Q + 1) := s1.trans (by rw [he₂]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have a3 : √h ≤ δ / (l + c * lx + 1) :=
    s1.trans (by rw [he₂]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have a4 : √h ≤ 1 / 2 := s1.trans (by rw [he₂]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs1 : h ≤ √h := by nlinarith
  have hh1 : h ≤ 1 := by linarith
  have s4 : c₁ * h < 1 := by
    have := (le_div_iff₀ (by positivity)).mp a1
    nlinarith
  have hQ1 : Q < 1 / h := by
    have := (le_div_iff₀ (by positivity)).mp a2
    rw [lt_div_iff₀ h0]; nlinarith
  have cl : ∀ i, Continuous (loud J γn ξ h i) := fun i => (hξ i).1.continuous.const_smul _
  have ms := msr_cont (J := J) hs.smooth.continuous cl κ h
  have mk := Pk_markov (ν := ν) ms γr
  have ek : Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h = StrnExpand.Sk s (nB ξ) ν (small h₀ (KB κ fun _ => ξ)) c γr √h := by
    rw [loud_eq g2, ← hc, Pk_big h0]
    unfold StrnExpand.Sk; rw [small_eq (by positivity) ((by gcongr : c * √h ≤ c * e₀).trans ce)]
  have mW : Measurable fun z => wt θ h (Vq a W z) := (wt_meas θ h).comp X.cV.measurable
  have dr' : ∀ z, ∫⁻ y, ENNReal.ofReal (wt θ h (Vq a W y)) ∂Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h z ≤
      ENNReal.ofReal ((1 - c₁ * h) * wt θ h (Vq a W z) + D * h) := fun z => by
    have := dr √h s0 s3 z
    rw [← ek, q] at this
    exact this
  -- the error of the score `i` at the step `h`
  have lo : ∀ y, h • loud J γn ξ h i y = (c * √h) • ξ i y := fun y => by
    rw [loud_eq g2, ← hc, big, smul_smul]; congr 1
    rw [← mul_div_assoc, div_eq_iff s0.ne', mul_assoc, ← sq, q, mul_comm]
  have sm : StrnMinor.Small s (nB (J := J) (loud J γn ξ h)) (KB κ (fun _ => loud J γn ξ h) h) h b ρ' δ (‖s 0‖ + l + c * Cx) := by
    refine ⟨fun y => by rw [hb]; exact KB_equal κ0.le h i y, fun y y' _ _ => ?_, fun y => ?_⟩
    · rw [hb, nB_equal hN, nB_equal hN, ← abs_of_pos h0, ← Real.norm_eq_abs, ← norm_smul, Real.norm_eq_abs, abs_of_pos h0]
      have e : h • ((s y + loud J γn ξ h i y) - (s y' + loud J γn ξ h i y')) = h • (s y - s y') + (c * √h) • (ξ i y - ξ i y') := by
        rw [smul_sub (c * √h), ← lo, ← lo]; module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0, abs_of_pos (by positivity)]
      calc _ ≤ √h * (l * ‖y - y'‖) + c * √h * (lx * ‖y - y'‖) := by
            gcongr
            · exact hl y y'
            · exact hlx y y'
        _ = √h * (l + c * lx) * ‖y - y'‖ := by ring
        _ ≤ δ * ‖y - y'‖ := by
            gcongr
            have := (le_div_iff₀ (by positivity)).mp a3
            nlinarith
    · rw [hb, nB_equal hN, ← abs_of_pos h0, ← Real.norm_eq_abs, ← norm_smul, Real.norm_eq_abs, abs_of_pos h0, smul_add, lo]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0, abs_of_pos (by positivity)]
      have b1 : ‖s y‖ ≤ ‖s 0‖ + l * ‖y‖ := by
        have := hl y 0
        rw [sub_zero] at this
        calc _ = ‖s 0 + (s y - s 0)‖ := by congr 1; abel
          _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
      have b2 := hCx y
      have b3 : 0 ≤ ‖s 0‖ + l * ‖y‖ := by positivity
      calc _ ≤ 1 * (‖s 0‖ + l * ‖y‖) + c * 1 * Cx := by gcongr; linarith
        _ ≤ (‖s 0‖ + l + c * Cx) * (1 + ‖y‖) := by
            have : 0 ≤ ‖s 0‖ * ‖y‖ + l + c * Cx * ‖y‖ := by positivity
            nlinarith
  obtain ⟨η, η0, hη⟩ := mi h h0 hh1 s (nB (J := J) (loud J γn ξ h)) (KB κ fun _ => loud J γn ξ h) ms b νb sm
  obtain ⟨μ, p1, p2, p3⟩ := unique_of (P := Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h) mW
    (fun z => one_le_wt h0 θ0.le (V0 z)) h0 c10 D0 s4 dr' ⟨η, η0, fun z hz => hη z (by
      rw [← hRw] at hz
      have e1 := (exp_le_wt h0 θ0.le (V0 z)).trans hz
      have e2 : θ / 2 * min (Vq a W z) (1 / h) ≤ log Rw := (le_log_iff_exp_le (by linarith)).mpr e1
      have e3 : min (Vq a W z) (1 / h) ≤ Q := by
        rw [hQ, le_div_iff₀ θ0]; linarith
      have e4 : Vq a W z ≤ Q := by
        rcases min_le_iff.mp e3 with k | k
        · exact k
        · linarith
      refine le_sqrt_of_sq_le ((q2 z).trans ?_)
      gcongr)⟩
  exact ⟨μ, p1, stat_bind.mpr p2, fun μ' h' st => p3 μ' h' (stat_bind.mp st)⟩

end RTS.StrnUniq
