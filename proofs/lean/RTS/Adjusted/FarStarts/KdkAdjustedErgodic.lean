import RTS.Adjusted.FarStarts.KdkFarTrajectories
import RTS.Adjusted.FarStarts.RandomListInvariance
import RTS.Bias.ShortTrajectories.ShortErgodicity

/-!
# Geometric ergodicity of the adjusted chain, from a common part of the unadjusted chain (paper: `prop:kdk-ergodic`)

The trajectories use a random list `T i` of sub-moves of length at most `S`. With probability at least `p` the list has a length
of at least `s₁` and starts with a kick, in the sense that the weight `lag` is at most `A/β`. For all lists `lag ≤ h₀ + A/β`.

* `drift_words`: a drift condition for `e^{λ|x|}`.
* `erg_words`: if `n₀` steps of the unadjusted chain have a common part of mass `ε` on a ball, the adjusted chain is
  geometrically ergodic with the target as its stationary law. The constants depend on the law of the list through `p`, `s₁`,
  `A`, `n₀` and `ε`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.KergErg

open Sampler FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasTame BiasDrift BiasKernel BiasMain MixtWord NmixErg
  KergFar
  KergAcc KergRev

/-- The conditions on the random list: a length of at most `S`, small weights `lag`, and with probability at least `p` a length
of at least `s₁` and a weight `lag` of the order of the inverse score. -/
structure Lists {ι : Type} [MeasurableSpace ι] (S h₀ A p s₁ : ℝ) (P : Measure ι) (T : ι → List Sub) : Prop where
  traj : ∀ i, Traj S (T i)
  lag : ∀ i β, 0 < β → lag β (T i) ≤ h₀ + A / β
  kick : ENNReal.ofReal p ≤ P {i | s₁ ≤ dsum (T i) ∧ ∀ β, 0 < β → NmixErg.lag β (T i) ≤ A / β}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] {L : E → ℝ} {m b M Γ γ : ℝ}

/-- **The drift condition.** -/
theorem drift_words (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S lam s₁ A p : ℝ} (S0 : 0 < S) (l0 : 0 < lam)
    (s0 : 0 < s₁)
    (A0 : 0 ≤ A) (p0 : 0 < p) : ∃ h₀ q K₁ : ℝ, 0 < h₀ ∧ 0 ≤ q ∧ q < 1 ∧ 0 < K₁ ∧ ∀ (ι : Type) [MeasurableSpace ι] [Countable ι]
      [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P] (T : ι → List Sub), Lists S h₀ A p s₁ P T →
        Drift (Ka h P T) (wt lam) q K₁ := by
  obtain ⟨δ, h₁, δ0, h10, H₁⟩ := far_move h hD S0 s0 A0
  obtain ⟨κ₁, κ10, -, cap₁⟩ := cap_small (E := E) hD (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨R₁, C₁, R10, C10, H₁⟩ := H₁ κ₁ κ10
  obtain ⟨g, hg⟩ : ∃ g, g = exp (-C₁) * (1 - exp (-(lam * δ))) * (p / 2) := ⟨_, rfl⟩
  have e1 : exp (-(lam * δ)) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have g0 : 0 < g := by rw [hg]; have := exp_pos (-C₁); have : 0 < 1 - exp (-(lam * δ)) := by linarith
                        positivity
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = log (1 + g / 4) / lam := ⟨_, rfl⟩
  have ζ0 : 0 < ζ := by rw [hζ]; exact div_pos (Real.log_pos (by linarith)) l0
  have eζ : exp (lam * ζ) = 1 + g / 4 := by rw [hζ, mul_div_cancel₀ _ l0.ne', exp_log (by linarith)]
  obtain ⟨η, hη⟩ : ∃ η, η = g / (4 * exp (lam * S)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; have := exp_pos (lam * S); positivity
  have eη : exp (lam * S) * η = g / 4 := by rw [hη]; have := (exp_pos (lam * S)).ne'; field_simp
  obtain ⟨δ₂, h₂, δ20, h20, H₂⟩ := far_move h hD S0 ζ0 A0
  obtain ⟨κ₂, κ20, -, cap₂⟩ := cap_small (E := E) hD η0
  obtain ⟨R₂, C₂, R20, C20, H₂⟩ := H₂ κ₂ κ20
  refine ⟨min h₁ h₂, max 0 (1 - g / 2), exp (lam * (max R₁ R₂ + S)), lt_min h10 h20, le_max_left _ _,
    max_lt one_pos (by linarith),
    exp_pos _, fun ι _ _ _ P _ T hT => ?_⟩
  have pa : ∀ (x : E) (θ : Dir E × ι), ‖wF L T (x, θ)‖ ≤ ‖x‖ + S := fun x θ => by
    have a := st_move (fld (scr L)) (T θ.2) (x, θ.1)
    rw [(hT.traj θ.2).len.1] at a
    have b := norm_le_norm_add_norm_sub' (wF L T (x, θ)) x
    exact b.trans (by have := a.trans (hT.traj θ.2).le; change ‖wF L T (x, θ) - x‖ ≤ S at this; linarith)
  refine drift_ak (C := C₁) (δ := δ) (ζ := ζ) (η := η) (p := p / 2) (meas_w h T).1 (meas_w h T).2 S0.le l0 δ0.le C10 ζ0.le η0.le
    (by positivity) pa (fun x hx => ?_) (le_max_left _ _) (max_lt one_pos (by linarith)) (by
      rw [eζ, eη, ← hg]; exact le_trans (by linarith) (le_max_right _ _))
  obtain ⟨ne, M₁⟩ := H₁ x ((le_max_left _ _).trans hx)
  obtain ⟨-, M₂⟩ := H₂ x ((le_max_right _ _).trans hx)
  have mc : ∀ c : ℝ, MeasurableSet {u : Dir E | c < dv (hs L x) u} := fun c =>
    measurableSet_lt measurable_const (measurable_const.sub (RadialLaw.measurable_cosine (hs L x)))
  refine ⟨{u : Dir E | 2 - 2 * κ₁ < dv (hs L x) u}ᶜ ×ˢ {i | s₁ ≤ dsum (T i) ∧ ∀ β, 0 < β → NmixErg.lag β (T i) ≤ A / β},
    {u : Dir E | 2 - 2 * κ₂ < dv (hs L x) u} ×ˢ univ, (mc _).compl.prod (Set.to_countable _).measurableSet,
      (mc _).prod MeasurableSet.univ,
    ?_, ?_, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · rw [Measure.prod_prod, prob_compl_eq_one_sub (mc _), show p / 2 = 1 / 2 * p by ring, ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul' ?_ hT.kick
    calc ENNReal.ofReal (1 / 2) = 1 - ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
      _ ≤ _ := tsub_le_tsub_left (cap₁ _ ne) 1
  · rw [Measure.prod_prod, measure_univ, mul_one]; exact cap₂ _ ne
  · obtain ⟨h3, h4, h5⟩ := hθ
    obtain ⟨j1, j2⟩ := M₁ (T θ.2) (hT.traj θ.2) θ.1 (not_lt.mp h3)
    exact ⟨j1 h4 fun β β0 => (h5 β β0).trans (by linarith), j2 h5⟩
  · have h3 : dv (hs L x) θ.1 ≤ 2 - 2 * κ₂ := not_lt.mp fun hc => hθ ⟨hc, mem_univ _⟩
    rcases le_total ζ (dsum (T θ.2)) with h4 | h4
    · have := (M₂ (T θ.2) (hT.traj θ.2) θ.1 h3).1 h4 fun β β0 => (hT.lag θ.2 β β0).trans (by linarith [min_le_right h₁ h₂])
      exact this.trans (by linarith)
    · have a := st_move (fld (scr L)) (T θ.2) (x, θ.1)
      rw [(hT.traj θ.2).len.1] at a
      have b := norm_le_norm_add_norm_sub' (wF L T (x, θ)) x
      have c := a.trans h4
      change ‖wF L T (x, θ) - x‖ ≤ ζ at c
      linarith

/-- **Geometric ergodicity of the adjusted chain.** -/
theorem erg_words (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S lam s₁ A p : ℝ} (S0 : 0 < S) (l0 : 0 < lam)
    (s0 : 0 < s₁)
    (A0 : 0 ≤ A) (p0 : 0 < p) : ∃ h₀ r : ℝ, 0 < h₀ ∧ 2 ≤ r ∧ ∀ (n₀ : ℕ) (ε : ℝ), 1 ≤ n₀ → 0 < ε → ∃ C ρ M' : ℝ, ∀ (ι : Type)
      [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P] (T : ι → List Sub)
        (σ : ι → ι), Sym P T σ → Lists S h₀ A p s₁ P T →
          (∃ ν : Measure E, ENNReal.ofReal ε ≤ ν univ ∧ ∀ x, ‖x‖ ≤ r → ν ≤ (ker ((unif E).prod P) (wF L T) ^ n₀) x) →
            Erg (Ka h P T) (wt lam) C ρ M' (pos L) := by
  obtain ⟨h₀, q, K₁, h00, q0, q1, k1, D⟩ := drift_words h hD S0 l0 s0 A0 p0
  obtain ⟨R, r, hR, r2, hr⟩ := GapErg.radius (E := E) q1 k1 l0
  obtain ⟨C₀, C00, hC₀⟩ := en_crude h hD S0.le
  refine ⟨h₀, r, h00, r2, fun n₀ ε n1 ε0 => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = C₀ * (1 + (r + n₀ * S)) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have ε0' : 0 < exp (-c) ^ n₀ * ε := mul_pos (pow_pos (exp_pos _) _) ε0
  obtain ⟨C, ρ, H⟩ := erg_of (X := E) q0 q1 k1 ε0' n1 hR
  refine ⟨C, ρ, K₁ / (1 - q), fun ι _ _ _ P _ T σ hσ hT hν => ?_⟩
  obtain ⟨ν, ν1, hν⟩ := hν
  haveI := markov_Ka (P := P) (T := T) h
  haveI := h.prob
  have pa : ∀ (x : E) (θ : Dir E × ι), ‖wF L T (x, θ)‖ ≤ ‖x‖ + S := fun x θ => by
    have a := st_move (fld (scr L)) (T θ.2) (x, θ.1)
    rw [(hT.traj θ.2).len.1] at a
    have b := norm_le_norm_add_norm_sub' (wF L T (x, θ)) x
    exact b.trans (by have := a.trans (hT.traj θ.2).le; change ‖wF L T (x, θ) - x‖ ≤ S at this; linarith)
  have low : ∀ x : E, ‖x‖ ≤ r → ENNReal.ofReal (exp (-c)) ^ n₀ • ν ≤ (Ka h P T ^ n₀) x := fun x hx =>
    Measure.le_iff.mpr fun B hB => by
    rw [Measure.smul_apply, smul_eq_mul]
    refine (mul_le_mul' le_rfl (Measure.le_iff.mp (hν x hx) B hB)).trans ?_
    refine transfer (N := fun x : E => ‖x‖) (meas_w h T).1 (meas_w h T).2 pa hB n₀ r (fun y θ hy => acc_low c0 ?_) S0.le x hx
    obtain ⟨d1, d2, -⟩ := (hT.traj θ.2).len
    have a := (le_abs_self _).trans (hC₀ (T θ.2) (by rw [d1]; exact (hT.traj θ.2).le) (by rw [d2]; exact (hT.traj θ.2).le) (y,
      θ.1))
    refine a.trans ?_
    rw [hc]; exact mul_le_mul_of_nonneg_left (by simp only; linarith) C00
  obtain ⟨μ, hμ⟩ := H _ _ (D ι P T hT) ⟨ENNReal.ofReal (exp (-c)) ^ n₀ • ν, by
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (exp_pos _).le]
    exact mul_le_mul' le_rfl ν1, fun z hz => low z (hr z hz)⟩
  have e := hμ.uniq (pos L) inferInstance (stat h hσ)
  rw [e]; exact hμ

end RTS.KergErg
