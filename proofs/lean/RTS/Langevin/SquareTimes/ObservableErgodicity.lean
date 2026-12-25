import RTS.Langevin.SquareTimes.FluctuationWeight
import RTS.Langevin.SquareTimes.TwoStepCommonPart

/-!
# Geometric ergodicity of the four observables, uniformly in the dimension (paper: `thm:observable-times`(i))

`Common` is the hypothesis that the laws of the observable after two steps have a common part, for all states with a bounded observable, all
large dimensions and all directions. Under it the observable converges at a geometric rate that does not depend on the dimension
(`geometric`), and the autocovariances of functions of polynomial growth decay at this rate under every stationary law (`covariances`).
`ObsCommon` proves the hypothesis.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ObsErg

open Sampler LyapunovStep NoisyStep StepMoments StepDrift LimitLinear RadiusKick CoordPath IatPath IatNear IatLag Existence TextNoiseSym
  ObsLump ObsState ObsWeight ObsMinor

/-- The laws of the observable after two steps have a common part. -/
def Common (h σ T R : ℝ) : Prop :=
  ∀ C : ℝ, ∃ ε D₀ δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ e : E, ‖e‖ = 1 →
      ∃ η : Measure Y4, ENNReal.ofReal ε ≤ η Set.univ ∧ ∀ s : E × Dir E, ‖yy d R e s‖ ≤ C →
        η ≤ (seqL (NL E)).map fun ω => yy d R e (run (Φ h σ d κ ν) s ω 2)

/-- The mean of the weight under a stationary law. -/
theorem lump_moment {S Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Y] {Φ : S × Ω → S} {N : Measure Ω}
    [IsProbabilityMeasure N] {a : S → Y} {sec : Y → S} (H : Lump Φ N a sec) {lam K : ℝ} (l0 : 0 ≤ lam) (l1 : lam < 1) (K0 : 0 < K)
    {W : S → ℝ} (mW : Measurable W) (W1 : ∀ s, 1 ≤ W s) (Wa : ∀ s, W (sec (a s)) = W s)
    (dr : ∀ s, ∫⁻ ω, ENNReal.ofReal (W (Φ (s, ω))) ∂N ≤ ENNReal.ofReal (lam * W s + K)) {μ : Measure S} [IsProbabilityMeasure μ]
    (hμ : Stat Φ N μ) : ∫⁻ s, ENNReal.ofReal (W s) ∂μ ≤ ENNReal.ofReal (K / (1 - lam)) := by
  have mV : Measurable fun y => ENNReal.ofReal (W (sec y)) := (mW.comp H.ms).ennreal_ofReal
  have D : BiasHarris.Drift (ker H) (fun y => W (sec y)) lam K := by
    refine ⟨mW.comp H.ms, fun y => W1 _, l0, l1, K0, fun y => ?_⟩
    rw [ker_sec H y mV]
    refine le_trans (le_of_eq ?_) (dr (sec y))
    exact lintegral_congr fun ω => by simp only [Wa]
  haveI : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff H.ma.aemeasurable).mpr inferInstance
  have := D.moment (stat_ker H hμ)
  rw [lintegral_map mV H.ma] at this
  refine le_trans (le_of_eq ?_) this
  exact lintegral_congr fun s => by simp only [Wa]

variable {h σ T R : ℝ}

/-- **Geometric ergodicity with constants that do not depend on the dimension.** The weight `V` depends on the state through the observable
only, dominates the `p`-th power of its norm, and has a second moment under every stationary law that is bounded uniformly in the dimension.
The law of the observable is the same under all stationary laws. -/
theorem geometric (S : Setup h σ T R) (HC : Common h σ T R) {p : ℕ} (hp : p ≠ 0) :
    ∃ C θ B D₀ δ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧ 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ →
        ∀ e : E, ‖e‖ = 1 → ∃ V : E × Dir E → ℝ,
        Measurable V ∧ (∀ s, 1 ≤ V s) ∧ (∀ s, ‖yy d R e s‖ ^ p ≤ V s) ∧ (∀ s s', yy d R e s = yy d R e s' → V s = V s') ∧
        (∀ μ μ' : Measure (E × Dir E), IsProbabilityMeasure μ → IsProbabilityMeasure μ' → Stationary h σ d κ ν μ → Stationary h σ d κ ν μ' →
          μ.map (yy d R e) = μ'.map (yy d R e)) ∧
        ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ → ∫⁻ s, ENNReal.ofReal (V s ^ 2) ∂μ ≤ ENNReal.ofReal B ∧
          ∀ f : Y4 → ℝ, Measurable f → (∀ s, |f (yy d R e s)| ≤ V s) → ∀ k s,
            |∫ ω, f (yy d R e (run (Φ h σ d κ ν) s ω k)) ∂seqL (NL E) - ∫ s, f (yy d R e s) ∂μ| ≤ C * θ ^ k * V s := by
  obtain ⟨lam, K, D₁, δ₁, l0, l1, K0, δ10, H1⟩ := weight0 S (2 * p)
  obtain ⟨lam', hl'⟩ : ∃ lam', lam' = √lam := ⟨_, rfl⟩
  have l0' : 0 ≤ lam' := by rw [hl']; exact sqrt_nonneg _
  have l1' : lam' < 1 := by rw [hl', sqrt_lt' one_pos, one_pow]; exact l1
  obtain ⟨K', hK'⟩ : ∃ K', K' = √K := ⟨_, rfl⟩
  have K0' : 0 < K' := by rw [hK']; exact sqrt_pos.mpr K0
  obtain ⟨R', hR'⟩ : ∃ R', R' = 4 * (K' / (1 - lam')) / (1 - lam') + 1 := ⟨_, rfl⟩
  obtain ⟨ε, D₂, δ₂, ε0, δ20, H2⟩ := HC (max 1 R')
  obtain ⟨C, θ, C0, θ0, θ1, H3⟩ := ergodic (Y := Y4) l0' l1' K0' ε0 (n₀ := 2) (by norm_num) hR'.ge
  refine ⟨C, θ, K / (1 - lam), max D₁ D₂, min δ₁ δ₂, C0, θ0, θ1, div_nonneg K0.le (by linarith), lt_min δ10 δ20, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hν e he
  have d0 : 0 < d := by linarith [P.d4]
  obtain ⟨W, mW, W1, Wr, Wy, Wd⟩ := H1 E d κ ν P ((le_max_left _ _).trans hd) (hν.trans (min_le_left _ _)) e he
  obtain ⟨sec, ms, hs⟩ := exists_sec d0 R (by have := P.h16; omega : 3 ≤ Module.finrank ℝ E) he
  have L : Lump (Φ h σ d κ ν) (NL E) (yy d R e) sec := lump d0 ms hs
  have W0 : ∀ s, 0 ≤ W s := fun s => zero_le_one.trans (W1 s)
  have dep : ∀ s s', yy d R e s = yy d R e s' → W s = W s' := fun s s' h => by
    obtain ⟨g, hg, rfl⟩ := exists_rot d0.ne' h
    exact (Wr g hg s).symm
  have Vy : ∀ s, ‖yy d R e s‖ ^ p ≤ √(W s) := fun s => by
    refine le_sqrt_of_sq_le ?_
    rw [← pow_mul, mul_comm p 2]; exact Wy s
  have V1 : ∀ s, 1 ≤ √(W s) := fun s => by rw [one_le_sqrt]; exact W1 s
  have mΦ := measurable_Φ (E := E) (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν)
  have dr : ∀ s, ∫⁻ ω, ENNReal.ofReal √(W (Φ h σ d κ ν (s, ω))) ∂NL E ≤ ENNReal.ofReal (lam' * √(W s) + K') := fun s => by
    refine (sqrt_mean (mW.comp (mΦ.comp measurable_prodMk_left)) (fun ω => W0 _) (by have := mul_nonneg l0 (W0 s); linarith) (Wd s)).trans ?_
    refine ENNReal.ofReal_le_ofReal ((sqrt_le_left (by positivity)).mpr ?_)
    have a : (lam' * √(W s) + K') ^ 2 = lam * W s + K + 2 * (lam' * √(W s) * K') := by
      rw [add_sq, mul_pow, hl', hK', sq_sqrt l0, sq_sqrt (W0 s), sq_sqrt K0.le]; ring
    rw [a]
    have : 0 ≤ lam' * √(W s) * K' := by positivity
    linarith
  obtain ⟨un, er⟩ := H3 L (fun s => √(W s)) mW.sqrt V1 (fun s => by rw [dep _ _ (hs s)]) dr (by
    obtain ⟨η, h1, h2⟩ := H2 E d κ ν P ((le_max_right _ _).trans hd) (hν.trans (min_le_right _ _)) e he
    refine ⟨η, h1, fun s hs' => h2 s ?_⟩
    have q := (Vy s).trans hs'
    rcases le_or_gt ‖yy d R e s‖ 1 with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((le_self_pow₀ h.le hp).trans q).trans (le_max_right _ _))
  refine ⟨fun s => √(W s), mW.sqrt, V1, Vy, fun s s' h => congrArg Real.sqrt (dep s s' h), fun μ μ' p p' h h' => un μ μ' p p' h h',
    fun μ hμp hμ => ⟨?_, ?_⟩⟩
  · simp only [sq_sqrt (W0 _)]
    exact lump_moment L l0 l1 K0 mW W1 (fun s => dep _ _ (hs s)) Wd hμ
  · exact (er μ hμp hμ).2

/-- **Autocovariances decay at a rate that does not depend on the dimension**, for all functions of the observable with growth of order
`|y|^p` and all stationary laws. The moments of the observable under stationary laws are bounded uniformly in the dimension. -/
theorem covariances (S : Setup h σ T R) (HC : Common h σ T R) {p : ℕ} (hp : p ≠ 0) :
    ∃ C θ B D₀ δ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧ 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ →
        ∀ e : E, ‖e‖ = 1 →
        ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
          ∫⁻ s, ENNReal.ofReal ((‖yy d R e s‖ ^ p) ^ 2) ∂μ ≤ ENNReal.ofReal B ∧
          ∀ f g : Y4 → ℝ, Measurable f → Measurable g → (∀ y, |f y| ≤ 1 + ‖y‖ ^ p) → (∀ y, |g y| ≤ 1 + ‖y‖ ^ p) → ∀ i k : ℕ,
            |cov[fun q : (E × Dir E) × (ℕ → E × E) => f (yy d R e (run (Φ h σ d κ ν) q.1 q.2 i)),
              fun q => g (yy d R e (run (Φ h σ d κ ν) q.1 q.2 (i + k))); μ.prod (seqL (NL E))]| ≤ C * θ ^ k := by
  obtain ⟨C, θ, B, D₀, δ, C0, θ0, θ1, B0, δ0, H⟩ := geometric S HC hp
  refine ⟨C * |4 * B| + 1, θ, B, D₀, δ, by positivity, θ0, θ1, B0, δ0, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hν e he μ hμp hμ
  obtain ⟨V, mV, V1, Vy, -, -, H'⟩ := H E d κ ν P hd hν e he
  obtain ⟨m2, er⟩ := H' μ hμp hμ
  refine ⟨(lintegral_mono fun s => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (Vy s) 2)).trans m2, ?_⟩
  intro f g mf mg hf hg i k
  have b : ∀ {q : Y4 → ℝ}, (∀ y, |q y| ≤ 1 + ‖y‖ ^ p) → ∀ s, |q (yy d R e s)| ≤ 2 * V s := fun {q} hq s => by
    have := hq (yy d R e s); have := V1 s; have := Vy s; linarith
  have er' : ∀ s, |∫ ω, g (yy d R e (run (Φ h σ d κ ν) s ω k)) ∂seqL (NL E) - ∫ s, g (yy d R e s) ∂μ| ≤ C * θ ^ k * (2 * V s) := fun s => by
    have := er (fun y => g y / 2) (mg.div_const 2) (fun s => by rw [abs_div, abs_two]; linarith [b hg s]) k s
    simp only [integral_div, ← sub_div] at this
    rw [abs_div, abs_two] at this
    linarith
  have c := cov_bound (N := NL E) measurable_Φ (yy_meas d R e) (W := fun s => 2 * V s) (mV.const_mul 2) (fun s => by linarith [V1 s]) hμ
    (B := 4 * B) (by
      have e4 : ∀ s, ENNReal.ofReal ((2 * V s) ^ 2) = ENNReal.ofReal 4 * ENNReal.ofReal (V s ^ 2) := fun s => by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      simp only [e4]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul_right m2 _) mf mg (b hf) (b hg) (by positivity : 0 ≤ C * θ ^ k) er' i
  refine c.trans ?_
  have : 0 ≤ θ ^ k := by positivity
  nlinarith

end RTS.ObsErg
