import RTS.Bias.EveryLength.ErgodicEveryLength

/-!
# The minorization near the flow in the printed form (paper: `lem:every-minor`)

`CommonPartOfChain.one_measure` is a statement on a reversible map with points of full rank. Here it is applied to the flow of a regular target over the length `T`, with the hypotheses
and the order of the quantifiers of the paper: `R₀` depends on the target and `T`, `δ₂` also on `C`, then `n₀`, `R₁`, `δ₁` also on `r`, and `α` also on `g`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.RevJMinor

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift BiasRadial BiasErgodic BiasGauss
  BiasPot GapErg GapSteer GapNoise GapNoisePath GapNoiseDoeblin VaryMix VaryShort VaryDrift VaryErg VaryBias ZigRev ZigSec ZigLan ZigNoise ZigErg ZigBias ClasVisit ClasDoeb ClasNear

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A constant of smoothness is not negative, because there are two states at the origin. -/
theorem nonneg_of_reg {F : Phase E → Phase E} {R C : ℝ} (R0 : 0 ≤ R) (H : ZigNoise.Reg F R C) : 0 ≤ C := by
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one' ℝ)
  have h := H.lip ((0 : E), (⟨v, by simp [hv]⟩ : Dir E)) ((0 : E), (⟨-v, by simp [hv]⟩ : Dir E)) (by simpa using R0) (by simpa using R0)
  have e : ‖(0 : E) - 0‖ + ‖v - -v‖ = 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ v, norm_smul, hv]; norm_num
  have h2 : (0 : ℝ) ≤ C * 2 := by
    refine le_trans (by positivity) (h.trans (le_of_eq ?_))
    exact congrArg (C * ·) e
  linarith

/-- **`lem:every-minor` as printed.** `Y ω` is the random map, `fs (Y ω) x u` the position of `Y ω (x, u)`, and `kn P (fs Y)` the operator `f ↦ E f(X_Φ(x, u))` with `u` uniform on the sphere
and independent of the map (`kn_apply` below). The events `G₁` and `G₂` are those of the conditions (a) and (b). -/
theorem every_minor (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {T : ℝ} (T0 : 0 < T) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ C : ℝ, ZigNoise.Reg (fl L T) R₀ C → ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ r : ℝ, 0 < r → ∃ (n₀ : ℕ) (R₁ δ₁ : ℝ), 1 ≤ n₀ ∧ 0 ≤ R₁ ∧ 0 < δ₁ ∧
      ∀ g : ℝ, 0 < g → ∃ α : ℝ, 0 < α ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → Phase E → Phase E) (G₁ G₂ : Set Ω),
          (Measurable fun p : Phase E × Ω => Y p.2 p.1) → ENNReal.ofReal g ≤ P G₁ → MeasurableSet G₂ → ENNReal.ofReal g ≤ P G₂ →
            (∀ ω ∈ G₁, ∀ z : Phase E, ‖z.1‖ ≤ R₁ → ‖(Y ω z).1 - (fl L T z).1‖ ≤ δ₁) →
              (∀ ω ∈ G₂, ZigNoise.Reg (Y ω) R₀ C ∧ ∀ z : Phase E, ‖z.1‖ ≤ R₀ → ‖(Y ω z).1 - (fl L T z).1‖ ≤ δ₂) →
                ∃ η : Measure E, ENNReal.ofReal α ≤ η univ ∧ ∀ x, ‖x‖ ≤ r → η ≤ (kn P (fs Y) ^ n₀) x := by
  have hF := fld_lip h
  have pth : ∀ z, ‖(fl L T z).1 - z.1‖ ≤ T := fun z => (disp_flow hF T z).trans (by rw [abs_of_pos T0])
  obtain ⟨R₀, R00, dob⟩ := CommonPartOfChain.one_measure.{u} (φ := fl L T) (continuous_flow_right hF T) (flow_flip_flow hF T) T0.le pth (far_all h hD T0)
  refine ⟨R₀, R00, fun C HC => ?_⟩
  obtain ⟨δ₂, δ20, dob⟩ := dob C (nonneg_of_reg R00 HC) HC
  refine ⟨δ₂, δ20, fun r _ => ?_⟩
  obtain ⟨n, R₁, δ₁, n1, R10, δ10, dob⟩ := dob r
  refine ⟨n, R₁, δ₁, n1, R10, δ10, fun g g0 => ?_⟩
  obtain ⟨y₀, r', α₁, r'0, α0, dob⟩ := dob g g0
  obtain ⟨ε, ε0, e1⟩ := CommonPartOfChain.mass (CommonPartOfChain.ball_ne y₀ r'0 α0)
  exact ⟨ε, ε0, fun Ω _ P _ Y G₁ G₂ mY p1 mG p2 h1 h2 => ⟨_, e1, dob Ω P Y G₁ G₂ mY p1 mG p2 h1 h2⟩⟩

/-- The operator of the lemma: `∫ f d(kn P (fs Y) x) = E f(X_Φ(x, u))`, with `u` uniform on the sphere and independent of the map. -/
theorem kn_apply {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → Phase E → Phase E} (mY : Measurable fun p : Phase E × Ω => Y p.2 p.1)
    {f : E → ℝ≥0∞} (hf : Measurable f) (x : E) :
    ∫⁻ y, f y ∂kn P (fs Y) x = ∫⁻ ω, ∫⁻ u, f (Y ω (x, u)).1 ∂unif E ∂P := by
  refine kn_lint (X := fs Y) ?_ hf x
  exact measurable_fst.comp (mY.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))

end RTS.RevJMinor
