import RTS.Bias.EveryLength.MinorizationPrintedForm
import RTS.Bias.EveryLength.CompositionTrajectories
import RTS.Bias.RadialTargets.CleanBiasGaussian
/-!
# A common part for the positions of the noisy sampler and of the refreshed motion

Paper on constant speed, Online Appendix 1, `lem:s-minor`. The chain `𝒬` is the chain of the positions after trajectories of `K` steps with a refresh of the
direction before each trajectory. A step has the length `S/K` along the path and uses the scores `(1 + χ (S/K)²)(s(y) + ς(y) ζ)`. The chain `𝒫` uses the exact
motion over the length `S` (`BiasErgodic.Pk`).

* `one_measure`: random maps that are close to a map `φ` with a fixed probability have a common part after `n` trajectories, and one measure serves all of them. It
  is a multiple of the volume on a closed ball. The proof is that of `ClasDoeb.doeblin_fix`, whose statement has the measure after the random map.
* `common_part`: for every `r` there are a number `n ≥ 1`, a number `K₀` and a measure `ν ≠ 0` that lies below the distribution of the position after `n` trajectories
  from every start `|x| ≤ r`, for all `K ≥ K₀`, all noise levels `ς` with common bounds and all `|χ| ≤ X`. The same measure serves the chain `𝒫`.
* `normal`: the statement for the standard normal distribution, which shows that the hypotheses can hold.

The proof applies `one_measure` to the motion. Its hypotheses are the access to distant points and the two trajectories that cover an open set (`ClasNear.far_all`),
the bounds for first and second differences of noisy trajectories with probability at least `1/4` (`ClasWord.word_good`), and the distance between trajectories
without noise and the motion (`ClasWord.word_near`).
-/
open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.CommonPartOfChain

universe u

/-! ### One measure for all random maps -/

section measure
open Metric Sampler ClasReach ClasVisit NoisyStep BiasKernel GapNoiseDoeblin ZigRev ZigNoise ZigSec ClasSlice ClasPair ClasLocal ClasDoeb

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **One measure below all chains near `φ`.** Every point is connected to a point where two trajectories cover an open set. Then there are `n`, a ball and a factor
`α₁ ≠ 0` such that `α₁` times the volume on this ball lies below the distribution after `n` trajectories from every start `|x| ≤ r`. They serve every random map `Y`
that is close to `φ` on the events `G₁` and `G₂` with probability at least `g`. -/
theorem one_measure {φ : Phase E → Phase E} {S : ℝ} (cφ : Continuous φ) (rev : ∀ z, φ (Sampler.flip (φ z)) = Sampler.flip z) (S0 : 0 ≤ S)
    (path : ∀ z, ‖(φ z).1 - z.1‖ ≤ S)
    (far : ∀ y, ∃ y', Relation.ReflTransGen (Two φ) y y' ∧ ∃ (e₁ e₂ : Dir E) (P₁ P₂ : E →L[ℝ] E) (Λ : E ≃L[ℝ] E) (ρ κ : ℝ), Full φ y' e₁ e₂ P₁ P₂ Λ ρ κ) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ C : ℝ, 0 ≤ C → Reg φ R₀ C → ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ r : ℝ, ∃ (n : ℕ) (R₁ δ₁ : ℝ), 1 ≤ n ∧ 0 ≤ R₁ ∧ 0 < δ₁ ∧ ∀ g : ℝ, 0 < g →
      ∃ (y₀ : E) (r' : ℝ) (α₁ : ℝ≥0∞), 0 < r' ∧ α₁ ≠ 0 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → Phase E → Phase E) (G₁ G₂ : Set Ω),
        (Measurable fun p : Phase E × Ω => Y p.2 p.1) → ENNReal.ofReal g ≤ P G₁ → MeasurableSet G₂ → ENNReal.ofReal g ≤ P G₂ →
          (∀ ω ∈ G₁, ∀ z : Phase E, ‖z.1‖ ≤ R₁ → ‖(Y ω z).1 - (φ z).1‖ ≤ δ₁) →
            (∀ ω ∈ G₂, Reg (Y ω) R₀ C ∧ ∀ z : Phase E, ‖z.1‖ ≤ R₀ → ‖(Y ω z).1 - (φ z).1‖ ≤ δ₂) →
              ∀ x, ‖x‖ ≤ r → α₁ • (volume : Measure E).restrict (closedBall y₀ r') ≤ (kn P (fs Y) ^ n) x := by
  obtain ⟨x₀, -, e₁, e₂, P₁, P₂, Λ, ρ, κ, H⟩ := far 0
  have far' : ∀ y, ∃ y', Relation.ReflTransGen (Two φ) y y' ∧ ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧ ∀ w ∈ W, Two φ y' w := fun y => by
    obtain ⟨y', h1, _, _, _, _, _, _, _, h2⟩ := far y
    exact ⟨y', h1, full_open h2⟩
  refine ⟨‖x₀‖ + S + 2, by positivity, fun C C0 hφ => ?_⟩
  obtain ⟨δ₂, r', y₀, δ20, r'0, loc⟩ := local_low C0 hφ S0 path le_rfl H
  refine ⟨δ₂, δ20, fun r => ?_⟩
  have : Nonempty (Dir E) := ⟨e₁⟩
  have oV : IsOpen (ball x₀ δ₂) := isOpen_ball
  obtain ⟨k, hk⟩ := access_compact cφ rev far' oV ⟨x₀, mem_ball_self δ20⟩ (isCompact_closedBall (0 : E) r)
  rw [hit_go] at hk
  obtain ⟨R₁, δ₁, δ10, vis⟩ := visit cφ oV (2 * k) (isCompact_closedBall (0 : E) r) hk
  refine ⟨2 * k + 2, max R₁ 0, δ₁, by omega, le_max_right _ _, δ10, fun g g0 => ?_⟩
  obtain ⟨m, m0, loc⟩ := loc g g0
  obtain ⟨ε', ε0, vis⟩ := vis g g0
  refine ⟨y₀, r', ENNReal.ofReal ε' * m, r'0, mul_ne_zero (ENNReal.ofReal_pos.mpr ε0).ne' m0,
    fun Ω _ P _ Y G₁ G₂ mY p1 mG p2 h1 h2 x hx => Measure.le_iff.mpr fun A hA => ?_⟩
  have : IsMarkovKernel (kn P (fs Y)) := markov_ker (meas_fs mY)
  have v := vis Ω P Y G₁ mY p1 (fun ω hω z hz => h1 ω hω z (hz.trans (le_max_left _ _))) x (mem_closedBall_zero_iff.mpr hx)
  rw [_root_.smul_apply, Measure.restrict_apply hA, smul_eq_mul, Kernel.pow_add_apply_eq_lintegral _ (2 * k) 2 x hA]
  calc ENNReal.ofReal ε' * m * volume (A ∩ closedBall y₀ r') = m * volume (A ∩ closedBall y₀ r') * ENNReal.ofReal ε' := by ring
    _ ≤ m * volume (A ∩ closedBall y₀ r') * (kn P (fs Y) ^ (2 * k)) x (ball x₀ δ₂) := mul_le_mul' le_rfl v
    _ = ∫⁻ _ in ball x₀ δ₂, m * volume (A ∩ closedBall y₀ r') ∂(kn P (fs Y) ^ (2 * k)) x := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in ball x₀ δ₂, (kn P (fs Y) ^ 2) y A ∂(kn P (fs Y) ^ (2 * k)) x :=
        setLIntegral_mono' oV.measurableSet fun y hy => loc Ω P Y G₂ mY mG p2 h2 y hy A hA
    _ ≤ _ := setLIntegral_le_lintegral _ _

end measure

/-! ### The two chains -/

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift BiasErgodic GapErg GapNoise GapNoisePath
  GapNoiseDoeblin VaryMix VaryErg ZigRev ZigNoise ZigErg ClasDoeb ClasNear ClasErg ClasWord RevJMinor

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The chain with exact trajectories as the operator of a random map that does not depend on chance. -/
theorem exact_kernel [Nontrivial E] (h : Tame L m b M Γ γ) (S : ℝ) : kn (noise E 0) (fs fun (_ : Fin 0 → E) z => fl L S z) = Pk L S := by
  have mF : Measurable (fl L S) := (continuous_flow_right (fld_lip h) S).measurable
  ext1 x
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [kn_apply (Y := fun (_ : Fin 0 → E) z => fl L S z) (noise E 0) (mF.comp measurable_fst) hf x]
  simp only [lintegral_const, measure_univ, mul_one]
  exact (lintegral_ker (F := fend (fld (scr L)) S) (measurable_fst.comp mF) hf x).symm

/-- The factor of the scores is close to one for small steps. -/
theorem factor {S X a₀ : ℝ} (S0 : 0 < S) (X0 : 0 ≤ X) (a00 : 0 < a₀) : ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ χ : ℝ, |χ| ≤ X → |1 + χ * (S / K) ^ 2 - 1| ≤ a₀ := by
  obtain ⟨K₁, h₁⟩ := exists_nat_ge (S * (X / a₀ + 1))
  refine ⟨K₁, fun K hK χ hχ => ?_⟩
  have q1 : 1 ≤ X / a₀ + 1 := by have : 0 ≤ X / a₀ := by positivity
                                 linarith
  have k1 : S * (X / a₀ + 1) ≤ K := h₁.trans (by exact_mod_cast hK)
  have k0 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) k1
  have r0 : 0 ≤ S / K := by positivity
  have r1 : S / K * (X / a₀ + 1) ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one k0]; exact k1
  have r2 : S / K ≤ 1 := by nlinarith
  have r3 : S / K * X ≤ a₀ := by
    have : S / K * (X / a₀ + 1) * a₀ = S / K * X + S / K * a₀ := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right r1 a00.le, mul_nonneg r0 a00.le]
  rw [show 1 + χ * (S / K) ^ 2 - 1 = χ * (S / K) ^ 2 by ring, abs_mul, abs_of_nonneg (sq_nonneg (S / K))]
  calc |χ| * (S / K) ^ 2 ≤ X * (S / K) ^ 2 := mul_le_mul_of_nonneg_right hχ (sq_nonneg _)
    _ = S / K * (S / K * X) := by ring
    _ ≤ 1 * a₀ := mul_le_mul r2 r3 (by positivity) zero_le_one
    _ = a₀ := one_mul _

/-- **`lem:s-minor`.** There are `n ≥ 1`, `K₀` and a measure `ν ≠ 0` that lies below the distribution after `n` trajectories from every start `|x| ≤ r`, for all
`K ≥ K₀`, all noise levels with the bounds `sb`, `Ls`, `Gs` and all `|χ| ≤ X`, and also for the chain with exact trajectories. -/
theorem common_part (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S sb Ls Gs X : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs)
    (X0 : 0 ≤ X) (r : ℝ) : ∃ (n K₀ : ℕ) (ν : Measure E), 1 ≤ n ∧ ν ≠ 0 ∧
      (∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ χ : ℝ, |χ| ≤ X → ∀ x, ‖x‖ ≤ r →
        ν ≤ (ker ((unif E).prod (noise E K)) (nF (scr L) sg (1 + χ * (S / K) ^ 2) (DKD 1) S K) ^ n) x) ∧
      ∀ x, ‖x‖ ≤ r → ν ≤ (Pk L S ^ n) x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hF := fld_lip h
  have hl := pos_DKD
  have hd := DKD_sums.1
  have pth : ∀ z, ‖(fl L S z).1 - z.1‖ ≤ S := fun z => (disp_flow hF S z).trans (by rw [abs_of_pos S0])
  obtain ⟨R₀, R00, dob⟩ := one_measure.{u} (continuous_flow_right hF S) (flow_flip_flow hF S) S0.le pth (far_all h hD S0)
  obtain ⟨C, C1, -, HN⟩ := word_good h hD hl hd (R := R₀) (S := S) R00 S0.le sb0 Ls0 Gs0
  obtain ⟨C', C1', HF⟩ := flow_reg h hD R00 S0.le
  have regF : ZigNoise.Reg (fl L S) R₀ (max C C') := reg_mono (HF S S0.le le_rfl) (le_max_right _ _)
  obtain ⟨δ₂, δ20, dob⟩ := dob (max C C') (le_max_of_le_left (by linarith)) regF
  obtain ⟨n, R₁, δ₁, n1, R10, δ10, dob⟩ := dob r
  obtain ⟨y₀, r', α₁, r'0, α0, dob⟩ := dob (1 / 4) (by norm_num)
  have g1 : ENNReal.ofReal (1 / 4) ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  obtain ⟨a₀, K₃, a00, a01, k3, nf⟩ := word_near h hD hl hd DKD_sums.2 (R := max R₀ R₁) (S := S) (δ := min δ₁ δ₂ / 2) (le_max_of_le_left R00) S0 (by positivity)
  obtain ⟨C₀, C01, -, HN'⟩ := word_good h hD hl hd (R := R₁) (S := S) R10 S0.le sb0 Ls0 Gs0
  obtain ⟨K₄, k4, HN⟩ := HN (min δ₁ δ₂ / 2) (by positivity)
  obtain ⟨K₅, k5, HN'⟩ := HN' (min δ₁ δ₂ / 2) (by positivity)
  obtain ⟨K₁, fac⟩ := factor S0 X0 a00
  refine ⟨n, max (max K₁ K₃) (max K₄ K₅), α₁ • (volume : Measure E).restrict (Metric.closedBall y₀ r'), n1, fun e => ?_, fun K hK sg hsg χ hχ => ?_, ?_⟩
  · have e1 := congrArg (fun μ : Measure E => μ univ) e
    simp only [_root_.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply, mul_eq_zero] at e1
    exact e1.elim α0 (Metric.measure_closedBall_pos _ _ r'0).ne'
  · have hK1 : K₁ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
    have hK3 : K₃ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
    have hK4 : K₄ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
    have hK5 : K₅ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
    have K0 : 0 < K := k3.trans hK3
    have ha := fac K hK1 χ hχ
    generalize 1 + χ * (S / K) ^ 2 = a at ha ⊢
    have a12 := abs_le.mp (ha.trans a01)
    have a0 : 0 ≤ a := by linarith [a12.1]
    have a2 : a ≤ 2 := by linarith [a12.2]
    obtain ⟨G, mG, pG, hG⟩ := HN K hK4 sg hsg a a0 a2 K K0 le_rfl
    obtain ⟨G', mG', pG', hG'⟩ := HN' K hK5 sg hsg a a0 a2 K K0 le_rfl
    have nf := nf K hK3 sg a ha
    have dd := min_le_left δ₁ δ₂
    have dd' := min_le_right δ₁ δ₂
    exact dob (Fin K → E) (noise E K) (Wn L sg a (DKD 1) (S / K)) G' G (meas_Wn h hsg.lev.meas a (DKD 1) (S / K) K) pG' mG pG
      (fun ω hω z hz => by
        have x1 := (le_add_of_nonneg_right (norm_nonneg _)).trans ((hG' ω hω).2 z hz)
        have x2 := nf z (hz.trans (le_max_right _ _))
        refine (norm_sub_le_norm_sub_add_norm_sub _ (Wn L sg a (DKD 1) (S / K) (fun _ : Fin K => 0) z).1 _).trans ((add_le_add x1 x2).trans (by linarith)))
      (fun ω hω => by
        obtain ⟨b1, b2⟩ := hG ω hω
        refine ⟨reg_mono b1 (le_max_left _ _), fun z hz => ?_⟩
        have x1 := (le_add_of_nonneg_right (norm_nonneg _)).trans (b2 z hz)
        have x2 := nf z (hz.trans (le_max_left _ _))
        refine (norm_sub_le_norm_sub_add_norm_sub _ (Wn L sg a (DKD 1) (S / K) (fun _ : Fin K => 0) z).1 _).trans ((add_le_add x1 x2).trans (by linarith)))
  · have zz : ∀ (z : Phase E) (δ : ℝ), 0 ≤ δ → ‖(fl L S z).1 - (flow (fld (scr L)) S z).1‖ ≤ δ := fun z δ hδ => by
      change ‖(fl L S z).1 - (fl L S z).1‖ ≤ δ
      rw [sub_self, norm_zero]; exact hδ
    have k := dob (Fin 0 → E) (noise E 0) (fun _ z => fl L S z) univ univ ((continuous_flow_right hF S).measurable.comp measurable_fst)
      (by rw [measure_univ]; exact g1) MeasurableSet.univ (by rw [measure_univ]; exact g1) (fun _ _ z _ => zz z δ₁ δ10.le)
      (fun _ _ => ⟨regF, fun z _ => zz z δ₂ δ20.le⟩)
    rwa [exact_kernel h S] at k

/-- **The standard normal distribution** satisfies the hypotheses in every dimension `D ≥ 2`, with every constant noise level `|σ| ≤ 1` and the length `S = 1`. -/
theorem normal (hD : 2 ≤ Module.finrank ℝ E) (r : ℝ) : ∃ (n K₀ : ℕ) (ν : Measure E), 1 ≤ n ∧ ν ≠ 0 ∧ ∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ 1 → ∀ x, ‖x‖ ≤ r →
      ν ≤ (ker ((unif E).prod (noise E K)) (nF (scr GaussianStart.L0) (fun _ => σ) (1 + 0 * (1 / K) ^ 2) (DKD 1) 1 K) ^ n) x := by
  obtain ⟨n, K₀, ν, n1, ν0, H, -⟩ := common_part (E := E) BiasGauss.tame_L0 hD (S := 1) (sb := 1) (Ls := 0) (Gs := 0) (X := 0) one_pos zero_le_one le_rfl le_rfl le_rfl r
  exact ⟨n, K₀, ν, n1, ν0, fun K hK σ hσ => H K hK _ (lev2_const hσ) 0 (by simp)⟩

end RTS.CommonPartOfChain
