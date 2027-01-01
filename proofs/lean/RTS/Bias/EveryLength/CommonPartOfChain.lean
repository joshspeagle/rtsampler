import RTS.Bias.EveryLength.CompositionTrajectories
import RTS.Bias.RadialTargets.CleanBiasGaussian
/-!
# A common part for the positions of the noisy sampler and of the refreshed motion

Paper on constant speed, Online Appendix 1, `lem:s-minor`. The chain `𝒬` is the chain of the positions after trajectories of `K` steps with a refresh of the
direction before each trajectory. A step has the length `S/K` along the path and uses the scores `(1 + χ (S/K)²)(s(y) + ς(y) ζ)`. The chain `𝒫` uses the exact
motion over the length `S` (`BiasErgodic.Pk`).

* `one_measure`: random maps that are close to a map `φ` with a fixed probability have a common part after `n` trajectories, and one measure serves all of them. It
  is a multiple of the volume on a closed ball.
* `Near`: with probability at least `g` a random map is smooth with the constant `C` and within `δ` of the exact motion, on the ball of radius `R`.
* `common_near`: one measure lies below the distribution after `n` trajectories for every random map that is near the motion on two balls, and for the motion.
* `erg_ball`, `erg_near_flow`: with the same drift condition all these chains are geometrically ergodic with the same constants. The proofs of geometric ergodicity
  at every trajectory length use this statement, so each of them only has to show that its trajectories are near the motion on one ball at a time.
* `word_close`: the trajectories of a composition with nonnegative arcs are near the motion with probability at least `1/4`.
* `common_part`: for every `r` there are a number `n ≥ 1`, a number `K₀` and a measure `ν ≠ 0` that lies below the distribution of the position after `n` trajectories
  from every start `|x| ≤ r`, for all `K ≥ K₀`, all noise levels `ς` with common bounds and all `|χ| ≤ X`. The same measure serves the chain `𝒫`.
* `normal`: the statement for the standard normal distribution, which shows that the hypotheses can hold.

The access to distant points and the two trajectories that cover an open set are `ClasNear.far_all`.
-/
open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.CommonPartOfChain

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift
  BiasRadial BiasErgodic BiasGauss BiasPot GapErg GapSteer GapNoise GapNoisePath GapNoiseDoeblin ZigRev ZigSec ZigNoise ZigErg ClasDoeb ClasNear ClasWord

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem reg_mono {F : Phase E → Phase E} {R C C' : ℝ} (H : Reg F R C) (hC : C ≤ C') : Reg F R C' :=
  ⟨fun z z' hz hz' => (H.lip z z' hz hz').trans (mul_le_mul_of_nonneg_right hC (by positivity)),
    fun lm l0 z₀ z₁ z₂ h0 h1 h2 => (H.sd lm l0 z₀ z₁ z₂ h0 h1 h2).trans (mul_le_mul_of_nonneg_right hC (Ph_nonneg l0 _ _ _))⟩

/-- The factor of the scores is close to one for small steps. -/
theorem factor (S : ℝ) {X a₀ : ℝ} (a00 : 0 < a₀) : ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ χ : ℝ, |χ| ≤ X → |1 + χ * (S / K) ^ 2 - 1| ≤ a₀ := by
  have lim : Tendsto (fun K : ℕ => X * (S / K) ^ 2) atTop (𝓝 (X * 0 ^ 2)) := ((tendsto_const_div_atTop_nhds_zero_nat S).pow 2).const_mul X
  rw [zero_pow two_ne_zero, mul_zero] at lim
  obtain ⟨K₁, H⟩ := eventually_atTop.mp (lim.eventually (ge_mem_nhds a00))
  refine ⟨K₁, fun K hK χ hχ => ?_⟩
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg (S / (K : ℝ)))]
  exact (mul_le_mul_of_nonneg_right hχ (sq_nonneg _)).trans (H K hK)

variable [FiniteDimensional ℝ E]

/-- **The random map `Y` is near the flow** at time `T` on the ball of radius `R`. With probability at least `g` its first and second differences have the
constant `C` there, and its positions are within `δ` of those of the flow. -/
def Near (L : E → ℝ) (T R C δ g : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → Phase E → Phase E) : Prop :=
  ∃ G : Set Ω, MeasurableSet G ∧ ENNReal.ofReal g ≤ P G ∧ ∀ ω ∈ G, Reg (Y ω) R C ∧ ∀ z : Phase E, ‖z.1‖ ≤ R → ‖(Y ω z).1 - (fl L T z).1‖ ≤ δ

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-! ### One measure for all random maps -/

section measure

open ClasReach ClasVisit NoisyStep ClasSlice ClasPair ClasLocal

/-- A measure other than zero has a positive lower bound of its mass that is a real number. -/
theorem mass {X : Type*} [MeasurableSpace X] {ν : Measure X} (h : ν ≠ 0) : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ ν univ := by
  obtain ⟨ε, -, e1, e2⟩ := ENNReal.lt_iff_exists_real_btwn.mp (Measure.measure_univ_pos.mpr h)
  exact ⟨ε, ENNReal.ofReal_pos.mp e1, e2.le⟩

theorem ball_ne (y : E) {ρ : ℝ} (hρ : 0 < ρ) {α : ℝ≥0∞} (hα : α ≠ 0) : α • (volume : Measure E).restrict (closedBall y ρ) ≠ 0 := fun e => by
  have e1 := congrArg (fun μ : Measure E => μ univ) e
  simp only [_root_.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply, mul_eq_zero] at e1
  exact e1.elim hα (measure_closedBall_pos _ _ hρ).ne'

/-- **One measure below all chains near `φ`.** Every point is connected to a point where two trajectories cover an open set. Then there are `n`, a ball and a factor
`α₁ ≠ 0` such that `α₁` times the volume on this ball lies below the distribution after `n` trajectories from every start `|x| ≤ r`. They serve every random map `Y`
that is close to `φ` on the events `G₁` and `G₂` with probability at least `g`. -/
theorem one_measure {φ : Phase E → Phase E} {S : ℝ} (cφ : Continuous φ) (rev : ∀ z, φ (Sampler.flip (φ z)) = Sampler.flip z)
    (S0 : 0 ≤ S) (path : ∀ z, ‖(φ z).1 - z.1‖ ≤ S)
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

/-! ### Chains near the flow -/

/-- The chain with exact trajectories as the operator of a random map that does not depend on chance. -/
theorem exact_kernel (h : Tame L m b M Γ γ) (S : ℝ) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    kn P (fs fun (_ : Ω) z => fl L S z) = Pk L S := by
  have mF : Measurable (fl L S) := (continuous_flow_right (fld_lip h) S).measurable
  ext1 x
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [kn_lint (meas_fs (Y := fun (_ : Ω) z => fl L S z) (mF.comp measurable_fst)) hf x]
  change ∫⁻ _, (∫⁻ u, f (fl L S (x, u)).1 ∂unif E) ∂P = _
  rw [lintegral_const, measure_univ, mul_one]
  exact (lintegral_ker (F := fend (fld (scr L)) S) (measurable_fst.comp mF) hf x).symm

/-- **One common part for all chains near the flow.** The constant `C R` of smoothness may depend on the radius. There are `n`, two radii and a distance `δ`
such that, for all probabilities `g₀`, `g₁`, one measure lies below the distribution after `n` trajectories from every start `|x| ≤ r`, for every random map
that is near the flow on both balls, and for exact trajectories. -/
theorem common_near (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {T : ℝ} (T0 : 0 < T) (C : ℝ → ℝ) (r : ℝ) :
    ∃ (n : ℕ) (R₀ R₁ δ : ℝ), 1 ≤ n ∧ 0 ≤ R₀ ∧ 0 ≤ R₁ ∧ 0 < δ ∧ ∀ g₀ g₁ : ℝ, 0 < g₀ → 0 < g₁ →
      ∃ ν : Measure E, ν ≠ 0 ∧ (∀ x, ‖x‖ ≤ r → ν ≤ (Pk L T ^ n) x) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → Phase E → Phase E), (Measurable fun p : Phase E × Ω => Y p.2 p.1) →
        Near L T R₀ (C R₀) δ g₀ P Y → Near L T R₁ (C R₁) δ g₁ P Y → ∀ x, ‖x‖ ≤ r → ν ≤ (kn P (fs Y) ^ n) x := by
  have hF := fld_lip h
  have cF := continuous_flow_right hF T
  have pth : ∀ z, ‖(fl L T z).1 - z.1‖ ≤ T := fun z => (disp_flow hF T z).trans (by rw [abs_of_pos T0])
  obtain ⟨R₀, R00, dob⟩ := one_measure.{u} (φ := fl L T) cF (flow_flip_flow hF T) T0.le pth (far_all h hD T0)
  obtain ⟨C', C1', HF⟩ := flow_reg h hD R00 T0.le
  have regF : Reg (fl L T) R₀ (max (C R₀) C') := reg_mono (HF T T0.le le_rfl) (le_max_right _ _)
  obtain ⟨δ₂, δ20, dob⟩ := dob _ (le_max_of_le_right (by linarith)) regF
  obtain ⟨n, R₁, δ₁, n1, R10, δ10, dob⟩ := dob r
  refine ⟨n, R₀, R₁, min δ₁ δ₂, n1, R00, R10, lt_min δ10 δ20, fun g₀ g₁ g0 g1 => ?_⟩
  obtain ⟨y₀, r', α₁, r'0, α0, dob⟩ := dob (min (min g₀ g₁) 1) (by positivity)
  have low₀ := ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_left _ _) : min (min g₀ g₁) 1 ≤ g₀)
  have low₁ := ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_right _ _) : min (min g₀ g₁) 1 ≤ g₁)
  refine ⟨α₁ • (volume : Measure E).restrict (closedBall y₀ r'), ball_ne y₀ r'0 α0, ?_, fun Ω _ P _ Y mY ⟨G, mG, pG, hG⟩ ⟨G', _, pG', hG'⟩ =>
    dob Ω P Y G' G mY (low₁.trans pG') mG (low₀.trans pG) (fun ω hω z hz => ((hG' ω hω).2 z hz).trans (min_le_left _ _))
      fun ω hω => ⟨reg_mono (hG ω hω).1 (le_max_left _ _), fun z hz => ((hG ω hω).2 z hz).trans (min_le_right _ _)⟩⟩
  have p1 : ENNReal.ofReal (min (min g₀ g₁) 1) ≤ dirac PUnit.unit univ := by rw [measure_univ]; exact ENNReal.ofReal_le_one.mpr (min_le_right _ _)
  rw [← exact_kernel h T (dirac (PUnit.unit : PUnit.{u + 1}))]
  exact dob PUnit _ (fun _ z => fl L T z) univ univ (cF.measurable.comp measurable_fst) p1 MeasurableSet.univ p1
    (fun _ _ z _ => by rw [sub_self, norm_zero]; exact δ10.le) fun _ _ => ⟨regF, fun z _ => by rw [sub_self, norm_zero]; exact δ20.le⟩

/-- **Geometric ergodicity from a drift condition and a common part** on a ball whose radius depends on the drift condition. -/
theorem erg_ball {q K₁ lam : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (k1 : 0 < K₁) (l0 : 0 < lam) : ∃ r : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ ν : Measure E, ν ≠ 0 → ∃ C ρ : ℝ,
    ∀ (Q : Kernel E E) [IsMarkovKernel Q], Drift Q (wt lam) q K₁ → (∀ x, ‖x‖ ≤ r → ν ≤ (Q ^ n) x) → ∃ μ, Erg Q (wt lam) C ρ (K₁ / (1 - q)) μ := by
  obtain ⟨R, r, hR, -, hr⟩ := radius (E := E) q1 k1 l0
  refine ⟨r, fun n n1 ν ν0 => ?_⟩
  obtain ⟨ε, ε0, e1⟩ := mass ν0
  obtain ⟨C, ρ, e⟩ := erg_of (X := E) q0 q1 k1 ε0 n1 hR
  exact ⟨C, ρ, fun Q _ D hν => e Q _ D ⟨ν, e1, fun z hz => hν z (hr z hz)⟩⟩

/-- **Geometric ergodicity of all chains near the flow** that satisfy the same drift condition, with the same constants. -/
theorem erg_near_flow (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {T q K₁ lam : ℝ} (T0 : 0 < T) (q0 : 0 ≤ q) (q1 : q < 1) (k1 : 0 < K₁)
    (l0 : 0 < lam) (C : ℝ → ℝ) :
    ∃ R₀ R₁ δ : ℝ, 0 ≤ R₀ ∧ 0 ≤ R₁ ∧ 0 < δ ∧ ∀ g₀ g₁ : ℝ, 0 < g₀ → 0 < g₁ → ∃ C' ρ : ℝ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → Phase E → Phase E), (Measurable fun p : Phase E × Ω => Y p.2 p.1) →
        Near L T R₀ (C R₀) δ g₀ P Y → Near L T R₁ (C R₁) δ g₁ P Y → Drift (kn P (fs Y)) (wt lam) q K₁ →
          ∃ μ, Erg (kn P (fs Y)) (wt lam) C' ρ (K₁ / (1 - q)) μ := by
  obtain ⟨r, e⟩ := erg_ball (E := E) q0 q1 k1 l0
  obtain ⟨n, R₀, R₁, δ, n1, R00, R10, δ0, dob⟩ := common_near h hD T0 C r
  refine ⟨R₀, R₁, δ, R00, R10, δ0, fun g₀ g₁ g0 g1 => ?_⟩
  obtain ⟨ν, ν0, -, dob⟩ := dob g₀ g₁ g0 g1
  obtain ⟨C', ρ, e⟩ := e n n1 ν ν0
  refine ⟨C', ρ, fun Ω _ P _ Y mY h0 h1 D => ?_⟩
  have : IsMarkovKernel (kn P (fs Y)) := markov_ker (meas_fs mY)
  exact e _ D (dob Ω P Y mY h0 h1)

/-! ### The two chains of the paper -/

/-- **Noisy trajectories are near the flow** on every ball, with probability at least `1/4`, if there are many steps and the factor of the scores is close to
one. -/
theorem word_close (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Pos l) (hd : dsum l = 1) (hk : ksum l = 1)
    {R S sb Ls Gs : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (R0 : 0 ≤ R) :
    ∃ C, ∀ δ, 0 < δ → ∃ (a₀ : ℝ) (K₀ : ℕ), 0 < a₀ ∧ a₀ ≤ 1 / 2 ∧ ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, |a - 1| ≤ a₀ →
      Near L S R C δ (1 / 4) (noise E K) (Wn L sg a l (S / K)) := by
  obtain ⟨C, -, -, HN⟩ := word_good h hD hl hd (R := R) (S := S) R0 S0.le sb0 Ls0 Gs0
  refine ⟨C, fun δ δ0 => ?_⟩
  obtain ⟨a₀, K₁, a00, a01, k1, nf⟩ := word_near h hD hl hd hk (R := R) (S := S) (δ := δ / 2) R0 S0 (by positivity)
  obtain ⟨K₂, -, HN⟩ := HN (δ / 2) (by positivity)
  refine ⟨a₀, max K₁ K₂, a00, a01, fun K hK sg hsg a ha => ?_⟩
  obtain ⟨hK1, hK2⟩ := max_le_iff.mp hK
  have a1 := abs_le.mp (ha.trans a01)
  obtain ⟨G, mG, pG, hG⟩ := HN K hK2 sg hsg a (by linarith [a1.1]) (by linarith [a1.2]) K (k1.trans hK1) le_rfl
  refine ⟨G, mG, pG, fun ω hω => ⟨(hG ω hω).1, fun z hz => ?_⟩⟩
  have x1 := (le_add_of_nonneg_right (norm_nonneg _)).trans ((hG ω hω).2 z hz)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add x1 (nf K hK1 sg a ha z hz)).trans (by linarith))

omit [Nontrivial E] in
/-- **`lem:s-minor`.** There are `n ≥ 1`, `K₀` and a measure `ν ≠ 0` that lies below the distribution after `n` trajectories from every start `|x| ≤ r`, for all
`K ≥ K₀`, all noise levels with the bounds `sb`, `Ls`, `Gs` and all `|χ| ≤ X`, and also for the chain with exact trajectories. -/
theorem common_part (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S sb Ls Gs X : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs)
    (X0 : 0 ≤ X) (r : ℝ) : ∃ (n K₀ : ℕ) (ν : Measure E), 1 ≤ n ∧ ν ≠ 0 ∧
      (∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ χ : ℝ, |χ| ≤ X → ∀ x, ‖x‖ ≤ r →
        ν ≤ (ker ((unif E).prod (noise E K)) (nF (scr L) sg (1 + χ * (S / K) ^ 2) (DKD 1) S K) ^ n) x) ∧
      ∀ x, ‖x‖ ≤ r → ν ≤ (Pk L S ^ n) x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  choose! C hC using fun R (R0 : 0 ≤ R) => word_close h hD pos_DKD DKD_sums.1 DKD_sums.2 S0 sb0 Ls0 Gs0 R0
  obtain ⟨n, R₀, R₁, δ, n1, R00, R10, δ0, H⟩ := common_near h hD S0 C r
  obtain ⟨ν, ν0, Hf, H⟩ := H (1 / 4) (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨a₁, K₃, a10, -, N₀⟩ := hC R₀ R00 δ δ0
  obtain ⟨a₂, K₄, a20, -, N₁⟩ := hC R₁ R10 δ δ0
  obtain ⟨K₁, fac⟩ := factor (X := X) S (lt_min a10 a20)
  refine ⟨n, max K₁ (max K₃ K₄), ν, n1, ν0, fun K hK sg hsg χ hχ => ?_, Hf⟩
  obtain ⟨hK1, hK3, hK4⟩ : K₁ ≤ K ∧ K₃ ≤ K ∧ K₄ ≤ K := by simpa using hK
  obtain ⟨ha1, ha2⟩ := le_min_iff.mp (fac K hK1 χ hχ)
  exact H (Fin K → E) (noise E K) (Wn L sg _ (DKD 1) (S / K)) (meas_Wn h hsg.lev.meas _ (DKD 1) (S / K) K) (N₀ K hK3 sg hsg _ ha1) (N₁ K hK4 sg hsg _ ha2)

omit [Nontrivial E] in
/-- **The standard normal distribution** satisfies the hypotheses in every dimension `D ≥ 2`, with every constant noise level `|σ| ≤ 1` and the length `S = 1`. -/
theorem normal (hD : 2 ≤ Module.finrank ℝ E) (r : ℝ) : ∃ (n K₀ : ℕ) (ν : Measure E), 1 ≤ n ∧ ν ≠ 0 ∧ ∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ 1 → ∀ x, ‖x‖ ≤ r →
      ν ≤ (ker ((unif E).prod (noise E K)) (nF (scr GaussianStart.L0) (fun _ => σ) (1 + 0 * (1 / K) ^ 2) (DKD 1) 1 K) ^ n) x := by
  obtain ⟨n, K₀, ν, n1, ν0, H, -⟩ := common_part (E := E) BiasGauss.tame_L0 hD (S := 1) (sb := 1) (Ls := 0) (Gs := 0) (X := 0) one_pos zero_le_one le_rfl le_rfl le_rfl r
  exact ⟨n, K₀, ν, n1, ν0, fun K hK σ hσ => H K hK _ (lev2_const hσ) 0 (by simp)⟩

end RTS.CommonPartOfChain
