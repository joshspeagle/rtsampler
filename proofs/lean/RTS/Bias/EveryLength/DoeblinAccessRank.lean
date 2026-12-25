import RTS.Bias.EveryLength.VisitOpenSets
import RTS.Bias.EveryLength.TwoTrajectoriesCommonPart

/-!
# A Doeblin condition from access and full rank (paper: `thm:every-length`, common part)

If every point can be connected by trajectories of `φ` to a point of full rank, then some even number of steps has a common part for all starts in a ball, for every chain whose random
maps are close to `φ` with a fixed positive probability (`doeblin_fix`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ClasDoeb

open Sampler ClasReach ClasVisit NoisyStep BiasKernel GapNoiseDoeblin ZigRev ZigNoise ZigSec ClasSlice ClasPair ClasLocal

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two trajectories from a point of full rank cover an open set. -/
theorem full_open [Nontrivial E] {φ : Phase E → Phase E} {x₀ : E} {e₁ e₂ : Dir E} {P₁ P₂ : E →L[ℝ] E} {Λ : E ≃L[ℝ] E} {ρ κ : ℝ} (H : Full φ x₀ e₁ e₂ P₁ P₂ Λ ρ κ) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧ ∀ w ∈ W, Two φ x₀ w := by
  obtain ⟨G, hG⟩ : ∃ G : E → E, G = Gm φ φ e₁ e₂ P₁ P₂ x₀ 0 0 := ⟨_, rfl⟩
  have ap : ApproximatesLinearOn G (Λ : E →L[ℝ] E) (closedBall 0 ρ) ⟨κ, H.κ0⟩ := fun a ha a' ha' => by
    rw [hG]; exact H.lin a (mem_closedBall_zero_iff.mp ha) a' (mem_closedBall_zero_iff.mp ha')
  have sj := ap.surjOn_closedBall_of_nonlinearRightInverse Λ.toNonlinearRightInverse H.ρ0.le subset_rfl
  have nn : ((Λ.toNonlinearRightInverse.nnnorm : ℝ≥0) : ℝ) = ‖(Λ.symm : E →L[ℝ] E)‖ := rfl
  rw [nn] at sj
  have n0 : 0 < ‖(Λ.symm : E →L[ℝ] E)‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have : Λ.symm v = 0 := by have := congrArg (fun f : E →L[ℝ] E => f v) h; simpa using this
    exact hv (by simpa using this)
  have κn : κ < ‖(Λ.symm : E →L[ℝ] E)‖⁻¹ := by rw [← one_div, lt_div_iff₀ n0]; exact H.κ1
  have r0 : 0 < (‖(Λ.symm : E →L[ℝ] E)‖⁻¹ - κ) * ρ := mul_pos (by linarith) H.ρ0
  refine ⟨ball (G 0) ((‖(Λ.symm : E →L[ℝ] E)‖⁻¹ - κ) * ρ), isOpen_ball, ⟨G 0, mem_ball_self r0⟩, fun w hw => ?_⟩
  obtain ⟨a, -, ha⟩ := sj (ball_subset_closedBall hw)
  rw [hG] at ha
  exact ⟨_, _, ha⟩

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **The Doeblin condition.** The event `G₁` is used for the first steps, which lead to a point of full rank, and the event `G₂` for the last two steps. The constants depend only on
`φ`, on the radius `r`, on the constant `C` of the second differences and, for `ε` only, on the probability `g`. -/
theorem doeblin_fix {φ : Phase E → Phase E} {S : ℝ} (cφ : Continuous φ) (rev : ∀ z, φ (Sampler.flip (φ z)) = Sampler.flip z) (S0 : 0 ≤ S) (path : ∀ z, ‖(φ z).1 - z.1‖ ≤ S)
    (far : ∀ y, ∃ y', Relation.ReflTransGen (Two φ) y y' ∧ ∃ (e₁ e₂ : Dir E) (P₁ P₂ : E →L[ℝ] E) (Λ : E ≃L[ℝ] E) (ρ κ : ℝ), Full φ y' e₁ e₂ P₁ P₂ Λ ρ κ)
    : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ C : ℝ, 0 ≤ C → Reg φ R₀ C → ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ r : ℝ, ∃ (n : ℕ) (R₁ δ₁ : ℝ), 1 ≤ n ∧ 0 ≤ R₁ ∧ 0 < δ₁ ∧ ∀ g : ℝ, 0 < g → ∃ ε : ℝ, 0 < ε ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → Phase E → Phase E) (G₁ G₂ : Set Ω),
        (Measurable fun p : Phase E × Ω => Y p.2 p.1) → ENNReal.ofReal g ≤ P G₁ → MeasurableSet G₂ → ENNReal.ofReal g ≤ P G₂ →
          (∀ ω ∈ G₁, ∀ z : Phase E, ‖z.1‖ ≤ R₁ → ‖(Y ω z).1 - (φ z).1‖ ≤ δ₁) →
            (∀ ω ∈ G₂, Reg (Y ω) R₀ C ∧ ∀ z : Phase E, ‖z.1‖ ≤ R₀ → ‖(Y ω z).1 - (φ z).1‖ ≤ δ₂) →
              ∃ η : Measure E, ENNReal.ofReal ε ≤ η univ ∧ ∀ x, ‖x‖ ≤ r → η ≤ (kn P (fs Y) ^ n) x := by
  obtain ⟨x₀, -, e₁, e₂, P₁, P₂, Λ, ρ, κ, H⟩ := far 0
  have far' : ∀ y, ∃ y', Relation.ReflTransGen (Two φ) y y' ∧ ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧ ∀ w ∈ W, Two φ y' w := fun y => by
    obtain ⟨y', h1, _, _, _, _, _, _, _, h2⟩ := far y
    exact ⟨y', h1, full_open h2⟩
  refine ⟨‖x₀‖ + S + 2, by positivity, fun C C0 hφ => ?_⟩
  obtain ⟨δ₂, r', y₀, δ20, r'0, loc⟩ := local_low C0 hφ S0 path le_rfl H
  refine ⟨δ₂, δ20, fun r => ?_⟩
  haveI : Nonempty (Dir E) := ⟨e₁⟩
  have oV : IsOpen (ball x₀ δ₂) := isOpen_ball
  obtain ⟨k, hk⟩ := access_compact cφ rev far' oV ⟨x₀, mem_ball_self δ20⟩ (isCompact_closedBall (0 : E) r)
  rw [hit_go] at hk
  obtain ⟨R₁, δ₁, δ10, vis⟩ := visit cφ oV (2 * k) (isCompact_closedBall (0 : E) r) hk
  refine ⟨2 * k + 2, max R₁ 0, δ₁, by omega, le_max_right _ _, δ10, fun g g0 => ?_⟩
  obtain ⟨m, m0, loc⟩ := loc g g0
  obtain ⟨ε', ε0, vis⟩ := vis g g0
  obtain ⟨t, ht⟩ : ∃ t, t = ENNReal.ofReal ε' * m * volume (closedBall y₀ r') := ⟨_, rfl⟩
  have t0 : 0 < t := by
    rw [ht]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr ε0).ne' m0) (measure_closedBall_pos _ _ r'0).ne')
  obtain ⟨ε, -, e1, e2⟩ := ENNReal.lt_iff_exists_real_btwn.mp t0
  refine ⟨ε, ENNReal.ofReal_pos.mp e1, fun Ω _ P _ Y G₁ G₂ mY p1 mG p2 h1 h2 => ?_⟩
  haveI : IsMarkovKernel (kn P (fs Y)) := markov_ker (meas_fs mY)
  have mb : MeasurableSet (closedBall y₀ r') := isClosed_closedBall.measurableSet
  refine ⟨(ENNReal.ofReal ε' * m) • (volume : Measure E).restrict (closedBall y₀ r'), ?_, fun x hx => Measure.le_iff.mpr fun A hA => ?_⟩
  · rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ← ht]; exact e2.le
  · have v := vis Ω P Y G₁ mY p1 (fun ω hω z hz => h1 ω hω z (hz.trans (le_max_left _ _))) x (mem_closedBall_zero_iff.mpr hx)
    rw [Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul, Kernel.pow_add_apply_eq_lintegral _ (2 * k) 2 x hA]
    calc ENNReal.ofReal ε' * m * volume (A ∩ closedBall y₀ r') = m * volume (A ∩ closedBall y₀ r') * ENNReal.ofReal ε' := by ring
      _ ≤ m * volume (A ∩ closedBall y₀ r') * (kn P (fs Y) ^ (2 * k)) x (ball x₀ δ₂) := mul_le_mul' le_rfl v
      _ = ∫⁻ _ in ball x₀ δ₂, m * volume (A ∩ closedBall y₀ r') ∂(kn P (fs Y) ^ (2 * k)) x := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in ball x₀ δ₂, (kn P (fs Y) ^ 2) y A ∂(kn P (fs Y) ^ (2 * k)) x := setLIntegral_mono' oV.measurableSet fun y hy => loc Ω P Y G₂ mY mG p2 h2 y hy A hA
      _ ≤ _ := setLIntegral_le_lintegral _ _

end RTS.ClasDoeb
