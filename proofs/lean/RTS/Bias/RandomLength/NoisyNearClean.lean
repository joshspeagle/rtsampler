import RTS.Bias.RandomLength.OppositeDirections

/-!
# Noisy trajectories near clean ones, uniformly on bounded sets (paper: `prop:random-length`)

* `Lev2`: noise levels that are bounded, with a bounded and Lipschitz gradient.
* `noisy_reg`: on the event that the noise vectors have a bounded mean size, the first and the second differences of a noisy trajectory are bounded by a constant that does not depend on
  the number of steps.
* `good_steps`: with probability at least `1/4` a noisy trajectory also is close to the clean one, uniformly on a ball. At a fixed start this is the bound `BiasPath.near_end` in mean
  square, and a finite net with the Lipschitz bounds gives the whole ball.
* `retrace`: the clean trajectory retraces itself after a reversal of the velocity, for every factor of the score.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ZigNoise

open Sampler FlowMap FlowSteps ShadowThm BiasKernel BiasTame BiasRun BiasPath BiasDrift GapSteer GapNoise ZigRev ZigSec ZigLan

universe u

/-! ### Noise levels with a Lipschitz gradient -/

section level

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The noise level is bounded by `sb`, Lipschitz with the constant `Ls`, and its gradient is Lipschitz with the constant `Gs`. -/
structure Lev2 (sg : E → ℝ) (sb Ls Gs : ℝ) : Prop where
  lev : Lev sg sb Ls
  grad : ∃ G : E → E, (∀ x, HasGradientAt sg (G x) x) ∧ ∀ x y, ‖G x - G y‖ ≤ Gs * ‖x - y‖

theorem lev2_const {Sg σ : ℝ} (hσ : |σ| ≤ Sg) : Lev2 (fun _ : E => σ) Sg 0 0 :=
  ⟨lev_const hσ, fun _ => 0, fun x => hasGradientAt_const x σ, fun x y => by simp⟩

theorem lev2_mul {g : E → ℝ} {sb Ls Gs Sg σ : ℝ} (hg : Lev2 g sb Ls Gs) (hσ : |σ| ≤ Sg) : Lev2 (fun x => σ * g x) (Sg * sb) (Sg * Ls) (Sg * Gs) := by
  obtain ⟨G, h1, h2⟩ := hg.grad
  refine ⟨lev_mul hg.lev hσ, fun x => σ • G x, fun x => ?_, fun x y => ?_⟩
  · have h := (hasGradientAt_iff_hasFDerivAt.mp (h1 x)).const_mul σ
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    rw [map_smul]; exact h
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hσ (h2 x y) (norm_nonneg _) ((abs_nonneg _).trans hσ)

/-- Second differences of the noise level. -/
theorem Lev2.dd {sg : E → ℝ} {sb Ls Gs : ℝ} (H : Lev2 sg sb Ls Gs) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) {lm : ℝ} (l0 : 0 ≤ lm) (y₀ y₁ y₂ : E) :
    ‖ZigSec.dd lm (sg y₀) (sg y₁) (sg y₂)‖ ≤ (Ls + Gs) * (‖ZigSec.dd lm y₀ y₁ y₂‖ + (‖y₂ - y₀‖ ^ 2 + lm * ‖y₁ - y₀‖ ^ 2)) := by
  obtain ⟨G, h1, h2⟩ := H.grad
  refine fun_dd (F := sg) (F' := fun y => InnerProductSpace.toDual ℝ E (G y)) convex_univ (fun y _ => hasGradientAt_iff_hasFDerivAt.mp (h1 y)) (fun y _ => ?_) (fun y _ y' _ => ?_) l0
    (mem_univ _) (mem_univ _) (mem_univ _)
  · refine ((hasGradientAt_iff_hasFDerivAt.mp (h1 y)).le_of_lip' Ls0 (.of_forall fun x => ?_)).trans (by linarith)
    rw [Real.norm_eq_abs]; exact H.lev.lip x y
  · rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact (h2 y y').trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- Second differences of the score on a ball. -/
theorem scr_dd (h : Tame L m b M Γ γ) (ρ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ lm : ℝ, 0 ≤ lm → ∀ y₀ y₁ y₂ : E, ‖y₀‖ ≤ ρ → ‖y₁‖ ≤ ρ → ‖y₂‖ ≤ ρ →
    ‖ZigSec.dd lm (scr L y₀) (scr L y₁) (scr L y₂)‖ ≤ C * (‖ZigSec.dd lm y₀ y₁ y₂‖ + (‖y₂ - y₀‖ ^ 2 + lm * ‖y₁ - y₀‖ ^ 2)) := by
  have M0 := h.M0
  have G0 := h.G0
  refine ⟨2 * M + Γ * exp (γ * ρ), by positivity, fun lm l0 y₀ y₁ y₂ h0 h1 h2 => ?_⟩
  have pe : 0 ≤ Γ * exp (γ * ρ) := by positivity
  refine fun_dd (F := scr L) (F' := fun y => -Hess L y) (s := Metric.closedBall 0 ρ) (convex_closedBall _ _) (fun y _ => (h.hasD y).neg) (fun y _ => ?_) (fun y hy y' hy' => ?_) l0
    (mem_closedBall_zero_iff.mpr h0) (mem_closedBall_zero_iff.mpr h1) (mem_closedBall_zero_iff.mpr h2)
  · rw [norm_neg]; linarith [h.hess y]
  · have e : -Hess L y - -Hess L y' = -(Hess L y - Hess L y') := by abel
    rw [e, norm_neg]
    have n0 := norm_nonneg (y - y')
    rcases le_or_gt ‖y - y'‖ 1 with h3 | h3
    · refine (h.third y' y h3).trans (mul_le_mul_of_nonneg_right ?_ n0)
      have : exp (γ * ‖y'‖) ≤ exp (γ * ρ) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy') h.g0)
      have := mul_le_mul_of_nonneg_left this G0
      linarith
    · refine (norm_sub_le _ _).trans ?_
      have k1 : 2 * M ≤ 2 * M * ‖y - y'‖ := le_mul_of_one_le_right (by positivity) h3.le
      have k2 : 0 ≤ Γ * exp (γ * ρ) * ‖y - y'‖ := mul_nonneg pe n0
      linarith [h.hess y, h.hess y']

/-- Second differences of the kick field on a ball. -/
theorem gn_dd (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (ρ : ℝ) {sb Ls Gs : ℝ} (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) : ∃ C, 0 ≤ C ∧ ∀ sg : E → ℝ, Lev2 sg sb Ls Gs →
    ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ ζ : E, ∀ lm : ℝ, 0 ≤ lm → ∀ y₀ y₁ y₂ : E, ‖y₀‖ ≤ ρ → ‖y₁‖ ≤ ρ → ‖y₂‖ ≤ ρ →
      ‖ZigSec.dd lm (gn (scr L) sg a ζ y₀) (gn (scr L) sg a ζ y₁) (gn (scr L) sg a ζ y₂)‖ ≤
        C * (1 + ‖ζ‖) * (‖ZigSec.dd lm y₀ y₁ y₂‖ + (‖y₂ - y₀‖ ^ 2 + lm * ‖y₁ - y₀‖ ^ 2)) := by
  obtain ⟨C, C0, H⟩ := scr_dd h ρ
  refine ⟨2 * (C + (Ls + Gs)), by positivity, fun sg hsg a a0 a2 ζ lm l0 y₀ y₁ y₂ h0 h1 h2 => ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ‖ZigSec.dd lm y₀ y₁ y₂‖ + (‖y₂ - y₀‖ ^ 2 + lm * ‖y₁ - y₀‖ ^ 2) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have z0 := norm_nonneg ζ
  have c0 : 0 ≤ (cod E : ℝ)⁻¹ := by positivity
  have c1 := cod_inv hD
  have ac : |a * (cod E : ℝ)⁻¹| ≤ 2 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have e : ZigSec.dd lm (gn (scr L) sg a ζ y₀) (gn (scr L) sg a ζ y₁) (gn (scr L) sg a ζ y₂) =
      (a * (cod E : ℝ)⁻¹) • (ZigSec.dd lm (scr L y₀) (scr L y₁) (scr L y₂) + ZigSec.dd lm (sg y₀) (sg y₁) (sg y₂) • ζ) := by
    simp only [gn, dd_smul, dd_add]
    congr 2
    simp only [ZigSec.dd, smul_eq_mul]; module
  rw [e, norm_smul, Real.norm_eq_abs, ← hQ]
  have k1 := H lm l0 y₀ y₁ y₂ h0 h1 h2
  have k2 := mul_le_mul_of_nonneg_right (hsg.dd Ls0 Gs0 l0 y₀ y₁ y₂) z0
  rw [← hQ] at k1 k2
  have k3 : ‖ZigSec.dd lm (scr L y₀) (scr L y₁) (scr L y₂) + ZigSec.dd lm (sg y₀) (sg y₁) (sg y₂) • ζ‖ ≤ (C + (Ls + Gs)) * (1 + ‖ζ‖) * Q := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have k4 : 0 ≤ C * ‖ζ‖ * Q := by positivity
    have k5 : 0 ≤ (Ls + Gs) * Q := by positivity
    linarith
  calc _ ≤ 2 * ((C + (Ls + Gs)) * (1 + ‖ζ‖) * Q) := mul_le_mul ac k3 (norm_nonneg _) (by norm_num)
    _ = _ := by ring

end level

/-! ### Bounds for the first and the second differences -/

section reg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bounds for the first and the second differences of a map of phase space on a ball. -/
structure Reg (F : Phase E → Phase E) (R C : ℝ) : Prop where
  lip : ∀ z z' : Phase E, ‖z.1‖ ≤ R → ‖z'.1‖ ≤ R → ‖(F z).1 - (F z').1‖ + ‖((F z).2 : E) - (F z').2‖ ≤ C * (‖z.1 - z'.1‖ + ‖(z.2 : E) - z'.2‖)
  sd : ∀ lm : ℝ, 0 ≤ lm → ∀ z₀ z₁ z₂ : Phase E, ‖z₀.1‖ ≤ R → ‖z₁.1‖ ≤ R → ‖z₂.1‖ ≤ R → Ph lm (F z₀) (F z₁) (F z₂) ≤ C * Ph lm z₀ z₁ z₂

variable {B : Type*}

/-- **A clean trajectory retraces itself.** -/
theorem retrace (g : B → E → E) {T : List Sub} (hT : T.reverse = T) (c : B) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) (z : Phase E) :
    run g (moves T fun _ : Fin k₂ => c) (Sampler.flip (run g (moves T fun _ : Fin k₁ => c) z)) = Sampler.flip (run g (moves T fun _ : Fin (k₁ - k₂) => c) z) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e : moves T (fun _ : Fin (j + k₂) => c) = moves T (fun _ : Fin j => c) ++ moves T (fun _ : Fin k₂ => c) := by
    simp only [moves, List.ofFn_const, List.replicate_add, List.flatMap_append]
  have r : (moves T fun _ : Fin k₂ => c).reverse = moves T fun _ : Fin k₂ => c := (moves_rev hT (fun _ : Fin k₂ => c)).symm
  rw [Nat.add_sub_cancel, e, run_append]
  have := run_reverse g (moves T fun _ : Fin k₂ => c) (run g (moves T fun _ : Fin j => c) z)
  rwa [r] at this

end reg

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The end of `k` steps of size `t` with the noise vectors `ω`. -/
noncomputable def Fn (L : E → ℝ) (sg : E → ℝ) (a t : ℝ) {k : ℕ} (ω : Fin k → E) (z : Phase E) : Phase E := run (gn (scr L) sg a) (moves (DKD t) ω) z

omit [Nontrivial E] in
theorem meas_Fn (h : Tame L m b M Γ γ) {sg : E → ℝ} (mg : Measurable sg) (a t : ℝ) (k : ℕ) : Measurable fun p : Phase E × (Fin k → E) => Fn L sg a t p.2 p.1 :=
  (measurable_moves (meas_gn h.contScr.continuous.measurable mg a) (DKD t) k).1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem darc_one : darc (DKD 1) = 1 ∧ karc (DKD 1) = 1 := by
  constructor <;> simp only [DKD, darc, karc] <;> norm_num

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem path_Fn (sg : E → ℝ) (a : ℝ) {t : ℝ} (t0 : 0 ≤ t) {k : ℕ} (ω : Fin k → E) (z : Phase E) : ‖(Fn L sg a t ω z).1 - z.1‖ ≤ k * t := by
  have := run_disp (g := gn (scr L) sg a) (DKD 1) t0 k ω z
  rwa [darc_one.1, mul_one, ← DKD_scale] at this

omit [Nontrivial E] in
/-- **Bounds for noisy trajectories that contain the number of steps only through the length.** -/
theorem noisy_reg (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R S N sb Ls Gs : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) (N0 : 0 ≤ N) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (Gs0 : 0 ≤ Gs) : ∃ C, 1 ≤ C ∧ ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ t : ℝ, 0 ≤ t → ∀ k : ℕ, k * t ≤ S → ∀ ω : Fin k → E, ∑ i, ‖ω i‖ ≤ N * k →
      Reg (Fn L sg a t ω) R C := by
  obtain ⟨Cg, Cg0, hC⟩ := field_bd h hD (R := R + S) (by positivity) sb0 Ls0
  obtain ⟨Cs, Cs0, hS⟩ := gn_dd h hD (R + S) (sb := sb) Ls0 Gs0
  obtain ⟨c, hc⟩ : ∃ c, c = Cg + Cs := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = S * (1 + 3 * c * (1 + N)) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨exp (12 * X), one_le_exp (by positivity), fun sg hsg a a0 a2 t t0 k hk ω hω => ?_⟩
  have G0 : ∀ ζ : E, 0 ≤ c * (1 + ‖ζ‖) := fun ζ => by positivity
  have F := hC sg hsg.lev.bd hsg.lev.lip a a0 a2
  have le1 : ∀ ζ : E, Cg * (1 + ‖ζ‖) ≤ c * (1 + ‖ζ‖) := fun ζ => mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)
  have le2 : ∀ ζ : E, Cs * (1 + ‖ζ‖) ≤ c * (1 + ‖ζ‖) := fun ζ => mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)
  have f1 : ∀ (ζ : E) y, ‖y‖ ≤ R + S → ‖gn (scr L) sg a ζ y‖ ≤ c * (1 + ‖ζ‖) := fun ζ y hy => ((F ζ).1 y hy).trans (le1 ζ)
  have f2 : ∀ (ζ : E) y y', ‖gn (scr L) sg a ζ y - gn (scr L) sg a ζ y'‖ ≤ c * (1 + ‖ζ‖) * ‖y - y'‖ := fun ζ y y' => ((F ζ).2 y y').trans (mul_le_mul_of_nonneg_right (le1 ζ) (norm_nonneg _))
  obtain ⟨T, hT⟩ : ∃ T, T = moves (DKD t) ω := ⟨_, rfl⟩
  obtain ⟨j1, j2, -⟩ := moves_ex (fun ζ : E => c * (1 + ‖ζ‖)) (fun ζ : E => c * (1 + ‖ζ‖)) (DKD 1) t0 k ω
  rw [← DKD_scale, ← hT] at j1 j2
  rw [darc_one.1, darc_one.2] at j1
  rw [darc_one.1, mul_one] at j2
  have aT : arcs T ≤ S := by rw [j2]; exact hk
  have eT : ex (fun ζ : E => c * (1 + ‖ζ‖)) (fun ζ : E => c * (1 + ‖ζ‖)) T ≤ X := by
    have e : ∑ i, t * (1 + 1 * (2 * (c * (1 + ‖ω i‖)) + c * (1 + ‖ω i‖))) = k * t * (1 + 3 * c) + 3 * c * t * ∑ i, ‖ω i‖ := by
      have e1 : ∀ i : Fin k, t * (1 + 1 * (2 * (c * (1 + ‖ω i‖)) + c * (1 + ‖ω i‖))) = t * (1 + 3 * c) + 3 * c * t * ‖ω i‖ := fun i => by ring
      simp only [e1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
    rw [j1, e, hX]
    have k1 := mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ 3 * c * t)
    have k2 := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 1 + 3 * c)
    have k3 := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 3 * c * N)
    linarith
  have F1 : Fn L sg a t ω = run (gn (scr L) sg a) T := by funext z; rw [hT]; rfl
  rw [F1]
  refine ⟨fun z z' hz hz' => ?_, fun lm l0 z₀ z₁ z₂ h0 h1 h2 => ?_⟩
  · obtain ⟨r1, -, -⟩ := run_dev (g := gn (scr L) sg a) G0 G0 (x₀ := 0) (ρ := R + S) (fun ζ y hy => f1 ζ y (by simpa using hy)) (fun ζ y y' _ _ => f2 ζ y y') T z z'
      (by rw [sub_zero]; linarith) (by rw [sub_zero]; linarith)
    exact r1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity))
  · refine (run_dd (g := gn (scr L) sg a) G0 (ρ := R + S) f1 (fun ζ y y' _ _ => f2 ζ y y') l0 (fun ζ y₀ y₁ y₂ r0 r1 r2 =>
      (hS sg hsg a a0 a2 ζ lm l0 y₀ y₁ y₂ r0 r1 r2).trans (mul_le_mul_of_nonneg_right (le2 ζ) (by positivity))) T z₀ z₁ z₂ (by linarith) (by linarith) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (Ph_nonneg l0 _ _ _)

/-- **With probability at least `1/4` a noisy trajectory is close to the clean one, uniformly on a ball**, and its first and second differences are bounded. The constant `C` does not depend on the distance `e`. -/
theorem good_steps (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R S sb Ls Gs : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) :
    ∃ C, 1 ≤ C ∧ (∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ t : ℝ, 0 ≤ t → ∀ k : ℕ, k * t ≤ S → Reg (Fn L sg a t fun _ : Fin k => 0) R C) ∧
      ∀ e : ℝ, 0 < e → ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ k : ℕ, 0 < k → k ≤ K →
        ∃ Gd : Set (Fin k → E), MeasurableSet Gd ∧ ENNReal.ofReal (1 / 4) ≤ noise E k Gd ∧ ∀ ω ∈ Gd, Reg (Fn L sg a (S / K) ω) R C ∧
          ∀ z : Phase E, ‖z.1‖ ≤ R → ‖(Fn L sg a (S / K) ω z).1 - (Fn L sg a (S / K) (fun _ : Fin k => 0) z).1‖ +
            ‖((Fn L sg a (S / K) ω z).2 : E) - (Fn L sg a (S / K) (fun _ : Fin k => 0) z).2‖ ≤ e := by
  classical
  obtain ⟨N, N0, HN⟩ := good_noise E
  obtain ⟨C, C1, HC⟩ := noisy_reg h hD R0 S0 N0 sb0 Ls0 Gs0
  obtain ⟨Cn, Cn0, Hn⟩ := near_end h hD (DKD 1) (R := R) R0 S0 sb0 Ls0
  have clean : ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ t : ℝ, 0 ≤ t → ∀ k : ℕ, k * t ≤ S → Reg (Fn L sg a t fun _ : Fin k => 0) R C :=
    fun sg hsg a a0 a2 t t0 k hk => HC sg hsg a a0 a2 t t0 k hk _ (by simp only [norm_zero, Finset.sum_const_zero]; positivity)
  refine ⟨C, C1, clean, fun e e0 => ?_⟩
  have C0 : 0 < C := by linarith
  obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = e / (8 * C) := ⟨_, rfl⟩
  have e20 : 0 < e₂ := by rw [he₂]; positivity
  -- a finite net
  have cK : IsCompact {z : Phase E | ‖z.1‖ ≤ R} := by
    have : {z : Phase E | ‖z.1‖ ≤ R} = Metric.closedBall (0 : E) R ×ˢ univ := by ext z; simp
    rw [this]; exact (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨net, ns, nf, cov⟩ := cK.finite_cover_balls e20
  obtain ⟨W, hW⟩ : ∃ W : Finset (Phase E), W = nf.toFinset := ⟨_, rfl⟩
  have Wm : ∀ z, z ∈ W ↔ z ∈ net := fun z => by rw [hW]; exact nf.mem_toFinset
  obtain ⟨q, hq⟩ : ∃ q, q = (e / 4) ^ 2 := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (max (max 1 S) (4 * (W.card * (Cn * S)) / q))
  have k1 : (1 : ℝ) ≤ K₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hK₀)
  refine ⟨K₀, by exact_mod_cast k1, fun K hK sg hsg a a0 a2 k hk hkK => ?_⟩
  have KK : (K₀ : ℝ) ≤ K := by exact_mod_cast hK
  have K0 : (0 : ℝ) < K := by linarith
  have kS : S ≤ K := ((le_max_right _ _).trans ((le_max_left _ _).trans hK₀)).trans KK
  have kq : 4 * (W.card * (Cn * S)) / q ≤ K := ((le_max_right _ _).trans hK₀).trans KK
  obtain ⟨t, ht⟩ : ∃ t, t = S / K := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have kt : k * t ≤ S := by
    have : (k : ℝ) ≤ K := by exact_mod_cast hkK
    calc (k : ℝ) * t ≤ K * t := mul_le_mul_of_nonneg_right this t0
      _ = S := by rw [ht]; field_simp
  obtain ⟨Gn, mG, pG, hG⟩ := HN k hk
  let f : Phase E → (Fin k → E) → ℝ≥0∞ := fun z ω => ENNReal.ofReal (N2 (Fn L sg a t ω z) (Fn L sg a t (fun _ : Fin k => 0) z))
  have mf : ∀ z, Measurable (f z) := fun z =>
    (meas_N2 ((meas_Fn h hsg.lev.meas a t k).comp (f := fun ω : Fin k → E => (z, ω)) (by fun_prop)) measurable_const).ennreal_ofReal
  have q0' : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr q0).ne'
  have bad : ∀ z ∈ W, noise E k {ω | ENNReal.ofReal q ≤ f z ω} ≤ ENNReal.ofReal (Cn * (S / K) / q) := fun z hz => by
    refine (meas_ge_le_lintegral_div (mf z).aemeasurable q0' ENNReal.ofReal_ne_top).trans ?_
    rw [ENNReal.ofReal_div_of_pos q0]
    refine ENNReal.div_le_div_right ?_ _
    have := Hn K (by exact_mod_cast K0) kS sg hsg.lev a a0 a2 z (ns ((Wm z).mp hz)) k hkK
    rw [← DKD_scale, ← ht] at this
    rw [← ht]; exact this
  have mB : MeasurableSet (⋃ z ∈ W, {ω | ENNReal.ofReal q ≤ f z ω}) := Finset.measurableSet_biUnion _ fun z _ => measurableSet_le measurable_const (mf z)
  have pB : noise E k (⋃ z ∈ W, {ω | ENNReal.ofReal q ≤ f z ω}) ≤ ENNReal.ofReal (1 / 4) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum bad).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ q0] at kq
    have : (W.card : ℝ) * (Cn * (S / K) / q) = W.card * (Cn * S) / (K * q) := by field_simp
    rw [this, div_le_iff₀ (by positivity)]; linarith
  refine ⟨Gn \ ⋃ z ∈ W, {ω | ENNReal.ofReal q ≤ f z ω}, mG.diff mB, ?_, fun ω hω => ?_⟩
  · refine le_trans ?_ (le_measure_sdiff)
    refine le_trans (le_of_eq ?_) (tsub_le_tsub pG pB)
    rw [← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  · have r1 := HC sg hsg a a0 a2 t t0 k kt ω (hG ω hω.1)
    have r2 := clean sg hsg a a0 a2 t t0 k kt
    rw [← ht]
    refine ⟨r1, fun z hz => ?_⟩
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (cov hz)
    have yR : ‖y.1‖ ≤ R := ns hy
    have d := Metric.mem_ball.mp hzy
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Subtype.dist_eq, dist_eq_norm] at d
    have nb : ¬ ENNReal.ofReal q ≤ f y ω := fun hb => hω.2 (mem_iUnion₂.mpr ⟨y, (Wm y).mpr hy, hb⟩)
    have nb' : N2 (Fn L sg a t ω y) (Fn L sg a t (fun _ : Fin k => 0) y) < q := (ENNReal.ofReal_lt_ofReal_iff q0).mp (not_le.mp nb)
    have n1 := r1.lip z y hz yR
    have n2 := r2.lip y z yR hz
    rw [norm_sub_rev y.1, norm_sub_rev (y.2 : E)] at n2
    have dd' : C * (‖z.1 - y.1‖ + ‖(z.2 : E) - y.2‖) ≤ e / 4 := by
      have : C * (‖z.1 - y.1‖ + ‖(z.2 : E) - y.2‖) ≤ C * (e₂ + e₂) := mul_le_mul_of_nonneg_left (by linarith [d.1, d.2]) C0.le
      refine this.trans (le_of_eq ?_)
      rw [he₂]; field_simp; ring
    have n3 : ‖(Fn L sg a t ω y).1 - (Fn L sg a t (fun _ : Fin k => 0) y).1‖ ≤ e / 4 ∧ ‖((Fn L sg a t ω y).2 : E) - (Fn L sg a t (fun _ : Fin k => 0) y).2‖ ≤ e / 4 := by
      rw [N2, hq] at nb'
      constructor
      · exact abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖((Fn L sg a t ω y).2 : E) - (Fn L sg a t (fun _ : Fin k => 0) y).2‖]) (by positivity) |>.2
      · exact abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖(Fn L sg a t ω y).1 - (Fn L sg a t (fun _ : Fin k => 0) y).1‖]) (by positivity) |>.2
    have t1 : ‖(Fn L sg a t ω z).1 - (Fn L sg a t (fun _ : Fin k => 0) z).1‖ ≤ ‖(Fn L sg a t ω z).1 - (Fn L sg a t ω y).1‖ +
        ‖(Fn L sg a t ω y).1 - (Fn L sg a t (fun _ : Fin k => 0) y).1‖ + ‖(Fn L sg a t (fun _ : Fin k => 0) y).1 - (Fn L sg a t (fun _ : Fin k => 0) z).1‖ := by
      refine le_trans (le_of_eq ?_) norm_add₃_le; congr 1; abel
    have t2 : ‖((Fn L sg a t ω z).2 : E) - (Fn L sg a t (fun _ : Fin k => 0) z).2‖ ≤ ‖((Fn L sg a t ω z).2 : E) - (Fn L sg a t ω y).2‖ +
        ‖((Fn L sg a t ω y).2 : E) - (Fn L sg a t (fun _ : Fin k => 0) y).2‖ + ‖((Fn L sg a t (fun _ : Fin k => 0) y).2 : E) - (Fn L sg a t (fun _ : Fin k => 0) z).2‖ := by
      refine le_trans (le_of_eq ?_) norm_add₃_le; congr 1; abel
    linarith [n3.1, n3.2]

/-- **Two noisy trajectories near clean ones** satisfy the hypotheses `Pair`. -/
theorem noisy_pair (h : Tame L m b M Γ γ) {R S C e a t : ℝ} {sg : E → ℝ} (mg : Measurable sg) (S0 : 0 ≤ S) (t0 : 0 ≤ t) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) (h1 : k₁ * t ≤ S) {ω₁ : Fin k₁ → E} {ω₂ : Fin k₂ → E}
    (r1 : Reg (Fn L sg a t ω₁) (R + S) C) (r2 : Reg (Fn L sg a t ω₂) (R + S) C) (c2 : Reg (Fn L sg a t fun _ : Fin k₂ => 0) (R + S) C)
    (c3 : Reg (Fn L sg a t fun _ : Fin (k₁ - k₂) => 0) (R + S) C)
    (n1 : ∀ z : Phase E, ‖z.1‖ ≤ R + S → ‖(Fn L sg a t ω₁ z).1 - (Fn L sg a t (fun _ : Fin k₁ => 0) z).1‖ +
      ‖((Fn L sg a t ω₁ z).2 : E) - (Fn L sg a t (fun _ : Fin k₁ => 0) z).2‖ ≤ e)
    (n2 : ∀ z : Phase E, ‖z.1‖ ≤ R + S → ‖(Fn L sg a t ω₂ z).1 - (Fn L sg a t (fun _ : Fin k₂ => 0) z).1‖ +
      ‖((Fn L sg a t ω₂ z).2 : E) - (Fn L sg a t (fun _ : Fin k₂ => 0) z).2‖ ≤ e) :
    Pair (Fn L sg a t ω₁) (Fn L sg a t ω₂) (Fn L sg a t fun _ : Fin k₁ => 0) (Fn L sg a t fun _ : Fin k₂ => 0) (Fn L sg a t fun _ : Fin (k₁ - k₂) => 0) R S C e where
  m1 := (meas_Fn h mg a t k₁).comp (f := fun z : Phase E => (z, ω₁)) (by fun_prop)
  m2 := (meas_Fn h mg a t k₂).comp (f := fun z : Phase E => (z, ω₂)) (by fun_prop)
  path1 z := (path_Fn sg a t0 ω₁ z).trans h1
  path2 z := (path_Fn sg a t0 _ z).trans h1
  sd1 lm l0 z₀ z₁ z₂ q0 q1 q2 := r1.sd lm l0 z₀ z₁ z₂ (by linarith) (by linarith) (by linarith)
  sd2 := r2.sd
  sd3 lm l0 z₀ z₁ z₂ q0 q1 q2 := c3.sd lm l0 z₀ z₁ z₂ (by linarith) (by linarith) (by linarith)
  lip z z' q0 q1 := (le_add_of_nonneg_right (norm_nonneg _)).trans (c2.lip z z' q0 q1)
  near1 z hz := n1 z (by linarith)
  near2 z hz := (le_add_of_nonneg_right (norm_nonneg _)).trans (n2 z hz)
  back z := by
    have := retrace (gn (scr L) sg a) (T := DKD t) rfl 0 hk z
    have e := congrArg Prod.fst this
    exact e

end RTS.ZigNoise
