import RTS.Bias.NoisySchemes.NoisyWords
import RTS.Bias.AveragedStep.NoisyKickExpansions
import RTS.Bias.ShortTrajectories.SplittingStepBound

/-!
# The effect of the noise on the mean weight of a word (paper: `prop:noisy-scheme`)

`kick_effect`: the mean over the noise of one kick, applied to a function of the direction that is linear up to small terms.
`one_kick`: the noise of one kick changes the mean weight of the rest of a step by `O(h³)`, with at most exponential growth
in the start. `noise_grow`: the same for all kicks of a word. The terms of second order in the noise cancel because the mean
of the Jacobian over a centred Gaussian field has no term of second order.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.NmixGrow

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasTame BiasDrift MixtWord NmixWord
open AvgExpand (jac measurable_jac jac_pos)
open AvgStep (mkD integrable_mkD)
open AvgKickMean (mean_Q mean_V)
open GapWord (O sg ka et tu inv_word)
open BiasExp (em em_nonneg int_expn Gr gr_one kick_close)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

/-- The effect of the noise on a constant. -/
theorem eff_one [Nontrivial E] {T : ℝ} (T0 : 0 ≤ T) : ∃ C, 0 ≤ C ∧ ∀ (W : E) (u : Dir E) (t : ℝ), ‖W‖ ≤ 1 → 0 ≤ t → t ≤ T →
    |∫ ζ, jac (W + t • ζ) u ∂stdGaussian E - jac W u| ≤ C * (t ^ 2 * (‖W‖ + t)) := by
  obtain ⟨C₁, C₁0, H1⟩ := mean_Q (E := E) 1 T
  have n0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg _
  obtain ⟨q₁, hq₁⟩ : ∃ q₁, q₁ = (2 * nn ^ 2 / 3 + nn * (2 * nn + 1) / 3 * (nn + 2)) + C₁ * (1 + T) ^ 2 := ⟨_, rfl⟩
  have q₁0 : 0 ≤ q₁ := by rw [hq₁]; positivity
  refine ⟨q₁, q₁0, fun W u t hW t0 tT => ?_⟩
  have w0 := norm_nonneg W
  have t2 := sq_nonneg t
  have p1 : |⟪(u : E), W⟫| ≤ ‖W‖ := by simpa [norm_dir] using abs_real_inner_le_norm (u : E) W
  have e := H1 u W t hW t0 tT
  have s1 : ⟪(u : E), W⟫ ^ 2 ≤ ‖W‖ := by rw [← sq_abs]; nlinarith [abs_nonneg ⟪(u : E), W⟫]
  have s2 : ‖W‖ ^ 2 ≤ ‖W‖ := by nlinarith
  have s3 : |‖W‖ ^ 2 - (nn + 1) * ⟪(u : E), W⟫ ^ 2| ≤ (nn + 2) * ‖W‖ := by
    have := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ nn + 1)
    have := mul_nonneg (by positivity : 0 ≤ nn + 1) (sq_nonneg ⟪(u : E), W⟫)
    have := mul_nonneg n0 w0
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖W‖]
  have s4 : |2 * nn ^ 2 / 3 * ⟪(u : E), W⟫ + nn * (2 * nn + 1) / 3 * (‖W‖ ^ 2 - (nn + 1) * ⟪(u : E), W⟫ ^ 2)| ≤
      (2 * nn ^ 2 / 3 + nn * (2 * nn + 1) / 3 * (nn + 2)) * ‖W‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * nn ^ 2 / 3),
        abs_of_nonneg (by positivity : 0 ≤ nn * (2 * nn + 1) / 3)]
    have a1 := mul_le_mul_of_nonneg_left p1 (by positivity : 0 ≤ 2 * nn ^ 2 / 3)
    have a2 := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ nn * (2 * nn + 1) / 3)
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * nn ^ 2 / 3 * ⟪(u : E), W⟫ + nn * (2 * nn + 1) / 3 * (‖W‖ ^ 2 - (nn + 1) * ⟪(u : E), W⟫ ^ 2) :=
      ⟨_, rfl⟩
  rw [← hX] at e s4
  have s5 : |1 / 2 * (t ^ 2 * X)| ≤ t ^ 2 * ((2 * nn ^ 2 / 3 + nn * (2 * nn + 1) / 3 * (nn + 2)) * ‖W‖) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg t2]
    have := mul_le_mul_of_nonneg_left s4 t2
    have := mul_nonneg t2 (abs_nonneg X)
    linarith
  have s6 : (‖W‖ + t) ^ 3 ≤ (1 + T) ^ 2 * (‖W‖ + t) := by
    have : (‖W‖ + t) ^ 2 ≤ (1 + T) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc (‖W‖ + t) ^ 3 = (‖W‖ + t) ^ 2 * (‖W‖ + t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  have s7 := mul_le_mul_of_nonneg_left s6 (by positivity : 0 ≤ C₁ * t ^ 2)
  have s8 := abs_add_le (∫ ζ, jac (W + t • ζ) u ∂stdGaussian E - jac W u - 1 / 2 * (t ^ 2 * X)) (1 / 2 * (t ^ 2 * X))
  rw [sub_add_cancel] at s8
  have s9 : 0 ≤ (2 * nn ^ 2 / 3 + nn * (2 * nn + 1) / 3 * (nn + 2)) * (t ^ 2 * t) := by positivity
  rw [hq₁]; nlinarith

/-- The effect of the noise on a linear function of the direction. -/
theorem eff_lin [Nontrivial E] {T : ℝ} (T0 : 0 ≤ T) : ∃ C, 0 ≤ C ∧ ∀ (W b : E) (u : Dir E) (t : ℝ), ‖W‖ ≤ 1 → ‖b‖ ≤ 1 → 0 ≤ t →
    t ≤ T →
    |∫ ζ, ⟪b, (KK (W + t • ζ) u : E)⟫ * jac (W + t • ζ) u ∂stdGaussian E - ⟪b, (KK W u : E)⟫ * jac W u| ≤
      C * (t ^ 2 * (‖W‖ + t + ‖b‖)) := by
  obtain ⟨C₂, C₂0, H2⟩ := mean_V (E := E) 1 1 T
  have n0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg _
  obtain ⟨q₂, hq₂⟩ : ∃ q₂, q₂ = (nn + (5 * nn + 3) / 3 * (nn + 2)) + C₂ * (1 + T) := ⟨_, rfl⟩
  have q₂0 : 0 ≤ q₂ := by rw [hq₂]; positivity
  refine ⟨q₂, q₂0, fun W b u t hW hb t0 tT => ?_⟩
  have w0 := norm_nonneg W
  have b0 := norm_nonneg b
  have t2 := sq_nonneg t
  have p1 : |⟪(u : E), W⟫| ≤ ‖W‖ := by simpa [norm_dir] using abs_real_inner_le_norm (u : E) W
  have p2 : |⟪b, (u : E)⟫| ≤ ‖b‖ := by simpa [norm_dir] using abs_real_inner_le_norm b (u : E)
  have p3 : |⟪b, W⟫| ≤ ‖b‖ := (abs_real_inner_le_norm b W).trans (mul_le_of_le_one_right b0 hW)
  have e := H2 b u W t hb hW t0 tT
  have s3 : |⟪b, W⟫ - (nn + 1) * ⟪(u : E), W⟫ * ⟪b, (u : E)⟫| ≤ (nn + 2) * ‖b‖ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ nn + 1)]
    have : |⟪(u : E), W⟫| * |⟪b, (u : E)⟫| ≤ 1 * ‖b‖ := mul_le_mul (p1.trans hW) p2 (abs_nonneg _) zero_le_one
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ nn + 1)
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = -(nn * ⟪b, (u : E)⟫) - (5 * nn + 3) / 3 * (⟪b, W⟫ - (nn + 1) * ⟪(u : E), W⟫ * ⟪b, (u : E)⟫) :=
      ⟨_, rfl⟩
  have s4 : |X| ≤ (nn + (5 * nn + 3) / 3 * (nn + 2)) * ‖b‖ := by
    rw [hX]; refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg n0, abs_of_nonneg (by positivity : 0 ≤ (5 * nn + 3) / 3)]
    have a1 := mul_le_mul_of_nonneg_left p2 n0
    have a2 := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ (5 * nn + 3) / 3)
    linarith
  rw [← hX] at e
  have s5 : |1 / 2 * (t ^ 2 * X)| ≤ t ^ 2 * ((nn + (5 * nn + 3) / 3 * (nn + 2)) * ‖b‖) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg t2]
    have := mul_le_mul_of_nonneg_left s4 t2
    have := mul_nonneg t2 (abs_nonneg X)
    linarith
  have s6 : (‖W‖ + t) ^ 2 ≤ (1 + T) * (‖W‖ + t) := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have s7 := mul_le_mul_of_nonneg_left s6 (by positivity : 0 ≤ C₂ * t ^ 2)
  have s8 := abs_add_le (∫ ζ, ⟪b, (KK (W + t • ζ) u : E)⟫ * jac (W + t • ζ) u ∂stdGaussian E - ⟪b, (KK W u : E)⟫ * jac W u -
    1 / 2 * (t ^ 2 * X)) (1 / 2 * (t ^ 2 * X))
  rw [sub_add_cancel] at s8
  have s9 : 0 ≤ (nn + (5 * nn + 3) / 3 * (nn + 2)) * (t ^ 2 * (‖W‖ + t)) := by positivity
  have s10 : 0 ≤ C₂ * (1 + T) * (t ^ 2 * ‖b‖) := by positivity
  rw [hq₂]; nlinarith

/-- **The noise of one kick**, applied to `1 + b·v` up to an error with the Lipschitz constant `k₂` and an error `k₃`. -/
theorem kick_effect [Nontrivial E] {T : ℝ} (T0 : 0 ≤ T) : ∃ C, 0 ≤ C ∧ ∀ (W b : E) (u : Dir E) (t k₂ k₃ : ℝ) (F : Dir E → ℝ),
    Measurable F → ‖W‖ ≤ 1 → ‖b‖ ≤ 1 → 0 ≤ t → t ≤ T → 0 ≤ k₂ → 0 ≤ k₃ → (∀ v, |F v - 1 - ⟪b, (v : E)⟫| ≤ k₂) →
    (∀ v v', |(F v - 1 - ⟪b, (v : E)⟫) - (F v' - 1 - ⟪b, (v' : E)⟫)| ≤ k₂ * ‖(v : E) - v'‖ + k₃) →
      |mkD t W u F - F (KK W u) * jac W u| ≤ C * (t ^ 2 * (‖W‖ + t + ‖b‖) + k₂ * t + k₃) := by
  obtain ⟨q₁, q₁0, H1⟩ := eff_one (E := E) T0
  obtain ⟨q₂, q₂0, H2⟩ := eff_lin (E := E) T0
  have n0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg _
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = exp nn * em E (nn * T + 1) := ⟨_, rfl⟩
  have c₀0 : 0 ≤ c₀ := by rw [hc₀]; exact mul_nonneg (exp_pos _).le (em_nonneg _)
  refine ⟨q₁ + q₂ + exp 2 * c₀ + c₀ + q₁ * (T * (1 + T)), by
      positivity, fun W b u t k₂ k₃ F mF hW hb t0 tT k20 k30 h1 h2 => ?_⟩
  have w0 := norm_nonneg W
  have b0 := norm_nonneg b
  have δ1 := H1 W u t hW t0 tT
  have δ2 := H2 W b u t hW hb t0 tT
  -- the effect on the rest
  let ρ : Dir E → ℝ := fun v => F v - 1 - ⟪b, (v : E)⟫
  have mb : Measurable fun v : Dir E => ⟪b, (v : E)⟫ := by fun_prop
  have mρ : Measurable ρ := (mF.sub_const 1).sub mb
  have i1 : Integrable (fun ζ => (1 : ℝ) * jac (W + t • ζ) u) (stdGaussian E) :=
    integrable_mkD t W u (f := fun _ => 1) measurable_const (B := 1) fun v => by norm_num
  have i2 : Integrable (fun ζ => ⟪b, (KK (W + t • ζ) u : E)⟫ * jac (W + t • ζ) u) (stdGaussian E) :=
    integrable_mkD t W u (f := fun v => ⟪b, (v : E)⟫) mb (B := ‖b‖) fun v => by
      simpa [norm_dir] using abs_real_inner_le_norm b (v : E)
  have i3 : Integrable (fun ζ => ρ (KK (W + t • ζ) u) * jac (W + t • ζ) u) (stdGaussian E) :=
    integrable_mkD t W u (f := ρ) mρ (B := k₂) h1
  simp only [one_mul] at i1
  have i12 : Integrable (fun ζ => jac (W + t • ζ) u + ⟪b, (KK (W + t • ζ) u : E)⟫ * jac (W + t • ζ) u) (stdGaussian E) :=
      i1.add i2
  have e0 : mkD t W u F = ∫ ζ, jac (W + t • ζ) u ∂stdGaussian E + ∫ ζ, ⟪b,
      (KK (W + t • ζ) u : E)⟫ * jac (W + t • ζ) u ∂stdGaussian E +
      ∫ ζ, ρ (KK (W + t • ζ) u) * jac (W + t • ζ) u ∂stdGaussian E := by
    rw [← integral_add i1 i2, ← integral_add i12 i3]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    simp only [ρ]; ring
  have i4 : Integrable (fun ζ => (ρ (KK (W + t • ζ) u) - ρ (KK W u)) * jac (W + t • ζ) u) (stdGaussian E) := by
    have := i3.sub (i1.const_mul (ρ (KK W u)))
    refine this.congr (.of_forall fun ζ => ?_)
    simp only [Pi.sub_apply]; ring
  have e1 : ∫ ζ, ρ (KK (W + t • ζ) u) * jac (W + t • ζ) u ∂stdGaussian E - ρ (KK W u) * jac W u =
      ∫ ζ, (ρ (KK (W + t • ζ) u) - ρ (KK W u)) * jac (W + t • ζ) u ∂stdGaussian E +
        ρ (KK W u) * (∫ ζ, jac (W + t • ζ) u ∂stdGaussian E - jac W u) := by
    have : ∫ ζ, (ρ (KK (W + t • ζ) u) - ρ (KK W u)) * jac (W + t • ζ) u ∂stdGaussian E =
        ∫ ζ, ρ (KK (W + t • ζ) u) * jac (W + t • ζ) u ∂stdGaussian E - ρ (KK W u) * ∫ ζ, jac (W + t • ζ) u ∂stdGaussian E := by
      rw [← integral_const_mul, ← integral_sub i3 (i1.const_mul _)]
      refine integral_congr_ae (.of_forall fun ζ => ?_)
      dsimp only; ring
    rw [this]; ring
  have δ4 : |∫ ζ, (ρ (KK (W + t • ζ) u) - ρ (KK W u)) * jac (W + t • ζ) u ∂stdGaussian E| ≤ (k₂ * (exp 2 * t) + k₃) * c₀ := by
    have dom : ∀ ζ : E, ‖(ρ (KK (W + t • ζ) u) - ρ (KK W u)) * jac (W + t • ζ) u‖ ≤
        (k₂ * (exp 2 * t) + k₃) * exp nn * exp ((nn * T + 1) * ‖ζ‖) := fun ζ => by
      have z0 := norm_nonneg ζ
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (jac_pos _ _).le]
      have d1 : ‖(KK (W + t • ζ) u : E) - KK W u‖ ≤ exp 2 * (t * ‖ζ‖) := by
        have := kick_close W (W + t • ζ) u
        rw [norm_sub_rev, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg t0] at this
        refine this.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity))
      have d2 : |ρ (KK (W + t • ζ) u) - ρ (KK W u)| ≤ k₂ * (exp 2 * (t * ‖ζ‖)) + k₃ :=
        (h2 _ _).trans (by linarith [mul_le_mul_of_nonneg_left d1 k20])
      have d3 : jac (W + t • ζ) u ≤ exp nn * exp (nn * T * ‖ζ‖) := by
        refine (AvgNoise.jac_noise_le t W u ζ).trans
            (mul_le_mul (exp_le_exp.mpr (mul_le_of_le_one_right n0 hW)) (exp_le_exp.mpr ?_)
          (exp_pos _).le (exp_pos _).le)
        rw [abs_of_nonneg t0]; gcongr
      have d4 : ‖ζ‖ ≤ exp ‖ζ‖ := by linarith [add_one_le_exp ‖ζ‖]
      have d5 : 1 ≤ exp ‖ζ‖ := one_le_exp z0
      have d6 : k₂ * (exp 2 * (t * ‖ζ‖)) + k₃ ≤ (k₂ * (exp 2 * t) + k₃) * exp ‖ζ‖ := by
        have a1 := mul_le_mul_of_nonneg_left d4 (by positivity : 0 ≤ k₂ * (exp 2 * t))
        have a2 := mul_le_mul_of_nonneg_left d5 k30
        linarith
      calc _ ≤ ((k₂ * (exp 2 * t) + k₃) * exp ‖ζ‖) * (exp nn * exp (nn * T * ‖ζ‖)) :=
            mul_le_mul (d2.trans d6) d3 (jac_pos _ _).le (by positivity)
        _ = _ := by rw [add_mul (nn * T), one_mul, exp_add]; ring
    have := norm_integral_le_of_norm_le ((int_expn (E := E) (nn * T + 1)).const_mul _) (.of_forall dom)
    rw [Real.norm_eq_abs, integral_const_mul] at this
    refine this.trans (le_of_eq ?_)
    rw [hc₀, BiasExp.em]; ring
  -- together
  have δ5 : |ρ (KK W u) * (∫ ζ, jac (W + t • ζ) u ∂stdGaussian E - jac W u)| ≤ k₂ * t * (q₁ * (T * (1 + T))) := by
    rw [abs_mul]
    have a1 : t ^ 2 * (‖W‖ + t) ≤ t * (T * (1 + T)) := by
      have : t * (‖W‖ + t) ≤ T * (1 + T) := mul_le_mul tT (by linarith) (by positivity) T0
      calc _ = t * (t * (‖W‖ + t)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this t0
    calc _ ≤ k₂ * (q₁ * (t * (T * (1 + T)))) := mul_le_mul (h1 _) (δ1.trans (mul_le_mul_of_nonneg_left a1 q₁0)) (abs_nonneg _)
           k20
      _ = _ := by ring
  have e2 : mkD t W u F - F (KK W u) * jac W u = (∫ ζ, jac (W + t • ζ) u ∂stdGaussian E - jac W u) +
      (∫ ζ, ⟪b, (KK (W + t • ζ) u : E)⟫ * jac (W + t • ζ) u ∂stdGaussian E - ⟪b, (KK W u : E)⟫ * jac W u) +
      (∫ ζ, (ρ (KK (W + t • ζ) u) - ρ (KK W u)) * jac (W + t • ζ) u ∂stdGaussian E +
        ρ (KK W u) * (∫ ζ, jac (W + t • ζ) u ∂stdGaussian E - jac W u)) := by
    rw [← e1, e0]; simp only [ρ]; ring
  rw [e2]
  refine (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add δ1 δ2)) ((abs_add_le _ _).trans (add_le_add δ4 δ5))).trans ?_)
  have g1 : 0 ≤ q₁ * (t ^ 2 * ‖b‖) := by positivity
  have g2 : 0 ≤ (exp 2 * c₀ + c₀ + q₁ * (T * (1 + T))) * (t ^ 2 * (‖W‖ + t + ‖b‖)) := by positivity
  have g3 : 0 ≤ (q₁ + q₂ + c₀) * (k₂ * t) := by positivity
  have g4 : 0 ≤ (q₁ + q₂ + exp 2 * c₀ + q₁ * (T * (1 + T))) * k₃ := by positivity
  linarith

variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-! ### One kick of a word -/

/-- The mean after one noisy kick. -/
theorem Ew_kick (h : Tame L m b M Γ γ) (σ : ℝ) {k : ℝ} (hk : |k| ≤ 1) {f : Phase E → ℝ} (hf : Gr f) (z : Phase E) :
    Ew L σ [.kick k] f z = mkD (k * nn⁻¹ * σ) ((k * nn⁻¹) • scr L z.1) z.2 fun U => f (z.1, U) := by
  have a : Ad 1 [.kick k] := ⟨by simp [darc], by simpa [karc] using hk, by simpa [karc] using hk⟩
  rw [Ew_cons h σ a hf]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  dsimp only
  rw [Ew_nil]
  have e : k • nf L σ ζ z.1 = (k * nn⁻¹) • scr L z.1 + (k * nn⁻¹ * σ) • ζ := by
    simp only [nf, smul_add, smul_smul]; rw [← mul_assoc]
  have e1 : am L σ (.kick k) ζ z = (z.1, KK ((k * nn⁻¹) • scr L z.1 + (k * nn⁻¹ * σ) • ζ) z.2) := by rw [← e]; rfl
  have e2 : wm L σ (.kick k) ζ z = nn * log (ZK ((k * nn⁻¹) • scr L z.1 + (k * nn⁻¹ * σ) • ζ) z.2) := by
    rw [← e]; simp [wm, am, act, lz]
  rw [e1, e2, mul_comm]; rfl

/-- A drift has no noise. -/
theorem Ew_drift (h : Tame L m b M Γ γ) (σ a : ℝ) {f : Phase E → ℝ} (hf : Gr f) (z : Phase E) :
    Ew L σ [.drift a] f z = Ew L 0 [.drift a] f z := by
  have ad : Ad |a| [.drift a] := ⟨by simp [darc], by simp [karc], by simp [karc]⟩
  rw [Ew_cons h σ ad hf, Ew_cons h 0 ad hf]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  dsimp only
  rw [Ew_nil, Ew_nil]; rfl

/-- **The noise of the first kick** changes the mean weight by `O(t³)`, with at most exponential growth in the start. -/
theorem one_kick (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {Sg : ℝ} (Sg0 : 0 ≤ Sg) {F : ℝ → Phase E → ℝ}
    {q : Phase E → ℝ} {a A B : ℝ} (A1 : 1 ≤ A) (B0 : 0 ≤ B) (mF : ∀ t, Measurable (F t))
    (H1 : ∀ t, 0 ≤ t → t ≤ 1 → ∀ z, |F t z| ≤ A * exp (B * ‖z.1‖))
    (hs : ∀ x, ‖scr L x‖ ≤ A * exp (B * ‖x‖)) (ha : ∀ x, |a| * ‖scr L x‖ ≤ A * exp (B * ‖x‖))
    (q1 : ∀ z, |q z| ≤ A * exp (B * ‖z.1‖))
    (q2 : ∀ x (v v' : Dir E), |q (x, v) - q (x, v')| ≤ A * exp (B * ‖x‖) * ‖(v : E) - v'‖)
    (H2 : ∀ t, 0 ≤ t → t ≤ 1 → ∀ z, t * (A * exp (B * ‖z.1‖)) ≤ 1 →
      |F t z - 1 + t * a * sg L z - t ^ 2 * q z| ≤ t ^ 3 * (A * exp (B * ‖z.1‖))) :
    ∃ A' B' : ℝ, 0 ≤ A' ∧ 0 ≤ B' ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ κ, 0 ≤ κ → κ ≤ 1 → ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ z : Phase E,
      |Ew L σ [.kick (t * κ)] (F t) z - Ew L 0 [.kick (t * κ)] (F t) z| ≤ t ^ 3 * (A' * exp (B' * ‖z.1‖)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, C0, HC⟩ := kick_effect (E := E) Sg0
  obtain ⟨A₂, B₂, A₂0, B₂0, HE⟩ := Ew_bd h (Sg := Sg) (zero_le_one' ℝ) B0
  have A0 : 0 ≤ A := zero_le_one.trans A1
  refine ⟨C * (Sg ^ 2 * (2 + Sg) + 2 * Sg + 2) * A + 2 * (A * A₂) * A ^ 3, B₂ + 3 * B, by positivity, by positivity,
    fun t t0 t1 κ κ0 κ1 σ σ0 σ1 z => ?_⟩
  obtain ⟨x, u⟩ := z
  obtain ⟨K, hK⟩ : ∃ K, K = A * exp (B * ‖x‖) := ⟨_, rfl⟩
  have x0 := norm_nonneg x
  have K1 : 1 ≤ K := by rw [hK]; exact one_le_mul_of_one_le_of_one_le A1 (one_le_exp (by positivity))
  have K0 : 0 ≤ K := zero_le_one.trans K1
  have gF : Gr (F t) := ⟨mF t, A, B, A0, B0, H1 t t0 t1⟩
  have tk : t * κ ≤ t := mul_le_of_le_one_right t0 κ1
  have tk0 : 0 ≤ t * κ := by positivity
  have k1 : |t * κ| ≤ 1 := by rw [abs_of_nonneg tk0]; linarith
  have c0 : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have c1 := BiasPath.cod_inv hD
  have ex1 : exp (B * ‖x‖) ≤ exp ((B₂ + 3 * B) * ‖x‖) :=
    exp_le_exp.mpr (by nlinarith [mul_nonneg B0 x0, mul_nonneg B₂0 x0])
  rcases le_or_gt (t * K) 1 with hr | hr
  · have e0 : ∀ (W : E) (f : Dir E → ℝ), mkD 0 W u f = f (KK W u) * jac W u := fun W f => by simp [mkD]
    rw [Ew_kick h σ k1 gF, Ew_kick h 0 k1 gF, mul_zero, e0]
    have tc : t * κ * nn⁻¹ ≤ t := (mul_le_of_le_one_right tk0 c1).trans tk
    have nW : ‖(t * κ * nn⁻¹) • scr L x‖ ≤ t * K := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hK]
      exact mul_le_mul tc (hs x) (norm_nonneg _) t0
    have nb : ‖-(t * a) • scr L x‖ ≤ t * K := by
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg t0, mul_assoc, hK]
      exact mul_le_mul_of_nonneg_left (ha x) t0
    have t'0 : 0 ≤ t * κ * nn⁻¹ * σ := by positivity
    have t' : t * κ * nn⁻¹ * σ ≤ t * Sg := mul_le_mul tc σ1 σ0 t0
    have ib : ∀ v : Dir E, ⟪-(t * a) • scr L x, (v : E)⟫ = -(t * a * sg L (x, v)) := fun v => by
      rw [real_inner_smul_left, sg]; ring
    have hF : ∀ v : Dir E, |F t (x, v) - 1 + t * a * sg L (x, v) - t ^ 2 * q (x, v)| ≤ t ^ 3 * K := fun v => by
      rw [hK]; exact H2 t t0 t1 (x, v) (by rw [hK] at hr; exact hr)
    have t3 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one t0 t1 (by norm_num)
    have R := HC ((t * κ * nn⁻¹) • scr L x) (-(t * a) • scr L x) u (t * κ * nn⁻¹ * σ) (2 * t ^ 2 * K) (2 * t ^ 3 * K)
      (fun U => F t (x, U)) ((mF t).comp measurable_prodMk_left) (nW.trans hr) (nb.trans hr) t'0
      (t'.trans (mul_le_of_le_one_left Sg0 t1)) (by positivity) (by positivity)
      (fun v => by
        rw [ib]
        have a1 := hF v
        have a2 : |t ^ 2 * q (x, v)| ≤ t ^ 2 * K := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg t), hK]; exact mul_le_mul_of_nonneg_left (q1 (x, v)) (sq_nonneg t)
        have a3 := mul_le_mul_of_nonneg_right t3 K0
        rw [abs_le] at a1 a2 ⊢; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
      (fun v v' => by
        rw [ib, ib]
        have a1 := hF v
        have a2 := hF v'
        have a3 : |t ^ 2 * (q (x, v) - q (x, v'))| ≤ t ^ 2 * (K * ‖(v : E) - v'‖) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg t), hK]; exact mul_le_mul_of_nonneg_left (q2 x v v') (sq_nonneg t)
        have a4 : 0 ≤ t ^ 2 * (K * ‖(v : E) - v'‖) := by positivity
        rw [abs_le] at a1 a2 a3 ⊢; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2])
    refine R.trans ?_
    have r1 : (t * κ * nn⁻¹ * σ) ^ 2 * (‖(t * κ * nn⁻¹) • scr L x‖ + t * κ * nn⁻¹ * σ + ‖-(t * a) • scr L x‖) ≤
        (t * Sg) ^ 2 * (t * K + t * Sg + t * K) :=
      mul_le_mul (pow_le_pow_left₀ t'0 t' 2) (by linarith) (by positivity) (by positivity)
    have r2 : 2 * t ^ 2 * K * (t * κ * nn⁻¹ * σ) ≤ 2 * t ^ 2 * K * (t * Sg) := mul_le_mul_of_nonneg_left t' (by positivity)
    have r3 : (t * Sg) ^ 2 * (t * K + t * Sg + t * K) + 2 * t ^ 2 * K * (t * Sg) + 2 * t ^ 3 * K ≤
        t ^ 3 * ((Sg ^ 2 * (2 + Sg) + 2 * Sg + 2) * K) := by
      have : 0 ≤ t ^ 3 * Sg ^ 3 * (K - 1) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    calc _ ≤ C * (t ^ 3 * ((Sg ^ 2 * (2 + Sg) + 2 * Sg + 2) * K)) := mul_le_mul_of_nonneg_left (by linarith) C0
      _ = t ^ 3 * (C * (Sg ^ 2 * (2 + Sg) + 2 * Sg + 2) * A * exp (B * ‖x‖)) := by rw [hK]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right (by positivity)) ex1 (exp_pos _).le
          (by positivity)) (by positivity)
  · have ad : Ad 1 [.kick (t * κ)] := ⟨by simp [darc], by simpa [karc] using k1, by simpa [karc] using k1⟩
    have b1 := (HE σ (by rw [abs_of_nonneg σ0]; exact σ1) _ ad (F t) (mF t) A (H1 t t0 t1) (x, u)).2
    have b2 := (HE 0 (by rw [abs_zero]; exact Sg0) _ ad (F t) (mF t) A (H1 t t0 t1) (x, u)).2
    have g : 1 ≤ t ^ 3 * K ^ 3 := by rw [← mul_pow]; exact one_le_pow₀ hr.le
    have e3 : K ^ 3 = A ^ 3 * exp (3 * B * ‖x‖) := by rw [hK, mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring
    refine (abs_sub _ _).trans ((add_le_add b1 b2).trans ?_)
    calc _ = 2 * (A * A₂) * exp (B₂ * ‖x‖) * 1 := by ring
      _ ≤ 2 * (A * A₂) * exp (B₂ * ‖x‖) * (t ^ 3 * K ^ 3) := mul_le_mul_of_nonneg_left g (by positivity)
      _ = t ^ 3 * (2 * (A * A₂) * A ^ 3 * exp ((B₂ + 3 * B) * ‖x‖)) := by rw [e3, add_mul, exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (exp_pos _).le)
          (by positivity)

/-! ### The mean weight of a clean word -/

/-- The exponential of an expansion to second order. -/
theorem exp_two {t K y s q r : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (K1 : 1 ≤ K) (hK : t * (32 * K ^ 3) ≤ 1)
    (hy : y = t * s + t ^ 2 * q + r) (hs : |s| ≤ K) (hq : |q| ≤ K) (hr : |r| ≤ t ^ 3 * K) :
    |exp (-y) - 1 + t * s - t ^ 2 * (s ^ 2 / 2 - q)| ≤ t ^ 3 * (32 * K ^ 3) := by
  have K0 : 0 ≤ K := zero_le_one.trans K1
  have K3 : K ≤ K ^ 3 := le_self_pow₀ K1 (by norm_num)
  have K2 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ K1 (by norm_num)
  have tK : 32 * (t * K) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left K3 t0]
  have tK0 : 0 ≤ t * K := by positivity
  have t2 : t ^ 2 ≤ t := by nlinarith
  have t3 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one t0 t1 (by norm_num)
  have a1 : |t * s| ≤ t * K := by rw [abs_mul, abs_of_nonneg t0]; exact mul_le_mul_of_nonneg_left hs t0
  have a2 : |t ^ 2 * q| ≤ t ^ 2 * K := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]; exact mul_le_mul_of_nonneg_left hq (sq_nonneg t)
  have b1 : |y - t * s| ≤ 2 * (t ^ 2 * K) := by
    have : y - t * s = t ^ 2 * q + r := by rw [hy]; ring
    rw [this]; refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_right t3 K0
    linarith
  have b2 : |y| ≤ 3 * (t * K) := by
    have : y = (y - t * s) + t * s := by ring
    rw [this]; refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_right t2 K0
    linarith
  have b3 : |-y| ≤ 1 := by rw [abs_neg]; linarith
  have c1 : |exp (-y) - (1 - y + y ^ 2 / 2)| ≤ |y| ^ 3 := by
    have := Real.exp_bound b3 (n := 3) (by norm_num)
    rw [abs_neg] at this
    have e : ∑ i ∈ Finset.range 3, (-y) ^ i / (i.factorial : ℝ) = 1 - y + y ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]; ring
    rw [e] at this
    exact this.trans (mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial]))
  have c2 : |y| ^ 3 ≤ 27 * (t ^ 3 * K ^ 3) := by
    calc |y| ^ 3 ≤ (3 * (t * K)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) b2 3
      _ = _ := by ring
  have d1 : |(y - t * s) * (y + t * s) / 2| ≤ 4 * (t ^ 3 * K ^ 2) := by
    have : |y + t * s| ≤ 4 * (t * K) := (abs_add_le _ _).trans (by linarith)
    have := mul_le_mul b1 this (abs_nonneg _) (by positivity)
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have e : exp (-y) - 1 + t * s - t ^ 2 * (s ^ 2 / 2 - q) =
      (exp (-y) - (1 - y + y ^ 2 / 2)) + (y - t * s) * (y + t * s) / 2 - r := by
    have : r = y - t * s - t ^ 2 * q := by linarith
    rw [this]; ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have f1 := mul_le_mul_of_nonneg_left K3 (by positivity : 0 ≤ t ^ 3)
  have f2 := mul_le_mul_of_nonneg_left K2 (by positivity : 0 ≤ t ^ 3)
  linarith

/-- The mean weight of a clean word up to third order in the step size. -/
theorem weight_class (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hp : Pos l) (hd : dsum l ≤ 1) :
    ∃ (q : Phase E → ℝ) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      (∀ t, 0 ≤ t → t ≤ 1 → ∀ z : Phase E, |exp (-en L (l.map (scale t)) z)| ≤ A * exp (B * ‖z.1‖)) ∧
      (∀ x, ‖scr L x‖ ≤ A * exp (B * ‖x‖)) ∧ (∀ x, |ksum l - dsum l| * ‖scr L x‖ ≤ A * exp (B * ‖x‖)) ∧
      (∀ z, |q z| ≤ A * exp (B * ‖z.1‖)) ∧
      (∀ x (v v' : Dir E), |q (x, v) - q (x, v')| ≤ A * exp (B * ‖x‖) * ‖(v : E) - v'‖) ∧
      (∀ t, 0 ≤ t → t ≤ 1 → ∀ z : Phase E, t * (A * exp (B * ‖z.1‖)) ≤ 1 →
        |exp (-en L (l.map (scale t)) z) - 1 + t * (ksum l - dsum l) * sg L z - t ^ 2 * q z| ≤ t ^ 3 * (A * exp (B * ‖z.1‖)))
            := by
  have I := inv_word h hD l hp hd
  obtain ⟨A₃, B₃, A₃0, B₃0, H₃⟩ := I.w3
  obtain ⟨p1, p2⟩ := ShadowMain.path_sums l
  obtain ⟨C, C0, HC⟩ := en_crude h hD (S := darc l + karc l) (add_nonneg (darc_nonneg l) (karc_nonneg l))
  obtain ⟨α, hα⟩ : ∃ α, α = dsum l ^ 2 / 2 - (ShadowWord.path l).M := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ksum l ^ 2 / 2 - dsum l * ksum l + (ShadowWord.path l).M := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = ksum l - dsum l := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = ‖scr L 0‖ + 2 * M := ⟨_, rfl⟩
  have M0 := h.M0
  have s00 : 0 ≤ s₀ := by rw [hs₀]; positivity
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = 1 + A₃ + |a| * s₀ + 2 * |α| * M + 2 * |β| * s₀ ^ 2 + s₀ := ⟨_, rfl⟩
  have u1 : 0 ≤ |a| * s₀ := by positivity
  have u2 : 0 ≤ |α| * M := by positivity
  have u3 : 0 ≤ |β| * s₀ ^ 2 := by positivity
  have A₀1 : 1 ≤ A₀ := by rw [hA₀]; linarith
  have A₀0 : 0 ≤ A₀ := zero_le_one.trans A₀1
  have c0 : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have c1 := BiasPath.cod_inv hD
  -- the growth function
  have hs : ∀ x, ‖scr L x‖ ≤ s₀ * exp ‖x‖ := fun x => by rw [hs₀]; exact (h.size x x (by simp)).1
  obtain ⟨K, hK⟩ : ∃ K : E → ℝ, K = fun x => A₀ * exp ((2 + B₃) * ‖x‖) := ⟨_, rfl⟩
  have e0 : ∀ x : E, 1 ≤ exp ((2 + B₃) * ‖x‖) := fun x => one_le_exp (by positivity)
  have e1 : ∀ x : E, exp ‖x‖ ≤ exp ((2 + B₃) * ‖x‖) := fun x =>
    exp_le_exp.mpr (by nlinarith [norm_nonneg x, mul_nonneg B₃0 (norm_nonneg x)])
  have e2 : ∀ x : E, exp ‖x‖ ^ 2 ≤ exp ((2 + B₃) * ‖x‖) := fun x => by
    rw [← exp_nat_mul]; refine exp_le_exp.mpr ?_
    push_cast; nlinarith [norm_nonneg x, mul_nonneg B₃0 (norm_nonneg x)]
  have e3 : ∀ x : E, exp (B₃ * ‖x‖) ≤ exp ((2 + B₃) * ‖x‖) := fun x =>
    exp_le_exp.mpr (by nlinarith [norm_nonneg x, mul_nonneg B₃0 (norm_nonneg x)])
  have K1 : ∀ x, 1 ≤ K x := fun x => by rw [hK]; exact one_le_mul_of_one_le_of_one_le A₀1 (e0 x)
  have K0 : ∀ x, 0 ≤ K x := fun x => zero_le_one.trans (K1 x)
  have le : ∀ (x : E) {c : ℝ}, 0 ≤ c → c ≤ A₀ → ∀ {y : ℝ}, 0 ≤ y → y ≤ exp ((2 + B₃) * ‖x‖) → c * y ≤ K x :=
      fun x c c0 hc y y0 hy => by
    rw [hK]; exact mul_le_mul hc hy y0 A₀0
  -- the terms
  have s2 : ∀ x, ‖scr L x‖ ^ 2 ≤ s₀ ^ 2 * exp ‖x‖ ^ 2 := fun x => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hs x) 2
  have sgb : ∀ x (v : Dir E), |sg L (x, v)| ≤ ‖scr L x‖ := fun x v => by
    simpa [sg, norm_dir] using abs_real_inner_le_norm (scr L x) (v : E)
  have eet : ∀ x (v : Dir E), et L (x, v) = nn⁻¹ * (‖scr L x‖ ^ 2 - ⟪scr L x, (v : E)⟫ ^ 2) := fun x v => by
    simp only [et, tu, tang, fld, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm (scr L x) (v : E)]
    ring
  have b1 : ∀ x (v : Dir E), |a * sg L (x, v)| ≤ K x := fun x v => by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ((sgb x v).trans (hs x)) (abs_nonneg a)).trans ?_
    rw [← mul_assoc]; exact le x u1 (by rw [hA₀]; linarith) (exp_pos _).le (e1 x)
  have b2 : ∀ x (v : Dir E), |ka L (x, v)| ≤ M := fun x v => by
    have h1 := abs_real_inner_le_norm (Hess L x v) (v : E)
    have h2 := (Hess L x).le_opNorm v
    rw [norm_dir, mul_one] at h1 h2
    exact h1.trans (h2.trans (h.hess x))
  have b3 : ∀ x (v : Dir E), |et L (x, v)| ≤ s₀ ^ 2 * exp ‖x‖ ^ 2 := fun x v => by
    have i : ⟪scr L x, (v : E)⟫ ^ 2 ≤ ‖scr L x‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (sgb x v) 2
    rw [eet, abs_mul, abs_of_nonneg c0, abs_of_nonneg (by linarith)]
    refine (mul_le_of_le_one_left (by linarith) c1).trans (le_trans ?_ (s2 x))
    linarith [sq_nonneg ⟪scr L x, (v : E)⟫]
  have b4 : ∀ x (v : Dir E), |α * ka L (x, v) + β * et L (x, v)| ≤ K x := fun x v => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (b2 x v) (abs_nonneg α)
    have h2 := mul_le_mul_of_nonneg_left (b3 x v) (abs_nonneg β)
    have h3 := mul_le_mul_of_nonneg_left (e2 x) u3
    have h4 := mul_le_mul_of_nonneg_left (e0 x) u2
    have h5 : (|α| * M + |β| * s₀ ^ 2) * exp ((2 + B₃) * ‖x‖) ≤ K x :=
        le x (by positivity) (by rw [hA₀]; linarith) (exp_pos _).le le_rfl
    linarith
  -- Lipschitz bounds in the direction
  have l1 : ∀ x (v v' : Dir E), |a * sg L (x, v) - a * sg L (x, v')| ≤ K x * ‖(v : E) - v'‖ := fun x v v' => by
    have e : a * sg L (x, v) - a * sg L (x, v') = a * ⟪scr L x, (v : E) - v'⟫ := by rw [inner_sub_right]; simp only [sg]; ring
    rw [e, abs_mul]
    have h1 := (abs_real_inner_le_norm (scr L x) ((v : E) - v')).trans (mul_le_mul_of_nonneg_right (hs x) (norm_nonneg _))
    have h2 : |a| * s₀ * exp ‖x‖ ≤ K x := le x u1 (by rw [hA₀]; linarith) (exp_pos _).le (e1 x)
    calc _ ≤ |a| * (s₀ * exp ‖x‖ * ‖(v : E) - v'‖) := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
      _ = |a| * s₀ * exp ‖x‖ * ‖(v : E) - v'‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have l2 : ∀ x (v v' : Dir E), |ka L (x, v) - ka L (x, v')| ≤ 2 * M * ‖(v : E) - v'‖ := fun x v v' =>
    sym_quad (Hess L x) (h.hess x) (norm_dir v') (norm_dir v)
  have l3 : ∀ x (v v' : Dir E), |et L (x, v) - et L (x, v')| ≤ 2 * (s₀ ^ 2 * exp ‖x‖ ^ 2) * ‖(v : E) - v'‖ := fun x v v' => by
    have e : et L (x, v) - et L (x, v') = nn⁻¹ * (⟪scr L x, (v' : E) - v⟫ * (⟪scr L x, (v' : E)⟫ + ⟪scr L x, (v : E)⟫)) := by
      rw [eet, eet, inner_sub_right]; ring
    rw [e, abs_mul, abs_of_nonneg c0, abs_mul]
    have h1 := abs_real_inner_le_norm (scr L x) ((v' : E) - v)
    rw [norm_sub_rev] at h1
    have h2 : |⟪scr L x, (v' : E)⟫ + ⟪scr L x, (v : E)⟫| ≤ 2 * ‖scr L x‖ :=
      (abs_add_le _ _).trans (by have := sgb x v; have := sgb x v'; simp only [sg] at *; linarith)
    have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right (s2 x) (norm_nonneg ((v : E) - v'))
    refine (mul_le_of_le_one_left (by positivity) c1).trans (h3.trans ?_)
    linarith
  have l4 : ∀ x (v v' : Dir E), |(α * ka L (x, v) + β * et L (x, v)) - (α * ka L (x, v') + β * et L (x, v'))| ≤
      K x * ‖(v : E) - v'‖ := fun x v v' => by
    have e : (α * ka L (x, v) + β * et L (x, v)) - (α * ka L (x, v') + β * et L (x, v')) =
        α * (ka L (x, v) - ka L (x, v')) + β * (et L (x, v) - et L (x, v')) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have d0 := norm_nonneg ((v : E) - v')
    have h1 := mul_le_mul_of_nonneg_left (l2 x v v') (abs_nonneg α)
    have h2 := mul_le_mul_of_nonneg_left (l3 x v v') (abs_nonneg β)
    have h3 := mul_le_mul_of_nonneg_left (e2 x) u3
    have h4 := mul_le_mul_of_nonneg_left (e0 x) u2
    have h5 : (2 * |α| * M + 2 * |β| * s₀ ^ 2) * exp ((2 + B₃) * ‖x‖) ≤ K x :=
        le x (by positivity) (by rw [hA₀]; linarith) (exp_pos _).le le_rfl
    calc _ ≤ (2 * (|α| * M) + 2 * (|β| * s₀ ^ 2 * exp ‖x‖ ^ 2)) * ‖(v : E) - v'‖ := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) d0
  -- the constants
  have big : ∀ x, 32 * K x ^ 3 ≤ (32 * A₀ ^ 3 + exp C) * exp ((3 * (2 + B₃) + C) * ‖x‖) := fun x => by
    have : K x ^ 3 = A₀ ^ 3 * exp (3 * (2 + B₃) * ‖x‖) := by
      rw [hK]; dsimp only; rw [mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring
    rw [this, ← mul_assoc]
    refine mul_le_mul (le_add_of_nonneg_right (exp_pos _).le) (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
    nlinarith [mul_nonneg C0 (norm_nonneg x)]
  have crude : ∀ x : E, exp (C * (1 + ‖x‖)) ≤ (32 * A₀ ^ 3 + exp C) * exp ((3 * (2 + B₃) + C) * ‖x‖) := fun x => by
    rw [mul_add, mul_one, exp_add]
    refine mul_le_mul (le_add_of_nonneg_left (by positivity)) (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
    nlinarith [mul_nonneg B₃0 (norm_nonneg x), norm_nonneg x]
  have K3 : ∀ x, K x ≤ K x ^ 3 := fun x => le_self_pow₀ (K1 x) (by norm_num)
  have K2 : ∀ x, K x ^ 2 ≤ K x ^ 3 := fun x => pow_le_pow_right₀ (K1 x) (by norm_num)
  have K3' : ∀ x, 0 ≤ K x ^ 3 := fun x => pow_nonneg (K0 x) 3
  refine ⟨fun z => (a * sg L z) ^ 2 / 2 - (α * ka L z + β * et L z), 32 * A₀ ^ 3 + exp C, 3 * (2 + B₃) + C, ?_, by
      positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 1 ≤ A₀ ^ 3 := one_le_pow₀ A₀1
    linarith [exp_pos C]
  · intro t t0 t1 z
    rw [abs_of_pos (exp_pos _)]
    refine le_trans (exp_le_exp.mpr ?_) (crude z.1)
    refine (neg_le_abs _).trans (HC _ ?_ ?_ z)
    · rw [darc_scale t0]; linarith [mul_le_of_le_one_left (darc_nonneg l) t1, karc_nonneg l]
    · rw [karc_scale t0]; linarith [mul_le_of_le_one_left (karc_nonneg l) t1, darc_nonneg l]
  · intro x
    refine le_trans ?_ (big x)
    have := (hs x).trans (le x s00 (by rw [hA₀]; linarith) (exp_pos _).le (e1 x))
    linarith [K3 x, K3' x]
  · intro x
    rw [← ha]
    refine le_trans ?_ (big x)
    have h1 := mul_le_mul_of_nonneg_left (hs x) (abs_nonneg a)
    rw [← mul_assoc] at h1
    have := h1.trans (le x u1 (by rw [hA₀]; linarith) (exp_pos _).le (e1 x))
    linarith [K3 x, K3' x]
  · rintro ⟨x, v⟩
    refine le_trans ?_ (big x)
    refine (abs_sub _ _).trans ?_
    have h1 : |(a * sg L (x, v)) ^ 2 / 2| ≤ K x ^ 2 := by
      rw [abs_of_nonneg (by positivity), ← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) (b1 x v) 2
      linarith [sq_nonneg |a * sg L (x, v)|]
    linarith [b4 x v, K2 x, K3 x, K3' x]
  · intro x v v'
    have d0 := norm_nonneg ((v : E) - v')
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (big x) d0)
    have e : (a * sg L (x, v)) ^ 2 / 2 - (α * ka L (x, v) + β * et L (x, v)) -
        ((a * sg L (x, v')) ^ 2 / 2 - (α * ka L (x, v') + β * et L (x, v'))) =
        (a * sg L (x, v) - a * sg L (x, v')) * (a * sg L (x, v) + a * sg L (x, v')) / 2 -
          ((α * ka L (x, v) + β * et L (x, v)) - (α * ka L (x, v') + β * et L (x, v'))) := by ring
    dsimp only
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h1 : |(a * sg L (x, v) - a * sg L (x, v')) * (a * sg L (x, v) + a * sg L (x, v')) / 2| ≤ K x ^ 2 * ‖(v : E) - v'‖ :=
        by
      have h2 : |a * sg L (x, v) + a * sg L (x, v')| ≤ 2 * K x := (abs_add_le _ _).trans (by linarith [b1 x v, b1 x v'])
      have h3 := mul_le_mul (l1 x v v') h2 (abs_nonneg _) (mul_nonneg (K0 x) d0)
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h4 := mul_le_mul_of_nonneg_right (K2 x) d0
    have h5 := mul_le_mul_of_nonneg_right (K3 x) d0
    have h6 := mul_nonneg (K3' x) d0
    linarith [l4 x v v']
  · rintro t t0 t1 ⟨x, v⟩ ht
    have h1 : t * (32 * K x ^ 3) ≤ 1 := (mul_le_mul_of_nonneg_left (big x) t0).trans ht
    have h2 := H₃ t t0 t1 (x, v)
    rw [p1, p2, Real.norm_eq_abs] at h2
    have h3 : A₃ * exp (B₃ * ‖x‖) ≤ K x := le x A₃0 (by rw [hA₀]; linarith) (exp_pos _).le (e3 x)
    obtain ⟨r, hr⟩ : ∃ r, r = en L (l.map (scale t)) (x, v) - t * (a * sg L (x, v)) - t ^
        2 * (α * ka L (x, v) + β * et L (x, v)) := ⟨_, rfl⟩
    have h4 : |r| ≤ t ^ 3 * K x := by
      refine le_trans (le_of_eq ?_) (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      rw [hr, ha, hα, hβ, en]; congr 1; ring
    have h5 := exp_two t0 t1 (K1 x) h1 (y := en L (l.map (scale t)) (x, v)) (s := a * sg L (x, v))
        (q := α * ka L (x, v) + β * et L (x, v))
      (r := r) (by rw [hr]; ring) (b1 x v) (b4 x v) h4
    refine le_trans (le_of_eq ?_) (h5.trans (mul_le_mul_of_nonneg_left (big x) (by positivity)))
    rw [← ha, mul_assoc t a]

/-! ### All kicks of a word -/

theorem _root_.RTS.NmixWord.Ad.scale {S t : ℝ} {l : List Sub} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hl : Ad S l) :
    Ad S (l.map (FlowSteps.scale t)) := by
  refine ⟨?_, ?_, fun s hs => ?_⟩
  · rw [darc_scale t0]; exact (mul_le_of_le_one_left (darc_nonneg l) t1).trans hl.d
  · rw [karc_scale t0]; exact (mul_le_of_le_one_left (karc_nonneg l) t1).trans hl.k
  · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    have := karc_scale t0 [s']
    simp only [List.map_cons, List.map_nil] at this
    rw [this]; exact mul_le_one₀ t1 (karc_nonneg _) (hl.s s' hs')

theorem ad_self {l : List Sub} (hl : ∀ s ∈ l, karc [s] ≤ 1) : Ad (darc l + karc l) l :=
  ⟨by linarith [karc_nonneg l], by linarith [darc_nonneg l], hl⟩

/-- **The noise changes the mean weight of a word by `O(t³)`**, with at most exponential growth in the start. -/
theorem noise_grow (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {Sg : ℝ} (Sg0 : 0 ≤ Sg) (l : List Sub) : Pos l →
    dsum l ≤ 1 →
    (∀ s ∈ l, karc [s] ≤ 1) → ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ z : Phase E,
      |Ew L σ (l.map (scale t)) (fun _ => 1) z - Ew L 0 (l.map (scale t)) (fun _ => 1) z| ≤ t ^ 3 * (A * exp (B * ‖z.1‖)) := by
  induction l with
  | nil => intro _ _ _; exact ⟨0, 0, le_rfl, le_rfl, fun t t0 t1 σ σ0 σ1 z => by simp [Ew_nil]⟩
  | cons s l ih =>
    intro hp hd ha
    have hp' : Pos l := by cases s <;> exact hp.2
    have hd' : dsum l ≤ 1 := by
      cases s with
      | drift a => have := hp.1; simp only [dsum] at hd; linarith
      | kick a => simpa [dsum] using hd
    obtain ⟨A₁, B₁, A₁0, B₁0, H₁⟩ := ih hp' hd' fun s' hs' => ha s' (by simp [hs'])
    have adl := ad_self ha
    obtain ⟨S, hS⟩ : ∃ S, S = darc (s :: l) + karc (s :: l) := ⟨_, rfl⟩
    rw [← hS] at adl
    obtain ⟨A₂, B₂, A₂0, B₂0, H₂⟩ := Ew_bd h (Sg := Sg) adl.S0 B₁0
    have two : ∃ A₃ B₃ : ℝ, 0 ≤ A₃ ∧ 0 ≤ B₃ ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ z : Phase E,
        |Ew L σ [scale t s] (Ew L 0 (l.map (scale t)) fun _ => 1) z - Ew L 0 [scale t s] (Ew L 0 (l.map (scale t)) fun _ => 1)
            z| ≤
          t ^ 3 * (A₃ * exp (B₃ * ‖z.1‖)) := by
      cases s with
      | drift a =>
        refine ⟨0, 0, le_rfl, le_rfl, fun t t0 t1 σ σ0 σ1 z => ?_⟩
        rw [show scale t (.drift a) = .drift (t * a) from rfl, Ew_drift h σ (t * a) (Ew_gr h 0 (adl.tail.scale t0 t1) gr_one)]
        simp
      | kick a =>
        obtain ⟨q, A, B, A1, B0, w1, w2, w3, w4, w5, w6⟩ := weight_class h hD hp' hd'
        have a1 : a ≤ 1 := by
          have := ha (.kick a) (by simp)
          simp only [karc, add_zero] at this; exact (le_abs_self a).trans this
        have e : ∀ t, (Ew L 0 (l.map (scale t)) fun _ => 1) = fun z => exp (-en L (l.map (scale t)) z) := fun t => by
          funext z; rw [Ew_clean, mul_one]
        obtain ⟨A', B', A'0, B'0, H'⟩ := one_kick h hD Sg0 (F := fun t z => exp (-en L (l.map (scale t)) z))
          (a := ksum l - dsum l) A1 B0 (fun t => (meas_word h _).2.neg.exp) w1 w2 w3 w4 w5 w6
        refine ⟨A', B', A'0, B'0, fun t t0 t1 σ σ0 σ1 z => ?_⟩
        rw [e]; exact H' t t0 t1 a hp.1 a1 σ σ0 σ1 z
    obtain ⟨A₃, B₃, A₃0, B₃0, H₃⟩ := two
    refine ⟨A₁ * A₂ + A₃, B₂ + B₃, by positivity, by positivity, fun t t0 t1 σ σ0 σ1 z => ?_⟩
    have ad' : Ad S ([scale t s] ++ l.map (scale t)) := by simpa using adl.scale t0 t1
    have g0 := Ew_gr h 0 ad'.right gr_one
    have gσ := Ew_gr h σ ad'.right gr_one
    have e1 : ∀ σ', Ew L σ' ((s :: l).map (scale t)) (fun _ => 1) z =
        Ew L σ' [scale t s] (Ew L σ' (l.map (scale t)) fun _ => 1) z := fun σ' => Ew_append h σ' ad' gr_one z
    have b1 := (H₂ σ (by rwa [abs_of_nonneg σ0]) _ ad'.left (fun y => Ew L σ (l.map (scale t)) (fun _ => 1) y -
      Ew L 0 (l.map (scale t)) (fun _ => 1) y) (gσ.sub g0).1 (t ^ 3 * A₁)
          (fun y => (H₁ t t0 t1 σ σ0 σ1 y).trans (le_of_eq (by ring))) z).2
    rw [Ew_sub h σ ad'.left gσ g0 z] at b1
    have b2 := H₃ t t0 t1 σ σ0 σ1 z
    rw [e1, e1]
    have e4 := abs_sub_le (Ew L σ [scale t s] (Ew L σ (l.map (scale t)) fun _ => 1) z)
      (Ew L σ [scale t s] (Ew L 0 (l.map (scale t)) fun _ => 1) z) (Ew L 0 [scale t s] (Ew L 0 (l.map (scale t)) fun _ => 1) z)
    refine e4.trans ((add_le_add b1 b2).trans ?_)
    have z0 := norm_nonneg z.1
    have x1 : exp (B₂ * ‖z.1‖) ≤ exp ((B₂ + B₃) * ‖z.1‖) := exp_le_exp.mpr (by nlinarith [mul_nonneg B₃0 z0])
    have x2 : exp (B₃ * ‖z.1‖) ≤ exp ((B₂ + B₃) * ‖z.1‖) := exp_le_exp.mpr (by nlinarith [mul_nonneg B₂0 z0])
    have y1 := mul_le_mul_of_nonneg_left x1 (by positivity : 0 ≤ t ^ 3 * (A₁ * A₂))
    have y2 := mul_le_mul_of_nonneg_left x2 (by positivity : 0 ≤ t ^ 3 * A₃)
    linarith

end RTS.NmixGrow
