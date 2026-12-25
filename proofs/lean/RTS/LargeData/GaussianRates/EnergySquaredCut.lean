import RTS.LargeData.GaussianRates.StateBatchRefreshLaw
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# The square of the energy, cut at a level (paper: `prop:near-gauss`)

The fourth moment of the velocity is bounded through the square of the energy. Only second moments of the stationary law are assumed, so the square is
replaced by `ph R`, which is `t²` up to the level `R` and linear above it. `one` is the inequality for one batch: the damping decreases `ph R` of the
energy, and the noise of the kick, which is correlated with the damping, costs a multiple of its mean square. `gau` is the refresh. `GsrWork` combines them.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrPhi

/-- The square up to the level `R`, continued by its tangent. -/
noncomputable def ph (R t : ℝ) : ℝ := t ^ 2 - (max (t - R) 0) ^ 2

theorem ph_low {R t : ℝ} (h : t ≤ R) : ph R t = t ^ 2 := by rw [ph, max_eq_right (by linarith)]; ring

theorem ph_high {R t : ℝ} (h : R ≤ t) : ph R t = 2 * R * t - R ^ 2 := by rw [ph, max_eq_left (by linarith)]; ring

theorem ph_cont (R : ℝ) : Continuous (ph R) := by unfold ph; fun_prop

theorem ph_size {R t : ℝ} (R0 : 0 ≤ R) (t0 : 0 ≤ t) : 0 ≤ ph R t ∧ ph R t ≤ 2 * R * t := by
  rcases le_total t R with h | h
  · rw [ph_low h]; constructor <;> nlinarith
  · rw [ph_high h]; constructor <;> nlinarith

theorem ph_mono {R s t : ℝ} (R0 : 0 ≤ R) (s0 : 0 ≤ s) (st : s ≤ t) : ph R s ≤ ph R t := by
  rcases le_total t R with h | h
  · rw [ph_low h, ph_low (st.trans h)]; nlinarith
  · rw [ph_high h]
    rcases le_total s R with k | k
    · rw [ph_low k]; nlinarith
    · rw [ph_high k]; nlinarith

/-- The second-order expansion. -/
theorem ph_tay {R : ℝ} (a b : ℝ) : ph R b ≤ ph R a + 2 * min a R * (b - a) + (b - a) ^ 2 := by
  rcases le_total a R with h | h
  · rw [ph_low h, min_eq_left h]
    have : ph R b ≤ b ^ 2 := by unfold ph; nlinarith [sq_nonneg (max (b - R) 0)]
    nlinarith
  · rw [ph_high h, min_eq_right h]
    rcases le_total b R with k | k
    · rw [ph_low k]; nlinarith [mul_nonneg (by linarith : 0 ≤ a - R) (by linarith : 0 ≤ R - b), sq_nonneg (a - R)]
    · rw [ph_high k]; nlinarith [sq_nonneg (b - a)]

/-- The decrease. -/
theorem ph_cut {R S T : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) (h : S ≤ T) : ph R S ≤ ph R T - min T R * (T - S) := by
  rcases le_total T R with k | k
  · rw [ph_low k, ph_low (h.trans k), min_eq_left k]; nlinarith
  · rw [ph_high k, min_eq_right k]
    rcases le_total S R with j | j
    · rw [ph_low j]; nlinarith
    · rw [ph_high j]; nlinarith

theorem ps_cut {R S T : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) (h : S ≤ T) : S * min T R ≤ T * min S R := by
  rcases le_total T R with k | k
  · rw [min_eq_left k, min_eq_left (h.trans k), mul_comm]
  · rw [min_eq_right k]
    rcases le_total S R with j | j
    · rw [min_eq_left j]; nlinarith
    · rw [min_eq_right j]; nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The momentum with the weight of the energy changes by at most three times the loss. -/
theorem wgt {R U₀ κ : ℝ} (R0 : 0 ≤ R) (u0 : 0 ≤ U₀) (κ0 : 0 ≤ κ) {x v : E} (hx : ‖x‖ ≤ ‖v‖) :
    ‖min (U₀ + κ * ‖x‖ ^ 2) R • x - min (U₀ + κ * ‖v‖ ^ 2) R • v‖ ≤ 3 * (min (U₀ + κ * ‖v‖ ^ 2) R * ‖v - x‖) := by
  obtain ⟨S, hS⟩ : ∃ S, S = U₀ + κ * ‖x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = U₀ + κ * ‖v‖ ^ 2 := ⟨_, rfl⟩
  rw [← hS, ← hT]
  have x0 := norm_nonneg x
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have ST : S ≤ T := by rw [hS, hT]; gcongr
  have T0 := S0.trans ST
  have m1 : min S R ≤ min T R := min_le_min_right R ST
  have mT : 0 ≤ min T R := le_min T0 R0
  have d0 := norm_nonneg (v - x)
  have key : (min T R - min S R) * ‖x‖ ≤ 2 * (min T R * ‖v - x‖) := by
    rcases T0.eq_or_lt with t | t
    · have : S = 0 := le_antisymm (by linarith) S0
      rw [this, ← t]; simp; positivity
    · refine le_of_mul_le_mul_left ?_ t
      have a := ps_cut R0 S0 ST
      have b : T - S = κ * ((‖v‖ - ‖x‖) * (‖v‖ + ‖x‖)) := by rw [hS, hT]; ring
      have c : ‖v‖ - ‖x‖ ≤ ‖v - x‖ := norm_sub_norm_le v x
      have e : (‖v‖ - ‖x‖) * (‖v‖ + ‖x‖) ≤ ‖v - x‖ * (2 * ‖v‖) := mul_le_mul c (by linarith) (by positivity) d0
      have f : T * (min T R - min S R) ≤ min T R * (T - S) := by linarith
      calc T * ((min T R - min S R) * ‖x‖) = T * (min T R - min S R) * ‖x‖ := by ring
        _ ≤ min T R * (T - S) * ‖v‖ := by
            refine mul_le_mul f hx x0 (mul_nonneg mT (by linarith))
        _ ≤ min T R * (κ * (‖v - x‖ * (2 * ‖v‖))) * ‖v‖ := by rw [b]; gcongr
        _ = 2 * (min T R * ‖v - x‖) * (κ * ‖v‖ ^ 2) := by ring
        _ ≤ 2 * (min T R * ‖v - x‖) * T := by gcongr; rw [hT]; linarith
        _ = _ := by ring
  have e1 : min S R • x - min T R • v = -((min T R - min S R) • x) - min T R • (v - x) := by module
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg mT]
  linarith

/-- **One batch**: `x` is the damped velocity and `g` the noise of the kick. -/
theorem one {R U₀ κ D n₁ : ℝ} (R0 : 0 ≤ R) (u0 : 0 ≤ U₀) (κ0 : 0 ≤ κ) (D0 : 0 ≤ D) {x v g : E} (firm : ‖x‖ ^ 2 ≤ ⟪x, v⟫) (hg : ‖g‖ ≤ n₁) :
    ph R (U₀ + κ * ‖x‖ ^ 2) + 2 * min (U₀ + κ * ‖x‖ ^ 2) R * (κ * (2 * ⟪x, g⟫ + ‖g‖ ^ 2) + D) + 3 * (κ * (2 * ⟪x, g⟫ + ‖g‖ ^ 2)) ^ 2 ≤
      ph R (U₀ + κ * ‖v‖ ^ 2) - 1 / 2 * κ * min (U₀ + κ * ‖v‖ ^ 2) R * ⟪v - x, v⟫ + 4 * κ * min (U₀ + κ * ‖v‖ ^ 2) R * ⟪v, g⟫ +
        (98 * κ * (U₀ + κ * ‖v‖ ^ 2) + 6 * κ ^ 2 * n₁ ^ 2) * ‖g‖ ^ 2 + 2 * (U₀ + κ * ‖v‖ ^ 2) * D := by
  have hx : ‖x‖ ≤ ‖v‖ := by
    have := firm.trans (real_inner_le_norm x v)
    rcases (norm_nonneg x).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg v
    · exact le_of_mul_le_mul_left (by rw [← sq]; exact this) h
  have w := wgt R0 u0 κ0 hx
  obtain ⟨S, hS⟩ : ∃ S, S = U₀ + κ * ‖x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = U₀ + κ * ‖v‖ ^ 2 := ⟨_, rfl⟩
  rw [← hS, ← hT] at w ⊢
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have ST : S ≤ T := by rw [hS, hT]; gcongr
  have T0 := S0.trans ST
  obtain ⟨a, ha⟩ : ∃ a, a = min S R := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = min T R := ⟨_, rfl⟩
  have cut := ph_cut R0 S0 ST
  rw [← hb] at cut
  rw [← ha, ← hb] at w ⊢
  have a0 : 0 ≤ a := by rw [ha]; exact le_min S0 R0
  have ab : a ≤ b := by rw [ha, hb]; exact min_le_min_right R ST
  have bT : b ≤ T := by rw [hb]; exact min_le_left _ _
  have b0 := a0.trans ab
  have g0 := norm_nonneg g
  have l1 : ‖v - x‖ ^ 2 ≤ ⟪v - x, v⟫ := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
    have := real_inner_comm x v; linarith
  have l2 : ⟪v - x, v⟫ ≤ ‖v‖ ^ 2 - ‖x‖ ^ 2 := by rw [inner_sub_left, real_inner_self_eq_norm_sq]; linarith
  -- the correlation of the damping and the noise
  have c1 : a * ⟪x, g⟫ ≤ b * ⟪v, g⟫ + 3 * (b * ‖v - x‖) * ‖g‖ := by
    have : a * ⟪x, g⟫ - b * ⟪v, g⟫ = ⟪a • x - b • v, g⟫ := by rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have k := (real_inner_le_norm (a • x - b • v) g).trans (mul_le_mul_of_nonneg_right w g0)
    linarith
  have c2 : 12 * (‖v - x‖ * ‖g‖) ≤ 1 / 2 * ⟪v - x, v⟫ + 72 * ‖g‖ ^ 2 := by nlinarith [sq_nonneg (‖v - x‖ - 12 * ‖g‖)]
  have c3 : 4 * κ * (a * ⟪x, g⟫) ≤ 4 * κ * b * ⟪v, g⟫ + κ * b * (1 / 2 * ⟪v - x, v⟫ + 72 * ‖g‖ ^ 2) := by
    calc _ ≤ 4 * κ * (b * ⟪v, g⟫ + 3 * (b * ‖v - x‖) * ‖g‖) := by gcongr
      _ = 4 * κ * b * ⟪v, g⟫ + κ * b * (12 * (‖v - x‖ * ‖g‖)) := by ring
      _ ≤ _ := by gcongr
  -- the square of the noise
  have q1 : ⟪x, g⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖g‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm x g).trans (by gcongr)) 2
  have q2 : (‖g‖ ^ 2) ^ 2 ≤ n₁ ^ 2 * ‖g‖ ^ 2 := by
    rw [sq (‖g‖ ^ 2)]; gcongr
  have q3 : 3 * (κ * (2 * ⟪x, g⟫ + ‖g‖ ^ 2)) ^ 2 ≤ 24 * κ * T * ‖g‖ ^ 2 + 6 * κ ^ 2 * n₁ ^ 2 * ‖g‖ ^ 2 := by
    have k : κ * ‖v‖ ^ 2 ≤ T := by rw [hT]; linarith
    calc _ ≤ 3 * κ ^ 2 * (8 * ⟪x, g⟫ ^ 2 + 2 * (‖g‖ ^ 2) ^ 2) := by nlinarith [sq_nonneg (κ * (2 * ⟪x, g⟫ - ‖g‖ ^ 2))]
      _ ≤ 3 * κ ^ 2 * (8 * (‖v‖ ^ 2 * ‖g‖ ^ 2) + 2 * (n₁ ^ 2 * ‖g‖ ^ 2)) := by gcongr
      _ = 24 * κ * (κ * ‖v‖ ^ 2) * ‖g‖ ^ 2 + 6 * κ ^ 2 * n₁ ^ 2 * ‖g‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have r1 : κ * b * ⟪v - x, v⟫ ≤ b * (T - S) := by
    have : T - S = κ * (‖v‖ ^ 2 - ‖x‖ ^ 2) := by rw [hS, hT]; ring
    rw [this]
    calc _ = κ * b * ⟪v - x, v⟫ := rfl
      _ ≤ κ * b * (‖v‖ ^ 2 - ‖x‖ ^ 2) := by gcongr
      _ = _ := by ring
  have r2 : a * κ * ‖g‖ ^ 2 ≤ T * κ * ‖g‖ ^ 2 := by gcongr; exact ab.trans bT
  have r3 : a * D ≤ T * D := by gcongr; exact ab.trans bT
  have r4 : κ * b * (72 * ‖g‖ ^ 2) ≤ κ * T * (72 * ‖g‖ ^ 2) := by gcongr
  nlinarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The refresh.** `e` is the energy after the step. -/
theorem gau {R S₀ X C₀ : ℝ} (R0 : 0 ≤ R) (B : E) {e : E → ℝ} (e0 : ∀ ζ, 0 ≤ e ζ) (he : ∀ ζ, e ζ ≤ S₀ + X + ⟪ζ, B⟫ + C₀ * ‖ζ‖ ^ 2) :
    ∫ ζ, ph R (e ζ) ∂stdGaussian E ≤ ph R S₀ + 2 * min S₀ R * (X + C₀ * Module.finrank ℝ E) + 3 * X ^ 2 + 3 * ‖B‖ ^ 2 +
      3 * C₀ ^ 2 * (Module.finrank ℝ E * (Module.finrank ℝ E + 2)) := by
  obtain ⟨n2, n4⟩ := SphereMoments.norm_moments (E := E)
  have i2 : Integrable (fun ζ : E => ‖ζ‖ ^ 2) (stdGaussian E) := (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp IsGaussian.memLp_two_id
  have i4 : Integrable (fun ζ : E => ‖ζ‖ ^ 4) (stdGaussian E) := by
    have := (IsGaussian.memLp_id (stdGaussian E) 4 (by norm_num)).integrable_norm_pow (by norm_num)
    simpa using this
  obtain ⟨g1, g2, g3⟩ := NoiseLimit.gm B
  have l1 : Integrable (fun ζ : E => ⟪B, ζ⟫) (stdGaussian E) := g1.integrable one_le_two
  have l2 : Integrable (fun ζ : E => ⟪B, ζ⟫ ^ 2) (stdGaussian E) := g1.integrable_sq
  have bd : ∀ ζ : E, ph R (e ζ) ≤ (ph R S₀ + 2 * min S₀ R * X + 3 * X ^ 2) + 2 * min S₀ R * ⟪B, ζ⟫ + 2 * min S₀ R * C₀ * ‖ζ‖ ^ 2 + 3 * ⟪B, ζ⟫ ^ 2 +
      3 * C₀ ^ 2 * ‖ζ‖ ^ 4 := fun ζ => by
    refine (ph_mono R0 (e0 ζ) (he ζ)).trans ((ph_tay S₀ _).trans ?_)
    rw [real_inner_comm]
    nlinarith [sq_nonneg (X - ⟪B, ζ⟫), sq_nonneg (X - C₀ * ‖ζ‖ ^ 2), sq_nonneg (⟪B, ζ⟫ - C₀ * ‖ζ‖ ^ 2)]
  obtain ⟨x₀, h0⟩ : ∃ x, x = ph R S₀ + 2 * min S₀ R * X + 3 * X ^ 2 := ⟨_, rfl⟩
  rw [← h0] at bd
  have j1 : Integrable (fun ζ : E => 2 * min S₀ R * ⟪B, ζ⟫) (stdGaussian E) := l1.const_mul _
  have j2 : Integrable (fun ζ : E => 2 * min S₀ R * C₀ * ‖ζ‖ ^ 2) (stdGaussian E) := i2.const_mul _
  have j3 : Integrable (fun ζ : E => 3 * ⟪B, ζ⟫ ^ 2) (stdGaussian E) := l2.const_mul _
  have j4 : Integrable (fun ζ : E => 3 * C₀ ^ 2 * ‖ζ‖ ^ 4) (stdGaussian E) := i4.const_mul _
  have a1 : Integrable (fun ζ : E => x₀ + 2 * min S₀ R * ⟪B, ζ⟫) (stdGaussian E) := (integrable_const _).add j1
  have a2 : Integrable (fun ζ : E => x₀ + 2 * min S₀ R * ⟪B, ζ⟫ + 2 * min S₀ R * C₀ * ‖ζ‖ ^ 2) (stdGaussian E) := a1.add j2
  have a3 : Integrable (fun ζ : E => x₀ + 2 * min S₀ R * ⟪B, ζ⟫ + 2 * min S₀ R * C₀ * ‖ζ‖ ^ 2 + 3 * ⟪B, ζ⟫ ^ 2) (stdGaussian E) := a2.add j3
  have a4 : Integrable (fun ζ : E => x₀ + 2 * min S₀ R * ⟪B, ζ⟫ + 2 * min S₀ R * C₀ * ‖ζ‖ ^ 2 + 3 * ⟪B, ζ⟫ ^ 2 + 3 * C₀ ^ 2 * ‖ζ‖ ^ 4) (stdGaussian E) :=
    a3.add j4
  refine (integral_mono_of_nonneg (.of_forall fun ζ => (ph_size R0 (e0 ζ)).1) a4 (.of_forall bd)).trans (le_of_eq ?_)
  rw [integral_add a3 j4, integral_add a2 j3, integral_add a1 j2, integral_add (integrable_const _) j1,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, n2, n4, g2, g3, probReal_univ, smul_eq_mul, h0]
  ring

end RTS.GsrPhi
