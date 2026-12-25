import RTS.LargeData.LongRuns.LongRunDrift
import RTS.LargeData.LongRuns.GuardedChain
import RTS.LargeData.ReferencePath.RunMaximum

/-!
# The ball of the safeguard (paper: `prop:long-runs`)

The safeguard returns the chain to the point `q₀` when its midpoint leaves a ball around `q₀`. The point `q₀` is within `C e` of the mode. Here are the facts about the function `Vq` and
the ball that the bound for the chain with the safeguard uses.

* `ball`: the states whose midpoint is in a ball;
* `top`, `far`: the function `Vq` at a state near the mode, and outside the ball of the safeguard;
* `small`: the condition on the radius of the safeguard;
* `reg`: the states in the ball that are near the mode in the units of the posterior and have a bounded velocity;
* `reg_out`: a start with bounded fourth moments is in this region except with a small probability.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLongRun

open BigDefs BigLongPos BigLongDrift
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The states whose midpoint is within `r` of the point `m`. -/
def ball (h : ℝ) (m : E) (r : ℝ) : Set (E × E) := {z | ‖mid h z - m‖ ≤ r}

/-- The states in the ball of radius `r'` around `q₀` whose midpoint is within `R e` of `m` and whose velocity is at most `R`. -/
def reg (h : ℝ) (q₀ m : E) (r' R e : ℝ) : Set (E × E) := {z | z ∈ ball h q₀ r' ∧ ‖mid h z - m‖ ≤ R * e ∧ ‖z.2‖ ≤ R}

theorem mid_zero (h : ℝ) (m : E) : mid h ((m, 0) : E × E) = m := by simp [mid]

theorem mode_mem (h : ℝ) (m : E) {r : ℝ} (r0 : 0 ≤ r) : ((m, 0) : E × E) ∈ ball h m r := by
  change ‖mid h ((m, 0) : E × E) - m‖ ≤ r
  rw [mid_zero, sub_self, norm_zero]; exact r0

theorem ball_sub {h r' : ℝ} {q₀ m : E} (hq : ‖q₀ - m‖ ≤ r') {z : E × E} (hz : z ∈ ball h q₀ r') : z ∈ ball h m (2 * r') := by
  have hz' : ‖mid h z - q₀‖ ≤ r' := hz
  have k1 := norm_sub_le_norm_sub_add_norm_sub (mid h z) q₀ m
  change ‖mid h z - m‖ ≤ 2 * r'
  linarith

theorem reg_mem (h : ℝ) {q₀ m : E} {r' R e : ℝ} (r0 : 0 ≤ r') (R0 : 0 ≤ R) (hq : ‖q₀ - m‖ ≤ R * e) : ((q₀, 0) : E × E) ∈ reg h q₀ m r' R e := by
  refine ⟨mode_mem h q₀ r0, by rw [mid_zero]; exact hq, ?_⟩
  change ‖(0 : E)‖ ≤ R
  rw [norm_zero]; exact R0

theorem mid_cont (h : ℝ) (m : E) : Continuous fun z : E × E => ‖mid h z - m‖ := by unfold mid; fun_prop

section meas

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ball_meas (h : ℝ) (m : E) (r : ℝ) : MeasurableSet (ball h m r) := measurableSet_le (mid_cont h m).measurable measurable_const

theorem reg_meas (h : ℝ) (q₀ m : E) (r' R e : ℝ) : MeasurableSet (reg h q₀ m r' R e) :=
  (ball_meas h q₀ r').inter ((measurableSet_le (mid_cont h m).measurable measurable_const).inter (measurableSet_le continuous_snd.norm.measurable measurable_const))

/-- The fourth powers of the distance from the mode, in the units of the posterior, and of the velocity. -/
theorem quart_meas (h N : ℝ) (m : E) : Measurable fun z : E × E => (√N * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4 :=
  (((continuous_const.mul (mid_cont h m)).pow 4).add (continuous_snd.norm.pow 4)).measurable

/-- **A start with fourth moments of at most `C₀`** is outside the region `reg` with a probability of at most `ε / 4`, if `R` is at least `1` and `4 C₀ / ε` and the radius `r'` of the
ball is at least `(R + C₀) N ^ (-1/2)`. -/
theorem reg_out {h N : ℝ} {q₀ m : E} {r' R C₀ ε : ℝ} (N0 : 0 < N) (ε0 : 0 < ε) (C00 : 0 ≤ C₀) (R1 : 1 ≤ R) (hR : 4 * C₀ / ε ≤ R) (r0 : 0 ≤ r') (hr : (R + C₀) ^ 2 ≤ N * r' ^ 2)
    (hq : √N * ‖q₀ - m‖ ≤ C₀) (μ : Measure (E × E)) [IsProbabilityMeasure μ]
    (hμ : ∫⁻ z, ENNReal.ofReal ((√N * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀) : μ.real (reg h q₀ m r' R (√N)⁻¹)ᶜ ≤ ε / 4 := by
  have s0 : 0 < √N := Real.sqrt_pos.mpr N0
  have R4 : C₀ / R ^ 4 ≤ ε / 4 := by
    have k1 : R ≤ R ^ 4 := le_self_pow₀ R1 (by norm_num)
    have k2 : 4 * C₀ / ε ≤ R ^ 4 := hR.trans k1
    rw [div_le_iff₀ ε0] at k2
    rw [div_le_iff₀ (by positivity)]; linarith
  have rr : R + C₀ ≤ √N * r' := by
    rw [← Real.sqrt_sq r0, ← Real.sqrt_mul N0.le]; exact Real.le_sqrt_of_sq_le hr
  refine le_trans (ENNReal.toReal_le_of_le_ofReal (by positivity) (BigAlgoMax.markov (quart_meas h N m) (show 0 < R ^ 4 by positivity) hμ fun z hz => ?_)) R4
  have hz' : R ≤ √N * ‖mid h z - m‖ ∨ R ≤ ‖z.2‖ := by
    by_contra x
    rw [not_or, not_le, not_le] at x
    refine hz ⟨?_, ?_, x.2.le⟩
    · have k1 := norm_sub_le_norm_sub_add_norm_sub (mid h z) m q₀
      rw [norm_sub_rev m q₀] at k1
      have k2 := mul_le_mul_of_nonneg_left k1 s0.le
      have k3 : √N * ‖mid h z - q₀‖ ≤ √N * r' := by linarith [x.1]
      exact le_of_mul_le_mul_left k3 s0
    · rw [← div_eq_mul_inv, le_div_iff₀ s0]; linarith [x.1]
  rcases hz' with hz | hz
  · exact (pow_le_pow_left₀ (by linarith) hz 4).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_left₀ (by linarith) hz 4).trans (le_add_of_nonneg_left (by positivity))

end meas

/-! ### The function `Vq` and the ball -/

theorem quart {x : ℝ} (x0 : 0 ≤ x) {q : ℕ} (hq : 1 ≤ q) : x ^ 4 ≤ 1 + x ^ (2 * (q + 1)) := by
  rcases le_total x 1 with h | h
  · have k1 : x ^ 4 ≤ 1 := pow_le_one₀ x0 h
    have k2 := pow_nonneg x0 (2 * (q + 1))
    linarith
  · have := pow_le_pow_right₀ h (show 4 ≤ 2 * (q + 1) by omega)
    linarith

/-- **The condition on the radius of the safeguard.** -/
theorem small {q : ℕ} (hq : 1 ≤ q) {e r' A₀ g c₂ : ℝ} (e0 : 0 < e) (r0 : 0 < r') (r1 : r' ≤ 1) (A1 : 1 ≤ A₀) (he : A₀ * e ≤ r' ^ 2) (hg : 4 * g ≤ A₀ * c₂) (c0 : 0 ≤ c₂) :
    g * (e / r') ^ (2 * (q + 1)) ≤ c₂ * e ^ 2 / 4 := by
  have k1 : e ≤ r' := by
    calc e ≤ A₀ * e := le_mul_of_one_le_left e0.le A1
      _ ≤ r' * r' := by rw [← sq]; exact he
      _ ≤ r' * 1 := by gcongr
      _ = r' := mul_one _
  have x1 : e / r' ≤ 1 := (div_le_one r0).mpr k1
  have k2 : (e / r') ^ (2 * (q + 1)) ≤ (e / r') ^ 4 := pow_le_pow_of_le_one (by positivity) x1 (by omega)
  have k3 : A₀ * (e / r') ^ 4 ≤ e ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc A₀ * e ^ 4 ≤ A₀ * e ^ 4 * A₀ := le_mul_of_one_le_right (by positivity) A1
      _ = e ^ 2 * (A₀ * e) ^ 2 := by ring
      _ ≤ e ^ 2 * (r' ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have k4 : 0 ≤ (e / r') ^ (2 * (q + 1)) := by positivity
  calc _ = 4 * g * (e / r') ^ (2 * (q + 1)) / 4 := by ring
    _ ≤ A₀ * c₂ * (e / r') ^ (2 * (q + 1)) / 4 := by gcongr
    _ ≤ A₀ * c₂ * (e / r') ^ 4 / 4 := by gcongr
    _ = c₂ * (A₀ * (e / r') ^ 4) / 4 := by ring
    _ ≤ _ := by gcongr

variable [FiniteDimensional ℝ E] {B : Type*} [Fintype B] {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E}
  {h c σ e C α b₀ l Λ : ℝ}

/-- **The function `Vq` at a state near the mode.** -/
theorem top (D : Cmp p H s n K m q₀ h c σ e C α) (L : Low H h e b₀ l) (Λ0 : 0 ≤ Λ) (q : ℕ) {R : ℝ} (R0 : 0 ≤ R) {z : E × E} (h1 : ‖mid h z - m‖ ≤ R * e) (h2 : ‖z.2‖ ≤ R) :
    Vq p H K m h c e q Λ z ≤ ((C * (1 + C / α) ^ 2) ^ (q + 1) + Λ) * (1 + R) ^ (4 * (q + 1)) := by
  have a0 := D.α0
  have C0 : 0 ≤ C := by linarith [D.C1]
  refine (Vq_top D L Λ0 q h1 h2).trans ?_
  have k1 : (C * (R * (1 + C / α)) ^ 2) ^ (q + 1) = (C * (1 + C / α) ^ 2) ^ (q + 1) * R ^ (2 * (q + 1)) := by
    rw [mul_pow R, show C * (R ^ 2 * (1 + C / α) ^ 2) = (C * (1 + C / α) ^ 2) * R ^ 2 by ring, mul_pow, ← pow_mul]
  have k2 : R ^ (2 * (q + 1)) ≤ (1 + R) ^ (4 * (q + 1)) := (pow_le_pow_left₀ R0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have k3 : R ^ (4 * (q + 1)) ≤ (1 + R) ^ (4 * (q + 1)) := pow_le_pow_left₀ R0 (by linarith) _
  rw [k1, add_mul]
  gcongr

/-- **The function `Vq` is large outside the ball.** -/
theorem far (D : Cmp p H s n K m q₀ h c σ e C α) (L : Low H h e b₀ l) (Λ1 : 1 ≤ Λ) (q : ℕ) {r' : ℝ} (r0 : 0 < r') (he : C * e ≤ r' / 2) {z : E × E} (hz : z ∉ ball h q₀ r') :
    1 ≤ 2 ^ (2 * (q + 1)) * ((1 / l) ^ (q + 1) + (C / α) ^ (2 * (q + 1))) * 2 ^ (2 * (q + 1)) * (e / r') ^ (2 * (q + 1)) * (Vq p H K m h c e q Λ z + 1) := by
  have e0 := D.e0
  have hz' : r' < ‖mid h z - q₀‖ := not_le.mp hz
  have k1 := norm_sub_le_norm_sub_add_norm_sub (mid h z) m q₀
  rw [norm_sub_rev m q₀] at k1
  have k2 := Vq_low D L Λ1 q z
  have k3 : (r' / 2 / e) ^ (2 * (q + 1)) ≤ (‖mid h z - m‖ / e) ^ (2 * (q + 1)) := by
    gcongr; linarith [D.hq]
  have k4 : 2 ^ (2 * (q + 1)) * (e / r') ^ (2 * (q + 1)) * (r' / 2 / e) ^ (2 * (q + 1)) = 1 := by
    rw [← mul_pow, ← mul_pow, show 2 * (e / r') * (r' / 2 / e) = 1 by field_simp, one_pow]
  calc (1 : ℝ) = 2 ^ (2 * (q + 1)) * (e / r') ^ (2 * (q + 1)) * (r' / 2 / e) ^ (2 * (q + 1)) := k4.symm
    _ ≤ 2 ^ (2 * (q + 1)) * (e / r') ^ (2 * (q + 1)) * (2 ^ (2 * (q + 1)) * ((1 / l) ^ (q + 1) + (C / α) ^ (2 * (q + 1))) * (Vq p H K m h c e q Λ z + 1)) := by
        gcongr; exact k3.trans k2
    _ = _ := by ring

end RTS.BigLongRun
