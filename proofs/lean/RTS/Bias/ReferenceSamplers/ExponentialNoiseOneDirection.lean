import RTS.Bias.ReferenceSamplers.FastGrowingNoise
import RTS.Bias.ReferenceSamplers.GaussianGrowthNoise

/-!
# The ray tracer has no stationary law when the noise level grows exponentially in one direction (used for `app:state`)

The noise level at the midpoint `y` is at least `S e^{β y·b}` for a unit vector `b`. The level function is `ℓ(y) = y·b - C
log(1 + |y|²)` with `C = 2/β`. On `{ℓ ≥ R}` the noise dominates the score, the direction after the kick is nearly that of the
noise, and `(ℓ - R)₊²` increases on average. By `TextDirEscape.level_null` a stationary law gives no mass to this set. The
chain enters it from every state. `no_law` is this argument for a general increment, and `loglinear` applies it to the ray
tracer without refreshes.
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.TextDirHalf

open Sampler ProductStart TextDirEscape

/-! ### Real inequalities -/

theorem log_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : log (1 + a) - log (1 + b) ≤ (a - b) / (1 + b) := by
  rw [← log_div (by linarith) (by linarith)]
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp; ring

/-- The gain of the squared positive part. -/
theorem pos_sq {a Δ Λ x e h : ℝ} (a0 : 0 ≤ a) (h1 : Λ ≤ Δ) (h2 : |Λ - x| ≤ e) (h3 : |x| ≤ h) :
    a ^ 2 + 2 * a * Λ + max x 0 ^ 2 - 2 * h * e ≤ max (a + Δ) 0 ^ 2 := by
  have s1 : a ^ 2 + 2 * a * Δ + max Δ 0 ^ 2 ≤ max (a + Δ) 0 ^ 2 := by
    rcases le_or_gt 0 (a + Δ) with h | h
    · rw [max_eq_left h]
      have : max Δ 0 ^ 2 ≤ Δ ^ 2 := by
        rcases le_total Δ 0 with d | d
        · rw [max_eq_right d]; nlinarith
        · rw [max_eq_left d]
      nlinarith
    · rw [max_eq_right h.le, max_eq_right (by linarith : Δ ≤ 0)]; nlinarith
  have s2 : max Λ 0 ^ 2 ≤ max Δ 0 ^ 2 := by gcongr
  have s3 : max x 0 ^ 2 - 2 * h * e ≤ max Λ 0 ^ 2 := by
    have x0 : 0 ≤ max x 0 := le_max_right _ _
    have xh : max x 0 ≤ h := max_le ((le_abs_self x).trans h3) ((abs_nonneg x).trans h3)
    have e0 : 0 ≤ e := (abs_nonneg _).trans h2
    have t : max x 0 ^ 2 + 2 * max x 0 * (Λ - x) ≤ max Λ 0 ^ 2 := by
      have l0 : 0 ≤ max Λ 0 := le_max_right _ _
      have l1 : Λ ≤ max Λ 0 := le_max_left _ _
      rcases le_total x 0 with d | d
      · rw [max_eq_right d]; nlinarith
      · rw [max_eq_left d]; nlinarith [sq_nonneg (max Λ 0 - x), mul_le_mul_of_nonneg_left l1 d]
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp h2).1 x0, mul_le_mul_of_nonneg_right xh e0]
  nlinarith [mul_le_mul_of_nonneg_left h1 a0]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The level function. -/
noncomputable def lev (C : ℝ) (b y : E) : ℝ := ⟪y, b⟫ - C * log (1 + ‖y‖ ^ 2)

omit [InnerProductSpace ℝ E] in
theorem log_norm (x y : E) : log (1 + ‖x‖ ^ 2) - log (1 + ‖y‖ ^ 2) ≤ ‖x - y‖ + ‖x - y‖ ^ 2 := by
  refine (log_step (sq_nonneg _) (sq_nonneg _)).trans ?_
  have t : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by have := norm_add_le y (x - y); rwa [add_sub_cancel] at this
  rw [div_le_iff₀ (by positivity)]
  have d0 := norm_nonneg (x - y)
  have : ‖x‖ ^ 2 ≤ (‖y‖ + ‖x - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) t 2
  nlinarith [mul_nonneg d0 (sq_nonneg (‖y‖ - 1)), mul_nonneg (sq_nonneg ‖x - y‖) (sq_nonneg ‖y‖)]

theorem lev_step {C : ℝ} (C0 : 0 ≤ C) {b : E} (hb : ‖b‖ = 1) (x y : E) : |lev C b x - lev C b y| ≤ ‖x - y‖ + C *
    (‖x - y‖ + ‖x - y‖ ^ 2) := by
  have i : |⟪x - y, b⟫| ≤ ‖x - y‖ := by simpa only [hb, mul_one] using abs_real_inner_le_norm (x - y) b
  have l1 := log_norm x y
  have l2 := log_norm y x
  rw [norm_sub_rev] at l2
  rw [inner_sub_left] at i
  obtain ⟨i1, i2⟩ := abs_le.mp i
  unfold lev
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left l1 C0, mul_le_mul_of_nonneg_left l2 C0]

/-- The gain at one value of the noise, for an increment `h v` with `|v| ≤ 1` and a comparison vector `θ` with `|θ| ≤ 1`. -/
theorem lev_gain {C h R : ℝ} (C0 : 0 ≤ C) (h0 : 0 < h) (R1 : 1 ≤ R) {b : E} (hb : ‖b‖ = 1) {y : E} (hy : R ≤ lev C b y)
    {v θ : E} (hv : ‖v‖ ≤ 1) (hθ : ‖θ‖ ≤ 1) :
    (lev C b y - R) ^ 2 + 2 * (lev C b y - R) * (h * ⟪b, v⟫ - C * (2 * h * ⟪y, v⟫ + h ^ 2) / (1 + ‖y‖ ^ 2)) +
      h ^ 2 * max ⟪θ, b⟫ 0 ^ 2 - 2 * h * (h * ‖v - θ‖ + C * (2 * h + h ^ 2) / R) ≤ max (lev C b (y + h • v) - R) 0 ^ 2 := by
  have yb : |⟪y, b⟫| ≤ ‖y‖ := by simpa only [hb, mul_one] using abs_real_inner_le_norm y b
  have L0 : 0 ≤ C * log (1 + ‖y‖ ^ 2) := mul_nonneg C0 (log_nonneg (by nlinarith [sq_nonneg ‖y‖]))
  have yR : R ≤ ‖y‖ := by unfold lev at hy; linarith [(abs_le.mp yb).2]
  have y1 : 1 ≤ ‖y‖ := R1.trans yR
  have y0 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have Y : |⟪y, v⟫| ≤ ‖y‖ := (abs_real_inner_le_norm y v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have q : |⟪θ, b⟫| ≤ 1 := by
    have := abs_real_inner_le_norm θ b
    rw [hb, mul_one] at this; exact this.trans hθ
  have sq : ‖y + h • v‖ ^ 2 - ‖y‖ ^ 2 ≤ 2 * h * ⟪y, v⟫ + h ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, norm_of_nonneg h0.le, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) (norm_nonneg v) hv) (sq_nonneg h)]
  have low : h * ⟪b, v⟫ - C * (2 * h * ⟪y, v⟫ + h ^ 2) / (1 + ‖y‖ ^ 2) ≤ lev C b (y + h • v) - lev C b y := by
    have l := mul_le_mul_of_nonneg_left ((log_step (sq_nonneg ‖y + h • v‖) (sq_nonneg ‖y‖)).trans
      (div_le_div_of_nonneg_right sq y0.le)) C0
    unfold lev
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm b v]
    rw [← mul_div_assoc] at l
    linarith
  have err : |C * (2 * h * ⟪y, v⟫ + h ^ 2) / (1 + ‖y‖ ^ 2)| ≤ C * (2 * h + h ^ 2) / R := by
    rw [abs_div, abs_of_pos y0, abs_mul, abs_of_nonneg C0, div_le_div_iff₀ y0 (by linarith), mul_assoc C, mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ C0
    have a1 : |2 * h * ⟪y, v⟫ + h ^ 2| ≤ 2 * h * ‖y‖ + h ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * h), abs_of_nonneg (sq_nonneg h)]; gcongr
    calc |2 * h * ⟪y, v⟫ + h ^ 2| * R ≤ (2 * h * ‖y‖ + h ^ 2) * ‖y‖ := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg h) (by nlinarith : 0 ≤ ‖y‖ ^ 2 - ‖y‖)]
  have dist : |h * ⟪b, v⟫ - C * (2 * h * ⟪y, v⟫ + h ^ 2) / (1 + ‖y‖ ^ 2) - h * ⟪θ, b⟫| ≤
      h * ‖v - θ‖ + C * (2 * h + h ^ 2) / R := by
    have w : |⟪b, v⟫ - ⟪θ, b⟫| ≤ ‖v - θ‖ := by
      have := abs_real_inner_le_norm (v - θ) b
      rwa [hb, mul_one, inner_sub_left, real_inner_comm b v] at this
    have e1 : h * ⟪b, v⟫ - C * (2 * h * ⟪y, v⟫ + h ^ 2) / (1 + ‖y‖ ^ 2) - h * ⟪θ, b⟫ =
        h * (⟪b, v⟫ - ⟪θ, b⟫) - C * (2 * h * ⟪y, v⟫ + h ^ 2) / (1 + ‖y‖ ^ 2) := by ring
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ?_ err)
    rw [abs_mul, abs_of_pos h0]; gcongr
  have hq : |h * ⟪θ, b⟫| ≤ h := by rw [abs_mul, abs_of_pos h0]; nlinarith
  have P := pos_sq (a := lev C b y - R) (by linarith) low dist hq
  have e2 : max (h * ⟪θ, b⟫) 0 ^ 2 = h ^ 2 * max ⟪θ, b⟫ 0 ^ 2 := by
    rw [← mul_pow, mul_max_of_nonneg _ _ h0.le, mul_zero]
  have e3 : lev C b y - R + (lev C b (y + h • v) - lev C b y) = lev C b (y + h • v) - R := by ring
  rwa [e2, e3] at P

section mean

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The positive part of a component of a uniform direction has the second moment `1/(2D)`. -/
theorem half_second [Nontrivial E] (e₀ : Dir E) {b : E} (hb : ‖b‖ = 1) :
    ∫ ζ, max ⟪(dir e₀ ζ : E), b⟫ 0 ^ 2 ∂stdGaussian E = 1 / (2 * Module.finrank ℝ E) := by
  have h1 : ∫ ζ, max ⟪(dir e₀ ζ : E), b⟫ 0 ^ 2 ∂stdGaussian E = ∫ u : Dir E, max ⟪(u : E), b⟫ 0 ^ 2 ∂unif E := by
    rw [← dir_law e₀, integral_map (dir_meas e₀).aemeasurable (by fun_prop)]
  have h2 : ∫ u : Dir E, max ⟪(u : E), b⟫ 0 ^ 2 ∂unif E = ∫ u : Dir E, max (-⟪(u : E), b⟫) 0 ^ 2 ∂unif E := by
    conv_lhs => rw [← (unif_neg (E := E)).map_eq]
    rw [integral_map (unif_neg (E := E)).measurable.aemeasurable (by fun_prop)]
    exact integral_congr_ae (.of_forall fun u => by simp)
  have i1 : Integrable (fun u : Dir E => max ⟪(u : E), b⟫ 0 ^ 2) (unif E) := SphereMoments.integrable_dir (by fun_prop)
  have i2 : Integrable (fun u : Dir E => max (-⟪(u : E), b⟫) 0 ^ 2) (unif E) := SphereMoments.integrable_dir (by fun_prop)
  have h3 := SphereMoments.second (E := E) b
  have e : ∀ u : Dir E, ⟪(u : E), b⟫ ^ 2 = max ⟪(u : E), b⟫ 0 ^ 2 + max (-⟪(u : E), b⟫) 0 ^ 2 := fun u => by
    rcases le_total ⟪(u : E), b⟫ 0 with d | d
    · rw [max_eq_right d, max_eq_left (by linarith)]; ring
    · rw [max_eq_left d, max_eq_right (by linarith)]; ring
  simp only [e] at h3
  rw [integral_add i1 i2, ← h2, hb] at h3
  rw [h1]
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  field_simp at h3 ⊢
  linarith

section chain

variable {Ω : Type*} [MeasurableSpace Ω] {γ : Measure Ω} [IsProbabilityMeasure γ] {w θ : Ω → E}

/-- The mean gain of `(ℓ - R)₊²` when the increment `h w` has `|w| ≤ 1` and `w` is within `η` of a centred vector `θ` on
average. -/
theorem mean_gain (mw : Measurable w) (mθ : Measurable θ) (w1 : ∀ ω, ‖w ω‖ ≤ 1) (θ1 : ∀ ω, ‖θ ω‖ ≤ 1)
    (θ0 : ∀ c : E, ∫ ω, ⟪c, θ ω⟫ ∂γ = 0) {q η τ C h R : ℝ} (hη : ∫ ω, ‖w ω - θ ω‖ ∂γ ≤ η) (C0 : 0 ≤ C) (h0 : 0 < h)
    (R1 : 1 ≤ R) {b : E} (hb : ‖b‖ = 1) (hq : q ≤ ∫ ω, max ⟪θ ω, b⟫ 0 ^ 2 ∂γ) {y : E} (hy : R ≤ lev C b y)
    (hτ : ‖y‖ * η ≤ τ) (τ1 : τ ≤ 1)
    (small : (2 * h + 2 * h ^ 2) * τ + (2 * C + 2 * h * C) * (2 * h + h ^ 2) / R ≤ h ^ 2 * q / 2) :
    (lev C b y - R) ^ 2 + h ^ 2 * q / 2 ≤ ∫ ω, max (lev C b (y + h • w ω) - R) 0 ^ 2 ∂γ := by
  have yb : |⟪y, b⟫| ≤ ‖y‖ := by simpa only [hb, mul_one] using abs_real_inner_le_norm y b
  have L0 : 0 ≤ C * log (1 + ‖y‖ ^ 2) := mul_nonneg C0 (log_nonneg (by nlinarith [sq_nonneg ‖y‖]))
  obtain ⟨a, ha⟩ : ∃ a, a = lev C b y - R := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; linarith
  have ay : a ≤ ‖y‖ := by rw [ha]; unfold lev; linarith [(abs_le.mp yb).2]
  have yR : R ≤ ‖y‖ := by unfold lev at hy; linarith [(abs_le.mp yb).2]
  have y1 : 1 ≤ ‖y‖ := R1.trans yR
  have η0 : 0 ≤ η := (integral_nonneg fun ω => norm_nonneg _).trans hη
  have ητ : η ≤ τ := by nlinarith
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + ‖y‖ ^ 2 := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; positivity
  have bd : ∀ (c : E) (f : Ω → E), Measurable f → (∀ ω, ‖f ω‖ ≤ 1) → Integrable (fun ω => ⟪c, f ω⟫) γ := fun c f mf f1 =>
    Integrable.of_bound (by fun_prop) ‖c‖ (.of_forall fun ω =>
      (abs_real_inner_le_norm c (f ω)).trans (mul_le_of_le_one_right (norm_nonneg _) (f1 ω)))
  have iw : Integrable (fun ω => ‖w ω - θ ω‖) γ := Integrable.of_bound (by fun_prop) 2 (.of_forall fun ω => by
    rw [norm_norm]; linarith [norm_sub_le (w ω) (θ ω), w1 ω, θ1 ω])
  have along : ∀ c : E, |∫ ω, ⟪c, w ω⟫ ∂γ| ≤ ‖c‖ * η := fun c => by
    have e : ∫ ω, ⟪c, w ω⟫ ∂γ = ∫ ω, ⟪c, w ω - θ ω⟫ ∂γ := by
      simp only [inner_sub_right]
      rw [integral_sub (bd c w mw w1) (bd c θ mθ θ1), θ0, sub_zero]
    rw [e, ← norm_eq_abs]
    refine (norm_integral_le_of_norm_le (iw.const_mul ‖c‖) (.of_forall fun ω => abs_real_inner_le_norm _ _)).trans ?_
    rw [integral_const_mul]; gcongr
  have X := along b
  have Y := along y
  rw [hb, one_mul] at X
  have iq : Integrable (fun ω => max ⟪θ ω, b⟫ 0 ^ 2) γ := Integrable.of_bound (by fun_prop) 1 (.of_forall fun ω => by
    have h1 := abs_real_inner_le_norm (θ ω) b
    rw [hb, mul_one] at h1
    have h2 : max ⟪θ ω, b⟫ 0 ≤ 1 := max_le ((le_abs_self _).trans (h1.trans (θ1 ω))) zero_le_one
    rw [norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (le_max_right _ _) h2)
  have ml : Measurable fun x : E => max (lev C b x - R) 0 ^ 2 := by unfold lev; fun_prop
  have iG : Integrable (fun ω => max (lev C b (y + h • w ω) - R) 0 ^ 2) γ := by
    refine Integrable.of_bound (ml.comp (by fun_prop : Measurable fun ω => y + h • w ω)).aestronglyMeasurable
      ((a + (h + C * (h + h ^ 2))) ^ 2) (.of_forall fun ω => ?_)
    rw [norm_of_nonneg (sq_nonneg _)]
    have s := lev_step C0 hb (y + h • w ω) y
    have n : ‖h • w ω‖ ≤ h := by rw [norm_smul, norm_of_nonneg h0.le]; exact mul_le_of_le_one_right h0.le (w1 ω)
    rw [add_sub_cancel_left] at s
    have s' : ‖h • w ω‖ + C * (‖h • w ω‖ + ‖h • w ω‖ ^ 2) ≤ h + C * (h + h ^ 2) := by gcongr
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
    rw [ha]; linarith [(abs_le.mp s).2]
  -- the pointwise lower bound, integrated
  obtain ⟨ε, hε⟩ : ∃ ε, ε = C * (2 * h + h ^ 2) / R := ⟨_, rfl⟩
  have pt : ∀ ω, a ^ 2 - 2 * a * C * h ^ 2 / N - 2 * h * ε + 2 * a * h * ⟪b, w ω⟫ + -(4 * a * C * h / N) * ⟪y, w ω⟫ +
      h ^ 2 * max ⟪θ ω, b⟫ 0 ^ 2 + -(2 * h ^ 2) * ‖w ω - θ ω‖ ≤ max (lev C b (y + h • w ω) - R) 0 ^ 2 := fun ω => by
    refine le_trans (le_of_eq ?_) (lev_gain C0 h0 R1 hb hy (w1 ω) (θ1 ω))
    rw [← ha, ← hN, ← hε]; field_simp; ring
  have I1 : Integrable (fun ω => a ^ 2 - 2 * a * C * h ^ 2 / N - 2 * h * ε + 2 * a * h * ⟪b, w ω⟫) γ :=
    (integrable_const _).add ((bd b w mw w1).const_mul _)
  have I2 : Integrable (fun ω => a ^ 2 - 2 * a * C * h ^ 2 / N - 2 * h * ε + 2 * a * h * ⟪b, w ω⟫ +
      -(4 * a * C * h / N) * ⟪y, w ω⟫) γ := I1.add ((bd y w mw w1).const_mul _)
  have I3 : Integrable (fun ω => a ^ 2 - 2 * a * C * h ^ 2 / N - 2 * h * ε + 2 * a * h * ⟪b, w ω⟫ +
      -(4 * a * C * h / N) * ⟪y, w ω⟫ + h ^ 2 * max ⟪θ ω, b⟫ 0 ^ 2) γ := I2.add (iq.const_mul _)
  have M := integral_mono (I3.add (iw.const_mul (-(2 * h ^ 2)))) iG pt
  simp only [Pi.add_apply] at M
  rw [integral_add I3 (iw.const_mul _), integral_add I2 (iq.const_mul _), integral_add I1 ((bd y w mw w1).const_mul _),
    integral_add (integrable_const _) ((bd b w mw w1).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul] at M
  rw [← ha]
  refine le_trans ?_ M
  generalize ∫ ω, ⟪b, w ω⟫ ∂γ = x at X ⊢
  generalize ∫ ω, ⟪y, w ω⟫ ∂γ = z at Y ⊢
  generalize ∫ ω, ‖w ω - θ ω‖ ∂γ = d at hη ⊢
  -- the four errors
  have aN : a / N ≤ 1 / R := by
    rw [div_le_div_iff₀ N0 (by linarith), one_mul, hN]
    have : a * R ≤ ‖y‖ * ‖y‖ := by gcongr
    nlinarith
  have E1 : -(2 * h * τ) ≤ 2 * a * h * x := by
    have : a * |x| ≤ τ := (mul_le_mul ay X (abs_nonneg _) (norm_nonneg y)).trans hτ
    have : -τ ≤ a * x := by nlinarith [neg_abs_le x]
    nlinarith
  have E2 : -(4 * C * h / R) ≤ -(4 * a * C * h / N) * z := by
    have z1 : z ≤ 1 := ((le_abs_self z).trans (Y.trans hτ)).trans τ1
    calc -(4 * C * h / R) = -(4 * C * h * (1 / R) * 1) := by ring
      _ ≤ -(4 * C * h * (a / N) * 1) := by gcongr
      _ ≤ -(4 * C * h * (a / N) * z) := by gcongr
      _ = _ := by ring
  have E3 : 2 * a * C * h ^ 2 / N ≤ 2 * C * h ^ 2 / R := by
    calc 2 * a * C * h ^ 2 / N = 2 * C * h ^ 2 * (a / N) := by ring
      _ ≤ 2 * C * h ^ 2 * (1 / R) := by gcongr
      _ = _ := by ring
  have E4 : -(2 * h ^ 2 * τ) ≤ -(2 * h ^ 2) * d := by
    nlinarith [mul_le_mul_of_nonneg_left (hη.trans ητ) (by positivity : 0 ≤ 2 * h ^ 2)]
  have E5 := mul_le_mul_of_nonneg_left hq (sq_nonneg h)
  have e5 : (2 * C + 2 * h * C) * (2 * h + h ^ 2) / R = 4 * C * h / R + 2 * C * h ^ 2 / R + 2 * h * ε := by rw [hε]; ring
  rw [e5] at small
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- The level that `n` steps towards `b` reach, each with the component `h/4`, exceeds every bound. -/
theorem reach_level {C h : ℝ} (C0 : 0 ≤ C) (h0 : 0 < h) (R p r : ℝ) (r0 : 0 ≤ r) :
    ∃ n : ℕ, R ≤ p + n * (h / 4) - C * log (1 + (r + n * h) ^ 2) := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (16 * (C + 1)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have Cε : C * ε ≤ 1 / 16 := by rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (8 * (R - p + (1 + r) / 8 + 2 * C * (-1 - log ε)) / h)
  refine ⟨n, ?_⟩
  rw [div_le_iff₀ h0] at hn
  obtain ⟨X, hX⟩ : ∃ X, X = r + n * h := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have l1 : log (1 + X ^ 2) ≤ 2 * (ε * (1 + X) - 1 - log ε) := by
    have a1 : log (1 + X ^ 2) ≤ log ((1 + X) ^ 2) := log_le_log (by positivity) (by nlinarith)
    have a2 := log_le_sub_one_of_pos (by positivity : 0 < ε * (1 + X))
    rw [log_mul ε0.ne' (by linarith)] at a2
    rw [log_pow] at a1; push_cast at a1; linarith
  have l2 : C * log (1 + X ^ 2) ≤ (1 + X) / 8 + 2 * C * (-1 - log ε) := by
    calc C * log (1 + X ^ 2) ≤ C * (2 * (ε * (1 + X) - 1 - log ε)) := by gcongr
      _ = 2 * (C * ε) * (1 + X) + 2 * C * (-1 - log ε) := by ring
      _ ≤ 2 * (1 / 16) * (1 + X) + 2 * C * (-1 - log ε) := by gcongr
      _ = _ := by ring
  rw [← hX]
  have : X = r + n * h := hX
  linarith

/-! ### A chain whose increments are close to a centred vector -/

/-- **A criterion for no stationary law.** A point `m z` of the state moves by `h w` with `|w| ≤ 1`. Where the level `ℓ` of `m
z` is high, `w` is so close to a fixed centred random vector `θ` that `|m z|` times the mean distance is small. From every
state, `w` has a component above `1/4` along `b` with positive probability. Then the chain has no stationary law. -/
theorem no_law {Z : Type*} [MeasurableSpace Z] {nx : Z → Ω → Z} (mn : Measurable fun p : Z × Ω => nx p.1 p.2) {m : Z → E}
    (mm : Measurable m) {W : Z → Ω → E} (mW : ∀ z, Measurable (W z)) {h : ℝ} (h0 : 0 < h)
    (move : ∀ z ω, m (nx z ω) = m z + h • W z ω) (W1 : ∀ z ω, ‖W z ω‖ ≤ 1) (mθ : Measurable θ) (θ1 : ∀ ω, ‖θ ω‖ ≤ 1)
    (θ0 : ∀ c : E, ∫ ω, ⟪c, θ ω⟫ ∂γ = 0) {b : E} (hb : ‖b‖ = 1) {q : ℝ} (q0 : 0 < q) (hq : q ≤ ∫ ω, max ⟪θ ω, b⟫ 0 ^ 2 ∂γ)
    {C : ℝ} (C0 : 0 ≤ C)
    (near : ∀ τ > 0, ∃ R, ∀ z, R ≤ lev C b (m z) → ‖m z‖ * ∫ ω, ‖W z ω - θ ω‖ ∂γ ≤ τ)
    (go : ∀ z, 0 < γ {ω | 1 / 4 < ⟪W z ω, b⟫}) (μ : Measure Z) [IsProbabilityMeasure μ] :
    (μ.prod γ).map (fun p => nx p.1 p.2) ≠ μ := by
  intro st
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = min 1 (h ^ 2 * q / 4 / (2 * h + 2 * h ^ 2)) := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; exact lt_min one_pos (by positivity)
  have τ1 : τ ≤ 1 := by rw [hτ]; exact min_le_left _ _
  have τ2 : (2 * h + 2 * h ^ 2) * τ ≤ h ^ 2 * q / 4 := by
    have : τ ≤ h ^ 2 * q / 4 / (2 * h + 2 * h ^ 2) := by rw [hτ]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  obtain ⟨r, hr⟩ := near τ τ0
  obtain ⟨r₂, hr₂⟩ : ∃ r, r = (2 * C + 2 * h * C) * (2 * h + h ^ 2) / (h ^ 2 * q / 4) := ⟨_, rfl⟩
  have r₂0 : 0 ≤ r₂ := by rw [hr₂]; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + r₂ + |r| := ⟨_, rfl⟩
  have R1 : 1 ≤ R := by linarith [abs_nonneg r]
  have R0 : 0 < R := by linarith
  have rR : r ≤ R := by linarith [le_abs_self r]
  have small : (2 * h + 2 * h ^ 2) * τ + (2 * C + 2 * h * C) * (2 * h + h ^ 2) / R ≤ h ^ 2 * q / 2 := by
    have a1 : (2 * C + 2 * h * C) * (2 * h + h ^ 2) / R ≤ h ^ 2 * q / 4 := by
      have : r₂ ≤ R := by linarith [abs_nonneg r]
      rw [hr₂, div_le_iff₀ (by positivity)] at this
      rw [div_le_iff₀ R0]; linarith
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = h + C * (h + h ^ 2) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have step : ∀ z ω, ‖h • W z ω‖ ≤ h := fun z ω => by
    rw [norm_smul, norm_of_nonneg h0.le]; exact mul_le_of_le_one_right h0.le (W1 z ω)
  have ml : Measurable (lev C b) := by unfold lev; fun_prop
  let G : ℝ → ℝ := fun t => max (t - R) 0 ^ 2
  have mG : Monotone G := fun a a' haa => by change max (a - R) 0 ^ 2 ≤ max (a' - R) 0 ^ 2; gcongr
  have null0 : μ {z | R ≤ lev C b (m z)} = 0 := by
    refine level_null (L := fun z => lev C b (m z)) (G := G) (δ := δ) (κ := h ^ 2 * q / 2) (A := 4 * δ) (M₀ := R + 2 * δ) mn st
      (ml.comp mm) δ0 (by positivity) (by positivity) (fun z ω => ?_) mG (fun t => sq_nonneg _) (fun t ht => ?_)
      (fun z hz => ?_) (fun M hM => ?_)
    · have s := lev_step C0 hb (m (nx z ω)) (m z)
      rw [move, add_sub_cancel_left] at s
      have n := step z ω
      simp only [move, hδ]
      exact s.trans (by gcongr)
    · change max (t - R) 0 ^ 2 = 0
      rw [max_eq_right (by linarith)]; norm_num
    · have hz' : R ≤ lev C b (m z) := hz
      simp only [move]
      have g1 : G (lev C b (m z)) = (lev C b (m z) - R) ^ 2 := by
        change max (lev C b (m z) - R) 0 ^ 2 = _
        rw [max_eq_left (by linarith)]
      rw [g1]
      exact mean_gain (mW z) mθ (W1 z) θ1 θ0 le_rfl C0 h0 R1 hb hq hz' (hr z (rR.trans hz')) τ1 small
    · change max (M - R) 0 ^ 2 - max (M - 2 * δ - R) 0 ^ 2 ≤ 4 * δ * M
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      nlinarith [mul_pos δ0 R0, sq_nonneg δ]
  have null : ∀ n : ℕ, μ {z | R ≤ ⟪m z, b⟫ + n * (h / 4) - C * log (1 + (‖m z‖ + n * h) ^ 2)} = 0 := fun n => by
    induction n with
    | zero =>
      refine measure_mono_null (fun z hz => ?_) null0
      simpa [lev] using hz
    | succ n ih =>
      refine null_back mn st (measurableSet_le measurable_const (by fun_prop)) (fun z hz => ?_) ih
      refine (go z).trans_le (measure_mono fun ω hω => ?_)
      have hω' : 1 / 4 < ⟪W z ω, b⟫ := hω
      simp only [mem_ofPred_eq] at hz ⊢
      push_cast at hz
      rw [move, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have nn : ‖m z + h • W z ω‖ ≤ ‖m z‖ + h := (norm_add_le _ _).trans (by gcongr; exact step z ω)
      have ll : log (1 + (‖m z + h • W z ω‖ + n * h) ^ 2) ≤ log (1 + (‖m z‖ + (n + 1) * h) ^ 2) := by
        refine log_le_log (by positivity) ?_
        have : ‖m z + h • W z ω‖ + n * h ≤ ‖m z‖ + (n + 1) * h := by linarith
        gcongr
      nlinarith [mul_le_mul_of_nonneg_left ll C0, mul_lt_mul_of_pos_left hω' h0]
  have all : (⋃ n : ℕ, {z | R ≤ ⟪m z, b⟫ + n * (h / 4) - C * log (1 + (‖m z‖ + n * h) ^ 2)}) = (univ : Set Z) :=
    eq_univ_of_forall fun z => mem_iUnion.mpr (reach_level C0 h0 R _ _ (norm_nonneg _))
  have := measure_iUnion_null null
  rw [all, measure_univ] at this
  exact one_ne_zero this

end chain

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Where `ℓ ≥ R`, the noise level exceeds `Q ((1 + K)(1 + |y|))⁴`. -/
theorem dominate {Q K S β C R : ℝ} (βC : β * C = 2) (S0 : 0 < S) (β0 : 0 < β) (Q0 : 0 ≤ Q) (K0 : 0 ≤ K)
    (hR : 4 * (Q * (1 + K) ^ 4) ≤ R * (S * β)) {b y : E} (hy : R ≤ lev C b y) :
    Q * ((1 + K) * (1 + ‖y‖)) ^ 4 ≤ S * exp (β * ⟪y, b⟫) := by
  have b1 : β * R + 2 * log (1 + ‖y‖ ^ 2) ≤ β * ⟪y, b⟫ := by
    have : β * R ≤ β * lev C b y := by gcongr
    unfold lev at this
    rw [mul_sub, ← mul_assoc, βC] at this; linarith
  have b2 : β * R * (1 + ‖y‖ ^ 2) ^ 2 ≤ exp (β * ⟪y, b⟫) := by
    refine le_trans ?_ (exp_le_exp.mpr b1)
    have e1 : exp (2 * log (1 + ‖y‖ ^ 2)) = (1 + ‖y‖ ^ 2) ^ 2 := by
      rw [two_mul, exp_add, exp_log (by positivity)]; ring
    rw [exp_add, e1]
    have : β * R ≤ exp (β * R) := by linarith [add_one_le_exp (β * R)]
    gcongr
  have b3 : (1 + ‖y‖) ^ 4 ≤ 4 * (1 + ‖y‖ ^ 2) ^ 2 := by
    have : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖y‖)]
    calc (1 + ‖y‖) ^ 4 = ((1 + ‖y‖) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (1 + ‖y‖ ^ 2)) ^ 2 := by gcongr
      _ = _ := by ring
  calc Q * ((1 + K) * (1 + ‖y‖)) ^ 4 = Q * (1 + K) ^ 4 * (1 + ‖y‖) ^ 4 := by ring
    _ ≤ Q * (1 + K) ^ 4 * (4 * (1 + ‖y‖ ^ 2) ^ 2) := by gcongr
    _ = 4 * (Q * (1 + K) ^ 4) * (1 + ‖y‖ ^ 2) ^ 2 := by ring
    _ ≤ R * (S * β) * (1 + ‖y‖ ^ 2) ^ 2 := by gcongr
    _ = S * (β * R * (1 + ‖y‖ ^ 2) ^ 2) := by ring
    _ ≤ _ := by gcongr

section step

variable {K S β h c : ℝ} {g : E → E} {σ : E → ℝ} {b : E}

/-- Where the level of the midpoint is high, the new direction is close to that of the noise. -/
theorem turn_near (hD : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (c0 : 0 < c) (K0 : 0 ≤ K) (hg : ∀ y, ‖g y‖ ≤ K * (1 + ‖y‖))
    (S0 : 0 < S) (β0 : 0 < β) (hσ : ∀ y, S * exp (β * ⟪y, b⟫) ≤ σ y) (e₀ : Dir E) {τ : ℝ} (τ0 : 0 < τ) :
    ∃ R, ∀ z : Phase E, R ≤ lev (2 / β) b (mid h z) →
      ‖mid h z‖ * ∫ ζ, ‖(turn h c g σ z ζ : E) - dir e₀ ζ‖ ∂stdGaussian E ≤ τ := by
  obtain ⟨k, hk⟩ : ∃ k, k = 1 + 6 / τ := ⟨_, rfl⟩
  have k1 : 1 ≤ k := by rw [hk]; linarith [show 0 < 6 / τ by positivity]
  have kτ : 6 ≤ k * τ := by rw [hk, add_mul, div_mul_cancel₀ _ τ0.ne']; linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 8 * Module.finrank ℝ E * k ^ 4 / (c * h) + 4 * k ^ 2 := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + 4 * (Q * (1 + K) ^ 4) / (S * β) := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  have RQ : 4 * (Q * (1 + K) ^ 4) ≤ R * (S * β) := by
    rw [← div_le_iff₀ (by positivity), hR]; linarith
  refine ⟨R, fun z hz => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 + K) * (1 + ‖mid h z‖) := ⟨_, rfl⟩
  have y0 := norm_nonneg (mid h z)
  have ρ1 : 1 ≤ ρ := by rw [hρ]; nlinarith
  have ρy : ‖mid h z‖ ≤ ρ := by rw [hρ]; nlinarith
  have hs : ‖g (mid h z)‖ ≤ ρ := (hg _).trans (by rw [hρ]; nlinarith)
  have hσ' : Q * ρ ^ 4 ≤ σ (mid h z) := by
    rw [hρ]; exact (dominate (mul_div_cancel₀ 2 β0.ne') S0 β0 Q0 K0 RQ hz).trans (hσ (mid h z))
  have F := TextDirFar.far hD (by positivity : 0 < c * h) k1 ρ1 hs (hQ ▸ hσ') z.2 e₀
  refine (mul_le_mul_of_nonneg_left F y0).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left kτ (by linarith : 0 ≤ ρ)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem noise_ne_zero (S0 : 0 < S) (hσ : ∀ y, S * exp (β * ⟪y, b⟫) ≤ σ y) (y : E) : σ y ≠ 0 :=
  (lt_of_lt_of_le (by positivity) (hσ y)).ne'

/-- **No stationary law when the noise level grows exponentially in one direction.** The score grows at most linearly, the step
`h > 0` is arbitrary and the dimension is at least two. -/
theorem loglinear (hD : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (c0 : 0 < c) (K0 : 0 ≤ K) (mg : Measurable g)
    (hg : ∀ y, ‖g y‖ ≤ K * (1 + ‖y‖)) (mσ : Measurable σ) (S0 : 0 < S) (β0 : 0 < β) (hb : ‖b‖ = 1)
    (hσ : ∀ y, S * exp (β * ⟪y, b⟫) ≤ σ y) (μ : Measure (Phase E)) [IsProbabilityMeasure μ] :
    (μ.prod (stdGaussian E)).map (fun p => next h c g σ p.1 p.2) ≠ μ := by
  have hE : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e₀⟩ := SphereMoments.dir_nonempty (E := E)
  have mt := measurable_turn (h := h) (c := c) mg mσ
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  exact no_law (measurable_next mg mσ) (measurable_mid h)
    (fun z => measurable_subtypeVal.comp (mt.comp measurable_prodMk_left)) h0 (mid_next h c g σ) (fun z ζ => (norm_dir _).le)
    (measurable_subtypeVal.comp (dir_meas e₀)) (fun ζ => (norm_dir _).le) (TextDirFar.noise_mean e₀) hb (by positivity)
    (half_second e₀ hb).ge (by positivity) (fun τ τ0 => turn_near hD h0 c0 K0 hg S0 β0 hσ e₀ τ0) (fun z =>
      (TextDirFar.reach hD (by positivity : 0 < c * h) (noise_ne_zero S0 hσ (mid h z)) (g (mid h z)) z.2 hb).trans_le
        (measure_mono fun ζ hζ => lt_trans (by norm_num : (1 / 4 : ℝ) < 1 / 2) hζ)) μ

end step

/-! ### The two profiles of `app:state` on the standard Gaussian -/

/-- **The log-linear profile** `σ²(x) = σ̄² exp(β x·b - β²/2)` on `N(0, I_D)`: the refresh-free ray tracer has no stationary
law, for every `β > 0`, `σ̄² > 0`, and step `h > 0`. -/
theorem loglinear_profile (hD : 2 ≤ Module.finrank ℝ E) {h s β : ℝ} (h0 : 0 < h) (s0 : 0 < s) (β0 : 0 < β) {b : E} (hb : ‖b‖ = 1)
    (μ : Measure (Phase E)) [IsProbabilityMeasure μ] :
    (μ.prod (stdGaussian E)).map (fun p => next h (1 / ((Module.finrank ℝ E : ℝ) - 1)) (fun y => -y)
      (fun y => √(s * exp (β * ⟪y, b⟫ - β ^ 2 / 2))) p.1 p.2) ≠ μ := by
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  refine loglinear hD (K := 1) (S := √(s * exp (-(β ^ 2 / 2)))) (β := β / 2) h0
    (by rw [one_div]; exact inv_pos.mpr (by linarith)) zero_le_one
    measurable_neg (fun y => by rw [norm_neg]; linarith) (by fun_prop) (by positivity) (by positivity) hb (fun y => le_of_eq ?_)
      μ
  have e : s * exp (β * ⟪y, b⟫ - β ^ 2 / 2) = s * exp (-(β ^ 2 / 2)) * exp (β / 2 * ⟪y, b⟫) ^ 2 := by
    rw [← exp_natCast_mul, mul_assoc, ← exp_add]; congr 2; push_cast; ring
  rw [e, sqrt_mul (by positivity : 0 ≤ s * exp (-(β ^ 2 / 2))) (exp (β / 2 * ⟪y, b⟫) ^ 2), sqrt_sq (exp_pos _).le]

/-- **The radial profile** `σ²(x) ∝ exp(β (|x|² - D)/√(2D))` on `N(0, I_D)`: the refresh-free ray tracer has no stationary law,
for every `β > 0` and step `h > 0`. -/
theorem radial_profile (hD : 2 ≤ Module.finrank ℝ E) {h v β : ℝ} (h0 : 0 < h) (v0 : 0 < v) (β0 : 0 < β)
    (μ : Measure (Phase E)) [IsProbabilityMeasure μ] :
    (μ.prod (stdGaussian E)).map (fun p => next h (1 / ((Module.finrank ℝ E : ℝ) - 1)) (fun y => -y)
    (TextDirRadial.radial E v β) p.1 p.2) ≠ μ := by
  have hE : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  obtain ⟨a, q, a0, q0, low⟩ := TextDirRadial.radial_ge (E := E) v0 β0
  have r0 : ∀ y : E, 0 ≤ TextDirRadial.radial E v β y := fun y => sqrt_nonneg _
  refine radial hD (K := 1) h0 (by rw [one_div]; exact inv_pos.mpr (by linarith)) zero_le_one measurable_neg
    (fun y => by rw [norm_neg]; linarith) (TextDirRadial.measurable_radial v β) (fun y hy => ?_) (fun B => ?_) μ
  · have := low y
    have p : 0 < q * exp (a * ‖y‖ ^ 2) := by positivity
    rw [hy] at this; norm_num at this; linarith
  · obtain ⟨A, hA⟩ : ∃ A, A = √q * a ^ 3 / 48 := ⟨_, rfl⟩
    have A0 : 0 < A := by rw [hA]; positivity
    refine ⟨1 + |B| / A, fun y hy => ?_⟩
    have B0 : 0 ≤ |B| / A := by positivity
    have y1 : 1 ≤ ‖y‖ := by linarith
    have low' : √q * exp (a * ‖y‖ ^ 2 / 2) ≤ TextDirRadial.radial E v β y := by
      refine abs_le_of_sq_le_sq' ?_ (r0 y) |>.2
      rw [mul_pow, sq_sqrt q0.le, ← exp_natCast_mul]
      refine le_trans (le_of_eq ?_) (low y)
      congr 2; push_cast; ring
    have ex : (a * ‖y‖ ^ 2 / 2) ^ 3 / 6 ≤ exp (a * ‖y‖ ^ 2 / 2) := by
      have := pow_div_factorial_le_exp (a * ‖y‖ ^ 2 / 2) (by positivity) 3
      simpa [Nat.factorial] using this
    have B1 : |B| ≤ A * ‖y‖ ^ 2 := by
      have : |B| / A ≤ ‖y‖ ^ 2 := by nlinarith
      rwa [div_le_iff₀ A0, mul_comm] at this
    calc B * ‖y‖ ^ 4 ≤ |B| * ‖y‖ ^ 4 := by gcongr; exact le_abs_self B
      _ ≤ A * ‖y‖ ^ 2 * ‖y‖ ^ 4 := by gcongr
      _ = √q * ((a * ‖y‖ ^ 2 / 2) ^ 3 / 6) := by rw [hA]; ring
      _ ≤ √q * exp (a * ‖y‖ ^ 2 / 2) := by gcongr
      _ ≤ _ := low'

end mean

end RTS.TextDirHalf
