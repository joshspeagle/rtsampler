import RTS.Langevin.FixedDimension.BoundedStepExpansion
import RTS.Accuracy.Contraction.OneStationaryLawReached
/-!
# The chain leaves the poles (part of `res:finiteD`(i))

`Qs = x·u` and `qs = |x|² - (x·u)²`. The states with `qs = 0` are the poles, where the noise does not act on the pair. From every
start with `|x| ≤ ϱ` the chain has `qs ≥ c` at time one with probability at least `p`, uniformly in `h` (`leave`).
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDPole
open Sampler AvgKick AvgMean FinDBase FinDExpand FinDDrift BiasHarris

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "nn" => (cod E : ℝ)

/-- The component of the position along the direction. -/
noncomputable def Qs (s : E × Dir E) : ℝ := ⟪s.1, (s.2 : E)⟫
/-- The squared norm of the part of the position that is normal to the direction. -/
noncomputable def qs (s : E × Dir E) : ℝ := ‖s.1‖ ^ 2 - Qs s ^ 2

theorem qs_nonneg (s : E × Dir E) : 0 ≤ qs s := by
  have := abs_real_inner_le_norm s.1 (s.2 : E)
  rw [norm_dir, mul_one] at this
  have := pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [sq_abs] at this
  unfold qs Qs; linarith

theorem abs_Qs (s : E × Dir E) : |Qs s| ≤ ‖s.1‖ := by
  have := abs_real_inner_le_norm s.1 (s.2 : E)
  rwa [norm_dir, mul_one] at this

theorem qs_le (s : E × Dir E) : qs s ≤ ‖s.1‖ ^ 2 := by unfold qs; linarith [sq_nonneg (Qs s)]

theorem md_facts (h : ℝ) (s : E × Dir E) : ⟪md h s, (s.2 : E)⟫ = Qs s + h / 2 ∧ ‖md h s‖ ^ 2 - ⟪md h s, (s.2 : E)⟫ ^ 2 =
    qs s := by
  have hu : ⟪(s.2 : E), (s.2 : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir]; norm_num
  have h1 : ⟪md h s, (s.2 : E)⟫ = Qs s + h / 2 := by
    rw [md, inner_add_left, inner_smul_left, hu, Qs]; simp
  refine ⟨h1, ?_⟩
  rw [h1, md, norm_add_sq_real, inner_smul_right, norm_smul, norm_dir, qs, Qs, norm_eq_abs, mul_one, sq_abs]; ring

theorem stp_facts (h τ b : ℝ) (s : E × Dir E) (ζ : E) :
    Qs (stp h τ b s ζ) = ⟪md h s, (nd h τ b s ζ : E)⟫ + h / 2 ∧
    qs (stp h τ b s ζ) = ‖md h s‖ ^ 2 - ⟪md h s, (nd h τ b s ζ : E)⟫ ^ 2 := by
  set u' := nd h τ b s ζ with hu'
  have hu : ⟪(u' : E), (u' : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir]; norm_num
  have h1 : Qs (stp h τ b s ζ) = ⟪md h s, (u' : E)⟫ + h / 2 := by
    rw [Qs, stp, ← hu', inner_add_left, inner_smul_left, hu]; simp
  refine ⟨h1, ?_⟩
  rw [qs, h1, stp, ← hu', norm_add_sq_real, inner_smul_right, norm_smul, norm_dir, norm_eq_abs, mul_one, sq_abs]; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_Qs : Measurable (Qs : E × Dir E → ℝ) :=
  measurable_fst.inner (measurable_subtype_coe.comp measurable_snd)

theorem measurable_qs : Measurable (qs : E × Dir E → ℝ) := (measurable_fst.norm.pow_const 2).sub (measurable_Qs.pow_const 2)

theorem int_stp {f : E × Dir E → ℝ} (mf : Measurable f) (h τ b : ℝ) (s : E × Dir E) {B : ℝ} (hB : ∀ ζ, |f (stp h τ b s ζ)| ≤ B) :
    Integrable (fun ζ => f (stp h τ b s ζ)) (stdGaussian E) :=
  (integrable_const B).mono' (mf.comp ((measurable_stp h τ b).comp measurable_prodMk_left)).aestronglyMeasurable (.of_forall hB)

omit [MeasurableSpace E] [BorelSpace E] in
theorem cont_nd (h τ b : ℝ) (s : E × Dir E) : Continuous fun ζ : E => (nd h τ b s ζ : E) := by
  have h0 : Continuous fun ζ : E => (s, ζ) := Continuous.prodMk_right s
  have h1 := (continuous_nd h τ b).comp h0
  exact continuous_subtype_val.comp h1

omit [MeasurableSpace E] [BorelSpace E] in
theorem cont_ip (Y : E) (h τ b : ℝ) (s : E × Dir E) : Continuous fun ζ : E => ⟪Y, (nd h τ b s ζ : E)⟫ := by
  have h2 := cont_nd h τ b s
  fun_prop

theorem int_ip (Y : E) (h τ b : ℝ) (s : E × Dir E) : Integrable (fun ζ : E => ⟪Y, (nd h τ b s ζ : E)⟫) (stdGaussian E) ∧
    Integrable (fun ζ : E => ⟪Y, (nd h τ b s ζ : E)⟫ ^ 2) (stdGaussian E) := by
  have b0 : ∀ ζ : E, |⟪Y, (nd h τ b s ζ : E)⟫| ≤ ‖Y‖ := fun ζ => by
    have := abs_real_inner_le_norm Y (nd h τ b s ζ : E)
    rwa [norm_dir, mul_one] at this
  have ip := cont_ip Y h τ b s
  refine ⟨(integrable_const ‖Y‖).mono' ip.aestronglyMeasurable (.of_forall b0),
    (integrable_const (‖Y‖ ^ 2)).mono' (ip.pow 2).aestronglyMeasurable (.of_forall fun ζ => ?_)⟩
  rw [norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (b0 ζ) 2

/-- One step for `x·u` and for the normal part, at bounded positions. -/
theorem step_two [Nontrivial E] {M κ g : ℝ} (M1 : 1 ≤ M) (κ0 : 0 ≤ κ) (g0 : 0 < g) : ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ 1 → g * h ≤ 1 →
    ∀ s : E × Dir E, ‖s.1‖ ≤ M →
      Qs s + h * (1 / 2 - C * ‖s.1‖ ^ 2) - C * h ^ 2 ≤ ∫ ζ, Qs (stp h √(g * h) (κ * h) s ζ) ∂stdGaussian E ∧
      (1 - C * h) * qs s + g * nn * h * ‖s.1‖ ^ 2 - C * h ^ 2 ≤ ∫ ζ, qs (stp h √(g * h) (κ * h) s ζ) ∂stdGaussian E := by
  obtain ⟨C, C0, H⟩ := mean_two (E := E) (M := M + 1) (by linarith) κ0 g0
  have n0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg _
  set C' := C + (κ + (g * nn) ^ 2 / 8) + g * nn / 4 + (2 * κ * (M + 1) + g + g * nn) + g * nn * M with hC'
  have k1 : 0 ≤ g * nn := by positivity
  have k2 : 0 ≤ g * nn * M := by positivity
  have k3 : 0 ≤ 2 * κ * (M + 1) := by positivity
  have k4 : 0 ≤ (g * nn) ^ 2 / 8 := by positivity
  refine ⟨C', by positivity, fun h h0 h1 hg s hs => ?_⟩
  obtain ⟨f1, f2⟩ := md_facts h s
  set Y := md h s with hY
  have nY : ‖Y‖ ≤ M + 1 := by
    rw [hY, md]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_dir, norm_eq_abs, abs_of_pos (by positivity)]; linarith
  obtain ⟨e1, e2⟩ := H h h0 h1 hg Y s.2 nY
  have hn : ∀ ζ : E, nd h √(g * h) (κ * h) s ζ = KK (-((κ * h) • Y) + √(g * h) • ζ) s.2 := fun ζ => rfl
  rw [f2, f1] at e1 e2
  obtain ⟨i1, i2⟩ := int_ip Y h √(g * h) (κ * h) s
  have q0 := qs_nonneg s
  have qR := qs_le s
  have hQ := abs_Qs s
  have hR : ‖s.1‖ ^ 2 = qs s + Qs s ^ 2 := by unfold qs; ring
  set q := qs s with hq
  set Q := Qs s with hQd
  set R := ‖s.1‖ ^ 2 with hRd
  have R0 : 0 ≤ R := sq_nonneg _
  have Q2 : Q ^ 2 ≤ R := by linarith
  have hh : 0 ≤ h ^ 2 := by positivity
  constructor
  · have : ∫ ζ, Qs (stp h √(g * h) (κ * h) s ζ) ∂stdGaussian E = ∫ ζ, ⟪Y, (nd h √(g * h) (κ * h) s ζ : E)⟫ ∂stdGaussian E +
      h / 2 := by
      simp only [(stp_facts h √(g * h) (κ * h) s _).1]
      rw [integral_add i1 (integrable_const _)]; simp
    rw [this]
    simp only [hn]
    have a1 := (abs_le.mp e1).1
    have a2 : 1 / 2 * (g * nn * Q) ≤ 1 / 2 + (g * nn) ^ 2 / 8 * R := by
      have : (g * nn) ^ 2 / 8 * Q ^ 2 ≤ (g * nn) ^ 2 / 8 * R := by gcongr
      nlinarith [sq_nonneg (g * nn * Q / 2 - 1)]
    have a3 := mul_le_mul_of_nonneg_left a2 h0.le
    have a4 : κ * h * q ≤ κ * h * R := by gcongr
    have a5 : h * ((κ + (g * nn) ^ 2 / 8) * R) ≤ h * (C' * R) := by gcongr; rw [hC']; linarith
    have a6 : (C + g * nn / 4) * h ^ 2 ≤ C' * h ^ 2 := by gcongr; rw [hC']; linarith
    linarith
  · have : ∫ ζ, qs (stp h √(g * h) (κ * h) s ζ) ∂stdGaussian E = ‖Y‖ ^ 2 - ∫ ζ, ⟪Y,
      (nd h √(g * h) (κ * h) s ζ : E)⟫ ^ 2 ∂stdGaussian E := by
      simp only [(stp_facts h √(g * h) (κ * h) s _).2]
      rw [integral_sub (integrable_const _) i2]; simp [hY]
    rw [this]
    simp only [hn]
    have a1 := (abs_le.mp e2).2
    have a0 : ‖Y‖ ^ 2 = q + (Q + h / 2) ^ 2 := by rw [← f1, ← f2]; ring
    obtain ⟨b1, b2⟩ := abs_le.mp (hQ.trans hs)
    have a2 : 2 * κ * h * (Q + h / 2) * q ≥ -(2 * κ * (M + 1) * h * q) := by
      have : 0 ≤ 2 * κ * h * q * (Q + h / 2 + (M + 1)) := by
        have : 0 ≤ Q + h / 2 + (M + 1) := by linarith
        positivity
      linarith
    have a3 : g * h * (nn * (Q + h / 2) ^ 2) ≥ g * nn * h * (R - q) - g * nn * M * h ^ 2 := by
      have : (Q + h / 2) ^ 2 ≥ Q ^ 2 - M * h := by nlinarith
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ g * h * nn)
      have e : Q ^ 2 = R - q := by linarith
      rw [e] at this; linarith
    have a5 : (2 * κ * (M + 1) + g + g * nn) * (h * q) ≤ C' * (h * q) := by gcongr; rw [hC']; linarith
    have a6 : (C + g * nn * M) * h ^ 2 ≤ C' * h ^ 2 := by gcongr; rw [hC']; linarith
    rw [a0]; linarith

/-- The test function at step `k`, with `θ = k h` and end time `T`. -/
noncomputable def Lm (lam C T θ : ℝ) (y : E × Dir E) : ℝ := lam * exp (2 * C * θ) * qs y + θ * (T - θ) * Qs y

theorem measurable_Lm (lam C T θ : ℝ) : Measurable (Lm lam C T θ : E × Dir E → ℝ) :=
  (measurable_qs.const_mul _).add (measurable_Qs.const_mul _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_Lm {lam C T θ M : ℝ} (l0 : 0 ≤ lam) {y : E × Dir E} (hy : ‖y.1‖ ≤ M) :
    |Lm lam C T θ y| ≤ lam * exp (2 * C * θ) * M ^ 2 + |θ * (T - θ)| * M := by
  have h1 : qs y ≤ M ^ 2 := (qs_le y).trans (pow_le_pow_left₀ (norm_nonneg _) hy 2)
  have h2 := (abs_Qs y).trans hy
  have h3 := qs_nonneg y
  unfold Lm
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity)]; gcongr
  · rw [abs_mul]; gcongr

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] in
theorem alg_one {C lam G h θ T q Q r Iq IQ : ℝ} (C0 : 0 ≤ C) (l0 : 0 < lam) (lg : lam * G = C + 100) (G0 : 0 ≤ G) (h0 : 0 < h)
    (h3 : C * h ≤ 1 / 2) (θ0 : 0 ≤ θ) (k1 : θ + h ≤ T) (T2 : T ≤ 2) (q0 : 0 ≤ q) (hQ : |Q| ≤ r) (r0 : 0 ≤ r)
    (a1 : Q + h * (1 / 2 - C * r ^ 2) - C * h ^ 2 ≤ IQ) (a2 : (1 - C * h) * q + G * h * r ^ 2 - C * h ^ 2 ≤ Iq) :
    lam * exp (2 * C * θ) * q + θ * (T - θ) * Q + (h * ((θ + h) * (T - (θ + h)) / 2 - 1 / 100) - (lam * exp (4 * C) * C + C) *
        h ^ 2) ≤
      lam * exp (2 * C * (θ + h)) * Iq + (θ + h) * (T - (θ + h)) * IQ := by
  obtain ⟨Ak, hAk⟩ : ∃ Ak, Ak = lam * exp (2 * C * (θ + h)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (θ + h) * (T - (θ + h)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = lam * exp (4 * C) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = lam * exp (2 * C * θ) := ⟨_, rfl⟩
  have Ak1 : lam ≤ Ak := by rw [hAk]; exact le_mul_of_one_le_right l0.le (one_le_exp (by positivity))
  have Ak2 : Ak ≤ A := by
    rw [hAk, hA]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) l0.le
    have : C * (θ + h) ≤ C * 2 := mul_le_mul_of_nonneg_left (by linarith) C0
    linarith
  have Ak3 : X ≤ Ak * (1 - C * h) := by
    have h5 : 1 ≤ exp (2 * C * h) * (1 - C * h) := by
      have a := add_one_le_exp (2 * C * h)
      have : 0 ≤ C * h := by positivity
      have := mul_le_mul_of_nonneg_right a (by linarith : 0 ≤ 1 - C * h)
      nlinarith
    have e : Ak = X * exp (2 * C * h) := by
      rw [hAk, hX, mul_assoc lam (exp (2 * C * θ)), ← exp_add]
      congr 2; ring
    rw [e, mul_assoc]
    exact le_mul_of_one_le_right (by rw [hX]; positivity) h5
  rw [← hAk, ← hw, ← hA, ← hX]
  have Ak0 : 0 ≤ Ak := l0.le.trans Ak1
  have w0 : 0 ≤ w := by rw [hw]; exact mul_nonneg (by linarith) (by linarith)
  have w1 : w ≤ 1 := by rw [hw]; nlinarith [sq_nonneg (T - 2 * (θ + h))]
  have c1 := mul_le_mul_of_nonneg_left a2 Ak0
  have c2 := mul_le_mul_of_nonneg_left a1 w0
  have c3 := mul_le_mul_of_nonneg_right Ak3 q0
  have c4 : lam * (G * h * r ^ 2) ≤ Ak * (G * h * r ^ 2) := by gcongr
  have c5 : Ak * (C * h ^ 2) ≤ A * (C * h ^ 2) := by gcongr
  have c6 : w * (C * h ^ 2) ≤ 1 * (C * h ^ 2) := by gcongr
  have c7 : w * (h * (C * r ^ 2)) ≤ 1 * (h * (C * r ^ 2)) := by gcongr
  have c8 : θ * (T - θ) * Q ≤ w * Q + h * (1 / 100 + 100 * r ^ 2) := by
    have e : θ * (T - θ) * Q = w * Q + h * ((2 * θ + h - T) * Q) := by rw [hw]; ring
    have b1 : (2 * θ + h - T) * Q ≤ 2 * r := by
      have a : |2 * θ + h - T| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      calc _ ≤ |(2 * θ + h - T) * Q| := le_abs_self _
        _ = |2 * θ + h - T| * |Q| := abs_mul _ _
        _ ≤ 2 * r := by gcongr
    have b2 : 2 * r ≤ 1 / 100 + 100 * r ^ 2 := by nlinarith [sq_nonneg (10 * r - 1 / 10)]
    rw [e]
    have : h * ((2 * θ + h - T) * Q) ≤ h * (1 / 100 + 100 * r ^ 2) := mul_le_mul_of_nonneg_left (b1.trans b2) h0.le
    linarith
  have c9 : lam * (G * h * r ^ 2) = (C + 100) * (h * r ^ 2) := by rw [← lg]; ring
  linarith

/-- One step of the test function. -/
theorem Lm_step {κ g h M C lam T : ℝ} (g0 : 0 < g) (C0 : 0 ≤ C) (l0 : 0 < lam) (lg : lam * (g * nn) = C + 100) (h0 : 0 < h)
    (h3 : C * h ≤ 1 / 2) (T2 : T ≤ 2) {z : E × Dir E} (hz : ‖z.1‖ + h ≤ M)
    (H : Qs z + h * (1 / 2 - C * ‖z.1‖ ^ 2) - C * h ^ 2 ≤ ∫ ζ, Qs (stp h √(g * h) (κ * h) z ζ) ∂stdGaussian E ∧
      (1 - C * h) * qs z + g * nn * h * ‖z.1‖ ^ 2 - C * h ^ 2 ≤ ∫ ζ, qs (stp h √(g * h) (κ * h) z ζ) ∂stdGaussian E)
    {θ : ℝ} (θ0 : 0 ≤ θ) (k1 : θ + h ≤ T) :
    Lm lam C T θ z + (h * ((θ + h) * (T - (θ + h)) / 2 - 1 / 100) - (lam * exp (4 * C) * C + C) * h ^ 2) ≤
      ∫ y, Lm lam C T (θ + h) y ∂PK E h √(g * h) (κ * h) z := by
  rw [int_PK h _ _ (measurable_Lm _ _ _ _)]
  have b1 : ∀ ζ, ‖(stp h √(g * h) (κ * h) z ζ).1‖ ≤ M := fun ζ => by
    have := (abs_le.mp (norm_stp h0.le √(g * h) (κ * h) z ζ)).2
    linarith
  have i1 := int_stp measurable_Qs h √(g * h) (κ * h) z (fun ζ => (abs_Qs _).trans (b1 ζ))
  have i2 := int_stp measurable_qs h √(g * h) (κ * h) z (B := M ^ 2) (fun ζ => by
    rw [abs_of_nonneg (qs_nonneg _)]; exact (qs_le _).trans (pow_le_pow_left₀ (norm_nonneg _) (b1 ζ) 2))
  have e2 : ∫ ζ, Lm lam C T (θ + h) (stp h √(g * h) (κ * h) z ζ) ∂stdGaussian E =
      lam * exp (2 * C * (θ + h)) * ∫ ζ, qs (stp h √(g * h) (κ * h) z ζ) ∂stdGaussian E +
      (θ + h) * (T - (θ + h)) * ∫ ζ, Qs (stp h √(g * h) (κ * h) z ζ) ∂stdGaussian E := by
    simp only [Lm]
    rw [integral_add (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul]
  rw [e2, Lm]
  exact alg_one C0 l0 lg (by positivity) h0 h3 θ0 k1 T2 (qs_nonneg z) (abs_Qs z) (norm_nonneg _) H.1 H.2

/-- **The chain leaves the poles.** -/
theorem leave (hE : 2 ≤ Module.finrank ℝ E) {κ g : ℝ} (κ0 : 0 ≤ κ) (g0 : 0 < g) {ϱ : ℝ} (ϱ0 : 0 ≤ ϱ) : ∃ c p h₀ : ℝ, 0 < c ∧
    0 < p ∧
    0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ s : E × Dir E, ‖s.1‖ ≤ ϱ →
      ENNReal.ofReal p ≤ ((PK E h √(g * h) (κ * h) ^ ⌈1 / h⌉₊) s) {y | c ≤ qs y ∧ ‖y.1‖ ≤ ϱ + 2} := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have n1 : (1 : ℝ) ≤ nn := FinDTemper.cod_pos hE
  have n0 : (0 : ℝ) < nn := by linarith
  set M := ϱ + 3 with hM
  have M1 : 1 ≤ M := by linarith
  obtain ⟨C, C0, H⟩ := step_two (E := E) M1 κ0 g0
  set lam := (C + 100) / (g * nn) with hlam
  have l0 : 0 < lam := by positivity
  have lg : lam * (g * nn) = C + 100 := by rw [hlam]; field_simp
  set A := lam * exp (4 * C) with hA
  have A0 : 0 < A := by positivity
  set C9 := A * C + C with hC9
  have C90 : 0 ≤ C9 := by positivity
  set m₀ := 1 / (20 * A) with hm₀
  have m0 : 0 < m₀ := by positivity
  refine ⟨m₀ / 2, m₀ / (2 * M ^ 2), min (1 / 10) (min (1 / g) (min (1 / (2 * (C + 1))) (1 / (100 * (C9 + 1))))),
      by positivity, by positivity,
    by positivity, (min_le_left _ _).trans (by norm_num), fun h h0 hh s hs => ?_⟩
  have h1 : h ≤ 1 / 10 := hh.trans (min_le_left _ _)
  have h2 : g * h ≤ 1 := by
    have := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀' g0] at this
  have h3 : C * h ≤ 1 / 2 := by
    have := hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have h4 : C9 * h ≤ 1 / 100 := by
    have := hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  set P := PK E h √(g * h) (κ * h) with hP
  set N := ⌈1 / h⌉₊ with hN
  set T := (N : ℝ) * h with hT
  have T1 : 1 ≤ T := by
    have := Nat.le_ceil (1 / h)
    rwa [div_le_iff₀ h0] at this
  have T2 : T ≤ 2 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / h)).le
    calc T ≤ (1 / h + 1) * h := by rw [hT]; gcongr
      _ = 1 + h := by field_simp
      _ ≤ _ := by linarith
  have near : ∀ k ≤ N, ∀ᵐ y ∂(P ^ k) s, ‖y.1‖ ≤ ϱ + 2 := fun k hk => by
    filter_upwards [close_pow h0.le √(g * h) (κ * h) k s] with y hy
    have a1 := (abs_le.mp hy).2
    have : (k : ℝ) * h ≤ N * h := by gcongr
    linarith
  have iL : ∀ θ : ℝ, ∀ k ≤ N, Integrable (Lm lam C T θ) ((P ^ k) s) := fun θ k hk =>
    (integrable_const (lam * exp (2 * C * θ) * (ϱ + 2) ^ 2 + |θ * (T - θ)| * (ϱ + 2))).mono'
        (measurable_Lm _ _ _ _).aestronglyMeasurable
      (by filter_upwards [near k hk] with y hy; exact abs_Lm l0.le hy)
  -- one step
  have one : ∀ k : ℕ, k + 1 ≤ N → ∀ z : E × Dir E, ‖z.1‖ ≤ ϱ + 2 →
      Lm lam C T (k * h) z + (h * ((k + 1) * h * (T - (k + 1) * h) / 2 - 1 / 100) - C9 * h ^ 2) ≤ ∫ y,
          Lm lam C T ((k + 1 : ℕ) * h) y ∂P z := by
    intro k hk z hz
    have k1 : (k : ℝ) * h + h ≤ T := by
      have : ((k + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hk
      push_cast at this
      rw [hT]; nlinarith
    have := Lm_step (κ := κ) (M := M) g0 C0 l0 lg h0 h3 T2 (z := z) (by linarith) (H h h0 (by linarith) h2 z (by linarith))
        (by positivity) k1
    have e0 : ((k + 1 : ℕ) : ℝ) * h = k * h + h := by push_cast; ring
    have e1 : ((k : ℝ) + 1) * h = k * h + h := by ring
    rw [e0, e1]; exact this
  -- all steps
  have all : ∀ k : ℕ, k ≤ N → h ^ 3 * (k * (k + 1) * (3 * N - 2 * k - 1)) / 12 - k * (h / 100 + C9 * h ^ 2) ≤
      ∫ y, Lm lam C T (k * h) y ∂(P ^ k) s := by
    intro k; induction k with
    | zero =>
      intro _
      have : (P ^ 0) s = dirac s := Kernel.id_apply s
      rw [this, integral_dirac' _ _ (measurable_Lm _ _ _ _).stronglyMeasurable, Lm]
      have := qs_nonneg s
      simp; positivity
    | succ k ih =>
      intro hk
      have i0 := iL ((k + 1 : ℕ) * h) (k + 1) hk
      rw [pow_apply'] at i0 ⊢
      rw [RateStationary.int_comp _ _ i0]
      have i1 := (iL (k * h) k (by omega)).add
          (integrable_const (h * ((k + 1) * h * (T - (k + 1) * h) / 2 - 1 / 100) - C9 * h ^ 2))
      have i2 : Integrable (fun z => ∫ y, Lm lam C T ((k + 1 : ℕ) * h) y ∂P z) ((P ^ k) s) := by
        rw [Measure.comp_eq_comp_const_apply] at i0
        have := i0.integral_comp
        rwa [Kernel.const_apply] at this
      have := integral_mono_ae i1 i2 (by filter_upwards [near k (by omega)] with z hz; exact one k hk z hz)
      refine le_trans ?_ this
      simp only [Pi.add_apply]
      rw [integral_add (iL (k * h) k (by omega)) (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      have := ih (by omega)
      refine le_trans (le_of_eq ?_) (add_le_add_left this _)
      rw [hT]; push_cast; ring
  have fin := all N le_rfl
  have e1 : ∫ y, Lm lam C T (N * h) y ∂(P ^ N) s = lam * exp (2 * C * T) * ∫ y, qs y ∂(P ^ N) s := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [Lm]; rw [← hT]; ring
  have iq : Integrable qs ((P ^ N) s) := (integrable_const ((ϱ + 2) ^ 2)).mono' measurable_qs.aestronglyMeasurable (by
    filter_upwards [near N le_rfl] with y hy
    rw [norm_eq_abs, abs_of_nonneg (qs_nonneg _)]
    exact (qs_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hy 2))
  have I0 : 0 ≤ ∫ y, qs y ∂(P ^ N) s := integral_nonneg fun y => qs_nonneg y
  have low : m₀ ≤ ∫ y, qs y ∂(P ^ N) s := by
    have a1 : lam * exp (2 * C * T) ≤ A := by
      rw [hA]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) l0.le
      have : C * T ≤ C * 2 := mul_le_mul_of_nonneg_left T2 C0
      linarith
    have a2 : 1 / 20 ≤ h ^ 3 * (N * (N + 1) * (3 * N - 2 * N - 1)) / 12 - N * (h / 100 + C9 * h ^ 2) := by
      have : h ^ 3 * (N * (N + 1) * (3 * N - 2 * N - 1)) / 12 - N * (h / 100 + C9 * h ^ 2) =
          T * ((T ^ 2 - h ^ 2) / 12 - 1 / 100 - C9 * h) := by rw [hT]; ring
      rw [this]
      have b1 : h ^ 2 ≤ 1 / 100 := by nlinarith
      have b2 : 1 ≤ T ^ 2 := one_le_pow₀ T1
      nlinarith
    rw [e1] at fin
    have a3 := mul_le_mul_of_nonneg_right a1 I0
    rw [hm₀, div_le_iff₀ (by positivity)]
    linarith
  -- from the mean to a probability
  have ms : MeasurableSet {y : E × Dir E | m₀ / 2 ≤ qs y} := measurableSet_le measurable_const measurable_qs
  have up : ∫ y, qs y ∂(P ^ N) s ≤ m₀ / 2 + M ^ 2 * ((P ^ N) s).real {y | m₀ / 2 ≤ qs y} := by
    have i3 : Integrable (fun y => m₀ / 2 + M ^ 2 * Set.indicator {y : E × Dir E | m₀ / 2 ≤ qs y} (fun _ => (1 : ℝ)) y)
        ((P ^ N) s) :=
      (integrable_const _).add (((integrable_const (1 : ℝ)).indicator ms).const_mul _)
    have := integral_mono_ae iq i3 (by
      filter_upwards [near N le_rfl] with y hy
      by_cases hc : m₀ / 2 ≤ qs y
      · have : qs y ≤ M ^ 2 := (qs_le _).trans (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
        rw [Set.indicator_of_mem (by exact hc)]; linarith
      · rw [Set.indicator_of_notMem (by exact hc)]; push Not at hc; linarith)
    refine this.trans (le_of_eq ?_)
    rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator ms).const_mul _), integral_const_mul,
        integral_indicator_const _ ms]
    simp
  have pr : m₀ / (2 * M ^ 2) ≤ ((P ^ N) s).real {y | m₀ / 2 ≤ qs y} := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have e2 : (P ^ N) s {y | m₀ / 2 ≤ qs y ∧ ‖y.1‖ ≤ ϱ + 2} = (P ^ N) s {y | m₀ / 2 ≤ qs y} := by
    refine measure_congr ?_
    filter_upwards [near N le_rfl] with y hy
    exact ⟨fun a => a.1, fun a => ⟨a, hy⟩⟩
  rw [e2]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr pr

end RTS.FinDPole
