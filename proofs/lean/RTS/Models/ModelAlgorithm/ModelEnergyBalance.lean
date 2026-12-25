import RTS.Models.ModelAlgorithm.ModelRegion
import RTS.Concentration.Coordinates.AnisotropicNoiseMoments
import RTS.Accuracy.GrowingNoise.GrowthWeightDrift

/-!
# The energy balance of one step on a model (paper: `thm:models`)

`Vh L F a (x, v) = L(x) + |v|² / 2 + a ⟨F x, v⟩` is the weight of the drift condition. `refresh_exp` integrates its exponential over
the refresh of the velocity. `balance` bounds what remains after one step from a state of the region: up to `h² H⁴` the weight
changes by the noise of the batch, which has mean zero, and falls at the rate `(γ/2) |v|² + a (DL(F) - α |F|²) - 2 γ d`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.MdlRunWeight

open KineticRefresh (mv)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weight: the energy with a cross term along the descent field. -/
noncomputable def Vh (L : E → ℝ) (F : E → E) (a : ℝ) (z : E × E) : ℝ := L z.1 + ‖z.2‖ ^ 2 / 2 + a * ⟪F z.1, z.2⟫

section gauss
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The exponential of a linear and a small quadratic function of a standard Gaussian vector. -/
theorem gauss (q : E) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 4) :
    ∫⁻ ξ, ENNReal.ofReal (exp (⟪q, ξ⟫ + t / 2 * ‖ξ‖ ^ 2)) ∂stdGaussian E ≤
      ENNReal.ofReal (exp (Module.finrank ℝ E * t + ‖q‖ ^ 2)) := by
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq (stdGaussian E) Real.HolderConjugate.two_two
    (f := fun ξ : E => ENNReal.ofReal (exp ⟪q, ξ⟫)) (g := fun ξ => ENNReal.ofReal (exp (t / 2 * ‖ξ‖ ^ 2)))
    (by fun_prop) (by fun_prop)
  have e1 : ∀ ξ : E, ENNReal.ofReal (exp ⟪q, ξ⟫) ^ (2 : ℝ) = ENNReal.ofReal (exp (2 * ⟪q, ξ⟫)) := fun ξ => by
    rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]; congr 2; ring
  have e2 : ∀ ξ : E, ENNReal.ofReal (exp (t / 2 * ‖ξ‖ ^ 2)) ^ (2 : ℝ) = ENNReal.ofReal (exp (t * ‖ξ‖ ^ 2)) := fun ξ => by
    rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]; congr 2; ring
  have b0 : 0 < 1 - 2 * t := by linarith
  simp only [Pi.mul_apply, e1, e2] at hc
  rw [CoordNoise.exp_innerK, NoiseMoments.lintegral_exp_sq (by linarith), ENNReal.ofReal_rpow_of_pos (exp_pos _),
    ENNReal.ofReal_rpow_of_pos (rpow_pos_of_pos b0 _), ← ENNReal.ofReal_mul (by positivity)] at hc
  have k : ((1 - 2 * t) ^ (-(Module.finrank ℝ E / 2 : ℝ))) ^ (1 / 2 : ℝ) ≤ exp (Module.finrank ℝ E * t) := by
    have l : exp (-(4 * t)) ≤ 1 - 2 * t := by
      have := GrowEnergy.exp_neg_le (x := 4 * t) (by linarith) (by linarith); linarith
    rw [← rpow_mul b0.le]
    refine (rpow_le_rpow_of_nonpos (exp_pos _) l ?_).trans (le_of_eq ?_)
    · have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
      nlinarith
    · rw [← exp_mul]; congr 1; ring
  refine le_trans (le_of_eq (lintegral_congr fun ξ => ?_)) (hc.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  · rw [exp_add, mul_comm (exp (Module.finrank ℝ E * t))]
    refine mul_le_mul (le_of_eq ?_) k (by positivity) (exp_pos _).le
    rw [← exp_mul]; congr 1; ring

/-- **The exponential of the weight after a refresh of the velocity.** -/
theorem refresh_exp (L : E → ℝ) (F : E → E) (a : ℝ) (z : E × E) {c σ θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 4) (s0 : 0 ≤ σ) (s1 : σ ≤ 1) :
    ∫⁻ ξ, ENNReal.ofReal (exp (θ * Vh L F a (mv z c σ ξ))) ∂stdGaussian E ≤
      ENNReal.ofReal (exp (θ * (L z.1 + c ^ 2 * ‖z.2‖ ^ 2 / 2 + a * c * ⟪F z.1, z.2⟫ + Module.finrank ℝ E * σ ^ 2 +
        θ * σ ^ 2 * ‖c • z.2 + a • F z.1‖ ^ 2))) := by
  have s2 : σ ^ 2 ≤ 1 := pow_le_one₀ s0 s1
  have g := gauss (E := E) ((θ * σ) • (c • z.2 + a • F z.1)) (t := θ * σ ^ 2) (by positivity) (by nlinarith)
  have e : ∀ ξ : E, ENNReal.ofReal (exp (θ * Vh L F a (mv z c σ ξ))) =
      ENNReal.ofReal (exp (θ * (L z.1 + c ^ 2 * ‖z.2‖ ^ 2 / 2 + a * c * ⟪F z.1, z.2⟫))) *
        ENNReal.ofReal (exp (⟪(θ * σ) • (c • z.2 + a • F z.1), ξ⟫ + θ * σ ^ 2 / 2 * ‖ξ‖ ^ 2)) := fun ξ => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 2
    simp only [Vh, mv]
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [e]
  rw [lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul_right g _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

end gauss

/-- The quantities of one step from a state of the region: velocity `v`, its change `w` in the kick, the scores `sx` and `sy` at the
start and at the point of the kick, the noise `n` of the batch, the change `e` by the damping, the field `Fx`, `Fx'` and the potential
`Lx`, `Lx'` at both ends, the coefficient `c` of the refresh and `τ = 1 - c²`. -/
structure Stp (h H γ ℓ c τ : ℝ) (v w sx sy n e Fx Fx' : E) (Lx Ly Lx' : ℝ) : Prop where
  h0 : 0 < h
  H1 : 1 ≤ H
  sm : h * H ^ 2 ≤ 1 / 100
  bv : ‖v‖ ≤ H
  bF : ‖Fx‖ ≤ H
  bs : ‖sy‖ ≤ H
  bn : ‖n‖ ≤ H
  be : ‖e‖ ≤ h ^ 2 * H ^ 3
  ew : w = h • (sy + n) + e
  T1 : Lx' - Ly + ⟪sy, (h / 2) • (v + w)⟫ ≤ H * ‖(h / 2) • (v + w)‖ ^ 2
  T2 : Ly - Lx + ⟪sy, (h / 2) • v⟫ ≤ H * ‖(h / 2) • v‖ ^ 2
  T3 : ‖sy - sx‖ ≤ H * ‖(h / 2) • v‖
  T4 : ‖Fx' - Fx‖ ≤ ℓ * ‖(h / 2) • (v + (v + w))‖
  g0 : 0 < γ
  l0 : 0 ≤ ℓ
  c0 : 0 ≤ c
  c1 : c ≤ 1
  c2 : 1 - γ * h ≤ c
  ct : c ^ 2 = 1 - τ
  t0 : 0 ≤ τ
  t1 : τ ≤ 2 * γ * h
  t2 : 2 * γ * h - 2 * γ ^ 2 * h ^ 2 ≤ τ

section balance

variable {h H γ ℓ c τ : ℝ} {v w sx sy n e Fx Fx' : E} {Lx Ly Lx' : ℝ} (X : Stp h H γ ℓ c τ v w sx sy n e Fx Fx' Lx Ly Lx')
include X

theorem Stp.h1 : h ≤ 1 := by
  have := X.H1; have := X.h0; have := X.sm
  nlinarith [one_le_pow₀ X.H1 (n := 2)]

theorem Stp.bw : ‖w‖ ≤ 3 * (h * H) := by
  have h0 := X.h0
  have H0 : 0 ≤ H := zero_le_one.trans X.H1
  have a1 : ‖h • (sy + n)‖ ≤ h * (H + H) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0.le]
    gcongr
    exact (norm_add_le _ _).trans (add_le_add X.bs X.bn)
  have a2 : h ^ 2 * H ^ 3 ≤ h * H := by
    calc _ = h * H * (h * H ^ 2) := by ring
      _ ≤ h * H * 1 := by gcongr; linarith [X.sm]
      _ = _ := mul_one _
  rw [X.ew]
  linarith [norm_add_le (h • (sy + n)) e, X.be]

theorem Stp.bw' : ‖w‖ ≤ H := by
  have H0 : 0 ≤ H := zero_le_one.trans X.H1
  have : h * H ≤ h * H ^ 2 := by have := X.h0; gcongr; exact le_self_pow₀ X.H1 (by norm_num)
  linarith [X.bw, X.sm, X.H1]

/-- The powers that occur are at most `h² H⁴`. -/
theorem Stp.pw : 0 ≤ h ^ 2 * H ^ 4 ∧ h ^ 2 * H ^ 2 ≤ h ^ 2 * H ^ 4 ∧ h ^ 2 * H ^ 3 ≤ h ^ 2 * H ^ 4 := by
  have h0 := X.h0
  have H0 : 0 ≤ H := zero_le_one.trans X.H1
  refine ⟨by positivity, ?_, ?_⟩ <;> gcongr
  all_goals first | exact X.H1 | norm_num

theorem Stp.energy : Lx' + ‖v + w‖ ^ 2 / 2 ≤ Lx + ‖v‖ ^ 2 / 2 + h * ⟪v, n⟫ + 5 * (h ^ 2 * H ^ 4) := by
  have h0 := X.h0
  have H0 : 0 ≤ H := zero_le_one.trans X.H1
  obtain ⟨p0, p2, p3⟩ := X.pw
  have t1 := X.T1
  have t2 := X.T2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right] at t1 t2
  rw [inner_add_right] at t1
  have q1 : ‖v + w‖ ^ 2 ≤ (2 * H) ^ 2 := by
    gcongr; linarith [norm_add_le v w, X.bv, X.bw']
  have q2 : ‖v‖ ^ 2 ≤ H ^ 2 := by gcongr; exact X.bv
  have r1 : H * ((h / 2) ^ 2 * ‖v + w‖ ^ 2) ≤ h ^ 2 * H ^ 3 := by
    calc _ ≤ H * ((h / 2) ^ 2 * (2 * H) ^ 2) := by gcongr
      _ = _ := by ring
  have r2 : H * ((h / 2) ^ 2 * ‖v‖ ^ 2) ≤ h ^ 2 * H ^ 3 / 4 := by
    calc _ ≤ H * ((h / 2) ^ 2 * H ^ 2) := by gcongr
      _ = _ := by ring
  have e1 : ⟪v, w⟫ = h * ⟪sy, v⟫ + h * ⟪v, n⟫ + ⟪v, e⟫ := by
    rw [X.ew, inner_add_right, real_inner_smul_right, inner_add_right, real_inner_comm v sy]; ring
  have e2 : ‖w‖ ^ 2 = h * ⟪sy, w⟫ + h * ⟪w, n⟫ + ⟪w, e⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [X.ew]
    rw [inner_add_right, real_inner_smul_right, inner_add_right, real_inner_comm w sy]; ring
  have b1 : ⟪v, e⟫ ≤ h ^ 2 * H ^ 4 := by
    refine (real_inner_le_norm _ _).trans ?_
    calc _ ≤ H * (h ^ 2 * H ^ 3) := mul_le_mul X.bv X.be (norm_nonneg _) H0
      _ = _ := by ring
  have b2 : h * ⟪w, n⟫ ≤ 3 * (h ^ 2 * H ^ 2) := by
    calc _ ≤ h * (3 * (h * H) * H) := by
          gcongr; exact (real_inner_le_norm _ _).trans (mul_le_mul X.bw X.bn (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have b3 : ⟪w, e⟫ ≤ h ^ 2 * H ^ 4 := by
    refine (real_inner_le_norm _ _).trans ?_
    calc _ ≤ H * (h ^ 2 * H ^ 3) := mul_le_mul X.bw' X.be (norm_nonneg _) H0
      _ = _ := by ring
  rw [norm_add_sq_real]
  linarith

theorem Stp.friction : c ^ 2 * ‖v + w‖ ^ 2 / 2 ≤ ‖v + w‖ ^ 2 / 2 - γ * h * ‖v‖ ^ 2 + (γ ^ 2 + 6 * γ) * (h ^ 2 * H ^ 4) := by
  have h0 := X.h0
  have H0 : 0 ≤ H := zero_le_one.trans X.H1
  have g0 := X.g0
  have t0 := X.t0
  obtain ⟨p0, p2, p3⟩ := X.pw
  have q : ‖v‖ ^ 2 - 6 * (h * H ^ 2) ≤ ‖v + w‖ ^ 2 := by
    have := (abs_le.mp (abs_real_inner_le_norm v w)).1
    have : ‖v‖ * ‖w‖ ≤ H * (3 * (h * H)) := mul_le_mul X.bv X.bw (norm_nonneg _) H0
    rw [norm_add_sq_real]
    nlinarith [sq_nonneg ‖w‖]
  have q2 : ‖v‖ ^ 2 ≤ H ^ 2 := by gcongr; exact X.bv
  have a1 := mul_le_mul_of_nonneg_left q t0
  have a2 := mul_le_mul_of_nonneg_right X.t1 (by positivity : 0 ≤ h * H ^ 2)
  have a3 := mul_le_mul_of_nonneg_right X.t2 (sq_nonneg ‖v‖)
  have a4 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ 2 * γ ^ 2 * h ^ 2)
  have a5 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ γ ^ 2 + 6 * γ)
  rw [X.ct]
  linarith

theorem Stp.cross {a : ℝ} (a0 : 0 ≤ a) : a * c * ⟪Fx', v + w⟫ ≤ a * ⟪Fx, v⟫ + a * ℓ * h * ‖v‖ ^ 2 + a * h * ⟪sx, Fx⟫ +
    a * h * ⟪Fx, n⟫ + a * γ * h * (‖Fx‖ * ‖v‖) + (9 * a * ℓ + 2 * a + 3 * a * γ) * (h ^ 2 * H ^ 4) := by
  have h0 := X.h0
  have h1 := X.h1
  have H0 : 0 ≤ H := zero_le_one.trans X.H1
  have g0 := X.g0
  have l0 := X.l0
  obtain ⟨p0, p2, p3⟩ := X.pw
  have nv := norm_nonneg v
  have nw := norm_nonneg w
  -- the change of the field along the move
  have a1 : c * ⟪Fx' - Fx, v + w⟫ ≤ ℓ * h * ‖v‖ ^ 2 + 9 * ℓ * (h ^ 2 * H ^ 2) := by
    have b1 : ⟪Fx' - Fx, v + w⟫ ≤ ℓ * (h / 2 * (2 * ‖v‖ + ‖w‖)) * (‖v‖ + ‖w‖) := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul (X.T4.trans ?_) (norm_add_le _ _) (norm_nonneg _) (by positivity))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      linarith [norm_add_le v (v + w), norm_add_le v w]
    have b2 : (2 * ‖v‖ + ‖w‖) * (‖v‖ + ‖w‖) ≤ 2 * ‖v‖ ^ 2 + 18 * (h * H ^ 2) := by
      have c1 : ‖v‖ * ‖w‖ ≤ H * (3 * (h * H)) := mul_le_mul X.bv X.bw nw H0
      have c2 : ‖w‖ * ‖w‖ ≤ H * (3 * (h * H)) := mul_le_mul X.bw' X.bw nw H0
      nlinarith
    have b3 : ℓ * (h / 2 * (2 * ‖v‖ + ‖w‖)) * (‖v‖ + ‖w‖) ≤ ℓ * h * ‖v‖ ^ 2 + 9 * ℓ * (h ^ 2 * H ^ 2) := by
      have := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ ℓ * (h / 2))
      linarith
    have b4 : 0 ≤ ℓ * h * ‖v‖ ^ 2 + 9 * ℓ * (h ^ 2 * H ^ 2) := by positivity
    calc _ ≤ c * (ℓ * h * ‖v‖ ^ 2 + 9 * ℓ * (h ^ 2 * H ^ 2)) := mul_le_mul_of_nonneg_left (b1.trans b3) X.c0
      _ ≤ _ := mul_le_of_le_one_left b4 X.c1
  -- the friction on the velocity
  have a2 : c * ⟪Fx, v + w⟫ ≤ ⟪Fx, v + w⟫ + γ * h * (‖Fx‖ * ‖v‖) + 3 * γ * (h ^ 2 * H ^ 2) := by
    have b1 := (abs_le.mp (abs_real_inner_le_norm Fx (v + w))).1
    have b2 : ‖Fx‖ * ‖v + w‖ ≤ ‖Fx‖ * ‖v‖ + H * (3 * (h * H)) := by
      calc _ ≤ ‖Fx‖ * (‖v‖ + ‖w‖) := by gcongr; exact norm_add_le _ _
        _ = ‖Fx‖ * ‖v‖ + ‖Fx‖ * ‖w‖ := by ring
        _ ≤ _ := by gcongr; exacts [X.bF, X.bw]
    have b3 : 0 ≤ ‖Fx‖ * ‖v + w‖ := by positivity
    have c1 := X.c1
    have c2 := X.c2
    have : (1 - c) * -⟪Fx, v + w⟫ ≤ (1 - c) * (‖Fx‖ * ‖v + w‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith); linarith
    have : (1 - c) * (‖Fx‖ * ‖v + w‖) ≤ γ * h * (‖Fx‖ * ‖v + w‖) := mul_le_mul_of_nonneg_right (by linarith) b3
    have := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ γ * h)
    linarith
  -- the kick along the field
  have a3 : ⟪Fx, v + w⟫ ≤ ⟪Fx, v⟫ + h * ⟪sx, Fx⟫ + h * ⟪Fx, n⟫ + 2 * (h ^ 2 * H ^ 4) := by
    have b1 : ⟪Fx, sy - sx⟫ ≤ H * (H * (h / 2 * H)) := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul X.bF (X.T3.trans ?_) (norm_nonneg _) H0)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      exact X.bv
    have b2 : ⟪Fx, e⟫ ≤ H * (h ^ 2 * H ^ 3) :=
      (real_inner_le_norm _ _).trans (mul_le_mul X.bF X.be (norm_nonneg _) H0)
    have b3 : ⟪Fx, sy⟫ = ⟪sx, Fx⟫ + ⟪Fx, sy - sx⟫ := by rw [inner_sub_right, real_inner_comm Fx sx]; ring
    rw [X.ew, inner_add_right, inner_add_right, real_inner_smul_right, inner_add_right, b3]
    have := mul_le_mul_of_nonneg_left b1 h0.le
    have : h * (H * (H * (h / 2 * H))) = h ^ 2 * H ^ 3 / 2 := by ring
    have : H * (h ^ 2 * H ^ 3) = h ^ 2 * H ^ 4 := by ring
    linarith
  have s : c * ⟪Fx', v + w⟫ ≤ ℓ * h * ‖v‖ ^ 2 + 9 * ℓ * (h ^ 2 * H ^ 4) + γ * h * (‖Fx‖ * ‖v‖) + 3 * γ * (h ^ 2 * H ^ 4) +
      (⟪Fx, v⟫ + h * ⟪sx, Fx⟫ + h * ⟪Fx, n⟫ + 2 * (h ^ 2 * H ^ 4)) := by
    have q1 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ 9 * ℓ)
    have q2 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ 3 * γ)
    have q3 : c * ⟪Fx', v + w⟫ = c * ⟪Fx' - Fx, v + w⟫ + c * ⟪Fx, v + w⟫ := by rw [inner_sub_left]; ring
    linarith
  have := mul_le_mul_of_nonneg_left s a0
  linarith

theorem Stp.noise {a θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 32) : θ * τ * ‖c • (v + w) + a • Fx'‖ ^ 2 ≤
    γ / 8 * h * (‖v‖ ^ 2 + a ^ 2 * ‖Fx‖ ^ 2) + γ / 8 * (15 + a ^ 2 * (3 * ℓ + 3 * ℓ ^ 2)) * (h ^ 2 * H ^ 4) := by
  have h0 := X.h0
  have h1 := X.h1
  have H0 : 0 ≤ H := zero_le_one.trans X.H1
  have g0 := X.g0
  have l0 := X.l0
  have t0 := X.t0
  obtain ⟨p0, p2, p3⟩ := X.pw
  have nv := norm_nonneg v
  have nw := norm_nonneg w
  have a1 : ‖v + w‖ ^ 2 ≤ ‖v‖ ^ 2 + 15 * (h * H ^ 2) := by
    have c1 : ‖v‖ * ‖w‖ ≤ H * (3 * (h * H)) := mul_le_mul X.bv X.bw nw H0
    have c2 : ‖w‖ * ‖w‖ ≤ H * (3 * (h * H)) := mul_le_mul X.bw' X.bw nw H0
    have : ‖v + w‖ ^ 2 ≤ (‖v‖ + ‖w‖) ^ 2 := by gcongr; exact norm_add_le _ _
    nlinarith
  have a2 : ‖Fx'‖ ^ 2 ≤ ‖Fx‖ ^ 2 + (3 * ℓ + 3 * ℓ ^ 2) * (h * H ^ 2) := by
    have b1 : ‖Fx'‖ ≤ ‖Fx‖ + 3 / 2 * ℓ * (h * H) := by
      have : ‖Fx' - Fx‖ ≤ ℓ * (h / 2 * (3 * H)) := by
        refine X.T4.trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        gcongr
        linarith [norm_add_le v (v + w), norm_add_le v w, X.bv, X.bw']
      have := norm_le_insert' Fx' Fx
      linarith
    have b2 : ‖Fx‖ * (ℓ * (h * H)) ≤ H * (ℓ * (h * H)) := by gcongr; exact X.bF
    have b3 : (h * H) ^ 2 ≤ h * H ^ 2 := by
      calc _ = h * (h * H ^ 2) := by ring
        _ ≤ 1 * (h * H ^ 2) := by gcongr
        _ = _ := one_mul _
    have b4 := mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ 9 / 4 * ℓ ^ 2)
    have b5 : 0 ≤ ℓ ^ 2 * (h * H ^ 2) := by positivity
    calc _ ≤ (‖Fx‖ + 3 / 2 * ℓ * (h * H)) ^ 2 := by gcongr
      _ = ‖Fx‖ ^ 2 + 3 * (‖Fx‖ * (ℓ * (h * H))) + 9 / 4 * ℓ ^ 2 * (h * H) ^ 2 := by ring
      _ ≤ _ := by linarith
  have a3 : ‖c • (v + w) + a • Fx'‖ ^ 2 ≤ 2 * ‖v + w‖ ^ 2 + 2 * (a ^ 2 * ‖Fx'‖ ^ 2) := by
    have b1 : ‖c • (v + w)‖ ≤ ‖v + w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg X.c0]; exact mul_le_of_le_one_left (norm_nonneg _) X.c1
    have b2 : ‖a • Fx'‖ ^ 2 = a ^ 2 * ‖Fx'‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc _ ≤ (‖v + w‖ + ‖a • Fx'‖) ^ 2 := by gcongr; exact (norm_add_le _ _).trans (by linarith)
      _ ≤ 2 * ‖v + w‖ ^ 2 + 2 * ‖a • Fx'‖ ^ 2 := by nlinarith [sq_nonneg (‖v + w‖ - ‖a • Fx'‖)]
      _ = _ := by rw [b2]
  have a4 := mul_le_mul_of_nonneg_left a2 (sq_nonneg a)
  have tt : θ * τ ≤ γ * h / 16 := by
    calc _ ≤ 1 / 32 * (2 * γ * h) := mul_le_mul θ1 X.t1 t0 (by norm_num)
      _ = _ := by ring
  have a5 : ‖c • (v + w) + a • Fx'‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 + a ^ 2 * ‖Fx‖ ^ 2) + 2 * (15 + a ^ 2 * (3 * ℓ + 3 * ℓ ^ 2)) * (h * H ^ 2) := by
    linarith
  calc _ ≤ γ * h / 16 * (2 * (‖v‖ ^ 2 + a ^ 2 * ‖Fx‖ ^ 2) + 2 * (15 + a ^ 2 * (3 * ℓ + 3 * ℓ ^ 2)) * (h * H ^ 2)) :=
        mul_le_mul tt a5 (sq_nonneg _) (by positivity)
    _ = γ / 8 * h * (‖v‖ ^ 2 + a ^ 2 * ‖Fx‖ ^ 2) + γ / 8 * (15 + a ^ 2 * (3 * ℓ + 3 * ℓ ^ 2)) * (h ^ 2 * H ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- The constant of the remainder in `balance`. -/
noncomputable def Cst (γ ℓ a : ℝ) : ℝ := 5 + (γ ^ 2 + 6 * γ) + (9 * a * ℓ + 2 * a + 3 * a * γ) + γ / 8 * (15 + a ^ 2 * (3 * ℓ + 3 * ℓ ^ 2))

/-- **The energy balance of one step.** -/
theorem Stp.balance {a θ α d : ℝ} (a0 : 0 ≤ a) (al : a * ℓ ≤ γ / 8) (aα : 17 / 8 * γ * a ≤ α) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 32)
    (d0 : 0 ≤ d) : Lx' + c ^ 2 * ‖v + w‖ ^ 2 / 2 + a * c * ⟪Fx', v + w⟫ + d * τ + θ * τ * ‖c • (v + w) + a • Fx'‖ ^ 2 ≤
      Lx + ‖v‖ ^ 2 / 2 + a * ⟪Fx, v⟫ - h * (γ / 2 * ‖v‖ ^ 2 + a * (-⟪sx, Fx⟫ - α * ‖Fx‖ ^ 2) - 2 * γ * d) +
        h * ⟪v + a • Fx, n⟫ + Cst γ ℓ a * (h ^ 2 * H ^ 4) := by
  have h0 := X.h0
  have g0 := X.g0
  have e1 := X.energy
  have e2 := X.friction
  have e3 := X.cross a0
  have e4 := X.noise (a := a) θ0 θ1
  have e5 : d * τ ≤ d * (2 * γ * h) := mul_le_mul_of_nonneg_left X.t1 d0
  have e6 : a * γ * h * (‖Fx‖ * ‖v‖) ≤ γ * h * (‖v‖ ^ 2 / 8 + 2 * (a ^ 2 * ‖Fx‖ ^ 2)) := by
    have : a * (‖Fx‖ * ‖v‖) ≤ ‖v‖ ^ 2 / 8 + 2 * (a ^ 2 * ‖Fx‖ ^ 2) := by nlinarith [sq_nonneg (‖v‖ - 4 * (a * ‖Fx‖))]
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ γ * h)
    linarith
  have e7 : a * ℓ * h * ‖v‖ ^ 2 ≤ γ / 8 * h * ‖v‖ ^ 2 := by gcongr
  have e8 : 17 / 8 * γ * a * (a * h * ‖Fx‖ ^ 2) ≤ α * (a * h * ‖Fx‖ ^ 2) := by gcongr
  have e9 : 0 ≤ γ * h * ‖v‖ ^ 2 := by positivity
  rw [inner_add_left, real_inner_smul_left, Cst]
  linarith

end balance

end RTS.MdlRunWeight
