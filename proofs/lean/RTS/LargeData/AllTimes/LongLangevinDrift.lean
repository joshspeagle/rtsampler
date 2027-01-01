import RTS.LargeData.AllTimes.LongLangevinLyapunov
/-!
# The drift of the Lyapunov function (paper: `thm:long-langevin`)

In the units of `LngForm.phi` the differences move, to first order in the step length `h`, with the velocities `X' = Z`, `Z' = difV`, `u' = dirV`.
`drift` is the derivative of the Lyapunov function along this motion. `drift_le`: close to the reference chain the drift is at most
`-c φ + C e²`, where `e` bounds the step length, the products `p·T` and `1 - |p|²` of the reference chain and the excess of `|T|` over `√(2 M)`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.LngDrift
open Sampler AnisoKick GelKick LngForm

section num

/-- The terms of the drift of higher order. -/
theorem rest_num {B n e a b c x d : ℝ} (B1 : 1 ≤ B) (n0 : 0 ≤ n) (n1 : n ≤ 1) (e0 : 0 ≤ e) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (x0 : 0 ≤ x)
    (d0 : 0 ≤ d) (an : a ≤ n) (bn : b ≤ n) (cn : c ≤ n) (xn : x ≤ n) (dn : d ≤ B * e) :
    a * d + (a * (B + e) + e + B * c + B * x + d) * ((a ^ 2 + e) / 2) + B * b * d + B * c * (a * e + e) + B * c * b * (e + B * x + d) +
      B * c * ((a ^ 2 + e) / 2) ≤ 11 * B ^ 2 * (n ^ 3 + n * e + e ^ 2) := by
  have B0 : 0 ≤ B := by linarith
  have ne0 : 0 ≤ n * e := by positivity
  have f1 : n ^ 2 * e ≤ n * e := by nlinarith
  have f2 : n ^ 3 * e ≤ n * e := by nlinarith [mul_le_mul_of_nonneg_left f1 n0]
  have f3 : n * e ^ 2 ≤ e ^ 2 := by nlinarith [sq_nonneg e]
  have f4 := mul_le_mul_of_nonneg_left f1 B0
  have f5 := mul_le_mul_of_nonneg_left f1 (sq_nonneg B)
  have BB : B ≤ B ^ 2 := by nlinarith
  have B2 : 1 ≤ B ^ 2 := by nlinarith
  have g1 := mul_le_mul_of_nonneg_right BB (by positivity : 0 ≤ n ^ 3)
  have g2 := mul_le_mul_of_nonneg_right BB ne0
  have g3 := mul_le_mul_of_nonneg_right BB (sq_nonneg e)
  have k2 := mul_le_mul_of_nonneg_right B2 ne0
  have k3 := mul_le_mul_of_nonneg_right B2 (sq_nonneg e)
  have g0 : 0 ≤ B ^ 2 * n ^ 3 := by positivity
  have e2 : 0 ≤ B ^ 2 * e ^ 2 := by positivity
  have e3 : 0 ≤ B ^ 2 * (n * e) := by positivity
  calc _ ≤ n * (B * e) + (n * (B + e) + e + B * n + B * n + B * e) * ((n ^ 2 + e) / 2) + B * n * (B * e) + B * n * (n * e + e) +
        B * n * n * (e + B * n + B * e) + B * n * ((n ^ 2 + e) / 2) := by gcongr
    _ = 4 * (B * (n * e)) + B ^ 2 * (n * e) + B ^ 2 * (n ^ 2 * e) + 5 / 2 * (B * (n ^ 2 * e)) + 1 / 2 * (n ^ 3 * e) + 1 / 2 * (n * e ^ 2) +
        1 / 2 * (n ^ 2 * e) + 1 / 2 * e ^ 2 + 1 / 2 * (B * e ^ 2) + 2 * (B * n ^ 3) + B ^ 2 * n ^ 3 := by ring
    _ ≤ 11 * (B ^ 2 * n ^ 3 + B ^ 2 * (n * e) + B ^ 2 * e ^ 2) := by linarith
    _ = _ := by ring

/-- The bound for the drift from the bounds for its terms. Here `a, b, c, x` are the lengths of `Z`, of the two parts of `X`, and of `X`. -/
theorem key_num {γ ε η m M K B e a b c x d q Δ Dr zr xr uu tt ss zz : ℝ} (hΔ : Δ = (M - m) / 2) (Δ0 : 0 ≤ Δ) (ε0 : 0 ≤ ε) (η0 : 0 ≤ η) (m0 : 0 ≤ m)
    (K0 : 0 ≤ K) (hB : B = 1 + M + K + ε + η) (M0 : 0 ≤ M) (e0 : 0 ≤ e) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (x0 : 0 ≤ x) (d0 : 0 ≤ d) (q0 : 0 ≤ q)
    (ε1 : ε ≤ γ / 10) (xbc : x ≤ b + c)
    (hD : Dr = -((γ - ε) * a ^ 2) + zr + uu + ε * (xr - (M + m) / 2 * b ^ 2 + tt) + η * ss - η * γ * c ^ 2 + η * zz)
    (h1 : zr ≤ a * (Δ * x + d)) (h2 : xr ≤ b * (Δ * x + d)) (h3 : uu ≤ (a * (K + e) + e + (M + m) / 2 * c + (Δ * x + d)) * q)
    (h4 : tt ≤ c * (a * (K + e) + e)) (h5 : ss ≤ c * (b * ((K + e) + M * x + d))) (h6 : zz ≤ c * q)
    (F : Δ * a * b + Δ * a * c + ε * Δ * b * c + ε * K * a * c + η * K * b * c ≤
      13 / 20 * (γ * a ^ 2) + 19 / 20 * (ε * m * b ^ 2) + 113 / 120 * (η * γ * c ^ 2)) :
    Dr ≤ -(γ / 4 * a ^ 2) - ε * m / 20 * b ^ 2 - 7 * (η * γ) / 120 * c ^ 2 +
      (a * d + (a * (B + e) + e + B * c + B * x + d) * q + B * b * d + B * c * (a * e + e) + B * c * b * (e + B * x + d) + B * c * q) := by
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have s1 := mul_le_mul_of_nonneg_left xbc (mul_nonneg a0 Δ0)
  have s2 := mul_le_mul_of_nonneg_left xbc (mul_nonneg (mul_nonneg ε0 Δ0) b0)
  have s3 := mul_le_mul_of_nonneg_right ε1 (sq_nonneg a)
  have s4 : ε * (M + m) / 2 * b ^ 2 = ε * Δ * b ^ 2 + ε * m * b ^ 2 := by rw [hΔ]; ring
  have r1 : (a * (K + e) + e + (M + m) / 2 * c + (Δ * x + d)) * q ≤ (a * (B + e) + e + B * c + B * x + d) * q := by
    have k1 : K ≤ B := by rw [hB]; linarith
    have k2 : (M + m) / 2 ≤ B := by rw [hB]; linarith
    have k3 : Δ ≤ B := by rw [hB, hΔ]; linarith
    have := add_le_add (add_le_add (mul_le_mul_of_nonneg_left k1 a0) (mul_le_mul_of_nonneg_right k2 c0)) (mul_le_mul_of_nonneg_right k3 x0)
    exact mul_le_mul_of_nonneg_right (by linarith) q0
  have eB : ε ≤ B := by rw [hB]; linarith
  have nB : η ≤ B := by rw [hB]; linarith
  have MB : M ≤ B := by rw [hB]; linarith
  have r2 := mul_le_mul_of_nonneg_right eB (mul_nonneg b0 d0)
  have r3 := mul_le_mul_of_nonneg_right eB (mul_nonneg c0 (add_nonneg (mul_nonneg a0 e0) e0))
  have r4 : η * (c * (b * (e + M * x + d))) ≤ B * (c * (b * (e + B * x + d))) := by gcongr
  have r5 := mul_le_mul_of_nonneg_right nB (mul_nonneg c0 q0)
  have u2 := mul_le_mul_of_nonneg_left h2 ε0
  have u4 := mul_le_mul_of_nonneg_left h4 ε0
  have u5 := mul_le_mul_of_nonneg_left h5 η0
  have u6 := mul_le_mul_of_nonneg_left h6 η0
  have v3 := h3.trans r1
  have w2 : ε * (b * (Δ * x + d)) = ε * Δ * b * x + ε * (b * d) := by ring
  have w4 : ε * (c * (a * (K + e) + e)) = ε * K * a * c + ε * (c * (a * e + e)) := by ring
  have w5 : η * (c * (b * ((K + e) + M * x + d))) = η * K * b * c + η * (c * (b * (e + M * x + d))) := by ring
  have w1 : a * (Δ * x + d) = a * Δ * x + a * d := by ring
  rw [w1] at h1
  rw [w2] at u2
  rw [w4] at u4
  rw [w5] at u5
  have z1 : a * Δ * (b + c) = Δ * a * b + Δ * a * c := by ring
  have z2 : ε * Δ * b * (b + c) = ε * Δ * b ^ 2 + ε * Δ * b * c := by ring
  rw [z1] at s1
  rw [z2] at s2
  have eq : Dr = -(γ * a ^ 2) + ε * a ^ 2 + zr + uu + ε * xr - ε * (M + m) / 2 * b ^ 2 + ε * tt + η * ss - η * γ * c ^ 2 + η * zz := by rw [hD]; ring
  rw [eq, s4]
  generalize (a * (B + e) + e + B * c + B * x + d) * q = Q1 at *
  linarith

/-- For small `n` the terms of higher order are smaller than the damping. -/
theorem absorb {c B n e : ℝ} (c0 : 0 < c) (hn : 44 * B ^ 2 * n ≤ c) :
    -(c * n ^ 2) + 11 * B ^ 2 * (n ^ 3 + n * e + e ^ 2) ≤ -(c / 2 * n ^ 2) + (121 * B ^ 4 / c + 11 * B ^ 2) * e ^ 2 := by
  have a := mul_le_mul_of_nonneg_right hn (sq_nonneg n)
  have b := young2 (k := 11 * B ^ 2) (p := c / 4) (q := 121 * B ^ 4 / c) (by positivity) (by positivity) (le_of_eq (by field_simp; ring)) n e
  linarith

end num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The mean velocity of the direction `u`: the kick turns it towards `S`, and the noise acts as friction. -/
noncomputable def dirV (γ : ℝ) (u S : E) : E := S - ⟪u, S⟫ • u - γ • u

/-- The mean velocity of the difference `Z = u - p`. -/
noncomputable def difV (γ : ℝ) (Z u S T : E) : E := S - T - ⟪u, S⟫ • u - γ • Z

/-- **The drift**: the derivative of `phi` along the mean motion. -/
noncomputable def drift (β ε η γ : ℝ) (X Z u S T : E) : ℝ :=
  β * ⟪X, Z⟫ + ⟪Z, difV γ Z u S T⟫ + ε * (‖Z‖ ^ 2 + ⟪X, difV γ Z u S T⟫) + η * ⟪u, X⟫ * (⟪X, dirV γ u S⟫ + ⟪u, Z⟫)

/-- **The drift in the coordinates along `u` and orthogonal to `u`.** The choice of `β` cancels the products `X·Z`. -/
theorem drift_eq {β ε η γ b : ℝ} (hβ : β = b + ε * γ) (X Z u S T : E) : drift β ε η γ X Z u S T =
    -((γ - ε) * ‖Z‖ ^ 2) + ⟪Z, S - T + b • X⟫ - ⟪u, S⟫ * ⟪u, Z⟫ +
      ε * (⟪proj u X, S - T + b • X⟫ - b * (‖X‖ ^ 2 - ⟪u, X⟫ ^ 2) - ⟪u, X⟫ * (⟪Z, T⟫ + ⟪u - Z, T⟫)) +
      η * ⟪u, X⟫ * ⟪proj u X, S⟫ - η * γ * ⟪u, X⟫ ^ 2 + η * ⟪u, X⟫ * ⟪u, Z⟫ := by
  rw [drift, difV, dirV, proj, hβ]
  simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm X Z, real_inner_comm X u, real_inner_comm Z u]
  ring

section geo
variable {m M K h e : ℝ} {X Z u S T : E}

/-- `u·Z` in terms of `|Z|²` and `1 - |p|²`. -/
theorem uz_le (hu : ‖u‖ = 1) (l2 : |1 - ‖u - Z‖ ^ 2| ≤ e) : |⟪u, Z⟫| ≤ (‖Z‖ ^ 2 + e) / 2 := by
  have q : ‖u - Z‖ ^ 2 = 1 - 2 * ⟪u, Z⟫ + ‖Z‖ ^ 2 := by rw [norm_sub_sq_real, hu]; ring
  have := abs_le.mp l2
  rw [abs_le]; constructor <;> linarith [sq_nonneg ‖Z‖]

/-- The length of the score at the midpoint. -/
theorem s_le (m0 : 0 < m) (mM : m ≤ M) (l3 : ‖T‖ ≤ K + e) (hS : ‖S - T + ((M + m) / 2) • X‖ ≤ (M - m) / 2 * ‖X‖ + M * h / 2) :
    ‖S‖ ≤ (K + e) + M * ‖X‖ + M * h / 2 := by
  have hSR : S = (S - T + ((M + m) / 2) • X) + T - ((M + m) / 2) • X := by abel
  calc ‖S‖ ≤ ‖S - T + ((M + m) / 2) • X‖ + ‖T‖ + ‖((M + m) / 2) • X‖ := by
        nth_rw 1 [hSR]; exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ ((M - m) / 2 * ‖X‖ + M * h / 2) + (K + e) + (M + m) / 2 * ‖X‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < (M + m) / 2)]; gcongr
    _ = _ := by ring

/-- The component of the score along `u`. -/
theorem us_le (m0 : 0 < m) (mM : m ≤ M) (hu : ‖u‖ = 1) (l1 : |⟪u - Z, T⟫| ≤ e) (l3 : ‖T‖ ≤ K + e)
    (hS : ‖S - T + ((M + m) / 2) • X‖ ≤ (M - m) / 2 * ‖X‖ + M * h / 2) :
    |⟪u, S⟫| ≤ ‖Z‖ * (K + e) + e + (M + m) / 2 * |⟪u, X⟫| + ((M - m) / 2 * ‖X‖ + M * h / 2) := by
  have q : ⟪u, S⟫ = ⟪u, S - T + ((M + m) / 2) • X⟫ + (⟪Z, T⟫ + ⟪u - Z, T⟫) - (M + m) / 2 * ⟪u, X⟫ := by
    rw [inner_add_right, inner_sub_right, real_inner_smul_right, inner_sub_left]; ring
  have r1 : |⟪u, S - T + ((M + m) / 2) • X⟫| ≤ (M - m) / 2 * ‖X‖ + M * h / 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_; rw [hu, one_mul]; exact hS
  have r2 : |(M + m) / 2 * ⟪u, X⟫| = (M + m) / 2 * |⟪u, X⟫| := by rw [abs_mul, abs_of_pos (by linarith : 0 < (M + m) / 2)]
  have r3 : |⟪Z, T⟫| ≤ ‖Z‖ * (K + e) := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left l3 (norm_nonneg _))
  have r4 := abs_sub (⟪u, S - T + ((M + m) / 2) • X⟫ + (⟪Z, T⟫ + ⟪u - Z, T⟫)) ((M + m) / 2 * ⟪u, X⟫)
  have r5 := abs_add_le ⟪u, S - T + ((M + m) / 2) • X⟫ (⟪Z, T⟫ + ⟪u - Z, T⟫)
  have r6 := abs_add_le ⟪Z, T⟫ ⟪u - Z, T⟫
  rw [q]; linarith

end geo

/-- The bound for the drift in terms of the lengths. -/
theorem drift_pt {m M γ ε η h e K B : ℝ} (C : Coef m M γ ε η) (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ) (hK : K = √(2 * M))
    (hB : B = 1 + M + K + ε + η) {X Z u S T : E} (hu : ‖u‖ = 1) (h0 : 0 ≤ h)
    (he : h ≤ e) (l1 : |⟪u - Z, T⟫| ≤ e) (l2 : |1 - ‖u - Z‖ ^ 2| ≤ e) (l3 : ‖T‖ ≤ K + e)
    (hS : ‖S - T + ((M + m) / 2) • X‖ ≤ (M - m) / 2 * ‖X‖ + M * h / 2) :
    drift ((M + m) / 2 + ε * γ) ε η γ X Z u S T ≤
      -(γ / 4 * ‖Z‖ ^ 2) - ε * m / 20 * ‖proj u X‖ ^ 2 - 7 * (η * γ) / 120 * |⟪u, X⟫| ^ 2 +
        (‖Z‖ * (M * h / 2) + (‖Z‖ * (B + e) + e + B * |⟪u, X⟫| + B * ‖X‖ + M * h / 2) * ((‖Z‖ ^ 2 + e) / 2) + B * ‖proj u X‖ * (M * h / 2) +
        B * |⟪u, X⟫| * (‖Z‖ * e + e) + B * |⟪u, X⟫| * ‖proj u X‖ * (e + B * ‖X‖ + M * h / 2) + B * |⟪u, X⟫| * ((‖Z‖ ^ 2 + e) / 2)) := by
  have M0 : 0 < M := by linarith
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have e0 : 0 ≤ e := h0.trans he
  have b2 : ‖proj u X‖ ^ 2 = ‖X‖ ^ 2 - ⟪u, X⟫ ^ 2 := norm_proj_sq hu X
  have xbc : ‖X‖ ≤ ‖proj u X‖ + |⟪u, X⟫| := by
    have P2 := sq_abs ⟪u, X⟫
    nlinarith [abs_nonneg ⟪u, X⟫, norm_nonneg X, mul_nonneg (norm_nonneg (proj u X)) (abs_nonneg ⟪u, X⟫), norm_nonneg (proj u X)]
  have i4 := uz_le hu l2
  have i5 := s_le m0 mM l3 hS
  have i7 := us_le m0 mM hu l1 l3 hS
  have i3 : |⟪Z, T⟫| ≤ ‖Z‖ * (K + e) := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left l3 (norm_nonneg _))
  have F := form_le C m0 M0 g0 ‖Z‖ ‖proj u X‖ |⟪u, X⟫|
  rw [← hK] at F
  refine key_num (Δ := (M - m) / 2) rfl (by linarith) C.ε0.le C.η0.le m0.le K0 hB M0.le e0 (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) (norm_nonneg _)
    (by positivity) (by positivity) C.ε1 xbc (zr := ⟪Z, S - T + ((M + m) / 2) • X⟫) (xr := ⟪proj u X, S - T + ((M + m) / 2) • X⟫)
    (uu := -(⟪u, S⟫ * ⟪u, Z⟫)) (tt := -(⟪u, X⟫ * (⟪Z, T⟫ + ⟪u - Z, T⟫))) (ss := ⟪u, X⟫ * ⟪proj u X, S⟫) (zz := ⟪u, X⟫ * ⟪u, Z⟫)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ F
  · rw [drift_eq rfl, sq_abs, b2]; ring
  · exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hS (norm_nonneg _))
  · exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hS (norm_nonneg _))
  · refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul i7 i4 (abs_nonneg _) ((abs_nonneg _).trans i7)
  · refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add i3 l1)) (abs_nonneg _)
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left i5 (norm_nonneg _))) (abs_nonneg _)
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left i4 (abs_nonneg _)

/-- The drift for a distance `n ≤ 1`. -/
theorem drift_small {m M γ ε η B c n h e : ℝ} (C : Coef m M γ ε η) (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ) (hB : B = 1 + M + √(2 * M) + ε + η)
    (B1 : 1 ≤ B) (hc : c = min (γ / 4) (min (ε * m / 20) (7 * (η * γ) / 120))) {X Z u S T : E} (hn : n = √(‖X‖ ^ 2 + ‖Z‖ ^ 2)) (n1 : n ≤ 1)
    (hu : ‖u‖ = 1) (h0 : 0 ≤ h) (he : h ≤ e) (l1 : |⟪u - Z, T⟫| ≤ e) (l2 : |1 - ‖u - Z‖ ^ 2| ≤ e) (l3 : ‖T‖ ≤ √(2 * M) + e)
    (hS : ‖S - T + ((M + m) / 2) • X‖ ≤ (M - m) / 2 * ‖X‖ + M * h / 2) :
    drift ((M + m) / 2 + ε * γ) ε η γ X Z u S T ≤ -(c * n ^ 2) + 11 * B ^ 2 * (n ^ 3 + n * e + e ^ 2) := by
  have M0 : 0 < M := by linarith
  have n0 : 0 ≤ n := by rw [hn]; exact sqrt_nonneg _
  have n2 : n ^ 2 = ‖X‖ ^ 2 + ‖Z‖ ^ 2 := by rw [hn]; exact sq_sqrt (by positivity)
  have e0 : 0 ≤ e := h0.trans he
  have b2 : ‖proj u X‖ ^ 2 = ‖X‖ ^ 2 - ⟪u, X⟫ ^ 2 := norm_proj_sq hu X
  have P2 := sq_abs ⟪u, X⟫
  have x2 := sq_nonneg ‖X‖
  have z2 := sq_nonneg ‖Z‖
  have p2 := sq_nonneg ⟪u, X⟫
  have j2 := sq_nonneg ‖proj u X‖
  have an : ‖Z‖ ≤ n := by rw [hn]; exact le_sqrt_of_sq_le (by linarith)
  have xn : ‖X‖ ≤ n := by rw [hn]; exact le_sqrt_of_sq_le (by linarith)
  have bn : ‖proj u X‖ ≤ n := by rw [hn]; exact le_sqrt_of_sq_le (by linarith)
  have cn : |⟪u, X⟫| ≤ n := by rw [hn]; exact le_sqrt_of_sq_le (by linarith)
  have A := drift_pt C m0 mM g0 rfl hB hu h0 he l1 l2 l3 hS
  have dn : M * h / 2 ≤ B * e := by
    have MB : M ≤ B := by rw [hB]; linarith [sqrt_nonneg (2 * M), C.ε0, C.η0]
    have := mul_le_mul MB he h0 (by linarith)
    linarith [mul_nonneg M0.le h0]
  have G := rest_num (B := B) (n := n) (e := e) (a := ‖Z‖) (b := ‖proj u X‖) (c := |⟪u, X⟫|) (x := ‖X‖) (d := M * h / 2) B1 n0 n1 e0
    (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) (norm_nonneg _) (by positivity) an bn cn xn dn
  have mn : c * n ^ 2 ≤ γ / 4 * ‖Z‖ ^ 2 + ε * m / 20 * ‖proj u X‖ ^ 2 + 7 * (η * γ) / 120 * |⟪u, X⟫| ^ 2 := by
    have q1 := mul_le_mul_of_nonneg_right (hc.trans_le (min_le_left _ _)) z2
    have q2 := mul_le_mul_of_nonneg_right (hc.trans_le ((min_le_right _ _).trans (min_le_left _ _))) j2
    have q3 := mul_le_mul_of_nonneg_right (hc.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (sq_nonneg |⟪u, X⟫|)
    have q4 : n ^ 2 = ‖Z‖ ^ 2 + ‖proj u X‖ ^ 2 + |⟪u, X⟫| ^ 2 := by rw [n2, b2, P2]; ring
    rw [q4, mul_add, mul_add]; linarith
  linarith

/-- **From the lengths to the Lyapunov function.** If the drift is at most `-c n² + 11 B² (n³ + n e + e²)` for every distance `n ≤ 1`, then it is at
most `-c₁ φ + C₀ e²` close to the reference chain. -/
theorem of_small.{u} {m M γ β ε η c B : ℝ} (β0 : 0 < β) (e2 : ε ^ 2 ≤ β / 2) (η0 : 0 < η) (c0 : 0 < c) (B1 : 1 ≤ B)
    (H : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X Z u S T : E) (h e n : ℝ), n = √(‖X‖ ^ 2 + ‖Z‖ ^ 2) → n ≤ 1 →
      ‖u‖ = 1 → 0 ≤ h → h ≤ e → |⟪u - Z, T⟫| ≤ e → |1 - ‖u - Z‖ ^ 2| ≤ e → ‖T‖ ≤ √(2 * M) + e →
      ‖S - T + ((M + m) / 2) • X‖ ≤ (M - m) / 2 * ‖X‖ + M * h / 2 →
      drift β ε η γ X Z u S T ≤ -(c * n ^ 2) + 11 * B ^ 2 * (n ^ 3 + n * e + e ^ 2)) :
    ∃ c₁ C₀ δ : ℝ, 0 < c₁ ∧ 0 ≤ C₀ ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X Z u S T : E) (h e : ℝ),
      ‖u‖ = 1 → 0 ≤ h → h ≤ e → |⟪u - Z, T⟫| ≤ e → |1 - ‖u - Z‖ ^ 2| ≤ e → ‖T‖ ≤ √(2 * M) + e →
      ‖S - T + ((M + m) / 2) • X‖ ≤ (M - m) / 2 * ‖X‖ + M * h / 2 → phi β ε η X Z ⟪u, X⟫ ≤ δ →
      ‖X‖ ^ 2 + ‖Z‖ ^ 2 ≤ 1 ∧ drift β ε η γ X Z u S T ≤ -(c₁ * phi β ε η X Z ⟪u, X⟫) + C₀ * e ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r, r = min 1 (c / (44 * B ^ 2)) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact lt_min one_pos (by positivity)
  have r1 : r ≤ 1 := by rw [hr]; exact min_le_left _ _
  have r2 : 44 * B ^ 2 * r ≤ c := by
    have : r ≤ c / (44 * B ^ 2) := by rw [hr]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have main : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X Z u S T : E) (h e : ℝ),
      ‖u‖ = 1 → 0 ≤ h → h ≤ e → |⟪u - Z, T⟫| ≤ e → |1 - ‖u - Z‖ ^ 2| ≤ e → ‖T‖ ≤ √(2 * M) + e →
      ‖S - T + ((M + m) / 2) • X‖ ≤ (M - m) / 2 * ‖X‖ + M * h / 2 → ‖X‖ ^ 2 + ‖Z‖ ^ 2 ≤ r ^ 2 →
      drift β ε η γ X Z u S T ≤ -(c / 2 * (‖X‖ ^ 2 + ‖Z‖ ^ 2)) + (121 * B ^ 4 / c + 11 * B ^ 2) * e ^ 2 := by
    intro E _ _ X Z u S T h e hu h0 he l1 l2 l3 hS hr2
    have n2 : √(‖X‖ ^ 2 + ‖Z‖ ^ 2) ^ 2 = ‖X‖ ^ 2 + ‖Z‖ ^ 2 := sq_sqrt (by positivity)
    have nr : √(‖X‖ ^ 2 + ‖Z‖ ^ 2) ≤ r := (sqrt_le_sqrt hr2).trans_eq (sqrt_sq r0.le)
    have := (H E X Z u S T h e _ rfl (nr.trans r1) hu h0 he l1 l2 l3 hS).trans
      (absorb c0 ((mul_le_mul_of_nonneg_left nr (by positivity)).trans r2))
    rwa [n2] at this
  have l0 : 0 < min β 1 / 8 := div_pos (lt_min β0 one_pos) (by norm_num)
  have H0 : 0 < β + η + 1 := by positivity
  refine ⟨c / 2 / (β + η + 1), 121 * B ^ 4 / c + 11 * B ^ 2, min 1 (min β 1 / 8 * r ^ 2), by positivity, by positivity, lt_min one_pos (by positivity),
    min_le_left _ _, ?_⟩
  intro E _ _ X Z u S T h e hu h0 he l1 l2 l3 hS hφ
  have lo := phi_ge β0 e2 η0.le X Z ⟪u, X⟫
  have hi := phi_le (ε := ε) β0 e2 η0.le X Z (sq_le hu X)
  have p0 : 0 ≤ η / 2 * ⟪u, X⟫ ^ 2 := by positivity
  have hr2 : ‖X‖ ^ 2 + ‖Z‖ ^ 2 ≤ r ^ 2 := le_of_mul_le_mul_left (by linarith [hφ.trans (min_le_right _ _)]) l0
  refine ⟨hr2.trans (pow_le_one₀ r0.le r1), (main E X Z u S T h e hu h0 he l1 l2 l3 hS hr2).trans ?_⟩
  have fin : c / 2 / (β + η + 1) * phi β ε η X Z ⟪u, X⟫ ≤ c / 2 * (‖X‖ ^ 2 + ‖Z‖ ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ H0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hi.trans (le_of_eq (mul_comm _ _))) (by positivity)
  linarith

/-- **Close to the reference chain the Lyapunov function decreases.** `e` is a bound for the step length `h`, for the products `p·T` and `1 - |p|²`
of the reference chain and for the excess of `|T|` over `√(2 M)`. The constants do not depend on the space. -/
theorem drift_le.{u} {m M γ ε η : ℝ} (C : Coef m M γ ε η) (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ) :
    ∃ c C₀ δ : ℝ, 0 < c ∧ 0 ≤ C₀ ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X Z u S T : E) (h e : ℝ),
      ‖u‖ = 1 → 0 ≤ h → h ≤ e → |⟪u - Z, T⟫| ≤ e → |1 - ‖u - Z‖ ^ 2| ≤ e → ‖T‖ ≤ √(2 * M) + e →
      ‖S - T + ((M + m) / 2) • X‖ ≤ (M - m) / 2 * ‖X‖ + M * h / 2 → phi ((M + m) / 2 + ε * γ) ε η X Z ⟪u, X⟫ ≤ δ →
      ‖X‖ ^ 2 + ‖Z‖ ^ 2 ≤ 1 ∧
      drift ((M + m) / 2 + ε * γ) ε η γ X Z u S T ≤ -(c * phi ((M + m) / 2 + ε * γ) ε η X Z ⟪u, X⟫) + C₀ * e ^ 2 := by
  have M0 : 0 < M := by linarith
  have ε0 := C.ε0
  have η0 := C.η0
  have β0 : 0 < (M + m) / 2 + ε * γ := by positivity
  have e2 : ε ^ 2 ≤ ((M + m) / 2 + ε * γ) / 2 := by nlinarith [mul_le_mul_of_nonneg_left C.ε1 ε0.le]
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + M + √(2 * M) + ε + η := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by rw [hB]; linarith [sqrt_nonneg (2 * M)]
  obtain ⟨c, hc⟩ : ∃ c, c = min (γ / 4) (min (ε * m / 20) (7 * (η * γ) / 120)) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  exact of_small β0 e2 η0 c0 B1 fun E _ _ X Z u S T h e n hn n1 hu h0 he l1 l2 l3 hS =>
    drift_small C m0 mM g0 hB B1 hc hn n1 hu h0 he l1 l2 l3 hS

end RTS.LngDrift
