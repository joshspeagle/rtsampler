import RTS.Accuracy.LowFriction.LowFrictionStep
import RTS.Directional.MiniBatchStep.RefreshThirdOrder

/-!
# The numbers at low friction (paper: `prop:low-friction`)

`num_low`: if the gap is positive, `γ h ≤ 1` and `2 M h ≤ γ`, then the form of `ExplCircle` with the explicit rate `rat` satisfies the
conditions `Num` of a step with a batch. The form is comparable to `h² |v|² + W h² |y|²` with `W = γ² / 4 + √(m M)`.
-/

open Real
open scoped RealInnerProductSpace

namespace RTS.ExplNum

open ExplCircle ExplStep RefreshExpansion

/-- The weight of the position in the form. -/
noncomputable def Wt (γ m M : ℝ) : ℝ := γ ^ 2 / 4 + √(m * M)

theorem Wt_pos {γ m M : ℝ} (m0 : 0 < m) (mM : m ≤ M) : 0 < Wt γ m M := by
  have : 0 < M := m0.trans_le mM
  unfold Wt; positivity

/-- `e^{-x} ≤ 1 - 3 x / 4` for small `x`. -/
theorem exp_up {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2) : exp (-x) ≤ 1 - 3 / 4 * x := by
  have a := quadratic_le_exp_of_nonneg x0
  have r : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  have p := exp_pos (-x)
  have k : (1 + x + x ^ 2 / 2) * exp (-x) ≤ 1 := by
    calc (1 + x + x ^ 2 / 2) * exp (-x) ≤ exp x * exp (-x) := by gcongr
      _ = 1 := r
  have k2 : 1 ≤ (1 + x + x ^ 2 / 2) * (1 - 3 / 4 * x) := by nlinarith [mul_nonneg x0 (sub_nonneg.mpr x1), mul_nonneg x0 (mul_nonneg x0 (sub_nonneg.mpr x1))]
  exact le_of_mul_le_mul_left (k.trans k2) (by positivity)

set_option maxHeartbeats 1600000 in
/-- The bookkeeping, with `c = q²`, `x = γ h / 2`, `g = √(m M)` and `ρ = 1 - σ`. -/
theorem book {q σ e m M g h x z s ρ : ℝ} (hσ : σ = 1 - ρ) (he : e = h ^ 2 * (1 + q ^ 2) / 2) (x0 : 0 < x) (x1 : x ≤ 1 / 2)
    (q0 : 3 / 5 ≤ q) (q1 : q ≤ 1 - 3 / 4 * x) (qx : 1 - q ^ 2 ≤ 2 * x) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ x / 3) (ρ2 : 3 * ρ * (1 + q ^ 2) ≤ 1 - q ^ 2)
    (g0 : 0 < g) (gM : g ≤ M) (hM : h ^ 2 * M ≤ x) (h0 : 0 < h) (z0 : 0 ≤ z) (s0 : 0 ≤ s) (zl : e ^ 2 * g ^ 2 ≤ 3 * z ^ 2) (zu : z ≤ e * g - s)
    (hs : ρ * (σ - q ^ 2) = σ * s) (mM : m ≤ M) :
    0 ≤ bf q σ (σ * z) ∧ bf q σ (σ * z) * (1 + q ^ 2) ≤ 2 * q ^ 2 ∧ e * M ≤ 2 * (1 - bf q σ (σ * z)) ∧
      (x ^ 2 + g * h ^ 2) / 12 ≤ 1 - bf q σ (σ * z) ^ 2 / q ^ 2 ∧ 1 + q ^ 2 - 2 * bf q σ (σ * z) ≤ 4 * (x ^ 2 + g * h ^ 2) := by
  have qp : 0 < q := by linarith
  have q2 : q < 1 := by nlinarith
  have c1 : 9 / 25 ≤ q ^ 2 := by nlinarith
  have c2 : q ^ 2 ≤ 1 := by nlinarith
  have σ0 : 5 / 6 ≤ σ := by rw [hσ]; linarith
  have σ1 : σ ≤ 1 := by rw [hσ]; linarith
  have h2 : 0 < h ^ 2 := by positivity
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ h ^ 2 := by rw [he]; nlinarith
  have e2 : 17 / 25 * h ^ 2 ≤ e := by rw [he]; nlinarith
  have eg : e * g ≤ x := by
    calc e * g ≤ h ^ 2 * M := by gcongr
      _ ≤ x := hM
  have eg0 : 0 < e * g := by positivity
  have z1 : e * g ≤ 2 * z := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg z]
  have sz : s ≤ z := by linarith
  have z2 : z ≤ e * g := by linarith
  obtain ⟨U, hU⟩ : ∃ U, U = σ ^ 2 + q ^ 2 := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; positivity
  have U1 : 1 ≤ U := by rw [hU]; nlinarith
  have U2 : U ≤ 2 := by rw [hU]; nlinarith
  obtain ⟨b, hb⟩ : ∃ b, b = bf q σ (σ * z) := ⟨_, rfl⟩
  have bU : b * U = q * (σ * (2 * q - z)) := by rw [hb, bf, ← hU]; field_simp
  rw [← hb]
  have y0 : 0 ≤ 2 * q - z := by linarith
  have b0 : 0 ≤ b := by
    have : 0 ≤ b * U := by rw [bU]; positivity
    exact nonneg_of_mul_nonneg_left this U0
  have b1 : b * (1 + q ^ 2) ≤ 2 * q ^ 2 := by
    refine le_of_mul_le_mul_right ?_ U0
    have k : 2 * q * s ≤ z * (1 + q ^ 2) := by
      have : 2 * q ≤ 1 + q ^ 2 := by nlinarith [sq_nonneg (1 - q)]
      calc 2 * q * s ≤ (1 + q ^ 2) * z := by gcongr
        _ = _ := by ring
    have k2 : 2 * q ^ 2 * U - b * (1 + q ^ 2) * U = q * σ * (z * (1 + q ^ 2) - 2 * q * s) := by
      have : b * (1 + q ^ 2) * U = b * U * (1 + q ^ 2) := by ring
      rw [this, bU, hU]
      have hρ : ρ = 1 - σ := by linarith
      rw [hρ] at hs
      linear_combination (-(2 * q ^ 2)) * hs
    have : 0 ≤ q * σ * (z * (1 + q ^ 2) - 2 * q * s) := mul_nonneg (by positivity) (by linarith)
    linarith
  refine ⟨b0, b1, ?_, ?_, ?_⟩
  · have k1 : x ≤ 1 - q ^ 2 := by nlinarith
    have k2 : e * M ≤ x := by
      have M0 : 0 < M := g0.trans_le gM
      calc e * M ≤ h ^ 2 * M := by gcongr
        _ ≤ x := hM
    have k3 : (1 - q ^ 2) ≤ (1 - b) * (1 + q ^ 2) := by linarith
    have k4 : 0 ≤ 1 - b := by
      have : 0 ≤ (1 - b) * (1 + q ^ 2) := by linarith
      exact nonneg_of_mul_nonneg_left this (by positivity)
    nlinarith
  · have e3 : b ^ 2 / q ^ 2 = (σ * (2 * q - z)) ^ 2 / U ^ 2 := by
      have : b = q * (σ * (2 * q - z)) / U := by rw [← bU]; field_simp
      rw [this]; field_simp
    have k1 : ((σ - q) ^ 2 + σ * z) / U ≤ 1 - b ^ 2 / q ^ 2 := by
      rw [e3, le_sub_iff_add_le, div_add_div _ _ U0.ne' (by positivity), div_le_one (by positivity)]
      have a1 : (σ - q) ^ 2 + σ * z = U - σ * (2 * q - z) := by rw [hU]; ring
      have a2 : 0 ≤ (σ - q) ^ 2 + σ * z := by positivity
      have a3 : 0 ≤ σ * (2 * q - z) := by positivity
      rw [a1] at a2 ⊢
      obtain ⟨B, hB⟩ : ∃ B, B = σ * (2 * q - z) := ⟨_, rfl⟩
      rw [← hB] at a2 a3 ⊢
      have k : 0 ≤ U * ((U - B) * B) := by positivity
      have : (U - B) * U ^ 2 + U * B ^ 2 = U * U ^ 2 - U * ((U - B) * B) := by ring
      linarith
    refine le_trans ?_ k1
    rw [div_le_div_iff₀ (by norm_num) U0]
    have k2 : 5 / 12 * x ≤ σ - q := by rw [hσ]; linarith
    have k3 : (5 / 12 * x) ^ 2 ≤ (σ - q) ^ 2 := by gcongr
    have k4 : 5 / 6 * (17 / 50 * (h ^ 2 * g)) ≤ σ * z := by
      have a1 : 17 / 25 * h ^ 2 * g ≤ e * g := by gcongr
      have a2 : 17 / 50 * (h ^ 2 * g) ≤ z := by linarith
      gcongr
    have k5 : (x ^ 2 + g * h ^ 2) * U ≤ (x ^ 2 + g * h ^ 2) * 2 := by gcongr
    have k6 : 0 ≤ g * h ^ 2 := by positivity
    have k7 : (5 / 12 * x) ^ 2 = 25 / 144 * x ^ 2 := by ring
    have k8 := sq_nonneg x
    rw [k7] at k3
    linarith
  · refine le_of_mul_le_mul_right ?_ U0
    have k1 : (1 + q ^ 2 - 2 * b) * U = (1 - q ^ 2) ^ 2 - ρ * (2 * (1 - q ^ 2) - (1 + q ^ 2) * ρ) + 2 * (q * σ) * z := by
      have : (1 + q ^ 2 - 2 * b) * U = (1 + q ^ 2) * U - 2 * (b * U) := by ring
      rw [this, bU, hU, hσ]; ring
    have k2 : 0 ≤ ρ * (2 * (1 - q ^ 2) - (1 + q ^ 2) * ρ) := mul_nonneg ρ0.le (by nlinarith)
    have k3 : (1 - q ^ 2) ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (by linarith) qx 2
    have k4 : 2 * (q * σ) * z ≤ U * (h ^ 2 * g) := by
      have a1 : 2 * (q * σ) ≤ U := by rw [hU]; nlinarith [sq_nonneg (σ - q)]
      have a2 : z ≤ h ^ 2 * g := z2.trans (by gcongr)
      gcongr
    have k5 : (2 * x) ^ 2 ≤ (2 * x) ^ 2 * U := le_mul_of_one_le_right (by positivity) U1
    have k6 : 0 ≤ g * h ^ 2 * U := by positivity
    have k7 : 4 * (x ^ 2 + g * h ^ 2) * U = (2 * x) ^ 2 * U + 4 * (g * h ^ 2 * U) := by ring
    have k8 : U * (h ^ 2 * g) = g * h ^ 2 * U := by ring
    rw [k1, k7]
    rw [k8] at k4
    linarith

/-- **The conditions of the step hold for small steps.** -/
theorem num_low (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M)
    (G0 : 0 < gap γ h m M) (hg : γ * h ≤ 1) (hM : 2 * M * h ≤ γ) :
    0 < rat γ h m M ∧ rat γ h m M ≤ γ * h / 6 ∧ 9 / 25 ≤ ca γ h ∧ ca γ h ≤ 1 ∧
      ∃ b, Num E b (ca γ h) h ((1 - rat γ h m M) ^ 2) m M ∧ Wt γ m M * h ^ 2 / 12 ≤ 1 - b ^ 2 / ca γ h ∧
        1 + ca γ h - 2 * b ≤ 4 * (Wt γ m M * h ^ 2) := by
  have M0 : 0 < M := m0.trans_le mM
  obtain ⟨ρ0, ρ1, z, s, s0, z0, C, zl, zu, hs⟩ := cir_rate γ0 h0 m0 mM G0
  obtain ⟨x, hx⟩ : ∃ x, x = γ * h / 2 := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : x ≤ 1 / 2 := by rw [hx]; linarith
  have ec : ca γ h = exp (-(γ * h / 2)) ^ 2 := by unfold ca; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have th := RateSharp.tanh_bound (x := x) x0.le
  have tq := tanh_q x
  have cl : 9 / 25 ≤ ca γ h := by
    have a := exp_neg_one_gt_d9
    have : exp (-1) ≤ ca γ h := exp_le_exp.mpr (by linarith)
    linarith
  have qu := exp_up x0.le x1
  rw [← hx] at ρ1 C zl zu hs ec
  obtain ⟨q, hq⟩ : ∃ q, q = exp (-x) := ⟨_, rfl⟩
  have q0 : 0 < q := hq ▸ exp_pos _
  rw [← hq] at C zl zu hs ec th tq qu
  have q1 : 3 / 5 ≤ q := le_of_sq_le_sq (by rw [← ec]; linarith) q0.le
  have q2 : q < 1 := by linarith
  have qp : 0 < 1 + q ^ 2 := by positivity
  have c1 : q ^ 2 ≤ 1 := by nlinarith
  have g2 : √(m * M) ^ 2 = m * M := sq_sqrt (by positivity)
  have g0 : 0 < √(m * M) := by positivity
  have gM : √(m * M) ≤ M := le_of_sq_le_sq (by rw [g2]; nlinarith) M0.le
  have τ1 : tanh x ≤ x := by
    rw [tq, div_le_iff₀ qp]; exact th
  have ρ2 : rat γ h m M ≤ x / 3 := by linarith
  have ρ3 : 3 * rat γ h m M * (1 + q ^ 2) ≤ 1 - q ^ 2 := by
    have : tanh x * (1 + q ^ 2) = 1 - q ^ 2 := by rw [tq]; field_simp
    rw [← this]; gcongr; linarith
  have hM2 : h ^ 2 * M ≤ x := by rw [hx]; nlinarith
  have B := book (σ := 1 - rat γ h m M) (e := h ^ 2 * (1 + q ^ 2) / 2) rfl rfl x0 x1 q1 qu (by nlinarith) ρ0 ρ2 ρ3 g0 gM hM2 h0 z0 s0
    (by rw [g2]; exact zl) zu hs mM
  have eW : x ^ 2 + √(m * M) * h ^ 2 = Wt γ m M * h ^ 2 := by rw [hx, Wt]; ring
  rw [eW] at B
  refine ⟨ρ0, by rw [hx] at ρ2; linarith, cl, by rw [ec]; exact c1, bf q (1 - rat γ h m M) ((1 - rat γ h m M) * z), ?_, ?_, ?_⟩
  · rw [ec]
    exact ⟨by positivity, c1, h0, m0, mM, B.1, B.2.1, bf_lt C, B.2.2.1, fun d a p T => circle C T p⟩
  · rw [ec]; exact B.2.2.2.1
  · rw [ec]; exact B.2.2.2.2

/-- The constant of the drift. -/
theorem drift_num {b c γ h ρ : ℝ} (c0 : 9 / 25 ≤ c) (c1 : c ≤ 1) (cg : 1 - c ≤ γ * h) (b1 : b * (1 + c) ≤ 2 * c) (ρ1 : ρ ≤ γ * h / 6) :
    5 * ((1 + c) / 2) ^ 2 * ρ + (1 - c ^ 2) * (1 / 4 * (1 + 2 * b / c + 1 / c)) ≤ 3 * (γ * h) := by
  have cp : 0 < c := by linarith
  have y0 : 0 ≤ γ * h := by linarith
  have k1 : (1 - c ^ 2) * (1 / 4 * (1 + 2 * b / c + 1 / c)) ≤ γ * h * ((6 + c + 1 / c) / 4) := by
    have a1 : (1 + c) * (1 + 2 * b / c + 1 / c) ≤ 6 + c + 1 / c := by
      have : (1 + c) * (1 + 2 * b / c + 1 / c) = 2 + c + 1 / c + 2 * (b * (1 + c)) / c := by field_simp; ring
      rw [this]
      have : 2 * (b * (1 + c)) / c ≤ 4 := by rw [div_le_iff₀ cp]; linarith
      linarith
    have a2 : 0 ≤ (6 + c + 1 / c) / 4 := by positivity
    calc _ = (1 - c) * ((1 + c) * (1 + 2 * b / c + 1 / c) / 4) := by ring
      _ ≤ (1 - c) * ((6 + c + 1 / c) / 4) := by gcongr
      _ ≤ _ := by gcongr
  have k2 : 5 * ((1 + c) / 2) ^ 2 * ρ ≤ 5 * ((1 + c) / 2) ^ 2 * (γ * h / 6) := by gcongr
  have k3 : 5 * ((1 + c) / 2) ^ 2 * (1 / 6) + (6 + c + 1 / c) / 4 ≤ 3 := by
    refine le_of_mul_le_mul_right ?_ cp
    have : (5 * ((1 + c) / 2) ^ 2 * (1 / 6) + (6 + c + 1 / c) / 4) * c = 5 / 24 * (1 + c) ^ 2 * c + (6 * c + c ^ 2 + 1) / 4 := by field_simp; ring
    rw [this]
    nlinarith [mul_nonneg (sub_nonneg.mpr c0) (sub_nonneg.mpr c1), mul_nonneg (mul_nonneg cp.le cp.le) (sub_nonneg.mpr c1)]
  have := mul_le_mul_of_nonneg_left k3 y0
  linarith

end RTS.ExplNum
