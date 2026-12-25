import RTS.LargeData.LongRuns.LongRunPowers
import Mathlib
/-!
# Powers of the Lyapunov function in one step (paper: `thm:long-langevin`)

`pow_step` is a statement about real numbers. If `φ⁺ = φ + L + Q` with `L² ≤ 4 φ Q`, if the linear part is `L = h Dr + μ + R` with a drift
`Dr ≤ -c₀ φ + C₀ e²`, and if `Q` and `R` are small, then the powers of `φ⁺` decrease by the factor `1 - c₀ h/2`, up to a term with mean zero (a
multiple of `μ`) and a term of the order `h (e²)^q`. The rate does not depend on the power.
-/
open Real

namespace RTS.LngPow

/-- The linear part with its remainder. -/
theorem lin_le {c₀ C₀ φ h e G Dr μ R L : ℝ} (hc : 0 < c₀) (φ0 : 0 ≤ φ) (h0 : 0 ≤ h) (hL : L = h * Dr + μ + R) (hD : Dr ≤ -(c₀ * φ) + C₀ * e ^ 2)
    (hR : R ^ 2 ≤ φ * (h * e * G) ^ 2) (C0 : 0 ≤ C₀) (G1 : 1 ≤ G) :
    L ≤ -(7 / 8 * c₀ * (h * φ)) + μ + h * ((C₀ + 2 / c₀) * (e ^ 2 * G ^ 2)) := by
  have r : R ≤ h * (c₀ / 8 * φ + 2 / c₀ * (e ^ 2 * G ^ 2)) := by
    have a : R ^ 2 ≤ (h * (c₀ / 8 * φ + 2 / c₀ * (e ^ 2 * G ^ 2))) ^ 2 := by
      have b : 4 * ((c₀ / 8 * φ) * (2 / c₀ * (e ^ 2 * G ^ 2))) ≤ (c₀ / 8 * φ + 2 / c₀ * (e ^ 2 * G ^ 2)) ^ 2 := by
        nlinarith [sq_nonneg (c₀ / 8 * φ - 2 / c₀ * (e ^ 2 * G ^ 2))]
      have b' : 4 * ((c₀ / 8 * φ) * (2 / c₀ * (e ^ 2 * G ^ 2))) = φ * (e * G) ^ 2 := by field_simp; ring
      calc R ^ 2 ≤ h ^ 2 * (φ * (e * G) ^ 2) := hR.trans (le_of_eq (by ring))
        _ ≤ h ^ 2 * (c₀ / 8 * φ + 2 / c₀ * (e ^ 2 * G ^ 2)) ^ 2 := mul_le_mul_of_nonneg_left (b'.symm.trans_le b) (sq_nonneg h)
        _ = _ := by ring
    exact (abs_le_of_sq_le_sq' a (by positivity)).2
  have d := mul_le_mul_of_nonneg_left hD h0
  have g : e ^ 2 ≤ e ^ 2 * G ^ 2 := le_mul_of_one_le_right (sq_nonneg e) (one_le_pow₀ G1)
  have k := mul_le_mul_of_nonneg_left g (mul_nonneg h0 C0)
  rw [hL]; linarith

/-- The quadratic part. -/
theorem quad_le {θ φ h e G : ℝ} (θ0 : 0 < θ) (q : ℕ) (φ0 : 0 ≤ φ) (φ1 : φ ≤ 1) (h0 : 0 ≤ h) (he : h ≤ e) (G1 : 1 ≤ G) :
    ((h * φ + e ^ 2) * G) ^ (q + 1) ≤ θ * φ ^ (q + 1) + 2 ^ (q + 1) * (2 ^ (q + 1) / (4 * θ) + 1) * ((e ^ 2) ^ (q + 1) * G ^ (2 * (q + 1))) := by
  have G0 : 0 ≤ G := by linarith
  have e0 : 0 ≤ e := h0.trans he
  have a : ((h * φ + e ^ 2) * G) ^ (q + 1) ≤ 2 ^ (q + 1) * ((h * φ * G) ^ (q + 1) + (e ^ 2 * G) ^ (q + 1)) := by
    rw [add_mul]
    refine (add_pow_le (by positivity) (by positivity) (q + 1)).trans ?_
    have : (2 : ℝ) ^ (q + 1 - 1) ≤ 2 ^ (q + 1) := pow_le_pow_right₀ one_le_two (by omega)
    gcongr
  have b : 2 ^ (q + 1) * (h * φ * G) ^ (q + 1) ≤ θ * φ ^ (q + 1) + (2 ^ (q + 1)) ^ 2 / (4 * θ) * ((e ^ 2) ^ (q + 1) * G ^ (2 * (q + 1))) := by
    obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ (q + 1) * (h * G) ^ (q + 1) := ⟨_, rfl⟩
    have t2 : t ^ 2 ≤ (2 ^ (q + 1)) ^ 2 * ((e ^ 2) ^ (q + 1) * G ^ (2 * (q + 1))) := by
      have : (h * G) ^ (2 * (q + 1)) ≤ (e * G) ^ (2 * (q + 1)) := by gcongr
      calc t ^ 2 = (2 ^ (q + 1)) ^ 2 * (h * G) ^ (2 * (q + 1)) := by rw [ht]; ring
        _ ≤ (2 ^ (q + 1)) ^ 2 * (e * G) ^ (2 * (q + 1)) := by gcongr
        _ = _ := by rw [mul_pow, pow_mul e]
    have p1 : φ ^ (q + 1) ≤ 1 := pow_le_one₀ φ0 φ1
    have p0 : 0 ≤ φ ^ (q + 1) := pow_nonneg φ0 _
    have y : t ≤ θ + t ^ 2 / (4 * θ) := by
      rw [← sub_nonneg]
      have : θ + t ^ 2 / (4 * θ) - t = (2 * θ - t) ^ 2 / (4 * θ) := by field_simp; ring
      rw [this]; positivity
    calc 2 ^ (q + 1) * (h * φ * G) ^ (q + 1) = φ ^ (q + 1) * t := by rw [ht]; ring
      _ ≤ φ ^ (q + 1) * (θ + t ^ 2 / (4 * θ)) := by gcongr
      _ = θ * φ ^ (q + 1) + φ ^ (q + 1) * (t ^ 2 / (4 * θ)) := by ring
      _ ≤ θ * φ ^ (q + 1) + 1 * (t ^ 2 / (4 * θ)) := by gcongr
      _ ≤ θ * φ ^ (q + 1) + 1 * ((2 ^ (q + 1)) ^ 2 * ((e ^ 2) ^ (q + 1) * G ^ (2 * (q + 1))) / (4 * θ)) := by gcongr
      _ = _ := by ring
  have c : (e ^ 2 * G) ^ (q + 1) ≤ (e ^ 2) ^ (q + 1) * G ^ (2 * (q + 1)) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ G1 (by omega)) (by positivity)
  calc _ ≤ 2 ^ (q + 1) * (h * φ * G) ^ (q + 1) + 2 ^ (q + 1) * (e ^ 2 * G) ^ (q + 1) := a.trans (le_of_eq (by ring))
    _ ≤ (θ * φ ^ (q + 1) + (2 ^ (q + 1)) ^ 2 / (4 * θ) * ((e ^ 2) ^ (q + 1) * G ^ (2 * (q + 1)))) +
        2 ^ (q + 1) * ((e ^ 2) ^ (q + 1) * G ^ (2 * (q + 1))) := by gcongr
    _ = _ := by ring

/-- The linear part of the power. -/
theorem lin_part (q : ℕ) {c₀ C₀ : ℝ} (hc : 0 < c₀) (C0 : 0 ≤ C₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ φ L μ R Dr h e G : ℝ, 0 ≤ φ → 0 ≤ h → 1 ≤ G →
    L = h * Dr + μ + R → Dr ≤ -(c₀ * φ) + C₀ * e ^ 2 → R ^ 2 ≤ φ * (h * e * G) ^ 2 →
    (q + 1) * φ ^ q * L ≤ -(7 / 8 * c₀ * ((q + 1) * (h * φ ^ (q + 1)))) + (q + 1) * φ ^ q * μ + c₀ / 8 * (h * φ ^ (q + 1)) +
      h * (A * ((e ^ 2) ^ (q + 1) * G ^ (2 * (q + 1)))) := by
  obtain ⟨a, a0, ha⟩ := BigLongPow.mix q (δ := c₀ / (8 * (q + 1))) (by positivity)
  refine ⟨(q + 1) * (a * (C₀ + 2 / c₀) ^ (q + 1)), by positivity, ?_⟩
  intro φ L μ R Dr h e G φ0 h0 G1 hL hD hR
  have G0 : 0 ≤ G := by linarith
  have l1 := mul_le_mul_of_nonneg_left (lin_le hc φ0 h0 hL hD hR C0 G1) (by positivity : 0 ≤ (q + 1 : ℝ) * φ ^ q)
  obtain ⟨y, hy⟩ : ∃ y, y = (C₀ + 2 / c₀) * (e ^ 2 * G ^ 2) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have pw : y ^ (q + 1) = (C₀ + 2 / c₀) ^ (q + 1) * ((e ^ 2) ^ (q + 1) * G ^ (2 * (q + 1))) := by rw [hy, mul_pow, mul_pow, pow_mul G 2 (q + 1)]
  have l2 : φ ^ q * y ≤ c₀ / (8 * (q + 1)) * φ ^ (q + 1) + a * y ^ (q + 1) := by
    refine le_trans ?_ (ha φ y φ0 y0)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ φ0 (le_add_of_nonneg_right y0) q) y0
  have l3 := mul_le_mul_of_nonneg_left l2 (by positivity : 0 ≤ h * (q + 1 : ℝ))
  have l4 : h * (q + 1 : ℝ) * (c₀ / (8 * (q + 1)) * φ ^ (q + 1) + a * y ^ (q + 1)) =
      c₀ / 8 * (h * φ ^ (q + 1)) + h * ((q + 1) * (a * y ^ (q + 1))) := by field_simp
  rw [← hy] at l1
  calc _ ≤ _ := l1
    _ = -(7 / 8 * c₀ * ((q + 1) * (h * φ ^ (q + 1)))) + (q + 1) * φ ^ q * μ + h * (q + 1) * (φ ^ q * y) := by rw [pow_succ]; ring
    _ ≤ -(7 / 8 * c₀ * ((q + 1) * (h * φ ^ (q + 1)))) + (q + 1) * φ ^ q * μ + (c₀ / 8 * (h * φ ^ (q + 1)) + h * ((q + 1) * (a * y ^ (q + 1)))) := by
        rw [← l4]; gcongr
    _ = _ := by rw [pw]; ring

/-- The quadratic part of the power. -/
theorem quad_part (q : ℕ) {c₀ k : ℝ} (hc : 0 < c₀) (k0 : 0 ≤ k) : ∃ A : ℝ, 0 ≤ A ∧ ∀ φ Q h e G : ℝ, 0 ≤ φ → φ ≤ 1 → 0 ≤ h → h ≤ 1 → h ≤ e → 1 ≤ G →
    0 ≤ Q → Q ≤ h * ((h * φ + e ^ 2) * G) →
    k * (Q * (φ + Q) ^ q) ≤ c₀ / 4 * (h * φ ^ (q + 1)) + h * (A * ((e ^ 2) ^ (q + 1) * G ^ (2 * (q + 1)))) := by
  obtain ⟨b, b0, hb⟩ := BigLongPow.mix q (δ := c₀ / (8 * (k + 1))) (by positivity)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = c₀ / (8 * (k * b + 1)) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  refine ⟨k * (b * (2 ^ (q + 1) * (2 ^ (q + 1) / (4 * θ) + 1))), by positivity, ?_⟩
  intro φ Q h e G φ0 φ1 h0 h1 he G1 Q0 hQ
  have G0 : 0 ≤ G := by linarith
  have F0 : 0 ≤ φ ^ (q + 1) := by positivity
  have q3 := quad_le θ0 q φ0 φ1 h0 he G1
  obtain ⟨y, hy⟩ : ∃ y, y = (h * φ + e ^ 2) * G := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  rw [← hy] at hQ q3
  have Qy : Q ≤ y := hQ.trans (mul_le_of_le_one_left y0 h1)
  have q1 : Q * (φ + Q) ^ q ≤ h * (y * (φ + y) ^ q) := by
    calc Q * (φ + Q) ^ q ≤ (h * y) * (φ + y) ^ q := by gcongr
      _ = _ := by ring
  have q2 := (hb φ y φ0 y0).trans (add_le_add_right (mul_le_mul_of_nonneg_left q3 b0) _)
  have kk : k * (c₀ / (8 * (k + 1))) ≤ c₀ / 8 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have kb : k * b * θ ≤ c₀ / 8 := by
    rw [hθ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [mul_nonneg k0 b0]
  have s1 := mul_le_mul_of_nonneg_right kk (mul_nonneg h0 F0)
  have s2 := mul_le_mul_of_nonneg_right kb (mul_nonneg h0 F0)
  refine (mul_le_mul_of_nonneg_left (q1.trans (mul_le_mul_of_nonneg_left q2 h0)) k0).trans ?_
  generalize (e ^ 2) ^ (q + 1) * G ^ (2 * (q + 1)) = Y
  generalize φ ^ (q + 1) = F at *
  generalize 2 ^ (q + 1) * (2 ^ (q + 1) / (4 * θ) + 1) = W
  calc _ = k * (c₀ / (8 * (k + 1))) * (h * F) + k * b * θ * (h * F) + h * (k * (b * W) * Y) := by ring
    _ ≤ _ := by linarith

/-- **The powers of the Lyapunov function in one step.** The rate `c₀/2` does not depend on the power. -/
theorem pow_step (q : ℕ) {c₀ C₀ : ℝ} (hc : 0 < c₀) (C0 : 0 ≤ C₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ φ' L Q μ R Dr h e G : ℝ, 0 ≤ φ → φ ≤ 1 → 0 ≤ h → h ≤ 1 →
    h ≤ e → 1 ≤ G → φ' = φ + L + Q → 0 ≤ Q → L ^ 2 ≤ 4 * (φ * Q) → Q ≤ h * ((h * φ + e ^ 2) * G) → L = h * Dr + μ + R →
    Dr ≤ -(c₀ * φ) + C₀ * e ^ 2 → R ^ 2 ≤ φ * (h * e * G) ^ 2 →
    φ' ^ (q + 1) ≤ (1 - c₀ / 2 * h) * φ ^ (q + 1) + (q + 1) * φ ^ q * μ + C * h * ((e ^ 2) ^ (q + 1) * G ^ (2 * (q + 1))) := by
  obtain ⟨k, k0, hk⟩ := BigLongPow.step q
  obtain ⟨A, A0, hA⟩ := lin_part q hc C0
  obtain ⟨B, B0, hB⟩ := quad_part q hc k0
  refine ⟨A + B, by positivity, ?_⟩
  intro φ φ' L Q μ R Dr h e G φ0 φ1 h0 h1 he G1 hφ Q0 hL2 hQ hL hD hR
  have s1 := hk φ (L / 2) Q φ0 Q0 (by linarith)
  have s2 := hA φ L μ R Dr h e G φ0 h0 G1 hL hD hR
  have s3 := hB φ Q h e G φ0 φ1 h0 h1 he G1 Q0 hQ
  have eS : φ + 2 * (L / 2) + Q = φ' := by rw [hφ]; ring
  have e1 : 2 * ((q : ℝ) + 1) * φ ^ q * (L / 2) = (q + 1) * φ ^ q * L := by ring
  rw [eS, e1] at s1
  have F0 : 0 ≤ q * (c₀ * (h * φ ^ (q + 1))) := by positivity
  have F1 : 0 ≤ c₀ * (h * φ ^ (q + 1)) := by positivity
  generalize (e ^ 2) ^ (q + 1) * G ^ (2 * (q + 1)) = Y at *
  generalize φ ^ (q + 1) = F at *
  linarith

end RTS.LngPow
