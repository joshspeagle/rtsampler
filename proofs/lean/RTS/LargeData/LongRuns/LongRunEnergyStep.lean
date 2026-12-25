import RTS.LargeData.LongRuns.LongRunPosition

/-!
# The energy of the corrected position after one step (paper: `prop:long-runs`)

`point`: for given random numbers the power `q + 1` of the energy after one step of the chain is at most the power before the step, with a factor smaller than one, plus terms with
mean zero, a small multiple of a power of the velocity, and a term of the order `e ^ 2`. `BigLongDrift` takes the mean.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLongPoint

open BigDefs BigCorr RateEnergy BigLongPos
open ChainStep (mid)

/-- A power of a sum of three numbers. -/
theorem three (n : ℕ) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) : (1 + a + b) ^ n ≤ 4 ^ n * (1 + a ^ n + b ^ n) := by
  have h1 : (1 + a + b) ^ n ≤ 2 ^ (n - 1) * ((1 + a) ^ n + b ^ n) := add_pow_le (by positivity) b0 n
  have h2 : (1 + a) ^ n ≤ 2 ^ (n - 1) * (1 ^ n + a ^ n) := add_pow_le zero_le_one a0 n
  rw [one_pow] at h2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 ^ n := ⟨_, rfl⟩
  have t1 : 1 ≤ t := by rw [ht]; exact one_le_pow₀ (by norm_num)
  have t2 : (2 : ℝ) ^ (n - 1) ≤ t := by rw [ht]; exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
  have t4 : (4 : ℝ) ^ n = t * t := by rw [ht, ← mul_pow]; norm_num
  have an : 0 ≤ a ^ n := by positivity
  have bn : 0 ≤ b ^ n := by positivity
  calc (1 + a + b) ^ n ≤ t * (t * (1 + a ^ n) + b ^ n) := by
        refine h1.trans ?_
        have : (1 + a) ^ n ≤ t * (1 + a ^ n) := h2.trans (by gcongr)
        gcongr
    _ ≤ t * (t * (1 + a ^ n) + t * b ^ n) := by gcongr; exact le_mul_of_one_le_left bn t1
    _ = _ := by rw [t4]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The energy of the corrected position after one step**, for given random numbers. The terms `u b` and `⟪w, ζ⟫` have mean zero. -/
theorem point (q : ℕ) {C α b₀ l : ℝ} (α0 : 0 < α) (b0 : 0 < b₀) (l0 : 0 < l) (C1 : 1 ≤ C) : ∃ c₃ : ℝ, 0 ≤ c₃ ∧ ∀ {B : Type*} [Fintype B]
    {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e : ℝ}, Cmp p H s n K m q₀ h c σ e C α → Low H h e b₀ l →
    ∀ {ρ : ℝ}, ρ ≤ 1 → 4 * C ^ 2 * ρ ≤ b₀ * α ^ 2 * l → ∀ z : E × E, ‖mid h z - m‖ ≤ ρ → ∃ (u : B → ℝ) (w : E), ∑ b, p b * u b = 0 ∧
      ∀ b ζ, En H h (P1 p K m h c e (F1 s n K h c σ z (b, ζ))) ^ (q + 1) ≤ (1 - b₀ * α * l / 8 * e ^ 2) * En H h (P1 p K m h c e z) ^ (q + 1) + u b + ⟪w, ζ⟫ +
        c₃ * e ^ 2 * (1 + ‖z.2‖ ^ (4 * (q + 1)) + ‖ζ‖ ^ (4 * (q + 1))) := by
  have C0 : 0 < C := by linarith
  obtain ⟨ca, ca0, stp⟩ := BigLongPow.step q
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = b₀ * α * l / 8 := ⟨_, rfl⟩
  have c10 : 0 < c₁ := by rw [hc₁]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2 * C ^ 2 / α := ⟨_, rfl⟩
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂, κ₂ = 4 * C ^ 5 / α ^ 2 := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have κ20 : 0 ≤ κ₂ := by rw [hκ₂]; positivity
  obtain ⟨κ₃, hκ₃⟩ : ∃ κ₃, κ₃ = 3 * κ + κ₂ := ⟨_, rfl⟩
  have κ30 : 0 ≤ κ₃ := by rw [hκ₃]; positivity
  obtain ⟨C₅, hC₅⟩ : ∃ C₅, C₅ = 4 * C ^ 6 / (b₀ * α ^ 5) := ⟨_, rfl⟩
  have C50 : 0 ≤ C₅ := by rw [hC₅]; positivity
  obtain ⟨C₆, hC₆⟩ : ∃ C₆, C₆ = κ₂ ^ 2 * C ^ 2 / (2 * l * c₁) := ⟨_, rfl⟩
  have C60 : 0 ≤ C₆ := by rw [hC₆]; positivity
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = 1 + (C ^ 2 / l + C) * κ₃ ^ 2 := ⟨_, rfl⟩
  have M00 : 0 ≤ (C ^ 2 / l + C) * κ₃ ^ 2 := by positivity
  have M01 : 1 ≤ M₀ := by rw [hM₀]; linarith
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 2 * (q + 1) * (C₅ + C₆) + ca := ⟨_, rfl⟩
  have F0 : 0 ≤ F := by rw [hF]; positivity
  obtain ⟨C₈, C80, mx⟩ := BigLongPow.mix q (δ := c₁ / (F + 1)) (by positivity)
  refine ⟨(F + 1) * C₈ * M₀ ^ (q + 1) * 4 ^ (4 * (q + 1)), by positivity, ?_⟩
  intro B _ p H s n K m q₀ h c σ e D L ρ ρ1 small z hz
  have e0 := D.e0
  have e1 := D.e1
  have h0 := D.h0
  obtain ⟨g0, g1⟩ := gs_le D
  obtain ⟨X, A, R, st, mX, nX, nA, nR⟩ := split D z
  have pl := pull D L ρ1 small hz
  obtain ⟨d, hd⟩ : ∃ d, d = gs h c e • Yi p K c (mid h z) (h • s (mid h z)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = P1 p K m h c e z := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = h • H P := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = En H h P := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; exact En_nonneg L P
  have gx : ‖g‖ ^ 2 ≤ C ^ 2 / l * x := by rw [hg, hx]; exact kick_top D L P
  have nd : ‖d‖ ≤ κ * e := by
    have k : ‖h • s (mid h z)‖ ≤ C := by rw [norm_smul, norm_eq_abs, abs_of_pos h0]; exact D.bds _
    rw [hd, norm_smul, norm_eq_abs, abs_of_pos g0]
    calc _ ≤ (C * e) * (C / α) := mul_le_mul g1 ((Yi_le D _ _).trans (div_le_div_of_nonneg_right k α0.le)) (norm_nonneg _) (g0.le.trans g1)
      _ = κ * e / 2 := by rw [hκ]; ring
      _ ≤ _ := by have : 0 ≤ κ * e := by positivity
                  linarith
  rw [← hκ] at nX nA
  rw [← hκ₂] at nR
  rw [← hd, ← hP] at st
  rw [← hd, ← hP, ← hg, ← hx, ← hC₅] at pl
  rw [← hP, ← hx, ← hc₁]
  refine ⟨fun b => 2 * (q + 1) * x ^ q * ⟪g, X b⟫, (2 * (q + 1) * x ^ q) • ContinuousLinearMap.adjoint A g, ?_, fun b ζ => ?_⟩
  · have : ∀ b, p b * (2 * (q + 1) * x ^ q * ⟪g, X b⟫) = 2 * (q + 1) * x ^ q * ⟪g, p b • X b⟫ := fun b => by rw [real_inner_smul_right]; ring
    simp only [this]
    rw [← mul_sum, ← inner_sum, mX, inner_zero_right, mul_zero]
  obtain ⟨v, hv⟩ : ∃ v, v = ‖z.2‖ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ‖ζ‖ := ⟨_, rfl⟩
  have v0 : 0 ≤ v := hv ▸ norm_nonneg _
  have r0 : 0 ≤ r := hr ▸ norm_nonneg _
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + v + r := ⟨_, rfl⟩
  have t1 : 1 ≤ t := by rw [ht]; linarith
  have t0 : 0 ≤ t := by linarith
  have t2 : t ≤ t ^ 2 := by nlinarith
  have t4 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ t1 (by norm_num)
  have e2 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le e1
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = d + X b + A ζ + R b ζ := ⟨_, rfl⟩
  have nR' : ‖R b ζ‖ ≤ κ₂ * e ^ 3 * t ^ 2 := by rw [ht, hv, hr]; exact nR b ζ
  have nΔ : ‖Δ‖ ≤ κ₃ * e * t ^ 2 := by
    have k1 := nX b
    have k2 := nA ζ
    rw [← hv] at k1
    rw [← hr] at k2
    have k3 : κ₂ * e ^ 3 * t ^ 2 ≤ κ₂ * e * t ^ 2 := by
      have : e ^ 3 ≤ e := by calc e ^ 3 = e ^ 2 * e := by ring
                               _ ≤ 1 * e := by gcongr
                               _ = e := one_mul e
      gcongr
    have k4 : κ * e + κ * e * (1 + v) + κ * e * r = κ * e * (1 + t) := by rw [ht]; ring
    have k5 : κ * e * (1 + t) ≤ κ * e * (3 * t ^ 2) := by gcongr; linarith
    rw [hΔ]
    calc _ ≤ ‖d‖ + ‖X b‖ + ‖A ζ‖ + ‖R b ζ‖ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ κ * e * (3 * t ^ 2) + κ₂ * e * t ^ 2 := by linarith
      _ = _ := by rw [hκ₃]; ring
  have nΔ2 : ‖Δ‖ ^ 2 ≤ κ₃ ^ 2 * (e ^ 2 * t ^ 4) := (pow_le_pow_left₀ (norm_nonneg _) nΔ 2).trans (le_of_eq (by ring))
  obtain ⟨y, hy⟩ : ∃ y, y = (C ^ 2 / l + C) * κ₃ ^ 2 * t ^ 4 := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = ⟪g, Δ⟫ := ⟨_, rfl⟩
  -- the energy after the step
  have sq : S ^ 2 ≤ x * (e ^ 2 * y) := by
    have k1 : S ^ 2 ≤ ‖g‖ ^ 2 * ‖Δ‖ ^ 2 := by
      rw [hS, ← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm g Δ) 2
    calc S ^ 2 ≤ (C ^ 2 / l * x) * (κ₃ ^ 2 * (e ^ 2 * t ^ 4)) := k1.trans (by gcongr)
      _ = x * (e ^ 2 * (C ^ 2 / l * κ₃ ^ 2 * t ^ 4)) := by ring
      _ ≤ x * (e ^ 2 * y) := by rw [hy]; gcongr; linarith
  have en : En H h (P1 p K m h c e (F1 s n K h c σ z (b, ζ))) ≤ x + 2 * S + e ^ 2 * y := by
    have k : En H h Δ ≤ e ^ 2 * y := by
      calc _ ≤ C * ‖Δ‖ ^ 2 := En_top D Δ
        _ ≤ C * (κ₃ ^ 2 * (e ^ 2 * t ^ 4)) := by gcongr
        _ = e ^ 2 * (C * κ₃ ^ 2 * t ^ 4) := by ring
        _ ≤ _ := by
          have : 0 ≤ C ^ 2 / l := by positivity
          rw [hy]; gcongr; linarith
    rw [st, ← hΔ, En_add L, ← hg, ← hx, ← hS]; linarith
  have pw := (pow_le_pow_left₀ (En_nonneg L _) en (q + 1)).trans (stp x S (e ^ 2 * y) x0 (by positivity) sq)
  -- the term linear in the move
  have sR : ⟪g, R b ζ⟫ ≤ c₁ / 2 * e ^ 2 * x + C₆ * e ^ 2 * t ^ 4 := by
    have k1 : ⟪g, R b ζ⟫ ≤ e ^ 2 * (‖g‖ * (κ₂ * e * t ^ 2)) := by
      calc _ ≤ ‖g‖ * ‖R b ζ‖ := real_inner_le_norm _ _
        _ ≤ ‖g‖ * (κ₂ * e ^ 3 * t ^ 2) := by gcongr
        _ = _ := by ring
    have k2 : ‖g‖ * (κ₂ * e * t ^ 2) ≤ l * c₁ / (2 * C ^ 2) * ‖g‖ ^ 2 + C₆ * (e ^ 2 * t ^ 4) := by
      have k : l * c₁ / (2 * C ^ 2) * ‖g‖ ^ 2 + C₆ * (e ^ 2 * t ^ 4) - ‖g‖ * (κ₂ * e * t ^ 2) =
          (l * c₁ * ‖g‖ - C ^ 2 * (κ₂ * e * t ^ 2)) ^ 2 / (2 * l * c₁ * C ^ 2) := by rw [hC₆]; field_simp; ring
      have : 0 ≤ (l * c₁ * ‖g‖ - C ^ 2 * (κ₂ * e * t ^ 2)) ^ 2 / (2 * l * c₁ * C ^ 2) := by positivity
      linarith
    have k3 : l * c₁ / (2 * C ^ 2) * ‖g‖ ^ 2 ≤ c₁ / 2 * x := by
      calc _ ≤ l * c₁ / (2 * C ^ 2) * (C ^ 2 / l * x) := by gcongr
        _ = _ := by field_simp
    have k4 : C₆ * (e ^ 2 * t ^ 4) ≤ C₆ * (1 * t ^ 4) := by gcongr
    calc _ ≤ e ^ 2 * (c₁ / 2 * x + C₆ * (1 * t ^ 4)) := k1.trans (by gcongr; linarith)
      _ = _ := by ring
  have sd : ⟪g, d⟫ ≤ -(2 * c₁) * e ^ 2 * x + C₅ * e ^ 2 * t ^ 4 := by
    have k1 : C₅ * e ^ 4 * ‖z.2‖ ^ 2 ≤ C₅ * e ^ 2 * t ^ 4 := by
      have j1 : e ^ 4 ≤ e ^ 2 := pow_le_pow_of_le_one e0.le e1 (by norm_num)
      have j2 : ‖z.2‖ ^ 2 ≤ t ^ 4 := (pow_le_pow_left₀ (norm_nonneg _) (by rw [← hv, ht]; linarith) 2).trans t4
      gcongr
    have k2 : -(b₀ * α * l / 4) * e ^ 2 * x = -(2 * c₁) * e ^ 2 * x := by rw [hc₁]; ring
    rw [k2] at pl
    linarith
  have sS : S = (⟪g, d⟫ + ⟪g, R b ζ⟫) + (⟪g, X b⟫ + ⟪g, A ζ⟫) := by rw [hS, hΔ, inner_add_right, inner_add_right, inner_add_right]; ring
  -- the powers
  obtain ⟨Y, hY⟩ : ∃ Y, Y = M₀ * t ^ 4 := ⟨_, rfl⟩
  have t40 : 0 ≤ t ^ 4 := by positivity
  have Y1 : t ^ 4 ≤ Y := by rw [hY]; exact le_mul_of_one_le_left t40 M01
  have Y2 : y ≤ Y := by rw [hY, hy, hM₀]; linarith
  have Y0 : 0 ≤ Y := t40.trans Y1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Y * (x + Y) ^ q := ⟨_, rfl⟩
  have z1 : x ^ q * t ^ 4 ≤ Z := by
    have : x ^ q ≤ (x + Y) ^ q := pow_le_pow_left₀ x0 (by linarith) q
    calc _ ≤ (x + Y) ^ q * Y := by gcongr
      _ = _ := by rw [hZ]; ring
  have z2 : y * (x + e ^ 2 * y) ^ q ≤ Z := by
    have k : e ^ 2 * y ≤ Y := (mul_le_of_le_one_left y0 e2).trans Y2
    rw [hZ]; gcongr
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have z3 : F * Z ≤ c₁ * x ^ (q + 1) + (F + 1) * C₈ * Y ^ (q + 1) := by
    have k := mul_le_mul_of_nonneg_left (mx x Y x0 Y0) (show 0 ≤ F + 1 by positivity)
    rw [← hZ] at k
    calc F * Z ≤ (F + 1) * Z := by gcongr; linarith
      _ ≤ _ := k
      _ = _ := by field_simp
  have z4 : Y ^ (q + 1) ≤ M₀ ^ (q + 1) * (4 ^ (4 * (q + 1)) * (1 + v ^ (4 * (q + 1)) + r ^ (4 * (q + 1)))) := by
    rw [hY, mul_pow, ← pow_mul]
    have := three (4 * (q + 1)) v0 r0
    rw [← ht] at this
    gcongr
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have xq : 0 ≤ x ^ q := by positivity
  have xq1 : 0 ≤ e ^ 2 * (c₁ * x ^ (q + 1)) := by positivity
  have i1 : 2 * (q + 1) * x ^ q * (⟪g, d⟫ + ⟪g, R b ζ⟫) ≤ -(3 * (q + 1)) * (e ^ 2 * (c₁ * x ^ (q + 1))) + e ^ 2 * (2 * (q + 1) * (C₅ + C₆) * Z) := by
    calc _ ≤ 2 * (q + 1) * x ^ q * (-(3 / 2 * c₁) * e ^ 2 * x + (C₅ + C₆) * e ^ 2 * t ^ 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = -(3 * (q + 1)) * (e ^ 2 * (c₁ * x ^ (q + 1))) + e ^ 2 * (2 * (q + 1) * (C₅ + C₆) * (x ^ q * t ^ 4)) := by ring
      _ ≤ _ := by gcongr
  have i2 : ca * (e ^ 2 * y * (x + e ^ 2 * y) ^ q) ≤ e ^ 2 * (ca * Z) := by
    calc _ = e ^ 2 * (ca * (y * (x + e ^ 2 * y) ^ q)) := by ring
      _ ≤ _ := by gcongr
  have i3 : e ^ 2 * (F * Z) ≤ e ^ 2 * (c₁ * x ^ (q + 1) + (F + 1) * C₈ * (M₀ ^ (q + 1) * (4 ^ (4 * (q + 1)) * (1 + v ^ (4 * (q + 1)) + r ^ (4 * (q + 1)))))) := by
    refine mul_le_mul_of_nonneg_left (z3.trans ?_) (sq_nonneg e)
    gcongr
  have i4 : 2 * (q + 1) * x ^ q * S = 2 * (q + 1) * x ^ q * (⟪g, d⟫ + ⟪g, R b ζ⟫) + 2 * (q + 1) * x ^ q * ⟪g, X b⟫ + 2 * (q + 1) * x ^ q * ⟪g, A ζ⟫ := by
    rw [sS]; ring
  have i5 : e ^ 2 * (F * Z) = e ^ 2 * (2 * (q + 1) * (C₅ + C₆) * Z) + e ^ 2 * (ca * Z) := by rw [hF]; ring
  have i6 : 0 ≤ (3 * q + 1) * (e ^ 2 * (c₁ * x ^ (q + 1))) := by positivity
  rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, ← hv, ← hr]
  refine pw.trans ?_
  rw [i4]
  calc _ ≤ x ^ (q + 1) + (-(3 * (q + 1)) * (e ^ 2 * (c₁ * x ^ (q + 1))) + e ^ 2 * (F * Z)) + 2 * (q + 1) * x ^ q * ⟪g, X b⟫ + 2 * (q + 1) * x ^ q * ⟪g, A ζ⟫ := by
        rw [i5]; linarith
    _ ≤ _ := by linarith

end RTS.BigLongPoint
