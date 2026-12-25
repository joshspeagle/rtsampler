import RTS.Langevin.GeneralTargets.PartialRefreshInequality
/-!
# The sizes of the random parts of one step (paper: `thm:long-langevin`)

The kick and the partial refresh of the ray tracer, compared with the reference chain, have two parts with mean zero, `GelVel.fluc` and
`GelPrMean.flp`, and two remainders. Here all of them are bounded for fixed normal vectors by powers of one number `B ≥ 1`, which bounds the constants,
the score, `|ζ|²/D`, `D (1 - |ζ|²/D)²` and the squares of the needed components of the normal vectors.
-/
open Real
open scoped RealInnerProductSpace

namespace RTS.LngFluc
open Sampler AnisoKick GelKick GelNoise GelVel GelPrKick GelPrMean GelPrVel GelPrOne GelPrStep NoisyStep

section num
variable {D γ h Λ c₁ c₂ : ℝ}

/-- The factors of the first normal vector in the kick and in the reference chain. -/
theorem bet_gap (hD : 2 ≤ D) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (L1 : 1 ≤ Λ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hc : 0 ≤ c₁) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) :
    (bet D (c₁ ^ 2 * γ) h - c₁ * alp D γ h) ^ 2 * D ≤ 32 * (Λ ^ 3 * (h * (h ^ 2 + 1 / D))) := by
  have D0 : 0 < D := by linarith
  have L0 : 0 ≤ Λ := by linarith
  obtain ⟨-, c2, n0, nL⟩ := parts g0 gL hs
  have a := bet_hat hD g0 gL h0 hc hs
  have b := (alp_sq (γ := γ) (h := h) D0 g0 h0).2
  have c1 : c₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg c₂]
  obtain ⟨x, hx⟩ : ∃ x, x = bet D (c₁ ^ 2 * γ) h - (1 + c₂ ^ 2 * γ * h) * (c₁ * alp D γ h) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = c₂ ^ 2 * γ * h * (c₁ * alp D γ h) := ⟨_, rfl⟩
  have e : bet D (c₁ ^ 2 * γ) h - c₁ * alp D γ h = x + y := by rw [hx, hy]; ring
  have y2 : y ^ 2 * D ≤ 2 * (Λ ^ 3 * h ^ 3) := by
    calc y ^ 2 * D = (c₂ ^ 2 * γ * h) ^ 2 * (c₁ ^ 2 * (alp D γ h ^ 2 * D)) := by rw [hy]; ring
      _ ≤ (Λ * h) ^ 2 * (1 * (2 * (Λ * h))) := mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) 2)
          (mul_le_mul c1 (b.trans (by gcongr)) (by have := D0.le; positivity) zero_le_one) (by have := D0.le; positivity) (by positivity)
      _ = _ := by ring
  have i : 1 / D ^ 2 ≤ 1 / D := one_div_le_one_div_of_le D0 (by nlinarith)
  have k1 : Λ * h / D ^ 2 ≤ Λ ^ 3 * (h * (1 / D)) := by
    calc Λ * h / D ^ 2 = Λ * (h * (1 / D ^ 2)) := by ring
      _ ≤ Λ ^ 3 * (h * (1 / D)) := by gcongr; exact le_self_pow₀ L1 (by norm_num)
  have k2 : 0 ≤ Λ ^ 3 * h ^ 3 := by positivity
  rw [← hx] at a
  rw [e]
  calc (x + y) ^ 2 * D ≤ (2 * x ^ 2 + 2 * y ^ 2) * D := by gcongr; nlinarith [sq_nonneg (x - y)]
    _ = 2 * (x ^ 2 * D) + 2 * (y ^ 2 * D) := by ring
    _ ≤ 32 * (Λ ^ 3 * (h * (1 / D))) + 32 * (Λ ^ 3 * h ^ 3) := by linarith
    _ = _ := by ring

/-- The friction of the refresh. -/
theorem fric (hD : 2 ≤ D) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (h0 : 0 ≤ h) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) {g : ℝ}
    (hg : g = (c₂ * (√(2 * γ * h) / √D)) ^ 2 * ((D - 1) / 2)) : g = c₂ ^ 2 * γ * h * (1 - 1 / D) ∧ 0 ≤ g ∧ g ≤ Λ * h := by
  have D0 : 0 < D := by linarith
  obtain ⟨-, c2, n0, nL⟩ := parts g0 gL hs
  have e : g = c₂ ^ 2 * γ * h * (1 - 1 / D) := by
    have a := (nu_sq hD g0 gL h0 hs).1
    rw [hg, show ∀ x : ℝ, x * ((D - 1) / 2) = x * D * ((1 - 1 / D) / 2) from fun x => by field_simp, a]; ring
  have i0 : 0 ≤ 1 / D := by positivity
  have i1 : 1 / D ≤ 1 := by rw [div_le_one D0]; linarith
  refine ⟨e, by rw [e]; exact mul_nonneg (by positivity) (by linarith), ?_⟩
  rw [e]
  calc _ ≤ c₂ ^ 2 * γ * h * 1 := by gcongr; linarith
    _ ≤ _ := by rw [mul_one]; gcongr

end num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ h B Λ c₁ c₂ : ℝ} {S ζ ξ x : E} {u u₁ : Dir E}
local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- **What `B` has to bound** for a normal vector `ζ`: its length, the deviation of its length, and its components along `u` and along `x`. -/
structure Bd (B : ℝ) (u x ζ : E) : Prop where
  z : ‖ζ‖ ^ 2 / dd ≤ B
  y : dd * (1 - ‖ζ‖ ^ 2 / dd) ^ 2 ≤ B
  t : ⟪ζ, u⟫ ^ 2 ≤ B
  x : ⟪ζ, x⟫ ^ 2 ≤ B

theorem hq_le (D1 : 1 ≤ dd) (B1 : 1 ≤ B) {u x ζ : E} (b : Bd B u x ζ) : hq u ζ ≤ 6 * dd * B ^ 2 := by
  have D0 : 0 < dd := by linarith
  have B0 : 0 ≤ B := by linarith
  have e : ‖ζ‖ ^ 2 = dd * (‖ζ‖ ^ 2 / dd) := by field_simp
  obtain ⟨z, hz⟩ : ∃ z, z = ‖ζ‖ ^ 2 / dd := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪ζ, u⟫ ^ 2 := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have hzB : z ≤ B := by rw [hz]; exact b.z
  have htB : t ≤ B := by rw [ht]; exact b.t
  have hy := b.y
  rw [← hz] at e hy
  have BB : B ≤ B ^ 2 := by nlinarith
  have a1 : (t - 1) ^ 2 ≤ B ^ 2 := by apply sq_le_sq' <;> linarith
  have a2 : (dd * z - dd) ^ 2 ≤ dd * B ^ 2 := by
    calc (dd * z - dd) ^ 2 = dd * (dd * (1 - z) ^ 2) := by ring
      _ ≤ dd * B ^ 2 := by gcongr; exact hy.trans BB
  have a3 : t * (dd * z) ≤ dd * B ^ 2 := by
    calc t * (dd * z) = dd * (t * z) := by ring
      _ ≤ dd * (B * B) := by gcongr
      _ = _ := by ring
  have a4 : B ^ 2 ≤ dd * B ^ 2 := le_mul_of_one_le_left (sq_nonneg B) D1
  have a5 : 1 ≤ B ^ 2 := one_le_pow₀ B1
  rw [hq, ← ht, e]
  linarith

/-- **The part of the kick with mean zero**, compared with the reference chain. -/
theorem fluc_b (hD : 2 ≤ dd) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (L1 : 1 ≤ Λ) (LB : Λ ≤ B) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hc : 0 ≤ c₁)
    (hs : c₁ ^ 2 + c₂ ^ 2 = 1) (b : Bd B (u : E) x ζ) (hS : ‖S‖ ^ 2 ≤ 8 * B) :
    ‖fluc ((dd / (dd - 1) * h) • S) (bet dd (c₁ ^ 2 * γ) h) (c₁ * alp dd γ h) (u : E) ζ‖ ^ 2 ≤ 10 ^ 5 * (h * (h ^ 2 + 1 / dd) * B ^ 6) := by
  have D0 : 0 < dd := by linarith
  have B1 : 1 ≤ B := L1.trans LB
  have B0 : 0 ≤ B := by linarith
  have L0 : 0 ≤ Λ := by linarith
  obtain ⟨⟨c1, n0, nL⟩, -⟩ := parts g0 gL hs
  obtain ⟨k1, k2, -⟩ := kap hD
  obtain ⟨H, hH⟩ : ∃ H, H = h * (h ^ 2 + 1 / dd) := ⟨_, rfl⟩
  have i0 : 0 ≤ 1 / dd := by positivity
  have H0 : 0 ≤ H := by rw [hH]; positivity
  have H1 : h * (1 / dd) ≤ H := by rw [hH]; gcongr; linarith [sq_nonneg h]
  have H3 : h ^ 3 ≤ H := by rw [hH, pow_succ, mul_comm]; gcongr; linarith
  have pw : ∀ {j : ℕ}, j ≤ 6 → H * B ^ j ≤ H * B ^ 6 := fun hj => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B1 hj) H0
  obtain ⟨z, hz⟩ : ∃ z, z = ‖ζ‖ ^ 2 / dd := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have hzB : z ≤ B := by rw [hz]; exact b.z
  have d1 : (bet dd (c₁ ^ 2 * γ) h - c₁ * alp dd γ h) ^ 2 * dd ≤ 32 * (B ^ 3 * H) :=
    (bet_gap hD g0 gL L1 h0 h1 hc hs).trans (by rw [← hH]; gcongr)
  have d2 : bet dd (c₁ ^ 2 * γ) h ^ 2 * dd ≤ 8 * (B * h) := (bet_le hD n0 nL h0).trans (by rw [mul_assoc]; gcongr)
  have d3 : bet dd (c₁ ^ 2 * γ) h ^ 2 ≤ 8 * (B * H) := by
    calc bet dd (c₁ ^ 2 * γ) h ^ 2 = bet dd (c₁ ^ 2 * γ) h ^ 2 * dd * (1 / dd) := by field_simp
      _ ≤ 8 * (B * h) * (1 / dd) := by gcongr
      _ = 8 * (B * (h * (1 / dd))) := by ring
      _ ≤ _ := by gcongr
  have d4 : ‖(dd / (dd - 1) * h) • S‖ ^ 2 ≤ 32 * (h ^ 2 * B) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc (dd / (dd - 1) * h) ^ 2 * ‖S‖ ^ 2 ≤ (2 * h) ^ 2 * (8 * B) := by gcongr
      _ = _ := by ring
  have hqB := hq_le (by linarith) B1 b
  have hq0 : 0 ≤ hq (u : E) ζ := hq_nonneg u ζ
  have F := fluc_le (β := bet dd (c₁ ^ 2 * γ) h) (α := c₁ * alp dd γ h) D0 ((dd / (dd - 1) * h) • S) u ζ
  rw [← hz] at F
  have t1 : 2 * ((bet dd (c₁ ^ 2 * γ) h - c₁ * alp dd γ h) ^ 2 * dd) * z ≤ 64 * (H * B ^ 6) := by
    calc _ ≤ 2 * (32 * (B ^ 3 * H)) * B := by gcongr
      _ = 64 * (H * B ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by norm_num)) (by norm_num)
  have t2 : 2 * bet dd (c₁ ^ 2 * γ) h ^ 2 * ⟪ζ, (u : E)⟫ ^ 2 ≤ 16 * (H * B ^ 6) := by
    calc _ ≤ 2 * (8 * (B * H)) * B := by gcongr; exact b.t
      _ = 16 * (H * B ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by norm_num)) (by norm_num)
  have t3 : 16 * ‖(dd / (dd - 1) * h) • S‖ ^ 2 * (bet dd (c₁ ^ 2 * γ) h ^ 2 * dd) * z ≤ 4096 * (H * B ^ 6) := by
    calc _ ≤ 16 * (32 * (h ^ 2 * B)) * (8 * (B * h)) * B := by gcongr
      _ = 4096 * (h ^ 3 * B ^ 3) := by ring
      _ ≤ 4096 * (H * B ^ 3) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by norm_num)) (by norm_num)
  have t4 : 4 * (bet dd (c₁ ^ 2 * γ) h ^ 2 * dd) ^ 3 * z ^ 3 ≤ 2048 * (H * B ^ 6) := by
    calc _ ≤ 4 * (8 * (B * h)) ^ 3 * B ^ 3 := by gcongr
      _ = 2048 * (h ^ 3 * B ^ 6) := by ring
      _ ≤ _ := by gcongr
  have t5 : bet dd (c₁ ^ 2 * γ) h ^ 4 * hq (u : E) ζ ≤ 384 * (H * B ^ 6) := by
    calc _ ≤ bet dd (c₁ ^ 2 * γ) h ^ 4 * (6 * dd * B ^ 2) := by gcongr
      _ = 6 * (bet dd (c₁ ^ 2 * γ) h ^ 2 * dd) * (bet dd (c₁ ^ 2 * γ) h ^ 2) * B ^ 2 := by ring
      _ ≤ 6 * (8 * (B * h)) * (8 * (B * H)) * B ^ 2 := by gcongr
      _ = 384 * (h * (H * B ^ 4)) := by ring
      _ ≤ 384 * (1 * (H * B ^ 6)) := mul_le_mul_of_nonneg_left (mul_le_mul h1 (pw (by norm_num)) (by positivity) zero_le_one) (by norm_num)
      _ = _ := by ring
  rw [← hH]
  have : 0 ≤ H * B ^ 6 := by positivity
  linarith

/-- **The part of the refresh with mean zero**, compared with the reference chain. -/
theorem flp_b (hD : 2 ≤ dd) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (L1 : 1 ≤ Λ) (LB : Λ ≤ B) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hs : c₁ ^ 2 + c₂ ^ 2 = 1) (b : Bd B (u₁ : E) x ξ) :
    ‖flp (c₂ * (√(2 * γ * h) / √dd)) (c₂ * alp dd γ h) (u₁ : E) ξ‖ ^ 2 ≤ 10 ^ 4 * (h * (h ^ 2 + 1 / dd) * B ^ 6) := by
  have D0 : 0 < dd := by linarith
  have B1 : 1 ≤ B := L1.trans LB
  have B0 : 0 ≤ B := by linarith
  have L0 : 0 ≤ Λ := by linarith
  obtain ⟨H, hH⟩ : ∃ H, H = h * (h ^ 2 + 1 / dd) := ⟨_, rfl⟩
  have i0 : 0 ≤ 1 / dd := by positivity
  have H0 : 0 ≤ H := by rw [hH]; positivity
  have H1 : h * (1 / dd) ≤ H := by rw [hH]; gcongr; linarith [sq_nonneg h]
  have H3 : h ^ 3 ≤ H := by rw [hH, pow_succ, mul_comm]; gcongr; linarith
  have pw : ∀ {j : ℕ}, j ≤ 6 → H * B ^ j ≤ H * B ^ 6 := fun hj => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B1 hj) H0
  obtain ⟨z, hz⟩ : ∃ z, z = ‖ξ‖ ^ 2 / dd := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have hzB : z ≤ B := by rw [hz]; exact b.z
  have hzD : ‖ξ‖ ^ 2 = dd * z := by rw [hz]; field_simp
  obtain ⟨ν, hν⟩ : ∃ ν, ν = c₂ * (√(2 * γ * h) / √dd) := ⟨_, rfl⟩
  have d1 : (ν - c₂ * alp dd γ h) ^ 2 * dd ≤ 2 * (B ^ 3 * H) := by rw [hν]; exact (nu_alp hD g0 gL h0 hs).trans (by gcongr)
  have d2 : ν ^ 2 * dd ≤ 2 * (B * h) := by rw [hν]; exact (nu_sq hD g0 gL h0 hs).2.trans (by gcongr)
  have d3 : ν ^ 2 ≤ 2 * (B * H) := by
    calc ν ^ 2 = ν ^ 2 * dd * (1 / dd) := by field_simp
      _ ≤ 2 * (B * h) * (1 / dd) := by gcongr
      _ = 2 * (B * (h * (1 / dd))) := by ring
      _ ≤ _ := by gcongr
  have hqB := hq_le (by linarith) B1 b
  have hq0 : 0 ≤ hq (u₁ : E) ξ := hq_nonneg u₁ ξ
  have F := flp_le (ν := ν) (α := c₂ * alp dd γ h) D0 u₁ ξ
  rw [← hz] at F
  have t1 : 2 * ((ν - c₂ * alp dd γ h) ^ 2 * dd) * z ≤ 4 * (H * B ^ 6) := by
    calc _ ≤ 2 * (2 * (B ^ 3 * H)) * B := by gcongr
      _ = 4 * (H * B ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by norm_num)) (by norm_num)
  have t2 : 2 * ν ^ 2 * ⟪ξ, (u₁ : E)⟫ ^ 2 ≤ 4 * (H * B ^ 6) := by
    calc _ ≤ 2 * (2 * (B * H)) * B := by gcongr; exact b.t
      _ = 4 * (H * B ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by norm_num)) (by norm_num)
  have t3 : ν ^ 4 * hq (u₁ : E) ξ ≤ 24 * (H * B ^ 6) := by
    calc _ ≤ ν ^ 4 * (6 * dd * B ^ 2) := by gcongr
      _ = 6 * (ν ^ 2 * dd) * (ν ^ 2) * B ^ 2 := by ring
      _ ≤ 6 * (2 * (B * h)) * (2 * (B * H)) * B ^ 2 := by gcongr
      _ = 24 * (h * (H * B ^ 4)) := by ring
      _ ≤ 24 * (1 * (H * B ^ 6)) := mul_le_mul_of_nonneg_left (mul_le_mul h1 (pw (by norm_num)) (by positivity) zero_le_one) (by norm_num)
      _ = _ := by ring
  have t4 : ν ^ 4 / 4 * (⟪ξ, (u₁ : E)⟫ ^ 2 * ‖ξ‖ ^ 2) ≤ 1 * (H * B ^ 6) := by
    calc _ = (ν ^ 2 * dd) * ν ^ 2 / 4 * (⟪ξ, (u₁ : E)⟫ ^ 2 * z) := by rw [hzD]; ring
      _ ≤ (2 * (B * h)) * (2 * (B * H)) / 4 * (B * B) := by gcongr; exact b.t
      _ = h * (H * B ^ 4) := by ring
      _ ≤ 1 * (H * B ^ 6) := mul_le_mul h1 (pw (by norm_num)) (by positivity) zero_le_one
  have t5 : 36 * (ν ^ 2 * dd) ^ 3 * z ^ 3 ≤ 288 * (H * B ^ 6) := by
    calc _ ≤ 36 * (2 * (B * h)) ^ 3 * B ^ 3 := by gcongr
      _ = 288 * (h ^ 3 * B ^ 6) := by ring
      _ ≤ _ := by gcongr
  rw [← hH, ← hν]
  have : 0 ≤ H * B ^ 6 := by positivity
  linarith

/-- **The remainder of the kick.** -/
theorem rem_kick (hD : 2 ≤ dd) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (L1 : 1 ≤ Λ) (LB : Λ ≤ B) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hs : c₁ ^ 2 + c₂ ^ 2 = 1) (hz : ‖ζ‖ ^ 2 / dd ≤ B) (hS : ‖S‖ ^ 2 ≤ 8 * B) :
    ‖(KK ((dd / (dd - 1) * h) • S + bet dd (c₁ ^ 2 * γ) h • ζ) u : E) - (u + proj (u : E) ((dd / (dd - 1) * h) • S) +
      proj (u : E) (bet dd (c₁ ^ 2 * γ) h • ζ) + qua (u : E) (bet dd (c₁ ^ 2 * γ) h • ζ) +
      crs (u : E) ((dd / (dd - 1) * h) • S) (bet dd (c₁ ^ 2 * γ) h • ζ) + cub (u : E) (bet dd (c₁ ^ 2 * γ) h • ζ))‖ ≤ 10 ^ 6 * (h ^ 2 * B ^ 4) := by
  have D0 : 0 < dd := by linarith
  have B1 : 1 ≤ B := L1.trans LB
  have L0 : 0 ≤ Λ := by linarith
  obtain ⟨⟨c1, n0, nL⟩, -⟩ := parts g0 gL hs
  obtain ⟨k1, k2, -⟩ := kap hD
  refine (split _ _ u).trans ((rest_num (Λ := Λ) (h := h) (A := ‖S‖) (z := ‖ζ‖ ^ 2 / dd) L1 h0 h1 (norm_nonneg _) (by positivity)
    (norm_nonneg _) (norm_nonneg _) ?_ ?_).trans ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; gcongr
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc _ = bet dd (c₁ ^ 2 * γ) h ^ 2 * dd * (‖ζ‖ ^ 2 / dd) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (bet_le hD n0 nL h0) (by positivity)
  · have : 1 + ‖S‖ ^ 2 + ‖ζ‖ ^ 2 / dd ≤ 10 * B := by linarith
    calc _ ≤ 6404 * B ^ 2 * h ^ 2 * (10 * B) ^ 2 := by gcongr
      _ = 640400 * (h ^ 2 * B ^ 4) := by ring
      _ ≤ _ := by gcongr; norm_num

/-- **The remainder of the refresh.** -/
theorem rem_ref (hD : 2 ≤ dd) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (L1 : 1 ≤ Λ) (LB : Λ ≤ B) (h0 : 0 ≤ h)
    (hs : c₁ ^ 2 + c₂ ^ 2 = 1) {ν : ℝ} (hν : ν = c₂ * (√(2 * γ * h) / √dd)) (hz : ‖ξ‖ ^ 2 / dd ≤ B) :
    ‖(nrm u₁ ((u₁ : E) + ν • ξ) : E) - ((u₁ : E) + proj (u₁ : E) (ν • ξ) + qpr (u₁ : E) (ν • ξ) + cpr (u₁ : E) (ν • ξ))‖ ≤
      10 ^ 4 * (h ^ 2 * B ^ 4) := by
  have D0 : 0 < dd := by linarith
  have L0 : 0 ≤ Λ := by linarith
  have B0 : 0 ≤ B := by linarith
  have d2 : ν ^ 2 * dd ≤ 2 * (B * h) := by rw [hν]; exact (nu_sq hD g0 gL h0 hs).2.trans (by gcongr)
  have n2 : ‖ν • ξ‖ ^ 2 ≤ 2 * (B * h) * B := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc _ = ν ^ 2 * dd * (‖ξ‖ ^ 2 / dd) := by field_simp
      _ ≤ _ := by gcongr
  refine (pr_four u₁ (ν • ξ)).trans ?_
  calc 800 * ‖ν • ξ‖ ^ 4 = 800 * (‖ν • ξ‖ ^ 2) ^ 2 := by ring
    _ ≤ 800 * (2 * (B * h) * B) ^ 2 := by gcongr
    _ = 3200 * (h ^ 2 * B ^ 4) := by ring
    _ ≤ _ := by gcongr; norm_num

end RTS.LngFluc
