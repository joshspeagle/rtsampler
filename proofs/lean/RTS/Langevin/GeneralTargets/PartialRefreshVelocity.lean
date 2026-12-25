import RTS.Langevin.GeneralTargets.PartialRefreshOne
/-!
# The kick against a reference step with a larger friction (paper: `thm:langevin-general`)

The ray tracer has the friction `c₁² γ` from its noise and the friction `c₂² γ` from the partial refresh, with `c₁² + c₂² = 1`. `vel_mean` is the
comparison `GelOne.vel_mean` of the kick with a general factor `α` of the normal vector on the other side. `bet_hat` and `nu_alp` bound the
differences of the factors that occur, with the factor `alp D γ h` of the reference chain with the full friction `γ`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelPrVel
open Sampler AnisoKick GelKick GelNoise GelVel GelStep GelOne
open ConstFrictionMoments (HI)

section num
variable {D γ h Λ c₁ c₂ : ℝ}

/-- The two factors of the noise for a time `t = 2 γ h`: `0 ≤ √t - √(1 - e^{-t}) ≤ t^{3/2}/2`. -/
theorem root_gap {t : ℝ} (t0 : 0 ≤ t) : 0 ≤ √t - √(1 - exp (-t)) ∧ √t - √(1 - exp (-t)) ≤ t * √t / 2 := by
  have a : √(1 - exp (-t)) ≤ √t := sqrt_le_sqrt (by linarith [add_one_le_exp (-t)])
  refine ⟨by linarith, ?_⟩
  refine (abs_le_of_sq_le_sq' ((root_diff t0).trans (le_of_eq ?_)) (by positivity)).2
  rw [div_pow, mul_pow, sq_sqrt t0]; ring

/-- The factor of the first noise vector: kick against reference chain. -/
theorem bet_hat (hD : 2 ≤ D) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (h0 : 0 ≤ h) (hc : 0 ≤ c₁) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) :
    (bet D (c₁ ^ 2 * γ) h - (1 + c₂ ^ 2 * γ * h) * (c₁ * alp D γ h)) ^ 2 * D ≤ 16 * (Λ * h / D ^ 2) + 4 * (Λ ^ 3 * h ^ 3) := by
  have d0 : 0 < D := by linarith
  obtain ⟨k1, k2, k3⟩ := kap hD
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * γ * h := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have tL : t ≤ 2 * (Λ * h) := by rw [ht]; nlinarith
  obtain ⟨r1, r2⟩ := root_gap t0
  have s2 : √t ^ 2 = t := sq_sqrt t0
  have r0 : 0 ≤ √(1 - exp (-t)) := sqrt_nonneg _
  have c1 : c₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg c₂]
  have c2 : c₂ ^ 2 ≤ 1 := by nlinarith [sq_nonneg c₁]
  have sb : √(2 * (c₁ ^ 2 * γ) * h) = c₁ * √t := by
    rw [ht, show 2 * (c₁ ^ 2 * γ) * h = c₁ ^ 2 * (2 * γ * h) by ring, sqrt_mul (sq_nonneg _), sqrt_sq hc]
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - exp (-t)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = √t := ⟨_, rfl⟩
  rw [← hr, ← hx] at r1 r2
  rw [← hr] at r0
  rw [← hx] at s2
  have x0 : 0 ≤ x := by rw [hx]; exact sqrt_nonneg _
  have e : (bet D (c₁ ^ 2 * γ) h - (1 + c₂ ^ 2 * γ * h) * (c₁ * alp D γ h)) ^ 2 * D =
      ((D / (D - 1) - 1) * (c₁ * x) + c₁ * ((x - r) - c₂ ^ 2 * γ * h * r)) ^ 2 := by
    rw [bet, alp, sb, ← ht, ← hx, ← hr]
    have : D / (D - 1) * (c₁ * x) / √D - (1 + c₂ ^ 2 * γ * h) * (c₁ * (r / √D)) =
        ((D / (D - 1) - 1) * (c₁ * x) + c₁ * ((x - r) - c₂ ^ 2 * γ * h * r)) / √D := by ring
    rw [this, div_pow, sq_sqrt d0.le, div_mul_cancel₀ _ d0.ne']
  have b1 : 0 ≤ c₂ ^ 2 * γ * h * r := by positivity
  have b2 : c₂ ^ 2 * γ * h * r ≤ t * x / 2 := by
    have : c₂ ^ 2 * (γ * h) ≤ 1 * (γ * h) := mul_le_mul_of_nonneg_right c2 (by positivity)
    calc c₂ ^ 2 * γ * h * r = c₂ ^ 2 * (γ * h) * r := by ring
      _ ≤ 1 * (γ * h) * x := mul_le_mul this (by linarith) r0 (by positivity)
      _ = _ := by rw [ht]; ring
  have b3 : ((x - r) - c₂ ^ 2 * γ * h * r) ^ 2 ≤ t ^ 3 / 4 := by
    have : |(x - r) - c₂ ^ 2 * γ * h * r| ≤ t * x / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [div_pow, mul_pow, s2]; ring
  have q : (D / (D - 1) - 1) ^ 2 ≤ (2 / D) ^ 2 := pow_le_pow_left₀ (by linarith) k3 2
  have m1 : ((D / (D - 1) - 1) * (c₁ * x)) ^ 2 ≤ 4 / D ^ 2 * (2 * (Λ * h)) := by
    rw [mul_pow, mul_pow, s2]
    calc _ ≤ (2 / D) ^ 2 * (1 * (2 * (Λ * h))) := by gcongr
      _ = _ := by ring
  have m2 : t ^ 3 ≤ (2 * (Λ * h)) ^ 3 := pow_le_pow_left₀ t0 tL 3
  have m3 : (c₁ * ((x - r) - c₂ ^ 2 * γ * h * r)) ^ 2 ≤ t ^ 3 / 4 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) c1).trans b3
  rw [e]
  have a := add_sq_le (a := (D / (D - 1) - 1) * (c₁ * x)) (b := c₁ * ((x - r) - c₂ ^ 2 * γ * h * r))
  calc _ ≤ 2 * (4 / D ^ 2 * (2 * (Λ * h)) + (2 * (Λ * h)) ^ 3 / 4) := a.trans (by linarith)
    _ = _ := by ring

/-- The factor of the second noise vector: refresh against reference chain. -/
theorem nu_alp (hD : 2 ≤ D) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (h0 : 0 ≤ h) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) :
    (c₂ * (√(2 * γ * h) / √D) - c₂ * alp D γ h) ^ 2 * D ≤ 2 * (Λ ^ 3 * h ^ 3) := by
  have d0 : 0 < D := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * γ * h := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have tL : t ≤ 2 * (Λ * h) := by rw [ht]; nlinarith
  have c2 : c₂ ^ 2 ≤ 1 := by nlinarith [sq_nonneg c₁]
  have e : (c₂ * (√(2 * γ * h) / √D) - c₂ * alp D γ h) ^ 2 * D = c₂ ^ 2 * (√t - √(1 - exp (-t))) ^ 2 := by
    rw [alp, ← ht]
    have : c₂ * (√t / √D) - c₂ * (√(1 - exp (-t)) / √D) = c₂ * (√t - √(1 - exp (-t))) / √D := by ring
    rw [this, div_pow, sq_sqrt d0.le, div_mul_cancel₀ _ d0.ne', mul_pow]
  rw [e]
  calc _ ≤ (√t - √(1 - exp (-t))) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) c2
    _ ≤ t ^ 3 / 4 := root_diff t0
    _ ≤ (2 * (Λ * h)) ^ 3 / 4 := by gcongr
    _ = _ := by ring

theorem nu_sq (hD : 2 ≤ D) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (h0 : 0 ≤ h) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) :
    (c₂ * (√(2 * γ * h) / √D)) ^ 2 * D = 2 * (c₂ ^ 2 * γ * h) ∧ (c₂ * (√(2 * γ * h) / √D)) ^ 2 * D ≤ 2 * (Λ * h) := by
  have d0 : 0 < D := by linarith
  have c2 : c₂ ^ 2 ≤ 1 := by nlinarith [sq_nonneg c₁]
  have e : (c₂ * (√(2 * γ * h) / √D)) ^ 2 * D = 2 * (c₂ ^ 2 * γ * h) := by
    rw [mul_pow, div_pow, sq_sqrt (by positivity), sq_sqrt d0.le]; field_simp
  refine ⟨e, e.trans_le ?_⟩
  have : c₂ ^ 2 * (γ * h) ≤ 1 * (Λ * h) := mul_le_mul c2 (by gcongr) (by positivity) zero_le_one
  linarith

end num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The difference of the velocities after the kick, for a fixed normal vector `ζ` and a general factor `α` of the noise in the comparison. -/
theorem vel_pt {D γ h Λ α : ℝ} (hd : D = dd) (hD : 2 ≤ D) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (L1 : 1 ≤ Λ) (h0 : 0 < h) (h1 : h ≤ 1) (u : Dir E)
    (p S T ζ p' : E)
    (hp : ‖p' - (p + h • T - (γ * h) • p + α • ζ)‖ ≤ Λ * h ^ 2 * (‖p‖ + ‖T‖ + √(‖ζ‖ ^ 2 / D))) :
    ‖(KK ((D / (D - 1) * h) • S + bet D γ h • ζ) u : E) - p'‖ ^ 2 ≤ (1 + h) * ‖(u : E) - p‖ ^ 2 +
      2 * ⟪(u : E) - p, fluc ((D / (D - 1) * h) • S) (bet D γ h) (α) (u : E) ζ⟫ +
      2 * ‖fluc ((D / (D - 1) * h) • S) (bet D γ h) (α) (u : E) ζ‖ ^ 2 +
      15 * h * (‖S - T‖ ^ 2 + (2 / D * (‖S‖ + Λ)) ^ 2 + 4 * ⟪(u : E), S⟫ ^ 2 + Λ ^ 2 * ‖(u : E) - p‖ ^ 2 +
        h ^ 2 * Y2 Λ ‖S‖ (‖p‖ ^ 2) (‖T‖ ^ 2) (‖ζ‖ ^ 2 / D)) := by
  obtain ⟨k1, k2, k3⟩ := kap hD
  have d0 : 0 < D := by linarith
  have z0 : 0 ≤ ‖ζ‖ ^ 2 / D := by positivity
  have L0 : 0 ≤ Λ := by linarith
  have e := bet_half hD g0 h0.le
  rw [GelVel.change e hd u p S T ζ _ p']
  refine (young h0 h1 _ _ _).trans (add_le_add le_rfl ?_)
  have sp := split ((D / (D - 1) * h) • S) (bet D γ h • ζ) u
  have na : ‖(D / (D - 1) * h) • S‖ ≤ 2 * h * ‖S‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) h0.le)]
    gcongr
  have nb : ‖bet D γ h • ζ‖ ^ 2 ≤ 8 * Λ * h * (‖ζ‖ ^ 2 / D) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have := bet_le hD g0 gL h0.le
    calc _ = bet D γ h ^ 2 * D * (‖ζ‖ ^ 2 / D) := by field_simp
      _ ≤ _ := by gcongr
  have rn := rest_num L1 h0.le h1 (norm_nonneg S) z0 (norm_nonneg _) (norm_nonneg _) na nb
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 6404 * Λ ^ 2 * (1 + ‖S‖ ^ 2 + ‖ζ‖ ^ 2 / D) ^ 2 + Λ * (‖p‖ + ‖T‖ + √(‖ζ‖ ^ 2 / D)) := ⟨_, rfl⟩
  have Yb : Y ^ 2 ≤ Y2 Λ ‖S‖ (‖p‖ ^ 2) (‖T‖ ^ 2) (‖ζ‖ ^ 2 / D) := by rw [hY]; exact Y2_le z0
  have R := rest_le hD g0 gL h0.le u p S T _ (Y := Y)
    ((norm_sub_le _ _).trans ((add_le_add (sp.trans rn) hp).trans (le_of_eq (by rw [hY]; ring))))
  have R2 := pow_le_pow_left₀ (norm_nonneg _) R 2
  have s5 := sq_five ‖S - T‖ (2 / D * (‖S‖ + Λ)) (2 * |⟪(u : E), S⟫|) (Λ * ‖(u : E) - p‖) (h * Y)
  refine (mul_le_mul_of_nonneg_left R2 (by positivity)).trans ?_
  have e3 : ∀ X : ℝ, 3 / h * (h * X) ^ 2 = 3 * h * X ^ 2 := fun X => by field_simp
  have e4 : (2 * |⟪(u : E), S⟫|) ^ 2 = 4 * ⟪(u : E), S⟫ ^ 2 := by rw [mul_pow, sq_abs]; norm_num
  rw [e4] at s5
  rw [e3]
  calc _ ≤ 3 * h * (5 * (‖S - T‖ ^ 2 + (2 / D * (‖S‖ + Λ)) ^ 2 + 4 * ⟪(u : E), S⟫ ^ 2 + (Λ * ‖(u : E) - p‖) ^ 2 + (h * Y) ^ 2)) := by gcongr
    _ = 15 * h * (‖S - T‖ ^ 2 + (2 / D * (‖S‖ + Λ)) ^ 2 + 4 * ⟪(u : E), S⟫ ^ 2 + Λ ^ 2 * ‖(u : E) - p‖ ^ 2 + h ^ 2 * Y ^ 2) := by ring
    _ ≤ _ := by gcongr

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `GelOne.vel_mean` for a general factor `α` of the noise in the comparison. -/
theorem vel_mean {γ h Λ α : ℝ} (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (L1 : 1 ≤ Λ) (h0 : 0 < h) (h1 : h ≤ 1)
    (b2 : (bet dd γ h - α) ^ 2 * dd ≤ 16 * (Λ * h / dd ^ 2) + 4 * (Λ ^ 3 * h ^ 3)) (p S T : E) (u : Dir E) (p' : E → E)
    (hp : ∀ ζ, ‖p' ζ - (p + h • T - (γ * h) • p + α • ζ)‖ ≤ Λ * h ^ 2 * (‖p‖ + ‖T‖ + √(‖ζ‖ ^ 2 / dd))) :
    ∃ g : E → ℝ, (∀ ζ, ‖(KK ((dd / (dd - 1) * h) • S + bet dd γ h • ζ) u : E) - p' ζ‖ ^ 2 ≤ g ζ) ∧
      HB g ((1 + 16 * (h * Λ ^ 2)) * ‖(u : E) - p‖ ^ 2 + 15 * (h * ‖S - T‖ ^ 2) + 60 * (h * ⟪(u : E), S⟫ ^ 2) +
        3 * 10 ^ 13 * (Λ ^ 4 * h * ((1 / dd + h ^ 2) * (1 + ‖S‖ ^ 8 + ‖p‖ ^ 2 + ‖T‖ ^ 2)))) := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have d0 : (0 : ℝ) < dd := by linarith
  have L0 : 0 ≤ Λ := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = (dd / (dd - 1) * h) • S := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = bet dd γ h := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (2 / dd * (‖S‖ + Λ)) ^ 2 := ⟨_, rfl⟩
  have b1 := bet_le d2 g0 gL h0.le
  rw [← hβ] at b1 b2
  have B := mb_int hD u (A2 := ‖a‖ ^ 2) (β := β) (sq_nonneg _) (by positivity : 0 ≤ (β - α) ^ 2 * dd) (by positivity : 0 ≤ β ^ 2 * dd)
  have BY : HB (fun ζ : E => Y2 Λ ‖S‖ (‖p‖ ^ 2) (‖T‖ ^ 2) (‖ζ‖ ^ 2 / dd))
      (54 * 6404 ^ 2 * Λ ^ 4 * (1 + ‖S‖ ^ 8 + 768) + 6 * Λ ^ 2 * (‖p‖ ^ 2 + ‖T‖ ^ 2 + 4)) :=
    .add (.mul (.add (.const _) (z_four hD)) (by positivity)) (.mul (.add (.const _) (z_one hD)) (by positivity))
  have G := HB.add (HB.add (HB.add (HB.const ((1 + h) * ‖(u : E) - p‖ ^ 2)) (HB.mul (.of (fluc_mean hD u ((u : E) - p) a β α)) zero_le_two))
    (HB.mul B zero_le_two)) (HB.mul (HB.add (HB.const (‖S - T‖ ^ 2 + w + 4 * ⟪(u : E), S⟫ ^ 2 + Λ ^ 2 * ‖(u : E) - p‖ ^ 2))
      (HB.mul BY (sq_nonneg h))) (by positivity : 0 ≤ 15 * h))
  have na : ‖a‖ ^ 2 ≤ 4 * h ^ 2 * ‖S‖ ^ 2 := by
    obtain ⟨k1, k2, -⟩ := kap d2
    rw [ha, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) h0.le)]
    calc _ ≤ (2 * h * ‖S‖) ^ 2 := by gcongr
      _ = _ := by ring
  have J := num_J d2 L1 h0.le h1 (sq_nonneg ‖a‖) na b2 (sq_nonneg β) b1
  have he : h ^ 2 ≤ 1 / dd + h ^ 2 := by linarith [(by positivity : 0 < 1 / dd)]
  have hw' : w ≤ 8 * Λ ^ 2 * ((1 / dd + h ^ 2) * (1 + ‖S‖ ^ 2)) := by
    have t1 : (1 / dd) ^ 2 ≤ 1 / dd + h ^ 2 := by
      have t0 : 0 < 1 / dd := by positivity
      have t2 : 1 / dd ≤ 1 := by rw [div_le_one d0]; linarith
      nlinarith [sq_nonneg h]
    have t3 : (‖S‖ + Λ) ^ 2 ≤ 2 * Λ ^ 2 * (1 + ‖S‖ ^ 2) := by
      have := one_le_pow₀ (n := 2) L1
      nlinarith [sq_nonneg (‖S‖ - Λ), mul_nonneg (sub_nonneg.mpr this) (sq_nonneg ‖S‖)]
    calc w = 4 * ((1 / dd) ^ 2 * (‖S‖ + Λ) ^ 2) := by rw [hw]; ring
      _ ≤ 4 * ((1 / dd + h ^ 2) * (2 * Λ ^ 2 * (1 + ‖S‖ ^ 2))) := by gcongr
      _ = _ := by ring
  have hG := num_G (s := ‖S - T‖ ^ 2) (q := ⟪(u : E), S⟫ ^ 2) L1 h0.le he (sq_nonneg ‖p‖) (sq_nonneg ‖T‖) (sq_nonneg ‖(u : E) - p‖) J hw'
  refine ⟨_, fun ζ => ?_, G.1, G.2.trans (hG.trans' ?_)⟩
  · have v := vel_pt rfl d2 g0 gL L1 h0 h1 u p S T ζ (p' ζ) (hp ζ)
    rw [← ha, ← hβ, ← hw] at v
    rw [← ha, ← hβ]
    exact v.trans (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (fluc_le d0 a (β := β) (α := α) u ζ) zero_le_two) _) _)
  · refine add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by norm_num)) zero_le_two) _) _
    ring

end RTS.GelPrVel
