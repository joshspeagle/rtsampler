import RTS.Langevin.GeneralTargets.StepInequalities
/-!
# One step of both chains (paper: `thm:langevin-general`)

The state of the ray tracer is `(X, u)` and the state of the reference chain is `(Y, p)`, both divided by `√D` (the unit vector `u` is the
velocity divided by `√D`). `S` and `T` are their scores divided by `√D`. `Φ = |X - Y|² + |u - p|²` is the squared distance. `one_step` bounds
the mean of `Φ` after a step with a common normal vector by

`(1 + C h) Φ + C h ((p·T)² + (1 + |p|²) |T|² 1{|T|² > 4 M} + (1/D + h²) (1 + |S|⁸ + |p|² + |T|²))`.

Every term in the second bracket contains only the reference chain or the bounded path of the ray tracer.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelOne
open Sampler AnisoKick GelKick GelNoise GelVel GelStep
open ConstFrictionMoments (HI)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

theorem rest_le {D γ h Λ Y : ℝ} (hD : 2 ≤ D) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (h0 : 0 ≤ h) (u : Dir E) (p S T r : E) (hY : ‖r‖ ≤ h * (h * Y)) :
    ‖h • (S - T) + (((D / (D - 1) - 1) * h) • S - ((D / (D - 1) - 1) * (γ * h)) • (u : E)) - (D / (D - 1) * h * ⟪(u : E), S⟫) • (u : E) -
        (γ * h) • ((u : E) - p) + r‖ ≤ h * (‖S - T‖ + 2 / D * (‖S‖ + Λ) + 2 * |⟪(u : E), S⟫| + Λ * ‖(u : E) - p‖ + h * Y) := by
  obtain ⟨k1, k2, k3⟩ := kap hD
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = D / (D - 1) := ⟨_, rfl⟩
  rw [← hκ] at k1 k2 k3 ⊢
  have hu := norm_dir u
  have d0 : 0 < D := by linarith
  have c0 : 0 ≤ κ - 1 := by linarith
  have c1 : 0 ≤ κ := by linarith
  have a1 : ‖h • (S - T)‖ = h * ‖S - T‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  have a2 : ‖((κ - 1) * h) • S‖ = (κ - 1) * h * ‖S‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have a3 : ‖((κ - 1) * (γ * h)) • (u : E)‖ = (κ - 1) * (γ * h) := by
    rw [norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one]
  have a4 : ‖(κ * h * ⟪(u : E), S⟫) • (u : E)‖ = κ * h * |⟪(u : E), S⟫| := by
    rw [norm_smul, hu, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ * h), mul_one]
  have a5 : ‖(γ * h) • ((u : E) - p)‖ = γ * h * ‖(u : E) - p‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc _ ≤ ‖h • (S - T)‖ + (‖((κ - 1) * h) • S‖ + ‖((κ - 1) * (γ * h)) • (u : E)‖) + ‖(κ * h * ⟪(u : E), S⟫) • (u : E)‖ +
          ‖(γ * h) • ((u : E) - p)‖ + ‖r‖ :=
        (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left
          ((norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)) _)) _)) _)
    _ ≤ h * ‖S - T‖ + (2 / D * h * ‖S‖ + 2 / D * (Λ * h)) + 2 * h * |⟪(u : E), S⟫| + Λ * h * ‖(u : E) - p‖ + h * (h * Y) := by
        rw [a1, a2, a3, a4, a5]; gcongr
    _ = _ := by ring

/-- **The difference of the velocities after one step**, for a fixed normal vector `ζ`. -/
theorem vel_pt {D γ h Λ : ℝ} (hd : D = dd) (hD : 2 ≤ D) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (L1 : 1 ≤ Λ) (h0 : 0 < h) (h1 : h ≤ 1) (u : Dir E)
    (p S T ζ p' : E)
    (hp : ‖p' - (p + h • T - (γ * h) • p + alp D γ h • ζ)‖ ≤ Λ * h ^ 2 * (‖p‖ + ‖T‖ + √(‖ζ‖ ^ 2 / D))) :
    ‖(KK ((D / (D - 1) * h) • S + bet D γ h • ζ) u : E) - p'‖ ^ 2 ≤ (1 + h) * ‖(u : E) - p‖ ^ 2 +
      2 * ⟪(u : E) - p, fluc ((D / (D - 1) * h) • S) (bet D γ h) (alp D γ h) (u : E) ζ⟫ +
      2 * ‖fluc ((D / (D - 1) * h) • S) (bet D γ h) (alp D γ h) (u : E) ζ‖ ^ 2 +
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

/-- **The difference of the positions after one step.** The new positions are `X + (h/2)(u + u')` and `Y + (h/2)(p + p')` up to `ρ`. -/
theorem pos_pt {h Λ P T z : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (z0 : 0 ≤ z) (X Y Y' u p u' p' : E)
    (hY : ‖Y' - (Y + (h / 2) • (p + p'))‖ ≤ Λ * h ^ 2 * (P + T + √z)) :
    ‖X + (h / 2) • (u + u') - Y'‖ ^ 2 ≤ (1 + h) * ‖X - Y‖ ^ 2 + 3 / 2 * h * (‖u - p‖ ^ 2 + ‖u' - p'‖ ^ 2) +
      18 * Λ ^ 2 * h ^ 3 * (P ^ 2 + T ^ 2 + z) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Y' - (Y + (h / 2) • (p + p')) := ⟨_, rfl⟩
  rw [← hρ] at hY
  have e : X + (h / 2) • (u + u') - Y' = (X - Y) + ((h / 2) • (u - p) + (h / 2) • (u' - p') - ρ) := by rw [hρ]; module
  have ns : ∀ x : E, ‖(h / 2) • x‖ = h / 2 * ‖x‖ := fun x => by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have n1 : ‖(h / 2) • (u - p) + (h / 2) • (u' - p') - ρ‖ ≤ h / 2 * ‖u - p‖ + h / 2 * ‖u' - p'‖ + ‖ρ‖ := by
    refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (le_of_eq ?_)) _)
    rw [ns, ns]
  have n2 := (pow_le_pow_left₀ (norm_nonneg _) n1 2).trans (sq_three _ _ _)
  have r2 : ‖ρ‖ ^ 2 ≤ Λ ^ 2 * h ^ 4 * (3 * (P ^ 2 + T ^ 2 + z)) := by
    have s := sq_three P T (√z)
    rw [sq_sqrt z0] at s
    calc _ ≤ (Λ * h ^ 2 * (P + T + √z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hY 2
      _ = Λ ^ 2 * h ^ 4 * (P + T + √z) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have y := young h0 h1 (X - Y) 0 ((h / 2) • (u - p) + (h / 2) • (u' - p') - ρ)
  have a : ‖(X - Y) + ((h / 2) • (u - p) + (h / 2) • (u' - p') - ρ)‖ ^ 2 ≤ (1 + h) * ‖X - Y‖ ^ 2 +
      2 / h * ‖(h / 2) • (u - p) + (h / 2) • (u' - p') - ρ‖ ^ 2 := by
    generalize (h / 2) • (u - p) + (h / 2) • (u' - p') - ρ = R
    generalize X - Y = w
    have b := (le_abs_self _).trans (abs_real_inner_le_norm w R)
    have c : (1 + h) * ‖w‖ ^ 2 + 2 / h * ‖R‖ ^ 2 - (‖w‖ ^ 2 + 2 * (‖w‖ * ‖R‖) + ‖R‖ ^ 2) =
        ((h * ‖w‖ - ‖R‖) ^ 2 + (1 - h) * ‖R‖ ^ 2) / h := by field_simp; ring
    have d : 0 ≤ ((h * ‖w‖ - ‖R‖) ^ 2 + (1 - h) * ‖R‖ ^ 2) / h := by
      have : 0 ≤ 1 - h := by linarith
      positivity
    rw [norm_add_sq_real]
    linarith
  rw [e]
  refine a.trans ?_
  calc _ ≤ (1 + h) * ‖X - Y‖ ^ 2 + 2 / h * (3 * ((h / 2 * ‖u - p‖) ^ 2 + (h / 2 * ‖u' - p'‖) ^ 2 + Λ ^ 2 * h ^ 4 * (3 * (P ^ 2 + T ^ 2 + z)))) := by
        have := n2.trans (by gcongr : 3 * ((h / 2 * ‖u - p‖) ^ 2 + (h / 2 * ‖u' - p'‖) ^ 2 + ‖ρ‖ ^ 2) ≤
          3 * ((h / 2 * ‖u - p‖) ^ 2 + (h / 2 * ‖u' - p'‖) ^ 2 + Λ ^ 2 * h ^ 4 * (3 * (P ^ 2 + T ^ 2 + z))))
        gcongr
    _ = _ := by field_simp; ring

/-! ### Means over the normal vector -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An integrable function with a bound for its mean. -/
def HB (f : E → ℝ) (v : ℝ) : Prop := Integrable f (stdGaussian E) ∧ ∫ ζ, f ζ ∂stdGaussian E ≤ v

section HB
variable {f g : E → ℝ} {v w r : ℝ}
theorem HB.add (h : HB f v) (h' : HB g w) : HB (fun ζ => f ζ + g ζ) (v + w) :=
  ⟨h.1.add h'.1, (integral_add h.1 h'.1).trans_le (add_le_add h.2 h'.2)⟩
theorem HB.mul (h : HB f v) (r0 : 0 ≤ r) : HB (fun ζ => r * f ζ) (r * v) :=
  ⟨h.1.const_mul r, (integral_const_mul r f).trans_le (mul_le_mul_of_nonneg_left h.2 r0)⟩
theorem HB.of (h : HI (stdGaussian E) f v) : HB f v := ⟨h.1, h.2.le⟩
theorem HB.const (r : ℝ) : HB (fun _ : E => r) r := .of (hi_const r)
theorem HB.lint (h : HB f v) (g0 : ∀ ζ, 0 ≤ g ζ) (hg : ∀ ζ, g ζ ≤ f ζ) (vw : v ≤ w) :
    ∫⁻ ζ, ENNReal.ofReal (g ζ) ∂stdGaussian E ≤ ENNReal.ofReal w := by
  refine (lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (hg ζ)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (.of_forall fun ζ => (g0 ζ).trans (hg ζ))]
  exact ENNReal.ofReal_le_ofReal (h.2.trans vw)
theorem HB.congr (h : HB f v) (hf : ∀ ζ, f ζ = g ζ) : HB g v := by rw [← funext hf]; exact h
end HB

/-- The first moment of `|ζ|²/D`. -/
theorem z_one (hD : 2 ≤ Module.finrank ℝ E) : HB (fun ζ : E => ‖ζ‖ ^ 2 / dd) 4 := by
  have h := zmom (E := E) hD 1
  norm_num at h
  exact h

theorem z_three (hD : 2 ≤ Module.finrank ℝ E) : HB (fun ζ : E => (‖ζ‖ ^ 2 / dd) ^ 3) 96 := by
  have h := zmom (E := E) hD 3
  norm_num [Nat.factorial] at h
  exact h

theorem z_four (hD : 2 ≤ Module.finrank ℝ E) : HB (fun ζ : E => (‖ζ‖ ^ 2 / dd) ^ 4) 768 := by
  have h := zmom (E := E) hD 4
  norm_num [Nat.factorial] at h
  exact h

/-- The bound for the mean square of the part with mean zero. -/
theorem mb_int (hD : 2 ≤ Module.finrank ℝ E) (u : Dir E) {A2 m₁ b₂ β : ℝ} (A0 : 0 ≤ A2) (m0 : 0 ≤ m₁) (b0 : 0 ≤ b₂) :
    HB (fun ζ : E => 4 * (2 * m₁ * (‖ζ‖ ^ 2 / dd) + 2 * β ^ 2 * ⟪ζ, (u : E)⟫ ^ 2 + 16 * A2 * b₂ * (‖ζ‖ ^ 2 / dd) +
      4 * b₂ ^ 3 * (‖ζ‖ ^ 2 / dd) ^ 3 + β ^ 4 * hq (u : E) ζ))
      (4 * (2 * m₁ * 4 + 2 * β ^ 2 * 1 + 16 * A2 * b₂ * 4 + 4 * b₂ ^ 3 * 96 + β ^ 4 * (7 * dd))) :=
  .mul (.add (.add (.add (.add ((z_one hD).mul (by positivity)) (.mul (.of (hi_two u)) (by positivity))) ((z_one hD).mul (by positivity)))
    ((z_three hD).mul (by positivity))) (.mul (hq_int hD u) (by positivity))) (by norm_num)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fluc_cont (a : E) (β α : ℝ) (u : E) : Continuous (fluc a β α u) := by unfold fluc crs cub qc qua; fun_prop

/-- `fluc` has mean zero. -/
theorem fluc_mean (hD : 2 ≤ Module.finrank ℝ E) (u : Dir E) (w a : E) (β α : ℝ) :
    HI (stdGaussian E) (fun ζ => ⟪w, fluc a β α (u : E) ζ⟫) 0 := by
  have d0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have i := (mb_int hD u (A2 := ‖a‖ ^ 2) (m₁ := (β - α) ^ 2 * dd) (b₂ := β ^ 2 * dd) (β := β) (by positivity) (by positivity) (by positivity)).1
  have I : Integrable (fun ζ => ⟪w, fluc a β α (u : E) ζ⟫) (stdGaussian E) := by
    have c := fluc_cont a β α (u : E)
    refine ((i.const_mul (1 / 2)).add (integrable_const (‖w‖ ^ 2 / 2))).mono' (by fun_prop) (.of_forall fun ζ => ?_)
    have m := fluc_le d0 a (β := β) (α := α) u ζ
    have h := abs_real_inner_le_norm w (fluc a β α (u : E) ζ)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖w‖ - ‖fluc a β α (u : E) ζ‖)]
  have o : ∫ ζ, (⟪w, fluc a β α (u : E) ζ⟫ - β ^ 2 * ⟪w, qc (u : E) ζ⟫) ∂stdGaussian E = 0 := odd_mean fun ζ => by
    simp only [fluc, crs, cub, inner_neg_left, inner_neg_right, norm_neg, inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  have q := (qc_mean u w).mul (β ^ 2)
  rw [integral_sub I q.1, q.2, mul_zero, sub_zero] at o
  exact ⟨I, o⟩

/-- **The velocities after one step** with a common normal vector: the mean of the squared difference. -/
theorem vel_mean {γ h Λ : ℝ} (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (L1 : 1 ≤ Λ) (h0 : 0 < h) (h1 : h ≤ 1)
    (p S T : E) (u : Dir E) (p' : E → E)
    (hp : ∀ ζ, ‖p' ζ - (p + h • T - (γ * h) • p + alp dd γ h • ζ)‖ ≤ Λ * h ^ 2 * (‖p‖ + ‖T‖ + √(‖ζ‖ ^ 2 / dd))) :
    ∃ g : E → ℝ, (∀ ζ, ‖(KK ((dd / (dd - 1) * h) • S + bet dd γ h • ζ) u : E) - p' ζ‖ ^ 2 ≤ g ζ) ∧
      HB g ((1 + 16 * (h * Λ ^ 2)) * ‖(u : E) - p‖ ^ 2 + 15 * (h * ‖S - T‖ ^ 2) + 60 * (h * ⟪(u : E), S⟫ ^ 2) +
        3 * 10 ^ 13 * (Λ ^ 4 * h * ((1 / dd + h ^ 2) * (1 + ‖S‖ ^ 8 + ‖p‖ ^ 2 + ‖T‖ ^ 2)))) := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have d0 : (0 : ℝ) < dd := by linarith
  have L0 : 0 ≤ Λ := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = (dd / (dd - 1) * h) • S := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = bet dd γ h := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = alp dd γ h := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (2 / dd * (‖S‖ + Λ)) ^ 2 := ⟨_, rfl⟩
  have b1 := bet_le d2 g0 gL h0.le
  have b2 := bet_alp d2 g0 gL h0.le
  rw [← hβ] at b1 b2
  rw [← hα] at b2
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
    rw [← ha, ← hβ, ← hα, ← hw] at v
    rw [← ha, ← hβ]
    exact v.trans (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (fluc_le d0 a (β := β) (α := α) u ζ) zero_le_two) _) _)
  · refine add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by norm_num)) zero_le_two) _) _
    ring

/-- The number `t` if it is above the level `4 M`, and `0` otherwise. -/
noncomputable def big (M t : ℝ) : ℝ := if 4 * M < t then t else 0

theorem big_nonneg {M t : ℝ} (t0 : 0 ≤ t) : 0 ≤ big M t := by unfold big; split_ifs <;> simp [t0]

/-- **One step of both chains** with a common normal vector. `X, u` is the state of the ray tracer and `Y, p` the one of the reference chain,
divided by `√D`. `S` and `T` are their scores divided by `√D`. -/
theorem one_step {γ h Λ M : ℝ} (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (gL : γ ≤ Λ) (L1 : 1 ≤ Λ) (ML : M ≤ Λ) (h0 : 0 < h) (h1 : h ≤ 1)
    (X Y p S T : E) (u : Dir E) (X' u' Y' p' : E → E) (hS : ‖S - T‖ ≤ Λ * (‖X - Y‖ + h / 2))
    (hu : ∀ ζ, u' ζ = KK ((dd / (dd - 1) * h) • S + bet dd γ h • ζ) u) (hX : ∀ ζ, X' ζ = X + (h / 2) • ((u : E) + u' ζ))
    (hp : ∀ ζ, ‖p' ζ - (p + h • T - (γ * h) • p + alp dd γ h • ζ)‖ ≤ Λ * h ^ 2 * (‖p‖ + ‖T‖ + √(‖ζ‖ ^ 2 / dd)))
    (hY : ∀ ζ, ‖Y' ζ - (Y + (h / 2) • (p + p' ζ))‖ ≤ Λ * h ^ 2 * (‖p‖ + ‖T‖ + √(‖ζ‖ ^ 2 / dd))) :
    ∫⁻ ζ, ENNReal.ofReal (‖X' ζ - Y' ζ‖ ^ 2 + ‖u' ζ - p' ζ‖ ^ 2) ∂stdGaussian E ≤
      ENNReal.ofReal ((1 + c1 Λ * h) * (‖X - Y‖ ^ 2 + ‖(u : E) - p‖ ^ 2) +
        c1 Λ * h * (⟪p, T⟫ ^ 2 + (1 + ‖p‖ ^ 2) * big M (‖T‖ ^ 2) + (1 / dd + h ^ 2) * (1 + ‖S‖ ^ 8 + ‖p‖ ^ 2 + ‖T‖ ^ 2))) := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have d0 : (0 : ℝ) < dd := by linarith
  have L0 : 0 ≤ Λ := by linarith
  have hu1 := norm_dir u
  obtain ⟨g, pg, G⟩ := vel_mean hD g0 gL L1 h0 h1 p S T u p' hp
  have F := HB.add (HB.add (HB.const ((1 + h) * ‖X - Y‖ ^ 2 + 3 / 2 * h * ‖(u : E) - p‖ ^ 2)) (HB.mul G (by positivity : 0 ≤ 1 + 3 / 2 * h)))
    (HB.mul (HB.add (HB.const (‖p‖ ^ 2 + ‖T‖ ^ 2)) (z_one hD)) (by positivity : 0 ≤ 18 * Λ ^ 2 * h ^ 3))
  have he : h ^ 2 ≤ 1 / dd + h ^ 2 := by linarith [(by positivity : 0 < 1 / dd)]
  have hs : ‖S - T‖ ^ 2 ≤ 2 * Λ ^ 2 * ‖X - Y‖ ^ 2 + Λ ^ 2 * h ^ 2 / 2 := by
    calc _ ≤ (Λ * (‖X - Y‖ + h / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hS 2
      _ = Λ ^ 2 * (‖X - Y‖ + h / 2) ^ 2 := by ring
      _ ≤ Λ ^ 2 * (2 * (‖X - Y‖ ^ 2 + (h / 2) ^ 2)) := by gcongr; exact add_sq_le
      _ = _ := by ring
  have hq : ⟪(u : E), S⟫ ^ 2 ≤ 3 * (‖S - T‖ ^ 2 + ‖(u : E) - p‖ ^ 2 * ‖T‖ ^ 2 + ⟪p, T⟫ ^ 2) := by
    have e : ⟪(u : E), S⟫ = ⟪(u : E), S - T⟫ + ⟪(u : E) - p, T⟫ + ⟪p, T⟫ := by rw [inner_sub_right, inner_sub_left]; ring
    have i1 := sq_le hu1 (S - T)
    have i2 : ⟪(u : E) - p, T⟫ ^ 2 ≤ ‖(u : E) - p‖ ^ 2 * ‖T‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    rw [e]
    exact (sq_three _ _ _).trans (by gcongr)
  have dV : ‖(u : E) - p‖ ^ 2 ≤ 2 + 2 * ‖p‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u : E) p) 2
    rw [hu1] at this
    nlinarith [sq_nonneg (1 - ‖p‖)]
  have hT : ‖(u : E) - p‖ ^ 2 * ‖T‖ ^ 2 ≤ 4 * Λ * ‖(u : E) - p‖ ^ 2 + (2 + 2 * ‖p‖ ^ 2) * big M (‖T‖ ^ 2) := by
    unfold big
    split_ifs with c
    · have := mul_le_mul_of_nonneg_right dV (sq_nonneg ‖T‖)
      have : 0 ≤ 4 * Λ * ‖(u : E) - p‖ ^ 2 := by positivity
      linarith
    · have : ‖T‖ ^ 2 ≤ 4 * Λ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖(u : E) - p‖)]
  have S8 : 1 + ‖p‖ ^ 2 + ‖T‖ ^ 2 ≤ 1 + ‖S‖ ^ 8 + ‖p‖ ^ 2 + ‖T‖ ^ 2 :=
    add_le_add_left (add_le_add_left (le_add_of_nonneg_right (by positivity)) _) _
  refine F.lint (fun ζ => by positivity) (fun ζ => ?_) (num_V L1 h0.le h1 he (sq_nonneg ‖p‖) (sq_nonneg ‖T‖) (sq_nonneg ‖(u : E) - p‖)
    (sq_nonneg ‖X - Y‖) (sq_nonneg ‖S - T‖) (sq_nonneg _) (big_nonneg (sq_nonneg _)) S8 le_rfl hs hq hT)
  have x := pos_pt h0 h1 (by positivity : 0 ≤ ‖ζ‖ ^ 2 / dd) X Y (Y' ζ) (u : E) p (u' ζ) (p' ζ) (hY ζ)
  have v := pg ζ
  rw [← hX ζ] at x
  rw [← hu ζ] at v
  have v3 := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 1 + 3 / 2 * h)
  beta_reduce
  linarith

end RTS.GelOne
