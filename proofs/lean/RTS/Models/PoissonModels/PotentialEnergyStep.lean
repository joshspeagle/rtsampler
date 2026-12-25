import RTS.Models.PoissonModels.ModelDefs

/-!
# The energy after one step (family `MdlCut*`, see `MdlCutTrunc`)

`U` is a potential whose gradient `-s` is Lipschitz, and `F` is a Lipschitz field with `F · ∇U ≥ α ‖F‖² + P`. The energy is
`En a U F (x, v) = U x + ‖v‖² / 2 + a ⟪F x, v⟫`. For small steps `h` of the kinetic chain `KineticChain.stp`
the logarithm of `E e^{θ En}` after the step exceeds `θ En` at the start by at most
`-θ h (γ / 4 ‖v‖² + a P(x) - 4 γ D)` (`step_exp`). The constants `a` and `θ` do not depend on the Lipschitz constant `l` of `s`. Only the largest step does.
The new position is computed with the new velocity. This leaves the term `-h² ‖s x‖² / 2`, which absorbs all errors of the order `h² ‖s x‖²`.

`foster` turns this estimate into the form that `MdlDefs.Mem.drift` asks for.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.MdlCutDrift

open KineticChain StepLyap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U P : E → ℝ} {s F : E → E} {l ℓ a α γ h θ : ℝ}

/-- The energy of the potential `U` with the field `F`. -/
noncomputable def En (a : ℝ) (U : E → ℝ) (F : E → E) (z : E × E) : ℝ := U z.1 + ‖z.2‖ ^ 2 / 2 + a * ⟪F z.1, z.2⟫

/-- The potential `U` with the force `s`, and the field `F` along which `U` increases. -/
structure Desc (U P : E → ℝ) (s F : E → E) (l ℓ α : ℝ) : Prop where
  l0 : 0 ≤ l
  ℓ0 : 0 ≤ ℓ
  α0 : 0 < α
  step : ∀ x d, U (x + d) ≤ U x - ⟪d, s x⟫ + l * ‖d‖ ^ 2
  lip : ∀ x y, ‖F x - F y‖ ≤ ℓ * ‖x - y‖
  inw : ∀ x, ⟪s x, F x⟫ ≤ -α * ‖F x‖ ^ 2 - P x

/-- The energy after the move `x' = x + h w` with the new velocity `w`. -/
theorem En_move (H : Desc U P s F l ℓ α) (a0 : 0 ≤ a) (h0 : 0 ≤ h) (x w : E) :
    En a U F (x + h • w, w) ≤ U x + ⟪w, a • F x - h • s x⟫ + (1 / 2 + a * ℓ * h + l * h ^ 2) * ‖w‖ ^ 2 := by
  have u := H.step x (h • w)
  have n : ‖h • w‖ = h * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  rw [inner_smul_left, conj_trivial, n] at u
  have f : ⟪F (x + h • w), w⟫ ≤ ⟪F x, w⟫ + ℓ * h * ‖w‖ ^ 2 := by
    have a1 := real_inner_le_norm (F (x + h • w) - F x) w
    have a2 := H.lip (x + h • w) x
    rw [add_sub_cancel_left, n] at a2
    have a3 := mul_le_mul_of_nonneg_right a2 (norm_nonneg w)
    rw [inner_sub_left] at a1
    linarith
  have f' := mul_le_mul_of_nonneg_left f a0
  simp only [En]
  rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm (F x) w]
  linarith

theorem sq_three (x y z : E) : ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := norm_add₃_le
  have h2 : ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 := by gcongr
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖)]

/-- The exponent after the Gaussian integral, where `m` is the mean of the new velocity and `2 q = 1 + δ`. -/
theorem exponent (H : Desc U P s F l ℓ α) (γ0 : 0 < γ) (a0 : 0 ≤ a) (a1 : 16 * a * ℓ ≤ γ) (a2 : 8 * a * γ ≤ α)
    (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 32) (h0 : 0 < h) (h1 : 4 * γ * h ≤ 1) (h2 : 32 * l * h ≤ γ) (z : E × E) {D : ℝ} (D0 : 0 ≤ D)
    {m p : E} {q : ℝ} (hm : m = (1 - γ * h) • z.2 + h • s z.1) (hp : p = a • F z.1 - h • s z.1)
    (hq : q = 1 / 2 + a * ℓ * h + l * h ^ 2) :
    U z.1 + ⟪m, p⟫ + q * ‖m‖ ^ 2 + θ * (2 * γ * h * ‖p + (2 * q) • m‖ ^ 2) + 2 * (q * (2 * γ * h)) * D ≤
      En a U F z - h * (γ / 4 * ‖z.2‖ ^ 2 + a * P z.1 - 4 * γ * D) := by
  obtain ⟨x, v⟩ := z
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 * a * ℓ * h + 2 * l * h ^ 2 := ⟨_, rfl⟩
  have l0 := H.l0
  have ℓ0 := H.ℓ0
  have α0 := H.α0
  have q2 : 2 * q = 1 + δ := by rw [hq, hδ]; ring
  simp only at hm hp ⊢
  have vv := sq_nonneg ‖v‖
  have ss := sq_nonneg ‖s x‖
  have ff := sq_nonneg ‖F x‖
  have γh : 0 < γ * h := by positivity
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have δ1 : δ ≤ 3 / 16 * (γ * h) := by
    have b1 := mul_le_mul_of_nonneg_right a1 h0.le
    have b2 := mul_le_mul_of_nonneg_right h2 h0.le
    rw [hδ]; linarith
  have δ2 : δ ≤ 1 / 16 := by linarith
  -- the exact expansion
  have e1 : ⟪m, p⟫ = a * (1 - γ * h) * ⟪F x, v⟫ + a * h * ⟪s x, F x⟫ - h * (1 - γ * h) * ⟪s x, v⟫ - h ^ 2 * ‖s x‖ ^ 2 := by
    rw [hm, hp]
    simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
      real_inner_comm (F x) v, real_inner_comm (s x) v]
    ring
  have e2 : ‖m‖ ^ 2 = (1 - γ * h) ^ 2 * ‖v‖ ^ 2 + 2 * h * (1 - γ * h) * ⟪s x, v⟫ + h ^ 2 * ‖s x‖ ^ 2 := by
    rw [hm, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
      real_inner_comm (s x) v]
    ring
  have e3 : ‖m‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * h ^ 2 * ‖s x‖ ^ 2 := by
    have b1 : ‖m‖ ≤ ‖v‖ + h * ‖s x‖ := by
      rw [hm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0, abs_of_nonneg (by linarith)]
      gcongr; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    calc _ ≤ (‖v‖ + h * ‖s x‖) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖v‖ - h * ‖s x‖)]
  have e4 : ‖p + (2 * q) • m‖ ^ 2 ≤ 3 * (a ^ 2 * ‖F x‖ ^ 2 + 9 / 8 * ‖v‖ ^ 2 + h ^ 2 * ‖s x‖ ^ 2) := by
    have : p + (2 * q) • m = a • F x + ((1 + δ) * (1 - γ * h)) • v + (δ * h) • s x := by rw [hp, hm, q2]; module
    rw [this]
    refine (sq_three _ _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have b1 : (1 + δ) ^ 2 * (1 - γ * h) ^ 2 ≤ 9 / 8 := by
      have : (1 + δ) * (1 - γ * h) ≤ 17 / 16 := by nlinarith
      have : 0 ≤ (1 + δ) * (1 - γ * h) := mul_nonneg (by linarith) (by linarith)
      rw [← mul_pow]; nlinarith
    have b2 : δ ^ 2 ≤ 1 := by nlinarith
    gcongr
    exact mul_le_of_le_one_left (by positivity) b2
  -- the terms of the estimate
  have t1 : -(a * γ * ⟪F x, v⟫) ≤ a * α / 4 * ‖F x‖ ^ 2 + γ / 8 * ‖v‖ ^ 2 := by
    have c1 := neg_le_of_abs_le (abs_real_inner_le_norm (F x) v)
    have c2 : γ * (‖F x‖ * ‖v‖) ≤ α / 4 * ‖F x‖ ^ 2 + γ ^ 2 / α * ‖v‖ ^ 2 := by
      have : α / 4 * ‖F x‖ ^ 2 + γ ^ 2 / α * ‖v‖ ^ 2 - γ * (‖F x‖ * ‖v‖) = (α / 2 * ‖F x‖ - γ * ‖v‖) ^ 2 / α := by
        field_simp; ring
      have := this ▸ (by positivity : 0 ≤ (α / 2 * ‖F x‖ - γ * ‖v‖) ^ 2 / α)
      linarith
    have c3 : a * (γ ^ 2 / α) ≤ γ / 8 := by
      rw [mul_div_assoc', div_le_iff₀ α0]; nlinarith
    have c4 := mul_le_mul_of_nonneg_left c2 a0
    have c5 := mul_le_mul_of_nonneg_right c3 vv
    have c6 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ a * γ)
    linarith
  have t2 := mul_le_mul_of_nonneg_left (H.inw x) a0
  have t3 : (1 - γ * h) ^ 2 * ‖v‖ ^ 2 / 2 ≤ ‖v‖ ^ 2 / 2 - 7 / 8 * (γ * h) * ‖v‖ ^ 2 := by
    have : (1 - γ * h) ^ 2 / 2 ≤ 1 / 2 - 7 / 8 * (γ * h) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right this vv]
  have t4 : δ / 2 * ‖m‖ ^ 2 ≤ 3 / 16 * (γ * h) * ‖v‖ ^ 2 + 1 / 16 * (h ^ 2 * ‖s x‖ ^ 2) := by
    have c1 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ δ / 2)
    have c2 := mul_le_mul_of_nonneg_right δ1 vv
    have c3 := mul_le_mul_of_nonneg_right δ2 (by positivity : 0 ≤ h ^ 2 * ‖s x‖ ^ 2)
    linarith
  have t5 : θ * (2 * γ * h * ‖p + (2 * q) • m‖ ^ 2) ≤
      h * (a * α / 4 * ‖F x‖ ^ 2) + 1 / 4 * (γ * h) * ‖v‖ ^ 2 + 1 / 16 * (h ^ 2 * ‖s x‖ ^ 2) := by
    have c1 : θ * (2 * γ * h * ‖p + (2 * q) • m‖ ^ 2) ≤
        1 / 32 * (2 * γ * h * (3 * (a ^ 2 * ‖F x‖ ^ 2 + 9 / 8 * ‖v‖ ^ 2 + h ^ 2 * ‖s x‖ ^ 2))) := by gcongr
    have c2 : a * (a * γ) ≤ a * (α / 8) := mul_le_mul_of_nonneg_left (by linarith) a0
    have c3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c2 ff) h0.le
    have c4 := mul_le_mul_of_nonneg_right (by linarith : γ * h ≤ 1 / 4) (by positivity : 0 ≤ h ^ 2 * ‖s x‖ ^ 2)
    have c5 : 0 ≤ h * (a * α * ‖F x‖ ^ 2) := by positivity
    have c6 : 0 ≤ γ * h * ‖v‖ ^ 2 := by positivity
    have c7 : 0 ≤ h ^ 2 * ‖s x‖ ^ 2 := by positivity
    linarith
  have t6 : 2 * (q * (2 * γ * h)) * D ≤ h * (4 * γ * D) := by
    have : 2 * q ≤ 2 := by linarith
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 2 * (γ * h) * D)
    linarith
  have e5 : q * ‖m‖ ^ 2 = 1 / 2 * ‖m‖ ^ 2 + δ / 2 * ‖m‖ ^ 2 := by
    have : q = 1 / 2 + δ / 2 := by linarith
    rw [this]; ring
  have t1' := mul_le_mul_of_nonneg_left t1 h0.le
  have t2' := mul_le_mul_of_nonneg_left t2 h0.le
  have c7 : 0 ≤ h * (a * α * ‖F x‖ ^ 2) := by positivity
  have c8 : 0 ≤ h ^ 2 * ‖s x‖ ^ 2 := by positivity
  have c9 : 0 ≤ γ * h * ‖v‖ ^ 2 := by positivity
  rw [e5]
  simp only [En]
  rw [e1]
  have e6 : 1 / 2 * ‖m‖ ^ 2 = (1 - γ * h) ^ 2 * ‖v‖ ^ 2 / 2 + h * (1 - γ * h) * ⟪s x, v⟫ + h ^ 2 * ‖s x‖ ^ 2 / 2 := by
    rw [e2]; ring
  rw [e6]
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The energy after one step.** -/
theorem step_exp (H : Desc U P s F l ℓ α) (γ0 : 0 < γ) (a0 : 0 ≤ a) (a1 : 16 * a * ℓ ≤ γ) (a2 : 8 * a * γ ≤ α)
    (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 32) (h0 : 0 < h) (h1 : 4 * γ * h ≤ 1) (h2 : 32 * l * h ≤ γ) (z : E × E) :
    ∫⁻ ζ, ENNReal.ofReal (exp (θ * En a U F (stp s γ h z ζ))) ∂stdGaussian E ≤ ENNReal.ofReal (exp (θ * (En a U F z -
      h * (γ / 4 * ‖z.2‖ ^ 2 + a * P z.1 - 4 * γ * Module.finrank ℝ E)))) := by
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - γ * h) • z.2 + h • s z.1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = a • F z.1 - h • s z.1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 1 / 2 + a * ℓ * h + l * h ^ 2 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = √(2 * γ * h) := ⟨_, rfl⟩
  have σ2 : σ ^ 2 = 2 * γ * h := by rw [hσ, sq_sqrt (by positivity)]
  have l0 := H.l0
  have ℓ0 := H.ℓ0
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q1 : q ≤ 1 := by
    have b1 := mul_le_mul_of_nonneg_right a1 h0.le
    have b2 := mul_le_mul_of_nonneg_right h2 h0.le
    rw [hq]; linarith
  have c0 : 0 ≤ q * σ ^ 2 := by positivity
  have c1 : θ * (q * σ ^ 2) ≤ 1 / 8 := by
    have : q * σ ^ 2 ≤ 1 := by rw [σ2]; nlinarith [mul_pos γ0 h0]
    nlinarith
  have B : ∀ ζ, En a U F (stp s γ h z ζ) ≤
      (U z.1 + ⟪m, p⟫ + q * ‖m‖ ^ 2) + ⟪ζ, σ • (p + (2 * q) • m)⟫ + q * σ ^ 2 * ‖ζ‖ ^ 2 := fun ζ => by
    have v : vel s γ h z ζ = m + σ • ζ := by rw [vel, hm, hσ]
    refine (En_move H a0 h0.le z.1 (vel s γ h z ζ)).trans (le_of_eq ?_)
    rw [← hp, ← hq, v, inner_add_left, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [inner_smul_left, inner_smul_right, inner_add_right, conj_trivial]
    rw [real_inner_comm m ζ]
    ring
  refine (gauss_quad θ0 c0 c1 _ B).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ θ0)))
  have := exponent H γ0 a0 a1 a2 θ0 θ1 h0 h1 h2 z (Nat.cast_nonneg (Module.finrank ℝ E)) hm hp hq
  refine le_trans (le_of_eq ?_) this
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, σ2]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Foster form.** The energy decreases by at least `h`, or it is at most `B` and increases by at most `C h`. -/
theorem foster {V g B C : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) (C0 : 0 ≤ C)
    (H : 1 ≤ g ∨ (V ≤ B ∧ -C ≤ g)) :
    exp (θ * (V - h * g)) ≤ (1 - θ / 2 * h) * exp (θ * V) + (1 + θ * C * exp (θ * C)) * exp (θ * B) * h := by
  have p := exp_pos (θ * V)
  have r : 0 ≤ (1 + θ * C * exp (θ * C)) * exp (θ * B) * h := by positivity
  have u0 : 0 ≤ θ * h := by positivity
  have u1 : θ * h ≤ 1 := by nlinarith
  rcases H with g1 | ⟨VB, gC⟩
  · have a1 : exp (θ * (V - h * g)) ≤ exp (θ * V) * exp (-(θ * h)) := by
      rw [← exp_add]; refine exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left g1 u0
      linarith
    have a2 : exp (-(θ * h)) ≤ 1 - θ / 2 * h := by
      have b := add_one_le_exp (θ * h)
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by linarith)]
      refine le_trans ?_ b
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    have := mul_le_mul_of_nonneg_left a2 p.le
    linarith
  · have a1 : exp (θ * (V - h * g)) ≤ exp (θ * V) * exp (θ * C * h) := by
      rw [← exp_add]; refine exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left gC u0
      linarith
    have k0 : 0 ≤ θ * C * h := by positivity
    have a2 : exp (θ * C * h) ≤ 1 + θ * C * exp (θ * C) * h := by
      have a := add_one_le_exp (-(θ * C * h))
      have b := mul_le_mul_of_nonneg_right a (exp_pos (θ * C * h)).le
      rw [← exp_add, neg_add_cancel, exp_zero] at b
      have d : exp (θ * C * h) ≤ exp (θ * C) := exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) h1)
      have := mul_le_mul_of_nonneg_left d k0
      linarith
    have a3 := mul_le_mul_of_nonneg_left a2 p.le
    have a4 : exp (θ * V) ≤ exp (θ * B) := exp_le_exp.mpr (by gcongr)
    have a5 := mul_le_mul_of_nonneg_left a4 (by positivity : 0 ≤ (1 + θ * C * exp (θ * C)) * h)
    have a6 : 0 ≤ (1 - θ / 2) * (h * exp (θ * V)) := mul_nonneg (by linarith) (by positivity)
    linarith

end RTS.MdlCutDrift
