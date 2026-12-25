import RTS.LargeData.AllTimes.LongLangevinKick
/-!
# One step has the changes that are needed (paper: `thm:long-langevin`)

`inc_of`: the changes of `LngKick` satisfy `LngInc.Inc` with the bound `G = 10⁸ (1 + 1/l) B⁵`, where `l` is the constant of the lower bound of the
Lyapunov function and `B` is the bound of `LngFluc` for the scores and the normal vectors.
-/
open Real
open scoped RealInnerProductSpace

namespace RTS.LngStp
open Sampler AnisoKick GelVel GelPrOne GelPrStep LngFluc LngDrift LngInc LngKick

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "dd" => (Module.finrank ℝ E : ℝ)

theorem nsq2 (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have := parallelogram_law_with_norm ℝ a b
  nlinarith [sq_nonneg ‖a - b‖]

theorem sq2 (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]

theorem in_sq (a b : E) : ⟪a, b⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a b) 2

variable {γ h Λ c₁ c₂ B : ℝ} {p S T x ζ ξ : E} {u u₁ u₂ : Dir E} {p' dX : E}

/-- The numbers of one step: the friction of the refresh and the factors of the normal vectors. -/
theorem nums (s : Stp γ h Λ c₁ c₂ B p S T x ζ ξ u u₁ u₂ p' dX) : (0 ≤ gg dd γ h c₂ ∧ gg dd γ h c₂ ≤ B * h ∧ (1 - gg dd γ h c₂) ^ 2 ≤ 4 * B ^ 2) ∧
    (c₁ * alp dd γ h) ^ 2 * dd ≤ 2 * (B * h) ∧ (c₂ * alp dd γ h) ^ 2 * dd ≤ 2 * (B * h) := by
  have D0 : 0 < dd := by linarith [s.D2]
  have B1 := s.B1
  have h0 := s.h0
  obtain ⟨-, gp, gl⟩ := fric s.D2 s.g0 s.gL h0 s.hs (g := gg dd γ h c₂) rfl
  have gB : gg dd γ h c₂ ≤ B * h := gl.trans (mul_le_mul_of_nonneg_right s.LB h0)
  have a := (alp_sq (γ := γ) D0 s.g0 h0).2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (s.gL.trans s.LB) h0) zero_le_two)
  have a0 : 0 ≤ alp dd γ h ^ 2 * dd := by positivity
  have c1 : c₁ ^ 2 ≤ 1 := by nlinarith [s.hs, sq_nonneg c₂]
  have c2 : c₂ ^ 2 ≤ 1 := by nlinarith [s.hs, sq_nonneg c₁]
  have Bh : B * h ≤ B := mul_le_of_le_one_right (by linarith) s.h1
  refine ⟨⟨gp, gB, ?_⟩, ?_, ?_⟩
  · calc (1 - gg dd γ h c₂) ^ 2 ≤ (2 * B) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      _ = _ := by ring
  · calc _ = c₁ ^ 2 * (alp dd γ h ^ 2 * dd) := by ring
      _ ≤ 1 * (alp dd γ h ^ 2 * dd) := mul_le_mul_of_nonneg_right c1 a0
      _ ≤ _ := by rw [one_mul]; exact a
  · calc _ = c₂ ^ 2 * (alp dd γ h ^ 2 * dd) := by ring
      _ ≤ 1 * (alp dd γ h ^ 2 * dd) := mul_le_mul_of_nonneg_right c2 a0
      _ ≤ _ := by rw [one_mul]; exact a

/-- A normal vector times its factor: its length and its component along `x`. -/
theorem lin_b {α : ℝ} (D0 : 0 < dd) (B0 : 0 ≤ B) (h0 : 0 ≤ h) (hα : α ^ 2 * dd ≤ 2 * (B * h)) {v u x : E} (b : Bd B u x v) :
    ‖α • v‖ ^ 2 ≤ 2 * (h * B ^ 2) ∧ (α * ⟪v, x⟫) ^ 2 ≤ 2 * (h * (h ^ 2 + 1 / dd) * B ^ 2) := by
  constructor
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc α ^ 2 * ‖v‖ ^ 2 = α ^ 2 * dd * (‖v‖ ^ 2 / dd) := by field_simp
      _ ≤ 2 * (B * h) * B := mul_le_mul hα b.z (by positivity) (by positivity)
      _ = _ := by ring
  · have i : h * (1 / dd) ≤ h * (h ^ 2 + 1 / dd) := by gcongr; linarith [sq_nonneg h]
    calc (α * ⟪v, x⟫) ^ 2 = α ^ 2 * dd * (1 / dd) * ⟪v, x⟫ ^ 2 := by field_simp
      _ ≤ 2 * (B * h) * (1 / dd) * B := by gcongr; exact b.x
      _ = 2 * (h * (1 / dd) * B ^ 2) := by ring
      _ ≤ _ := by gcongr

/-- **The sizes of the parts with mean zero.** -/
theorem m_le (s : Stp γ h Λ c₁ c₂ B p S T x ζ ξ u u₁ u₂ p' dX) {X : E} (hx : X = ‖X‖ • x) :
    ‖mU γ h c₁ c₂ S (u : E) (u₁ : E) ζ ξ‖ ^ 2 ≤ 10 ^ 7 * (h * B ^ 8) ∧
    ‖mZ γ h c₁ c₂ S (u : E) (u₁ : E) ζ ξ‖ ^ 2 ≤ 10 ^ 7 * (h * (h ^ 2 + 1 / dd) * B ^ 8) ∧
    ‖mX γ h c₂ (u₁ : E) ξ‖ ^ 2 ≤ 10 ^ 5 * (h ^ 3 * B ^ 8) ∧
    ⟪mU γ h c₁ c₂ S (u : E) (u₁ : E) ζ ξ, X⟫ ^ 2 ≤ 10 ^ 7 * (‖X‖ ^ 2 * (h * (h ^ 2 + 1 / dd)) * B ^ 8) := by
  have D0 : 0 < dd := by linarith [s.D2]
  have B1 := s.B1
  have B0 : 0 ≤ B := by linarith
  have h0 := s.h0
  have h1 := s.h1
  obtain ⟨⟨g0, gB, g2⟩, a1, a2⟩ := nums s
  obtain ⟨z1, z2⟩ := lin_b D0 B0 h0 a1 s.b1
  obtain ⟨y1, y2⟩ := lin_b D0 B0 h0 a2 s.b2
  have f1 : ‖fl γ h c₁ S (u : E) ζ‖ ^ 2 ≤ _ := fluc_b s.D2 s.g0 s.gL s.L1 s.LB h0 h1 s.hc s.hs s.b1 s.S8
  have f2 : ‖fr γ h c₂ (u₁ : E) ξ‖ ^ 2 ≤ _ := flp_b s.D2 s.g0 s.gL s.L1 s.LB h0 h1 s.hs s.b2
  have xz : ∀ v : E, ⟪v, X⟫ = ‖X‖ * ⟪v, x⟫ := fun v => by nth_rw 1 [hx]; rw [real_inner_smul_right]
  obtain ⟨H, hH⟩ : ∃ H, H = h * (h ^ 2 + 1 / dd) := ⟨_, rfl⟩
  have i0 : 0 ≤ 1 / dd := by positivity
  have i1 : 1 / dd ≤ 1 := by rw [div_le_one D0]; linarith [s.D2]
  have H0 : 0 ≤ H := by rw [hH]; positivity
  have H2 : H ≤ 2 * h := by rw [hH]; nlinarith [mul_nonneg h0 h0]
  have H3 : h ^ 3 ≤ H := by rw [hH, pow_succ, mul_comm]; gcongr; linarith
  rw [← hH] at f1 f2 z2 y2 ⊢
  have B2 : B ^ 2 ≤ B ^ 6 := pow_le_pow_right₀ B1 (by norm_num)
  have B4 : B ^ 4 ≤ B ^ 8 := pow_le_pow_right₀ B1 (by norm_num)
  have B6 : B ^ 6 ≤ B ^ 8 := pow_le_pow_right₀ B1 (by norm_num)
  have hB6 : 0 ≤ h * B ^ 6 := by positivity
  have HB8 : 0 ≤ H * B ^ 8 := by positivity
  have k1 : h * B ^ 2 ≤ h * B ^ 6 := mul_le_mul_of_nonneg_left B2 h0
  have k2 : H * B ^ 2 ≤ H * B ^ 6 := mul_le_mul_of_nonneg_left B2 H0
  have k3 : H * B ^ 6 ≤ 2 * (h * B ^ 6) := (mul_le_mul_of_nonneg_right H2 (by positivity)).trans (le_of_eq (by ring))
  have k6 : H * B ^ 6 ≤ H * B ^ 8 := mul_le_mul_of_nonneg_left B6 H0
  have k7 : h * B ^ 6 ≤ h * B ^ 8 := mul_le_mul_of_nonneg_left B6 h0
  have r2 : ‖fr γ h c₂ (u₁ : E) ξ + (c₂ * alp dd γ h) • ξ‖ ^ 2 ≤ 41000 * (h * B ^ 6) := (nsq2 _ _).trans (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have r1 : ‖fl γ h c₁ S (u : E) ζ + (c₁ * alp dd γ h) • ζ‖ ^ 2 ≤ 410000 * (h * B ^ 6) := (nsq2 _ _).trans (by linarith)
    have r3 : ‖(1 - gg dd γ h c₂) • (fl γ h c₁ S (u : E) ζ + (c₁ * alp dd γ h) • ζ)‖ ^ 2 ≤ 1640000 * (h * B ^ 8) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      calc _ ≤ 4 * B ^ 2 * (410000 * (h * B ^ 6)) := mul_le_mul g2 r1 (by positivity) (by positivity)
        _ = _ := by ring
    rw [mU]
    refine (nsq2 _ _).trans ?_
    linarith
  · have r1 : ‖(1 - gg dd γ h c₂) • fl γ h c₁ S (u : E) ζ‖ ^ 2 ≤ 400000 * (H * B ^ 8) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      calc _ ≤ 4 * B ^ 2 * (10 ^ 5 * (H * B ^ 6)) := mul_le_mul g2 f1 (by positivity) (by positivity)
        _ = _ := by ring
    have r3 : ‖(gg dd γ h c₂ * (c₁ * alp dd γ h)) • ζ‖ ^ 2 ≤ 2 * (H * B ^ 8) := by
      rw [mul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      calc _ ≤ (B * h) ^ 2 * (2 * (h * B ^ 2)) := mul_le_mul (pow_le_pow_left₀ g0 gB 2) z1 (by positivity) (by positivity)
        _ = 2 * (h ^ 3 * B ^ 4) := by ring
        _ ≤ _ := by gcongr
    have := nsq3 ((1 - gg dd γ h c₂) • fl γ h c₁ S (u : E) ζ) (-((gg dd γ h c₂ * (c₁ * alp dd γ h)) • ζ)) (fr γ h c₂ (u₁ : E) ξ)
    rw [norm_neg, ← sub_eq_add_neg] at this
    rw [mZ]
    linarith
  · rw [mX, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc _ ≤ (h / 2) ^ 2 * (41000 * (h * B ^ 6)) := mul_le_mul_of_nonneg_left r2 (by positivity)
      _ = 10250 * (h ^ 3 * B ^ 6) := by ring
      _ ≤ 10 ^ 5 * (h ^ 3 * B ^ 8) := by gcongr; norm_num
  · have X0 := sq_nonneg ‖X‖
    have q1 : ⟪fl γ h c₁ S (u : E) ζ, X⟫ ^ 2 ≤ ‖X‖ ^ 2 * (10 ^ 5 * (H * B ^ 6)) :=
      (in_sq _ _).trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left f1 X0))
    have q2 : ⟪fr γ h c₂ (u₁ : E) ξ, X⟫ ^ 2 ≤ ‖X‖ ^ 2 * (10 ^ 4 * (H * B ^ 6)) :=
      (in_sq _ _).trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left f2 X0))
    have q3 : (c₁ * alp dd γ h * ⟪ζ, X⟫) ^ 2 ≤ ‖X‖ ^ 2 * (2 * (H * B ^ 2)) := by
      rw [xz, show c₁ * alp dd γ h * (‖X‖ * ⟪ζ, x⟫) = ‖X‖ * (c₁ * alp dd γ h * ⟪ζ, x⟫) by ring, mul_pow]
      exact mul_le_mul_of_nonneg_left z2 X0
    have q4 : (c₂ * alp dd γ h * ⟪ξ, X⟫) ^ 2 ≤ ‖X‖ ^ 2 * (2 * (H * B ^ 2)) := by
      rw [xz, show c₂ * alp dd γ h * (‖X‖ * ⟪ξ, x⟫) = ‖X‖ * (c₂ * alp dd γ h * ⟪ξ, x⟫) by ring, mul_pow]
      exact mul_le_mul_of_nonneg_left y2 X0
    have e : ⟪mU γ h c₁ c₂ S (u : E) (u₁ : E) ζ ξ, X⟫ = (1 - gg dd γ h c₂) * (⟪fl γ h c₁ S (u : E) ζ, X⟫ + c₁ * alp dd γ h * ⟪ζ, X⟫) +
        (⟪fr γ h c₂ (u₁ : E) ξ, X⟫ + c₂ * alp dd γ h * ⟪ξ, X⟫) := by
      rw [mU]; simp only [inner_add_left, real_inner_smul_left]
    have k8 := mul_le_mul_of_nonneg_left k2 X0
    have k9 := mul_le_mul_of_nonneg_left k6 X0
    have w1 : (⟪fl γ h c₁ S (u : E) ζ, X⟫ + c₁ * alp dd γ h * ⟪ζ, X⟫) ^ 2 ≤ 200004 * (‖X‖ ^ 2 * (H * B ^ 6)) := (sq2 _ _).trans (by linarith)
    have w2 : (⟪fr γ h c₂ (u₁ : E) ξ, X⟫ + c₂ * alp dd γ h * ⟪ξ, X⟫) ^ 2 ≤ 20004 * (‖X‖ ^ 2 * (H * B ^ 6)) := (sq2 _ _).trans (by linarith)
    have w3 : ((1 - gg dd γ h c₂) * (⟪fl γ h c₁ S (u : E) ζ, X⟫ + c₁ * alp dd γ h * ⟪ζ, X⟫)) ^ 2 ≤ 800016 * (‖X‖ ^ 2 * (H * B ^ 8)) := by
      rw [mul_pow]
      calc _ ≤ 4 * B ^ 2 * (200004 * (‖X‖ ^ 2 * (H * B ^ 6))) := mul_le_mul g2 w1 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have w0 : 0 ≤ ‖X‖ ^ 2 * (H * B ^ 8) := by positivity
    rw [e, mul_assoc]
    refine (sq2 _ _).trans ?_
    linarith

/-- **The remainders** of the changes of `u`, of `Z = u - p` and of the positions. -/
theorem rem_ex (s : Stp γ h Λ c₁ c₂ B p S T x ζ ξ u u₁ u₂ p' dX) : ∃ ru rZ rX : E,
    (u₂ : E) - u = h • dirV γ (u : E) S + mU γ h c₁ c₂ S (u : E) (u₁ : E) ζ ξ + ru ∧
    ((u₂ : E) - p') - ((u : E) - p) = h • difV γ ((u : E) - p) (u : E) S T + mZ γ h c₁ c₂ S (u : E) (u₁ : E) ζ ξ + rZ ∧
    dX = h • ((u : E) - p) + (h / 2) • (((u₂ : E) - p') - ((u : E) - p)) + mX γ h c₂ (u₁ : E) ξ + rX ∧
    ‖ru‖ ≤ 10 ^ 7 * (h * (h + 1 / dd) * B ^ 5) ∧ ‖rZ‖ ≤ 2 * 10 ^ 7 * (h * (h + 1 / dd) * B ^ 5) ∧ ‖rX‖ ≤ 10 ^ 5 * (h ^ 2 * B ^ 5) := by
  have D0 : 0 < dd := by linarith [s.D2]
  have B1 := s.B1
  have B0 : 0 ≤ B := by linarith
  have h0 := s.h0
  have h1 := s.h1
  have i0 : 0 ≤ 1 / dd := by positivity
  obtain ⟨⟨g0, gB, -⟩, -, -⟩ := nums s
  obtain ⟨ru, hr, er⟩ := ru_eq s
  obtain ⟨r₂, h₂, e₂⟩ := ref_eq s
  have B2 : B ^ 2 ≤ B ^ 5 := pow_le_pow_right₀ B1 (by norm_num)
  have B4 : B ^ 4 ≤ B ^ 5 := pow_le_pow_right₀ B1 (by norm_num)
  have B5 : B ≤ B ^ 5 := le_self_pow₀ B1 (by norm_num)
  have hh : 0 ≤ h ^ 2 := sq_nonneg h
  have k1 : h ^ 2 * B ^ 2 ≤ h ^ 2 * B ^ 5 := mul_le_mul_of_nonneg_left B2 hh
  have k2 : h ^ 2 * B ^ 5 ≤ h * (h + 1 / dd) * B ^ 5 := by rw [sq]; gcongr; linarith
  have k3 : 0 ≤ h ^ 2 * B ^ 5 := by positivity
  refine ⟨ru, ru - (p' - (p + h • T - (γ * h) • p + alp dd γ h • (c₁ • ζ + c₂ • ξ))),
    (h / 2) • (gg dd γ h c₂ • (u₁ : E) - r₂) + (dX - (h / 2) • (((u : E) + u₁) - (p + p'))), er, ?_, ?_, hr, ?_, ?_⟩
  · rw [mZ, difV]
    rw [mU, dirV] at er
    linear_combination (norm := module) er
  · rw [mX]
    linear_combination (norm := module) (-(h / 2)) • e₂
  · refine (norm_sub_le _ _).trans ((add_le_add hr s.hp).trans ?_)
    linarith
  · have a1 : ‖gg dd γ h c₂ • (u₁ : E) - r₂‖ ≤ B * h + 10 ^ 4 * (h ^ 2 * B ^ 4) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ h₂)
      rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg g0]; exact gB
    have a2 : ‖(h / 2) • (gg dd γ h c₂ • (u₁ : E) - r₂)‖ ≤ 5001 * (h ^ 2 * B ^ 5) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ h / 2 * (B * h + 10 ^ 4 * (h ^ 2 * B ^ 4)) := mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = h ^ 2 * B / 2 + 5000 * (h * (h ^ 2 * B ^ 4)) := by ring
        _ ≤ h ^ 2 * B ^ 5 / 2 + 5000 * (1 * (h ^ 2 * B ^ 5)) := by gcongr
        _ ≤ _ := by linarith
    refine (norm_add_le _ _).trans ((add_le_add a2 s.hX).trans ?_)
    linarith

/-- The mean velocities of `u` and of `Z`. -/
theorem vel_le (s : Stp γ h Λ c₁ c₂ B p S T x ζ ξ u u₁ u₂ p' dX) {X : E} {e : ℝ} (n1 : ‖X‖ ^ 2 + ‖(u : E) - p‖ ^ 2 ≤ 1) (e0 : 0 ≤ e) (he : h ≤ e)
    (hpT : |⟪p, T⟫| ≤ e) (hT : ‖T‖ ≤ B) (hST : ‖S - T‖ ≤ Λ * (‖X‖ + h / 2)) :
    ‖dirV γ (u : E) S‖ ≤ 4 * B ∧ ‖difV γ ((u : E) - p) (u : E) S T‖ ≤ 6 * B ∧
      ‖difV γ ((u : E) - p) (u : E) S T‖ ≤ 2 * B * (‖X‖ + ‖(u : E) - p‖ + e) := by
  have B1 := s.B1
  have B0 : 0 ≤ B := by linarith
  have h0 := s.h0
  have gB : γ ≤ B := s.gL.trans s.LB
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (u : E) - p := ⟨_, rfl⟩
  rw [← hZ] at n1 ⊢
  have z1 : ‖Z‖ ≤ 1 := by nlinarith [sq_nonneg ‖X‖, norm_nonneg Z]
  have S3 : ‖proj (u : E) S‖ ≤ 3 * B := by
    refine (norm_proj_le (norm_dir u) S).trans (le_of_sq_le_sq (s.S8.trans ?_) (by positivity))
    nlinarith
  have gu : ‖γ • (u : E)‖ ≤ B := by rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg s.g0]; exact gB
  have gz : ‖γ • Z‖ ≤ B * ‖Z‖ := by rw [norm_smul, Real.norm_of_nonneg s.g0]; exact mul_le_mul_of_nonneg_right gB (norm_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · have e1 : dirV γ (u : E) S = proj (u : E) S - γ • (u : E) := rfl
    rw [e1]; exact (norm_sub_le _ _).trans (by linarith)
  · have e1 : difV γ Z (u : E) S T = proj (u : E) S - T - γ • Z := by rw [difV, proj]; module
    have : B * ‖Z‖ ≤ B * 1 := mul_le_mul_of_nonneg_left z1 B0
    rw [e1]; exact (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans (by linarith))
  · have e1 : difV γ Z (u : E) S T = (S - T) - ⟪(u : E), S⟫ • (u : E) - γ • Z := by rw [difV]
    have hST' : ‖S - T‖ ≤ B * (‖X‖ + h / 2) := hST.trans (mul_le_mul_of_nonneg_right s.LB (by positivity))
    have q : ⟪(u : E), S⟫ = ⟪(u : E), S - T⟫ + ⟪Z, T⟫ + ⟪p, T⟫ := by rw [hZ, inner_sub_right, inner_sub_left]; ring
    have q1 : |⟪(u : E), S - T⟫| ≤ ‖S - T‖ := (abs_real_inner_le_norm _ _).trans (by rw [norm_dir, one_mul])
    have q2 : |⟪Z, T⟫| ≤ B * ‖Z‖ := (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hT (norm_nonneg _)).trans (le_of_eq (mul_comm _ _)))
    have q3 : ‖⟪(u : E), S⟫ • (u : E)‖ ≤ ‖S - T‖ + B * ‖Z‖ + e := by
      rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, q]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add q1 q2)) hpT)
    have q4 : B * h ≤ B * e := mul_le_mul_of_nonneg_left he B0
    have q5 : e ≤ B * e := le_mul_of_one_le_left e0 B1
    rw [e1]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hST' (q3.trans (add_le_add (add_le_add hST' le_rfl) le_rfl)))) gz).trans ?_)
    linarith

section num
variable {K G φ e D : ℝ}

/-- The bound `G = K B⁵`. -/
theorem big (K1 : 1 ≤ K) (B1 : 1 ≤ B) (hG : G = K * B ^ 5) : 1 ≤ G ∧ B ≤ G ∧ B ^ 5 ≤ G ∧ K * B ^ 8 ≤ G ^ 2 ∧ K ≤ G ∧ B * K ≤ G := by
  have K0 : 0 ≤ K := by linarith
  have B0 : 0 ≤ B := by linarith
  have b5 : 1 ≤ B ^ 5 := one_le_pow₀ B1
  have BB : B ≤ B ^ 5 := le_self_pow₀ B1 (by norm_num)
  have B5 : B ^ 5 ≤ K * B ^ 5 := le_mul_of_one_le_left (by positivity) K1
  rw [hG]
  refine ⟨one_le_mul_of_one_le_of_one_le K1 b5, BB.trans B5, B5, ?_, le_mul_of_one_le_right K0 b5, ?_⟩
  · calc K * B ^ 8 ≤ K ^ 2 * B ^ 10 := mul_le_mul (le_self_pow₀ K1 (by norm_num)) (pow_le_pow_right₀ B1 (by norm_num)) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left BB K0

/-- The square of a change `h V + m + r`. -/
theorem d_sq {d V m r : E} (ed : d = h • V + m + r) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hV : ‖V‖ ≤ 6 * G)
    (hm : ‖m‖ ^ 2 ≤ 2 * 10 ^ 7 * (h * G ^ 2)) (hr : ‖r‖ ≤ 4 * 10 ^ 7 * (h * G)) : ‖d‖ ^ 2 ≤ h * (10 ^ 8 * G) ^ 2 := by
  have sqh : ∀ {a : E} {k : ℝ}, ‖a‖ ≤ k * (h * G) → ‖a‖ ^ 2 ≤ k ^ 2 * (h * G ^ 2) := fun {a k} ha => by
    calc ‖a‖ ^ 2 ≤ (k * (h * G)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
      _ = k ^ 2 * (h * (h * G ^ 2)) := by ring
      _ ≤ k ^ 2 * (1 * (h * G ^ 2)) := by gcongr
      _ = _ := by rw [one_mul]
  have a1 : ‖h • V‖ ≤ 6 * (h * G) := by
    rw [norm_smul, Real.norm_of_nonneg h0]; exact (mul_le_mul_of_nonneg_left hV h0).trans (le_of_eq (by ring))
  have a2 := sqh a1
  have a3 := sqh hr
  have a4 : 0 ≤ h * G ^ 2 := by positivity
  rw [ed]
  refine (nsq3 _ _ _).trans ?_
  linarith

/-- The mean velocity of `Z` in terms of the Lyapunov function. -/
theorem V_le {X Z V : E} (K1 : 1 ≤ K) (B0 : 0 ≤ B) (φ0 : 0 ≤ φ) (e0 : 0 ≤ e) (nK : ‖X‖ ^ 2 + ‖Z‖ ^ 2 ≤ φ * K) (G1 : B * K ≤ G)
    (hV : ‖V‖ ≤ 2 * B * (‖X‖ + ‖Z‖ + e)) : ‖V‖ ≤ (√φ + e) * (10 ^ 8 * G) := by
  have K0 : 0 ≤ K := by linarith
  have r2 : φ * K ≤ (√φ * K) ^ 2 := by
    rw [mul_pow, sq_sqrt φ0]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ K1 (by norm_num)) φ0
  have x1 : ‖X‖ ≤ √φ * K := le_of_sq_le_sq (by linarith [sq_nonneg ‖Z‖]) (by positivity)
  have z1 : ‖Z‖ ≤ √φ * K := le_of_sq_le_sq (by linarith [sq_nonneg ‖X‖]) (by positivity)
  have e1 : e ≤ e * K := le_mul_of_one_le_right e0 K1
  have q0 : 0 ≤ √φ + e := by positivity
  have q1 : 0 ≤ e * K := by positivity
  calc ‖V‖ ≤ 2 * B * (‖X‖ + ‖Z‖ + e) := hV
    _ ≤ 2 * B * (2 * ((√φ + e) * K)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4 * ((√φ + e) * (B * K)) := by ring
    _ ≤ 4 * ((√φ + e) * G) := by gcongr
    _ ≤ _ := by have : 0 ≤ (√φ + e) * G := mul_nonneg q0 ((by positivity : 0 ≤ B * K).trans G1)
                linarith

/-- The component along `X` of the part with mean zero. -/
theorem muX_le {x2 y : ℝ} (K1 : 1 ≤ K) (B0 : 0 ≤ B) (φ0 : 0 ≤ φ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (D0 : 0 < D) (x0 : 0 ≤ x2) (x1 : x2 ≤ 1) (nK : x2 ≤ φ * K)
    (he : h ^ 2 + 1 / D ≤ e ^ 2) (G8 : K * B ^ 8 ≤ G ^ 2) (hy : y ≤ 10 ^ 7 * (x2 * (h * (h ^ 2 + 1 / D)) * B ^ 8)) :
    y ≤ h * (h * φ + e ^ 2) * (10 ^ 8 * G) ^ 2 := by
  have i0 : 0 ≤ 1 / D := by positivity
  have a1 : x2 * (h ^ 2 + 1 / D) ≤ K * (h * φ + e ^ 2) := by
    have b1 : x2 * h ^ 2 ≤ φ * K * h := mul_le_mul nK (by nlinarith) (sq_nonneg h) (by positivity)
    have b2 : x2 * (1 / D) ≤ 1 * e ^ 2 := mul_le_mul x1 (by linarith [sq_nonneg h]) i0 zero_le_one
    have b3 : 1 * e ^ 2 ≤ K * e ^ 2 := mul_le_mul_of_nonneg_right K1 (sq_nonneg e)
    linarith
  have q0 : 0 ≤ h * (h * φ + e ^ 2) := by positivity
  calc y ≤ _ := hy
    _ = 10 ^ 7 * (h * (x2 * (h ^ 2 + 1 / D)) * B ^ 8) := by ring
    _ ≤ 10 ^ 7 * (h * (K * (h * φ + e ^ 2)) * B ^ 8) := by gcongr
    _ = 10 ^ 7 * (h * (h * φ + e ^ 2) * (K * B ^ 8)) := by ring
    _ ≤ 10 ^ 7 * (h * (h * φ + e ^ 2) * G ^ 2) := by gcongr
    _ ≤ 10 ^ 16 * (h * (h * φ + e ^ 2) * G ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- `Inc` from bounds by powers of `B`. -/
theorem inc_mk {X Z W V du dZ dX mu mz mx ru rZ rX : E} (K1 : 1 ≤ K) (B1 : 1 ≤ B) (hG : G = K * B ^ 5) (φ0 : 0 ≤ φ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (D2 : 2 ≤ D) (e0 : 0 ≤ e) (he : h ^ 2 + 1 / D ≤ e ^ 2) (nK : ‖X‖ ^ 2 + ‖Z‖ ^ 2 ≤ φ * K) (n1 : ‖X‖ ^ 2 + ‖Z‖ ^ 2 ≤ 1)
    (eU : du = h • W + mu + ru) (eZ : dZ = h • V + mz + rZ) (eX : dX = h • Z + (h / 2) • dZ + mx + rX)
    (v1 : ‖W‖ ≤ 4 * B) (v2 : ‖V‖ ≤ 6 * B) (v3 : ‖V‖ ≤ 2 * B * (‖X‖ + ‖Z‖ + e))
    (m1 : ‖mu‖ ^ 2 ≤ 10 ^ 7 * (h * B ^ 8)) (m2 : ‖mz‖ ^ 2 ≤ 10 ^ 7 * (h * (h ^ 2 + 1 / D) * B ^ 8)) (m3 : ‖mx‖ ^ 2 ≤ 10 ^ 5 * (h ^ 3 * B ^ 8))
    (m4 : ⟪mu, X⟫ ^ 2 ≤ 10 ^ 7 * (‖X‖ ^ 2 * (h * (h ^ 2 + 1 / D)) * B ^ 8))
    (bU : ‖ru‖ ≤ 10 ^ 7 * (h * (h + 1 / D) * B ^ 5)) (bZ : ‖rZ‖ ≤ 2 * 10 ^ 7 * (h * (h + 1 / D) * B ^ 5)) (bX : ‖rX‖ ≤ 10 ^ 5 * (h ^ 2 * B ^ 5)) :
    Inc φ h e (10 ^ 8 * G) X Z W V du dZ dX mu mz mx ru rZ rX := by
  obtain ⟨G1, BG, B5, G8, KG, BKG⟩ := big K1 B1 hG
  have D0 : 0 < D := by linarith
  have B0 : 0 ≤ B := by linarith
  have G0 : 0 ≤ G := by linarith
  have i0 : 0 ≤ 1 / D := by positivity
  have i1 : 1 / D ≤ 1 := by rw [div_le_one D0]; linarith
  have he1 : h ≤ e := le_of_sq_le_sq (by linarith) e0
  have he2 : 1 / D ≤ e := le_of_sq_le_sq (by nlinarith [sq_nonneg h]) e0
  have B8 : B ^ 8 ≤ G ^ 2 := (le_mul_of_one_le_left (by positivity) K1).trans G8
  have w2 : h ^ 2 + 1 / D ≤ 2 := by nlinarith
  have s1 : h * (h + 1 / D) * B ^ 5 ≤ 2 * (h * G) := by
    calc _ ≤ h * 2 * G := by gcongr; linarith
      _ = _ := by ring
  have s2 : h * (h + 1 / D) * B ^ 5 ≤ 2 * (h * e * G) := by
    calc _ ≤ h * (2 * e) * G := by gcongr; linarith
      _ = _ := by ring
  have s3 : 0 ≤ h * e * G := by positivity
  have s4 : h ^ 2 * B ^ 5 ≤ h ^ 2 * G := mul_le_mul_of_nonneg_left B5 (sq_nonneg h)
  have s5 : 0 ≤ h ^ 2 * G := by positivity
  have s6 : h * B ^ 8 ≤ h * G ^ 2 := mul_le_mul_of_nonneg_left B8 h0
  have s7 : h * (h ^ 2 + 1 / D) * B ^ 8 ≤ 2 * (h * G ^ 2) := by
    calc _ ≤ h * 2 * G ^ 2 := by gcongr
      _ = _ := by ring
  have s8 : h * (h ^ 2 + 1 / D) * B ^ 8 ≤ h * e ^ 2 * G ^ 2 := by gcongr
  have s9 : h ^ 3 * B ^ 8 ≤ h ^ 3 * G ^ 2 := by gcongr
  have q0 : 0 ≤ h * G := by positivity
  have q1 : 0 ≤ h * G ^ 2 := by positivity
  have q2 : 0 ≤ h * e ^ 2 * G ^ 2 := by positivity
  have q3 : 0 ≤ h ^ 3 * G ^ 2 := by positivity
  refine ⟨eU, eZ, eX, ?_, ?_, V_le K1 B0 φ0 e0 nK BKG v3, d_sq eU h0 h1 ?_ ?_ ?_, d_sq eZ h0 h1 ?_ ?_ ?_, ?_, ?_,
    muX_le K1 B0 φ0 h0 h1 D0 (sq_nonneg _) (by linarith [sq_nonneg ‖Z‖]) (by linarith [sq_nonneg ‖Z‖]) he G8 m4, ?_, ?_, ?_⟩
  · refine nK.trans (mul_le_mul_of_nonneg_left ?_ φ0)
    calc K ≤ G := KG
      _ ≤ 10 ^ 8 * G := by linarith
      _ ≤ (10 ^ 8 * G) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [mul_pow]; linarith
  · rw [mul_pow]; linarith
  · linarith
  · linarith
  · linarith

end num

/-- **One step has the changes that `LngInc.inc_pow` needs.** Here `l` is the constant of the lower bound for the Lyapunov function `φ`. -/
theorem inc_of (s : Stp γ h Λ c₁ c₂ B p S T x ζ ξ u u₁ u₂ p' dX) {X : E} {φ l e : ℝ} (hx : X = ‖X‖ • x) (l0 : 0 < l) (φ0 : 0 ≤ φ)
    (hφ : l * (‖X‖ ^ 2 + ‖(u : E) - p‖ ^ 2) ≤ φ) (n1 : ‖X‖ ^ 2 + ‖(u : E) - p‖ ^ 2 ≤ 1) (e0 : 0 ≤ e) (he : h ^ 2 + 1 / dd ≤ e ^ 2)
    (hpT : |⟪p, T⟫| ≤ e) (hT : ‖T‖ ≤ B) (hST : ‖S - T‖ ≤ Λ * (‖X‖ + h / 2)) :
    ∃ ru rZ rX : E, Inc φ h e (10 ^ 8 * ((1 + 1 / l) * B ^ 5)) X ((u : E) - p) (dirV γ (u : E) S) (difV γ ((u : E) - p) (u : E) S T)
      ((u₂ : E) - u) (((u₂ : E) - p') - ((u : E) - p)) dX (mU γ h c₁ c₂ S (u : E) (u₁ : E) ζ ξ) (mZ γ h c₁ c₂ S (u : E) (u₁ : E) ζ ξ)
      (mX γ h c₂ (u₁ : E) ξ) ru rZ rX := by
  obtain ⟨ru, rZ, rX, eU, eZ, eX, bU, bZ, bX⟩ := rem_ex s
  obtain ⟨m1, m2, m3, m4⟩ := m_le s hx
  have he1 : h ≤ e := le_of_sq_le_sq (by have : 0 ≤ 1 / dd := by positivity
                                         linarith) e0
  obtain ⟨v1, v2, v3⟩ := vel_le s n1 e0 he1 hpT hT hST
  have K1 : 1 ≤ 1 + 1 / l := by have : 0 ≤ 1 / l := by positivity
                                linarith
  have nK : ‖X‖ ^ 2 + ‖(u : E) - p‖ ^ 2 ≤ φ * (1 + 1 / l) := by
    have a : ‖X‖ ^ 2 + ‖(u : E) - p‖ ^ 2 ≤ φ * (1 / l) := by rw [mul_one_div, le_div_iff₀ l0]; linarith
    linarith
  exact ⟨ru, rZ, rX, inc_mk K1 s.B1 rfl φ0 s.h0 s.h1 s.D2 e0 he nK n1 eU eZ eX v1 v2 v3 m1 m2 m3 m4 bU bZ bX⟩

end RTS.LngStp
