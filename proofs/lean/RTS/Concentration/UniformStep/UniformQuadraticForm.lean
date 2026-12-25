import RTS.Concentration.LimitMap.CircularOrbitContraction
import RTS.Concentration.UniformStep.NearConstantVariables

/-!
# Contraction in one quadratic form for all refresh rates, and powers of the form (`lem:unif-local`, used for `thm:uniform`)
-/

open MeasureTheory Real

namespace RTS.DstarQuad

open LyapunovStep LocalContraction DstarNear

/-- The quadratic form. -/
noncomputable def qf (θ a b : ℝ) : ℝ := a ^ 2 / 2 + b ^ 2 + θ * (a * b)

theorem qf_ge {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (a b : ℝ) : (a ^ 2 + b ^ 2) / 4 ≤ qf θ a b := by
  unfold qf; nlinarith [mul_nonneg h0 (sq_nonneg (a + b)),
      mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

theorem qf_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (a b : ℝ) : qf θ a b ≤ 2 * (a ^ 2 + b ^ 2) := by
  unfold qf; nlinarith [mul_nonneg h0 (sq_nonneg (a - b)),
      mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

theorem qf_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (a b : ℝ) : 0 ≤ qf θ a b :=
  le_trans (by positivity) (qf_ge h0 h1 a b)

/-- One step along the linear field, perturbed by `η`. -/
theorem qf_step {γn G γ θ h k u v η₁ η₂ : ℝ} (hγ : 0 < γn) (g1 : γn ≤ γ) (g2 : γ ≤ G) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 2)
    (θ2 : θ * (2 + G ^ 2 / 2) ≤ γn) (h0 : 0 ≤ h) (k0 : 0 ≤ k) (k1 : k ≤ 1)
    (b1 : |η₁| ≤ k * (|u| + |v|)) (b2 : |η₂| ≤ k * (|u| + |v|)) :
    qf θ (u + h * (2 * v + η₁)) (v + h * (-u - γ * v + η₂)) ≤ qf θ u v - h * (θ / 2) * (u ^ 2 + v ^ 2) +
      h * (8 * k + 8 * (G + 4) ^ 2 * h) * (u ^ 2 + v ^ 2) := by
  have G0 : 0 < G := by linarith
  have γ0 : 0 < γ := by linarith
  have u0 := abs_nonneg u
  have v0 := abs_nonneg v
  have s2 : (|u| + |v|) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
    rw [← sq_abs u, ← sq_abs v]; nlinarith [sq_nonneg (|u| - |v|)]
  obtain ⟨s, hs⟩ : ∃ s, s = |u| + |v| := ⟨_, rfl⟩
  rw [← hs] at b1 b2 s2
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have pr : ∀ x y, |x| ≤ s → |y| ≤ k * s → x * y ≤ k * s ^ 2 := fun x y hx hy =>
    calc x * y ≤ |x| * |y| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ s * (k * s) := mul_le_mul hx hy (abs_nonneg _) s0
      _ = _ := by ring
  have us : |u| ≤ s := by linarith
  have vs : |v| ≤ s := by linarith
  have ks : k * s ≤ s := by nlinarith
  have ks2 : 0 ≤ k * s ^ 2 := by positivity
  have t1 : |2 * v + η₁| ≤ (G + 4) * s := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]; nlinarith [mul_nonneg G0.le s0]
  have t2 : |-u - γ * v + η₂| ≤ (G + 4) * s := by
    refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_sub _ _) le_rfl) ?_)
    rw [abs_neg, abs_mul, abs_of_pos γ0]
    have := mul_le_mul g2 vs v0 G0.le
    linarith
  have q1 := pow_le_pow_left₀ (abs_nonneg _) t1 2
  have q2 := pow_le_pow_left₀ (abs_nonneg _) t2 2
  rw [sq_abs] at q1 q2
  have id : qf θ (u + h * (2 * v + η₁)) (v + h * (-u - γ * v + η₂)) = qf θ u v +
      h * (-(2 * γ - 2 * θ) * v ^ 2 - θ * u ^ 2 - θ * γ * (u * v)) +
      h * (u * η₁ + 2 * (v * η₂) + θ * (u * η₂ + v * η₁)) + h ^ 2 * qf θ (2 * v + η₁) (-u - γ * v + η₂) := by
    simp only [qf]; ring
  have main : -(2 * γ - 2 * θ) * v ^ 2 - θ * u ^ 2 - θ * γ * (u * v) ≤ -(θ / 2) * (u ^ 2 + v ^ 2) := by
    have h1 : θ * γ ^ 2 ≤ θ * G ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ γ0.le g2 2) θ0
    have h2 : 0 ≤ θ / 2 * (u + γ * v) ^ 2 := by positivity
    have h3 : θ ≤ γn / 2 := by nlinarith [mul_nonneg θ0 (sq_nonneg G)]
    have h4 : 0 ≤ (2 * γ - 2 * θ - θ * γ ^ 2 / 2 - θ / 2) * v ^ 2 := mul_nonneg (by linarith) (sq_nonneg v)
    nlinarith
  have w1 : u * η₁ + 2 * (v * η₂) + θ * (u * η₂ + v * η₁) ≤ 8 * k * (u ^ 2 + v ^ 2) := by
    have c1 := pr u η₁ us b1
    have c2 := pr v η₂ vs b2
    have c3 := mul_le_mul_of_nonneg_left (add_le_add (pr u η₂ us b2) (pr v η₁ vs b1)) θ0
    have c4 := mul_le_mul_of_nonneg_right θ1 ks2
    have c5 := mul_le_mul_of_nonneg_left s2 k0
    linarith
  have w2 : qf θ (2 * v + η₁) (-u - γ * v + η₂) ≤ 8 * (G + 4) ^ 2 * (u ^ 2 + v ^ 2) := by
    have h1 := qf_le θ0 θ1 (2 * v + η₁) (-u - γ * v + η₂)
    have h2 := mul_le_mul_of_nonneg_left s2 (sq_nonneg (G + 4))
    linarith
  have m1 := mul_le_mul_of_nonneg_left main h0
  have m2 := mul_le_mul_of_nonneg_left w1 h0
  have m3 := mul_le_mul_of_nonneg_left w2 (sq_nonneg h)
  rw [id]; linarith

/-- The weight of the cross term. -/
noncomputable def th (γn Γ : ℝ) : ℝ := min (1 / 2) (γn / (2 + (γn + Γ) ^ 2 / 2))

theorem th_spec {γn Γ : ℝ} (hγ : 0 < γn) : 0 < th γn Γ ∧ th γn Γ ≤ 1 / 2 ∧ th γn Γ * (2 + (γn + Γ) ^ 2 / 2) ≤ γn := by
  refine ⟨by unfold th; positivity, min_le_left _ _, ?_⟩
  calc _ ≤ γn / (2 + (γn + Γ) ^ 2 / 2) * (2 + (γn + Γ) ^ 2 / 2) := by unfold th; gcongr; exact min_le_right _ _
    _ = γn := by field_simp

/-- A fixed point `(Rs h, 0)` for every refresh factor, and contraction of one quadratic form for all refresh rates in
`[0, Γ]`. -/
theorem local_map {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ (r c h₁ C : ℝ) (Rs : ℝ → ℝ), 0 < r ∧ r ≤ 1 ∧ 0 < c ∧ 0 < h₁ ∧
    h₁ ≤ 1 ∧ c * h₁ ≤ 1 ∧ 0 ≤ C ∧ C * h₁ ≤ r ∧ ∀ h, 0 < h → h ≤ h₁ → |Rs h - 1| ≤ C * h ∧ F1 h (2 * γn * h) (Rs h) 0 = Rs h ∧
      (∀ ρ, F2 h (2 * γn * h) ρ (Rs h) 0 = 0) ∧ ∀ g R Q : ℝ, 0 ≤ g → g ≤ Γ → |R - 1| ≤ r → |Q| ≤ r →
        qf (th γn Γ) (F1 h (2 * γn * h) R Q - Rs h) (F2 h (2 * γn * h) (1 - g * h) R Q) ≤
          (1 - c * h) * qf (th γn Γ) (R - Rs h) Q := by
  obtain ⟨t0, t0p, t01, C, C0, key⟩ := KK_bounds hγ
  obtain ⟨_, _, h6, h60, _, _, C₁, C10, H⟩ := local_contraction hγ le_rfl
  obtain ⟨θ0, θ1, θ2⟩ := th_spec (Γ := Γ) hγ
  obtain ⟨B, hB⟩ : ∃ B, B = C + (1 + Γ) * (1 + γn + C) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 8 * B + 8 * (γn + Γ + 4) ^ 2 := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  generalize th γn Γ = θ at *
  obtain ⟨r, r0, r1, r2, r3⟩ : ∃ r, 0 < r ∧ r ≤ t0 ∧ B * r ≤ 1 ∧ M * r ≤ θ / 4 := by
    refine ⟨min t0 (min (1 / B) (θ / (4 * M))), by positivity, min_le_left _ _, ?_, ?_⟩
    · calc B * _ ≤ B * (1 / B) := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
        _ = 1 := by field_simp
    · calc M * _ ≤ M * (θ / (4 * M)) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = θ / 4 := by field_simp
  obtain ⟨h₁, hh⟩ : ∃ h₁, h₁ = min h6 (min r (r / (C₁ + 1))) := ⟨_, rfl⟩
  have p0 : 0 < h₁ := by rw [hh]; positivity
  have p1 : h₁ ≤ h6 := by rw [hh]; exact min_le_left _ _
  have p2 : h₁ ≤ r := by rw [hh]; exact (min_le_right _ _).trans (min_le_left _ _)
  have p3 : C₁ * h₁ ≤ r := by
    have : h₁ ≤ r / (C₁ + 1) := by rw [hh]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have r1' : r ≤ 1 := r1.trans t01
  have ex : ∀ h, ∃ Rs, 0 < h → h ≤ h₁ → |Rs - 1| ≤ C₁ * h ∧ F1 h (2 * γn * h) Rs 0 = Rs ∧
      F2 h (2 * γn * h) (1 - 0 * h) Rs 0 = 0 := fun h => by
    by_cases hh : 0 < h ∧ h ≤ h₁
    · obtain ⟨Rs, hR⟩ := (H h hh.1 (hh.2.trans p1)).1
      exact ⟨Rs, fun _ _ => hR⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ hh⟩
  choose Rs hRs using ex
  refine ⟨r, θ / 8, h₁, C₁, Rs, r0, r1', by positivity, p0, p2.trans r1', by nlinarith, C10, p3, fun h h0 hh' => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hRs h h0 hh'
  have a4 : ∀ ρ, F2 h (2 * γn * h) ρ (Rs h) 0 = 0 := fun ρ => by
    simp only [F2] at a3 ⊢
    rw [zero_mul, sub_zero, one_mul] at a3
    rw [a3, mul_zero]
  refine ⟨a1, a2, a4, fun g R Q g0 g1 hR hQ => ?_⟩
  have hhr : h ≤ r := hh'.trans p2
  have hRr : |Rs h - 1| ≤ r := a1.trans ((mul_le_mul_of_nonneg_left hh' C10).trans p3)
  have K := (key r h R Q (Rs h) 0 r0 r1 h0 hhr hR hQ hRr (by simpa using r0.le)).2
  have f1 : F1 h (2 * γn * h) R Q - Rs h = F1 h (2 * γn * h) R Q - F1 h (2 * γn * h) (Rs h) 0 := by rw [a2]
  have f2 : F2 h (2 * γn * h) (1 - g * h) R Q =
      F2 h (2 * γn * h) (1 - g * h) R Q - F2 h (2 * γn * h) (1 - g * h) (Rs h) 0 := by rw [a4, sub_zero]
  rw [sub_zero] at K
  obtain ⟨u, hu⟩ : ∃ u, u = R - Rs h := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = KK γn h R Q - KK γn h (Rs h) 0 - (u + γn * Q) := ⟨_, rfl⟩
  rw [← hu, ← hη] at K
  obtain ⟨s, hs⟩ : ∃ s, s = |u| + |Q| := ⟨_, rfl⟩
  rw [← hs] at K
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have us : |u| ≤ s := by linarith [abs_nonneg Q]
  have vs : |Q| ≤ s := by linarith [abs_nonneg u]
  have dK : |u + γn * Q + η| ≤ (1 + γn + C) * s := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) K).trans ?_)
    rw [abs_mul, abs_of_pos hγ]
    have h1 := mul_le_mul_of_nonneg_left vs hγ.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r1' C0) s0
    linarith
  have b1 : |-(h * (u + γn * Q + η))| ≤ B * r * (|u| + |Q|) := by
    rw [abs_neg, abs_mul, abs_of_pos h0, ← hs]
    have h1 := mul_le_mul hhr dK (abs_nonneg _) r0.le
    have h2 : 0 ≤ (C + Γ * (1 + γn + C)) * r * s := by positivity
    rw [hB]; linarith
  have b2 : |-η + g * (h * (u + γn * Q + η))| ≤ B * r * (|u| + |Q|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos h0, abs_of_nonneg g0, ← hs]
    have h1 := mul_le_mul g1 (mul_le_mul hhr dK (abs_nonneg _) r0.le) (by positivity) hΓ
    have h2 : 0 ≤ (1 + γn + C) * r * s := by positivity
    rw [hB]; linarith
  have E := qf_step (γ := γn + g) (G := γn + Γ) hγ (by linarith) (by linarith) θ0.le θ1 θ2 h0.le
    (by positivity : 0 ≤ B * r) r2 b1 b2
  have hq := qf_le θ0.le θ1 u Q
  have e1 : F1 h (2 * γn * h) R Q - F1 h (2 * γn * h) (Rs h) 0 = u + h * (2 * Q + -(h * (u + γn * Q + η))) := by
    rw [F1_eq, F1_eq, hη, hu]; ring
  have e2 : F2 h (2 * γn * h) (1 - g * h) R Q - F2 h (2 * γn * h) (1 - g * h) (Rs h) 0 =
      Q + h * (-u - (γn + g) * Q + (-η + g * (h * (u + γn * Q + η)))) := by
    rw [F2_eq, F2_eq, hη, hu]; ring
  rw [f1, f2, e1, e2, ← hu]
  refine E.trans ?_
  have n0 : 0 ≤ u ^ 2 + Q ^ 2 := by positivity
  have small : 8 * (B * r) + 8 * (γn + Γ + 4) ^ 2 * h ≤ θ / 4 := by
    have := mul_le_mul_of_nonneg_left hhr (by positivity : 0 ≤ 8 * (γn + Γ + 4) ^ 2)
    rw [hM] at r3; linarith
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small h0.le) n0
  have h2 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ θ / 8 * h)
  linarith

/-! ### Powers -/

theorem pow_expand (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A B D : ℝ, 0 ≤ A → 0 ≤ D → B ^ 2 ≤ 4 * (A * D) →
    (A + B + D) ^ (k + 1) ≤ A ^ (k + 1) + (k + 1) * (A ^ k * B) + C * (D * A ^ k + D ^ (k + 1)) := by
  induction k with
  | zero => exact ⟨1, zero_le_one, fun A B D hA hD _ => by simp; linarith⟩
  | succ k ih =>
    obtain ⟨C, C0, H⟩ := ih
    refine ⟨4 * (k + 1) + 1 + 2 * (k + 1) + 6 * C, by positivity, fun A B D hA hD hB => ?_⟩
    have aB : |B| ≤ A + D := by
      refine abs_le_of_sq_le_sq (hB.trans ?_) (by positivity)
      nlinarith [sq_nonneg (A - D)]
    have bb := abs_le.mp aB
    have s0 : 0 ≤ A + B + D := by linarith
    have s1 : A + B + D ≤ 2 * (A + D) := by linarith
    have Ak : 0 ≤ A ^ k := by positivity
    have Dk : 0 ≤ D ^ k := by positivity
    have yg : D * D * A ^ k ≤ D * A ^ (k + 1) + D ^ (k + 1 + 1) := by
      rcases le_total D A with h | h
      · have : D * D * A ^ k ≤ D * A * A ^ k := by gcongr
        have : 0 ≤ D ^ (k + 1 + 1) := by positivity
        rw [pow_succ A k]; linarith
      · have h1 : A ^ k ≤ D ^ k := pow_le_pow_left₀ hA h k
        have : D * D * A ^ k ≤ D * D * D ^ k := by gcongr
        have : 0 ≤ D * A ^ (k + 1) := by positivity
        have e : D ^ (k + 1 + 1) = D * D * D ^ k := by ring
        linarith
    have yg2 : A * D ^ (k + 1) ≤ D * A ^ (k + 1) + D ^ (k + 1 + 1) := by
      rcases le_total D A with h | h
      · have h1 : D ^ k ≤ A ^ k := pow_le_pow_left₀ hD h k
        have : A * (D ^ k * D) ≤ A * (A ^ k * D) := by gcongr
        have : 0 ≤ D ^ (k + 1 + 1) := by positivity
        rw [pow_succ D k, pow_succ A k]; linarith
      · have : A * D ^ (k + 1) ≤ D * D ^ (k + 1) := by gcongr
        have : 0 ≤ D * A ^ (k + 1) := by positivity
        rw [pow_succ D (k + 1)]; linarith
    calc (A + B + D) ^ (k + 1 + 1) = (A + B + D) * (A + B + D) ^ (k + 1) := by ring
      _ ≤ (A + B + D) * (A ^ (k + 1) + (k + 1) * (A ^ k * B) + C * (D * A ^ k + D ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left (H A B D hA hD hB) s0
      _ = A ^ (k + 1 + 1) + (k + 1 + 1) * (A ^ (k + 1) * B) + (k + 1) * (A ^ k * B ^ 2) + D * A ^ (k + 1) +
          (k + 1) * (A ^ k * D * B) + C * ((A + B + D) * (D * A ^ k + D ^ (k + 1))) := by ring
      _ ≤ A ^ (k + 1 + 1) + (k + 1 + 1) * (A ^ (k + 1) * B) + (k + 1) * (4 * (D * A ^ (k + 1))) + D * A ^ (k + 1) +
          (k + 1) * (2 * (D * A ^ (k + 1) + D ^ (k + 1 + 1))) + C * (6 * (D * A ^ (k + 1) + D ^ (k + 1 + 1))) := by
        have t1 : A ^ k * B ^ 2 ≤ 4 * (D * A ^ (k + 1)) := by
          calc A ^ k * B ^ 2 ≤ A ^ k * (4 * (A * D)) := by gcongr
            _ = _ := by ring
        have t2 : A ^ k * D * B ≤ 2 * (D * A ^ (k + 1) + D ^ (k + 1 + 1)) := by
          have h1 : A ^ k * D * B ≤ A ^ k * D * (A + D) := mul_le_mul_of_nonneg_left bb.2 (by positivity)
          have h2 : A ^ k * D * (A + D) = D * A ^ (k + 1) + D * D * A ^ k := by ring
          have : 0 ≤ D ^ (k + 1 + 1) := by positivity
          linarith
        have t3 : (A + B + D) * (D * A ^ k + D ^ (k + 1)) ≤ 6 * (D * A ^ (k + 1) + D ^ (k + 1 + 1)) := by
          have h1 : (A + B + D) * (D * A ^ k + D ^ (k + 1)) ≤ 2 * (A + D) * (D * A ^ k + D ^ (k + 1)) :=
            mul_le_mul_of_nonneg_right s1 (by positivity)
          have h2 : 2 * (A + D) * (D * A ^ k + D ^ (k + 1)) =
              2 * (D * A ^ (k + 1) + A * D ^ (k + 1) + D * D * A ^ k + D ^ (k + 1 + 1)) := by ring
          linarith
        have k0 : (0 : ℝ) ≤ k + 1 := by positivity
        have := mul_le_mul_of_nonneg_left t1 k0
        have := mul_le_mul_of_nonneg_left t2 k0
        have := mul_le_mul_of_nonneg_left t3 C0
        linarith
      _ ≤ _ := by
        have : 0 ≤ D ^ (k + 1 + 1) := by positivity
        have : 0 ≤ D * A ^ (k + 1) := by positivity
        have : 0 ≤ (4 * ((k : ℝ) + 1) + 1) * D ^ (k + 1 + 1) := by positivity
        push_cast; linarith

/-- Moments of the quadratic form of two variables that are near `x` and `y`. -/
theorem near_qf {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 2) (K K' : ℕ → ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (f g : Ω → ℝ) (x y ε : ℝ), 0 ≤ ε → |x| ≤ 1 → |y| ≤ 1 →
      Near P ε K f x → Near P ε K' g y →
        ∫ ω, qf θ (f ω) (g ω) ^ (k + 1) ∂P ≤ qf θ x y ^ (k + 1) + C * (ε * qf θ x y ^ k + ε ^ (k + 1)) := by
  obtain ⟨C, C0, H⟩ := pow_expand k
  obtain ⟨L, hL⟩ : ∃ L, L = 5 * (|K 0| + |K' 0|) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 2 * (|K 1| + |K' 1|) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 4 ^ (k + 1) * (|K (k + 1)| + |K' (k + 1)|) := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have T0 : 0 ≤ T := by rw [hT]; positivity
  refine ⟨(k + 1) * L + C * S + C * T, by positivity, fun Ω _ P _ f g x y ε ε0 hx hy hf hg => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = qf θ x y := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact qf_nonneg θ0 θ1 x y
  rw [← hA]
  obtain ⟨B, hB⟩ : ∃ B : Ω → ℝ, B = fun ω => (x + θ * y) * (f ω - x) + (2 * y + θ * x) * (g ω - y) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Ω → ℝ, D = fun ω => qf θ (f ω - x) (g ω - y) := ⟨_, rfl⟩
  have D0 : ∀ ω, 0 ≤ D ω := fun ω => by rw [hD]; exact qf_nonneg θ0 θ1 _ _
  have e : ∀ ω, qf θ (f ω) (g ω) = A + B ω + D ω := fun ω => by rw [hA, hB, hD]; simp only [qf]; ring
  have cs : ∀ ω, B ω ^ 2 ≤ 4 * (A * D ω) := fun ω => by
    have h1 : 4 * (A * D ω) - B ω ^ 2 = (2 - θ ^ 2) * (x * (g ω - y) - y * (f ω - x)) ^ 2 := by
      rw [hA, hB, hD]; simp only [qf]; ring
    have h2 : 0 ≤ (2 - θ ^ 2) * (x * (g ω - y) - y * (f ω - x)) ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
    linarith
  have mf := hf.meas
  have mg := hg.meas
  have mD : Measurable D := by rw [hD]; unfold qf; fun_prop
  have mB : Measurable B := by rw [hB]; fun_prop
  obtain ⟨b₁, hb1⟩ := bdd_pow (a := x) hf.bdd 1
  obtain ⟨b₂, hb2⟩ := bdd_pow (a := y) hg.bdd 1
  simp only [pow_one] at hb1 hb2
  have bD : ∃ b, ∀ ω, |D ω| ≤ b := by
    refine ⟨2 * (b₁ ^ 2 + b₂ ^ 2), fun ω => ?_⟩
    rw [abs_of_nonneg (D0 ω)]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hb1 ω) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hb2 ω) 2
    rw [sq_abs] at h1 h2
    rw [hD]; exact (qf_le θ0 θ1 _ _).trans (by linarith)
  have pw : ∀ {φ : Ω → ℝ}, (∃ b, ∀ ω, |φ ω| ≤ b) → ∀ j, ∃ b, ∀ ω, |φ ω ^ j| ≤ b := fun {φ} h j => by
    obtain ⟨b, hb⟩ := h
    exact ⟨b ^ j, fun ω => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) j⟩
  have i1 : Integrable (fun ω => f ω - x) P := hf.integrable.sub (integrable_const _)
  have i2 : Integrable (fun ω => g ω - y) P := hg.integrable.sub (integrable_const _)
  have i1' : Integrable (fun ω => (x + θ * y) * (f ω - x)) P := i1.const_mul _
  have i2' : Integrable (fun ω => (2 * y + θ * x) * (g ω - y)) P := i2.const_mul _
  have iB : Integrable B P := by rw [hB]; exact i1'.add i2'
  have iD : Integrable D P := integrable_bdd mD bD
  have iDk : Integrable (fun ω => D ω ^ (k + 1)) P := integrable_bdd (mD.pow_const _) (pw bD _)
  have j1 : Integrable (fun ω => (k + 1) * (A ^ k * B ω)) P := (iB.const_mul _).const_mul _
  have j2 : Integrable (fun ω => D ω * A ^ k + D ω ^ (k + 1)) P := (iD.mul_const _).add iDk
  have j3 : Integrable (fun ω => C * (D ω * A ^ k + D ω ^ (k + 1))) P := j2.const_mul _
  have j4 : Integrable (fun ω => A ^ (k + 1) + (k + 1) * (A ^ k * B ω)) P := (integrable_const _).add j1
  have mB' : ∫ ω, B ω ∂P ≤ L * ε := by
    have hB' : ∫ ω, B ω ∂P = (x + θ * y) * (∫ ω, f ω ∂P - x) + (2 * y + θ * x) * (∫ ω, g ω ∂P - y) := by
      rw [hB, integral_add i1' i2', integral_const_mul, integral_const_mul, integral_sub hf.integrable (integrable_const _),
        integral_sub hg.integrable (integrable_const _)]; simp
    have c1 : |x + θ * y| ≤ 5 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg θ0]; nlinarith [abs_nonneg y]
    have c2 : |2 * y + θ * x| ≤ 5 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg θ0, abs_two]; nlinarith [abs_nonneg x]
    have d1 : |∫ ω, f ω ∂P - x| ≤ |K 0| * ε := hf.mean.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
    have d2 : |∫ ω, g ω ∂P - y| ≤ |K' 0| * ε := hg.mean.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
    have u1 := mul_le_mul c1 d1 (abs_nonneg _) (by norm_num)
    have u2 := mul_le_mul c2 d2 (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at u1 u2
    rw [hB', hL]
    linarith [le_abs_self ((x + θ * y) * (∫ ω, f ω ∂P - x)), le_abs_self ((2 * y + θ * x) * (∫ ω, g ω ∂P - y))]
  have mD' : ∫ ω, D ω ∂P ≤ S * ε := by
    have q1 := hf.integrable_pow 2
    have q2 := hg.integrable_pow 2
    calc ∫ ω, D ω ∂P ≤ ∫ ω, 2 * ((f ω - x) ^ 2 + (g ω - y) ^ 2) ∂P :=
          integral_mono iD ((q1.add q2).const_mul _) fun ω => by rw [hD]; exact qf_le θ0 θ1 _ _
      _ = 2 * (∫ ω, (f ω - x) ^ 2 ∂P + ∫ ω, (g ω - y) ^ 2 ∂P) := by rw [integral_const_mul, integral_add q1 q2]
      _ ≤ 2 * (|K 1| * ε + |K' 1| * ε) := by
          gcongr
          · exact hf.sq_le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
          · exact hg.sq_le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
      _ = _ := by rw [hS]; ring
  have mDk : ∫ ω, D ω ^ (k + 1) ∂P ≤ T * ε ^ (k + 1) := by
    have q1 := hf.integrable_pow (2 * (k + 1))
    have q2 := hg.integrable_pow (2 * (k + 1))
    have εk : 0 ≤ ε ^ (k + 1) := by positivity
    calc ∫ ω, D ω ^ (k + 1) ∂P ≤ ∫ ω, 4 ^ (k + 1) * ((f ω - x) ^ (2 * (k + 1)) + (g ω - y) ^ (2 * (k + 1))) ∂P := by
          refine integral_mono iDk ((q1.add q2).const_mul _) fun ω => ?_
          have h1 : D ω ≤ 2 * ((f ω - x) ^ 2 + (g ω - y) ^ 2) := by rw [hD]; exact qf_le θ0 θ1 _ _
          have p1 : 0 ≤ (f ω - x) ^ 2 := sq_nonneg _
          have p2 : 0 ≤ (g ω - y) ^ 2 := sq_nonneg _
          simp only [pow_mul]
          refine (pow_le_pow_left₀ (D0 ω) h1 (k + 1)).trans ?_
          generalize (f ω - x) ^ 2 = a at *
          generalize (g ω - y) ^ 2 = b at *
          rcases le_total a b with h | h
          · calc (2 * (a + b)) ^ (k + 1) ≤ (4 * b) ^ (k + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
              _ = 4 ^ (k + 1) * b ^ (k + 1) := mul_pow _ _ _
              _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
          · calc (2 * (a + b)) ^ (k + 1) ≤ (4 * a) ^ (k + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
              _ = 4 ^ (k + 1) * a ^ (k + 1) := mul_pow _ _ _
              _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
      _ = 4 ^ (k + 1) * (∫ ω, (f ω - x) ^ (2 * (k + 1)) ∂P + ∫ ω, (g ω - y) ^ (2 * (k + 1)) ∂P) := by
          rw [integral_const_mul, integral_add q1 q2]
      _ ≤ 4 ^ (k + 1) * (|K (k + 1)| * ε ^ (k + 1) + |K' (k + 1)| * ε ^ (k + 1)) := by
          gcongr
          · exact (hf.mom _ (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) εk)
          · exact (hg.mom _ (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) εk)
      _ = _ := by rw [hT]; ring
  have Ak : 0 ≤ A ^ k := by positivity
  calc ∫ ω, qf θ (f ω) (g ω) ^ (k + 1) ∂P ≤
        ∫ ω, (A ^ (k + 1) + (k + 1) * (A ^ k * B ω) + C * (D ω * A ^ k + D ω ^ (k + 1))) ∂P := by
        refine integral_mono (integrable_bdd ?_ ?_) (j4.add j3) fun ω => ?_
        · unfold qf; fun_prop
        · refine pw ?_ _
          obtain ⟨c₁, hc1⟩ := hf.bdd
          obtain ⟨c₂, hc2⟩ := hg.bdd
          refine ⟨2 * (c₁ ^ 2 + c₂ ^ 2), fun ω => ?_⟩
          rw [abs_of_nonneg (qf_nonneg θ0 θ1 _ _)]
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hc1 ω) 2
          have h2 := pow_le_pow_left₀ (abs_nonneg _) (hc2 ω) 2
          rw [sq_abs] at h1 h2
          exact (qf_le θ0 θ1 _ _).trans (by linarith)
        · simp only [e]; exact H A (B ω) (D ω) A0 (D0 ω) (cs ω)
    _ = A ^ (k + 1) + (k + 1) * (A ^ k * ∫ ω, B ω ∂P) + C * ((∫ ω, D ω ∂P) * A ^ k + ∫ ω, D ω ^ (k + 1) ∂P) := by
        rw [integral_add j4 j3, integral_add (integrable_const _) j1, integral_const_mul, integral_const_mul, integral_const_mul,
          integral_add (iD.mul_const _) iDk, integral_mul_const]; simp
    _ ≤ A ^ (k + 1) + (k + 1) * (A ^ k * (L * ε)) + C * (S * ε * A ^ k + T * ε ^ (k + 1)) := by gcongr
    _ ≤ _ := by
        have εk : 0 ≤ ε ^ (k + 1) := by positivity
        have h1 : 0 ≤ ((k + 1) * L + C * S) * ε ^ (k + 1) := by positivity
        have h2 : 0 ≤ C * T * (ε * A ^ k) := by positivity
        linarith

end RTS.DstarQuad
