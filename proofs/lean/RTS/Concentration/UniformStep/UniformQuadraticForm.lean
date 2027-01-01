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

end RTS.DstarQuad
