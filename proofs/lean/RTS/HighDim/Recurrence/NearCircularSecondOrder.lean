import Mathlib

/-!
# Second-order perturbation near the circular orbit (paper: `res:recurrence`)

`y' = 2Q`, `Q' = 1 - (1+ν)(h(y) - k(y) Q²)` is the radial motion of a radial target in orbital units, `y` the deviation of
`|x|²/D` from its typical value and `ν = 1/(D-1)`. The linear motion has the frequency `w`. `stay`: for a start of size `A`
and `ν ≤ A²` the motion keeps the size `C A` on a bounded time interval. `LargeReturn.returns` compares it with the linear
motion.
-/

open Real Set

namespace RTS.LargeCenter

/-- The expansion of the coefficients at the circular orbit. -/
structure Loc (h k : ℝ → ℝ) (w b₂ k₀ C₃ r₀ : ℝ) : Prop where
  hw : 0 < w
  hr : 0 < r₀
  hC : 0 ≤ C₃
  h1 : ∀ y, |y| ≤ r₀ → |h y - 1 - w ^ 2 / 2 * y - b₂ * y ^ 2| ≤ C₃ * |y| ^ 3
  k1 : ∀ y, |y| ≤ r₀ → |k y - k₀| ≤ C₃ * |y|

/-- The radial motion in orbital units. -/
structure Sol (h k : ℝ → ℝ) (ν : ℝ) (y Q : ℝ → ℝ) : Prop where
  dy : ∀ θ, HasDerivAt y (2 * Q θ) θ
  dQ : ∀ θ, HasDerivAt Q (1 - (1 + ν) * (h (y θ) - k (y θ) * Q θ ^ 2)) θ

variable {h k : ℝ → ℝ} {w b₂ k₀ C₃ r₀ : ℝ}

/-- The nonlinear part of `Q'`. -/
noncomputable def nl (h k : ℝ → ℝ) (w ν y Q : ℝ) : ℝ := 1 - (1 + ν) * (h y - k y * Q ^ 2) + w ^ 2 / 2 * y

/-- The quadratic part of `Q'`. -/
def n2 (b₂ k₀ ν y Q : ℝ) : ℝ := -(b₂ * y ^ 2) + k₀ * Q ^ 2 - ν

theorem nl_bound (H : Loc h k w b₂ k₀ C₃ r₀) {a ν y Q : ℝ} (ha : 0 ≤ a) (a1 : a ≤ 1) (ar : a ≤ r₀) (hν : 0 ≤ ν) (hν' : ν ≤ a ^ 2)
    (hy : |y| ≤ a) (hQ : |Q| ≤ a) :
    |nl h k w ν y Q - n2 b₂ k₀ ν y Q| ≤ (4 * C₃ + w ^ 2 / 2 + |b₂| + |k₀|) * a ^ 3 ∧
      |nl h k w ν y Q| ≤ (4 * C₃ + w ^ 2 / 2 + 2 * |b₂| + 2 * |k₀| + 1) * a ^ 2 := by
  have hC := H.hC
  have h1 := H.h1 y (hy.trans ar)
  have k1 := H.k1 y (hy.trans ar)
  have a2 : a ^ 2 ≤ a := by nlinarith
  have a3 : a ^ 3 ≤ a ^ 2 := by nlinarith [sq_nonneg a]
  have a4 : a ^ 4 ≤ a ^ 3 := by nlinarith [pow_nonneg ha 3]
  have y2 : y ^ 2 ≤ a ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have q2 : Q ^ 2 ≤ a ^ 2 := by rw [← sq_abs Q]; exact pow_le_pow_left₀ (abs_nonneg _) hQ 2
  have y3 : |y| ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hy 3
  have t1 : |h y - 1 - w ^ 2 / 2 * y - b₂ * y ^ 2| ≤ C₃ * a ^ 3 := h1.trans (mul_le_mul_of_nonneg_left y3 hC)
  have t2 : |k y - k₀| ≤ C₃ * a := k1.trans (mul_le_mul_of_nonneg_left hy hC)
  have hh : |h y - 1| ≤ (w ^ 2 / 2 + |b₂| + C₃) * a := by
    have e : h y - 1 = (h y - 1 - w ^ 2 / 2 * y - b₂ * y ^ 2) + (w ^ 2 / 2 * y + b₂ * y ^ 2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have u1 : |w ^ 2 / 2 * y + b₂ * y ^ 2| ≤ w ^ 2 / 2 * a + |b₂| * a := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ w ^ 2 / 2)]; gcongr
      · rw [abs_mul, abs_of_nonneg (sq_nonneg y)]; exact mul_le_mul_of_nonneg_left (y2.trans a2) (abs_nonneg _)
    have u2 : C₃ * a ^ 3 ≤ C₃ * a := mul_le_mul_of_nonneg_left (a3.trans a2) hC
    linarith
  have hk : |k y| ≤ |k₀| + C₃ := by
    have e : k y = (k y - k₀) + k₀ := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : C₃ * a ≤ C₃ := mul_le_of_le_one_right hC a1
    linarith
  have key : |nl h k w ν y Q - n2 b₂ k₀ ν y Q| ≤ (4 * C₃ + w ^ 2 / 2 + |b₂| + |k₀|) * a ^ 3 := by
    have e : nl h k w ν y Q - n2 b₂ k₀ ν y Q = -(h y - 1 - w ^ 2 / 2 * y - b₂ * y ^ 2) + -(ν * (h y - 1)) + (k y - k₀) * Q ^ 2 +
        ν * k y * Q ^ 2 := by rw [nl, n2]; ring
    have v1 : |ν * (h y - 1)| ≤ a ^ 2 * ((w ^ 2 / 2 + |b₂| + C₃) * a) := by
      rw [abs_mul, abs_of_nonneg hν]; exact mul_le_mul hν' hh (abs_nonneg _) (sq_nonneg _)
    have v2 : |(k y - k₀) * Q ^ 2| ≤ C₃ * a * a ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg Q)]; exact mul_le_mul t2 q2 (sq_nonneg _) (by positivity)
    have v3 : |ν * k y * Q ^ 2| ≤ a ^ 2 * (|k₀| + C₃) * a ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hν, abs_of_nonneg (sq_nonneg Q)]
      exact mul_le_mul (mul_le_mul hν' hk (abs_nonneg _) (sq_nonneg _)) q2 (sq_nonneg _) (by positivity)
    have v4 : a ^ 2 * (|k₀| + C₃) * a ^ 2 ≤ (|k₀| + C₃) * a ^ 3 := by
      have : (|k₀| + C₃) * a ^ 4 ≤ (|k₀| + C₃) * a ^ 3 := mul_le_mul_of_nonneg_left a4 (by positivity)
      nlinarith
    rw [e]
    have s1 := abs_add_le (-(h y - 1 - w ^ 2 / 2 * y - b₂ * y ^ 2) + -(ν * (h y - 1)) + (k y - k₀) * Q ^ 2) (ν * k y * Q ^ 2)
    have s2 := abs_add_le (-(h y - 1 - w ^ 2 / 2 * y - b₂ * y ^ 2) + -(ν * (h y - 1))) ((k y - k₀) * Q ^ 2)
    have s3 := abs_add_le (-(h y - 1 - w ^ 2 / 2 * y - b₂ * y ^ 2)) (-(ν * (h y - 1)))
    rw [abs_neg, abs_neg] at s3
    nlinarith
  refine ⟨key, ?_⟩
  have n2b : |n2 b₂ k₀ ν y Q| ≤ (|b₂| + |k₀| + 1) * a ^ 2 := by
    rw [n2]
    have s1 := abs_sub (-(b₂ * y ^ 2) + k₀ * Q ^ 2) ν
    have s2 := abs_add_le (-(b₂ * y ^ 2)) (k₀ * Q ^ 2)
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y), abs_of_nonneg (sq_nonneg Q)] at s2
    rw [abs_of_nonneg hν] at s1
    have s3 := mul_le_mul_of_nonneg_left y2 (abs_nonneg b₂)
    have s4 := mul_le_mul_of_nonneg_left q2 (abs_nonneg k₀)
    linarith
  have e : nl h k w ν y Q = (nl h k w ν y Q - n2 b₂ k₀ ν y Q) + n2 b₂ k₀ ν y Q := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : (4 * C₃ + w ^ 2 / 2 + |b₂| + |k₀|) * a ^ 3 ≤ (4 * C₃ + w ^ 2 / 2 + |b₂| + |k₀|) * a ^ 2 :=
    mul_le_mul_of_nonneg_left a3 (by positivity)
  linarith

/-- The energy of the linear motion, `(w²/4) y² + Q²`, controls the size. -/
theorem size_le {κ e y Q a : ℝ} (κw : κ ≤ w ^ 2 / 4) (κ1 : κ ≤ 1) (κ0 : 0 < κ) (ha : 0 ≤ a) (he : w ^ 2 / 4 * y ^ 2 + Q ^ 2 ≤ e)
    (h : e ≤ κ * a ^ 2) : |y| ≤ a ∧ |Q| ≤ a := by
  have h1 := mul_le_mul_of_nonneg_right κw (sq_nonneg y)
  have h2 := mul_le_mul_of_nonneg_right κ1 (sq_nonneg Q)
  have h3 : y ^ 2 + Q ^ 2 ≤ a ^ 2 := by
    refine le_of_mul_le_mul_left ?_ κ0
    rw [mul_add]; linarith
  exact ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg Q]) ha, abs_le_of_sq_le_sq (by linarith [sq_nonneg y]) ha⟩

theorem energy_deriv {ν : ℝ} {y Q : ℝ → ℝ} (S : Sol h k ν y Q) (θ : ℝ) :
    HasDerivAt (fun θ => w ^ 2 / 4 * y θ ^ 2 + Q θ ^ 2) (2 * Q θ * nl h k w ν (y θ) (Q θ)) θ := by
  have := (((S.dy θ).pow 2).const_mul (w ^ 2 / 4)).add ((S.dQ θ).pow 2)
  refine this.congr_deriv ?_
  rw [nl]; push_cast; ring

/-- The motion stays of the size of its start on a bounded time interval. -/
theorem stay (H : Loc h k w b₂ k₀ C₃ r₀) {Θ : ℝ} (hΘ : 0 ≤ Θ) : ∃ C ≥ 1, ∃ a₁ > 0, ∀ (ν A : ℝ) (y Q : ℝ → ℝ), 0 ≤ ν → 0 < A →
    A ≤ a₁ → ν ≤ A ^ 2 → Sol h k ν y Q → |y 0| ≤ A → |Q 0| ≤ A →
      C * A ≤ 1 ∧ C * A ≤ r₀ ∧ ∀ θ ∈ Icc 0 Θ, |y θ| ≤ C * A ∧ |Q θ| ≤ C * A := by
  have hw := H.hw
  have hr := H.hr
  obtain ⟨C₆, hC₆⟩ : ∃ C₆, C₆ = 4 * C₃ + w ^ 2 / 2 + 2 * |b₂| + 2 * |k₀| + 1 := ⟨_, rfl⟩
  have C60 : 0 < C₆ := by have := H.hC; rw [hC₆]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (w ^ 2 / 4) 1 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ1 : κ ≤ 1 := by rw [hκ]; exact min_le_right _ _
  have κw : κ ≤ w ^ 2 / 4 := by rw [hκ]; exact min_le_left _ _
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * C₆ / κ + 1 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = w ^ 2 / 4 + 2 := ⟨_, rfl⟩
  have M0 : 2 ≤ M := by rw [hM]; nlinarith [sq_nonneg w]
  obtain ⟨C, C1, hC⟩ : ∃ C ≥ 1, κ * C ^ 2 = M * exp (K * Θ) := by
    have G0 : 1 ≤ M * exp (K * Θ) / κ := by
      rw [le_div_iff₀ κ0]
      have : 1 ≤ exp (K * Θ) := one_le_exp (by positivity)
      nlinarith
    exact ⟨√(M * exp (K * Θ) / κ), one_le_sqrt.mpr G0, by rw [sq_sqrt (by linarith)]; field_simp⟩
  have C0 : 0 < C := by linarith
  refine ⟨C, C1, min 1 r₀ / C, by positivity, fun ν A y Q hν hA hAa hνA S y0 Q0 => ?_⟩
  have hs : C * A ≤ min 1 r₀ := by rw [le_div_iff₀ C0] at hAa; linarith
  have hs1 := hs.trans (min_le_left _ _)
  have hs2 := hs.trans (min_le_right _ _)
  have CA0 : 0 ≤ C * A := by positivity
  refine ⟨hs1, hs2, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, B = fun θ => M * A ^ 2 * exp (K * θ) := ⟨_, rfl⟩
  have Bθ : ∀ θ, B θ = M * A ^ 2 * exp (K * θ) := fun θ => by rw [hB]
  have B1 : ∀ θ ≤ Θ, B θ ≤ κ * (C * A) ^ 2 := fun θ hθ => by
    have e : κ * (C * A) ^ 2 = M * A ^ 2 * exp (K * Θ) := by rw [mul_pow, ← mul_assoc, hC]; ring
    rw [e, Bθ]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hθ K0.le)) (by positivity)
  have dB : ∀ θ, HasDerivAt B (B θ * K) θ := fun θ => by
    have h1 : HasDerivAt (fun θ => K * θ) K θ := by simpa using (hasDerivAt_id' θ).const_mul K
    have h2 := h1.exp.const_mul (M * A ^ 2)
    rw [Bθ, hB, mul_assoc]; exact h2
  have fence : ∀ ⦃θ⦄, θ ∈ Icc 0 Θ → w ^ 2 / 4 * y θ ^ 2 + Q θ ^ 2 ≤ B θ := by
    refine image_le_of_deriv_right_lt_deriv_boundary (f := fun θ => w ^ 2 / 4 * y θ ^ 2 + Q θ ^ 2)
      (f' := fun θ => 2 * Q θ * nl h k w ν (y θ) (Q θ))
      (continuous_iff_continuousAt.mpr fun θ => (energy_deriv S θ).continuousAt).continuousOn
      (fun θ _ => (energy_deriv S θ).hasDerivWithinAt) ?_ dB fun θ hθ e => ?_
    · have h1 : y 0 ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) y0 2
      have h2 : Q 0 ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) Q0 2
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ w ^ 2 / 4)
      rw [Bθ, mul_zero, exp_zero, mul_one, hM]
      linarith [sq_nonneg A]
    · -- the size `a` at the time of contact
      have ex : 1 ≤ exp (K * θ) := one_le_exp (mul_nonneg K0.le hθ.1)
      have BA : A ^ 2 ≤ B θ := by
        rw [Bθ]
        have : A ^ 2 * 1 ≤ M * A ^ 2 * exp (K * θ) := mul_le_mul (by nlinarith [sq_nonneg A]) ex zero_le_one (by positivity)
        linarith
      have B0 : 0 < B θ := lt_of_lt_of_le (by positivity) BA
      obtain ⟨a, a0, a2⟩ : ∃ a, 0 ≤ a ∧ κ * a ^ 2 = B θ := ⟨√(B θ / κ), sqrt_nonneg _,
          by rw [sq_sqrt (by positivity)]; field_simp⟩
      have aC : a ≤ C * A := by
        refine abs_le_of_sq_le_sq' ?_ CA0 |>.2
        refine le_of_mul_le_mul_left ?_ κ0
        rw [a2]; exact B1 θ hθ.2.le
      obtain ⟨ya, Qa⟩ := size_le κw κ1 κ0 a0 e.le a2.ge
      have νa : ν ≤ a ^ 2 := by
        have : κ * a ^ 2 ≤ 1 * a ^ 2 := mul_le_mul_of_nonneg_right κ1 (sq_nonneg _)
        linarith
      have nb := (nl_bound H a0 (aC.trans hs1) (aC.trans hs2) hν νa ya Qa).2
      rw [← hC₆] at nb
      have h5 : |Q θ| * |nl h k w ν (y θ) (Q θ)| ≤ 1 * (C₆ * a ^ 2) :=
        mul_le_mul (Qa.trans (aC.trans hs1)) nb (abs_nonneg _) zero_le_one
      have h6 : 2 * Q θ * nl h k w ν (y θ) (Q θ) ≤ 2 * (|Q θ| * |nl h k w ν (y θ) (Q θ)|) := by
        rw [← abs_mul]; linarith [le_abs_self (Q θ * nl h k w ν (y θ) (Q θ))]
      have h7 : B θ * K = 2 * (C₆ * a ^ 2) + B θ := by rw [hK, ← a2]; field_simp
      linarith
  exact fun θ hθ => size_le κw κ1 κ0 CA0 (fence hθ) (B1 θ hθ.2)

end RTS.LargeCenter
