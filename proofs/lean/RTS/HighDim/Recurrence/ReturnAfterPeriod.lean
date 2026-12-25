import RTS.HighDim.Recurrence.NearCircularSecondOrder

/-!
# The return after the linear period (paper: `res:recurrence`)

In the frame that rotates with the linear motion, `J = (w/2) y cos wθ - Q sin wθ` changes at the rate `-sin(wθ) N` with `N` the
nonlinear part of `Q'`. `returns` bounds the distance from the linear motion by `O(A²)` and shows that `y` returns after the
time `2π/w` up to `O(A³)`, because `sin(wθ)` times a quadratic polynomial of the linear motion has a periodic antiderivative.
-/

open Real Set

namespace RTS.LargeReturn

open LargeCenter

variable {h k : ℝ → ℝ} {w b₂ k₀ C₃ r₀ : ℝ}

/-- A function with a bounded derivative on `[0, Θ]`. -/
theorem move_le {f f' : ℝ → ℝ} {Θ M : ℝ} (hf : ∀ θ, HasDerivAt f (f' θ) θ) (hb : ∀ θ ∈ Icc 0 Θ, |f' θ| ≤ M) {θ : ℝ}
    (hθ : θ ∈ Icc 0 Θ) : |f θ - f 0| ≤ M * θ := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f') (C := M) (a := 0) (b := Θ)
    (fun x _ => (hf x).hasDerivWithinAt) (fun x hx => by rw [Real.norm_eq_abs]; exact hb x ⟨hx.1, hx.2.le⟩) θ hθ
  rwa [Real.norm_eq_abs, sub_zero] at this

theorem trig_deriv (w θ : ℝ) : HasDerivAt (fun θ => cos (w * θ)) (-sin (w * θ) * w) θ ∧
    HasDerivAt (fun θ => sin (w * θ)) (cos (w * θ) * w) θ := by
  have h1 : HasDerivAt (fun θ => w * θ) w θ := by simpa using (hasDerivAt_id' θ).const_mul w
  exact ⟨h1.cos, h1.sin⟩

/-- The rotating frame. -/
theorem frame {ν : ℝ} {y Q : ℝ → ℝ} (S : Sol h k ν y Q) (θ : ℝ) :
    HasDerivAt (fun θ => w / 2 * y θ * cos (w * θ) - Q θ * sin (w * θ)) (-(sin (w * θ) * nl h k w ν (y θ) (Q θ))) θ ∧
    HasDerivAt (fun θ => w / 2 * y θ * sin (w * θ) + Q θ * cos (w * θ)) (cos (w * θ) * nl h k w ν (y θ) (Q θ)) θ := by
  obtain ⟨c, s⟩ := trig_deriv w θ
  have dy := (S.dy θ).const_mul (w / 2)
  have dQ := S.dQ θ
  refine ⟨((dy.mul c).sub (dQ.mul s)).congr_deriv ?_, ((dy.mul s).add (dQ.mul c)).congr_deriv ?_⟩ <;> rw [nl] <;> ring

/-- The linear motion from `(y₀, Q₀)`. -/
noncomputable def ly (w y₀ Q₀ θ : ℝ) : ℝ := y₀ * cos (w * θ) + 2 / w * Q₀ * sin (w * θ)
noncomputable def lQ (w y₀ Q₀ θ : ℝ) : ℝ := Q₀ * cos (w * θ) - w / 2 * y₀ * sin (w * θ)

/-- The quadratic part along the linear motion against `sin wθ` has a periodic antiderivative. -/
noncomputable def anti (w b₂ k₀ ν y₀ Q₀ θ : ℝ) : ℝ :=
  1 / w * (-((-b₂ * y₀ ^ 2 + k₀ * Q₀ ^ 2) * (cos (w * θ) ^ 3 / 3)) +
    (-b₂ * (2 / w * Q₀) ^ 2 + k₀ * (w / 2 * y₀) ^ 2) * (cos (w * θ) ^ 3 / 3 - cos (w * θ)) +
    (-2 * b₂ * y₀ * (2 / w * Q₀) - 2 * k₀ * (w / 2 * y₀) * Q₀) * (sin (w * θ) ^ 3 / 3) + ν * cos (w * θ))

theorem anti_deriv (hw : 0 < w) (ν y₀ Q₀ θ : ℝ) :
    HasDerivAt (anti w b₂ k₀ ν y₀ Q₀) (sin (w * θ) * n2 b₂ k₀ ν (ly w y₀ Q₀ θ) (lQ w y₀ Q₀ θ)) θ := by
  obtain ⟨c, s⟩ := trig_deriv w θ
  have c3 := (c.pow 3).div_const 3
  have s3 := (s.pow 3).div_const 3
  have := ((((c3.const_mul (-b₂ * y₀ ^ 2 + k₀ * Q₀ ^ 2)).neg.add
    ((c3.sub c).const_mul (-b₂ * (2 / w * Q₀) ^ 2 + k₀ * (w / 2 * y₀) ^ 2))).add
    (s3.const_mul (-2 * b₂ * y₀ * (2 / w * Q₀) - 2 * k₀ * (w / 2 * y₀) * Q₀))).add (c.const_mul ν)).const_mul (1 / w)
  refine this.congr_deriv ?_
  obtain ⟨X, hX⟩ : ∃ X, X = 2 / w * Q₀ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = w / 2 * y₀ := ⟨_, rfl⟩
  have e : cos (w * θ) ^ 2 = 1 - sin (w * θ) ^ 2 := cos_sq' _
  simp only [n2, ly, lQ, ← hX, ← hY]
  generalize cos (w * θ) = a at *
  generalize sin (w * θ) = b at *
  have hw' := hw.ne'
  field_simp
  push_cast
  linear_combination (3 * b * (b₂ * X ^ 2 - k₀ * Y ^ 2)) * e

theorem anti_per (hw : 0 < w) (ν y₀ Q₀ : ℝ) : anti w b₂ k₀ ν y₀ Q₀ (2 * π / w) = anti w b₂ k₀ ν y₀ Q₀ 0 := by
  have e : w * (2 * π / w) = 2 * π := by field_simp
  simp only [anti, e, cos_two_pi, sin_two_pi, mul_zero, cos_zero, sin_zero]

theorem n2_diff {a y y' Q Q' d ν : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hy : |y| ≤ a) (hy' : |y'| ≤ a) (hQ : |Q| ≤ a) (hQ' : |Q'| ≤ a)
    (d1 : |y - y'| ≤ d) (d2 : |Q - Q'| ≤ d) : |n2 b₂ k₀ ν y Q - n2 b₂ k₀ ν y' Q'| ≤ 2 * (|b₂| + |k₀|) * a * d := by
  have e : n2 b₂ k₀ ν y Q - n2 b₂ k₀ ν y' Q' = -(b₂ * ((y - y') * (y + y'))) + k₀ * ((Q - Q') * (Q + Q')) := by
    rw [n2, n2]; ring
  have p1 : |(y - y') * (y + y')| ≤ d * (2 * a) := by
    rw [abs_mul]; exact mul_le_mul d1 ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) hd
  have p2 : |(Q - Q') * (Q + Q')| ≤ d * (2 * a) := by
    rw [abs_mul]; exact mul_le_mul d2 ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) hd
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul b₂, abs_mul k₀]
  have := mul_le_mul_of_nonneg_left p1 (abs_nonneg b₂)
  have := mul_le_mul_of_nonneg_left p2 (abs_nonneg k₀)
  linarith

/-- **The motion near the circular orbit.** On `[0, Θ]` the motion from a start of size `A` is linear up to `C A²`, and after the
linear period `2π/w` the coordinate `y` is back at its start up to `C A³`. -/
theorem returns (H : Loc h k w b₂ k₀ C₃ r₀) {Θ : ℝ} (hΘ : 2 * π / w ≤ Θ) : ∃ C ≥ 1, ∃ a₁ > 0, ∀ (ν A : ℝ) (y Q : ℝ → ℝ), 0 ≤ ν →
    0 < A → A ≤ a₁ → ν ≤ A ^ 2 → Sol h k ν y Q → |y 0| ≤ A → |Q 0| ≤ A →
      (∀ θ ∈ Icc 0 Θ, |y θ - ly w (y 0) (Q 0) θ| ≤ C * A ^ 2) ∧ |y (2 * π / w) - y 0| ≤ C * A ^ 3 := by
  have hw := H.hw
  have hC3 := H.hC
  have T0 : 0 < 2 * π / w := by positivity
  have Θ0 : 0 < Θ := lt_of_lt_of_le T0 hΘ
  obtain ⟨C, C1, a₁, a₁0, st⟩ := stay H Θ0.le
  have C0 : 0 < C := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * C₃ + w ^ 2 / 2 + 2 * |b₂| + 2 * |k₀| + 1 := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  -- the constants
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * Θ * M * C ^ 2 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = 2 + 2 / w + w / 2 := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have L1 : 2 / w ≤ L ∧ 1 + 2 / w ≤ L ∧ 1 + w / 2 ≤ L ∧ 1 ≤ L := by
    have a1 : 0 < 2 / w := by positivity
    have a2 : 0 < w / 2 := by positivity
    rw [hL]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨N, hN⟩ : ∃ N, N = M * C ^ 3 + 2 * (|b₂| + |k₀|) * (C * L) * (L * K) := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; positivity
  refine ⟨max 1 (max (L * K) (2 / w * (N * Θ))), le_max_left _ _, a₁, a₁0, fun ν A y Q hν hA hAa hνA S y0 Q0 => ?_⟩
  obtain ⟨s1, s2, sm⟩ := st ν A y Q hν hA hAa hνA S y0 Q0
  have CA : 0 < C * A := by positivity
  have νC : ν ≤ (C * A) ^ 2 := by
    refine hνA.trans (pow_le_pow_left₀ hA.le ?_ 2)
    nlinarith
  have nb : ∀ θ ∈ Icc 0 Θ, |nl h k w ν (y θ) (Q θ) - n2 b₂ k₀ ν (y θ) (Q θ)| ≤ M * (C * A) ^ 3 ∧
      |nl h k w ν (y θ) (Q θ)| ≤ M * (C * A) ^ 2 := fun θ hθ => by
    obtain ⟨b1, b2⟩ := nl_bound H CA.le s1 s2 hν νC (sm θ hθ).1 (sm θ hθ).2
    refine ⟨b1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)), by rw [hM]; exact b2⟩
    rw [hM]; linarith [abs_nonneg b₂, abs_nonneg k₀]
  -- first order in the rotating frame
  have f1 : ∀ θ ∈ Icc 0 Θ, |w / 2 * y θ * cos (w * θ) - Q θ * sin (w * θ) - w / 2 * y 0| ≤ M * (C * A) ^ 2 * Θ := fun θ hθ => by
    have := move_le (M := M * (C * A) ^ 2) (fun θ => (frame (w := w) S θ).1) (fun θ hθ => by
      rw [abs_neg, abs_mul]
      have := mul_le_mul (abs_sin_le_one (w * θ)) (nb θ hθ).2 (abs_nonneg _) zero_le_one
      rwa [one_mul] at this) hθ
    simp only [mul_zero, cos_zero, sin_zero, mul_one, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hθ.2 (by positivity))
  have f2 : ∀ θ ∈ Icc 0 Θ, |w / 2 * y θ * sin (w * θ) + Q θ * cos (w * θ) - Q 0| ≤ M * (C * A) ^ 2 * Θ := fun θ hθ => by
    have := move_le (M := M * (C * A) ^ 2) (fun θ => (frame (w := w) S θ).2) (fun θ hθ => by
      rw [abs_mul]
      have := mul_le_mul (abs_cos_le_one (w * θ)) (nb θ hθ).2 (abs_nonneg _) zero_le_one
      rwa [one_mul] at this) hθ
    simp only [mul_zero, cos_zero, sin_zero, mul_one, zero_add] at this
    exact this.trans (mul_le_mul_of_nonneg_left hθ.2 (by positivity))
  have KA : 2 * (M * (C * A) ^ 2 * Θ) = K * A ^ 2 := by rw [hK]; ring
  have g1 : ∀ θ ∈ Icc 0 Θ, |y θ - ly w (y 0) (Q 0) θ| ≤ L * K * A ^ 2 ∧ |Q θ - lQ w (y 0) (Q 0) θ| ≤ L * K * A ^ 2 :=
      fun θ hθ => by
    obtain ⟨X, hX⟩ : ∃ X, X = w / 2 * y θ * cos (w * θ) - Q θ * sin (w * θ) - w / 2 * y 0 := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = w / 2 * y θ * sin (w * θ) + Q θ * cos (w * θ) - Q 0 := ⟨_, rfl⟩
    have hX1 := f1 θ hθ
    have hY1 := f2 θ hθ
    rw [← hX] at hX1
    rw [← hY] at hY1
    have cs := sin_sq_add_cos_sq (w * θ)
    have e1 : y θ - ly w (y 0) (Q 0) θ = 2 / w * (X * cos (w * θ) + Y * sin (w * θ)) := by
      rw [ly, hX, hY]; have := hw.ne'; field_simp
      linear_combination (-(w * y θ)) * cs
    have e2 : Q θ - lQ w (y 0) (Q 0) θ = Y * cos (w * θ) - X * sin (w * θ) := by
      rw [lQ, hX, hY]; linear_combination (-(Q θ)) * cs
    have c1 := abs_cos_le_one (w * θ)
    have s1 := abs_sin_le_one (w * θ)
    have pr : ∀ {p q B : ℝ}, |p| ≤ B → |q| ≤ 1 → |p * q| ≤ B := fun {p q B} hp hq => by
      rw [abs_mul]; exact (mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)).trans (by rw [mul_one])
    have KA0 : 0 ≤ K * A ^ 2 := by positivity
    constructor
    · rw [e1, abs_mul, abs_of_pos (by positivity : 0 < 2 / w)]
      have : |X * cos (w * θ) + Y * sin (w * θ)| ≤ K * A ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        have := pr hX1 c1; have := pr hY1 s1; linarith
      calc _ ≤ L * (K * A ^ 2) := mul_le_mul L1.1 this (abs_nonneg _) L0.le
        _ = _ := by ring
    · rw [e2]
      have : |Y * cos (w * θ) - X * sin (w * θ)| ≤ K * A ^ 2 := by
        refine (abs_sub _ _).trans ?_
        have := pr hY1 c1; have := pr hX1 s1; linarith
      calc _ ≤ 1 * (K * A ^ 2) := by rw [one_mul]; exact this
        _ ≤ L * (K * A ^ 2) := mul_le_mul_of_nonneg_right L1.2.2.2 KA0
        _ = _ := by ring
  refine ⟨fun θ hθ => (g1 θ hθ).1.trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)), ?_⟩
  -- the size of the linear motion
  have lb : ∀ θ, |ly w (y 0) (Q 0) θ| ≤ C * L * A ∧ |lQ w (y 0) (Q 0) θ| ≤ C * L * A := fun θ => by
    have c1 := abs_cos_le_one (w * θ)
    have s1 := abs_sin_le_one (w * θ)
    have pr : ∀ {p q B : ℝ}, |p| ≤ B → |q| ≤ 1 → |p * q| ≤ B := fun {p q B} hp hq => by
      rw [abs_mul]; exact (mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)).trans (by rw [mul_one])
    have u1 : |2 / w * Q 0| ≤ 2 / w * A := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / w)]; exact mul_le_mul_of_nonneg_left Q0 (by positivity)
    have u2 : |w / 2 * y 0| ≤ w / 2 * A := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < w / 2)]; exact mul_le_mul_of_nonneg_left y0 (by positivity)
    have LA : L * A ≤ C * L * A := by
      have : 0 ≤ L * A := by positivity
      nlinarith
    constructor
    · refine ((abs_add_le _ _).trans (add_le_add (pr y0 c1) (pr u1 s1))).trans ?_
      have := mul_le_mul_of_nonneg_right L1.2.1 hA.le
      linarith
    · refine ((abs_sub _ _).trans (add_le_add (pr Q0 c1) (pr u2 s1))).trans ?_
      have := mul_le_mul_of_nonneg_right L1.2.2.1 hA.le
      linarith
  -- second order
  have dJ : ∀ θ, HasDerivAt (fun θ => w / 2 * y θ * cos (w * θ) - Q θ * sin (w * θ) + anti w b₂ k₀ ν (y 0) (Q 0) θ)
      (-(sin (w * θ) * nl h k w ν (y θ) (Q θ)) + sin (w * θ) * n2 b₂ k₀ ν (ly w (y 0) (Q 0) θ) (lQ w (y 0) (Q 0) θ)) θ := fun θ
        =>
    (frame S θ).1.add (anti_deriv hw ν (y 0) (Q 0) θ)
  have hT : 2 * π / w ∈ Icc 0 Θ := ⟨T0.le, hΘ⟩
  have CL : C * A ≤ C * L * A := by
    have : 0 ≤ C * A := CA.le
    nlinarith [L1.2.2.2]
  have m := move_le (M := N * A ^ 3) dJ (fun θ hθ => by
    have e : -(sin (w * θ) * nl h k w ν (y θ) (Q θ)) + sin (w * θ) * n2 b₂ k₀ ν (ly w (y 0) (Q 0) θ) (lQ w (y 0) (Q 0) θ) =
        -(sin (w * θ) * ((nl h k w ν (y θ) (Q θ) - n2 b₂ k₀ ν (y θ) (Q θ)) +
          (n2 b₂ k₀ ν (y θ) (Q θ) - n2 b₂ k₀ ν (ly w (y 0) (Q 0) θ) (lQ w (y 0) (Q 0) θ)))) := by ring
    have d := n2_diff (b₂ := b₂) (k₀ := k₀) (ν := ν) (a := C * L * A) (d := L * K * A ^ 2) (by positivity) (by positivity)
      ((sm θ hθ).1.trans CL) (lb θ).1 ((sm θ hθ).2.trans CL) (lb θ).2 (g1 θ hθ).1 (g1 θ hθ).2
    have t := (abs_add_le _ _).trans (add_le_add (nb θ hθ).1 d)
    rw [e, abs_neg, abs_mul]
    refine (mul_le_mul (abs_sin_le_one (w * θ)) t (abs_nonneg _) zero_le_one).trans (le_of_eq ?_)
    rw [hN]; ring) hT
  have e1 : w * (2 * π / w) = 2 * π := by field_simp
  rw [anti_per hw] at m
  simp only [e1, cos_two_pi, sin_two_pi, mul_zero, cos_zero, sin_zero, mul_one, sub_zero, add_sub_add_right_eq_sub] at m
  have e2 : w / 2 * y (2 * π / w) - w / 2 * y 0 = w / 2 * (y (2 * π / w) - y 0) := by ring
  rw [e2, abs_mul, abs_of_pos (by positivity : 0 < w / 2)] at m
  have m2 : |y (2 * π / w) - y 0| ≤ 2 / w * (N * Θ) * A ^ 3 := by
    have m3 : w / 2 * |y (2 * π / w) - y 0| ≤ N * A ^ 3 * Θ := m.trans (mul_le_mul_of_nonneg_left hΘ (by positivity))
    have : |y (2 * π / w) - y 0| = 2 / w * (w / 2 * |y (2 * π / w) - y 0|) := by have := hw.ne'; field_simp
    rw [this]
    calc _ ≤ 2 / w * (N * A ^ 3 * Θ) := mul_le_mul_of_nonneg_left m3 (by positivity)
      _ = _ := by ring
  exact m2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))

end RTS.LargeReturn
