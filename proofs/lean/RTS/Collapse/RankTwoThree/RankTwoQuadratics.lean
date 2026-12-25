import RTS.Collapse.RankTwoThree.RankThreeInequality

/-!
# Powers of quadratic functions for noise of rank two (paper: `lem:rank-two`)

`lin` is the generator of the linear transverse equation `dX = U dt`, `dU = - ω² X dt - √(2 γ) U dB` (rank two, data score dropped).
`quad_sum`: for a power of a positive definite quadratic form the values in two directions have a positive sum. `energy_sum` is the same for the functions
`E^β + κ X U E^{β-1}`, `E = ω² X² + U²`, which have the form of the test function for `k ≥ 3`. So none of these functions decreases in mean in every
direction.
-/

open Real

namespace RTS.RankTwoQuad

/-- The generator `U ∂_X - ω² X ∂_U + γ U² ∂_U²`. -/
noncomputable def lin (om γ : ℝ) (f : ℝ → ℝ → ℝ) (X U : ℝ) : ℝ :=
  U * deriv (fun x => f x U) X - om ^ 2 * X * deriv (f X) U + γ * U ^ 2 * deriv (deriv (f X)) U

/-- A power of a quadratic form. -/
noncomputable def qp (A B β X U : ℝ) : ℝ := (A * X ^ 2 + 2 * B * X * U + U ^ 2) ^ β

/-- `E^β + κ X U E^{β-1}`. -/
noncomputable def ep (om κ β X U : ℝ) : ℝ := (om ^ 2 * X ^ 2 + U ^ 2) ^ β + κ * (X * U) * (om ^ 2 * X ^ 2 + U ^ 2) ^ (β - 1)

theorem quad_pos {A B X U : ℝ} (hd : 0 < A - B ^ 2) (hX : X ≠ 0) : 0 < A * X ^ 2 + 2 * B * X * U + U ^ 2 := by
  have h1 : 0 < (A - B ^ 2) * X ^ 2 := by positivity
  nlinarith [sq_nonneg (U + B * X)]

/-- The derivatives of a power of a quadratic form. -/
theorem quad_deriv {A B X : ℝ} (β : ℝ) (hd : 0 < A - B ^ 2) (hX : X ≠ 0) (U : ℝ) :
    HasDerivAt (fun x => qp A B β x U) ((2 * A * X + 2 * B * U) * β * (A * X ^ 2 + 2 * B * X * U + U ^ 2) ^ (β - 1)) X ∧
    HasDerivAt (qp A B β X) ((2 * B * X + 2 * U) * β * (A * X ^ 2 + 2 * B * X * U + U ^ 2) ^ (β - 1)) U := by
  have p := (quad_pos (U := U) hd hX).ne'
  constructor
  · have h1 : HasDerivAt (fun x : ℝ => A * x ^ 2 + 2 * B * x * U + U ^ 2) (2 * A * X + 2 * B * U) X := by
      refine ((((hasDerivAt_pow 2 X).const_mul A).fun_add (((hasDerivAt_id X).const_mul (2 * B)).mul_const U)).add_const (U ^ 2)).congr_deriv ?_
      push_cast; ring
    exact h1.rpow_const (Or.inl p)
  · have h1 : HasDerivAt (fun u : ℝ => A * X ^ 2 + 2 * B * X * u + u ^ 2) (2 * B * X + 2 * U) U := by
      refine ((((hasDerivAt_id U).const_mul (2 * B * X)).const_add (A * X ^ 2)).fun_add (hasDerivAt_pow 2 U)).congr_deriv ?_
      push_cast; ring
    exact h1.rpow_const (Or.inl p)

/-- The generator on a power of a quadratic form. -/
theorem lin_quad {A B X : ℝ} (om γ β : ℝ) (hd : 0 < A - B ^ 2) (hX : X ≠ 0) (U : ℝ) : lin om γ (qp A B β) X U =
    β * (A * X ^ 2 + 2 * B * X * U + U ^ 2) ^ (β - 1) * (U * (2 * A * X + 2 * B * U) - om ^ 2 * X * (2 * B * X + 2 * U) + 2 * γ * U ^ 2) +
      γ * U ^ 2 * (β * (β - 1) * (2 * B * X + 2 * U) ^ 2 * (A * X ^ 2 + 2 * B * X * U + U ^ 2) ^ (β - 1 - 1)) := by
  have e : deriv (qp A B β X) = fun u => (2 * B * X + 2 * u) * β * qp A B (β - 1) X u :=
    funext fun u => (quad_deriv β hd hX u).2.deriv
  have h1 : HasDerivAt (fun u : ℝ => (2 * B * X + 2 * u) * β) (2 * β) U := by
    refine (((hasDerivAt_id U).const_mul 2).const_add (2 * B * X)).mul_const β |>.congr_deriv ?_
    ring
  have h2 := h1.fun_mul (quad_deriv (β - 1) hd hX U).2
  have h3 := h2.deriv
  rw [← e] at h3
  rw [lin, (quad_deriv β hd hX U).1.deriv, (quad_deriv β hd hX U).2.deriv, h3, qp]
  ring

/-- **Two directions for a quadratic form.** With `d = A - B² > 0` and `U_± = (-B ± √d) X` the two values of the generator on `Q^β` add up to
`2 β² γ (A / d) (2 d X²)^β`. -/
theorem quad_sum {A B X : ℝ} (om γ β : ℝ) (hd : 0 < A - B ^ 2) (hX : X ≠ 0) :
    lin om γ (qp A B β) X ((-B + √(A - B ^ 2)) * X) + lin om γ (qp A B β) X ((-B - √(A - B ^ 2)) * X) =
      2 * β ^ 2 * γ * (A / (A - B ^ 2)) * (2 * (A - B ^ 2) * X ^ 2) ^ β := by
  obtain ⟨s, hs⟩ : ∃ s, s = √(A - B ^ 2) := ⟨_, rfl⟩
  have s2 : s ^ 2 = A - B ^ 2 := by rw [hs]; exact Real.sq_sqrt hd.le
  have s0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hd
  have eA : A = s ^ 2 + B ^ 2 := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * (A - B ^ 2) * X ^ 2 := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; exact mul_pos (mul_pos two_pos hd) (by positivity)
  have q1 : A * X ^ 2 + 2 * B * X * ((-B + s) * X) + ((-B + s) * X) ^ 2 = Q := by rw [hQ, eA]; ring
  have q2 : A * X ^ 2 + 2 * B * X * ((-B - s) * X) + ((-B - s) * X) ^ 2 = Q := by rw [hQ, eA]; ring
  rw [← hs, lin_quad om γ β hd hX, lin_quad om γ β hd hX, q1, q2, Real.rpow_sub_one Q0.ne' (β - 1), Real.rpow_sub_one Q0.ne' β, ← hQ,
    show Q = 2 * s ^ 2 * X ^ 2 by rw [hQ, s2], ← s2, eA]
  field_simp
  ring

/-- The generator on `E^β + κ X U E^{β-1}` in the directions `U = ± ω X`. -/
theorem energy_sum {om X : ℝ} (γ κ β : ℝ) (hom : 0 < om) (hX : X ≠ 0) :
    lin om γ (ep om κ β) X (om * X) + lin om γ (ep om κ β) X (-(om * X)) = 2 * β ^ 2 * γ * (2 * om ^ 2 * X ^ 2) ^ β := by
  have hd : 0 < om ^ 2 - (0 : ℝ) ^ 2 := by rw [zero_pow two_ne_zero, sub_zero]; positivity
  have ee : ∀ b x u : ℝ, (om ^ 2 * x ^ 2 + u ^ 2) ^ b = qp (om ^ 2) 0 b x u := fun b x u => by rw [qp]; congr 1; ring
  have ex : ∀ u, (fun x => ep om κ β x u) = fun x => qp (om ^ 2) 0 β x u + κ * (x * u) * qp (om ^ 2) 0 (β - 1) x u := fun u =>
    funext fun x => by rw [ep, ee, ee]
  have eu : ∀ x, ep om κ β x = fun u => qp (om ^ 2) 0 β x u + κ * (x * u) * qp (om ^ 2) 0 (β - 1) x u := fun x =>
    funext fun u => by rw [ep, ee, ee]
  -- the first derivatives
  have d1 : ∀ U, HasDerivAt (fun x => ep om κ β x U) _ X := fun U => by
    rw [ex]
    exact (quad_deriv β hd hX U).1.fun_add ((((hasDerivAt_id X).mul_const U).const_mul κ).fun_mul (quad_deriv (β - 1) hd hX U).1)
  have d2 : ∀ U, HasDerivAt (ep om κ β X) _ U := fun U => by
    rw [eu]
    exact (quad_deriv β hd hX U).2.fun_add ((((hasDerivAt_id U).const_mul X).const_mul κ).fun_mul (quad_deriv (β - 1) hd hX U).2)
  have e2 : deriv (ep om κ β X) = fun U => (2 * 0 * X + 2 * U) * β * (qp (om ^ 2) 0 (β - 1) X U) +
      (κ * X * qp (om ^ 2) 0 (β - 1) X U + κ * (X * U) * ((2 * 0 * X + 2 * U) * (β - 1) * qp (om ^ 2) 0 (β - 1 - 1) X U)) :=
    funext fun U => by rw [(d2 U).deriv, qp, qp]; simp only [id]; ring
  -- the second derivative
  have d3 : ∀ U, HasDerivAt (deriv (ep om κ β X)) _ U := fun U => by
    rw [e2]
    have l1 : HasDerivAt (fun u : ℝ => (2 * 0 * X + 2 * u) * β) (2 * β) U := by
      refine (((hasDerivAt_id U).const_mul 2).const_add (2 * 0 * X)).mul_const β |>.congr_deriv ?_
      ring
    have l2 : HasDerivAt (fun u : ℝ => (2 * 0 * X + 2 * u) * (β - 1)) (2 * (β - 1)) U := by
      refine (((hasDerivAt_id U).const_mul 2).const_add (2 * 0 * X)).mul_const (β - 1) |>.congr_deriv ?_
      ring
    exact (l1.fun_mul (quad_deriv (β - 1) hd hX U).2).fun_add (((quad_deriv (β - 1) hd hX U).2.const_mul (κ * X)).fun_add
      ((((hasDerivAt_id U).const_mul X).const_mul κ).fun_mul (l2.fun_mul (quad_deriv (β - 1 - 1) hd hX U).2)))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * om ^ 2 * X ^ 2 := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have q1 : om ^ 2 * X ^ 2 + 2 * 0 * X * (om * X) + (om * X) ^ 2 = Q := by rw [hQ]; ring
  have q2 : om ^ 2 * X ^ 2 + 2 * 0 * X * (-(om * X)) + (-(om * X)) ^ 2 = Q := by rw [hQ]; ring
  rw [lin, lin, (d1 _).deriv, (d1 _).deriv, (d2 _).deriv, (d2 _).deriv, (d3 _).deriv, (d3 _).deriv]
  simp only [qp, q1, q2, id]
  rw [Real.rpow_sub_one Q0.ne' (β - 1 - 1), Real.rpow_sub_one Q0.ne' (β - 1), Real.rpow_sub_one Q0.ne' β, ← hQ, hQ]
  field_simp
  ring

/-- So the generator does not decrease such a function in every direction. -/
theorem not_all {A B X om γ β : ℝ} (hd : 0 < A - B ^ 2) (hX : X ≠ 0) (hγ : 0 < γ) (hβ : β ≠ 0) :
    ¬ ∀ U, lin om γ (qp A B β) X U ≤ 0 := fun h => by
  have h1 := quad_sum om γ β hd hX
  have hA : 0 < A := by nlinarith [sq_nonneg B]
  have h2 : 0 < 2 * β ^ 2 * γ * (A / (A - B ^ 2)) * (2 * (A - B ^ 2) * X ^ 2) ^ β := by positivity
  linarith [h ((-B + √(A - B ^ 2)) * X), h ((-B - √(A - B ^ 2)) * X)]

/-- The same for `E^β + κ X U E^{β-1}`. -/
theorem not_all_energy {om X γ κ β : ℝ} (hom : 0 < om) (hX : X ≠ 0) (hγ : 0 < γ) (hβ : β ≠ 0) :
    ¬ ∀ U, lin om γ (ep om κ β) X U ≤ 0 := fun h => by
  have h1 := energy_sum γ κ β hom hX
  have h2 : 0 < 2 * β ^ 2 * γ * (2 * om ^ 2 * X ^ 2) ^ β := by positivity
  linarith [h (om * X), h (-(om * X))]

end RTS.RankTwoQuad
