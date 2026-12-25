import RTS.Directional.OtherKicks.SkewedNoise

/-!
# The two kicks for one batch, up to terms of third order (paper on the thermostat: `sec:relation`, online appendix: `prop:s-other-kicks`)

`z` is the estimate from one batch and `Z` its mean, both positive semidefinite. For normal errors the second moments of the velocity after a kick
are the means of the quadratic forms in this file (`PublishedKicks`). Here `z` is fixed, and the forms are expanded in `z` with an explicit
remainder.

* `exp_expand`: mCCAdL, `|u|² + u · Z u` with `u = exp (-z/2) a`.
* `inverse_expand`: NOGIN, `|(2 P - I) a|² + P a · Z P a` with `P = (I + z/4)⁻¹`.
-/

open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.OtherKicks

/-- The cubic lower bound for the exponential function. -/
theorem le_exp_neg {u : ℝ} (hu : 0 ≤ u) : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  have d : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) (1 - x + x ^ 2 / 2 - Real.exp (-x)) x := fun x => by
    have a := (hasDerivAt_neg x).exp
    have b := (((hasDerivAt_id x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)
    refine (a.sub b).congr_deriv ?_
    norm_num; ring
  have m : MonotoneOn (fun x : ℝ => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(d x).deriv]
    linarith [exp_neg_le (le_of_lt hx : 0 ≤ x)]
  have := m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  norm_num at this
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {z Z : E →L[ℝ] E}

theorem apply_le (A : E →L[ℝ] E) (x : E) : ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x

/-- A quadratic form is at most the norm of the matrix times the lengths of the two vectors. -/
theorem inner_le (A : E →L[ℝ] E) (x y : E) : |⟪A x, y⟫| ≤ ‖A‖ * ‖x‖ * ‖y‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg y))

/-- **mCCAdL, one batch.** With `u = exp (-z/2) a`,
`|u|² + u · Z u = |a|² - a · z a + a · Z a + |z a|² / 2 - Z a · z a` up to `(|z|³ / 6 + |Z| |z|² / 2) |a|²`. -/
theorem exp_expand (hz : Psd z) (hZ : ∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫) (a : E) :
    |‖NormedSpace.exp ((-(1 / 2) : ℝ) • z) a‖ ^ 2 + ⟪Z (NormedSpace.exp ((-(1 / 2) : ℝ) • z) a), NormedSpace.exp ((-(1 / 2) : ℝ) • z) a⟫ -
      (‖a‖ ^ 2 - ⟪z a, a⟫ + ⟪Z a, a⟫ + 1 / 2 * ‖z a‖ ^ 2 - ⟪Z a, z a⟫)| ≤ (1 / 6 * ‖z‖ ^ 3 + 1 / 2 * (‖Z‖ * ‖z‖ ^ 2)) * ‖a‖ ^ 2 := by
  obtain ⟨U, hU⟩ : ∃ U, U = NormedSpace.exp ((-(1 / 2) : ℝ) • z) := ⟨_, rfl⟩
  rw [← hU]
  have F : IsFn z (fun l => Real.exp (-(1 / 2) * l)) U := by rw [hU]; exact isFn_exp z _
  have a0 := norm_nonneg a
  have z0 := norm_nonneg z
  have Z0 := norm_nonneg Z
  have za := z.le_opNorm a
  have zza : ‖z (z a)‖ ≤ ‖z‖ * (‖z‖ * ‖a‖) := (z.le_opNorm _).trans (mul_le_mul_of_nonneg_left za z0)
  -- the length of `u`
  have q1 : ‖U a‖ ^ 2 = ⟪(U * U) a, a⟫ := by
    rw [← real_inner_self_eq_norm_sq]; exact (F.sym hz (U a) a).symm
  have e1 : ∀ l : ℝ, Real.exp (-(1 / 2) * l) * Real.exp (-(1 / 2) * l) = Real.exp (-l) := fun l => by rw [← Real.exp_add]; congr 1; ring
  have FF : IsFn z (fun l => Real.exp (-l)) (U * U) := fun l x l0 hx => by rw [F.mul F l x l0 hx]; simp only [e1]
  have M : IsFn z (fun l => 1 - l + l ^ 2 / 2) (1 - z + (1 / 2 : ℝ) • (z * z)) := fun l x _ hx => by
    change x - z x + (1 / 2 : ℝ) • z (z x) = _; rw [hx, map_smul, hx]; module
  have M3 : IsFn z (fun l => 1 - l + l ^ 2 / 2 - l ^ 3 / 6) (1 - z + (1 / 2 : ℝ) • (z * z) - (1 / 6 : ℝ) • (z * (z * z))) := fun l x _ hx => by
    change x - z x + (1 / 2 : ℝ) • z (z x) - (1 / 6 : ℝ) • z (z (z x)) = _; rw [hx, map_smul, hx, map_smul, map_smul, hx]; module
  have up := form_le hz FF M (fun l l0 => exp_neg_le l0) a
  have lo := form_le hz M3 FF (fun l l0 => le_exp_neg l0) a
  have m1 : ⟪(1 - z + (1 / 2 : ℝ) • (z * z)) a, a⟫ = ‖a‖ ^ 2 - ⟪z a, a⟫ + 1 / 2 * ‖z a‖ ^ 2 := by
    change ⟪a - z a + (1 / 2 : ℝ) • z (z a), a⟫ = _
    rw [inner_add_left, inner_sub_left, real_inner_smul_left, hz.sym (z a) a, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have m2 : ⟪(1 - z + (1 / 2 : ℝ) • (z * z) - (1 / 6 : ℝ) • (z * (z * z))) a, a⟫ =
      ‖a‖ ^ 2 - ⟪z a, a⟫ + 1 / 2 * ‖z a‖ ^ 2 - 1 / 6 * ⟪z (z a), z a⟫ := by
    rw [← m1, ← hz.sym (z (z a)) a, ← real_inner_smul_left, ← inner_sub_left]; rfl
  have c1 : ⟪z (z a), z a⟫ ≤ ‖z‖ ^ 3 * ‖a‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ((mul_le_mul zza za (norm_nonneg _) (by positivity)).trans_eq (by ring))
  -- the noise
  have r1 : ‖U a - a + (1 / 2 : ℝ) • z a‖ ≤ 1 / 8 * (‖z‖ * (‖z‖ * ‖a‖)) := by
    have t := norm_le hz (F := U - 1 + (1 / 2 : ℝ) • z) (G := (1 / 8 : ℝ) • (z * z)) (f := fun l => Real.exp (-(1 / 2) * l) - 1 + 1 / 2 * l)
      (g := fun l => 1 / 8 * (l * l)) (fun l x l0 hx => by change U x - x + (1 / 2 : ℝ) • z x = _; rw [F l x l0 hx, hx]; module)
      (fun l x _ hx => by change (1 / 8 : ℝ) • z (z x) = _; rw [hx, map_smul, hx]; module) (fun l l0 => by
        have w : -(1 / 2) * l = -(l / 2) := by ring
        have e := Real.add_one_le_exp (-(l / 2))
        have o := exp_neg_le (by linarith : 0 ≤ l / 2)
        rw [w, abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]; linarith) a
    refine t.trans ?_
    change ‖(1 / 8 : ℝ) • z (z a)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left zza (by norm_num)
  have d1 : ‖a - U a‖ ≤ 1 / 2 * (‖z‖ * ‖a‖) := by
    have t := norm_le hz (F := 1 - U) (G := (1 / 2 : ℝ) • z) (f := fun l => 1 - Real.exp (-(1 / 2) * l)) (g := fun l => 1 / 2 * l)
      (fun l x l0 hx => by change x - U x = _; rw [F l x l0 hx]; module) (fun l x _ hx => by change (1 / 2 : ℝ) • z x = _; rw [hx]; module)
      (fun l l0 => by
        have w : -(1 / 2) * l = -(l / 2) := by ring
        have e := Real.add_one_le_exp (-(l / 2))
        have o : Real.exp (-(l / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        rw [w, abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]; linarith) a
    refine t.trans ?_
    change ‖(1 / 2 : ℝ) • z a‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left za (by norm_num)
  have s : ⟪Z (U a), U a⟫ - (⟪Z a, a⟫ - ⟪Z a, z a⟫) = 2 * ⟪Z a, U a - a + (1 / 2 : ℝ) • z a⟫ + ⟪Z (a - U a), a - U a⟫ := by
    simp only [inner_add_right, inner_sub_right, map_sub, inner_sub_left, real_inner_smul_right]
    have := (hZ (U a) a).trans (real_inner_comm _ _)
    rw [this]; ring
  have c2 : |2 * ⟪Z a, U a - a + (1 / 2 : ℝ) • z a⟫| ≤ 1 / 4 * (‖Z‖ * ‖z‖ ^ 2) * ‖a‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := (inner_le Z a (U a - a + (1 / 2 : ℝ) • z a)).trans (mul_le_mul_of_nonneg_left r1 (by positivity))
    nlinarith
  have c3 : |⟪Z (a - U a), a - U a⟫| ≤ 1 / 4 * (‖Z‖ * ‖z‖ ^ 2) * ‖a‖ ^ 2 := by
    refine (inner_le Z _ _).trans ?_
    calc ‖Z‖ * ‖a - U a‖ * ‖a - U a‖ ≤ ‖Z‖ * (1 / 2 * (‖z‖ * ‖a‖)) * (1 / 2 * (‖z‖ * ‖a‖)) := by gcongr
      _ = _ := by ring
  rw [q1]
  rw [m1] at up
  rw [m2] at lo
  rw [abs_le] at c2 c3 ⊢
  constructor <;> nlinarith

/-- **NOGIN, one batch.** With `P = (I + z/4)⁻¹`,
`|(2 P - I) a|² + P a · Z P a = |a|² + a · (Z - z) a - (Z - z) a · z a / 2` up to `(3/16) (|Z| + |z|) |z|² |a|²`. -/
theorem inverse_expand (hz : Psd z) (hZ : ∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫) {P : E →L[ℝ] E} (hP : ∀ x, P x + (1 / 4 : ℝ) • z (P x) = x)
    (Pf : IsFn z (fun l => (1 + 1 / 4 * l)⁻¹) P) (a : E) :
    |‖(2 : ℝ) • P a - a‖ ^ 2 + ⟪Z (P a), P a⟫ - (‖a‖ ^ 2 + ⟪Z a, a⟫ - ⟪z a, a⟫ - 1 / 2 * (⟪Z a, z a⟫ - ‖z a‖ ^ 2))| ≤
      3 / 16 * ((‖Z‖ + ‖z‖) * ‖z‖ ^ 2) * ‖a‖ ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y = P a := ⟨_, rfl⟩
  have e : a = y + (1 / 4 : ℝ) • z y := by rw [hy]; exact (hP a).symm
  rw [← hy]
  have a0 := norm_nonneg a
  have z0 := norm_nonneg z
  have Z0 := norm_nonneg Z
  have q1 : ‖(2 : ℝ) • y - a‖ ^ 2 = ‖a‖ ^ 2 - ⟪z y, y⟫ := by
    have : (2 : ℝ) • y - a = a - (1 / 2 : ℝ) • z y := by rw [e]; module
    rw [this, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), real_inner_smul_right]
    have s : ⟪a, z y⟫ = ⟪z y, y⟫ + 1 / 4 * ‖z y‖ ^ 2 := by
      conv_lhs => rw [e]
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm]
    rw [s]; ring
  obtain ⟨D, hD⟩ : ∃ D, D = Z - z := ⟨_, rfl⟩
  have Ds : ∀ x y, ⟪D x, y⟫ = ⟪x, D y⟫ := fun x y => by
    rw [hD]; change ⟪Z x - z x, y⟫ = ⟪x, Z y - z y⟫; rw [inner_sub_left, inner_sub_right, hZ, hz.sym]
  have Dn : ‖D‖ ≤ ‖Z‖ + ‖z‖ := by rw [hD]; exact norm_sub_le _ _
  have D0 := norm_nonneg D
  have Da : ∀ x y, ⟪D x, y⟫ = ⟪Z x, y⟫ - ⟪z x, y⟫ := fun x y => by rw [hD]; exact inner_sub_left _ _ _
  -- the difference between `a` and `P a`
  obtain ⟨d, hd⟩ : ∃ d, d = a - y := ⟨_, rfl⟩
  have d1 : ‖d‖ ≤ 1 / 4 * (‖z‖ * ‖a‖) := by
    have t := norm_le hz (F := 1 - P) (G := (1 / 4 : ℝ) • z) (f := fun l => 1 - (1 + 1 / 4 * l)⁻¹) (g := fun l => 1 / 4 * l)
      (fun l x l0 hx => by change x - P x = _; rw [Pf l x l0 hx]; module) (fun l x _ hx => by change (1 / 4 : ℝ) • z x = _; rw [hx]; module)
      (fun l l0 => by
        have p : 0 < 1 + 1 / 4 * l := by positivity
        have u : 1 - (1 + 1 / 4 * l)⁻¹ = 1 / 4 * l / (1 + 1 / 4 * l) := by field_simp; ring
        rw [u, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact div_le_self (by positivity) (by linarith)) a
    rw [hd, hy]
    refine t.trans ?_
    change ‖(1 / 4 : ℝ) • z a‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (z.le_opNorm a) (by norm_num)
  have d2 : d = (1 / 4 : ℝ) • z a - (1 / 4 : ℝ) • z d := by
    rw [hd, map_sub]; linear_combination (norm := module) e
  have s : ⟪D y, y⟫ = ⟪D a, a⟫ - 1 / 2 * ⟪D a, z a⟫ + 1 / 2 * ⟪D a, z d⟫ + ⟪D d, d⟫ := by
    have y1 : y = a - d := by rw [hd]; module
    have k : ⟪D a, d⟫ = 1 / 4 * ⟪D a, z a⟫ - 1 / 4 * ⟪D a, z d⟫ := by
      conv_lhs => rw [d2]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have k' : ⟪D d, a⟫ = ⟪D a, d⟫ := by rw [Ds, real_inner_comm]
    rw [y1, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, k', k]; ring
  have c1 : |1 / 2 * ⟪D a, z d⟫| ≤ 1 / 8 * (‖D‖ * ‖z‖ ^ 2) * ‖a‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have zd : ‖z d‖ ≤ ‖z‖ * (1 / 4 * (‖z‖ * ‖a‖)) := (z.le_opNorm d).trans (mul_le_mul_of_nonneg_left d1 z0)
    have := (inner_le D a (z d)).trans (mul_le_mul_of_nonneg_left zd (by positivity))
    nlinarith
  have c2 : |⟪D d, d⟫| ≤ 1 / 16 * (‖D‖ * ‖z‖ ^ 2) * ‖a‖ ^ 2 := by
    refine (inner_le D _ _).trans ?_
    calc ‖D‖ * ‖d‖ * ‖d‖ ≤ ‖D‖ * (1 / 4 * (‖z‖ * ‖a‖)) * (1 / 4 * (‖z‖ * ‖a‖)) := by gcongr
      _ = _ := by ring
  have c3 : 3 / 16 * (‖D‖ * ‖z‖ ^ 2) * ‖a‖ ^ 2 ≤ 3 / 16 * ((‖Z‖ + ‖z‖) * ‖z‖ ^ 2) * ‖a‖ ^ 2 := by gcongr
  have t : ‖(2 : ℝ) • y - a‖ ^ 2 + ⟪Z y, y⟫ - (‖a‖ ^ 2 + ⟪Z a, a⟫ - ⟪z a, a⟫ - 1 / 2 * (⟪Z a, z a⟫ - ‖z a‖ ^ 2)) =
      1 / 2 * ⟪D a, z d⟫ + ⟪D d, d⟫ := by
    have k1 := Da y y
    have k2 := Da a a
    have k3 := Da a (z a)
    rw [real_inner_self_eq_norm_sq] at k3
    rw [q1]; linarith
  rw [t]
  exact (abs_add_le _ _).trans (by linarith)

end RTS.OtherKicks
