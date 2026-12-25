import RTS.Adjusted.GeneralAcceptance.KickDerivative

/-!
# The radial part of the energy error at a midpoint (paper: `thm:acceptance`)

Let `u` be a direction, `e` the axis of the kick and `t = u · e`. The potential is replaced by its linear part `-a e · x`. Then the energy error of
a step with the midpoint direction `u` is `d` times the function `rad e u δ = log (Z u / Z (-u)) - δ e · (kick u - kick (-u))` of the rapidity `δ`.

* `rad_le`: `|rad e u δ| ≤ (4/3) |t| δ³` for every `δ ≥ 0`. The function vanishes at `δ = 0`, and its derivative is
  `δ ((e · kick u)² - (e · kick (-u))²)`, which is at most `4 |t| δ²`.
* `rad_grad`: `|sinh δ / Z - δ / Z²| ≤ 3 δ²` for `0 ≤ δ ≤ 1/2`, the factor in the gradient of the radial part of the potential.
-/

open Real Set
open scoped RealInnerProductSpace

namespace RTS.AccKickRad

open AccKick

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e u : E}

/-- `sinh x ≤ x cosh x`. -/
theorem sinh_le {x : ℝ} (x0 : 0 ≤ x) : sinh x ≤ x * cosh x := by
  have m : MonotoneOn (fun x : ℝ => x * cosh x - sinh x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy => ?_
    rw [interior_Ici, mem_Ioi] at hy
    have h : HasDerivAt (fun x : ℝ => x * cosh x - sinh x) (1 * cosh y + y * sinh y - cosh y) y :=
      ((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)
    rw [h.deriv]
    have := mul_nonneg hy.le (sinh_nonneg_iff.mpr hy.le)
    linarith
  have := m (mem_Ici.mpr le_rfl) (mem_Ici.mpr x0) x0
  simp only [zero_mul, sinh_zero, sub_zero] at this
  linarith

/-- The radial part of the energy error, divided by `d`. -/
noncomputable def rad (e u : E) (x : ℝ) : ℝ := log (Z x e u) - log (Z x e (-u)) - x * ⟪kick x e u - kick x e (-u), e⟫

theorem rad_zero : rad e u 0 = 0 := by simp [rad, Z]

theorem hasDerivAt_rad (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (x : ℝ) :
    HasDerivAt (rad e u) (x * (⟪kick x e (-u), e⟫ ^ 2 - ⟪kick x e u, e⟫ ^ 2) * -1) x := by
  have hu' : ‖-u‖ = 1 := by rwa [norm_neg]
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have l : ∀ {w : E}, ‖w‖ = 1 → HasDerivAt (fun t => log (Z t e w)) ⟪kick x e w, e⟫ x := fun {w} hw => by
    have := hasDerivAt_log_Z (e := e) (u := w) 1 x he hw
    simp only [mul_one, one_smul] at this
    rwa [real_inner_comm] at this
  have k : ∀ {w : E}, ‖w‖ = 1 → HasDerivAt (fun t => kick t e w) (e - ⟪kick x e w, e⟫ • kick x e w) x := fun {w} hw => by
    have := hasDerivAt_kick (e := e) (u := w) 1 x he hw
    simpa only [mul_one, one_smul] using this
  have i : HasDerivAt (fun t => ⟪kick t e u - kick t e (-u), e⟫)
      ⟪(e - ⟪kick x e u, e⟫ • kick x e u) - (e - ⟪kick x e (-u), e⟫ • kick x e (-u)), e⟫ x := by
    simpa using ((k hu).sub (k hu')).inner ℝ (hasDerivAt_const x e)
  refine (((l hu).sub (l hu')).sub ((hasDerivAt_id x).mul i)).congr_deriv ?_
  simp only [inner_sub_left, real_inner_smul_left, ee, id]
  ring

/-- The derivative of the radial part: `|(e·kick u)² - (e·kick (-u))²| ≤ 4 |t| x`. -/
theorem sq_sub_le (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {x : ℝ} (x0 : 0 ≤ x) :
    |⟪kick x e (-u), e⟫ ^ 2 - ⟪kick x e u, e⟫ ^ 2| ≤ 4 * |⟪u, e⟫| * x := by
  have hu' : ‖-u‖ = 1 := by rwa [norm_neg]
  have P := Z_pos x he hu
  have Q := Z_pos x he hu'
  rw [inner_kick x he, inner_kick x he]
  unfold Z at P Q ⊢
  rw [inner_neg_left] at Q ⊢
  have t1 := cos_le he hu
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪u, e⟫ := ⟨_, rfl⟩
  rw [← ht] at P Q t1 ⊢
  obtain ⟨c, hc⟩ : ∃ c, c = cosh x := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = sinh x := ⟨_, rfl⟩
  have cs : c ^ 2 = s ^ 2 + 1 := by rw [hc, hs]; exact cosh_sq x
  have c1 : 1 ≤ c := by rw [hc]; exact one_le_cosh x
  have s0 : 0 ≤ s := by rw [hs]; exact sinh_nonneg_iff.mpr x0
  have sx : s ≤ x * c := by rw [hc, hs]; exact sinh_le x0
  rw [← hc, ← hs] at P Q ⊢
  have t2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) t1
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - t ^ 2 := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; linarith
  have q1 : q ≤ 1 := by rw [hq]; nlinarith [sq_nonneg t]
  have PQ : (c + t * s) * (c + -t * s) = 1 + q * s ^ 2 := by rw [hq]; linear_combination cs
  have e1 : ((-t * c + s) / (c + -t * s)) ^ 2 - ((t * c + s) / (c + t * s)) ^ 2 = -(4 * t * (q * (c * s) / (1 + q * s ^ 2) ^ 2)) := by
    have a1 : (-t * c + s) / (c + -t * s) = (q * (c * s) - t) / (1 + q * s ^ 2) := by
      rw [← PQ, mul_comm (c + t * s), ← mul_div_mul_right _ _ P.ne']; congr 1; rw [hq]; linear_combination -t * cs
    have a2 : (t * c + s) / (c + t * s) = (q * (c * s) + t) / (1 + q * s ^ 2) := by
      rw [← PQ, ← mul_div_mul_right _ _ Q.ne']; congr 1; rw [hq]; linear_combination t * cs
    rw [a1, a2, div_pow, div_pow, ← sub_div, mul_div_assoc', ← neg_div]; congr 1; ring
  rw [e1, abs_neg, abs_mul, abs_mul, abs_of_pos (four_pos : (0 : ℝ) < 4)]
  have b : |q * (c * s) / (1 + q * s ^ 2) ^ 2| ≤ x := by
    have d0 : 0 < 1 + q * s ^ 2 := by positivity
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    calc q * (c * s) ≤ q * (c * (x * c)) := by gcongr
      _ = x * (q * c ^ 2) := by ring
      _ ≤ x * (1 + q * s ^ 2) ^ 2 := by
        gcongr
        have : 0 ≤ q * s ^ 2 := by positivity
        rw [cs]; nlinarith
  exact mul_le_mul_of_nonneg_left b (by positivity)

/-- **The radial part of the energy error is of third order in the rapidity**: at most `(4/3) |u · e| δ³`. -/
theorem rad_le (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {δ : ℝ} (δ0 : 0 ≤ δ) : |rad e u δ| ≤ 4 / 3 * |⟪u, e⟫| * δ ^ 3 := by
  have hB : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 4 / 3 * |⟪u, e⟫| * x ^ 3) (4 * |⟪u, e⟫| * x ^ 2) x := fun x =>
    ((hasDerivAt_pow 3 x).const_mul (4 / 3 * |⟪u, e⟫|)).congr_deriv (by push_cast; ring)
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := δ) (f := rad e u)
    (fun x _ => (hasDerivAt_rad he hu x).continuousAt.continuousWithinAt) (fun x _ => (hasDerivAt_rad he hu x).hasDerivWithinAt)
    (by simp [rad_zero]) hB (fun x hx => ?_) (right_mem_Icc.mpr δ0)
  rw [Real.norm_eq_abs, mul_neg_one, abs_neg, abs_mul, abs_of_nonneg hx.1]
  calc x * _ ≤ x * (4 * |⟪u, e⟫| * x) := mul_le_mul_of_nonneg_left (sq_sub_le he hu hx.1) hx.1
    _ = _ := by ring

/-- The factor of `e · ζ` in the gradient of the radial part of the potential on the sphere of directions. -/
theorem rad_grad (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {δ : ℝ} (δ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    |sinh δ * (Z δ e u)⁻¹ - δ * (Z δ e u)⁻¹ ^ 2| ≤ 3 * δ ^ 2 := by
  have a := abs_of_nonneg δ0
  have i0 := inv_pos.mpr (Z_pos δ he hu)
  have i1 := (inv_Z_le δ he hu).trans (exp_le (a.trans_le hδ))
  have i2 := abs_inv_Z_sub δ he hu
  rw [a] at i2
  have x1 := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := δ) (by rw [a]; linarith))).2
  have x2 := add_one_le_exp (-δ)
  have s1 : sinh δ - δ ≤ δ ^ 2 / 2 := by rw [sinh_eq]; linarith
  have s0 : 0 ≤ sinh δ - δ := by have := self_le_sinh_iff.mpr δ0; linarith
  have e1 : sinh δ * (Z δ e u)⁻¹ - δ * (Z δ e u)⁻¹ ^ 2 = (sinh δ - δ) * (Z δ e u)⁻¹ - δ * (Z δ e u)⁻¹ * ((Z δ e u)⁻¹ - 1) := by ring
  rw [e1]
  have b1 : |(sinh δ - δ) * (Z δ e u)⁻¹| ≤ δ ^ 2 / 2 * (33 / 20) := by
    rw [abs_mul, abs_of_nonneg s0, abs_of_pos i0]; gcongr
  have b2 : |δ * (Z δ e u)⁻¹ * ((Z δ e u)⁻¹ - 1)| ≤ δ * (33 / 20) * (13 / 10 * δ) := by
    rw [abs_mul, abs_mul, a, abs_of_pos i0]
    gcongr
    exact i2.trans (exp_sub_one_le δ0 hδ)
  refine (abs_sub _ _).trans ((add_le_add b1 b2).trans ?_)
  nlinarith [sq_nonneg δ]

end RTS.AccKickRad
