import RTS.Collapse.RankTwoThree.StrongScoreGenerator

/-!
# Bounds for the factors of the target (paper: `res:collapse-three`, unbounded data scores)

`factor`: for a potential with `m |y|² ≤ -y·s(x₀ + y)` and `|Ds| ≤ M`, the potential difference and the squared score are comparable.
`dem`, `dem_quad`, `dem_norm`: the derivative of the score of a factor on a subspace. `d_nu`, `d_mu`: derivatives of the two functions of
the squared score that enter the test function.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RankStrongFactor

open Sampler AnisoModes AnisoTransverse RankThree

theorem factor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : H → ℝ} (hL : ContDiff ℝ 1 L) {s : H → H}
    (hs : ContDiff ℝ 1 s) (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {x₀ : H} {m M : ℝ} (hm0 : 0 < m)
    (hm : ∀ x, m * ‖x - x₀‖ ^ 2 ≤ -⟪x - x₀, s x⟫) (hM : ∀ x, ‖fderiv ℝ s x‖ ≤ M) (z0 : s x₀ = 0) (x : H) :
    0 ≤ L x - L x₀ ∧ m * ‖s x‖ ^ 2 ≤ 2 * M ^ 2 * (L x - L x₀) ∧ 2 * m ^ 2 * (L x - L x₀) ≤ M * ‖s x‖ ^ 2 := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀)
  have h1 : ∀ x, ‖s x‖ ≤ M * ‖x - x₀‖ := fun x => by
    have := (convex_univ (𝕜 := ℝ) (E := H)).norm_image_sub_le_of_norm_fderiv_le (f := s) (C := M)
      (fun y _ => (hs.differentiable one_ne_zero) y) (fun y _ => hM y) (Set.mem_univ x₀) (Set.mem_univ x)
    rwa [z0, sub_zero] at this
  have h2 : ∀ x, m * ‖x - x₀‖ ≤ ‖s x‖ := fun x => by
    have h3 := (hm x).trans ((neg_le_abs _).trans (abs_real_inner_le_norm (x - x₀) (s x)))
    rcases eq_or_lt_of_le (norm_nonneg (x - x₀)) with h | h
    · rw [← h, mul_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_left ?_ h
      linarith
  have h3 : ∀ x, -⟪x - x₀, s x⟫ ≤ M * ‖x - x₀‖ ^ 2 := fun x => by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    have := mul_le_mul_of_nonneg_left (h1 x) (norm_nonneg (x - x₀))
    linarith
  obtain ⟨r1, r2⟩ := ray hL gr hm h3 x
  have n0 := norm_nonneg (x - x₀)
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ m / 2 * ‖x - x₀‖ ^ 2 := by positivity
    linarith
  · have h4 : ‖s x‖ ^ 2 ≤ (M * ‖x - x₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h1 x) 2
    have h5 := mul_le_mul_of_nonneg_left h4 hm0.le
    have h6 := mul_le_mul_of_nonneg_left (by linarith : m / 2 * ‖x - x₀‖ ^ 2 ≤ L x - L x₀) (by positivity : 0 ≤ 2 * M ^ 2)
    linarith
  · have h4 : (m * ‖x - x₀‖) ^ 2 ≤ ‖s x‖ ^ 2 := pow_le_pow_left₀ (by positivity) (h2 x) 2
    have h5 := mul_le_mul_of_nonneg_left h4 M0
    have h6 := mul_le_mul_of_nonneg_left (by linarith : L x - L x₀ ≤ M / 2 * ‖x - x₀‖ ^ 2) (by positivity : 0 ≤ 2 * m ^ 2)
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section sub
variable {W : Submodule ℝ E}

/-- The score of a factor on `W`, as a function on the whole space. -/
noncomputable def em (s : W → W) (x : E) : E := (s (W.orthogonalProjectionOnto x) : E)

variable {s : W → W} {M : ℝ}

theorem contDiff_em {n : WithTop ℕ∞} (hs : ContDiff ℝ n s) : ContDiff ℝ n (em s) :=
  W.subtypeL.contDiff.comp (hs.comp W.orthogonalProjectionOnto.contDiff)

theorem em_mem (s : W → W) (x : E) : em s x ∈ W := (s _).2

theorem norm_em (s : W → W) (x : E) : ‖em s x‖ = ‖s (W.orthogonalProjectionOnto x)‖ := rfl

theorem dem (hs : ContDiff ℝ 1 s) (x u : E) : fderiv ℝ (em s) x u =
    (fderiv ℝ s (W.orthogonalProjectionOnto x) (W.orthogonalProjectionOnto u) : E) := by
  have h1 : HasFDerivAt (fun x : E => s (W.orthogonalProjectionOnto x))
      ((fderiv ℝ s (W.orthogonalProjectionOnto x)).comp (W.orthogonalProjectionOnto : E →L[ℝ] W)) x :=
    ((hs.differentiable one_ne_zero) _).hasFDerivAt.comp x W.orthogonalProjectionOnto.hasFDerivAt
  have h2 : HasFDerivAt (em s) (W.subtypeL.comp ((fderiv ℝ s (W.orthogonalProjectionOnto x)).comp
      (W.orthogonalProjectionOnto : E →L[ℝ] W))) x := W.subtypeL.hasFDerivAt.comp x h1
  rw [h2.fderiv]; rfl

theorem dem_mem (hs : ContDiff ℝ 1 s) (x u : E) : fderiv ℝ (em s) x u ∈ W := by rw [dem hs]; exact (_ : W).2

theorem dem_norm (hs : ContDiff ℝ 1 s) (hM : ∀ x, ‖fderiv ℝ s x‖ ≤ M) (x u : E) :
    ‖fderiv ℝ (em s) x u‖ ≤ M * ‖W.starProjection u‖ := by
  rw [dem hs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))

theorem dem_quad (hs : ContDiff ℝ 1 s) (hM : ∀ x, ‖fderiv ℝ s x‖ ≤ M) (x u : E) :
    |⟪u, fderiv ℝ (em s) x u⟫| ≤ M * qd W u := by
  have h1 : ⟪u, fderiv ℝ (em s) x u⟫ = ⟪W.starProjection u, fderiv ℝ (em s) x u⟫ := by
    rw [symm_proj, W.starProjection_eq_self_iff.mpr (dem_mem hs x u)]
  rw [h1, qd_eq]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := mul_le_mul_of_nonneg_left (dem_norm hs hM x u) (norm_nonneg (W.starProjection u))
  linarith

theorem inner_em_sq (s : W → W) (x u : E) : ⟪u, em s x⟫ ^ 2 ≤ ‖em s x‖ ^ 2 * qd W u := by
  have h1 : ⟪u, em s x⟫ = ⟪W.starProjection u, em s x⟫ := by
    rw [symm_proj, W.starProjection_eq_self_iff.mpr (em_mem s x)]
  rw [h1, qd_eq, ← mul_pow, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [mul_comm]; exact abs_real_inner_le_norm _ _

end sub

/-- Derivative of a function of `a² |v(x)|²`. -/
theorem d_sq {v : E → E} (hv : ContDiff ℝ 1 v) (a : ℝ) {φ : ℝ → ℝ} {φ' : ℝ} {x : E}
    (hφ : HasDerivAt φ φ' (a ^ 2 * ‖v x‖ ^ 2)) (u : E) :
    fderiv ℝ (fun x => φ (a ^ 2 * ‖v x‖ ^ 2)) x u = φ' * (2 * a ^ 2 * ⟪v x, fderiv ℝ v x u⟫) := by
  have h1 := ((((hv.differentiable one_ne_zero) x).hasFDerivAt).norm_sq).const_mul (a ^ 2)
  have h2 := hφ.comp_hasFDerivAt x h1
  have h3 : fderiv ℝ (fun x => φ (a ^ 2 * ‖v x‖ ^ 2)) x = _ := h2.fderiv
  rw [h3]
  change φ' * (a ^ 2 * (2 • ⟪v x, fderiv ℝ v x u⟫)) = _
  rw [nsmul_eq_mul]; push_cast; ring

/-- `ν = (1 + 4 a² |v|²)^{-1/2}`. -/
noncomputable def nuf (a : ℝ) (v : E → E) (x : E) : ℝ := (√(1 + 4 * (a ^ 2 * ‖v x‖ ^ 2)))⁻¹

/-- `μ = (1/3) / (1 + √(1 + a² |v|²))`. -/
noncomputable def muf (a : ℝ) (v : E → E) (x : E) : ℝ := 1 / 3 * (1 + √(1 + a ^ 2 * ‖v x‖ ^ 2))⁻¹

variable {n : WithTop ℕ∞} {v : E → E} {a : ℝ}

theorem contDiff_nuf (hv : ContDiff ℝ n v) : ContDiff ℝ n (nuf a v) := by
  have h : ContDiff ℝ n fun x => 1 + 4 * (a ^ 2 * ‖v x‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.mul (hv.norm_sq ℝ)))
  have p : ∀ x, 0 < 1 + 4 * (a ^ 2 * ‖v x‖ ^ 2) := fun x => by positivity
  exact (h.sqrt fun x => (p x).ne').inv fun x => (Real.sqrt_pos.mpr (p x)).ne'

theorem contDiff_muf (hv : ContDiff ℝ n v) : ContDiff ℝ n (muf a v) := by
  have h : ContDiff ℝ n fun x => 1 + a ^ 2 * ‖v x‖ ^ 2 := contDiff_const.add (contDiff_const.mul (hv.norm_sq ℝ))
  have p : ∀ x, 0 < 1 + a ^ 2 * ‖v x‖ ^ 2 := fun x => by positivity
  exact contDiff_const.mul ((contDiff_const.add (h.sqrt fun x => (p x).ne')).inv fun x => by positivity)

theorem nuf_facts (a : ℝ) (v : E → E) (x : E) : 0 < nuf a v x ∧ nuf a v x ^ 2 * (1 + 4 * (a ^ 2 * ‖v x‖ ^ 2)) = 1 := by
  have p : 0 < 1 + 4 * (a ^ 2 * ‖v x‖ ^ 2) := by positivity
  refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr p), ?_⟩
  rw [nuf, inv_pow, Real.sq_sqrt p.le]; exact inv_mul_cancel₀ p.ne'

theorem d_nu (hv : ContDiff ℝ 1 v) (x u : E) :
    fderiv ℝ (nuf a v) x u = -(4 * nuf a v x ^ 3 * (a ^ 2 * ⟪v x, fderiv ℝ v x u⟫)) := by
  have p : 0 < 1 + 4 * (a ^ 2 * ‖v x‖ ^ 2) := by positivity
  have sp := Real.sqrt_pos.mpr p
  have h : HasDerivAt (fun t : ℝ => (√(1 + 4 * t))⁻¹) (-(2 * nuf a v x ^ 3)) (a ^ 2 * ‖v x‖ ^ 2) := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + 4 * t) 4 (a ^ 2 * ‖v x‖ ^ 2) := by
      simpa using ((hasDerivAt_id (a ^ 2 * ‖v x‖ ^ 2)).const_mul 4).const_add 1
    refine ((h1.sqrt p.ne').fun_inv sp.ne').congr_deriv ?_
    rw [nuf]; field_simp; ring
  have := d_sq hv a h u
  change fderiv ℝ (fun x => (√(1 + 4 * (a ^ 2 * ‖v x‖ ^ 2)))⁻¹) x u = _
  rw [this]; ring

theorem d_mu (hv : ContDiff ℝ 1 v) (x u : E) {R : ℝ} (hR : R = √(1 + a ^ 2 * ‖v x‖ ^ 2)) :
    fderiv ℝ (muf a v) x u = -(1 / 3 * (a ^ 2 * ⟪v x, fderiv ℝ v x u⟫) / (R * (1 + R) ^ 2)) := by
  have p : 0 < 1 + a ^ 2 * ‖v x‖ ^ 2 := by positivity
  have sp : 0 < R := by rw [hR]; exact Real.sqrt_pos.mpr p
  have h : HasDerivAt (fun t : ℝ => 1 / 3 * (1 + √(1 + t))⁻¹) (-(1 / (6 * R * (1 + R) ^ 2))) (a ^ 2 * ‖v x‖ ^ 2) := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 (a ^ 2 * ‖v x‖ ^ 2) := by
      simpa using (hasDerivAt_id (a ^ 2 * ‖v x‖ ^ 2)).const_add 1
    refine ((((h1.sqrt p.ne').const_add 1).fun_inv (by positivity)).const_mul (1 / 3)).congr_deriv ?_
    rw [← hR]; field_simp; norm_num
  have := d_sq hv a h u
  change fderiv ℝ (fun x => 1 / 3 * (1 + √(1 + a ^ 2 * ‖v x‖ ^ 2))⁻¹) x u = _
  rw [this]; field_simp; ring

/-- The correction from the derivative of `ν`: with `S = a |v|` and `|a Dv u| ≤ E'` one has `S |u·∇ν| ≤ E'`. -/
theorem nu_small (hv : ContDiff ℝ 1 v) (a0 : 0 ≤ a) {x u : E} {D p : ℝ} (hD : a * ‖fderiv ℝ v x u‖ ≤ D) (hp : |p| ≤ a * ‖v x‖) :
    |p * fderiv ℝ (nuf a v) x u| ≤ D := by
  obtain ⟨n0, n1⟩ := nuf_facts a v x
  have D0 : 0 ≤ D := le_trans (by positivity) hD
  obtain ⟨S, hS⟩ : ∃ S, S = a * ‖v x‖ := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have n1' : nuf a v x ^ 2 * (1 + 4 * S ^ 2) = 1 := by rw [hS, mul_pow]; exact n1
  have ν1 : nuf a v x ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg (nuf a v x)) (sq_nonneg S)]
  have h1 : |a ^ 2 * ⟪v x, fderiv ℝ v x u⟫| ≤ S * D := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
    calc a ^ 2 * |⟪v x, fderiv ℝ v x u⟫| ≤ a ^ 2 * (‖v x‖ * ‖fderiv ℝ v x u‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg a)
      _ = S * (a * ‖fderiv ℝ v x u‖) := by rw [hS]; ring
      _ ≤ S * D := mul_le_mul_of_nonneg_left hD S0
  rw [d_nu hv, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 4 * nuf a v x ^ 3)]
  calc |p| * (4 * nuf a v x ^ 3 * |a ^ 2 * ⟪v x, fderiv ℝ v x u⟫|) ≤ S * (4 * nuf a v x ^ 3 * (S * D)) :=
        mul_le_mul (by rw [hS]; exact hp) (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity) S0
    _ = (nuf a v x ^ 2 * (4 * S ^ 2)) * (nuf a v x * D) := by ring
    _ ≤ 1 * (1 * D) := mul_le_mul (by nlinarith [sq_nonneg (nuf a v x)]) (mul_le_mul_of_nonneg_right ν1 D0) (by positivity) zero_le_one
    _ = D := by ring

/-- The same for `μ`: `S² |u·∇μ| ≤ E' / 3`. -/
theorem mu_small (hv : ContDiff ℝ 1 v) (a0 : 0 ≤ a) {x u : E} {D p : ℝ} (hD : a * ‖fderiv ℝ v x u‖ ≤ D) (hp : |p| ≤ a * ‖v x‖) :
    |p ^ 2 * fderiv ℝ (muf a v) x u| ≤ D / 3 := by
  obtain ⟨R, hR⟩ : ∃ R, R = √(1 + a ^ 2 * ‖v x‖ ^ 2) := ⟨_, rfl⟩
  have P : 0 < 1 + a ^ 2 * ‖v x‖ ^ 2 := by positivity
  have R0 : 0 < R := by rw [hR]; exact Real.sqrt_pos.mpr P
  obtain ⟨S, hS⟩ : ∃ S, S = a * ‖v x‖ := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have R2 : R ^ 2 = 1 + S ^ 2 := by rw [hR, Real.sq_sqrt P.le, hS]; ring
  have SR : S ≤ R := by nlinarith
  have D0 : 0 ≤ D := le_trans (by positivity) hD
  have h1 : |a ^ 2 * ⟪v x, fderiv ℝ v x u⟫| ≤ S * D := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
    calc a ^ 2 * |⟪v x, fderiv ℝ v x u⟫| ≤ a ^ 2 * (‖v x‖ * ‖fderiv ℝ v x u‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg a)
      _ = S * (a * ‖fderiv ℝ v x u‖) := by rw [hS]; ring
      _ ≤ S * D := mul_le_mul_of_nonneg_left hD S0
  have h2 : p ^ 2 ≤ S ^ 2 := by rw [← sq_abs, hS]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [d_mu hv x u hR, abs_mul, abs_of_nonneg (sq_nonneg p), abs_neg, abs_div, abs_mul (1 / 3), abs_of_pos (by norm_num : (0:ℝ) < 1 / 3),
    abs_of_pos (by positivity : 0 < R * (1 + R) ^ 2), ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h3 : p ^ 2 * |a ^ 2 * ⟪v x, fderiv ℝ v x u⟫| ≤ S ^ 2 * (S * D) := mul_le_mul h2 h1 (abs_nonneg _) (sq_nonneg _)
  have h4 : S ^ 2 * S ≤ (1 + R) ^ 2 * R := mul_le_mul (by nlinarith) SR S0 (by positivity)
  have h5 := mul_le_mul_of_nonneg_right h4 D0
  linarith

end RTS.RankStrongFactor
