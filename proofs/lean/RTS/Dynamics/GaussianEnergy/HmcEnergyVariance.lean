import RTS.Dynamics.GaussianEnergy.HmcEnergyLimit

/-!
# Mean and variance of the HMC energy error at finite step size and dimension (paper: `thm:energy`(ii))

Position-Verlet HMC with unit mass on `N(0, I_D)`, `K` steps of size `h` with `K h = ϑ`. The mean and the variance of the energy
error are exact at every `0 < h < 2`, and the variance per `D h⁴` differs from `sin²ϑ/16` by at most `(1 + ϑ) h²/16` for
`h ≤ 1`, at every `D ≥ 1`.
-/

open MeasureTheory ProbabilityTheory Real

namespace RTS.HmcVariance

open HMCLimit

local notation "N" => gaussianReal 0 1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ}

/-- The energy error of `K` steps in dimension `D`. -/
noncomputable def W (h : ℝ) (K D : ℕ) (Z : ℕ → Ω → ℝ × ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range D, (energy ((verlet h)^[K] (Z i ω)) - energy (Z i ω))

/-- One coordinate, as a centered quadratic form plus its mean. -/
theorem coord_eq {h : ℝ} (h0 : 0 < h) (h2 : h < 2) (K : ℕ) (z : ℝ × ℝ) : energy ((verlet h)^[K] z) - energy z =
    quad (h ^ 2 / 8 * cx h (K * om h), h ^ 2 / 8 * cp (K * om h), h ^ 2 / 8 * cxp h (K * om h)) z +
      h ^ 4 * sin (K * om h) ^ 2 / (32 * chi h ^ 2) := by
  have c0 := chi_pos h0 h2
  have c2 := chi_sq h0 h2
  have hh : h ^ 2 = 4 * (1 - chi h ^ 2) := by linarith
  have h4 : h ^ 4 = h ^ 2 * (4 * (1 - chi h ^ 2)) := by rw [← hh]; ring
  rw [energy_error h0 h2, quad, cx, cp, cxp, h4]
  field_simp
  ring

/-- `thm:energy`(ii), exact form: `E W = D h⁴ sin²ϑ'/(32χ²)` and
`Var W = D h⁴ (2(1 + χ⁴) sin⁴ϑ' + χ² sin²(2ϑ'))/(64χ⁴)`, with `ϑ' = 2K arcsin(h/2)` and `χ² = 1 - h²/4`. -/
theorem moments_W (hZ : ∀ i, HasLaw (Z i) (Measure.prod N N) P) (hi : iIndepFun Z P) {h : ℝ} (h0 : 0 < h) (h2 : h < 2) (K D : ℕ) :
    MemLp (W h K D Z) 2 P ∧ ∫ ω, W h K D Z ω ∂P = D * (h ^ 4 * sin (K * om h) ^ 2 / (32 * chi h ^ 2)) ∧
      Var[W h K D Z; P] = D * (h ^ 4 / (64 * chi h ^ 4) * (2 * (1 + chi h ^ 4) * sin (K * om h) ^ 4 +
        chi h ^ 2 * sin (2 * (K * om h)) ^ 2)) := by
  have c0 := chi_pos h0 h2
  set c : ℝ × ℝ × ℝ := (h ^ 2 / 8 * cx h (K * om h), h ^ 2 / 8 * cp (K * om h), h ^ 2 / 8 * cxp h (K * om h)) with hc
  set m : ℝ := h ^ 4 * sin (K * om h) ^ 2 / (32 * chi h ^ 2) with hm
  have L : ∀ i, MemLp (fun ω => quad c (Z i ω) + m) 2 P := fun i => (coord hZ c i).1.add (memLp_const m)
  have e : W h K D Z = ∑ i ∈ Finset.range D, fun ω => quad c (Z i ω) + m := by
    funext ω; rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => coord_eq h0 h2 K (Z i ω)
  have mean : ∀ i, ∫ ω, (quad c (Z i ω) + m) ∂P = m := fun i => by
    rw [integral_add ((coord hZ c i).1.integrable (by norm_num)) (integrable_const _), (coord hZ c i).2.1]; simp
  have var : ∀ i, Var[fun ω => quad c (Z i ω) + m; P] = h ^ 4 / (64 * chi h ^ 4) * (2 * (1 + chi h ^ 4) * sin (K * om h) ^ 4 +
      chi h ^ 2 * sin (2 * (K * om h)) ^ 2) := fun i => by
    rw [variance_add_const (coord hZ c i).1.aestronglyMeasurable, (coord hZ c i).2.2, hc, cx, cp, cxp, sin_two_mul]
    field_simp
    ring
  refine ⟨e ▸ memLp_finsetSum' _ fun i _ => L i, ?_, ?_⟩
  · have e' : ∀ ω, W h K D Z ω = ∑ i ∈ Finset.range D, (quad c (Z i ω) + m) := fun ω => by rw [e, Finset.sum_apply]
    simp only [e']
    rw [integral_finsetSum _ fun i _ => (L i).integrable (by norm_num), Finset.sum_congr rfl fun i _ => mean i]
    simp
  · rw [e, IndepFun.variance_sum (fun i _ => L i) fun i _ j _ hij => ?_, Finset.sum_congr rfl fun i _ => var i]
    · simp
    · exact (hi.indepFun hij).comp ((measurable_quad c).add_const m) ((measurable_quad c).add_const m)

/-- `arcsin x ≤ x + x³` on `[0, 1/2]`. -/
theorem arcsin_near {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2) : x ≤ arcsin x ∧ arcsin x ≤ x + x ^ 3 := by
  have pi := pi_gt_three
  constructor
  · rw [le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩]; exact sin_le x0
  · have y0 : 0 ≤ x + x ^ 3 := by positivity
    have y1 : x + x ^ 3 ≤ 1 := by nlinarith [pow_le_pow_left₀ x0 x1 3]
    rcases y0.eq_or_lt with h | h
    · have : x = 0 := by nlinarith [pow_nonneg x0 3]
      rw [this]; simp
    rw [arcsin_le_iff_le_sin' ⟨by linarith, by linarith⟩]
    refine le_trans ?_ (sin_gt_sub_cube h).le
    have a : x ^ 2 ≤ 1 / 4 := by nlinarith
    have b : (x + x ^ 3) ^ 3 = x ^ 3 * (1 + x ^ 2) ^ 3 := by ring
    have c : (1 + x ^ 2) ^ 3 ≤ 4 := by nlinarith [sq_nonneg x, pow_le_pow_left₀ (by positivity : 0 ≤ 1 + x ^ 2) (by linarith : 1 + x ^ 2 ≤ 5 / 4) 3]
    rw [b]
    nlinarith [pow_nonneg x0 3, mul_le_mul_of_nonneg_left c (pow_nonneg x0 3)]

/-- The angle of the trajectory differs from `ϑ = K h` by at most `ϑ h²/4`. -/
theorem angle_near {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (K : ℕ) : |K * om h - K * h| ≤ K * h * h ^ 2 / 4 := by
  obtain ⟨a, b⟩ := arcsin_near (x := h / 2) (by linarith) (by linarith)
  have e : (K : ℝ) * om h - K * h = K * (2 * (arcsin (h / 2) - h / 2)) := by rw [om]; ring
  have K0 : (0 : ℝ) ≤ K := K.cast_nonneg
  rw [e, abs_of_nonneg (mul_nonneg K0 (by linarith))]
  calc (K : ℝ) * (2 * (arcsin (h / 2) - h / 2)) ≤ K * (2 * (h / 2) ^ 3) := by gcongr; linarith
    _ = _ := by ring

/-- `thm:energy`(ii): the variance per `D h⁴` is `sin²ϑ/16` up to `(1 + ϑ) h²/16`, at every `D ≥ 1`. -/
theorem profile (hZ : ∀ i, HasLaw (Z i) (Measure.prod N N) P) (hi : iIndepFun Z P) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (K : ℕ)
    {D : ℕ} (hD : 1 ≤ D) : |Var[W h K D Z; P] / (D * h ^ 4) - 1 / 16 * sin (K * h) ^ 2| ≤ (1 + K * h) / 16 * h ^ 2 := by
  have c0 := chi_pos h0 (by linarith)
  have c2 := chi_sq h0 (by linarith)
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have K0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have q : 3 / 4 ≤ chi h ^ 2 := by nlinarith
  have hs : h ^ 2 ≤ 1 := by nlinarith
  obtain ⟨-, -, V⟩ := moments_W hZ hi h0 (by linarith) K D
  have A := angle_near h0 h1 K
  set s := sin (K * om h) with hs'
  set r := cos (K * om h) with hr'
  have t : r ^ 2 = 1 - s ^ 2 := by have := sin_sq_add_cos_sq (K * om h); linarith
  have s1 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
  set y := (chi h ^ 2)⁻¹ with hy
  have y1 : 1 ≤ y := by rw [hy, one_le_inv₀ (by positivity)]; nlinarith
  have y2 : y ≤ 1 + h ^ 2 / 3 := by
    rw [hy, inv_le_iff_one_le_mul₀ (by positivity), c2]; nlinarith [sq_nonneg h, mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hs)]
  have eV : Var[W h K D Z; P] / (D * h ^ 4) = (2 * (y ^ 2 + 1) * s ^ 4 + 4 * y * (s ^ 2 * (1 - s ^ 2))) / 64 := by
    rw [V, sin_two_mul, ← hs', ← hr', hy, ← t]; field_simp; ring
  have d1 : |s ^ 2 - sin (K * h) ^ 2| ≤ K * h * h ^ 2 / 2 := by
    have l := abs_sin_sub_sin_le (K * om h) (K * h)
    have a1 := abs_sin_le_one (K * om h)
    have a2 := abs_sin_le_one (K * h)
    have e : s ^ 2 - sin (K * h) ^ 2 = (s - sin (K * h)) * (s + sin (K * h)) := by ring
    rw [e, abs_mul]
    have b : |s + sin (K * h)| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    nlinarith [abs_nonneg (s - sin (K * h)), abs_nonneg (s + sin (K * h))]
  have d2 : |(2 * (y ^ 2 + 1) * s ^ 4 + 4 * y * (s ^ 2 * (1 - s ^ 2))) / 64 - 1 / 16 * s ^ 2| ≤ h ^ 2 / 16 := by
    have e : (2 * (y ^ 2 + 1) * s ^ 4 + 4 * y * (s ^ 2 * (1 - s ^ 2))) / 64 - 1 / 16 * s ^ 2 =
        (y - 1) * (2 * (y + 1) * s ^ 4 + 4 * (s ^ 2 * (1 - s ^ 2))) / 64 := by ring
    have s4 : s ^ 4 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
    have u0 : 0 ≤ s ^ 2 * (1 - s ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
    have u1 : 2 * (y + 1) * s ^ 4 + 4 * (s ^ 2 * (1 - s ^ 2)) ≤ 9 := by
      nlinarith [sq_nonneg s, mul_nonneg (by linarith : 0 ≤ y - 1) (pow_nonneg (sq_nonneg s) 2), sq_nonneg (s ^ 2)]
    have u2 : 0 ≤ 2 * (y + 1) * s ^ 4 + 4 * (s ^ 2 * (1 - s ^ 2)) := by positivity
    rw [e, abs_of_nonneg (by have : 0 ≤ y - 1 := by linarith
                             positivity)]
    nlinarith [mul_le_mul (by linarith : y - 1 ≤ h ^ 2 / 3) u1 u2 (by positivity)]
  rw [eV]
  calc _ = |((2 * (y ^ 2 + 1) * s ^ 4 + 4 * y * (s ^ 2 * (1 - s ^ 2))) / 64 - 1 / 16 * s ^ 2) +
        1 / 16 * (s ^ 2 - sin (K * h) ^ 2)| := by congr 1; ring
    _ ≤ h ^ 2 / 16 + 1 / 16 * (K * h * h ^ 2 / 2) := by
        refine (abs_add_le _ _).trans (add_le_add d2 ?_)
        rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 16)]; gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg K0 h0.le) (sq_nonneg h)]

end RTS.HmcVariance
