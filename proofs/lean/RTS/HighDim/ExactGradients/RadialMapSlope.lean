import RTS.HighDim.ExactGradients.ReducedFlowNoReturn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-!
# The slope of the radial map at the typical shell (paper: `sec:s-mode`, `sec:f-equilibrium`)

A trajectory of duration `ϑ` with exact scores and a full refresh maps the squared distance `R = |x|²/D` in high dimension to
`T(R) = m_ϑ + q_ϑ²`, where `m' = 2 q m`, `q' = 1 - m` and `(m_0, q_0) = (R, 0)`. In the coordinates `(R_t, q_t) = (m_t + q_t², q_t)` this
solution is `RadiusFlow.Phi t R`, and `T(R) = (Phi ϑ R).1`. The map has the fixed point one.

* `expansion`: `T(R) = 1 + cos(√2 ϑ) (R - 1)` up to an error of at most `√2 |ϑ| (R - 1)²/R`, for every `R > 0` and every `ϑ`.
* `slope`: `T` has the derivative `cos(√2 ϑ)` at one. `slope_printed` is the same statement for solutions `(m, q)` of the printed equations.
* `slope_distance`: the map `r ↦ T(r²)^{1/2}` of the distances has the same derivative at one.
* `slope_end`, `slope_lt_one`: the derivative is `-1` at `ϑ = π/√2`, and its absolute value is below one for `0 < ϑ < π/√2`.
* `slope_quarter`: for quarter turns the derivative is `-0.606` to three digits.

Proof. The quantity `m + q² - log m` is conserved, which gives `q_t² ≤ R - 1 - log R ≤ (R - 1)²/R` at every time. Along the flow the
derivative of `(R_t - 1) cos(√2 (ϑ - t)) + √2 q_t sin(√2 (ϑ - t))` is `√2 q_t² sin(√2 (ϑ - t))`. The value at `t = ϑ` is `T(R) - 1`, and the
value at `t = 0` is `(R - 1) cos(√2 ϑ)`.
-/

open Real Set Filter Topology Asymptotics

namespace RTS.RadialMapSlope

open RadiusFlow SturmFlow

/-- The cosine component stays small near the typical shell. -/
theorem cosine_sq_le {R : ℝ} (hR : 0 < R) (t : ℝ) : (Phi t R).2 ^ 2 ≤ (R - 1) ^ 2 / R := by
  obtain ⟨z0, hz⟩ := Phi_spec hR.le
  have w := W_flow hz (by rw [z0]) t
  simp only [z0, W] at w
  obtain ⟨m, hm⟩ : ∃ m, m = (Phi t R).1 - (Phi t R).2 ^ 2 := ⟨_, rfl⟩
  have e : m * exp (-(Phi t R).1) = R * exp (-R) := by rw [hm]; linarith
  have m0 : 0 < m := pos_of_mul_pos_left (by rw [e]; positivity) (exp_pos (-(Phi t R).1)).le
  have l := congrArg log e
  rw [log_mul m0.ne' (exp_pos _).ne', log_mul hR.ne' (exp_pos _).ne', log_exp, log_exp] at l
  have a := log_le_sub_one_of_pos m0
  have b := log_le_sub_one_of_pos (inv_pos.mpr hR)
  rw [log_inv] at b
  have c : (R - 1) ^ 2 / R = R - 2 + R⁻¹ := by field_simp; ring
  linarith

/-- **Expansion of the radial map at one.** For every `ϑ` and every `R > 0` the squared distance after the duration `ϑ` differs from
`1 + cos(√2 ϑ) (R - 1)` by at most `√2 |ϑ| (R - 1)²/R`. -/
theorem expansion (ϑ : ℝ) {R : ℝ} (hR : 0 < R) :
    |(Phi ϑ R).1 - (1 + cos (√2 * ϑ) * (R - 1))| ≤ √2 * |ϑ| * ((R - 1) ^ 2 / R) := by
  obtain ⟨z0, hz⟩ := Phi_spec hR.le
  have s : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  have d : ∀ t, HasDerivAt (fun t => ((Phi t R).1 - 1) * cos (√2 * (ϑ - t)) + √2 * (Phi t R).2 * sin (√2 * (ϑ - t)))
      (√2 * (Phi t R).2 ^ 2 * sin (√2 * (ϑ - t))) t := fun t => by
    have l : HasDerivAt (fun t => √2 * (ϑ - t)) (-√2) t := by simpa using ((hasDerivAt_id t).const_sub ϑ).const_mul √2
    refine ((((fst_deriv hz t).sub_const 1).fun_mul l.cos).fun_add (((snd_deriv hz t).const_mul √2).fun_mul l.sin)).congr_deriv ?_
    linear_combination (-(Phi t R).2 * cos (√2 * (ϑ - t))) * s
  have b := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (x := 0) (y := ϑ) (C := √2 * ((R - 1) ^ 2 / R))
    (fun t _ => (d t).hasDerivWithinAt) (fun t _ => ?_) (mem_univ _) (mem_univ _)
  · simp only [z0, sub_self, mul_zero, cos_zero, sin_zero, sub_zero, mul_one, add_zero, zero_mul, norm_eq_abs] at b
    calc _ = |(Phi ϑ R).1 - 1 - (R - 1) * cos (√2 * ϑ)| := by congr 1; ring
      _ ≤ _ := b
      _ = _ := by ring
  · rw [norm_mul, norm_mul, norm_pow, norm_eq_abs, norm_eq_abs, norm_eq_abs, sq_abs, abs_of_pos (sqrt_pos.mpr two_pos)]
    exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans (by gcongr; exact cosine_sq_le hR t)

theorem fixed (ϑ : ℝ) : (Phi ϑ 1).1 = 1 := by
  have := expansion ϑ one_pos
  simpa [sub_eq_zero] using this

/-- **The slope of the radial map.** For every duration `ϑ` the map `R ↦ T(R)` of the squared distances, `T(R) = (Phi ϑ R).1`, has the
derivative `cos(√2 ϑ)` at its fixed point one. -/
theorem slope (ϑ : ℝ) : HasDerivAt (fun R => (Phi ϑ R).1) (cos (√2 * ϑ)) 1 := by
  rw [hasDerivAt_iff_isLittleO]
  have o : (fun R : ℝ => (R - 1) ^ 2) =o[𝓝 1] fun R => R - 1 := by
    have := (isLittleO_pow_id one_lt_two (𝕜 := ℝ)).comp_tendsto (tendsto_sub_nhds_zero_iff.mpr (tendsto_id (x := 𝓝 (1 : ℝ))))
    exact this
  refine IsBigO.trans_isLittleO (IsBigO.of_bound (2 * (√2 * |ϑ|)) ?_) o
  filter_upwards [lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with R hR
  have e : (Phi ϑ R).1 - (Phi ϑ 1).1 - (R - 1) • cos (√2 * ϑ) = (Phi ϑ R).1 - (1 + cos (√2 * ϑ) * (R - 1)) := by
    rw [fixed, smul_eq_mul]; ring
  rw [e, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sq_nonneg (R - 1))]
  refine (expansion ϑ (by linarith)).trans ?_
  have : (R - 1) ^ 2 / R ≤ 2 * (R - 1) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (R - 1)]
  calc _ ≤ √2 * |ϑ| * (2 * (R - 1) ^ 2) := by gcongr
    _ = _ := by ring

/-- **The slope for the printed equations.** For every `R > 0` let `(m, q)` solve `m' = 2 q m`, `q' = 1 - m` from `(R, 0)`. Then
`R ↦ m_ϑ + q_ϑ²` has the derivative `cos(√2 ϑ)` at one. -/
theorem slope_printed {m q : ℝ → ℝ → ℝ} (start : ∀ R, 0 < R → m R 0 = R ∧ q R 0 = 0)
    (dm : ∀ R, 0 < R → ∀ t, HasDerivAt (m R) (2 * q R t * m R t) t) (dq : ∀ R, 0 < R → ∀ t, HasDerivAt (q R) (1 - m R t) t) (ϑ : ℝ) :
    HasDerivAt (fun R => m R ϑ + q R ϑ ^ 2) (cos (√2 * ϑ)) 1 := by
  refine (slope ϑ).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds one_pos] with R hR
  obtain ⟨m0, q0⟩ := start R hR
  have h := RadialChain.flowR_unique (c := 1) (z := fun t => (m R t + q R t ^ 2, q R t)) (fun t => by
    refine (((dm R hR t).fun_add ((dq R hR t).fun_pow 2)).prodMk (dq R hR t)).congr_deriv ?_
    ext <;> simp [field]
    ring) (by simp [m0, q0, hR.le]) ϑ
  simp only [m0, q0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  exact congrArg Prod.fst h

/-- **The slope for the distances.** The map `r ↦ T(r²)^{1/2}` of the distances, divided by `√D`, has the derivative `cos(√2 ϑ)` at one. -/
theorem slope_distance (ϑ : ℝ) : HasDerivAt (fun r => √(Phi ϑ (r ^ 2)).1) (cos (√2 * ϑ)) 1 := by
  have a : HasDerivAt (fun r : ℝ => r ^ 2) 2 1 := by simpa using hasDerivAt_pow 2 (1 : ℝ)
  have b : HasDerivAt (fun R => (Phi ϑ R).1) (cos (√2 * ϑ)) ((1 : ℝ) ^ 2) := by rw [one_pow]; exact slope ϑ
  refine ((b.comp 1 a).sqrt (by simp [fixed])).congr_deriv ?_
  simp [fixed]

/-- **The end of the range.** The derivative is `-1` at `ϑ = π/√2`. -/
theorem slope_end : cos (√2 * (π / √2)) = -1 := by
  rw [mul_div_cancel₀ _ (sqrt_pos.mpr two_pos).ne', cos_pi]

/-- **Local contraction.** For `0 < ϑ < π/√2` the absolute value of the derivative is below one. -/
theorem slope_lt_one {ϑ : ℝ} (h0 : 0 < ϑ) (h1 : ϑ < π / √2) : |cos (√2 * ϑ)| < 1 := by
  have s2 := sqrt_pos.mpr (two_pos (α := ℝ))
  rw [lt_div_iff₀ s2] at h1
  have s := sin_pos_of_pos_of_lt_pi (x := √2 * ϑ) (by positivity) (by linarith)
  rw [← sq_lt_one_iff_abs_lt_one]
  nlinarith [sin_sq_add_cos_sq (√2 * ϑ)]

/-- **Quarter turns.** For `ϑ = π/2` the derivative is `-0.606` to three digits. -/
theorem slope_quarter : |cos (√2 * (π / 2)) - -0.606| < 0.0005 := by
  have s1 : (1.41421 : ℝ) < √2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have s2 : √2 < 1.41422 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  obtain ⟨y, hy⟩ : ∃ y, y = √2 * (π / 2) - π / 2 := ⟨_, rfl⟩
  have y1 : 0.65063 < y := by rw [hy]; nlinarith
  have y2 : y < 0.65066 := by rw [hy]; nlinarith
  rw [show √2 * (π / 2) = y + π / 2 by rw [hy]; ring, cos_add_pi_div_two]
  have a := sum_lt_sin_of_pos (x := y) (n := 4) (by linarith) (by decide) (by norm_num)
  have b := sin_lt_sub_cube_add_pow_five (x := y) (by linarith)
  norm_num [Finset.sum_range_succ] at a
  have l : ∀ n : ℕ, 0.65063 ^ n ≤ y ^ n := fun n => pow_le_pow_left₀ (by norm_num) y1.le n
  have u : ∀ n : ℕ, y ^ n ≤ 0.65066 ^ n := fun n => pow_le_pow_left₀ (by linarith) y2.le n
  have l3 := l 3
  have l5 := l 5
  have u3 := u 3
  have u5 := u 5
  have u7 := u 7
  norm_num at l3 l5 u3 u5 u7
  rw [abs_lt]
  constructor <;> linarith

end RTS.RadialMapSlope
