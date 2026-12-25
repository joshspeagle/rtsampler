import RTS.Adjusted.GeneralAcceptance.AcceptanceTargetFamilies

/-!
# A target with two modes in the class of the acceptance theorem (paper: text after `thm:acceptance`)

`mixture`: the mixture of the normal laws `N(μ, I)` and `N(-μ, I)` with equal weights is in the class `Smo` with `M = 1 + |μ|²` and
`N = (4/5) |μ|³`, so `N ≤ (4/5) M^{3/2}` for every `μ` (`mixture_ratio`). The potential is not convex for `|μ| > 1` (`not_convex`). So the bound
for the rejection rate needs neither independent coordinates nor a log-concave target.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace RTS.AccExMix

open AccDefs AccExRidge AccExClass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The potential `|x|²/2 - log cosh(μ·x)`. -/
noncomputable def mix (μ : E) (x : E) : ℝ := ‖x‖ ^ 2 / 2 - log (cosh ⟪μ, x⟫)

/-- Its score. -/
noncomputable def mixs (μ : E) (x : E) : E := tanh ⟪μ, x⟫ • μ - x

/-- `e^{-U}` is the density of the mixture of `N(μ, I)` and `N(-μ, I)` with equal weights, up to a constant factor. -/
theorem density (μ x : E) : exp (-mix μ x) = exp (‖μ‖ ^ 2 / 2) * ((exp (-(‖x - μ‖ ^ 2 / 2)) + exp (-(‖x + μ‖ ^ 2 / 2))) / 2) := by
  have e1 : exp (-mix μ x) = exp (-(‖x‖ ^ 2 / 2)) * cosh ⟪μ, x⟫ := by
    rw [mix, neg_sub, sub_eq_add_neg, exp_add, exp_log (cosh_pos _), mul_comm]
  rw [e1, cosh_eq, norm_sub_sq_real, norm_add_sq_real, real_inner_comm, ← mul_div_assoc, ← mul_div_assoc, mul_add, mul_add, ← exp_add, ← exp_add, ← exp_add,
    ← exp_add]
  congr 3 <;> ring

theorem log1 (t : ℝ) : HasDerivAt (fun t => -log (cosh t)) (-tanh t) t := by
  refine ((hasDerivAt_cosh t).log (cosh_pos t).ne').neg.congr_deriv ?_
  rw [tanh_eq_sinh_div_cosh]

theorem tanh1 (t : ℝ) : HasDerivAt tanh (1 - tanh t ^ 2) t := by
  have h : tanh = fun x => sinh x / cosh x := funext tanh_eq_sinh_div_cosh
  have c := (cosh_pos t).ne'
  rw [h]
  refine ((hasDerivAt_sinh t).fun_div (hasDerivAt_cosh t) c).congr_deriv ?_
  field_simp

theorem log2 (t : ℝ) : HasDerivAt (fun t => -tanh t) (tanh t ^ 2 - 1) t := (tanh1 t).neg.congr_deriv (by ring)

theorem log3 (t : ℝ) : HasDerivAt (fun t => tanh t ^ 2 - 1) (2 * tanh t * (1 - tanh t ^ 2)) t := by
  refine (((tanh1 t).pow 2).sub_const 1).congr_deriv ?_
  simp

theorem bounds (t : ℝ) : |tanh t ^ 2 - 1| ≤ 1 ∧ |2 * tanh t * (1 - tanh t ^ 2)| ≤ 4 / 5 := by
  have h := tanh_sq_lt_one t
  obtain ⟨p, hp⟩ : ∃ p, p = tanh t := ⟨_, rfl⟩
  rw [← hp] at h ⊢
  refine ⟨by rw [abs_le]; constructor <;> nlinarith [sq_nonneg p], abs_le_of_sq_le_sq ?_ (by norm_num)⟩
  have e : (2 * p * (1 - p ^ 2)) ^ 2 = 4 * p ^ 2 * (1 - p ^ 2) ^ 2 := by ring
  rw [e]
  nlinarith [mul_nonneg (sq_nonneg (p ^ 2 - 1 / 3)) (by nlinarith : (0 : ℝ) ≤ 4 / 3 - p ^ 2)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **A mixture of two normal laws** is in the class of the acceptance theorem for every distance of the two centers. -/
theorem mixture (μ : E) : Smo (mix μ) (mixs μ) (1 + ‖μ‖ ^ 2) (4 / 5 * ‖μ‖ ^ 3) := by
  have eU : pot (ContinuousLinearMap.id ℝ E) (fun _ : Unit => μ) (fun _ t => -log (cosh t)) = mix μ := by
    ext x; simp [pot, mix]; ring
  have es : sco (ContinuousLinearMap.id ℝ E) (fun _ : Unit => μ) (fun _ t => -log (cosh t)) = mixs μ := by
    ext1 x; simp only [sco, mixs, (iter log1 log2 log3).1]; simp; abel
  have cl : Continuous fun t => -log (cosh t) := continuous_iff_continuousAt.mpr fun t => (log1 t).continuousAt
  have ct : Continuous tanh := continuous_iff_continuousAt.mpr fun t => (tanh1 t).continuousAt
  have R : Ridge (ContinuousLinearMap.id ℝ E) (fun _ : Unit => μ) (fun _ t => -log (cosh t)) 1 1 (4 / 5) ‖μ‖ (‖μ‖ ^ 2) :=
    { sym := fun x z => rfl
      quad := ContinuousLinearMap.norm_id_le
      C3 := fun _ => smooth_of log1 log2 log3 (by fun_prop)
      snd := fun _ t => by rw [(iter log1 log2 log3).2.1]; exact (bounds t).1
      thd := fun _ t => by rw [(iter log1 log2 log3).2.2]; exact (bounds t).2
      len := fun _ => le_rfl
      frame := fun x => by
        simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
        rw [← mul_pow, ← sq_abs]; gcongr; exact abs_real_inner_le_norm _ _
      m₂0 := zero_le_one, m₃0 := by norm_num, A0 := norm_nonneg _, Λ0 := sq_nonneg _, pos := by positivity
      int := by
        refine int_of_growth (cont_pot fun _ => cl) (c := 1 / 4) (B := ‖μ‖ ^ 2) (by norm_num) fun x => ?_
        rw [eU, mix]
        have h1 : log (cosh ⟪μ, x⟫) ≤ |⟪μ, x⟫| := by
          rw [log_le_iff_le_exp (cosh_pos _), ← cosh_abs, cosh_eq]
          have : exp (-|⟪μ, x⟫|) ≤ exp |⟪μ, x⟫| := exp_le_exp.mpr (by linarith [abs_nonneg ⟪μ, x⟫])
          linarith
        have h2 := abs_real_inner_le_norm μ x
        nlinarith [sq_nonneg (‖x‖ - 2 * ‖μ‖)] }
  have h := R.smo
  rw [eU, es] at h
  convert h using 1 <;> ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The ratio of the two constants does not depend on the distance of the centers. -/
theorem mixture_ratio (μ : E) : 4 / 5 * ‖μ‖ ^ 3 ≤ 4 / 5 * (1 + ‖μ‖ ^ 2) ^ (3 / 2 : ℝ) := by
  rw [pow_eq (by positivity)]
  have : ‖μ‖ ≤ √(1 + ‖μ‖ ^ 2) := le_sqrt_of_sq_le (by linarith)
  gcongr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The potential is not convex** if the centers are at a distance of more than one from the origin. -/
theorem not_convex {μ : E} (hμ : 1 < ‖μ‖) : ¬ConvexOn ℝ Set.univ (mix μ) := fun hc => by
  obtain ⟨m, hm⟩ : ∃ m, m = ‖μ‖ ^ 2 := ⟨_, rfl⟩
  have m1 : 1 < m := by rw [hm]; nlinarith
  obtain ⟨z, hz⟩ : ∃ z, z = √(m - 1) := ⟨_, rfl⟩
  have z0 : 0 < z := by rw [hz]; exact sqrt_pos.mpr (by linarith)
  have zz : z ^ 2 = m - 1 := by rw [hz, sq_sqrt (by linarith)]
  have i1 : ⟪μ, (z / m) • μ⟫ = z := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← hm]; field_simp
  have n1 : ‖(z / m) • μ‖ ^ 2 = z ^ 2 / m := by rw [norm_smul, mul_pow, ← hm, Real.norm_eq_abs, sq_abs]; field_simp
  have c1 : 1 + z ^ 2 / 2 ≤ cosh z := by
    have h1 : cosh z = 1 + 2 * sinh (z / 2) ^ 2 := by
      have h := cosh_two_mul (z / 2)
      rw [cosh_sq, show 2 * (z / 2) = z by ring] at h; linarith
    have h2 : z / 2 ≤ sinh (z / 2) := self_le_sinh_iff.mpr (by positivity)
    have h3 : (z / 2) ^ 2 ≤ sinh (z / 2) ^ 2 := by gcongr
    linarith
  have l1 : 1 - (cosh z)⁻¹ ≤ log (cosh z) := one_sub_inv_le_log_of_pos (cosh_pos _)
  have l2 : z ^ 2 / m / 2 < 1 - (cosh z)⁻¹ := by
    have h : (cosh z)⁻¹ ≤ (1 + z ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) c1
    have h2 : z ^ 2 / m / 2 < 1 - (1 + z ^ 2 / 2)⁻¹ := by
      rw [zz]
      have p : 0 < 1 + (m - 1) / 2 := by linarith
      rw [lt_sub_iff_add_lt, div_div, inv_eq_one_div, div_add_div _ _ (by positivity) p.ne', div_lt_one (by positivity)]
      nlinarith
    linarith
  have low : mix μ ((z / m) • μ) < 0 := by rw [mix, i1, n1]; linarith
  have h := hc.2 (Set.mem_univ ((z / m) • μ)) (Set.mem_univ (-((z / m) • μ))) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e0 : (1 / 2 : ℝ) • ((z / m) • μ) + (1 / 2 : ℝ) • -((z / m) • μ) = 0 := by rw [smul_neg, add_neg_cancel]
  have ev : mix μ (-((z / m) • μ)) = mix μ ((z / m) • μ) := by simp only [mix, norm_neg, inner_neg_right, cosh_neg]
  have m0 : mix μ 0 = 0 := by simp [mix]
  rw [e0, ev, m0, smul_eq_mul] at h
  linarith

end RTS.AccExMix
