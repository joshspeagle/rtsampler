import RTS.Bias.BiasRemarks.RadialQuarticMoments
import RTS.HighDim.ProductQuartic.AnharmonicityProduct

/-!
# The anharmonicity ratio of the radial quartic (paper: Section 2.4, after `thm:omega-L`)

`radial_quartic`: on `L(x) = |x|²/2 + |x|⁴/(4D) + κ` in dimension `D ≥ 2`, with `κ` the normalising constant (`exists_norm`),
the ratio satisfies `0 ≤ Ω_FL⁴/Ω_L⁴ - 1 ≤ 826/D`.
`fun_M`: the mean of polynomials in `ρ = |x|²/D` satisfies the identities that `TextCleanRadialPoly.ratio_bound` uses. The integration by parts
is the fundamental theorem of calculus for the radius.
-/

open Real MeasureTheory Measure ProbabilityTheory Set Filter Topology Polynomial
open scoped ENNReal RealInnerProductSpace

namespace RTS.TextCleanRadial

open Sampler TextCleanRadialPoly
open FlowOmega (dot om2 om4 ctr fld)
open FlowLaplace (piL)

/-! ### Integrals over the radius -/

/-- The density as a function of the radius. -/
noncomputable def wt (D κ r : ℝ) : ℝ := exp (-(r ^ 2 / 2 + r ^ 4 / (4 * D) + κ))

theorem int_poly {D : ℝ} (hD : 0 < D) (κ : ℝ) (q : ℝ[X]) : Integrable fun r : ℝ => q.eval r * wt D κ r := by
  have mon : ∀ k : ℕ, Integrable fun r : ℝ => r ^ k * wt D κ r := by
    intro k
    have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := k)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith)).norm.const_mul (exp (-κ))
    refine h.mono' (by unfold wt; fun_prop) (.of_forall fun r => ?_)
    rw [norm_mul, norm_mul, Real.rpow_natCast, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [wt, norm_of_nonneg (exp_pos _).le, norm_of_nonneg (exp_pos _).le, ← exp_add]
    refine exp_le_exp.mpr ?_
    have : 0 ≤ r ^ 4 / (4 * D) := by positivity
    linarith
  have e : (fun r => q.eval r * wt D κ r) = fun r => ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (r ^ i * wt D κ r) := by
    funext r
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun i _ => (mon i).const_mul _

theorem hasDerivAt_wt (D κ r : ℝ) : HasDerivAt (wt D κ) (-(r + r ^ 3 / D) * wt D κ r) r := by
  have h1 : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2 + r ^ 4 / (4 * D) + κ)) (-(r + r ^ 3 / D)) r := by
    have a := ((hasDerivAt_pow 2 r).div_const 2).add ((hasDerivAt_pow 4 r).div_const (4 * D))
    refine (a.add_const κ).neg.congr_deriv ?_
    rcases eq_or_ne D 0 with h | h
    · subst h; simp
    · field_simp; norm_num; ring
  exact h1.exp.congr_deriv (by unfold wt; ring)

/-- The fundamental theorem of calculus for `P · wt` on `(0, ∞)`. -/
theorem ftc {D : ℝ} (hD : 0 < D) (κ : ℝ) (P : ℝ[X]) (h0 : P.eval 0 = 0) :
    ∫ r in Ioi (0 : ℝ), (derivative P - P * (X + C (1 / D) * X ^ 3)).eval r * wt D κ r = 0 := by
  have d : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r => P.eval r * wt D κ r)
      ((derivative P - P * (X + C (1 / D) * X ^ 3)).eval r * wt D κ r) r := fun r _ => by
    refine ((P.hasDerivAt r).mul (hasDerivAt_wt D κ r)).congr_deriv ?_
    simp only [eval_sub, eval_mul, eval_add, eval_X, eval_C, eval_pow]; ring
  have i1 := (int_poly hD κ (derivative P - P * (X + C (1 / D) * X ^ 3))).integrableOn (s := Ioi 0)
  have i2 := (int_poly hD κ P).integrableOn (s := Ioi 0)
  have c : Continuous fun r => P.eval r * wt D κ r := by unfold wt; fun_prop
  rw [integral_Ioi_of_hasDerivAt_of_tendsto c.continuousWithinAt d i1 (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi d i1 i2), h0]
  simp

/-! ### The target -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The radial quartic potential of the paper with a normalising constant. -/
noncomputable def Lq (κ : ℝ) (x : E) : ℝ := ‖x‖ ^ 2 / 2 + ‖x‖ ^ 4 / (4 * (Module.finrank ℝ E : ℝ)) + κ

/-- The scaled squared radius `|x|²/D`. -/
noncomputable def rr (x : E) : ℝ := ‖x‖ ^ 2 / (Module.finrank ℝ E : ℝ)

theorem rr_nonneg (x : E) : 0 ≤ rr x := by unfold rr; positivity

theorem exp_Lq (κ : ℝ) (x : E) : exp (-Lq κ x) = wt (Module.finrank ℝ E) κ ‖x‖ := rfl

theorem contDiff_Lq (κ : ℝ) : ContDiff ℝ 3 (Lq (E := E) κ) := by
  have h : ContDiff ℝ 3 fun x : E => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
  have e : Lq (E := E) κ = fun x => ‖x‖ ^ 2 / 2 + (‖x‖ ^ 2) ^ 2 / (4 * (Module.finrank ℝ E : ℝ)) + κ := by
    funext x; unfold Lq; ring
  rw [e]
  exact ((h.div_const _).add ((h.pow 2).div_const _)).add contDiff_const

/-- The score is `-(1 + |x|²/D) x`. -/
theorem grad_Lq (κ : ℝ) (x : E) : gradient (Lq κ) x = (1 + rr x) • x := by
  have h : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have g : HasDerivAt (fun R : ℝ => R / 2 + R ^ 2 / (4 * (Module.finrank ℝ E : ℝ)) + κ)
      (1 / 2 + ‖x‖ ^ 2 / (2 * (Module.finrank ℝ E : ℝ))) (‖x‖ ^ 2) := by
    refine ((((hasDerivAt_id (‖x‖ ^ 2)).div_const 2).add ((hasDerivAt_pow 2 (‖x‖ ^ 2)).div_const _)).add_const κ).congr_deriv ?_
    norm_num; ring
  have k := g.comp_hasFDerivAt x h
  have e : ((fun R : ℝ => R / 2 + R ^ 2 / (4 * (Module.finrank ℝ E : ℝ)) + κ) ∘ fun x : E => ‖x‖ ^ 2) = Lq κ := by
    funext y; simp only [Function.comp_apply, Lq]; ring
  rw [e] at k
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine k.congr_fderiv ?_
  ext v
  simp only [_root_.smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul,
    nsmul_eq_mul, rr]
  push_cast; ring

/-- The Hessian in the direction `u`. -/
theorem hess_Lq (κ : ℝ) (x u : E) : fderiv ℝ (fderiv ℝ (Lq κ)) x u u =
    (1 + rr x) * ‖u‖ ^ 2 + 2 / (Module.finrank ℝ E : ℝ) * ⟪u, x⟫ ^ 2 := by
  rw [TextCleanProduct.second_eq (contDiff_Lq κ)]
  have h : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E => 1 + rr y) ((Module.finrank ℝ E : ℝ)⁻¹ • (2 • innerSL ℝ x)) x := by
    have := (h.const_smul (Module.finrank ℝ E : ℝ)⁻¹).const_add 1
    refine this.congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp only [rr, smul_eq_mul, Pi.smul_apply]; ring
  have h2 := h1.smul (hasFDerivAt_id x)
  have e : (fun y : E => gradient (Lq κ) y) = fun y => (1 + rr y) • y := funext fun y => grad_Lq κ y
  have h3 : ShadowThm.Hess (Lq κ) x = fderiv ℝ (fun y : E => (1 + rr y) • y) x := by rw [ShadowThm.Hess, ← e]
  have h4 : fderiv ℝ (fun y : E => (1 + rr y) • y) x = _ := h2.fderiv
  rw [h3, h4]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, id_eq, inner_add_left, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, real_inner_self_eq_norm_sq]
  rw [real_inner_comm x u]
  push_cast; ring

variable [MeasurableSpace E] [BorelSpace E]

section moments
variable (κ : ℝ)

theorem meas_Lq : Measurable (Lq (E := E) κ) := (contDiff_Lq κ).continuous.measurable

variable [Nontrivial E]

theorem fin_pos : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos

/-- The integrand of a polynomial in `ρ` as a polynomial in the radius. -/
theorem comp_eval (p : ℝ[X]) (r : ℝ) (n : ℕ) (D : ℝ) :
    r ^ n • (p.eval (r ^ 2 / D) * wt D κ r) = (X ^ n * p.comp (C (1 / D) * X ^ 2)).eval r * wt D κ r := by
  simp only [smul_eq_mul, eval_mul, eval_pow, eval_X, eval_comp, eval_C]
  rw [show 1 / D * r ^ 2 = r ^ 2 / D by ring]; ring

theorem int_pi (p : ℝ[X]) : Integrable (fun x : E => p.eval (rr x)) (piL (Lq κ)) := by
  have hm : Measurable fun x : E => ENNReal.ofReal (exp (-Lq κ x)) := ((meas_Lq κ).neg.exp).ennreal_ofReal
  rw [piL, integrable_withDensity_iff_integrable_smul' hm (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e : (fun x : E => (ENNReal.ofReal (exp (-Lq κ x))).toReal • p.eval (rr x)) =
      fun x => (fun r : ℝ => p.eval (r ^ 2 / (Module.finrank ℝ E : ℝ)) * wt (Module.finrank ℝ E) κ r) ‖x‖ := by
    funext x
    rw [ENNReal.toReal_ofReal (exp_pos _).le, exp_Lq, smul_eq_mul, mul_comm]; rfl
  rw [e, integrable_fun_norm_addHaar volume (f := fun r : ℝ => p.eval (r ^ 2 / (Module.finrank ℝ E : ℝ)) * wt (Module.finrank ℝ E) κ r)]
  simp only [comp_eval]
  exact (int_poly fin_pos κ _).integrableOn

theorem integral_pi (p : ℝ[X]) : ∫ x : E, p.eval (rr x) ∂piL (Lq κ) =
    Module.finrank ℝ E • (volume : Measure E).real (Metric.ball 0 1) •
      ∫ r in Ioi (0 : ℝ), (X ^ (Module.finrank ℝ E - 1) * p.comp (C (1 / (Module.finrank ℝ E : ℝ)) * X ^ 2)).eval r * wt (Module.finrank ℝ E) κ r := by
  have hm : Measurable fun x : E => ENNReal.ofReal (exp (-Lq κ x)) := ((meas_Lq κ).neg.exp).ennreal_ofReal
  rw [piL, integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e : (fun x : E => (ENNReal.ofReal (exp (-Lq κ x))).toReal • p.eval (rr x)) =
      fun x => (fun r : ℝ => p.eval (r ^ 2 / (Module.finrank ℝ E : ℝ)) * wt (Module.finrank ℝ E) κ r) ‖x‖ := by
    funext x
    rw [ENNReal.toReal_ofReal (exp_pos _).le, exp_Lq, smul_eq_mul, mul_comm]; rfl
  rw [e, integral_fun_norm_addHaar volume (fun r : ℝ => p.eval (r ^ 2 / (Module.finrank ℝ E : ℝ)) * wt (Module.finrank ℝ E) κ r)]
  simp only [comp_eval]

/-- Integration by parts for polynomials in `ρ`. -/
theorem ibp (h : ℝ[X]) :
    ∫ x : E, ((1 - X - X ^ 2) * h + C (2 / (Module.finrank ℝ E : ℝ)) * (X * derivative h)).eval (rr x) ∂piL (Lq κ) = 0 := by
  have D0 := fin_pos (E := E)
  rw [integral_pi]
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℝ E = m + 1 := ⟨Module.finrank ℝ E - 1, by have := Module.finrank_pos (R := ℝ) (M := E); omega⟩
  have hD : (Module.finrank ℝ E : ℝ) = m + 1 := by rw [hm]; push_cast; ring
  have k := ftc D0 κ (X ^ (m + 1) * h.comp (C (1 / (Module.finrank ℝ E : ℝ)) * X ^ 2)) (by simp)
  have e : ∀ r : ℝ, (derivative (X ^ (m + 1) * h.comp (C (1 / (Module.finrank ℝ E : ℝ)) * X ^ 2)) -
      X ^ (m + 1) * h.comp (C (1 / (Module.finrank ℝ E : ℝ)) * X ^ 2) * (X + C (1 / (Module.finrank ℝ E : ℝ)) * X ^ 3)).eval r *
        wt (Module.finrank ℝ E) κ r =
      (Module.finrank ℝ E : ℝ) * ((X ^ (Module.finrank ℝ E - 1) * ((1 - X - X ^ 2) * h + C (2 / (Module.finrank ℝ E : ℝ)) * (X * derivative h)).comp
        (C (1 / (Module.finrank ℝ E : ℝ)) * X ^ 2)).eval r * wt (Module.finrank ℝ E) κ r) := by
    intro r
    have hs : Module.finrank ℝ E - 1 = m := by omega
    rw [hs]
    simp only [derivative_mul, derivative_X_pow, derivative_comp, derivative_C, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_comp,
      eval_one, eval_zero, Nat.add_sub_cancel, zero_mul, zero_add]
    set ρ := 1 / (Module.finrank ℝ E : ℝ) * r ^ 2 with hρ
    set H := h.eval ρ
    set H' := (derivative h).eval ρ
    push_cast
    rw [← hD]
    have q1 : (Module.finrank ℝ E : ℝ) * ρ = r ^ 2 := by rw [hρ]; field_simp
    have q2 : r + 1 / (Module.finrank ℝ E : ℝ) * r ^ 3 = r * (1 + ρ) := by rw [hρ]; ring
    have q3 : (Module.finrank ℝ E : ℝ) * (2 / (Module.finrank ℝ E : ℝ) * (ρ * H')) = 2 * ρ * H' := by field_simp
    rw [q2]
    have q4 : r ^ (m + 1) * (1 / (Module.finrank ℝ E : ℝ) * (2 * r) * H') = r ^ m * (2 * ρ * H') := by rw [hρ, pow_succ]; ring
    have q5 : r ^ (m + 1) * H * (r * (1 + ρ)) = r ^ m * ((Module.finrank ℝ E : ℝ) * ρ * (1 + ρ) * H) := by rw [q1, pow_succ]; ring
    norm_num
    linear_combination wt (Module.finrank ℝ E) κ r * (q4 - q5 - r ^ m * q3)
  simp only [e] at k
  rw [integral_const_mul] at k
  rw [(mul_eq_zero.mp k).resolve_left D0.ne']
  simp

/-- The mean of a polynomial in `ρ`, as a linear functional. -/
noncomputable def M : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x : E, p.eval (rr x) ∂piL (Lq κ)
  map_add' p q := by simp only [eval_add]; exact integral_add (int_pi κ p) (int_pi κ q)
  map_smul' c p := by simp only [eval_smul, smul_eq_mul, RingHom.id_apply]; exact integral_const_mul _ _

theorem M_apply (p : ℝ[X]) : M (E := E) κ p = ∫ x : E, p.eval (rr x) ∂piL (Lq κ) := rfl

theorem fun_M (hD : 2 ≤ Module.finrank ℝ E) [IsProbabilityMeasure (piL (Lq (E := E) κ))] : Fun (Module.finrank ℝ E) (M (E := E) κ) where
  two := by exact_mod_cast hD
  one := by rw [M_apply]; simp
  pos p h := integral_nonneg fun x => h _ (rr_nonneg x)
  ibp h := by
    have := ibp (E := E) κ h
    rw [← M_apply, map_add, Fun.smul] at this
    linarith

end moments

/-! ### The flow -/

section flow
variable (κ : ℝ)

theorem first (z : Phase E) : dot (fld (Lq κ)) (Lq κ) 1 z = (1 + rr z.1) * ⟪(z.2 : E), z.1⟫ := by
  rw [FlowLaplace.dot_one (contDiff_Lq κ), grad_Lq, real_inner_smul_right]

theorem second (z : Phase E) : dot (fld (Lq κ)) (Lq κ) 2 z =
    ((1 + rr z.1) - (cod E : ℝ)⁻¹ * (1 + rr z.1) ^ 2 * ‖z.1‖ ^ 2) +
      (2 / (Module.finrank ℝ E : ℝ) + (cod E : ℝ)⁻¹ * (1 + rr z.1) ^ 2) * ⟪(z.2 : E), z.1⟫ ^ 2 := by
  rw [FlowLaplace.dot_two (contDiff_Lq κ), grad_Lq, real_inner_smul_right, hess_Lq, norm_dir, norm_smul, mul_pow, norm_eq_abs, sq_abs]
  ring

variable [Nontrivial E]

/-- The mean over the direction of the squared first derivative. -/
theorem avg_first (x : E) : ∫ u : Dir E, dot (fld (Lq κ)) (Lq κ) 1 (x, u) ^ 2 ∂unif E = Jp.eval (rr x) := by
  have e : ∀ u : Dir E, dot (fld (Lq κ)) (Lq κ) 1 (x, u) ^ 2 = (1 + rr x) ^ 2 * ⟪(u : E), x⟫ ^ 2 := fun u => by rw [first]; ring
  simp only [e]
  rw [integral_const_mul, SphereMoments.second, Jp]
  simp only [eval_mul, eval_add, eval_one, eval_X, eval_pow]; rfl

/-- The mean over the direction of the squared second derivative. -/
theorem avg_second (hD : 2 ≤ Module.finrank ℝ E) (x : E) :
    ∫ u : Dir E, dot (fld (Lq κ)) (Lq κ) 2 (x, u) ^ 2 ∂unif E = (Tp (Module.finrank ℝ E)).eval (rr x) := by
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have hc : (cod E : ℝ) = Module.finrank ℝ E - 1 := by rw [cod, Nat.cast_sub (by omega)]; simp
  set A := (1 + rr x) - (cod E : ℝ)⁻¹ * (1 + rr x) ^ 2 * ‖x‖ ^ 2 with hA
  set B := 2 / (Module.finrank ℝ E : ℝ) + (cod E : ℝ)⁻¹ * (1 + rr x) ^ 2 with hB
  have e : ∀ u : Dir E, dot (fld (Lq κ)) (Lq κ) 2 (x, u) ^ 2 =
      A ^ 2 + (2 * A * B * ⟪(u : E), x⟫ ^ 2 + B ^ 2 * ⟪(u : E), x⟫ ^ 4) := fun u => by rw [second]; ring
  have i2 : Integrable (fun u : Dir E => 2 * A * B * ⟪(u : E), x⟫ ^ 2) (unif E) := SphereMoments.integrable_dir (by fun_prop)
  have i4 : Integrable (fun u : Dir E => B ^ 2 * ⟪(u : E), x⟫ ^ 4) (unif E) := SphereMoments.integrable_dir (by fun_prop)
  have i6 : Integrable (fun u : Dir E => 2 * A * B * ⟪(u : E), x⟫ ^ 2 + B ^ 2 * ⟪(u : E), x⟫ ^ 4) (unif E) := i2.add i4
  simp only [e]
  rw [integral_add (integrable_const _) i6, integral_add i2 i4, integral_const_mul, integral_const_mul, SphereMoments.second,
    SphereMoments.fourth, integral_const, probReal_univ, one_smul]
  have hr : ‖x‖ ^ 2 = Module.finrank ℝ E * rr x := by unfold rr; field_simp
  have hr4 : ‖x‖ ^ 4 = (Module.finrank ℝ E * rr x) ^ 2 := by rw [← hr]; ring
  rw [hr4, hA, hB, hr, hc]
  simp only [Tp, Gp, Bp, eval_mul, eval_add, eval_sub, eval_one, eval_X, eval_pow, eval_C]
  set D := (Module.finrank ℝ E : ℝ)
  have d0 : D ≠ 0 := by linarith
  have d1 : D - 1 ≠ 0 := by linarith
  have d2 : D + 2 ≠ 0 := by linarith
  field_simp
  ring

/-- A polynomial in `ρ` over the stationary law. -/
theorem int_rho (p : ℝ[X]) : Integrable (fun z : Phase E => p.eval (rr z.1)) (rho (Lq κ)) := by
  rw [FlowLaplace.rho_eq]; exact (int_pi κ p).comp_fst _

theorem abs_q_le (z : Phase E) : ⟪(z.2 : E), z.1⟫ ^ 2 ≤ Module.finrank ℝ E * rr z.1 := by
  have h := abs_real_inner_le_norm (z.2 : E) z.1
  rw [norm_dir, one_mul] at h
  have : (Module.finrank ℝ E : ℝ) * rr z.1 = ‖z.1‖ ^ 2 := by have := fin_pos (E := E); unfold rr; field_simp
  rw [this, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem cont_dot {k : ℕ} (hk : k ≤ 2) : Continuous (dot (fld (Lq (E := E) κ)) (Lq κ) k) := by
  have h : Continuous fun z : Phase E => ⟪(z.2 : E), z.1⟫ := by fun_prop
  have r : Continuous fun z : Phase E => rr z.1 := by unfold rr; fun_prop
  interval_cases k
  · have : dot (fld (Lq (E := E) κ)) (Lq κ) 0 = fun z : Phase E => Lq κ z.1 := by
      funext z; rw [FlowOmega.dot_eq (FlowOmega.contDiff_fld (contDiff_Lq κ)) (contDiff_Lq κ) (by norm_num)]; rfl
    rw [this]; exact (contDiff_Lq κ).continuous.comp continuous_fst
  · rw [_root_.funext (first κ)]; fun_prop
  · rw [_root_.funext (second κ)]; fun_prop

theorem int_first : Integrable (fun z : Phase E => dot (fld (Lq κ)) (Lq κ) 1 z ^ 2) (rho (Lq κ)) := by
  refine (int_rho κ ((1 + X) ^ 2 * (C (Module.finrank ℝ E : ℝ) * X))).mono' ((cont_dot κ (by norm_num)).pow 2).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [norm_of_nonneg (sq_nonneg _), first, mul_pow]
  simp only [eval_mul, eval_add, eval_one, eval_X, eval_pow, eval_C]
  exact mul_le_mul_of_nonneg_left (abs_q_le z) (sq_nonneg _)

theorem int_second : Integrable (fun z : Phase E => dot (fld (Lq κ)) (Lq κ) 2 z ^ 2) (rho (Lq κ)) := by
  set D := (Module.finrank ℝ E : ℝ) with hD
  have D0 : 0 < D := fin_pos
  refine (int_rho κ (((1 + X) + (C (cod E : ℝ)⁻¹ * (1 + X) ^ 2 * (C D * X)) +
    (C (2 / D) + C (cod E : ℝ)⁻¹ * (1 + X) ^ 2) * (C D * X)) ^ 2)).mono' ((cont_dot κ le_rfl).pow 2).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [norm_of_nonneg (sq_nonneg _), second, ← sq_abs]
  simp only [eval_mul, eval_add, eval_one, eval_X, eval_pow, eval_C]
  have hq := abs_q_le z
  have hq0 : 0 ≤ ⟪(z.2 : E), z.1⟫ ^ 2 := sq_nonneg _
  have r0 := rr_nonneg z.1
  have hr : ‖z.1‖ ^ 2 = D * rr z.1 := by rw [show rr z.1 = ‖z.1‖ ^ 2 / D from rfl]; field_simp
  have c0 : 0 ≤ (cod E : ℝ)⁻¹ := by positivity
  rw [hr]
  set q := ⟪(z.2 : E), z.1⟫ ^ 2
  set c := (cod E : ℝ)⁻¹
  set r := rr z.1
  refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) 2
  · have h1 : 0 ≤ (2 / D + c * (1 + r) ^ 2) * q := by positivity
    have h2 : 0 ≤ (2 / D + c * (1 + r) ^ 2) * (D * r) := by positivity
    nlinarith
  · have h1 : (2 / D + c * (1 + r) ^ 2) * q ≤ (2 / D + c * (1 + r) ^ 2) * (D * r) := by gcongr
    have h2 : 0 ≤ c * (1 + r) ^ 2 * (D * r) := by positivity
    nlinarith

theorem mean_first : ∫ z, dot (fld (Lq κ)) (Lq κ) 1 z ^ 2 ∂rho (Lq (E := E) κ) = M (E := E) κ Jp := by
  haveI : SFinite (piL (Lq (E := E) κ)) := by unfold piL; infer_instance
  have h := int_first (E := E) κ
  rw [FlowLaplace.rho_eq] at h ⊢
  rw [integral_prod _ h, M_apply]
  exact integral_congr_ae (.of_forall fun x => avg_first κ x)

theorem mean_second (hD : 2 ≤ Module.finrank ℝ E) :
    ∫ z, dot (fld (Lq κ)) (Lq κ) 2 z ^ 2 ∂rho (Lq (E := E) κ) = M (E := E) κ (Tp (Module.finrank ℝ E)) := by
  haveI : SFinite (piL (Lq (E := E) κ)) := by unfold piL; infer_instance
  have h := int_second (E := E) κ
  rw [FlowLaplace.rho_eq] at h ⊢
  rw [integral_prod _ h, M_apply]
  exact integral_congr_ae (.of_forall fun x => avg_second κ hD x)

theorem Lq_eq (x : E) : Lq κ x = (TextCleanRadialPoly.Lp (Module.finrank ℝ E)).eval (rr x) + κ := by
  have D0 := fin_pos (E := E)
  simp only [TextCleanRadialPoly.Lp, Lq, eval_mul, eval_add, eval_X, eval_pow, eval_C, rr]
  field_simp; ring

theorem variance [IsProbabilityMeasure (piL (Lq (E := E) κ))] :
    Var[fun z : Phase E => Lq κ z.1; rho (Lq κ)] =
      M (E := E) κ ((TextCleanRadialPoly.Lp (Module.finrank ℝ E) - C (M (E := E) κ (TextCleanRadialPoly.Lp (Module.finrank ℝ E)))) ^ 2) := by
  have hp : IsProbabilityMeasure (rho (Lq (E := E) κ)) := by rw [FlowLaplace.rho_eq]; infer_instance
  rw [FlowOmega.var_eq (contDiff_Lq κ)]
  have m : ∫ z : Phase E, Lq κ z.1 ∂rho (Lq κ) = M (E := E) κ (TextCleanRadialPoly.Lp (Module.finrank ℝ E)) + κ := by
    rw [FlowLaplace.rho_eq, integral_fun_fst, probReal_univ, one_smul]
    simp only [Lq_eq]
    rw [integral_add (int_pi κ _) (integrable_const _), integral_const, probReal_univ, one_smul]; rfl
  have e : ∀ z : Phase E, ctr (Lq κ) z ^ 2 =
      ((TextCleanRadialPoly.Lp (Module.finrank ℝ E) - C (M (E := E) κ (TextCleanRadialPoly.Lp (Module.finrank ℝ E)))) ^ 2).eval (rr z.1) := fun z => by
    rw [ctr, m, Lq_eq, eval_pow, eval_sub, eval_C]; ring
  simp only [e]
  rw [FlowLaplace.rho_eq, integral_fun_fst (f := fun x : E =>
    ((TextCleanRadialPoly.Lp (Module.finrank ℝ E) - C (M (E := E) κ (TextCleanRadialPoly.Lp (Module.finrank ℝ E)))) ^ 2).eval (rr x)), probReal_univ, one_smul]
  rfl

/-- A normalising constant exists. -/
theorem exists_norm : ∃ κ : ℝ, IsProbabilityMeasure (piL (Lq (E := E) κ)) := by
  have i : Integrable fun x : E => exp (-Lq 0 x) := by
    have := int_pi (E := E) 0 1
    have hm : Measurable fun x : E => ENNReal.ofReal (exp (-Lq 0 x)) := ((meas_Lq 0).neg.exp).ennreal_ofReal
    rw [piL, integrable_withDensity_iff_integrable_smul' hm (.of_forall fun _ => ENNReal.ofReal_lt_top)] at this
    refine this.congr (.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (exp_pos _).le]
  have hI : 0 < ∫ x : E, exp (-Lq 0 x) := integral_exp_pos i
  refine ⟨log (∫ x : E, exp (-Lq 0 x)), ⟨?_⟩⟩
  have e : ∀ x : E, exp (-Lq (log (∫ x : E, exp (-Lq 0 x))) x) = exp (-Lq 0 x) * (∫ x : E, exp (-Lq 0 x))⁻¹ := fun x => by
    rw [← exp_log hI, ← exp_neg, exp_log hI, ← exp_add]; congr 1; unfold Lq; ring
  rw [piL, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (i.mul_const _) (.of_forall fun x => by positivity), integral_mul_const, mul_inv_cancel₀ hI.ne',
    ENNReal.ofReal_one]

/-- **Section 2.4, radial quartic.** On `L(x) = |x|²/2 + |x|⁴/(4D) + κ`, normalised, in dimension `D ≥ 2`, the anharmonicity ratio is
nonnegative and at most `826/D`. -/
theorem radial_quartic (hD : 2 ≤ Module.finrank ℝ E) [IsProbabilityMeasure (piL (Lq (E := E) κ))] :
    0 ≤ om4 (Lq (E := E) κ) / om2 (Lq (E := E) κ) ^ 2 - 1 ∧
      om4 (Lq (E := E) κ) / om2 (Lq (E := E) κ) ^ 2 - 1 ≤ 826 / Module.finrank ℝ E := by
  obtain ⟨hV, h1, h2⟩ := ratio_bound (fun_M (E := E) κ hD)
  have hJ := J_ge (fun_M (E := E) κ hD)
  rw [om4, om2, variance, mean_second κ hD, mean_first]
  set V := M (E := E) κ ((TextCleanRadialPoly.Lp (Module.finrank ℝ E) - C (M (E := E) κ (TextCleanRadialPoly.Lp (Module.finrank ℝ E)))) ^ 2)
  set J := M (E := E) κ Jp
  set T := M (E := E) κ (Tp (Module.finrank ℝ E))
  have J0 : 0 < J := by linarith
  have e : T / V / (J / V) ^ 2 = V * T / J ^ 2 := by field_simp
  rw [e]
  constructor
  · rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  · rw [_root_.sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith

end flow

end RTS.TextCleanRadial
