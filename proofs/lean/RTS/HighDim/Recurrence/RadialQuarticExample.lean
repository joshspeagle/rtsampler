import RTS.HighDim.Recurrence.PeriodDispersion

/-!
# The radial quartic and the Gaussian (paper: `res:recurrence`)

`exists_const` gives the constant that normalises `e^{-D γ(|x|²/D) - c}`. `gaussian` and `quartic` check the hypotheses of
`LargeFirst.first_recurrence` for `γ(ρ) = ρ/2` and `γ(ρ) = ρ/2 + ρ²/4`. `quartic_recurrence` is the result for the target
`L(x) = |x|²/2 + |x|⁴/(4D)` of the figure in Section 2, with `w² = 2√5`, together with the exact formula of
`LargeRecurrence.recurrence` for it.
-/

open MeasureTheory Measure Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace Topology ENNReal

namespace RTS.LargeQuartic

open Sampler GaussianStart LargePeriod LargeTilt LargeShell LargeRecurrence LargeRadialLocal LargeFirst LargeSpread

variable {γ γ' : ℝ → ℝ} {ρ₀ : ℝ}

/-- The normalising constant exists. -/
theorem exists_const (h : Shell γ γ' ρ₀) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hD : 2 ≤ Module.finrank ℝ E) : ∃ c, IsProbabilityMeasure (rD E γ c) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have cg : ∀ c, Continuous (gD γ (Module.finrank ℝ E) c) := fun c =>
    continuous_iff_continuousAt.mpr fun t => (h.deriv D0 c t).continuousAt
  have mL : ∀ c, Measurable fun x : E => gD γ (Module.finrank ℝ E) c (‖x‖ ^ 2) := fun c => (cg c).measurable.comp (by fun_prop)
  -- the mass for `c = 0`
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = rD E γ 0 univ := ⟨_, rfl⟩
  have Zt : Z ≠ ∞ := by
    have u := upper (E := E) (κ := kap γ ρ₀ (Module.finrank ℝ E) 0) (sqrt_pos.mpr h.pos) (cg 0).measurable
      (fun r hr => h.tangent D0 0 hr) (F := fun _ => 1) measurable_const
    simp only [lintegral_const, one_mul, measure_univ, mul_one] at u
    rw [hZ]; exact (u.trans_lt ENNReal.ofReal_lt_top).ne
  have Z0 : Z ≠ 0 := by
    intro h0
    have h1 : ∫⁻ z : Phase E, ENNReal.ofReal (exp (-gD γ (Module.finrank ℝ E) 0 (‖z.1‖ ^ 2))) * 1
        ∂((volume : Measure E).prod (unif E)) = 0 := by
      rw [← lintegral_rho (mL 0) measurable_const, lintegral_one, ← hZ, h0]
    have m1 : Measurable fun z : Phase E => ENNReal.ofReal (exp (-gD γ (Module.finrank ℝ E) 0 (‖z.1‖ ^ 2))) * 1 :=
      (((mL 0).comp measurable_fst).neg.exp.ennreal_ofReal).mul_const 1
    rw [lintegral_eq_zero_iff m1] at h1
    have h2 : ∀ᵐ z ∂((volume : Measure E).prod (unif E)), False := by
      filter_upwards [h1] with z hz
      simp only [mul_one, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hz
      exact absurd hz (not_le.mpr (exp_pos _))
    have h3 : (volume : Measure E).prod (unif E) = 0 := ae_eq_bot.mp (eventually_false_iff_eq_bot.mp h2)
    have h4 := congrArg (fun m : Measure (Phase E) => m (univ ×ˢ univ)) h3
    simp only [prod_prod, measure_univ, mul_one, Measure.coe_zero, Pi.zero_apply] at h4
    exact (NeZero.ne (volume : Measure E)) (Measure.measure_univ_eq_zero.mp h4)
  have Zp : 0 < Z.toReal := ENNReal.toReal_pos Z0 Zt
  refine ⟨log Z.toReal, ⟨?_⟩⟩
  have e1 : rD E γ (log Z.toReal) univ = ∫⁻ z : Phase E, ENNReal.ofReal Z.toReal⁻¹ *
      (ENNReal.ofReal (exp (-gD γ (Module.finrank ℝ E) 0 (‖z.1‖ ^ 2))) * 1) ∂((volume : Measure E).prod (unif E)) := by
    rw [← lintegral_one, lintegral_rho (mL _) measurable_const]
    refine lintegral_congr fun z => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [gD, gD, add_zero, neg_add, exp_add, exp_neg (log _), exp_log Zp, mul_comm]
  have m1 : Measurable fun z : Phase E => ENNReal.ofReal (exp (-gD γ (Module.finrank ℝ E) 0 (‖z.1‖ ^ 2))) * 1 :=
    (((mL 0).comp measurable_fst).neg.exp.ennreal_ofReal).mul_const 1
  rw [e1, lintegral_const_mul _ m1, ← lintegral_rho (mL 0) measurable_const, lintegral_one, ← hZ, ENNReal.ofReal_inv_of_pos Zp,
    ENNReal.ofReal_toReal Zt, ENNReal.inv_mul_cancel Z0 Zt]

/-! ### The two examples -/

/-- `γ(ρ) = ρ/2`, the Gaussian. -/
theorem gaussian : Shell (fun ρ => ρ / 2) (fun _ => 1 / 2) 1 where
  d r := (hasDerivAt_id' r).div_const 2
  lip := LocallyLipschitz.const _
  mono := fun _ _ _ _ _ => le_rfl
  pos := one_pos
  crit := by norm_num

theorem gaussian_w : ww (fun _ => 1 / 2) 1 = √2 := by
  rw [ww, deriv_const]; norm_num

/-- `γ(ρ) = ρ/2 + ρ²/4`, for which `D γ(|x|²/D) = |x|²/2 + |x|⁴/(4D)`. -/
noncomputable def q4 (ρ : ℝ) : ℝ := ρ / 2 + ρ ^ 2 / 4
noncomputable def q4' (ρ : ℝ) : ℝ := 1 / 2 + ρ / 2

theorem q4_eq {D : ℝ} (hD : D ≠ 0) (c a : ℝ) : gD q4 D c (a ^ 2) = a ^ 2 / 2 + a ^ 4 / (4 * D) + c := by
  rw [gD, q4]; field_simp

theorem quartic : Shell q4 q4' ((√5 - 1) / 2) where
  d r := by
    have := ((hasDerivAt_id' r).div_const 2).add ((hasDerivAt_pow 2 r).div_const 4)
    refine this.congr_deriv ?_
    rw [q4']; push_cast; ring
  lip := by
    have : ContDiff ℝ 1 q4' := by unfold q4'; fun_prop
    exact this.locallyLipschitz
  mono := fun a _ b _ hab => by rw [q4', q4']; linarith
  pos := by
    have : 1 < √5 := by rw [lt_sqrt zero_le_one]; norm_num
    linarith
  crit := by
    have := sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    rw [q4']; linear_combination (1 / 4 : ℝ) * this

theorem quartic_w : ww q4' ((√5 - 1) / 2) = √(2 * √5) := by
  have : deriv q4' ((√5 - 1) / 2) = 1 / 2 := by
    have := ((hasDerivAt_id' ((√5 - 1) / 2)).div_const 2).const_add (1 / 2)
    exact this.deriv
  rw [ww, this, q4']; congr 1; ring

/-- **The radial quartic.** On `L(x) = |x|²/2 + |x|⁴/(4D) + c`, normalised, in dimension `D ≥ 2`, let `S_rec = √D θ` with `θ` a
maximiser of `C_R(√D ·)` over the window `[π/w, 3π/w]`, `w² = 2√5`. Then `(θ - 2π/w)² ≤ C D^{-1/2}`, `1 - C_R(S_rec) ≤ C D^{-2}`,
and `1 - C_R(S_rec)` is the sum over the harmonics of the radial motion. -/
theorem quartic_recurrence : ∃ C > 0, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E], 2 ≤ Module.finrank ℝ E →
      (∃ c, IsProbabilityMeasure (rD E q4 c)) ∧ ∀ c, IsProbabilityMeasure (rD E q4 c) →
        (∃ θ ∈ Icc (π / √(2 * √5)) (3 * π / √(2 * √5)), IsMaxOn (CR E q4 q4' c) (Icc (π / √(2 * √5)) (3 * π / √(2 * √5))) θ) ∧
        ∀ θ ∈ Icc (π / √(2 * √5)) (3 * π / √(2 * √5)), IsMaxOn (CR E q4 q4' c) (Icc (π / √(2 * √5)) (3 * π / √(2 * √5))) θ →
          (θ - 2 * π / √(2 * √5)) ^ 2 ≤ C / √(Module.finrank ℝ E) ∧
          0 ≤ 1 - CR E q4 q4' c θ ∧ 1 - CR E q4 q4' c θ ≤ C / (Module.finrank ℝ E : ℝ) ^ 2 ∧
          HasSum (fun n : ℕ => (∫ z, vR (gD' q4' (Module.finrank ℝ E)) (n + 1) z * (1 - cos (2 * π * (n + 1) *
              (√(Module.finrank ℝ E) * θ / TR (gD' q4' (Module.finrank ℝ E)) z))) ∂rD E q4 c) / Var[rr; rD E q4 c])
            (1 - CR E q4 q4' c θ) := by
  have hc : ContDiffAt ℝ 3 q4' ((√5 - 1) / 2) := by
    have : ContDiff ℝ 3 q4' := by unfold q4'; fun_prop
    exact this.contDiffAt
  obtain ⟨C, C0, R⟩ := first_recurrence quartic hc
  rw [quartic_w] at R
  refine ⟨C, C0, fun E _ _ _ _ _ hD => ⟨exists_const quartic E hD, fun c hP => ?_⟩⟩
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨-, r2, r3⟩ := R E hD c hP
  refine ⟨r2, fun θ hθ hm => ?_⟩
  obtain ⟨a1, a2, a3⟩ := r3 θ hθ hm
  have ex := recurrence (E := E) (quartic.deriv D0 c) (quartic.lipD _) hD (quartic.monoD D0)
    (mul_nonneg D0.le quartic.pos.le) (quartic.pos' D0)
  exact ⟨a1, a2, a3, (ex.2.2.2.2.2 (√(Module.finrank ℝ E) * θ)).1⟩

/-- **The radial quartic**, the deficit against the dispersion of the period: for `D ≥ D₀`,
`1 - C_R(S_rec) ≤ 2π² Σ_n n² f_n CV_n² ≤ C D^{-2}`, with the sum taken at the arc `√D 2π/w`. -/
theorem quartic_deficit : ∃ C > 0, ∃ D₀ : ℕ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E], 2 ≤ Module.finrank ℝ E → D₀ ≤ Module.finrank ℝ E →
      ∀ c, IsProbabilityMeasure (rD E q4 c) →
      ∀ θ ∈ Icc (π / √(2 * √5)) (3 * π / √(2 * √5)), IsMaxOn (CR E q4 q4' c) (Icc (π / √(2 * √5)) (3 * π / √(2 * √5))) θ →
        ENNReal.ofReal (1 - CR E q4 q4' c θ) ≤ disp2 E (gD q4 (Module.finrank ℝ E) c) (gD' q4' (Module.finrank ℝ E))
          (√(Module.finrank ℝ E) * (2 * π / √(2 * √5))) ∧
        disp2 E (gD q4 (Module.finrank ℝ E) c) (gD' q4' (Module.finrank ℝ E)) (√(Module.finrank ℝ E) * (2 * π / √(2 * √5))) ≤
          ENNReal.ofReal (C / (Module.finrank ℝ E : ℝ) ^ 2) := by
  have hc : ContDiffAt ℝ 3 q4' ((√5 - 1) / 2) := by
    have : ContDiff ℝ 3 q4' := by unfold q4'; fun_prop
    exact this.contDiffAt
  have R := deficit quartic hc
  rw [quartic_w] at R
  exact R

/-- **The Gaussian**, with `w = √2`: for `D ≥ D₀`, `1 - C_R(S_rec) ≤ 2π² Σ_n n² f_n CV_n² ≤ C D^{-2}`. -/
theorem gaussian_deficit : ∃ C > 0, ∃ D₀ : ℕ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E], 2 ≤ Module.finrank ℝ E → D₀ ≤ Module.finrank ℝ E →
      ∀ c, IsProbabilityMeasure (rD E (fun ρ => ρ / 2) c) → ∀ θ ∈ Icc (π / √2) (3 * π / √2),
        IsMaxOn (CR E (fun ρ => ρ / 2) (fun _ => 1 / 2) c) (Icc (π / √2) (3 * π / √2)) θ →
          ENNReal.ofReal (1 - CR E (fun ρ => ρ / 2) (fun _ => 1 / 2) c θ) ≤ disp2 E (gD (fun ρ => ρ / 2) (Module.finrank ℝ E) c)
            (gD' (fun _ => 1 / 2) (Module.finrank ℝ E)) (√(Module.finrank ℝ E) * (2 * π / √2)) ∧
          disp2 E (gD (fun ρ => ρ / 2) (Module.finrank ℝ E) c) (gD' (fun _ => 1 / 2) (Module.finrank ℝ E))
            (√(Module.finrank ℝ E) * (2 * π / √2)) ≤ ENNReal.ofReal (C / (Module.finrank ℝ E : ℝ) ^ 2) := by
  have R := deficit gaussian contDiffAt_const
  rw [gaussian_w] at R
  exact R

end RTS.LargeQuartic
