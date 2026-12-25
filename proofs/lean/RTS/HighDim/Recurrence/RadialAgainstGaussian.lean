import RTS.HighDim.EnergyVariance.RadialCorrelators

/-!
# A radial target against the Gaussian (paper: `res:recurrence`)

`L(x) = g(|x|²)` with `g(r) ≥ κ + r/(2σ²)`, which holds with the tangent of a convex `g`. The law `ρ` of the target is at most
`M` times the law of `(σ y, u)` with `y ~ N(0, I_D)`, `M = e^{-κ} (2πσ²)^{D/2}` (`upper`). Where `g(r) ≤ κ + r/(2σ²) + δ` it is
at least `M e^{-δ}` times that law (`lower`).
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.LargeTilt

open Sampler GaussianStart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The rescaled point `(σ y, u)`. -/
def sc (σ : ℝ) (z : Phase E) : Phase E := (σ • z.1, z.2)

theorem measurable_sc (σ : ℝ) : Measurable (sc σ : Phase E → Phase E) := by unfold sc; fun_prop

variable (E) in
/-- `M = e^{-κ} (2πσ²)^{D/2}`. -/
noncomputable def Mass (σ κ : ℝ) : ℝ := exp (-κ) * σ ^ Module.finrank ℝ E * (2 * π) ^ (Module.finrank ℝ E / 2 : ℝ)

theorem mass_pos {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) : 0 < Mass E σ κ := by unfold Mass; positivity

theorem scale_lintegral {σ : ℝ} (hσ : 0 < σ) {H : E → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H x = ENNReal.ofReal (σ ^ Module.finrank ℝ E) * ∫⁻ y, H (σ • y) := by
  have h := Measure.map_addHaar_smul (volume : Measure E) hσ.ne'
  have p : 0 < σ ^ Module.finrank ℝ E := by positivity
  have e : ∫⁻ y, H (σ • y) = ENNReal.ofReal (σ ^ Module.finrank ℝ E)⁻¹ * ∫⁻ x, H x := by
    rw [← lintegral_map hH (measurable_const_smul σ), h, lintegral_smul_measure, abs_of_pos (inv_pos.mpr p), smul_eq_mul]
  rw [e, ← mul_assoc, ← ENNReal.ofReal_mul p.le, mul_inv_cancel₀ p.ne', ENNReal.ofReal_one, one_mul]

theorem scale_prod {σ : ℝ} (hσ : 0 < σ) {H : Phase E → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H z ∂((volume : Measure E).prod (unif E)) =
      ENNReal.ofReal (σ ^ Module.finrank ℝ E) * ∫⁻ z, H (sc σ z) ∂((volume : Measure E).prod (unif E)) := by
  have m : Measurable fun z => H (sc σ z) := hH.comp (measurable_sc σ)
  rw [lintegral_prod_symm' _ hH, lintegral_prod_symm' _ m, ← lintegral_const_mul _ m.lintegral_prod_left']
  exact lintegral_congr fun u => scale_lintegral hσ (hH.comp measurable_prodMk_right)

variable {g : ℝ → ℝ} {σ κ : ℝ}

theorem tilt_eq (hσ : 0 < σ) (mg : Measurable g) {F : Phase E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂rho (fun x : E => g (‖x‖ ^ 2)) =
      ∫⁻ z, ENNReal.ofReal (Mass E σ κ * exp (κ + ‖z.1‖ ^ 2 / 2 - g (σ ^ 2 * ‖z.1‖ ^ 2))) *
      F (sc σ z) ∂rho (L0 : E → ℝ) := by
  have mL : Measurable fun x : E => g (‖x‖ ^ 2) := mg.comp (by fun_prop)
  have m1 : Measurable fun z : Phase E => ENNReal.ofReal (exp (-g (‖z.1‖ ^ 2))) * F z := by
    have : Measurable fun z : Phase E => g (‖z.1‖ ^ 2) := mL.comp measurable_fst
    fun_prop
  have m2 : Measurable fun z : Phase E => ENNReal.ofReal (Mass E σ κ * exp (κ + ‖z.1‖ ^ 2 / 2 - g (σ ^ 2 * ‖z.1‖ ^ 2))) *
      F (sc σ z) := by
    have h1 : Measurable fun z : Phase E => g (σ ^ 2 * ‖z.1‖ ^ 2) := mg.comp (by fun_prop)
    have h2 : Measurable fun z => F (sc σ z) := hF.comp (measurable_sc σ)
    exact Measurable.mul (by fun_prop) h2
  have p : 0 < σ ^ Module.finrank ℝ E := by positivity
  have mh : Measurable fun z : Phase E => ENNReal.ofReal (exp (-g (‖(sc σ z).1‖ ^ 2))) * F (sc σ z) := m1.comp (measurable_sc σ)
  rw [lintegral_rho mL hF, lintegral_rho measurable_L0 m2, scale_prod hσ m1, ← lintegral_const_mul _ mh]
  refine lintegral_congr fun z => ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul p.le, ← ENNReal.ofReal_mul (exp_pos _).le]
  congr 2
  have n1 : ‖(sc σ z).1‖ ^ 2 = σ ^ 2 * ‖z.1‖ ^ 2 := by
    rw [sc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have e1 : exp (κ + ‖z.1‖ ^ 2 / 2 - g (σ ^ 2 * ‖z.1‖ ^ 2)) = exp κ * exp (‖z.1‖ ^ 2 / 2) * exp (-g (σ ^ 2 * ‖z.1‖ ^ 2)) := by
    rw [← exp_add, ← exp_add]; congr 1
  have e2 : exp (-(1 / 2) * ‖z.1‖ ^ 2) * exp (‖z.1‖ ^ 2 / 2) = 1 := by rw [← exp_add]; simp; ring
  have e3 : exp (-κ) * exp κ = 1 := by rw [← exp_add]; simp
  have e4 : (2 * π) ^ (-(Module.finrank ℝ E / 2 : ℝ)) * (2 * π) ^ (Module.finrank ℝ E / 2 : ℝ) = 1 := by
    rw [← rpow_add (by positivity)]; simp
  rw [n1, exp_L0, Mass, e1]
  calc _ = (exp (-κ) * exp κ) * (exp (-(1 / 2) * ‖z.1‖ ^ 2) * exp (‖z.1‖ ^ 2 / 2)) *
        ((2 * π) ^ (-(Module.finrank ℝ E / 2 : ℝ)) * (2 * π) ^ (Module.finrank ℝ E / 2 : ℝ)) *
        (σ ^ Module.finrank ℝ E * exp (-g (σ ^ 2 * ‖z.1‖ ^ 2))) := by rw [e2, e3, e4]; ring
    _ = _ := by ring

/-- `ρ ≤ M · law of (σ y, u)`. -/
theorem upper (hσ : 0 < σ) (mg : Measurable g) (hg : ∀ r, 0 ≤ r → κ + r / (2 * σ ^ 2) ≤ g r) {F : Phase E → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, F z ∂rho (fun x : E => g (‖x‖ ^ 2)) ≤ ENNReal.ofReal (Mass E σ κ) * ∫⁻ z, F (sc σ z) ∂rho (L0 : E → ℝ) := by
  have m : Measurable fun z => F (sc σ z) := hF.comp (measurable_sc σ)
  rw [tilt_eq (κ := κ) hσ mg hF, ← lintegral_const_mul _ m]
  refine lintegral_mono fun z => ?_
  gcongr
  refine mul_le_of_le_one_right (mass_pos hσ κ).le ?_
  rw [exp_le_one_iff]
  have := hg (σ ^ 2 * ‖z.1‖ ^ 2) (by positivity)
  have e : σ ^ 2 * ‖z.1‖ ^ 2 / (2 * σ ^ 2) = ‖z.1‖ ^ 2 / 2 := by field_simp
  rw [e] at this; linarith

/-- `ρ ≥ M e^{-δ} · law of (σ y, u)` where `g` is close to its tangent. -/
theorem lower (hσ : 0 < σ) (mg : Measurable g) {A : Set (Phase E)} (mA : MeasurableSet A) {δ : ℝ}
    (hg : ∀ z ∈ A, g (σ ^ 2 * ‖z.1‖ ^ 2) ≤ κ + ‖z.1‖ ^ 2 / 2 + δ) {F : Phase E → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal (Mass E σ κ * exp (-δ)) * ∫⁻ z in A, F (sc σ z) ∂rho (L0 : E → ℝ) ≤
      ∫⁻ z, F z ∂rho (fun x : E => g (‖x‖ ^ 2)) := by
  have m : Measurable fun z => F (sc σ z) := hF.comp (measurable_sc σ)
  rw [tilt_eq (κ := κ) hσ mg hF, ← lintegral_const_mul _ m]
  refine (setLIntegral_mono' mA fun z hz => ?_).trans (setLIntegral_le_lintegral A _)
  gcongr
  · exact (mass_pos hσ κ).le
  · have := hg z hz; linarith

/-- All moments of `|x|` are finite. -/
theorem integrable_norm [Nontrivial E] (hσ : 0 < σ) (cg : Continuous g) (hg : ∀ r, 0 ≤ r → κ + r / (2 * σ ^ 2) ≤ g r) (k : ℕ) :
    Integrable (fun z : Phase E => ‖z.1‖ ^ k) (rho fun x : E => g (‖x‖ ^ 2)) := by
  have mF : Measurable fun z : Phase E => ‖z.1‖ ^ k := by fun_prop
  refine ⟨mF.aestronglyMeasurable, ?_⟩
  have m2 : Measurable fun z : Phase E => ENNReal.ofReal (‖z.1‖ ^ k) := by fun_prop
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => by positivity)]
  refine (upper hσ cg.measurable hg m2).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  have h := (LargeCorr.int_poly (E := E) (A := 0) k).const_mul (σ ^ k)
  have h2 := (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => by positivity)).mp h.2
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) h2
  simp only [sc, norm_smul, zero_add]
  rw [mul_pow, Real.norm_of_nonneg hσ.le]

theorem memLp_sq [Nontrivial E] (hσ : 0 < σ) (cg : Continuous g) (hg : ∀ r, 0 ≤ r → κ + r / (2 * σ ^ 2) ≤ g r) :
    MemLp (fun z : Phase E => ‖z.1‖ ^ 2) 2 (rho fun x : E => g (‖x‖ ^ 2)) := by
  have mF : Measurable fun z : Phase E => ‖z.1‖ ^ 2 := by fun_prop
  refine (memLp_two_iff_integrable_sq mF.aestronglyMeasurable).mpr ?_
  have := integrable_norm (E := E) hσ cg hg 4
  exact this.congr (Filter.Eventually.of_forall fun z => by simp only; ring)

end RTS.LargeTilt
