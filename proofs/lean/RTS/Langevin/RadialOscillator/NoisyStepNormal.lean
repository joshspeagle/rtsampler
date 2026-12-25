import RTS.HighDim.ExactGradients.GaussianHighDim
import RTS.Concentration.FixedStep.NoisyStepMoments
import RTS.Dynamics.GaussianEnergy.EnergyErrorLaw

/-!
# The noise of one step of the noisy chain (paper: `res:radial`)

* `nn X u` is a unit normal to `u` in the plane of `X` and `u` that depends measurably on `(X, u)`.
* `noise_cf`: for orthonormal `u, n` the characteristic function of `α ζ·u + β ζ·n + c (|ζ|²/√D - √D)` does not depend on `u, n`.
* `noise_lim`: for `D → ∞` it converges to `exp (-(α² + β² + 2 c²)/2)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace RTS.RadiusNormal

open Sampler NoisyStep

section normal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The part of `v` orthogonal to `u`. -/
noncomputable def prj (u : Dir E) (v : E) : E := v - ⟪v, (u : E)⟫ • (u : E)

theorem prj_inner (u : Dir E) (v : E) : ⟪(u : E), prj u v⟫ = 0 := by
  rw [prj, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, unit_dir, real_inner_comm]; ring

theorem prj_norm (u : Dir E) (v : E) : ‖prj u v‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, (u : E)⟫ ^ 2 := by
  rw [prj, norm_sub_sq_real, inner_smul_right, norm_smul, unit_dir, mul_one, norm_eq_abs, sq_abs]; ring

open Classical in
/-- A unit normal to `u` in the plane of `X` and `u`, or a fixed one if `X` is a multiple of `u`. -/
noncomputable def nn (e₁ e₂ X : E) (u : Dir E) : E :=
  if prj u X = 0 then (if prj u e₁ = 0 then e₂ else ‖prj u e₁‖⁻¹ • prj u e₁) else ‖prj u X‖⁻¹ • prj u X

theorem nn_spec {e₁ e₂ : E} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (X : E) (u : Dir E) :
    ‖nn e₁ e₂ X u‖ = 1 ∧ ⟪(u : E), nn e₁ e₂ X u⟫ = 0 ∧
      X = ⟪X, (u : E)⟫ • (u : E) + √(‖X‖ ^ 2 - ⟪X, (u : E)⟫ ^ 2) • nn e₁ e₂ X u := by
  classical
  have hs : √(‖X‖ ^ 2 - ⟪X, (u : E)⟫ ^ 2) = ‖prj u X‖ := by rw [← prj_norm]; exact sqrt_sq (norm_nonneg _)
  have good : ∀ v : E, prj u v ≠ 0 → ‖‖prj u v‖⁻¹ • prj u v‖ = 1 ∧ ⟪(u : E), ‖prj u v‖⁻¹ • prj u v⟫ = 0 := fun v hv =>
    ⟨by simp [norm_smul, hv], by rw [inner_smul_right, prj_inner, mul_zero]⟩
  rw [hs]
  by_cases hX : prj u X = 0
  · have eX : X = ⟪X, (u : E)⟫ • (u : E) := sub_eq_zero.mp hX
    have e : nn e₁ e₂ X u = if prj u e₁ = 0 then e₂ else ‖prj u e₁‖⁻¹ • prj u e₁ := by rw [nn, if_pos hX]
    rw [hX, norm_zero, zero_smul, add_zero, e]
    by_cases h : prj u e₁ = 0
    · rw [if_pos h]
      refine ⟨h2, ?_, eX⟩
      have e1 : e₁ = ⟪e₁, (u : E)⟫ • (u : E) := sub_eq_zero.mp h
      have k : ⟪e₁, (u : E)⟫ * ⟪(u : E), e₂⟫ = 0 := by
        rw [← real_inner_smul_left, ← e1]; exact h12
      rcases mul_eq_zero.mp k with k | k
      · rw [k, zero_smul] at e1; rw [e1, norm_zero] at h1; exact absurd h1 zero_ne_one
      · exact k
    · rw [if_neg h]; exact ⟨(good e₁ h).1, (good e₁ h).2, eX⟩
  · rw [nn, if_neg hX]
    refine ⟨(good X hX).1, (good X hX).2, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hX), one_smul, prj]; abel

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem prj_meas : Measurable fun p : E × Dir E => prj p.2 p.1 := by
  have hu : Measurable fun p : E × Dir E => (p.2 : E) := measurable_subtype_coe.comp measurable_snd
  unfold prj; fun_prop

theorem nn_meas (e₁ e₂ : E) : Measurable fun p : E × Dir E => nn e₁ e₂ p.1 p.2 := by
  classical
  have m1 := prj_meas (E := E)
  have m2 : Measurable fun p : E × Dir E => prj p.2 e₁ :=
    (prj_meas (E := E)).comp (measurable_const.prodMk measurable_snd)
  have a : (fun p : E × Dir E => nn e₁ e₂ p.1 p.2) = fun p => if prj p.2 p.1 = 0 then
      (if prj p.2 e₁ = 0 then e₂ else ‖prj p.2 e₁‖⁻¹ • prj p.2 e₁) else ‖prj p.2 p.1‖⁻¹ • prj p.2 p.1 := by
    funext p; unfold nn; congr
  rw [a]
  refine Measurable.ite (measurableSet_eq_fun m1 measurable_const) ?_ (m1.norm.inv.smul m1)
  exact Measurable.ite (measurableSet_eq_fun m2 measurable_const) measurable_const (m2.norm.inv.smul m2)

end normal

/-! ### The characteristic function -/

/-- `E e^{i (a z + s (z² - 1))}` for a standard normal `z`. -/
noncomputable def phi (a s : ℝ) : ℂ :=
  ∫ z, Complex.exp (((a * z + s * (z ^ 2 - 1) : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1

section cf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem noise_cf {u n : E} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0) {d : ℝ} (hd : 0 < d)
    (hD : d ^ 2 = Module.finrank ℝ E) (α β c : ℝ) :
    ∫ ζ, Complex.exp (((α * ⟪ζ, u⟫ + β * ⟪ζ, n⟫ + c * (‖ζ‖ ^ 2 / d - d) : ℝ) : ℂ) * Complex.I) ∂stdGaussian E =
      phi α (c / d) * phi β (c / d) * phi 0 (c / d) ^ (Module.finrank ℝ E - 2) := by
  have hf : Orthonormal ℝ ![u, n] := by
    rw [orthonormal_vecCons_iff]
    refine ⟨hu, fun i => ?_, ?_⟩
    · fin_cases i; simpa using hun
    · rw [orthonormal_vecCons_iff]
      exact ⟨hn, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  obtain ⟨m, b, hb⟩ := RadiusGauss.extend hf
  have hb0 : b (Sum.inl 0) = u := by rw [hb]; rfl
  have hb1 : b (Sum.inl 1) = n := by rw [hb]; rfl
  have dim : Module.finrank ℝ E = 2 + m := by
    rw [Module.finrank_eq_card_basis b.toBasis]; simp
  let B : (Fin 2 ⊕ Fin m → ℝ) → E := fun y => ∑ i, y i • b i
  have mB : Measurable B := by fun_prop
  have e1 : stdGaussian E = (Measure.pi fun _ : Fin 2 ⊕ Fin m => gaussianReal 0 1).map B :=
      stdGaussian_eq_map_pi_orthonormalBasis b
  have ib : ∀ y i, ⟪B y, b i⟫ = y i := fun y i => by rw [real_inner_comm]; exact b.orthonormal.inner_right_fintype y i
  have nb : ∀ y, ‖B y‖ ^ 2 = ∑ i, y i ^ 2 := fun y => by
    rw [← b.sum_sq_norm_inner_left (B y)]; simp [ib, sq_abs]
  rw [e1, integral_map mB.aemeasurable (by fun_prop)]
  obtain ⟨a, ha⟩ : ∃ a : Fin 2 ⊕ Fin m → ℝ, a = Sum.elim ![α, β] fun _ => 0 := ⟨_, rfl⟩
  have e2 : ∀ y : Fin 2 ⊕ Fin m → ℝ, Complex.exp (((α * ⟪B y, u⟫ + β * ⟪B y, n⟫ + c * (‖B y‖ ^ 2 / d - d) : ℝ) : ℂ)
      * Complex.I) =
      ∏ i, Complex.exp (((a i * y i + c / d * (y i ^ 2 - 1) : ℝ) : ℂ) * Complex.I) := fun y => by
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 3
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← nb, ← hb0, ← hb1, ib, ib]
    have c1 : ∑ i, a i * y i = α * y (Sum.inl 0) + β * y (Sum.inl 1) := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two, ha]; simp
    have c2 : ∑ i : Fin 2 ⊕ Fin m, (1 : ℝ) = d ^ 2 := by rw [hD, dim]; simp
    rw [c1, c2]
    field_simp
  simp only [e2]
  have k := integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 ⊕ Fin m => gaussianReal 0 1)
    fun i z => Complex.exp (((a i * z + c / d * (z ^ 2 - 1) : ℝ) : ℂ) * Complex.I)
  rw [k, Fintype.prod_sum_type, Fin.prod_univ_two, ha, dim]
  simp [phi]

end cf

theorem phi_zero (a : ℝ) : phi a 0 = Complex.exp ((-(a ^ 2) / 2 : ℝ)) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) a
  rw [charFun_apply] at h
  rw [phi]
  have e : ∀ z : ℝ, Complex.exp (((a * z + 0 * (z ^ 2 - 1) : ℝ) : ℂ) * Complex.I) = Complex.exp ((⟪z, a⟫ : ℝ) * Complex.I) :=
      fun z => by
    congr 3; simp
  simp only [e, h]
  congr 1; push_cast; simp; ring

theorem phi_lim (a : ℝ) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) : Tendsto (fun i => phi a (s i)) atTop (𝓝 (phi a 0)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun i => by fun_prop) (integrable_const _)
    (fun i => .of_forall fun z => ?_) (.of_forall fun z => ?_)
  · rw [Complex.norm_exp_ofReal_mul_I]
  · have c : Continuous fun s : ℝ => Complex.exp (((a * z + s * (z ^ 2 - 1) : ℝ) : ℂ) * Complex.I) := by fun_prop
    exact (c.tendsto 0).comp hs

/-- The central limit theorem for `z² - 1`. -/
theorem phi_pow (c : ℝ) : Tendsto (fun n : ℕ => phi 0 (c / √n) ^ n) atTop (𝓝 (Complex.exp ((-(c ^ 2) : ℝ)))) := by
  have law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  have m1 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := EnergyLaw.mean_sq law
  have m2 : Var[fun z : ℝ => z ^ 2; gaussianReal 0 1] = 2 := EnergyLaw.var_sq law
  have L2 : MemLp (fun z : ℝ => z ^ 2) 2 (gaussianReal 0 1) := EnergyLaw.memLp_sq law
  have I1 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := L2.integrable (by norm_num)
  have s2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have s0 : (√2 : ℝ) ≠ 0 := by positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, X = fun z => (z ^ 2 - 1) / √2 := ⟨_, rfl⟩
  have mX : AEMeasurable X (gaussianReal 0 1) := by rw [hX]; fun_prop
  have h0 : ∫ z, X z ∂gaussianReal 0 1 = 0 := by
    rw [hX, integral_div, integral_sub I1 (integrable_const _), m1]; simp
  have h1 : ∫ z, (X ^ 2) z ∂gaussianReal 0 1 = 1 := by
    have v : ∫ z : ℝ, (z ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
      rw [← m2, variance_eq_integral L2.aestronglyMeasurable.aemeasurable]
      simp only [m1]
    have e : ∀ z, (X ^ 2) z = (z ^ 2 - 1) ^ 2 / 2 := fun z => by
      rw [Pi.pow_apply, hX]; simp only [div_pow, s2]
    simp only [e]
    rw [integral_div, v]; norm_num
  have k := tendsto_charFun_inv_sqrt_mul_pow mX h0 h1 (√2 * c)
  have e : ∀ n : ℕ, charFun ((gaussianReal 0 1).map X) ((√n)⁻¹ * (√2 * c)) = phi 0 (c / √n) := fun n => by
    rw [charFun_apply, integral_map mX (by fun_prop), phi]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [hX]
    congr 3
    simp only [RCLike.inner_apply, conj_trivial]
    field_simp
    ring
  simp only [e] at k
  refine k.congr' (.of_forall fun n => rfl) |>.trans (le_of_eq ?_)
  congr 1
  push_cast
  have : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast s2
  rw [mul_pow, this]; ring_nf

/-- **The noise in high dimension.** -/
theorem noise_lim {D : ℕ → ℕ} (hD : Tendsto D atTop atTop) (α β c : ℝ) :
    Tendsto (fun i => phi α (c / √(D i)) * phi β (c / √(D i)) * phi 0 (c / √(D i)) ^ (D i - 2)) atTop
      (𝓝 (Complex.exp ((-(α ^ 2 + β ^ 2 + 2 * c ^ 2) / 2 : ℝ)))) := by
  have s0 : Tendsto (fun i => c / √(D i : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hD))
  have l1 := phi_lim α s0
  have l2 := phi_lim β s0
  have l3 := phi_lim 0 s0
  have l4 := (phi_pow c).comp hD
  have one : phi 0 0 = 1 := by rw [phi_zero]; simp
  rw [one] at l3
  have ne : ∀ᶠ i in atTop, phi 0 (c / √(D i : ℝ)) ≠ 0 := l3.eventually_ne one_ne_zero
  have l5 := (l1.mul l2).mul (l4.div (l3.pow 2) (by norm_num))
  rw [phi_zero, phi_zero, one_pow, div_one, ← Complex.exp_add, ← Complex.exp_add] at l5
  have e : Complex.exp (((-(α ^ 2) / 2 : ℝ) : ℂ) + ((-(β ^ 2) / 2 : ℝ) : ℂ) + ((-(c ^ 2) : ℝ) : ℂ)) =
      Complex.exp ((-(α ^ 2 + β ^ 2 + 2 * c ^ 2) / 2 : ℝ)) := by
    congr 1; push_cast; ring
  rw [e] at l5
  refine l5.congr' ?_
  filter_upwards [ne, hD.eventually_ge_atTop 2] with i h h2
  simp only [Pi.div_apply, Function.comp_apply]
  rw [pow_sub₀ _ h h2]
  congr 1

end RTS.RadiusNormal
