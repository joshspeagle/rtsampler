import RTS.Dynamics.Step.RayTracer

/-!
# The start of a trajectory on the Gaussian (paper: `prop:reduction`(ii))

`prop:reduction`(ii): under `ρ₀`, `q = x·u` is `N(0, 1)` and `m = |x|² - q²` is an independent
`χ²_{D-1}`, stated as the law of `(X₀, X₁² + ⋯ + X²_{D-1})` for independent standard normals.
-/

open MeasureTheory Measure Real Set Metric ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GaussianStart

open Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `L = -log π` for `π = N(0, I_D)`. -/
noncomputable def L0 (x : E) : ℝ := ‖x‖ ^ 2 / 2 + Module.finrank ℝ E / 2 * log (2 * π)

omit [FiniteDimensional ℝ E] in
theorem measurable_L0 : Measurable (L0 : E → ℝ) := by unfold L0; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exp_L0 (x : E) :
    exp (-L0 x) = (2 * π) ^ (-(Module.finrank ℝ E / 2 : ℝ)) * exp (-(1 / 2) * ‖x‖ ^ 2) := by
  rw [rpow_def_of_pos (by positivity), ← exp_add]
  congr 1; unfold L0; ring

theorem integrable_exp : Integrable (fun x : E => exp (-(1 / 2) * ‖x‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (1 / 2 : ℂ))
    (by norm_num) 0 0
  have h2 := h.re
  refine h2.congr (.of_forall fun x => ?_)
  have : (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * ((⟪(0 : E), x⟫ : ℝ) : ℂ)) =
      ((-(1 / 2) * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  simp only [this, ← Complex.ofReal_exp]
  exact Complex.ofReal_re _

/-- The Gaussian law has the density `e^{-L₀}`. -/
theorem withDensity_L0 :
    (volume : Measure E).withDensity (fun x => ENNReal.ofReal (exp (-L0 x))) = stdGaussian E := by
  have hi : Integrable (fun x : E => exp (-L0 x)) := by
    simp only [exp_L0]; exact integrable_exp.const_mul _
  have : IsFiniteMeasure ((volume : Measure E).withDensity
      fun x => ENNReal.ofReal (exp (-L0 x))) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_eq_integral_toReal_smul
    (by have := measurable_L0 (E := E); fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := (1 / 2 : ℂ))
    (by norm_num) Complex.I t
  have e : ∀ x : E, (ENNReal.ofReal (exp (-L0 x))).toReal • Complex.exp (⟪x, t⟫ * Complex.I) =
      (((2 * π) ^ (-(Module.finrank ℝ E / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * ‖x‖ ^ 2 + Complex.I * ⟪t, x⟫) := by
    intro x
    rw [ENNReal.toReal_ofReal (exp_pos _).le, exp_L0, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_exp, mul_assoc, ← Complex.exp_add, real_inner_comm]
    congr 2; push_cast; ring
  simp only [e]
  rw [integral_const_mul, h, ← mul_assoc]
  have p : (0 : ℝ) < 2 * π := by positivity
  have c : (((2 * π) ^ (-(Module.finrank ℝ E / 2 : ℝ)) : ℝ) : ℂ) *
      ((π : ℂ) / (1 / 2)) ^ (Module.finrank ℝ E / 2 : ℂ) = 1 := by
    have : ((π : ℂ) / (1 / 2)) ^ (Module.finrank ℝ E / 2 : ℂ) =
        (((2 * π) ^ (Module.finrank ℝ E / 2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow p.le]; push_cast; congr 1; ring
    rw [this, ← Complex.ofReal_mul, ← rpow_add p]; simp
  rw [c, one_mul]
  congr 1
  rw [Complex.I_sq]; ring

instance : IsProbabilityMeasure ((volume : Measure E).withDensity
    fun x => ENNReal.ofReal (exp (-L0 x))) := by
  rw [withDensity_L0]; infer_instance

theorem rho_L0 : rho (L0 : E → ℝ) = (stdGaussian E).prod (unif E) := by
  rw [rho, withDensity_L0]

/-- The reduced variables `q = x·u` and `m = |x|² - q²`. -/
noncomputable def qq (z : Phase E) : ℝ := ⟪z.1, (z.2 : E)⟫
noncomputable def mm (z : Phase E) : ℝ := ‖z.1‖ ^ 2 - qq z ^ 2

theorem measurable_qm : Measurable fun z : Phase E => (qq z, mm z) := by
  unfold mm qq; fun_prop

/-- For every fixed unit vector `u`: in an orthonormal basis that starts with `u`, `q` is the first
coordinate and `m` the sum of the squares of the others. -/
theorem law_fixed {n : ℕ} (hn : Module.finrank ℝ E = n + 1) (u : Dir E) :
    (stdGaussian E).map (fun x => (qq (x, u), mm (x, u))) =
      (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1).map
        fun y => (y 0, ∑ k : Fin n, y k.succ ^ 2) := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (ι := Fin (n + 1)) (by simpa using hn) (v := fun _ => (u : E)) (s := {0}) (by
      constructor
      · intro i; simp
      · intro i j hij; exact absurd (Subsingleton.elim i j) hij)
  have hb0 : b 0 = u := hb 0 rfl
  have mq : Measurable fun x : E => (qq (x, u), mm (x, u)) :=
    measurable_qm.comp (measurable_id.prodMk measurable_const)
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map mq (by fun_prop)]
  congr 1
  funext y
  have q0 : ⟪∑ i, y i • b i, (u : E)⟫ = y 0 := by
    rw [← hb0, sum_inner, Finset.sum_eq_single 0]
    · simp [inner_smul_left]
    · intro i _ hi; simp [inner_smul_left, b.orthonormal.2 hi]
    · simp
  have r0 : ‖∑ i, y i • b i‖ ^ 2 = ∑ i, y i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
    simp [sq]
  have r1 : ‖∑ i, y i • b i‖ ^ 2 - y 0 ^ 2 = ∑ k : Fin n, y k.succ ^ 2 := by
    rw [r0, Fin.sum_univ_succ]; ring
  simp only [Function.comp_apply, qq, mm]
  rw [q0, r1]

/-- `prop:reduction`(ii). -/
theorem law_qm [Nontrivial E] {n : ℕ} (hn : Module.finrank ℝ E = n + 1) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hi : iIndepFun X P) :
    (rho (L0 : E → ℝ)).map (fun z => (qq z, mm z)) =
      P.map fun ω => (X 0 ω, ∑ k ∈ Finset.range n, X (k + 1) ω ^ 2) := by
  have hpi : P.map (fun ω (i : Fin (n + 1)) => X i ω) =
      Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1 := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map (f := fun i : Fin (n + 1) => X i)
      fun i => (hX i).aemeasurable).mp (hi.precomp Fin.val_injective)
    rw [h]; simp_rw [fun i : Fin (n + 1) => (hX i).map_eq]
  have e : (fun ω => (X 0 ω, ∑ k ∈ Finset.range n, X (k + 1) ω ^ 2)) =
      (fun y : Fin (n + 1) → ℝ => (y 0, ∑ k : Fin n, y k.succ ^ 2)) ∘
        fun ω (i : Fin (n + 1)) => X i ω := by
    funext ω
    simp only [Function.comp_apply, Fin.val_zero, Fin.val_succ]
    rw [Finset.sum_range fun k => X (k + 1) ω ^ 2]
  have mX : AEMeasurable (fun ω (i : Fin (n + 1)) => X i ω) P :=
    AEMeasurable.of_eval fun i => (hX i).aemeasurable
  have my : Measurable fun y : Fin (n + 1) → ℝ => (y 0, ∑ k : Fin n, y k.succ ^ 2) := by fun_prop
  rw [e, ← AEMeasurable.map_map_of_aemeasurable my.aemeasurable mX, hpi, rho_L0]
  ext s hs
  rw [Measure.map_apply measurable_qm hs, Measure.prod_apply_symm (measurable_qm hs)]
  have : ∀ u : Dir E, stdGaussian E ((fun x => (x, u)) ⁻¹' ((fun z => (qq z, mm z)) ⁻¹' s)) =
      (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1).map
        (fun y => (y 0, ∑ k : Fin n, y k.succ ^ 2)) s := by
    intro u
    have mq : Measurable fun x : E => (qq (x, u), mm (x, u)) :=
      measurable_qm.comp (measurable_id.prodMk measurable_const)
    rw [← law_fixed hn u, Measure.map_apply mq hs]
    rfl
  simp [this]

/-- Almost every start has `x` not parallel to `u`, for `D ≥ 2`. -/
theorem mm_pos [Nontrivial E] {n : ℕ} (hn : Module.finrank ℝ E = n + 1) (h0 : 0 < n) :
    ∀ᵐ z ∂rho (L0 : E → ℝ), 0 < mm z := by
  have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
  have key : ∀ u : Dir E, ∀ᵐ x ∂stdGaussian E, 0 < mm (x, u) := by
    intro u
    have mq : Measurable fun x : E => (qq (x, u), mm (x, u)) :=
      measurable_qm.comp (measurable_id.prodMk measurable_const)
    have my : Measurable fun y : Fin (n + 1) → ℝ => (y 0, ∑ k : Fin n, y k.succ ^ 2) := by fun_prop
    have h := (ae_map_iff mq.aemeasurable hs (μ := stdGaussian E)).symm
    refine h.mpr ?_
    rw [law_fixed hn u, ae_map_iff my.aemeasurable hs]
    have a : ∀ᵐ y ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1),
        y (Fin.succ ⟨0, h0⟩) ≠ 0 := by
      have : ∀ᵐ t ∂gaussianReal 0 1, t ≠ (0 : ℝ) := by
        have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
        exact Measure.ae_ne _ 0
      exact (measurePreserving_eval (fun _ : Fin (n + 1) => gaussianReal 0 1)
        (Fin.succ ⟨0, h0⟩)).quasiMeasurePreserving.ae this
    filter_upwards [a] with y hy
    exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨⟨0, h0⟩, Finset.mem_univ _, by positivity⟩
  have hS : MeasurableSet {z : Phase E | 0 < mm z} := measurable_qm hs
  rw [rho_L0, ae_iff]
  have hc : MeasurableSet {z : Phase E | ¬0 < mm z} := hS.compl
  rw [Measure.prod_apply_symm hc]
  have : ∀ u : Dir E, stdGaussian E ((fun x => (x, u)) ⁻¹' {z : Phase E | ¬0 < mm z}) = 0 :=
    fun u => ae_iff.mp (key u)
  simp only [this, lintegral_zero]

end RTS.GaussianStart
