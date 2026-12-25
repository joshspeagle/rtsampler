import RTS.Directional.Harris.HarrisExplicitRate
import RTS.Dynamics.GaussianPlane.RefreshedCosineLaw
import RTS.Concentration.UTurn.SquaredCoordinateFlow
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# Laws that are invariant under rotations (paper: `lem:gc-reduction`, `prop:gc-ergodic`)

* `sym`: a finite measure that is invariant under the isometries that fix the orthogonal complement of a subspace is unchanged if the component in
  the subspace is replaced by a vector of the same length with a uniform direction.
* `iso_all`: the case of all isometries.
* `iso_axis`: the case of the isometries that fix a unit vector `v`. The cosine with a second unit vector is then an explicit function of the
  cosine with `v` and an independent variable with law `cosLaw (D-1)`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.BiasIso

open Sampler Existence LargeSquare RadialLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section general

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

/-- The component of `y` in the range of an isometry `j`, as a vector of the source. -/
noncomputable def comp (j : F →ₗᵢ[ℝ] E) (y : E) : F := ContinuousLinearMap.adjoint j.toContinuousLinearMap y

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] [Nontrivial F] in
theorem inner_comp (j : F →ₗᵢ[ℝ] E) (y : E) (v : F) : ⟪comp j y, v⟫ = ⟪y, j v⟫ := by
  unfold comp; rw [ContinuousLinearMap.adjoint_inner_left]; rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] [Nontrivial F] in
theorem continuous_comp (j : F →ₗᵢ[ℝ] E) : Continuous (comp j) := (ContinuousLinearMap.adjoint j.toContinuousLinearMap).continuous

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] [Nontrivial F] in
theorem comp_self (j : F →ₗᵢ[ℝ] E) (v : F) : comp j (j v) = v := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_comp, j.inner_map_map]

/-- The mean of `e^{i⟪a,w⟫}` over the sphere depends on `|a|` only. -/
theorem sphere_char {a b : F} (h : ‖a‖ = ‖b‖) :
    ∫ w : Dir F, Complex.exp ((⟪(w : F), a⟫ : ℝ) * Complex.I) ∂unif F = ∫ w : Dir F, Complex.exp ((⟪(w : F), b⟫ : ℝ) * Complex.I) ∂unif F := by
  obtain ⟨g, hg⟩ := exists_rot h
  have mr : Measurable (rotD g : Dir F → Dir F) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have : ∫ w : Dir F, Complex.exp ((⟪(w : F), b⟫ : ℝ) * Complex.I) ∂unif F =
      ∫ w : Dir F, Complex.exp ((⟪(w : F), b⟫ : ℝ) * Complex.I) ∂((unif F).map (rotD g)) := by rw [unif_rot]
  rw [this, integral_map mr.aemeasurable (by fun_prop)]
  refine integral_congr_ae (.of_forall fun w => ?_)
  have : ⟪((rotD g w : Dir F) : F), b⟫ = ⟪(w : F), a⟫ := by rw [← hg]; exact g.inner_map_map _ _
  simp only [this]

/-- The replacement of the component in the range of `j` by a vector of the same length in the direction `w`. -/
noncomputable def repl (j : F →ₗᵢ[ℝ] E) (p : E × Dir F) : E := p.1 - j (comp j p.1) + ‖comp j p.1‖ • j (p.2 : F)

omit [MeasurableSpace F] [BorelSpace F] [Nontrivial F] in
theorem measurable_repl [MeasurableSpace F] [BorelSpace F] (j : F →ₗᵢ[ℝ] E) : Measurable (repl j) := by
  have h1 := continuous_comp j
  have h2 := j.continuous
  have : Continuous (repl j) := by unfold repl; fun_prop
  exact this.measurable

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] [Nontrivial F] in
theorem inner_repl (j : F →ₗᵢ[ℝ] E) (y ξ : E) (w : Dir F) :
    ⟪repl j (y, w), ξ⟫ = ⟪y, ξ⟫ - ⟪comp j y, comp j ξ⟫ + ‖comp j y‖ * ⟪(w : F), comp j ξ⟫ := by
  have h1 : ⟪j (comp j y), ξ⟫ = ⟪comp j y, comp j ξ⟫ := by rw [real_inner_comm, ← inner_comp, real_inner_comm]
  have h2 : ⟪j (w : F), ξ⟫ = ⟪(w : F), comp j ξ⟫ := by rw [real_inner_comm, ← inner_comp, real_inner_comm]
  simp only [repl, inner_add_left, inner_sub_left, real_inner_smul_left, h1, h2]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] [Nontrivial F] in
theorem inner_shift (j : F →ₗᵢ[ℝ] E) (y ξ : E) (w : Dir F) :
    ⟪y, ξ - j (comp j ξ) + ‖comp j ξ‖ • j (w : F)⟫ = ⟪y, ξ⟫ - ⟪comp j y, comp j ξ⟫ + ‖comp j ξ‖ * ⟪(w : F), comp j y⟫ := by
  rw [inner_add_right, inner_sub_right, inner_smul_right, ← inner_comp, ← inner_comp, real_inner_comm (w : F)]

omit [Nontrivial F] in
/-- The characteristic function of an invariant measure does not change under a rotation of the argument in the range of `j`. -/
theorem char_shift (j : F →ₗᵢ[ℝ] E) {lam : Measure E}
    (hinv : ∀ g : E ≃ₗᵢ[ℝ] E, (∀ y, (∀ v, ⟪j v, y⟫ = 0) → g y = y) → lam.map g = lam) (ξ : E) (w : Dir F) :
    ∫ y, Complex.exp ((⟪y, ξ⟫ : ℝ) * Complex.I) ∂lam =
      ∫ y, Complex.exp ((⟪y, ξ - j (comp j ξ) + ‖comp j ξ‖ • j (w : F)⟫ : ℝ) * Complex.I) ∂lam := by
  obtain ⟨a, ha⟩ : ∃ a, a = j (comp j ξ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖comp j ξ‖ • j (w : F) := ⟨_, rfl⟩
  have nab : ‖a‖ = ‖b‖ := by rw [ha, hb, j.norm_map, norm_smul, j.norm_map, norm_dir, mul_one, norm_norm]
  obtain ⟨g, hg⟩ : ∃ g, g = (ℝ ∙ (a - b))ᗮ.reflection := ⟨_, rfl⟩
  have ea : g a = b := by rw [hg]; exact Submodule.reflection_sub nab
  have fx : ∀ y, (∀ v, ⟪j v, y⟫ = 0) → g y = y := fun y hy => by
    rw [hg]
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ha, hb, ← map_smul, ← map_sub]
    exact hy _
  have ex : g (ξ - a) = ξ - a := fx _ fun v => by
    rw [ha, inner_sub_right, j.inner_map_map, real_inner_comm, ← inner_comp, real_inner_comm, sub_self]
  have inv := hinv g fx
  rw [← ha, ← hb]
  conv_rhs => rw [← inv]
  rw [integral_map g.continuous.aemeasurable (by fun_prop)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have : ⟪g y, ξ - a + b⟫ = ⟪y, ξ⟫ := by
    have e : ξ - a + b = g ξ := by
      have : ξ = (ξ - a) + a := by abel
      conv_rhs => rw [this, map_add, ex, ea]
    rw [e, LinearIsometryEquiv.inner_map_map]
  simp only [this]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F] in
theorem swap_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {a : Measure X} {b : Measure Y} [SFinite a] [SFinite b] {f1 f2 : X × Y → ℂ}
    (i1 : Integrable f1 (a.prod b)) (i2 : Integrable f2 (a.prod b)) (h : ∀ x, ∫ y, f1 (x, y) ∂b = ∫ y, f2 (x, y) ∂b) :
    ∫ y, ∫ x, f1 (x, y) ∂a ∂b = ∫ p, f2 p ∂(a.prod b) := by
  rw [integral_prod _ i2, integral_integral_swap (f := fun (y : Y) (x : X) => f1 (x, y)) i1.swap]
  exact integral_congr_ae (.of_forall h)

/-- The two characteristic functions agree after the mean over the direction. -/
theorem char_mean (j : F →ₗᵢ[ℝ] E) (y ξ : E) : ∫ w : Dir F, Complex.exp ((⟪y, ξ - j (comp j ξ) + ‖comp j ξ‖ • j (w : F)⟫ : ℝ) * Complex.I) ∂unif F =
    ∫ w : Dir F, Complex.exp ((⟪repl j (y, w), ξ⟫ : ℝ) * Complex.I) ∂unif F := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = Complex.exp ((⟪y, ξ⟫ - ⟪comp j y, comp j ξ⟫ : ℝ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : F, p = ‖comp j y‖ • comp j ξ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : F, q = ‖comp j ξ‖ • comp j y := ⟨_, rfl⟩
  have e1 : ∀ w : Dir F, Complex.exp ((⟪repl j (y, w), ξ⟫ : ℝ) * Complex.I) = κ * Complex.exp ((⟪(w : F), p⟫ : ℝ) * Complex.I) := fun w => by
    rw [inner_repl, hκ, hp, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, inner_smul_right]
  have e2 : ∀ w : Dir F, Complex.exp ((⟪y, ξ - j (comp j ξ) + ‖comp j ξ‖ • j (w : F)⟫ : ℝ) * Complex.I) =
      κ * Complex.exp ((⟪(w : F), q⟫ : ℝ) * Complex.I) := fun w => by
    rw [inner_shift, hκ, hq, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, inner_smul_right]
  have n : ‖q‖ = ‖p‖ := by rw [hp, hq, norm_smul, norm_smul, norm_norm, norm_norm, mul_comm]
  rw [integral_congr_ae (.of_forall e2), integral_congr_ae (.of_forall e1), integral_const_mul, integral_const_mul, sphere_char n]

omit [Nontrivial F] in
theorem int_exp [IsFiniteMeasure (unif F)] {lam : Measure E} [IsFiniteMeasure lam] {φ : E × Dir F → ℝ} (h : Measurable φ) :
    Integrable (fun p => Complex.exp ((φ p : ℝ) * Complex.I)) (lam.prod (unif F)) := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun p => ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

/-- A finite measure that is invariant under the isometries that fix the orthogonal complement of the range of `j`. -/
theorem sym (j : F →ₗᵢ[ℝ] E) {lam : Measure E} [IsFiniteMeasure lam]
    (hinv : ∀ g : E ≃ₗᵢ[ℝ] E, (∀ y, (∀ v, ⟪j v, y⟫ = 0) → g y = y) → lam.map g = lam) : (lam.prod (unif F)).map (repl j) = lam := by
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  have mr := measurable_repl (E := E) j
  have hj := j.continuous
  have m1 : Measurable fun p : E × Dir F => ⟪p.1, ξ - j (comp j ξ) + ‖comp j ξ‖ • j (p.2 : F)⟫ := by fun_prop
  have m2 : Measurable fun p : E × Dir F => ⟪repl j p, ξ⟫ := by fun_prop
  rw [charFun_apply, charFun_apply, integral_map mr.aemeasurable (by fun_prop)]
  have s1 : ∫ y, Complex.exp ((⟪y, ξ⟫ : ℝ) * Complex.I) ∂lam =
      ∫ w : Dir F, ∫ y, Complex.exp ((⟪y, ξ - j (comp j ξ) + ‖comp j ξ‖ • j (w : F)⟫ : ℝ) * Complex.I) ∂lam ∂unif F := by
    rw [integral_congr_ae (.of_forall fun w => (char_shift j hinv ξ w).symm), integral_const, probReal_univ, one_smul]
  rw [s1]
  exact (swap_eq (int_exp m1) (int_exp m2) fun y => char_mean j y ξ).symm

end general

section all

variable [Nontrivial E]

/-- A finite measure that is invariant under all isometries. -/
theorem iso_all {lam : Measure E} [IsFiniteMeasure lam] (hinv : ∀ g : E ≃ₗᵢ[ℝ] E, lam.map g = lam) {G : E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y ∂lam = ∫⁻ y, ∫⁻ v : Dir E, G (‖y‖ • (v : E)) ∂unif E ∂lam := by
  have h := sym (F := E) (LinearIsometry.id) (lam := lam) fun g _ => hinv g
  have e : ∀ p : E × Dir E, repl LinearIsometry.id p = ‖p.1‖ • (p.2 : E) := fun p => by
    have : comp LinearIsometry.id p.1 = p.1 := comp_self LinearIsometry.id p.1
    simp only [repl, this, LinearIsometry.id_apply, sub_self, zero_add]
  conv_lhs => rw [← h]
  rw [lintegral_map hG (measurable_repl _)]
  simp only [e]
  have m1 : Measurable fun p : E × Dir E => G (‖p.1‖ • (p.2 : E)) := hG.comp (by fun_prop)
  exact lintegral_prod _ m1.aemeasurable

end all

section axis

/-- The hyperplane orthogonal to `v`. -/
noncomputable abbrev hyp (v : E) : Submodule ℝ E := (ℝ ∙ v)ᗮ

variable {v e : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_hyp (v : E) (w : hyp v) : ⟪v, (w : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2

omit [MeasurableSpace E] [BorelSpace E] in
theorem comp_hyp (hv : ‖v‖ = 1) (y : E) : ((comp (hyp v).subtypeₗᵢ y : hyp v) : E) = y - ⟪v, y⟫ • v := by
  have hw : y - ⟪v, y⟫ • v ∈ hyp v := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv]; ring
  have : comp (hyp v).subtypeₗᵢ y = ⟨y - ⟪v, y⟫ • v, hw⟩ := by
    refine ext_inner_right ℝ fun x => ?_
    rw [inner_comp]
    change ⟪y, (x : E)⟫ = ⟪y - ⟪v, y⟫ • v, (x : E)⟫
    rw [inner_sub_left, real_inner_smul_left, inner_hyp]; ring
  rw [this]

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_comp_hyp (hv : ‖v‖ = 1) (y : E) : ‖comp (hyp v).subtypeₗᵢ y‖ = √(‖y‖ ^ 2 - ⟪v, y⟫ ^ 2) := by
  have e : ‖comp (hyp v).subtypeₗᵢ y‖ = ‖((comp (hyp v).subtypeₗᵢ y : hyp v) : E)‖ := rfl
  rw [e, comp_hyp hv, ← Real.sqrt_sq (norm_nonneg (y - ⟪v, y⟫ • v)), norm_sub_sq_real, norm_smul, hv, mul_one, Real.norm_eq_abs,
    sq_abs, inner_smul_right, real_inner_comm]
  congr 1; ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem nontrivial_hyp (hD : 2 ≤ Module.finrank ℝ E) (hv : ‖v‖ = 1) : Module.finrank ℝ (hyp v) = Module.finrank ℝ E - 1 ∧ Nontrivial (hyp v) := by
  have : Fact (Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1) := ⟨by omega⟩
  have h := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := Module.finrank ℝ E - 1) (v := v) (by
    intro h0; rw [h0, norm_zero] at hv; exact zero_ne_one hv)
  exact ⟨h, Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [h]; omega)⟩

/-- A finite measure that is invariant under the isometries that fix `v`: the component orthogonal to `v` has a uniform direction. -/
theorem iso_axis (hD : 2 ≤ Module.finrank ℝ E) (hv : ‖v‖ = 1) {lam : Measure E} [IsFiniteMeasure lam]
    (hinv : ∀ g : E ≃ₗᵢ[ℝ] E, g v = v → lam.map g = lam) {G : E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y ∂lam = ∫⁻ y, ∫⁻ w : Dir (hyp v), G (⟪v, y⟫ • v + √(‖y‖ ^ 2 - ⟪v, y⟫ ^ 2) • ((w : hyp v) : E)) ∂unif (hyp v) ∂lam := by
  haveI := (nontrivial_hyp hD hv).2
  have h := sym (hyp v).subtypeₗᵢ (lam := lam) fun g hg => hinv g (hg v fun w => by
    rw [real_inner_comm]; exact inner_hyp v w)
  have e : ∀ p : E × Dir (hyp v), repl (hyp v).subtypeₗᵢ p = ⟪v, p.1⟫ • v + √(‖p.1‖ ^ 2 - ⟪v, p.1⟫ ^ 2) • ((p.2 : hyp v) : E) := fun p => by
    unfold repl
    rw [norm_comp_hyp hv]
    change p.1 - ((comp (hyp v).subtypeₗᵢ p.1 : hyp v) : E) + _ = _
    rw [comp_hyp hv]
    change p.1 - (p.1 - ⟪v, p.1⟫ • v) + √(‖p.1‖ ^ 2 - ⟪v, p.1⟫ ^ 2) • ((p.2 : hyp v) : E) = _
    abel
  conv_lhs => rw [← h]
  rw [lintegral_map hG (measurable_repl _)]
  simp only [e]
  have m1 : Measurable fun p : E × Dir (hyp v) => G (⟪v, p.1⟫ • v + √(‖p.1‖ ^ 2 - ⟪v, p.1⟫ ^ 2) • ((p.2 : hyp v) : E)) := hG.comp (by fun_prop)
  exact lintegral_prod _ m1.aemeasurable

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The length and the cosine of the replaced vector. -/
theorem repl_norm (hv : ‖v‖ = 1) (y : E) (w : Dir (hyp v)) :
    ‖⟪v, y⟫ • v + √(‖y‖ ^ 2 - ⟪v, y⟫ ^ 2) • ((w : hyp v) : E)‖ = ‖y‖ := by
  have nw : ‖((w : hyp v) : E)‖ = 1 := norm_dir w
  have cs : ⟪v, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
    have := abs_real_inner_le_norm v y
    rw [hv, one_mul] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have : ‖⟪v, y⟫ • v + √(‖y‖ ^ 2 - ⟪v, y⟫ ^ 2) • ((w : hyp v) : E)‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hv, nw, inner_smul_right, real_inner_smul_left, inner_hyp, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by linarith)]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem repl_inner (hv : ‖v‖ = 1) (y : E) (w : Dir (hyp v)) :
    ⟪v, ⟪v, y⟫ • v + √(‖y‖ ^ 2 - ⟪v, y⟫ ^ 2) • ((w : hyp v) : E)⟫ = ⟪v, y⟫ := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_hyp, real_inner_self_eq_norm_sq, hv]; ring

/-- The mean of `H(⟪w, e⟫)` over the unit sphere orthogonal to `v`. -/
theorem hyp_cos (hD : 3 ≤ Module.finrank ℝ E) (hv : ‖v‖ = 1) (he : ‖e‖ = 1) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ w : Dir (hyp v), H ⟪((w : hyp v) : E), e⟫ ∂unif (hyp v) = ∫⁻ t, H (√(1 - ⟪v, e⟫ ^ 2) * t) ∂cosLaw (Module.finrank ℝ E - 1) := by
  obtain ⟨fr, nt⟩ := nontrivial_hyp (by omega) hv
  obtain ⟨x, hx⟩ : ∃ x, x = comp (hyp v).subtypeₗᵢ e := ⟨_, rfl⟩
  have nx : ‖x‖ = √(1 - ⟪v, e⟫ ^ 2) := by rw [hx, norm_comp_hyp hv, he, one_pow]
  have ix : ∀ w : Dir (hyp v), ⟪((w : hyp v) : E), e⟫ = ⟪x, (w : hyp v)⟫ := fun w => by
    rw [hx, inner_comp, real_inner_comm]; rfl
  haveI := cosLaw_prob (D := Module.finrank ℝ E - 1) (by omega)
  simp only [ix, ← nx]
  rcases eq_or_ne x 0 with h0 | h0
  · simp [h0]
  have law := law_cosine_of (E := hyp v) (by rw [fr]; omega) h0
  have mm : Measurable fun u : Dir (hyp v) => ⟪x, (u : hyp v)⟫ / ‖x‖ := by fun_prop
  have mH : Measurable fun t => H (‖x‖ * t) := hH.comp (by fun_prop)
  rw [← fr, ← law, lintegral_map mH mm]
  refine lintegral_congr fun w => ?_
  congr 1
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  field_simp

end axis

section oneD

/-- The density of the cosine is bounded below on `[-0.92, 0.92]`. -/
theorem dens_low (p : ℝ) {t : ℝ} (ht : |t| ≤ 23 / 25) : (3 / 20 : ℝ) ^ |p| ≤ (1 - t ^ 2) ^ p := by
  have t2 : t ^ 2 ≤ (23 / 25) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have b1 : (3 / 20 : ℝ) ≤ 1 - t ^ 2 := by norm_num at t2 ⊢; linarith
  have b2 : 1 - t ^ 2 ≤ 1 := by linarith [sq_nonneg t]
  rcases le_total 0 p with hp | hp
  · rw [abs_of_nonneg hp]; exact rpow_le_rpow (by norm_num) b1 hp
  · exact (rpow_le_one (by norm_num) (by norm_num) (abs_nonneg p)).trans (one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) b2 hp)

theorem lint_affine {α β : ℝ} (β0 : 0 < β) (β1 : β ≤ 1) {H : ℝ → ℝ≥0∞} (hH : Measurable H) : ∫⁻ τ, H τ ≤ ∫⁻ t, H (α + β * t) := by
  have h1 : ∫⁻ t, H (α + β * t) = ∫⁻ y, H (α + y) ∂(Measure.map (β * ·) volume) := by
    have mA : Measurable fun y => H (α + y) := hH.comp (by fun_prop)
    rw [lintegral_map mA (by fun_prop)]
  rw [h1, Real.map_volume_mul_left β0.ne', lintegral_smul_measure, lintegral_add_left_eq_self (fun y => H y) α, abs_of_nonneg (by positivity)]
  refine le_mul_of_one_le_left zero_le ?_
  rw [ENNReal.one_le_ofReal]; exact (one_le_inv₀ β0).mpr β1

/-- The set `|τ| ≤ 9/10`. -/
def mid : Set ℝ := {τ | |τ| ≤ 9 / 10}

theorem meas_mid : MeasurableSet mid := measurableSet_le measurable_norm measurable_const

/-- The law of `c₂ c₁ + s₂ s₁ t` for `t` with law `cosLaw n` dominates `cosLaw (n+1)` on `|τ| ≤ 9/10`, if the cosines `c₁`, `c₂` are small. -/
theorem one_dim {n : ℕ} (hn : 2 ≤ n) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ c₁ c₂ : ℝ, |c₁| ≤ 1 / 10 → |c₂| ≤ 1 / 10 → ∀ G : ℝ → ℝ≥0∞, Measurable G →
    c * ∫⁻ τ, mid.indicator G τ ∂cosLaw (n + 1) ≤ ∫⁻ t, G (c₂ * c₁ + √(1 - c₂ ^ 2) * √(1 - c₁ ^ 2) * t) ∂cosLaw n := by
  obtain ⟨a0, a1⟩ := weight_mass hn
  obtain ⟨b0, b1⟩ := weight_mass (show 2 ≤ n + 1 by omega)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (3 / 20 : ℝ) ^ |((n : ℝ) - 3) / 2| := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; exact rpow_pos_of_pos (by norm_num) _
  refine ⟨(weight n univ)⁻¹ * ENNReal.ofReal κ * weight (n + 1) univ, ?_, ?_, fun c₁ c₂ h1 h2 G hG => ?_⟩
  · exact mul_ne_zero (mul_ne_zero (ENNReal.inv_ne_zero.mpr a1) (ENNReal.ofReal_pos.mpr κ0).ne') b0
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr a0) ENNReal.ofReal_ne_top) b1
  obtain ⟨α, hα⟩ : ∃ α, α = c₂ * c₁ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = √(1 - c₂ ^ 2) * √(1 - c₁ ^ 2) := ⟨_, rfl⟩
  have αb : |α| ≤ 1 / 100 := by
    rw [hα, abs_mul]; calc |c₂| * |c₁| ≤ 1 / 10 * (1 / 10) := mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have sq : ∀ c : ℝ, |c| ≤ 1 / 10 → 99 / 100 ≤ 1 - c ^ 2 ∧ 1 - c ^ 2 ≤ 1 := fun c hc => by
    have : c ^ 2 ≤ (1 / 10) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    exact ⟨by norm_num at this ⊢; linarith, by linarith [sq_nonneg c]⟩
  have βl : 99 / 100 ≤ β := by
    rw [hβ, ← Real.sqrt_mul (by linarith [(sq c₂ h2).1])]
    refine Real.le_sqrt_of_sq_le ?_
    have := mul_le_mul (sq c₂ h2).1 (sq c₁ h1).1 (by norm_num) (by linarith [(sq c₂ h2).1])
    norm_num at this ⊢; linarith
  have βu : β ≤ 1 := by
    rw [hβ]
    exact mul_le_one₀ (Real.sqrt_le_one.mpr (sq c₂ h2).2) (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (sq c₁ h1).2)
  have β0 : 0 < β := by linarith
  rw [← hα, ← hβ]
  have mG := hG.indicator meas_mid
  -- upper bound of the left side
  have L1 : ∫⁻ τ, mid.indicator G τ ∂cosLaw (n + 1) ≤ (weight (n + 1) univ)⁻¹ * ∫⁻ τ, mid.indicator G τ := by
    rw [cosLaw, lintegral_smul_measure, smul_eq_mul, lintegral_weight _ mG]
    refine mul_le_mul' le_rfl ?_
    have h3 : ∫⁻ t in Ioo (-1 : ℝ) 1, mid.indicator G t * ENNReal.ofReal ((1 - t ^ 2) ^ ((((n + 1 : ℕ) : ℝ) - 3) / 2)) ≤
        ∫⁻ t in Ioo (-1 : ℝ) 1, mid.indicator G t := by
      refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
      refine mul_le_of_le_one_right zero_le ?_
      rw [ENNReal.ofReal_le_one]
      refine rpow_le_one (by nlinarith [ht.1, ht.2]) (by linarith [sq_nonneg t]) ?_
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast; linarith
    exact h3.trans (setLIntegral_le_lintegral _ _)
  -- lower bound of the right side
  have L2 : (weight n univ)⁻¹ * (ENNReal.ofReal κ * ∫⁻ τ, mid.indicator G τ) ≤ ∫⁻ t, G (α + β * t) ∂cosLaw n := by
    have m1 : Measurable fun t => G (α + β * t) := hG.comp (by fun_prop)
    rw [cosLaw, lintegral_smul_measure, smul_eq_mul, lintegral_weight _ m1]
    gcongr
    calc ENNReal.ofReal κ * ∫⁻ τ, mid.indicator G τ ≤ ENNReal.ofReal κ * ∫⁻ t, mid.indicator G (α + β * t) :=
          mul_le_mul' le_rfl (lint_affine β0 βu mG)
      _ = ∫⁻ t, mid.indicator G (α + β * t) * ENNReal.ofReal κ := by rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; simp only [mul_comm]
      _ ≤ ∫⁻ t, (Ioo (-1 : ℝ) 1).indicator (fun t => G (α + β * t) * ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))) t := by
          refine lintegral_mono fun t => ?_
          by_cases ht : α + β * t ∈ mid
          · have h3 : |α + β * t| ≤ 9 / 10 := ht
            have h4 : |t| ≤ 23 / 25 := by
              have : β * |t| ≤ 9 / 10 + 1 / 100 := by
                have h5 := abs_sub (α + β * t) α
                rw [add_sub_cancel_left, abs_mul, abs_of_pos β0] at h5; linarith
              nlinarith [abs_nonneg t]
            have h6 : t ∈ Ioo (-1 : ℝ) 1 := by have := abs_le.mp h4; exact ⟨by linarith [this.1], by linarith [this.2]⟩
            rw [indicator_of_mem ht, indicator_of_mem h6, hκ]
            gcongr
            exact dens_low _ h4
          · rw [indicator_of_notMem ht, zero_mul]; exact zero_le
      _ = _ := lintegral_indicator measurableSet_Ioo _
  calc (weight n univ)⁻¹ * ENNReal.ofReal κ * weight (n + 1) univ * ∫⁻ τ, mid.indicator G τ ∂cosLaw (n + 1)
      ≤ (weight n univ)⁻¹ * ENNReal.ofReal κ * weight (n + 1) univ * ((weight (n + 1) univ)⁻¹ * ∫⁻ τ, mid.indicator G τ) := by gcongr
    _ = (weight n univ)⁻¹ * (ENNReal.ofReal κ * ∫⁻ τ, mid.indicator G τ) := by
        rw [mul_assoc _ (weight (n + 1) univ), ← mul_assoc (weight (n + 1) univ), ENNReal.mul_inv_cancel b0 b1, one_mul, mul_assoc]
    _ ≤ _ := L2

end oneD

end RTS.BiasIso
