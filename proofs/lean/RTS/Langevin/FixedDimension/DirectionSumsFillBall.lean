import RTS.Bias.NoisyChain.KickedDirectionNullSets
/-!
# Sums of two directions fill a ball (part of `res:finiteD`(i))

If a property holds at `z + h (a/|a| + b/|b|)` for almost all `a` and almost all `b`, then it holds almost everywhere in some ball
(`ball_of_dirs`). The map `x ↦ a₀/|a₀| + b₀/|b₀|` with `a₀ = a + (x·p) p` and `b₀ = b + x` has an invertible derivative at `x = 0`
for `(a, b)` close to an orthonormal pair `(q, p)`.
-/
open MeasureTheory Measure Real ProbabilityTheory Metric Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDSum
open Sampler NoisyStep

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The direction of a vector. -/
noncomputable def dr (a : E) : E := ‖a‖⁻¹ • a

theorem cd_dr {a : E} (ha : a ≠ 0) : ContDiffAt ℝ 1 (dr : E → E) a :=
  ((contDiffAt_norm ℝ ha).inv (norm_ne_zero_iff.mpr ha)).smul contDiffAt_id

theorem fd_norm {x : E} (hx : x ≠ 0) : HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have n0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  have e1 : (fun y : E => √(‖y‖ ^ 2)) = fun y => ‖y‖ := funext fun y => Real.sqrt_sq (norm_nonneg _)
  rw [e1, Real.sqrt_sq n0.le] at h1
  refine h1.congr_fderiv ?_
  ext v
  change 1 / (2 * ‖x‖) * (2 • innerSL ℝ x) v = ‖x‖⁻¹ * innerSL ℝ x v
  have e2 : (2 • innerSL ℝ x) v = 2 * innerSL ℝ x v := by rw [two_smul, two_mul]; rfl
  rw [e2]; field_simp

theorem fd_dr {a : E} (ha : ‖a‖ = 1) (v : E) : fderiv ℝ (dr : E → E) a v = v - ⟪a, v⟫ • a := by
  have a0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  have h1 := fd_norm a0
  have h2 := (hasDerivAt_inv (norm_ne_zero_iff.mpr a0)).comp_hasFDerivAt a h1
  have h3 := h2.smul (hasFDerivAt_id a)
  have e : (dr : E → E) = fun y => ((fun t : ℝ => t⁻¹) ∘ fun y : E => ‖y‖) y • id y := rfl
  rw [e]
  have h4 := h3.fderiv
  refine (congrArg (fun L : E →L[ℝ] E => L v) h4).trans ?_
  simp [ha, sub_eq_add_neg]

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_dr : Measurable (dr : E → E) := measurable_norm.inv.smul measurable_id

/-- **Sums of two directions.** -/
theorem ball_of_dirs (hE : 2 ≤ Module.finrank ℝ E) {R : E → Prop} (mR : MeasurableSet {z | R z}) {h : ℝ} (h0 : h ≠ 0) {z : E}
    (H : ∀ᵐ a ∂(volume : Measure E), ∀ᵐ b ∂(volume : Measure E), R (z + h • dr a + h • dr b)) :
    ∃ c ρ, 0 < ρ ∧ ∀ᵐ x ∂(volume : Measure E).restrict (ball c ρ), R x := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨p, hp⟩ : ∃ p : E, ‖p‖ = 1 := exists_norm_eq E zero_le_one
  obtain ⟨q, hq, hpq, -⟩ := exists_normal hE (0 : E) ⟨p, by simpa using hp⟩
  have hpq : ⟪p, q⟫ = 0 := hpq
  have p0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  have q0 : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; exact one_ne_zero)
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] E, ∀ x, L x = ⟪p, x⟫ • p := ⟨(innerSL ℝ p).smulRight p, fun x => rfl⟩
  have md := measurable_dr (E := E)
  have mg : Measurable fun w : E × E => z + h • dr w.1 + h • dr w.2 :=
    (measurable_const.add ((md.comp measurable_fst).const_smul h)).add ((md.comp measurable_snd).const_smul h)
  have H1 : ∀ᵐ w ∂(volume : Measure (E × E)), R (z + h • dr w.1 + h • dr w.2) := by
    rw [Measure.volume_eq_prod]; exact (Measure.ae_prod_iff_ae_ae (mg mR)).mpr H
  have : (volume : Measure (E × E)).IsAddRightInvariant :=
      inferInstanceAs (((volume : Measure E).prod (volume : Measure E)).IsAddRightInvariant)
  have H2 : ∀ x : E, ∀ᵐ w ∂(volume : Measure (E × E)), R (z + h • dr (w.1 + L x) + h • dr (w.2 + x)) := fun x =>
    (eventually_add_right_iff (volume : Measure (E × E)) ((L x, x) : E × E) (p := fun w =>
        R (z + h • dr w.1 + h • dr w.2))).mpr H1
  have ma : Measurable fun w : E × (E × E) => ((w.2.1 + L w.1, w.2.2 + w.1) : E × E) := by fun_prop
  have H3 : ∀ᵐ w ∂(volume : Measure (E × E)), ∀ᵐ x ∂(volume : Measure E), R (z + h • dr (w.1 + L x) + h • dr (w.2 + x)) :=
    (Measure.ae_ae_comm (μ := (volume : Measure E)) (ν := (volume : Measure (E × E))) ((mg.comp ma) mR)).mp (.of_forall H2)
  -- the derivative near `(q, p)`
  obtain ⟨D, hD⟩ : ∃ D : E × E → (E →L[ℝ] E), D = fun w => (fderiv ℝ dr w.1).comp L + fderiv ℝ dr w.2 := ⟨_, rfl⟩
  have cf : ∀ {a : E}, a ≠ 0 → ContinuousAt (fderiv ℝ (dr : E → E)) a := fun ha =>
    ((cd_dr ha).fderiv_right (m := 0) (by norm_num)).continuousAt
  have cD : ContinuousAt D (q, p) := by
    rw [hD]
    have c1 : ContinuousAt (fun w : E × E => fderiv ℝ dr w.1) (q, p) := ContinuousAt.comp (cf q0) continuousAt_fst
    have c2 : ContinuousAt (fun w : E × E => fderiv ℝ dr w.2) (q, p) := ContinuousAt.comp (cf p0) continuousAt_snd
    exact (c1.clm_comp continuousAt_const).add c2
  have e1 : D (q, p) = ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) := by
    ext v
    rw [hD]
    show fderiv ℝ dr q (L v) + fderiv ℝ dr p v = v
    rw [hL, fd_dr hq, fd_dr hp, inner_smul_right, real_inner_comm p q, hpq]
    simp
  have N1 : ∀ᶠ w in 𝓝 (q, p), D w ∈ Set.range ((↑) : (E ≃L[ℝ] E) → (E →L[ℝ] E)) :=
    cD (by rw [e1]; exact ContinuousLinearEquiv.nhds _)
  have N2 : ∀ᶠ w : E × E in 𝓝 (q, p), w.1 ≠ 0 := continuousAt_fst.eventually_ne q0
  have N3 : ∀ᶠ w : E × E in 𝓝 (q, p), w.2 ≠ 0 := continuousAt_snd.eventually_ne p0
  obtain ⟨⟨a, b⟩, hw, ⟨e, he⟩, ha, hb⟩ := (Measure.dense_of_ae H3).inter_nhds_nonempty (N1.and (N2.and N3))
  simp only at ha hb hw
  obtain ⟨f, hf⟩ : ∃ f : E → E, f = fun x => z + h • dr (a + L x) + h • dr (b + x) := ⟨_, rfl⟩
  have sd : HasStrictFDerivAt f (h • D (a, b)) 0 := by
    have s1 : HasStrictFDerivAt (fun x => a + L x) L 0 := L.hasStrictFDerivAt.const_add a
    have s2 : HasStrictFDerivAt (fun x => b + x) (ContinuousLinearMap.id ℝ E) 0 := (hasStrictFDerivAt_id (0 : E)).const_add b
    have s3 : HasStrictFDerivAt (dr : E → E) (fderiv ℝ dr a) (a + L 0) := by
      rw [map_zero, add_zero]
      exact (cd_dr ha).hasStrictFDerivAt ((cd_dr ha).differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
    have s4 : HasStrictFDerivAt (dr : E → E) (fderiv ℝ dr b) (b + 0) := by
      rw [add_zero]
      exact (cd_dr hb).hasStrictFDerivAt ((cd_dr hb).differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
    have s5 := (((s3.comp (0 : E) s1).const_smul h).const_add z).add ((s4.comp (0 : E) s2).const_smul h)
    rw [hf]
    refine s5.congr_fderiv ?_
    rw [hD]; simp only [ContinuousLinearMap.comp_id, smul_add]
  have su : (h • D (a, b)).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨e.symm (h⁻¹ • y), ?_⟩
    show h • (D (a, b)) (e.symm (h⁻¹ • y)) = y
    rw [← he, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply, smul_smul, mul_inv_cancel₀ h0, one_smul]
  have M := sd.map_nhds_eq_of_surj su
  have U1 : ∀ᶠ x in 𝓝 (0 : E), a + L x ≠ 0 := by
    have : ContinuousAt (fun x => a + L x) (0 : E) := by fun_prop
    exact this.eventually_ne (by rw [map_zero, add_zero]; exact ha)
  have U2 : ∀ᶠ x in 𝓝 (0 : E), b + x ≠ 0 := by
    have : ContinuousAt (fun x => b + x) (0 : E) := by fun_prop
    exact this.eventually_ne (by rw [add_zero]; exact hb)
  have df : DifferentiableOn ℝ f {x | a + L x ≠ 0 ∧ b + x ≠ 0} := by
    intro x hx
    have d1 : DifferentiableAt ℝ (fun x => dr (a + L x)) x := by
      have k : DifferentiableAt ℝ (dr : E → E) (a + L x) := (cd_dr hx.1).differentiableAt one_ne_zero
      exact k.comp (f := fun x => a + L x) x (L.differentiableAt.const_add a)
    have d2 : DifferentiableAt ℝ (fun x => dr (b + x)) x := by
      have k : DifferentiableAt ℝ (dr : E → E) (b + x) := (cd_dr hx.2).differentiableAt one_ne_zero
      exact k.comp (f := fun x => b + x) x (differentiableAt_id.const_add b)
    rw [hf]
    exact (((d1.const_smul h).const_add z).add (d2.const_smul h)).differentiableWithinAt
  have im : f '' {x | a + L x ≠ 0 ∧ b + x ≠ 0} ∈ 𝓝 (f 0) := by rw [← M]; exact Filter.image_mem_map (U1.and U2)
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhds_iff.mp im
  refine ⟨f 0, ρ, ρ0, ?_⟩
  rw [ae_restrict_iff' measurableSet_ball]
  refine measure_mono_null ?_ (FinDNull.ae_image df (p := R) (by rw [hf]; exact hw))
  intro x hx
  have hx : ¬(x ∈ ball (f 0) ρ → R x) := hx
  push Not at hx
  exact ⟨hρ hx.1, hx.2⟩

end RTS.FinDSum
