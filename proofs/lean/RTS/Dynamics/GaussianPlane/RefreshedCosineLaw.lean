import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# The law of the refreshed cosine (paper: `prop:reduction`(iii))

Let `u` be uniform on the unit sphere of a space of dimension `D ≥ 2` and let `e` be a unit vector. The cosine `ω = u·e`
has the density proportional to `(1 - ω²)^{(D-3)/2}` on `(-1, 1)` (`law_cosine`), and for a random point `x` independent of
`u` the cosine of the angle between `x` and `u` is independent of `x` (`law_refresh`).

In the rapidity `β = artanh ω` a kick along `e` is a translation. The Jacobian of the kick (`thm:kick`(iii)) therefore makes
`cosh(β)^{D-1}` times the law of `β` a translation-invariant measure, which is a multiple of Lebesgue measure.
-/

open Real MeasureTheory Measure Set Metric
open scoped ENNReal RealInnerProductSpace NNReal Pointwise

namespace RTS.RadialLaw

open Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem abs_cosine_le {e : E} (he : ‖e‖ = 1) (u : Dir E) : |⟪(u : E), e⟫| ≤ 1 := by
  simpa [he] using abs_real_inner_le_norm (u : E) e

theorem ZK_axis {e : E} (he : ‖e‖ = 1) (t : ℝ) (u : Dir E) : ZK (t • e) u = cosh t + ⟪(u : E), e⟫ * sinh t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h1 : ‖t • e‖ = -t := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_neg h]
    rw [ZK, h1, smul_smul, show (-t)⁻¹ * t = -1 by rw [inv_neg, neg_mul, inv_mul_cancel₀ h.ne], neg_one_smul]
    simp [Z]
  · simp [ZK, Z]
  · have h1 : ‖t • e‖ = t := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos h]
    rw [ZK, h1, smul_smul, inv_mul_cancel₀ h.ne', one_smul, Z]

theorem inner_KK_axis {e : E} (he : ‖e‖ = 1) (t : ℝ) (u : Dir E) :
    ⟪(KK (t • e) u : E), e⟫ = (⟪(u : E), e⟫ * cosh t + sinh t) / (cosh t + ⟪(u : E), e⟫ * sinh t) := by
  rw [← ZK_axis he]
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h1 : ‖t • e‖ = -t := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_neg h]
    have h2 := inner_kick (e := -e) (u := (u : E)) (-t) (by simpa using he)
    change ⟪kick ‖t • e‖ (‖t • e‖⁻¹ • t • e) (u : E), e⟫ = _ / Z ‖t • e‖ (‖t • e‖⁻¹ • t • e) (u : E)
    rw [h1, smul_smul, show (-t)⁻¹ * t = -1 by rw [inv_neg, neg_mul, inv_mul_cancel₀ h.ne], neg_one_smul]
    rw [inner_neg_right, inner_neg_right, cosh_neg, sinh_neg] at h2
    rw [← neg_neg ⟪kick (-t) (-e) (u : E), e⟫, h2]
    ring
  · simp [KK_zero, ZK, Z]
  · have h1 : ‖t • e‖ = t := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos h]
    change ⟪kick ‖t • e‖ (‖t • e‖⁻¹ • t • e) (u : E), e⟫ = _ / Z ‖t • e‖ (‖t • e‖⁻¹ • t • e) (u : E)
    rw [h1, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
    exact inner_kick t he

theorem measurable_artanh : Measurable artanh := by unfold artanh; fun_prop

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (cosh x ^ 2)⁻¹ x := by
  have h : tanh = fun x => sinh x / cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  refine ((hasDerivAt_sinh x).fun_div (hasDerivAt_cosh x) (cosh_pos x).ne').congr_deriv ?_
  have := cosh_sq x
  have c := (cosh_pos x).ne'
  field_simp
  linarith

theorem one_sub_tanh_sq (x : ℝ) : 1 - tanh x ^ 2 = (cosh x ^ 2)⁻¹ := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have := cosh_sq x
  have c := (cosh_pos x).ne'
  field_simp
  linarith

section law

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- In dimension at least two the cosine is a.s. different from `±1`. -/
theorem ae_cosine (hD : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) : ∀ᵐ (u : Dir E) ∂unif E,
    ⟪(u : E), e⟫ ∈ Ioo (-1 : ℝ) 1 := by
  let N : Submodule ℝ E := ℝ ∙ e
  have N1 : N ≠ ⊤ := fun h => by
    have h1 : Module.finrank ℝ N = 1 := finrank_span_singleton (by rintro rfl; simp at he)
    rw [h, finrank_top] at h1; omega
  have mN : MeasurableSet {u : Dir E | (u : E) ∈ N} :=
    (Submodule.closed_of_finiteDimensional N).measurableSet.preimage measurable_subtype_coe
  have null : unif E {u : Dir E | (u : E) ∈ N} = 0 := by
    rw [unif, Measure.smul_apply, toSphere_apply' _ mN]
    have : (volume : Measure E) (Ioo (0 : ℝ) 1 • ((Subtype.val : Dir E → E) '' {u : Dir E | (u : E) ∈ N})) = 0 := by
      refine measure_mono_null ?_ (addHaar_submodule (volume : Measure E) N N1)
      rintro _ ⟨r, -, _, ⟨u, hu, rfl⟩, rfl⟩
      exact N.smul_mem r hu
    rw [this]; simp
  refine measure_mono_null (fun u hu => ?_) null
  have h1 := abs_le.mp (abs_cosine_le he u)
  have hu' : ¬(⟪(u : E), e⟫ ∈ Ioo (-1 : ℝ) 1) := hu
  have h2 : ⟪(u : E), e⟫ = 1 ∨ ⟪(u : E), -e⟫ = 1 := by
    rw [inner_neg_right]
    by_contra hc
    push Not at hc
    exact hu' ⟨lt_of_le_of_ne h1.1 fun h => hc.2 (by linarith), lt_of_le_of_ne h1.2 hc.1⟩
  change (u : E) ∈ N
  rcases h2 with h2 | h2
  · rw [(inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_dir u) he).mp h2]; exact Submodule.mem_span_singleton_self e
  · rw [(inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_dir u) (by simpa using he)).mp h2]
    exact N.neg_mem (Submodule.mem_span_singleton_self e)

theorem measurable_cosine (e : E) : Measurable fun u : Dir E => ⟪(u : E), e⟫ := by fun_prop

/-- The law of the rapidity, weighted by `cosh^{D-1}`. -/
noncomputable def rapidity (e : E) : Measure ℝ :=
  ((unif E).withDensity fun u => ENNReal.ofReal (cosh (artanh ⟪(u : E), e⟫) ^ cod E)).map fun u : Dir E => artanh ⟪(u : E), e⟫

theorem lintegral_rapidity (e : E) {G : ℝ → ℝ≥0∞} (hG : Measurable G) : ∫⁻ b, G b ∂rapidity e =
    ∫⁻ u, G (artanh ⟪(u : E), e⟫) * ENNReal.ofReal (cosh (artanh ⟪(u : E), e⟫) ^ cod E) ∂unif E := by
  have m1 : Measurable fun u : Dir E => artanh ⟪(u : E), e⟫ := measurable_artanh.comp (measurable_cosine e)
  have m2 : Measurable fun u : Dir E => ENNReal.ofReal (cosh (artanh ⟪(u : E), e⟫) ^ cod E) :=
    ((measurable_cosh.comp m1).pow_const _).ennreal_ofReal
  have m3 := hG.comp m1
  simp only [Function.comp_def] at m3
  rw [rapidity, lintegral_map hG m1, lintegral_withDensity_eq_lintegral_mul _ m2 m3]
  exact lintegral_congr fun u => mul_comm _ _

/-- A kick along `e` translates the rapidity. -/
theorem rapidity_translate (hD : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) (t : ℝ) {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ b, G (b + t) ∂rapidity e = ∫⁻ b, G b ∂rapidity e := by
  have m1 : Measurable fun u : Dir E => artanh ⟪(u : E), e⟫ := measurable_artanh.comp (measurable_cosine e)
  have h0 := lintegral_rapidity e (hG.comp (measurable_add_const t))
  simp only [Function.comp_def] at h0
  rw [lintegral_rapidity e hG, h0]
  rw [← lintegral_KK (t • e) (f := fun u => G (artanh ⟪(u : E), e⟫) * ENNReal.ofReal (cosh (artanh ⟪(u : E), e⟫) ^ cod E))
    ((hG.comp m1).mul ((measurable_cosh.comp m1).pow_const _).ennreal_ofReal)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_cosine hD he] with u hu
  set b := artanh ⟪(u : E), e⟫ with hb
  have hw : ⟪(u : E), e⟫ = tanh b := (tanh_artanh hu).symm
  have c0 := cosh_pos b
  have c1 := cosh_pos (b + t)
  have hZ : ZK (t • e) u = cosh (b + t) / cosh b := by
    rw [ZK_axis he, hw, Real.tanh_eq_sinh_div_cosh, cosh_add]; field_simp
  have hK : ⟪(KK (t • e) u : E), e⟫ = tanh (b + t) := by
    have z0 := ZK_pos (t • e) u
    rw [inner_KK_axis he, ← ZK_axis he, hZ, hw, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, sinh_add]
    field_simp
  rw [hK, artanh_tanh, hZ, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [exp_neg, exp_nat_mul, exp_log (by positivity), div_pow]
  field_simp

theorem rapidity_finite (hD : 2 ≤ Module.finrank ℝ E) (e : E) : IsFiniteMeasureOnCompacts (rapidity e) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine ⟨fun K hK => ?_⟩
  obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  have h1 := lintegral_rapidity e (G := K.indicator fun _ => 1) (measurable_const.indicator hK.measurableSet)
  rw [lintegral_indicator_const hK.measurableSet, one_mul] at h1
  rw [h1]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal (cosh r ^ cod E)) fun u => ?_) (by simp)
  by_cases h : artanh ⟪(u : E), e⟫ ∈ K
  · rw [indicator_of_mem h, one_mul]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (cosh_pos _).le (cosh_le_cosh.mpr ?_) _)
    exact (hr _ h).trans (le_abs_self r)
  · rw [indicator_of_notMem h, zero_mul]; exact zero_le

theorem rapidity_haar (hD : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) :
    ∃ κ : ℝ≥0, rapidity e = κ • (volume : Measure ℝ) := by
  have := rapidity_finite hD e
  have : IsAddLeftInvariant (rapidity e) := ⟨fun t => by
    refine Measure.ext_of_lintegral _ fun G hG => ?_
    rw [lintegral_map hG (measurable_const_add t)]
    simpa only [add_comm t] using rapidity_translate hD he t hG⟩
  exact ⟨_, isAddLeftInvariant_eq_smul (rapidity e) volume⟩

end law

/-! ### The density -/

/-- The measure `(1 - t²)^{(D-3)/2} dt` on `(-1, 1)`. -/
noncomputable def weight (D : ℕ) : Measure ℝ :=
  (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity fun t => ENNReal.ofReal ((1 - t ^ 2) ^ (((D : ℝ) - 3) / 2))

theorem measurable_density (D : ℕ) : Measurable fun t : ℝ => ENNReal.ofReal ((1 - t ^ 2) ^ (((D : ℝ) - 3) / 2)) := by
  fun_prop

theorem lintegral_weight (D : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ t, f t ∂weight D =
    ∫⁻ t in Ioo (-1 : ℝ) 1, f t * ENNReal.ofReal ((1 - t ^ 2) ^ (((D : ℝ) - 3) / 2)) := by
  rw [weight, lintegral_withDensity_eq_lintegral_mul _ (measurable_density D) hf]
  exact lintegral_congr fun t => mul_comm _ _

/-- The substitution `t = tanh β`. -/
theorem weight_tanh {D : ℕ} (hD : 2 ≤ D) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂weight D = ∫⁻ b, f (tanh b) * ENNReal.ofReal ((cosh b ^ (D - 1))⁻¹) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := tanh) (f' := fun x => (cosh x ^ 2)⁻¹) MeasurableSet.univ
    (fun x _ => (hasDerivAt_tanh x).hasDerivWithinAt) tanh_injective.injOn
    fun t => f t * ENNReal.ofReal ((1 - t ^ 2) ^ (((D : ℝ) - 3) / 2))
  rw [tanh_bijOn.image_eq, setLIntegral_univ] at h
  rw [lintegral_weight D hf, h]
  refine lintegral_congr fun b => ?_
  have c0 := cosh_pos b
  rw [abs_of_nonneg (by positivity), one_sub_tanh_sq, mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hn : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [← Real.exp_log c0, ← exp_nat_mul, ← exp_nat_mul, ← exp_neg, ← exp_neg, ← exp_mul, ← exp_add, hn]
  congr 1; push_cast; ring

/-- The law with the density proportional to `(1 - t²)^{(D-3)/2}` on `(-1, 1)`. -/
noncomputable def cosLaw (D : ℕ) : Measure ℝ := (weight D univ)⁻¹ • weight D

section law

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weight_eq (hD : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) :
    ∃ κ : ℝ≥0, (unif E).map (fun u : Dir E => ⟪(u : E), e⟫) = κ • weight (Module.finrank ℝ E) := by
  obtain ⟨κ, hκ⟩ := rapidity_haar hD he
  refine ⟨κ, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have mG : Measurable fun b => f (tanh b) * ENNReal.ofReal ((cosh b ^ cod E)⁻¹) := by
    have : Measurable tanh := (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_tanh x).continuousAt).measurable
    exact (hf.comp this).mul ((measurable_cosh.pow_const _).inv).ennreal_ofReal
  have h := lintegral_rapidity e mG
  rw [hκ, lintegral_smul_measure] at h
  rw [lintegral_map hf (measurable_cosine e), lintegral_smul_measure, weight_tanh hD hf]
  refine Eq.trans ?_ h.symm
  refine lintegral_congr_ae ?_
  filter_upwards [ae_cosine hD he] with u hu
  have c0 := cosh_pos (artanh ⟪(u : E), e⟫)
  rw [tanh_artanh hu, mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one,
    mul_one]

/-- The weight `(1 - t²)^{(D-3)/2}` has a positive and finite integral for `D ≥ 2`. -/
theorem weight_mass {D : ℕ} (hD : 2 ≤ D) : weight D univ ≠ 0 ∧ weight D univ ≠ ⊤ := by
  let V := EuclideanSpace ℝ (Fin D)
  have fr : Module.finrank ℝ V = D := by simp [V]
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
  obtain ⟨κ, hκ⟩ := weight_eq (E := V) (by omega) he
  have h := congrArg (fun μ => μ univ) hκ
  simp only [Measure.map_apply (measurable_cosine e) MeasurableSet.univ, preimage_univ, measure_univ,
      fr, Measure.smul_apply] at h
  have h : 1 = (κ : ℝ≥0∞) * weight D univ := h
  constructor
  · intro h0; rw [h0, mul_zero] at h; exact one_ne_zero h
  · intro h0
    rw [h0] at h
    rcases eq_or_ne (κ : ℝ≥0∞) 0 with k0 | k0
    · rw [k0, zero_mul] at h; exact one_ne_zero h
    · rw [ENNReal.mul_top k0] at h; exact ENNReal.one_ne_top h

theorem cosLaw_prob {D : ℕ} (hD : 2 ≤ D) : IsProbabilityMeasure (cosLaw D) := ⟨by
  rw [cosLaw, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (weight_mass hD).1 (weight_mass hD).2⟩

/-- **`prop:reduction`(iii), the refreshed cosine.** For `u` uniform on the sphere in dimension `D ≥ 2` and a unit vector
`e`, `u·e` has the density proportional to `(1 - t²)^{(D-3)/2}` on `(-1, 1)`. -/
theorem law_cosine (hD : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) :
    (unif E).map (fun u : Dir E => ⟪(u : E), e⟫) = cosLaw (Module.finrank ℝ E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨κ, hκ⟩ := weight_eq hD he
  have h := congrArg (fun μ => μ univ) hκ
  simp only [Measure.map_apply (measurable_cosine e) MeasurableSet.univ, preimage_univ, measure_univ, Measure.smul_apply] at h
  have h : 1 = (κ : ℝ≥0∞) * weight (Module.finrank ℝ E) univ := h
  have hk : (κ : ℝ≥0∞) = (weight (Module.finrank ℝ E) univ)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left h.symm
  rw [hκ, cosLaw, ← hk]; rfl

/-- The cosine between a fixed `x ≠ 0` and a refreshed direction has the same law for all `x`. -/
theorem law_cosine_of (hD : 2 ≤ Module.finrank ℝ E) {x : E} (hx : x ≠ 0) :
    (unif E).map (fun u : Dir E => ⟪x, (u : E)⟫ / ‖x‖) = cosLaw (Module.finrank ℝ E) := by
  rw [← law_cosine hD (e := ‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])]
  congr 1
  funext u
  rw [real_inner_smul_right, real_inner_comm, div_eq_inv_mul]

/-- **`prop:reduction`(iii), independence.** For a point `x` with any law that has no atom at the origin and an independent
refreshed direction `u`, the point `x` and the cosine `ω = x·u/|x|` are independent, and `ω` has the law of `law_cosine`. In
addition `x·u = √R ω` with `R = |x|²`. -/
theorem law_refresh (hD : 2 ≤ Module.finrank ℝ E) (μ : Measure E) [SFinite μ] (h0 : μ {0} = 0) :
    (μ.prod (unif E)).map (fun z : E × Dir E => (z.1, ⟪z.1, (z.2 : E)⟫ / ‖z.1‖)) = μ.prod (cosLaw (Module.finrank ℝ E)) ∧
      ∀ (x : E) (u : Dir E), ⟪x, (u : E)⟫ = √(‖x‖ ^ 2) * (⟪x, (u : E)⟫ / ‖x‖) := by
  have := cosLaw_prob hD
  refine ⟨Measure.ext_of_lintegral _ fun f hf => ?_, fun x u => ?_⟩
  · have m : Measurable fun z : E × Dir E => (z.1, ⟪z.1, (z.2 : E)⟫ / ‖z.1‖) := by fun_prop
    have m2 := hf.comp m
    simp only [Function.comp_def] at m2
    rw [lintegral_map hf m, lintegral_prod _ m2.aemeasurable, lintegral_prod _ hf.aemeasurable]
    have h1 : ∀ᵐ x ∂μ, x ≠ 0 := by rw [ae_iff]; simpa using h0
    refine lintegral_congr_ae ?_
    filter_upwards [h1] with x hx
    have m3 : Measurable fun y : ℝ => f (x, y) := hf.comp measurable_prodMk_left
    have m4 : Measurable fun u : Dir E => ⟪x, (u : E)⟫ / ‖x‖ := by fun_prop
    rw [← law_cosine_of hD hx, lintegral_map m3 m4]
  · rw [Real.sqrt_sq (norm_nonneg x)]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · field_simp [norm_ne_zero_iff.mpr hx]

end law

end RTS.RadialLaw
