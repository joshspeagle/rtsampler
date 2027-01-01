import RTS.Bias.ReferenceSamplers.ExponentialNoiseOneDirection

/-!
# The ray tracer with refreshes has no stationary law when the noise grows exponentially in one direction (`prop:f-unbounded`)

With a refresh the midpoints move by the average of the directions before and after it. `Refresh` lists the properties of the
refresh that the proof uses, `partial_refresh` proves them for the partial refresh of every strength, and `loglinear_refresh` is
the theorem. The criterion `TextDirHalf.no_law` also gives the theorem without refreshes.
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.TextDirRefresh

open Sampler ProductStart TextDirEscape TextDirHalf
open NoisyStep (nrm nrm_coe)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Refreshes of the direction -/

/-- **A refresh of the direction** `u` with a standard normal vector `ξ`. It is symmetric under `(u, ξ) ↦ (-u, -ξ)`, it does not
leave the half space of `u` and `ξ`, and it is Lipschitz in `u` in the mean over `ξ`, with the constant `Λ`. -/
structure Refresh [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (r : Dir E → E → Dir E) (Λ : ℝ) : Prop where
  meas : Measurable fun p : Dir E × E => r p.1 p.2
  odd : ∀ u ξ, r (-u) (-ξ) = -r u ξ
  side : ∀ (b : E) (u : Dir E) ξ, 0 ≤ ⟪(u : E), b⟫ → 0 ≤ ⟪ξ, b⟫ → 0 ≤ ⟪(r u ξ : E), b⟫
  lip : ∀ u u', ∫ ξ, ‖(r u ξ : E) - r u' ξ‖ ∂stdGaussian E ≤ Λ * ‖(u : E) - u'‖

theorem nrm_neg (u : Dir E) (a : E) : nrm (-u) (-a) = -nrm u a := by
  refine Subtype.ext ?_
  change (nrm (-u) (-a) : E) = -(nrm u a : E)
  by_cases a0 : a = 0
  · simp [nrm, a0]
  · rw [nrm_coe a0, nrm_coe (neg_ne_zero.mpr a0), norm_neg, smul_neg]

theorem nrm_side {b a : E} {u : Dir E} (hu : 0 ≤ ⟪(u : E), b⟫) (ha : 0 ≤ ⟪a, b⟫) : 0 ≤ ⟪(nrm u a : E), b⟫ := by
  by_cases a0 : a = 0
  · simpa [nrm, a0] using hu
  · rw [nrm_coe a0, inner_smul_left, RCLike.conj_to_real]; positivity

/-- Normalization is Lipschitz away from zero. -/
theorem nrm_sub {u u' : Dir E} {a a' : E} (ha : (u : E) - u' = a - a') (h' : a' ≠ 0) :
    ‖(nrm u a : E) - nrm u' a'‖ ≤ 2 * ‖(u : E) - u'‖ * ‖a'‖⁻¹ := by
  rw [← div_eq_mul_inv]
  by_cases a0 : a = 0
  · have n0 := norm_pos_iff.mpr h'
    rw [le_div_iff₀ n0, ha, a0, zero_sub, norm_neg]
    have := norm_sub_le (nrm u 0 : E) (nrm u' a' : E)
    rw [norm_dir, norm_dir] at this
    nlinarith
  · rw [nrm_coe a0, nrm_coe h', ha]; exact TextDirFar.unit_sub a0 h'

section refresh

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The mean of `1/|ξ + a|` is bounded over all `a`** for a standard normal vector `ξ` in two or more dimensions. -/
theorem inv_mean (hD : 2 ≤ Module.finrank ℝ E) : ∃ M : ℝ, 0 ≤ M ∧ ∀ a : E, Integrable (fun ξ => ‖ξ + a‖⁻¹) (stdGaussian E) ∧
    ∫ ξ, ‖ξ + a‖⁻¹ ∂stdGaussian E ≤ M := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let f : ℝ → ℝ := (Ioc 0 1).indicator fun r => r⁻¹
  have f0 : ∀ r, 0 ≤ f r := fun r => indicator_nonneg (fun r (hr : r ∈ Ioc 0 1) => inv_nonneg.mpr hr.1.le) r
  have hf : Integrable (fun x : E => f ‖x‖) volume := by
    rw [integrable_fun_norm_addHaar]
    have e : ∀ r : ℝ, r ^ (Module.finrank ℝ E - 1) • f r = (Ioc 0 1).indicator (fun r => r ^ (Module.finrank ℝ E - 2)) r :=
        fun r => by
      by_cases hr : r ∈ Ioc (0 : ℝ) 1
      · simp only [f, indicator_of_mem hr, smul_eq_mul]
        rw [show Module.finrank ℝ E - 1 = Module.finrank ℝ E - 2 + 1 by omega, pow_succ, mul_assoc,
          mul_inv_cancel₀ hr.1.ne', mul_one]
      · simp only [f, indicator_of_notMem hr, smul_zero]
    simp only [e]
    refine Integrable.integrableOn ((integrable_indicator_iff measurableSet_Ioc).mpr ?_)
    exact ((continuous_pow _).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  obtain ⟨B, hB⟩ : ∃ B, B = exp (-(Module.finrank ℝ E / 2 * log (2 * π))) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := hB ▸ (exp_pos _).le
  have le : stdGaussian E ≤ ENNReal.ofReal B • volume := by
    rw [← GaussianStart.withDensity_L0, ← withDensity_const]
    refine withDensity_mono (.of_forall fun x => ENNReal.ofReal_le_ofReal ?_)
    rw [hB, GaussianStart.L0]; exact exp_le_exp.mpr (by linarith [sq_nonneg ‖x‖])
  have le1 : ∀ x : E, ‖x‖⁻¹ ≤ 1 + f ‖x‖ := fun x => by
    by_cases hx : ‖x‖ ∈ Ioc (0 : ℝ) 1
    · simp only [f, indicator_of_mem hx]; linarith
    · simp only [f, indicator_of_notMem hx, add_zero]
      rcases (norm_nonneg x).eq_or_lt with h | h
      · rw [← h, inv_zero]; exact zero_le_one
      · exact inv_le_one_of_one_le₀ (not_lt.mp fun h1 => hx ⟨h, h1.le⟩)
  have I0 := integral_nonneg (μ := (volume : Measure E)) fun x => f0 ‖x‖
  refine ⟨1 + B * ∫ x : E, f ‖x‖, by positivity, fun a => ?_⟩
  have i1 : Integrable (fun ξ : E => f ‖ξ + a‖) (ENNReal.ofReal B • volume) :=
    (hf.comp_add_right a).smul_measure ENNReal.ofReal_ne_top
  have i2 : Integrable (fun ξ : E => 1 + f ‖ξ + a‖) (stdGaussian E) := (integrable_const 1).add (i1.mono_measure le)
  have i3 : Integrable (fun ξ : E => ‖ξ + a‖⁻¹) (stdGaussian E) := i2.mono' (by fun_prop) (.of_forall fun ξ => by
    rw [norm_of_nonneg (by positivity)]; exact le1 _)
  refine ⟨i3, (integral_mono i3 i2 fun ξ => le1 _).trans ?_⟩
  rw [integral_add (integrable_const 1) (i1.mono_measure le), integral_const, probReal_univ, one_smul]
  have := integral_mono_measure le (.of_forall fun ξ => f0 ‖ξ + a‖) i1
  rw [integral_smul_measure, ENNReal.toReal_ofReal B0, smul_eq_mul,
    integral_add_right_eq_self (μ := (volume : Measure E)) (fun x : E => f ‖x‖) a] at this
  linarith

theorem ae_ne [Nontrivial E] (a : E) : ∀ᵐ ξ ∂stdGaussian E, ξ ≠ a := by
  rw [← GaussianStart.withDensity_L0]
  exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne (volume : Measure E) a)

/-- **The partial refresh** `u ↦ (u + ν ξ)/|u + ν ξ|` of every strength `ν ≥ 0` is a refresh. The strength `ν = 0` is no
refresh. -/
theorem partial_refresh (hD : 2 ≤ Module.finrank ℝ E) {ν : ℝ} (ν0 : 0 ≤ ν) :
    ∃ Λ, Refresh (fun (u : Dir E) ξ => nrm u ((u : E) + ν • ξ)) Λ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have me : Measurable fun p : Dir E × E => nrm p.1 ((p.1 : E) + ν • p.2) :=
    StepMoments.measurable_nrm.comp (measurable_fst.prodMk (by fun_prop))
  have od : ∀ (u : Dir E) ξ, nrm (-u) (((-u : Dir E) : E) + ν • -ξ) = -nrm u ((u : E) + ν • ξ) := fun u ξ => by
    rw [← nrm_neg]; congr 1
    change -(u : E) + _ = _
    rw [smul_neg, neg_add]
  have si : ∀ (b : E) (u : Dir E) ξ, 0 ≤ ⟪(u : E), b⟫ → 0 ≤ ⟪ξ, b⟫ → 0 ≤ ⟪(nrm u ((u : E) + ν • ξ) : E), b⟫ :=
      fun b u ξ h1 h2 => by
    refine nrm_side h1 ?_
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]; positivity
  rcases ν0.eq_or_lt with rfl | ν1
  · refine ⟨1, me, od, si, fun u u' => le_of_eq ?_⟩
    have e : ∀ u : Dir E, (nrm u (u : E) : E) = u := fun u => by
      rw [nrm_coe (norm_ne_zero_iff.mp (by rw [norm_dir]; exact one_ne_zero)), norm_dir, inv_one, one_smul]
    simp only [zero_smul, add_zero, e, integral_const, probReal_univ, one_smul, one_mul]
  obtain ⟨M, M0, hM⟩ := inv_mean hD
  refine ⟨2 * (M / ν), me, od, si, fun u u' => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : E, a = ν⁻¹ • (u' : E) := ⟨_, rfl⟩
  have e : ∀ ξ : E, (u' : E) + ν • ξ = ν • (ξ + a) := fun ξ => by
    rw [ha, smul_add, smul_smul, mul_inv_cancel₀ ν1.ne', one_smul, add_comm]
  have pt : ∀ᵐ ξ ∂stdGaussian E, ‖(nrm u ((u : E) + ν • ξ) : E) - nrm u' ((u' : E) + ν • ξ)‖ ≤
      2 * ‖(u : E) - u'‖ * ν⁻¹ * ‖ξ + a‖⁻¹ := by
    filter_upwards [ae_ne (-a)] with ξ hξ
    have n0 : ξ + a ≠ 0 := fun h => hξ (eq_neg_of_add_eq_zero_left h)
    refine (nrm_sub (by abel) (by rw [e]; exact smul_ne_zero ν1.ne' n0)).trans (le_of_eq ?_)
    rw [e, norm_smul, norm_of_nonneg ν0, mul_inv, mul_assoc _ ν⁻¹]
  refine (integral_mono_of_nonneg (.of_forall fun ξ => norm_nonneg _) ((hM a).1.const_mul _) pt).trans ?_
  rw [integral_const_mul]
  calc _ ≤ 2 * ‖(u : E) - u'‖ * ν⁻¹ * M := by gcongr; exact (hM a).2
    _ = _ := by ring

/-! ### The average of the directions before and after the refresh -/

variable {r : Dir E → E → Dir E} {Λ : ℝ}

/-- The average of the directions before and after a refresh. -/
noncomputable def avg (r : Dir E → E → Dir E) (u : Dir E) (ξ : E) : E := (1 / 2 : ℝ) • ((u : E) + r u ξ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem avg_le (u : Dir E) (ξ : E) : ‖avg r u ξ‖ ≤ 1 := by
  have := norm_add_le (u : E) (r u ξ : E)
  rw [norm_dir, norm_dir] at this
  rw [avg, norm_smul, norm_of_nonneg (by norm_num)]; linarith

theorem Refresh.avg_meas (H : Refresh r Λ) : Measurable fun p : Dir E × E => avg r p.1 p.2 := by
  have := measurable_subtypeVal.comp H.meas
  unfold avg
  exact ((measurable_subtypeVal.comp measurable_fst).add this).const_smul _

theorem half_space (b : E) : 1 / 2 ≤ (stdGaussian E).real {ξ | 0 ≤ ⟪ξ, b⟫} := by
  have m : MeasurableSet {ξ : E | 0 ≤ ⟪ξ, b⟫} := measurableSet_le measurable_const (by fun_prop)
  have h1 : (stdGaussian E).real {ξ | ⟪ξ, b⟫ ≤ 0} = (stdGaussian E).real {ξ | 0 ≤ ⟪ξ, b⟫} := by
    conv_rhs => rw [← ChiMoments.neg_law, map_measureReal_apply measurable_neg m]
    congr 1; ext ξ; simp
  have h2 := measureReal_union_le (μ := stdGaussian E) {ξ | 0 ≤ ⟪ξ, b⟫} {ξ | ⟪ξ, b⟫ ≤ 0}
  have h3 : {ξ : E | 0 ≤ ⟪ξ, b⟫} ∪ {ξ | ⟪ξ, b⟫ ≤ 0} = univ := eq_univ_of_forall fun ξ => le_total 0 ⟪ξ, b⟫
  rw [h3, probReal_univ, h1] at h2
  linarith

/-- If the direction before the refresh is that of a normal vector, the average is centred. -/
theorem Refresh.avg_mean [Nontrivial E] (H : Refresh r Λ) (e₀ : Dir E) (c : E) :
    ∫ ω, ⟪c, avg r (dir e₀ ω.1) ω.2⟫ ∂(stdGaussian E).prod (stdGaussian E) = 0 := by
  have h1 : ∫ ω, ⟪c, avg r (dir e₀ ω.1) ω.2⟫ ∂(stdGaussian E).prod (stdGaussian E) =
      ∫ p, ⟪c, avg r p.1 p.2⟫ ∂(unif E).prod (stdGaussian E) := by
    have k := Measure.map_prod_map (stdGaussian E) (stdGaussian E) (dir_meas e₀) measurable_id
    rw [dir_law, Measure.map_id] at k
    rw [k, integral_map ((dir_meas e₀).prodMap measurable_id).aemeasurable
      (H.avg_meas.const_inner (c := c)).aestronglyMeasurable]
    rfl
  have mp : MeasurePreserving (Prod.map (fun u : Dir E => -u) fun ξ : E => -ξ) ((unif E).prod (stdGaussian E))
      ((unif E).prod (stdGaussian E)) := unif_neg.prod ⟨measurable_neg, ChiMoments.neg_law⟩
  have h2 : ∫ p, ⟪c, avg r p.1 p.2⟫ ∂(unif E).prod (stdGaussian E) =
      -∫ p, ⟪c, avg r p.1 p.2⟫ ∂(unif E).prod (stdGaussian E) := by
    conv_lhs => rw [← mp.map_eq]
    rw [integral_map mp.measurable.aemeasurable (H.avg_meas.const_inner (c := c)).aestronglyMeasurable, ← integral_neg]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have : avg r (-p.1) (-p.2) = -avg r p.1 p.2 := by
      rw [avg, avg, H.odd, ← smul_neg, neg_add]; rfl
    simp only [Prod.map, this, inner_neg_right]
  rw [h1]; linarith

/-- The second moment of the positive part of a component of the average is at least `1/(16 D)`. -/
theorem Refresh.avg_second [Nontrivial E] (H : Refresh r Λ) (e₀ : Dir E) {b : E} (hb : ‖b‖ = 1) :
    1 / (16 * Module.finrank ℝ E) ≤ ∫ ω, max ⟪avg r (dir e₀ ω.1) ω.2, b⟫ 0 ^ 2 ∂(stdGaussian E).prod (stdGaussian E) := by
  have m : MeasurableSet {ξ : E | 0 ≤ ⟪ξ, b⟫} := measurableSet_le measurable_const (by fun_prop)
  have md := dir_meas (E := E) e₀
  have mθ : Measurable fun ω : E × E => avg r (dir e₀ ω.1) ω.2 :=
    H.avg_meas.comp ((md.comp measurable_fst).prodMk measurable_snd)
  let F : E → ℝ := fun ζ => 1 / 4 * max ⟪(dir e₀ ζ : E), b⟫ 0 ^ 2
  let I : E → ℝ := {ξ : E | 0 ≤ ⟪ξ, b⟫}.indicator 1
  have iG : Integrable (fun ω : E × E => max ⟪avg r (dir e₀ ω.1) ω.2, b⟫ 0 ^ 2) ((stdGaussian E).prod (stdGaussian E)) :=
    Integrable.of_bound ((mθ.inner_const (c := b)).max measurable_const |>.pow_const 2).aestronglyMeasurable 1
      (.of_forall fun ω => by
      have h1 := abs_real_inner_le_norm (avg r (dir e₀ ω.1) ω.2) b
      rw [hb, mul_one] at h1
      rw [norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (le_max_right _ _) (max_le ((le_abs_self _).trans (h1.trans (avg_le _ _))) zero_le_one))
  have pt : ∀ ω : E × E, F ω.1 * I ω.2 ≤ max ⟪avg r (dir e₀ ω.1) ω.2, b⟫ 0 ^ 2 := fun ω => by
    by_cases h2 : 0 ≤ ⟪ω.2, b⟫
    · simp only [F, I, indicator_of_mem (show ω.2 ∈ {ξ : E | 0 ≤ ⟪ξ, b⟫} from h2), Pi.one_apply, mul_one]
      rcases le_total 0 ⟪(dir e₀ ω.1 : E), b⟫ with h1 | h1
      · have s := H.side b _ _ h1 h2
        have e : ⟪avg r (dir e₀ ω.1) ω.2, b⟫ = 1 / 2 * (⟪(dir e₀ ω.1 : E), b⟫ + ⟪(r (dir e₀ ω.1) ω.2 : E), b⟫) := by
          rw [avg, real_inner_smul_left, inner_add_left]
        rw [e, max_eq_left h1, max_eq_left (by positivity)]
        nlinarith
      · rw [max_eq_right h1]; simp
    · simp only [I, indicator_of_notMem (show ω.2 ∉ {ξ : E | 0 ≤ ⟪ξ, b⟫} from h2), mul_zero]
      exact sq_nonneg _
  have low := integral_mono_of_nonneg (.of_forall fun ω => mul_nonneg (by positivity)
    (indicator_nonneg (fun _ _ => zero_le_one) _)) iG (.of_forall pt)
  rw [integral_prod_mul F I, integral_const_mul, half_second e₀ hb, integral_indicator_one m] at low
  refine le_trans ?_ low
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  calc 1 / (16 * (Module.finrank ℝ E : ℝ)) = 1 / 4 * (1 / (2 * Module.finrank ℝ E)) * (1 / 2) := by field_simp; norm_num
    _ ≤ _ := by gcongr; exact half_space b

/-- The refresh enlarges the mean distance of two directions by the factor `(1 + Λ)/2` at most. -/
theorem Refresh.avg_lip (H : Refresh r Λ) {v v' : E → Dir E} (mv : Measurable v) (mv' : Measurable v') :
    ∫ ω, ‖avg r (v ω.1) ω.2 - avg r (v' ω.1) ω.2‖ ∂(stdGaussian E).prod (stdGaussian E) ≤
      (1 + Λ) / 2 * ∫ ζ, ‖(v ζ : E) - v' ζ‖ ∂stdGaussian E := by
  have m1 : ∀ {v : E → Dir E}, Measurable v → Measurable fun ω : E × E => (r (v ω.1) ω.2 : E) := fun mv =>
    measurable_subtypeVal.comp (H.meas.comp ((mv.comp measurable_fst).prodMk measurable_snd))
  have bd : ∀ u u' : Dir E, ‖(u : E) - u'‖ ≤ 2 := fun u u' => by
    have := norm_sub_le (u : E) (u' : E); rw [norm_dir, norm_dir] at this; linarith
  have i1 : Integrable (fun ω : E × E => ‖(v ω.1 : E) - v' ω.1‖) ((stdGaussian E).prod (stdGaussian E)) :=
    Integrable.of_bound (by fun_prop) 2 (.of_forall fun ω => by rw [norm_norm]; exact bd _ _)
  have i2 : Integrable (fun ω : E × E => ‖(r (v ω.1) ω.2 : E) - r (v' ω.1) ω.2‖) ((stdGaussian E).prod (stdGaussian E)) :=
    Integrable.of_bound ((m1 mv).sub (m1 mv')).norm.aestronglyMeasurable 2 (.of_forall fun ω => by rw [norm_norm]; exact bd _ _)
  have i3 : Integrable (fun ζ => ‖(v ζ : E) - v' ζ‖) (stdGaussian E) :=
    Integrable.of_bound (by fun_prop) 2 (.of_forall fun ω => by rw [norm_norm]; exact bd _ _)
  have pt : ∀ ω : E × E, ‖avg r (v ω.1) ω.2 - avg r (v' ω.1) ω.2‖ ≤
      1 / 2 * (‖(v ω.1 : E) - v' ω.1‖ + ‖(r (v ω.1) ω.2 : E) - r (v' ω.1) ω.2‖) := fun ω => by
    rw [avg, avg, ← smul_sub, norm_smul, norm_of_nonneg (by norm_num), add_sub_add_comm]
    gcongr; exact norm_add_le _ _
  refine (integral_mono_of_nonneg (.of_forall fun ω => norm_nonneg _) ((i1.add i2).const_mul _) (.of_forall pt)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add i1 i2, integral_prod _ i1, integral_prod _ i2]
  simp only [integral_const, probReal_univ, one_smul]
  have := integral_mono i2.integral_prod_left (i3.const_mul Λ) fun ζ => H.lip (v ζ) (v' ζ)
  rw [integral_const_mul] at this
  linarith

end refresh

/-! ### The ray tracer with refreshes -/

section step

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K S β h c : ℝ} {g : E → E} {σ : E → ℝ} {b : E}
  {r : Dir E → E → Dir E} {Λ : ℝ}

/-- One DKD step followed by the refresh `r` of the direction. The random vectors are the noise `ω.1` of the score and the
vector `ω.2` of the refresh. -/
noncomputable def nextRefresh (r : Dir E → E → Dir E) (h c : ℝ) (g : E → E) (σ : E → ℝ) (z : Phase E) (ω : E × E) : Phase E :=
  ((next h c g σ z ω.1).1, r (next h c g σ z ω.1).2 ω.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mid_nextRefresh (z : Phase E) (ω : E × E) :
    mid h (nextRefresh r h c g σ z ω) = mid h z + h • avg r (turn h c g σ z ω.1) ω.2 := by
  simp only [mid, nextRefresh, next, avg]
  module

theorem measurable_nextRefresh (H : Refresh r Λ) (mg : Measurable g) (mσ : Measurable σ) :
    Measurable fun p : Phase E × (E × E) => nextRefresh r h c g σ p.1 p.2 := by
  have m : Measurable fun p : Phase E × (E × E) => next h c g σ p.1 p.2.1 :=
    (measurable_next mg mσ).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact (measurable_fst.comp m).prodMk (H.meas.comp ((measurable_snd.comp m).prodMk (measurable_snd.comp measurable_snd)))

/-- **No stationary law with a refresh after every step when the noise level grows exponentially in one direction.** The
refresh is any map with the properties `Refresh`, the score grows at most linearly, the step `h > 0` is arbitrary and the
dimension is at least two. -/
theorem loglinear_refresh (hD : 2 ≤ Module.finrank ℝ E) (H : Refresh r Λ) (h0 : 0 < h) (c0 : 0 < c) (K0 : 0 ≤ K)
    (mg : Measurable g) (hg : ∀ y, ‖g y‖ ≤ K * (1 + ‖y‖)) (mσ : Measurable σ) (S0 : 0 < S) (β0 : 0 < β) (hb : ‖b‖ = 1)
    (hσ : ∀ y, S * exp (β * ⟪y, b⟫) ≤ σ y) (μ : Measure (Phase E)) [IsProbabilityMeasure μ] :
    (μ.prod ((stdGaussian E).prod (stdGaussian E))).map (fun p => nextRefresh r h c g σ p.1 p.2) ≠ μ := by
  have hE : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e₀⟩ := SphereMoments.dir_nonempty (E := E)
  have mt := fun z : Phase E => (measurable_turn (h := h) (c := c) mg mσ).comp (measurable_prodMk_left (x := z))
  have ma : ∀ {v : E → Dir E}, Measurable v → Measurable fun ω : E × E => avg r (v ω.1) ω.2 := fun mv =>
    H.avg_meas.comp ((mv.comp measurable_fst).prodMk measurable_snd)
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  refine no_law (measurable_nextRefresh H mg mσ) (measurable_mid h) (fun z => ma (mt z)) h0 mid_nextRefresh
    (fun z ω => avg_le _ _) (ma (dir_meas e₀)) (fun ω => avg_le _ _) (H.avg_mean e₀) hb
    (by positivity : (0 : ℝ) < 1 / (16 * Module.finrank ℝ E)) (H.avg_second e₀ hb) (C := 2 / β) (by positivity)
    (fun τ τ0 => ?_) (fun z => ?_) μ
  · obtain ⟨L, L1, hL⟩ : ∃ L, 0 < L ∧ (1 + Λ) / 2 ≤ L := ⟨max 1 ((1 + Λ) / 2), by positivity, le_max_right _ _⟩
    obtain ⟨R, hR⟩ := turn_near hD h0 c0 K0 hg S0 β0 hσ e₀ (div_pos τ0 L1)
    refine ⟨R, fun z hz => ?_⟩
    have l := H.avg_lip (mt z) (dir_meas e₀)
    have i0 : 0 ≤ ∫ ζ, ‖(turn h c g σ z ζ : E) - dir e₀ ζ‖ ∂stdGaussian E := integral_nonneg fun ζ => norm_nonneg _
    have s := hR z hz
    rw [le_div_iff₀ L1] at s
    calc _ ≤ ‖mid h z‖ * (L * ∫ ζ, ‖(turn h c g σ z ζ : E) - dir e₀ ζ‖ ∂stdGaussian E) := by
          gcongr; exact l.trans (mul_le_mul_of_nonneg_right hL i0)
      _ = ‖mid h z‖ * (∫ ζ, ‖(turn h c g σ z ζ : E) - dir e₀ ζ‖ ∂stdGaussian E) * L := by ring
      _ ≤ τ := s
  · have p1 := TextDirFar.reach hD (by positivity : 0 < c * h) (noise_ne_zero S0 hσ (mid h z)) (g (mid h z)) z.2 hb
    have p2 : 0 < stdGaussian E {ξ : E | 0 ≤ ⟪ξ, b⟫} :=
      (ENNReal.toReal_pos_iff.mp (lt_of_lt_of_le (by norm_num) (half_space b))).1
    have p := ENNReal.mul_pos p1.ne' p2.ne'
    rw [← Measure.prod_prod] at p
    refine p.trans_le (measure_mono fun ω hω => ?_)
    have h1 : 1 / 2 < ⟪(turn h c g σ z ω.1 : E), b⟫ := hω.1
    have h2 := H.side b (turn h c g σ z ω.1) ω.2 (by linarith) hω.2
    change 1 / 4 < ⟪avg r (turn h c g σ z ω.1) ω.2, b⟫
    rw [avg, real_inner_smul_left, inner_add_left]; linarith

end step

end RTS.TextDirRefresh
