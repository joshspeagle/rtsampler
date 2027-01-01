import RTS.Dynamics.ProductTargets.ProductSamplerRun
import RTS.Dynamics.ProductTargets.ProductFluctuations

/-!
# The law of the start on a product target (paper: `thm:product`)

`ph`: the start from independent coordinates `X_i ~ mu L`, with the second components normalized to a unit vector. The
direction of a standard Gaussian vector is uniform (`dir_law`).
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set
open scoped ENNReal

namespace RTS.ProductStart

open Sampler PairLaw MartsLimit SamplerRun

section dir

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Classical in
/-- The direction of a vector, with a fixed value `e` at zero. -/
noncomputable def dir (e : Dir E) (x : E) : Dir E :=
  ⟨if x = 0 then (e : E) else ‖x‖⁻¹ • x, by
    split_ifs with h
    · exact e.2
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem dir_of (e : Dir E) {x : E} (h : x ≠ 0) : (dir e x : E) = ‖x‖⁻¹ • x := by simp [dir, h]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem dir_meas (e : Dir E) : Measurable (dir e) :=
  Measurable.subtype_mk (Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop))

/-- The direction of a standard Gaussian vector is uniform. -/
theorem dir_law [Nontrivial E] (e : Dir E) : (stdGaussian E).map (dir e) = unif E := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have md := dir_meas e
  let γ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ E / 2 : ℝ)) * exp (-(1 / 2) * r ^ 2))
  have mγ : Measurable γ := by fun_prop
  have key : ∀ f : Dir E → ℝ≥0∞, Measurable f → ∫⁻ x, f (dir e x) ∂stdGaussian E =
      (∫⁻ u, f u ∂(volume : Measure E).toSphere) * ∫⁻ r, γ r.1 ∂volumeIoiPow (Module.finrank ℝ E - 1) := fun f hf => by
    have mL : Measurable fun x : E => ENNReal.ofReal (exp (-GaussianStart.L0 x)) := by
      have := GaussianStart.measurable_L0 (E := E); fun_prop
    have hfd : Measurable fun x => f (dir e x) := hf.comp md
    rw [← GaussianStart.withDensity_L0, lintegral_withDensity_eq_lintegral_mul _ mL hfd]
    have a : ∫⁻ x : E, ((fun x : E => ENNReal.ofReal (exp (-GaussianStart.L0 x))) * (fun x : E => f (dir e x)) : E → ℝ≥0∞) x =
        ∫⁻ x in ({0}ᶜ : Set E), γ ‖x‖ * f (dir e x) := by
      rw [restrict_compl_singleton]
      exact lintegral_congr fun x => by simp only [Pi.mul_apply, GaussianStart.exp_L0, γ]
    have mg : Measurable fun x : E => γ ‖x‖ * f (dir e x) := (mγ.comp measurable_norm).mul (hf.comp md)
    refine a.trans ?_
    rw [← lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl]
    have H := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    have mh : Measurable fun p : Dir E × Ioi (0 : ℝ) => f p.1 * γ p.2.1 := by fun_prop
    have b := H.lintegral_comp mh
    rw [lintegral_prod_mul (f := f) (g := fun r : Ioi (0 : ℝ) => γ r.1) hf.aemeasurable (by fun_prop)] at b
    rw [← b]
    refine lintegral_congr fun x => ?_
    have x0 : (x : E) ≠ 0 := x.2
    have h1 : ((homeomorphUnitSphereProd E x).1 : Dir E) = dir e x := by
      ext; rw [dir_of e x0, homeomorphUnitSphereProd_apply_fst_coe]
    have h2 : (homeomorphUnitSphereProd E x).2.1 = ‖(x : E)‖ := by simp
    rw [h1, h2, mul_comm]
  have one := key (fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one, one_mul] at one
  obtain ⟨c, hc⟩ : ∃ c, c = ∫⁻ r, γ r.1 ∂volumeIoiPow (Module.finrank ℝ E - 1) := ⟨_, rfl⟩
  rw [← hc] at one
  have ec : ((volume : Measure E).toSphere univ)⁻¹ = c := (ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact one.symm)).symm
  rw [lintegral_map hf md, key f hf, ← hc, unif, lintegral_smul_measure, ec, smul_eq_mul, mul_comm]

end dir

/-- A product of densities. -/
theorem pi_dens {ι : Type*} [Fintype ι] {f : ℝ → ℝ} (mf : Measurable f) (f0 : ∀ x, 0 ≤ f x) (If : Integrable f) :
    Measure.pi (fun _ : ι => (volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (f x)) =
      (volume : Measure (ι → ℝ)).withDensity fun x => ENNReal.ofReal (∏ i, f (x i)) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal If.2
  refine Measure.pi_eq fun s hs => ?_
  have ind : ∀ i, Integrable ((s i).indicator f) := fun i => If.indicator (hs i)
  have ind0 : ∀ i x, 0 ≤ (s i).indicator f x := fun i x => indicator_nonneg (fun x _ => f0 x) x
  have one : ∀ i, (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x)) (s i) =
      ENNReal.ofReal (∫ x, (s i).indicator f x) := fun i => by
    rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
      ofReal_integral_eq_lintegral_ofReal (ind i) (.of_forall (ind0 i))]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ s i <;> simp [h]
  simp only [one]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (ind0 i), ← integral_fintype_prod_eq_prod,
    withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs),
    ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod ind) (.of_forall fun x => Finset.prod_nonneg fun i _ => ind0 i _)]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ univ.pi s
  · rw [indicator_of_mem h]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i (mem_univ i)) f).symm
  · rw [indicator_of_notMem h]
    simp only [mem_pi, mem_univ, true_implies, not_forall] at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi f), ENNReal.ofReal_zero]

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ} {n : ℕ}

/-- The normalizing constant per coordinate. -/
noncomputable def lz1 (L : ℝ → ℝ) : ℝ := log (∫ x, exp (-L x))

/-- A fixed direction. -/
noncomputable def e0 (n : ℕ) : Dir (Sp n) := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The start `(x, G/|G|)` from pairs `(x_i, G_i)`. -/
noncomputable def ph (X : Fin (n + 1) → LeapMap.Z) : Phase (Sp n) :=
  (WithLp.toLp 2 fun i => (X i).1, dir (e0 n) (WithLp.toLp 2 fun i => (X i).2))

theorem ph_meas : Measurable (ph (n := n)) := by
  have := dir_meas (e0 n)
  have a : Measurable fun X : Fin (n + 1) → LeapMap.Z => (WithLp.toLp 2 fun i => (X i).1 : Sp n) := by fun_prop
  have b : Measurable fun X : Fin (n + 1) → LeapMap.Z => (WithLp.toLp 2 fun i => (X i).2 : Sp n) := by fun_prop
  exact a.prodMk (this.comp b)

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr] {Y : ℕ → Ω → LeapMap.Z}

theorem X_law (hY : ∀ i, HasLaw (Y i) (mu L) Pr) (hi : iIndepFun Y Pr) (n : ℕ) :
    HasLaw (fun ω => Fluctuation.X Y n ω) (Measure.pi fun _ : Fin (n + 1) => mu L) Pr := by
  have a : ∀ i : Fin (n + 1), AEMeasurable (fun ω => Y i ω) Pr := fun i => (hY i).aemeasurable
  refine ⟨aemeasurable_pi_iff.mpr a, ?_⟩
  have h := (iIndepFun_iff_map_fun_eq_pi_map (f := fun i : Fin (n + 1) => Y i) a).mp (hi.precomp Fin.val_injective)
  refine h.trans ?_
  congr 1; funext i; exact (hY i).map_eq

end

end RTS.ProductStart
