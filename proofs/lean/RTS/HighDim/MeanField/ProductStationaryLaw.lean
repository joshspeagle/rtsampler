import RTS.HighDim.MeanField.FreeCoordinateMotion
import RTS.Dynamics.ProductTargets.ProductStartLaw
import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Concentration.Coordinates.AnisotropicNoiseMoments

/-!
# The stationary law of the ray tracer on a product target (paper: `res:mean-field`)

`rh L n` is the law `e^{-L} ⊗ Unif(S)` on the product target in dimension `n + 1`, with the coordinates
`co z i = (x_i, √(n+1) u_i)`. `coord_exp`: exponential moments of the energy of one coordinate are at most those under
`π₁ ⊗ N(0,1)`, by Jensen's inequality for the radius of a Gaussian vector. `orth`: averages of `g` and `f` have the
covariance of one coordinate over the dimension if `g(·, v)` has mean zero under `π₁` for every `v`.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace RTS.MeanStart

open Sampler PairLaw SamplerRun MartsLimit ProductStart SphereMoments KickStep Coarse MeanFree

variable {L l l1 : ℝ → ℝ} {n : ℕ}

/-- The law of one position. -/
noncomputable abbrev pr (L : ℝ → ℝ) : Measure ℝ := (volume : Measure ℝ).tilted fun x => -L x

/-- The stationary law in dimension `n + 1`. -/
noncomputable abbrev rh (L : ℝ → ℝ) (n : ℕ) : Measure (Phase (Sp n)) := rho (LD L (lz1 L))

section one

variable (P : Po L l l1)
include P

theorem int_L : Integrable fun x => exp (-L x) := by
  have cL := P.cL
  obtain ⟨b, hb⟩ := P.low
  obtain ⟨θ, ⟨h0, h1⟩, h⟩ := P.int
  refine (h.const_mul (exp (-((1 - θ) * b)))).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
  exact exp_le_exp.mpr (by nlinarith [hb x])

theorem prob_pr : IsProbabilityMeasure (pr L) := isProbabilityMeasure_tilted (int_L P)

theorem prob_mu : IsProbabilityMeasure (mu L) := by
  have := prob_pr P
  unfold mu; infer_instance

/-- Some exponential moment of the energy is finite. -/
theorem exp_int : ∃ ε ∈ Ioo (0 : ℝ) 1, Integrable (fun x => exp (ε * L x)) (pr L) ∧
    Integrable (fun z => exp (ε * En L z)) (mu L) := by
  have := prob_pr P
  have cL := P.cL
  obtain ⟨b, hb⟩ := P.low
  obtain ⟨θ, ⟨h0, h1⟩, h⟩ := P.int
  obtain ⟨ε, he⟩ : ∃ ε, ε = min (1 - θ) (1 / 2) := ⟨_, rfl⟩
  have e0 : 0 < ε := by rw [he]; exact lt_min (by linarith) (by norm_num)
  have e1 : ε ≤ 1 - θ := by rw [he]; exact min_le_left _ _
  have e2 : ε ≤ 1 / 2 := by rw [he]; exact min_le_right _ _
  have a : Integrable (fun x => exp (ε * L x)) (pr L) := by
    rw [integrable_tilted_iff (int_L P)]
    refine (h.const_mul (exp (-((1 - ε - θ) * b)))).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [smul_eq_mul, ← exp_add, norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
    exact exp_le_exp.mpr (by nlinarith [hb x])
  refine ⟨ε, ⟨e0, by linarith⟩, a, ?_⟩
  have := a.mul_prod (CoordNoise.int_one (t := ε / 2) (by linarith)).1
  refine this.congr (.of_forall fun z => ?_)
  beta_reduce
  rw [← exp_add, En]; congr 1; ring

theorem target_law : (Measure.pi fun _ : Fin (n + 1) => pr L).map (WithLp.toLp 2) =
      (volume : Measure (Sp n)).withDensity fun x => ENNReal.ofReal (exp (-LD L (lz1 L) x)) := by
  have cL := P.cL
  have iL := int_L P
  have p : 0 < ∫ x, exp (-L x) := integral_exp_pos iL
  have e : ∀ x : Fin (n + 1) → ℝ, ∏ i, exp (-L (x i)) / ∫ x, exp (-L x) = exp (-LD L (lz1 L) (WithLp.toLp 2 x : Sp n)) :=
    fun x => by
    rw [LD, ← Finset.sum_neg_distrib, exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [neg_add, exp_add, lz1, exp_neg (log _), exp_log p]; rfl
  unfold pr Measure.tilted
  rw [pi_dens (f := fun x => exp (-L x) / ∫ x, exp (-L x)) (by fun_prop) (fun x => by positivity) (iL.div_const _)]
  simp only [e]
  have H := PiLp.volume_preserving_toLp (Fin (n + 1))
  have mLD : Measurable (LD L (lz1 L) : Sp n → ℝ) := by unfold LD; fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hft : Measurable fun x : Fin (n + 1) → ℝ => f (WithLp.toLp 2 x) := hf.comp H.measurable
  rw [lintegral_map hf H.measurable, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_withDensity_eq_lintegral_mul _ (by
      exact (measurable_exp.comp (mLD.comp H.measurable).neg).ennreal_ofReal) hft]
  exact H.lintegral_comp (f := fun x => ENNReal.ofReal (exp (-LD L (lz1 L) x)) * f x) (by fun_prop)

/-- The law `rh` from independent pairs `(x_i, ξ_i)`. -/
theorem start_law : (Measure.pi fun _ : Fin (n + 1) => mu L).map ph = rh L n := by
  have := prob_pr P
  have H := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (n + 1)) (fun _ => pr L) (fun _ => gaussianReal 0 1)
  have e : (ph (n := n)) = (Prod.map (WithLp.toLp 2) (dir (e0 n) ∘ WithLp.toLp 2)) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (n + 1))) := rfl
  have m1 : Measurable (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → Sp n) := by fun_prop
  have m2 := (dir_meas (e0 n)).comp m1
  rw [e, ← Measure.map_map (m1.prodMap m2) H.measurable]
  unfold mu
  rw [H.map_eq, ← Measure.map_prod_map _ _ m1 m2, target_law P, ← Measure.map_map (dir_meas _) m1, map_pi_eq_stdGaussian,
    dir_law, rh, rho]

theorem start_mp : MeasurePreserving ph (Measure.pi fun _ : Fin (n + 1) => mu L) (rh L n) := ⟨ph_meas, start_law P⟩

theorem prob_rh : IsProbabilityMeasure (rh L n) := by
  have := prob_mu P
  rw [← start_law P]
  exact (Measure.isProbabilityMeasure_map_iff ph_meas.aemeasurable).mpr inferInstance

/-- The law of the position. -/
theorem target_mp : MeasurePreserving (WithLp.toLp 2) (Measure.pi fun _ : Fin (n + 1) => pr L)
    ((volume : Measure (Sp n)).withDensity fun x => ENNReal.ofReal (exp (-LD L (lz1 L) x))) :=
  ⟨by fun_prop, target_law P⟩

end one

/-! ### The velocity -/

section sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Direction and norm of a Gaussian vector are independent. -/
theorem indep_dir [Nontrivial E] (e : Dir E) : IndepFun (dir e) (fun x : E => ‖x‖) (stdGaussian E) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h := SphereMoments.polar e (f := s.indicator 1) (g := t.indicator 1) (measurable_one.indicator hs)
    (measurable_one.indicator ht)
  have a : ∀ x : E, s.indicator (1 : Dir E → ℝ≥0∞) (dir e x) * t.indicator (1 : ℝ → ℝ≥0∞) ‖x‖ =
      ((dir e) ⁻¹' s ∩ (fun x : E => ‖x‖) ⁻¹' t).indicator (1 : E → ℝ≥0∞) x := fun x => by
    by_cases h1 : dir e x ∈ s <;> by_cases h2 : ‖x‖ ∈ t <;> simp [h1, h2]
  have b : ∀ x : E, t.indicator (1 : ℝ → ℝ≥0∞) ‖x‖ = ((fun x : E => ‖x‖) ⁻¹' t).indicator (1 : E → ℝ≥0∞) x := fun x => by
    by_cases h2 : ‖x‖ ∈ t <;> simp [h2]
  have m1 := dir_meas e hs
  have m2 : MeasurableSet ((fun x : E => ‖x‖) ⁻¹' t) := measurable_norm ht
  rw [lintegral_congr a, lintegral_congr b, lintegral_indicator_one (m1.inter m2), lintegral_indicator_one hs,
    lintegral_indicator_one m2] at h
  rw [h, ← dir_law e, map_apply (dir_meas e) hs]

end sphere

/-- An exponential moment of `√(n+1) u_i` is at most that of a Gaussian variable. -/
theorem sphere_exp (i : Fin (n + 1)) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∫ u : Dir (Sp n), exp (ε / 2 * (√((n : ℝ) + 1) * (u : Sp n) i) ^ 2) ∂unif (Sp n) ≤
    ∫ v, exp (ε / 2 * v ^ 2) ∂gaussianReal 0 1 := by
  let e := e0 n
  let k0 : Dir (Sp n) → ℝ := fun u => exp (ε / 2 * (√((n : ℝ) + 1) * (u : Sp n) i) ^ 2)
  let k1 : Dir (Sp n) → ℝ := fun u => ε / 2 * (u : Sp n) i ^ 2 * k0 u
  have D0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have c0 : Continuous k0 := by fun_prop
  have c1 : Continuous k1 := by fun_prop
  have md := dir_meas e
  have mp : MeasurePreserving (dir e) (stdGaussian (Sp n)) (unif (Sp n)) := ⟨md, dir_law e⟩
  have he : ‖(EuclideanSpace.single i (1 : ℝ) : Sp n)‖ = 1 := by simp
  have hl := unit_law he
  have co1 : ∀ x : Sp n, ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := fun x => by
    rw [EuclideanSpace.inner_single_right]; simp
  simp only [co1] at hl
  have I0 := (integrable_dir c0)
  have I1 := (integrable_dir c1)
  have J0 : Integrable (fun x => k0 (dir e x)) (stdGaussian (Sp n)) := mp.integrable_comp_of_integrable I0
  have J1 : Integrable (fun x => k1 (dir e x)) (stdGaussian (Sp n)) := mp.integrable_comp_of_integrable I1
  have In : Integrable (fun x : Sp n => ‖x‖ ^ 2 - ((n : ℝ) + 1)) (stdGaussian (Sp n)) := by
    exact ((IsGaussian.memLp_two_id (μ := stdGaussian (Sp n))).integrable_norm_pow (by norm_num)).sub (integrable_const _)
  have ind : IndepFun (fun x => k1 (dir e x)) (fun x : Sp n => ‖x‖ ^ 2 - ((n : ℝ) + 1)) (stdGaussian (Sp n)) :=
    (indep_dir e).comp (φ := k1) (ψ := fun r => r ^ 2 - ((n : ℝ) + 1)) c1.measurable (by fun_prop)
  have z0 : ∫ x : Sp n, (‖x‖ ^ 2 - ((n : ℝ) + 1)) ∂stdGaussian (Sp n) = 0 := by
    have h2 : Integrable (fun x : Sp n => ‖x‖ ^ 2) (stdGaussian (Sp n)) :=
      (IsGaussian.memLp_two_id (μ := stdGaussian (Sp n))).integrable_norm_pow (by norm_num)
    rw [integral_sub h2 (integrable_const _), norm_moments.1, finrank_euclideanSpace_fin, integral_const]
    simp
  have z1 : ∫ x : Sp n, k1 (dir e x) * (‖x‖ ^ 2 - ((n : ℝ) + 1)) ∂stdGaussian (Sp n) = 0 := by
    have := ind.integral_mul_eq_mul_integral J1.1 In.1
    simp only [Pi.mul_apply] at this
    rw [this, z0, mul_zero]
  have K : Integrable (fun x : Sp n => k1 (dir e x) * (‖x‖ ^ 2 - ((n : ℝ) + 1))) (stdGaussian (Sp n)) :=
    ind.integrable_mul J1 In
  have G := CoordNoise.int_one (t := ε / 2) (by linarith)
  have R : ∫ v, exp (ε / 2 * v ^ 2) ∂gaussianReal 0 1 = ∫ x : Sp n, exp (ε / 2 * x i ^ 2) ∂stdGaussian (Sp n) :=
    (hl.integral_comp (f := fun v => exp (ε / 2 * v ^ 2)) G.1.1).symm
  have GI : Integrable (fun x : Sp n => exp (ε / 2 * x i ^ 2)) (stdGaussian (Sp n)) := by
    have := G.1; rw [← hl.map_eq] at this
    exact this.comp_aemeasurable hl.aemeasurable
  have R2 : ∫ u, k0 u ∂unif (Sp n) = ∫ x, (k0 (dir e x) + k1 (dir e x) * (‖x‖ ^ 2 - ((n : ℝ) + 1))) ∂stdGaussian (Sp n) := by
    have a := integral_add J0 K
    simp only at a
    rw [a, z1, add_zero, ← dir_law e, integral_map md.aemeasurable c0.aestronglyMeasurable]
  rw [R]
  refine R2.trans_le (integral_mono (J0.add K) GI fun x => ?_)
  have hx : x i = ‖x‖ * (dir e x : Sp n) i := by
    conv_lhs => rw [← norm_smul_dir e x]
    simp
  have a := add_one_le_exp (ε / 2 * (dir e x : Sp n) i ^ 2 * (‖x‖ ^ 2 - ((n : ℝ) + 1)))
  have b : exp (ε / 2 * x i ^ 2) = k0 (dir e x) * exp (ε / 2 * (dir e x : Sp n) i ^ 2 * (‖x‖ ^ 2 - ((n : ℝ) + 1))) := by
    simp only [k0]
    rw [← exp_add, mul_pow, sq_sqrt D0]
    congr 1
    nth_rw 1 [hx]; ring
  have k0p : 0 < k0 (dir e x) := exp_pos _
  simp only [Pi.add_apply]
  rw [b]
  calc _ = k0 (dir e x) * (ε / 2 * (dir e x : Sp n) i ^ 2 * (‖x‖ ^ 2 - ((n : ℝ) + 1)) + 1) := by simp only [k1]; ring
    _ ≤ _ := by gcongr

theorem co_cont (i : Fin (n + 1)) : Continuous fun z : Phase (Sp n) => co z i := by unfold co; fun_prop

/-- **Exponential moments of one coordinate** under the stationary law, uniformly over the dimension. -/
theorem coord_exp (P : Po L l l1) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (I1 : Integrable (fun x => exp (ε * L x)) (pr L))
    (i : Fin (n + 1)) : Integrable (fun z => exp (ε * En L (co z i))) (rh L n) ∧
      ∫ z, exp (ε * En L (co z i)) ∂rh L n ≤ ∫ z, exp (ε * En L z) ∂mu L := by
  have := prob_pr P
  have cL := P.cL
  have T := target_mp P (n := n)
  have pT : IsProbabilityMeasure ((volume : Measure (Sp n)).withDensity fun x => ENNReal.ofReal (exp (-LD L (lz1 L) x))) := by
    rw [← T.map_eq]; exact (Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).mpr inferInstance
  have ev := measurePreserving_eval (fun _ : Fin (n + 1) => pr L) i
  have a1 : Integrable (fun x : Sp n => exp (ε * L (x i)))
      ((volume : Measure (Sp n)).withDensity fun x => ENNReal.ofReal (exp (-LD L (lz1 L) x))) := by
    rw [← T.map_eq, integrable_map_measure (by fun_prop) T.measurable.aemeasurable]
    exact integrable_comp_eval (μ := fun _ : Fin (n + 1) => pr L) (i := i) (f := fun x => exp (ε * L x)) I1
  have a2 : ∫ x : Sp n, exp (ε * L (x i)) ∂((volume : Measure (Sp n)).withDensity fun x =>
    ENNReal.ofReal (exp (-LD L (lz1 L) x))) =
      ∫ x, exp (ε * L x) ∂pr L := by
    rw [← T.map_eq, integral_map T.measurable.aemeasurable (by fun_prop)]
    exact integral_comp_eval (μ := fun _ : Fin (n + 1) => pr L) (i := i) (f := fun x => exp (ε * L x)) (by fun_prop)
  have b1 : Integrable (fun u : Dir (Sp n) => exp (ε / 2 * (√((n : ℝ) + 1) * (u : Sp n) i) ^ 2)) (unif (Sp n)) :=
    integrable_dir (by fun_prop)
  have e1 : ∀ z : Phase (Sp n), exp (ε * En L (co z i)) =
    exp (ε * L (z.1 i)) * exp (ε / 2 * (√((n : ℝ) + 1) * (z.2 : Sp n) i) ^ 2) :=
    fun z => by rw [← exp_add, En, co]; congr 1; ring
  have e2 : ∀ z : ℝ × ℝ, exp (ε * En L z) = exp (ε * L z.1) * exp (ε / 2 * z.2 ^ 2) := fun z => by
    rw [← exp_add, En]; congr 1; ring
  simp only [e1, e2]
  refine ⟨a1.mul_prod b1, ?_⟩
  rw [rh, rho, integral_prod_mul (f := fun x : Sp n => exp (ε * L (x i))) (g := fun u : Dir (Sp n) =>
    exp (ε / 2 * (√((n : ℝ) + 1) * (u : Sp n) i) ^ 2)), a2, mu,
    integral_prod_mul (f := fun x : ℝ => exp (ε * L x)) (g := fun v : ℝ => exp (ε / 2 * v ^ 2))]
  exact mul_le_mul_of_nonneg_left (sphere_exp i h0 h1) (integral_nonneg fun _ => (exp_pos _).le)

/-! ### Averages over the coordinates -/

/-- An exponent for which the energy has an exponential moment. -/
structure Ex (L : ℝ → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  lt : ε < 1
  i1 : Integrable (fun x => exp (ε * L x)) (pr L)
  i2 : Integrable (fun z => exp (ε * En L z)) (mu L)

theorem exists_ex (P : Po L l l1) : ∃ ε, Ex L ε := by
  obtain ⟨ε, h, a, b⟩ := exp_int P
  exact ⟨ε, h.1, h.2, a, b⟩

/-- The exponential moment. -/
noncomputable def mo (L : ℝ → ℝ) (ε : ℝ) : ℝ := ∫ z, exp (ε * En L z) ∂mu L

theorem mo_nonneg (L : ℝ → ℝ) (ε : ℝ) : 0 ≤ mo L ε := integral_nonneg fun _ => (exp_pos _).le

/-- The average of `f` over the coordinates. -/
noncomputable def Av (f : MeanFree.Z → ℝ) (z : Phase (Sp n)) : ℝ := avg fun i => f (co z i)

theorem Av_eq (f : MeanFree.Z → ℝ) (z : Phase (Sp n)) : Av f z = (∑ i, f (co z i)) / ((n : ℝ) + 1) := avg_eq _

theorem Av_cont {f : MeanFree.Z → ℝ} (cf : Continuous f) : Continuous (Av f : Phase (Sp n) → ℝ) := by
  unfold Av avg
  exact (continuous_finsetSum _ fun i _ => cf.comp (co_cont i)).div_const _

theorem avg_pow (k : ℕ) (a : Fin (n + 1) → ℝ) : avg a ^ (2 * k) ≤ avg fun i => a i ^ (2 * k) := by
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := Real.pow_arith_mean_le_arith_mean_pow_of_even Finset.univ (fun _ : Fin (n + 1) => ((n : ℝ) + 1)⁻¹) a
    (fun _ _ => by positivity) (by simp; field_simp) (even_two_mul k)
  rwa [← Finset.mul_sum, ← Finset.mul_sum, inv_mul_eq_div, inv_mul_eq_div, ← avg_eq, ← avg_eq] at h

theorem av_pow {k : ℕ} {f : MeanFree.Z → ℝ} {C ε : ℝ} (hf : ∀ z, f z ^ (2 * k) ≤ C * exp (ε * En L z)) (z : Phase (Sp n)) :
    Av f z ^ (2 * k) ≤ C * avg fun i => exp (ε * En L (co z i)) := by
  rw [← avg_mul]
  exact (avg_pow k _).trans (avg_mono fun i => hf _)

/-- The mean of the weight. -/
theorem weight (P : Po L l l1) {ε : ℝ} (H : Ex L ε) : Integrable (fun z : Phase (Sp n) => avg fun i => exp (ε * En L (co z i)))
    (rh L n) ∧
    ∫ z, avg (fun i => exp (ε * En L (co z i))) ∂rh L n ≤ mo L ε := by
  have h := fun i : Fin (n + 1) => coord_exp P H.pos H.lt H.i1 i
  refine ⟨(integrable_finsetSum _ fun i _ => (h i).1).div_const _, ?_⟩
  unfold avg
  rw [integral_div, integral_finsetSum _ fun i _ => (h i).1, div_le_iff₀ (by simp; positivity)]
  refine (Finset.sum_le_sum fun i _ => (h i).2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]; rfl

/-- **Moments of averages**, uniformly over the dimension. -/
theorem av_moment (P : Po L l l1) {ε : ℝ} (H : Ex L ε) {k : ℕ} {f : MeanFree.Z → ℝ} (cf : Continuous f) {C : ℝ}
    (hf : ∀ z, f z ^ (2 * k) ≤ C * exp (ε * En L z)) : Integrable (fun z => Av f z ^ (2 * k)) (rh L n) ∧
      ∫ z, Av f z ^ (2 * k) ∂rh L n ≤ C * mo L ε := by
  obtain ⟨a, b⟩ := weight P H (n := n)
  have C0 : 0 ≤ C := by
    have := hf 0
    have e : (0 : ℝ) ≤ f 0 ^ (2 * k) := by rw [pow_mul]; positivity
    exact nonneg_of_mul_nonneg_left (e.trans this) (exp_pos _)
  have I : Integrable (fun z => Av f z ^ (2 * k)) (rh L n) := by
    refine (a.const_mul C).mono' ((Av_cont cf).pow _).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_eq_abs, abs_of_nonneg (by rw [pow_mul]; positivity)]
    exact av_pow hf z
  refine ⟨I, (integral_mono I (a.const_mul C) fun z => av_pow hf z).trans ?_⟩
  rw [integral_const_mul]
  gcongr

/-- Independent coordinates, one factor of mean zero. -/
theorem orth_pi {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {G F : Fin (n + 1) → A → ℝ}
    (hG : ∀ i, MemLp (G i) 2 ν)
    (hF : ∀ i, MemLp (F i) 2 ν) (h0 : ∀ i, ∫ x, G i x ∂ν = 0) :
    ∫ x, (∑ i, G i (x i)) * (∑ j, F j (x j)) ∂(Measure.pi fun _ : Fin (n + 1) => ν) = ∑ i, ∫ x, G i x * F i x ∂ν := by
  have mG : ∀ i, MemLp (fun x : Fin (n + 1) → A => G i (x i)) 2 (Measure.pi fun _ : Fin (n + 1) => ν) := fun i =>
    (hG i).comp_measurePreserving (measurePreserving_eval (fun _ : Fin (n + 1) => ν) i)
  have mF : ∀ i, MemLp (fun x : Fin (n + 1) → A => F i (x i)) 2 (Measure.pi fun _ : Fin (n + 1) => ν) := fun i =>
    (hF i).comp_measurePreserving (measurePreserving_eval (fun _ : Fin (n + 1) => ν) i)
  have I : ∀ i j, Integrable (fun x : Fin (n + 1) → A => G i (x i) * F j (x j)) (Measure.pi fun _ : Fin (n + 1) => ν) :=
    fun i j =>
    (mG i).integrable_mul (mF j)
  simp only [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => I i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => I i j, Finset.sum_eq_single i]
  · exact integral_comp_eval (μ := fun _ : Fin (n + 1) => ν) (i := i) (f := fun x => G i x * F i x)
      ((hG i).aestronglyMeasurable.mul (hF i).aestronglyMeasurable)
  · intro j _ hj
    have hi : iIndepFun (fun (k : Fin (n + 1)) (x : Fin (n + 1) → A) => x k) (Measure.pi fun _ : Fin (n + 1) => ν) :=
      iIndepFun_pi (μ := fun _ => ν) (X := fun _ x => x) fun _ => aemeasurable_id
    have h1 := (hG i).aestronglyMeasurable
    have h2 := (hF j).aestronglyMeasurable
    have e1 := (measurePreserving_eval (fun _ : Fin (n + 1) => ν) i)
    have e2 := (measurePreserving_eval (fun _ : Fin (n + 1) => ν) j)
    have ind : IndepFun (fun x : Fin (n + 1) → A => G i (x i)) (fun x : Fin (n + 1) → A => F j (x j))
        (Measure.pi fun _ : Fin (n + 1) => ν) :=
      (hi.indepFun hj.symm).comp₀ e1.measurable.aemeasurable e2.measurable.aemeasurable
        (by rw [e1.map_eq]; exact h1.aemeasurable) (by rw [e2.map_eq]; exact h2.aemeasurable)
    have := ind.integral_mul_eq_mul_integral (mG i).aestronglyMeasurable (mF j).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, integral_comp_eval (μ := fun _ : Fin (n + 1) => ν) (i := i) h1, h0, zero_mul]
  · simp

/-- Square integrability in the position, for every velocity. -/
theorem sec_L2 (P : Po L l l1) {ε : ℝ} (H : Ex L ε) {f : MeanFree.Z → ℝ} (cf : Continuous f) {C : ℝ}
    (hf : ∀ z, f z ^ 2 ≤ C * exp (ε * En L z)) (v : ℝ) : MemLp (fun x => f (x, v)) 2 (pr L) := by
  have c : Continuous fun x => f (x, v) := by fun_prop
  rw [memLp_two_iff_integrable_sq c.aestronglyMeasurable]
  refine (H.i1.const_mul (C * exp (ε / 2 * v ^ 2))).mono' (c.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine (hf _).trans_eq ?_
  rw [mul_assoc, ← exp_add, En]; congr 2; ring

/-- **Covariances of averages** reduce to one coordinate if `g(·, v)` has mean zero for every `v`. -/
theorem orth (P : Po L l l1) {ε : ℝ} (H : Ex L ε) {g f : MeanFree.Z → ℝ} (cg : Continuous g) (cf : Continuous f) {C : ℝ}
    (hg : ∀ z, g z ^ 2 ≤ C * exp (ε * En L z)) (hf : ∀ z, f z ^ 2 ≤ C * exp (ε * En L z)) (h0 : ∀ v, ∫ x, g (x, v) ∂pr L = 0) :
    ((n : ℝ) + 1) * ∫ z, Av g z * Av f z ∂rh L n = ∫ z, Av (fun y => g y * f y) z ∂rh L n := by
  have := prob_pr P
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have T := target_mp P (n := n)
  have pT : IsProbabilityMeasure ((volume : Measure (Sp n)).withDensity fun x => ENNReal.ofReal (exp (-LD L (lz1 L) x))) := by
    rw [← T.map_eq]; exact (Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).mpr inferInstance
  have mL2 : ∀ {f : MeanFree.Z → ℝ}, Continuous f → (∀ z, f z ^ 2 ≤ C * exp (ε * En L z)) → MemLp (Av f) 2 (rh L n) :=
    fun cf hf => by
    rw [memLp_two_iff_integrable_sq (Av_cont cf).aestronglyMeasurable]
    exact (av_moment P H (k := 1) cf (by simpa using hf)).1
  have I1 : Integrable (fun z => Av g z * Av f z) (rh L n) := (mL2 cg hg).integrable_mul (mL2 cf hf)
  have I2 : Integrable (Av fun y => g y * f y) (rh L n) := by
    refine ((weight P H (n := n)).1.const_mul C).mono' (Av_cont (cg.mul cf)).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_eq_abs]
    refine (avg_abs _).trans ?_
    rw [← avg_mul]
    refine avg_mono fun i => ?_
    have h1 := hg (co z i)
    have h2 := hf (co z i)
    rw [abs_mul]
    nlinarith [sq_nonneg (|g (co z i)| - |f (co z i)|), sq_abs (g (co z i)), sq_abs (f (co z i))]
  have J1 := integral_prod_symm (f := fun z => Av g z * Av f z) I1
  have J2 := integral_prod_symm (f := Av fun y => g y * f y) I2
  rw [rh, rho, J1, J2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  beta_reduce
  obtain ⟨v, hv⟩ : ∃ v : Fin (n + 1) → ℝ, v = fun i => √((n : ℝ) + 1) * (u : Sp n) i := ⟨_, rfl⟩
  have co1 : ∀ (x : Fin (n + 1) → ℝ) i, co ((WithLp.toLp 2 x : Sp n), u) i = (x i, v i) := fun x i => by rw [hv]; rfl
  have G2 := fun i => sec_L2 P H cg hg (v i)
  have F2 := fun i => sec_L2 P H cf hf (v i)
  have c1 : Continuous fun x : Sp n => Av g (x, u) * Av f (x, u) :=
    ((Av_cont cg).comp (by fun_prop)).mul ((Av_cont cf).comp (by fun_prop))
  have c2 : Continuous fun x : Sp n => Av (fun y => g y * f y) (x, u) := (Av_cont (cg.mul cf)).comp (by fun_prop)
  rw [← T.map_eq, integral_map T.measurable.aemeasurable c1.aestronglyMeasurable,
    integral_map T.measurable.aemeasurable c2.aestronglyMeasurable]
  simp only [Av_eq, co1]
  have e : ∀ x : Fin (n + 1) → ℝ, (∑ i, g (x i, v i)) / ((n : ℝ) + 1) * ((∑ i, f (x i, v i)) / ((n : ℝ) + 1)) =
      (((n : ℝ) + 1) ^ 2)⁻¹ * ((∑ i, g (x i, v i)) * ∑ i, f (x i, v i)) := fun x => by field_simp
  simp only [e]
  rw [integral_const_mul, orth_pi (G := fun i x => g (x, v i)) (F := fun i x => f (x, v i)) G2 F2 fun i => h0 _, integral_div,
    integral_finsetSum _ fun i _ => integrable_comp_eval (μ := fun _ : Fin (n + 1) => pr L) (i := i)
      (f := fun x => g (x, v i) * f (x, v i)) ((G2 i).integrable_mul (F2 i))]
  have e3 : ∀ i, ∫ x : Fin (n + 1) → ℝ, g (x i, v i) * f (x i, v i) ∂(Measure.pi fun _ : Fin (n + 1) => pr L) =
      ∫ x, g (x, v i) * f (x, v i) ∂pr L := fun i =>
    integral_comp_eval (μ := fun _ : Fin (n + 1) => pr L) (i := i) (f := fun x => g (x, v i) * f (x, v i)) (by fun_prop)
  simp only [e3]
  field_simp

/-- **The fourth moment of the common forcing** `m = avg v_i L₁'(x_i)`. -/
theorem fourth_m (P : Po L l l1) {ε : ℝ} (H : Ex L ε) {C : ℝ} (hp : ∀ z : MeanFree.Z, (z.2 * l z.1) ^ 4 ≤ C * exp (ε * En L z))
    (hl : ∀ z : MeanFree.Z, l z.1 ^ 4 ≤ C * exp (ε * En L z)) :
    ((n : ℝ) + 1) ^ 2 * ∫ z, Av (fun y => y.2 * l y.1) z ^ 4 ∂rh L n ≤ 3 * (C * mo L ε) := by
  have := prob_pr P
  have cl := P.cl
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have T := target_mp P (n := n)
  have pT : IsProbabilityMeasure ((volume : Measure (Sp n)).withDensity fun x => ENNReal.ofReal (exp (-LD L (lz1 L) x))) := by
    rw [← T.map_eq]; exact (Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).mpr inferInstance
  obtain ⟨I1, -⟩ := av_moment P H (n := n) (k := 2) (f := fun y => y.2 * l y.1) (by fun_prop) hp
  have hl2 : ∀ z : MeanFree.Z, (l z.1 ^ 2) ^ (2 * 1) ≤ C * exp (ε * En L z) := fun z => by
    refine le_trans (le_of_eq ?_) (hl z); ring
  have cl4 : Continuous fun y : MeanFree.Z => l y.1 ^ 4 := by fun_prop
  have I2 : Integrable (Av fun y => l y.1 ^ 4) (rh L n) := by
    refine ((weight P H (n := n)).1.const_mul C).mono' (Av_cont cl4).aestronglyMeasurable (.of_forall fun z => ?_)
    have : 0 ≤ Av (fun y => l y.1 ^ 4) z := avg_nonneg fun i => by positivity
    rw [norm_eq_abs, abs_of_nonneg this, ← avg_mul]
    exact avg_mono fun i => hl _
  have B : ∫ z, Av (fun y => l y.1 ^ 4) z ∂rh L n ≤ C * mo L ε := by
    refine (integral_mono I2 ((weight P H (n := n)).1.const_mul C) fun z => ?_).trans ?_
    · rw [← avg_mul]; exact avg_mono fun i => hl _
    · rw [integral_const_mul]
      have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((by positivity : (0 : ℝ) ≤ l (0 : MeanFree.Z).1 ^ 4).trans (hl 0))
        (exp_pos _)
      exact mul_le_mul_of_nonneg_left (weight P H).2 C0
  have K1 := I1.const_mul (((n : ℝ) + 1) ^ 2)
  have K2 := I2.const_mul 3
  have J1 := integral_prod (f := fun z => ((n : ℝ) + 1) ^ 2 * Av (fun y => y.2 * l y.1) z ^ (2 * 2)) K1
  have J2 := integral_prod (f := fun z => 3 * Av (fun y => l y.1 ^ 4) z) K2
  have key : ∫ z, ((n : ℝ) + 1) ^ 2 * Av (fun y => y.2 * l y.1) z ^ (2 * 2) ∂rh L n ≤
    ∫ z, 3 * Av (fun y => l y.1 ^ 4) z ∂rh L n := by
    rw [rh, rho, J1, J2]
    refine integral_mono K1.integral_prod_left K2.integral_prod_left fun x => ?_
    beta_reduce
    have e1 : ∀ u : Dir (Sp n), ((n : ℝ) + 1) ^ 2 * Av (fun y => y.2 * l y.1) (x, u) ^ (2 * 2) = ⟪(u : Sp n), sv l x⟫ ^ 4 :=
      fun u => by
      rw [Av_eq, SamplerRun.inner_sum]
      have : ∑ i, (co (x, u) i).2 * l (co (x, u) i).1 = √((n : ℝ) + 1) * ∑ i, (u : Sp n) i * sv l x i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [sv_apply, co]; ring
      rw [this, div_pow, mul_pow, show √((n : ℝ) + 1) ^ (2 * 2) = (√((n : ℝ) + 1) ^ 2) ^ 2 by ring, sq_sqrt D0.le]
      field_simp
    have e2 : ∀ u : Dir (Sp n), 3 * Av (fun y => l y.1 ^ 4) (x, u) = 3 * avg fun i => l (x i) ^ 4 := fun u => rfl
    simp only [e1, e2]
    rw [SphereMoments.fourth, integral_const, probReal_univ, one_smul, finrank_euclideanSpace_fin]
    have n1 : ‖sv l x‖ ^ 2 = ((n : ℝ) + 1) * avg fun i => l (x i) ^ 2 := by
      rw [norm_sum, avg_eq, mul_div_cancel₀ _ D0.ne']; rfl
    have n2 : ‖sv l x‖ ^ 4 = (((n : ℝ) + 1) * avg fun i => l (x i) ^ 2) ^ 2 := by rw [← n1]; ring
    have n3 := avg_pow 1 fun i => l (x i) ^ 2
    have n4 : (fun i => (l (x i) ^ 2) ^ (2 * 1)) = fun i => l (x i) ^ 4 := by funext i; ring
    rw [n4, mul_one] at n3
    rw [n2, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ n3) (by norm_num)
    push_cast
    rw [div_le_iff₀ (by positivity), mul_pow]
    nlinarith [sq_nonneg (avg fun i => l (x i) ^ 2)]
  rw [integral_const_mul, integral_const_mul] at key
  exact key.trans (mul_le_mul_of_nonneg_left B (by norm_num))

end RTS.MeanStart
