import RTS.Langevin.FixedDimension.NearIdentityPlaneMaps

/-!
# Two coordinates of the noise (paper: `thm:observable-times`(i), minorization)

A standard normal vector keeps its law if its coordinates along two orthonormal vectors `n` and `f` are replaced by independent normal
variables (`split`). Given the other coordinates these two have a density that is bounded below on a ball. If a map `F` of the noise with
values in the plane is close to the identity as a function of the two coordinates, for all values of the others in an event `G` of
probability at least `1/2`, then the law of `F` has a density that is bounded below on a ball (`spread`).
-/

open MeasureTheory Measure Real ProbabilityTheory Metric Complex
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.ObsNoise

/-- The variance `c²`. -/
noncomputable def vr (c : ℝ) : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩

/-- The law of the two coordinates, with standard deviations `c₁` and `c₂`. -/
noncomputable def gg (c₁ c₂ : ℝ) : Measure (ℝ × ℝ) := (gaussianReal 0 (vr c₁)).prod (gaussianReal 0 (vr c₂))

instance (c₁ c₂ : ℝ) : IsProbabilityMeasure (gg c₁ c₂) := by unfold gg; infer_instance

theorem pdf_low (c : ℝ) (ρ x : ℝ) (hx : |x| ≤ ρ) : (√(2 * π * vr c))⁻¹ * rexp (-ρ ^ 2 / (2 * vr c)) ≤ gaussianPDFReal 0 (vr c) x := by
  unfold gaussianPDFReal
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have : x ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sub_zero]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **The density of the two coordinates is bounded below on a ball.** -/
theorem gg_low {c₁ c₂ : ℝ} (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0) (ρ : ℝ) : ∃ m : ℝ, 0 < m ∧ ∀ A : Set (ℝ × ℝ), MeasurableSet A →
    ENNReal.ofReal m * volume {z : ℝ × ℝ | ‖z‖ ≤ ρ ∧ z ∈ A} ≤ gg c₁ c₂ A := by
  have v1 : vr c₁ ≠ 0 := fun h => h1 (pow_eq_zero_iff two_ne_zero |>.mp (congrArg NNReal.toReal h))
  have v2 : vr c₂ ≠ 0 := fun h => h2 (pow_eq_zero_iff two_ne_zero |>.mp (congrArg NNReal.toReal h))
  have p1 : (0 : ℝ) < vr c₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr v1)
  have p2 : (0 : ℝ) < vr c₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr v2)
  obtain ⟨k1, hk1⟩ : ∃ k, k = (√(2 * π * vr c₁))⁻¹ * rexp (-ρ ^ 2 / (2 * vr c₁)) := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k, k = (√(2 * π * vr c₂))⁻¹ * rexp (-ρ ^ 2 / (2 * vr c₂)) := ⟨_, rfl⟩
  have k10 : 0 < k1 := by rw [hk1]; positivity
  have k20 : 0 < k2 := by rw [hk2]; positivity
  refine ⟨k1 * k2, mul_pos k10 k20, fun A mA => ?_⟩
  have mB : MeasurableSet {z : ℝ × ℝ | ‖z‖ ≤ ρ ∧ z ∈ A} := (measurableSet_le measurable_norm measurable_const).inter mA
  have e : gg c₁ c₂ = (volume : Measure (ℝ × ℝ)).withDensity fun z => gaussianPDF 0 (vr c₁) z.1 * gaussianPDF 0 (vr c₂) z.2 := by
    rw [gg, gaussianReal_of_var_ne_zero _ v1, gaussianReal_of_var_ne_zero _ v2,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]; rfl
  refine le_trans ?_ (measure_mono (fun z hz => hz.2 : {z : ℝ × ℝ | ‖z‖ ≤ ρ ∧ z ∈ A} ⊆ A))
  rw [e, withDensity_apply _ mB, ← setLIntegral_const]
  refine setLIntegral_mono' mB fun z hz => ?_
  have hz' := hz.1
  rw [Prod.norm_def] at hz'
  rw [ENNReal.ofReal_mul k10.le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
  · rw [hk1]; exact pdf_low _ _ _ ((le_max_left _ _).trans hz')
  · rw [hk2]; exact pdf_low _ _ _ ((le_max_right _ _).trans hz')

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector `ζ` with new coordinates `z.1 / c₁` and `z.2 / c₂` along `n` and `f`. -/
noncomputable def comb (n f : E) (c₁ c₂ : ℝ) (ζ : E) (z : ℝ × ℝ) : E :=
  ζ - ⟪n, ζ⟫ • n - ⟪f, ζ⟫ • f + (z.1 / c₁) • n + (z.2 / c₂) • f

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem comb_meas (n f : E) (c₁ c₂ : ℝ) : Measurable fun p : E × (ℝ × ℝ) => comb n f c₁ c₂ p.1 p.2 := by unfold comb; fun_prop

/-- **Replacing two coordinates** does not change the law of the noise. -/
theorem split {n f : E} (hn : ‖n‖ = 1) (hf : ‖f‖ = 1) (hnf : ⟪n, f⟫ = 0) {c₁ c₂ : ℝ} (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0) :
    ((stdGaussian E).prod (gg c₁ c₂)).map (fun p => comb n f c₁ c₂ p.1 p.2) = stdGaussian E := by
  haveI : IsProbabilityMeasure (((stdGaussian E).prod (gg c₁ c₂)).map fun p => comb n f c₁ c₂ p.1 p.2) :=
    (Measure.isProbabilityMeasure_map_iff (comb_meas n f c₁ c₂).aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map (comb_meas n f c₁ c₂).aemeasurable
    (by fun_prop : Measurable fun x : E => cexp (⟪x, t⟫ * I)).aestronglyMeasurable]
  obtain ⟨t', ht'⟩ : ∃ t', t' = t - ⟪n, t⟫ • n - ⟪f, t⟫ • f := ⟨_, rfl⟩
  have e : ∀ p : E × (ℝ × ℝ), cexp (⟪comb n f c₁ c₂ p.1 p.2, t⟫ * I) =
      cexp (⟪p.1, t'⟫ * I) * (cexp (⟪p.2.1, ⟪n, t⟫ / c₁⟫ * I) * cexp (⟪p.2.2, ⟪f, t⟫ / c₂⟫ * I)) := fun p => by
    rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul]
    congr 2
    have : ⟪comb n f c₁ c₂ p.1 p.2, t⟫ = ⟪p.1, t'⟫ + (⟪p.2.1, ⟪n, t⟫ / c₁⟫ + ⟪p.2.2, ⟪f, t⟫ / c₂⟫) := by
      rw [ht']
      simp only [comb, inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm n p.1, real_inner_comm f p.1, RCLike.inner_apply, conj_trivial]
      ring
    exact_mod_cast this
  simp only [e]
  have nt : ‖t'‖ ^ 2 = ‖t‖ ^ 2 - ⟪n, t⟫ ^ 2 - ⟪f, t⟫ ^ 2 := by
    have nn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    have ff : ⟪f, f⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
    have fn : ⟪f, n⟫ = 0 := by rw [real_inner_comm]; exact hnf
    rw [ht', ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, nn, ff, fn, hnf,
      real_inner_comm n t, real_inner_comm f t]
    ring
  rw [integral_prod_mul (fun x : E => cexp (⟪x, t'⟫ * I)) fun z : ℝ × ℝ => cexp (⟪z.1, ⟪n, t⟫ / c₁⟫ * I) * cexp (⟪z.2, ⟪f, t⟫ / c₂⟫ * I),
    gg, integral_prod_mul (fun x : ℝ => cexp (⟪x, ⟪n, t⟫ / c₁⟫ * I)) fun x : ℝ => cexp (⟪x, ⟪f, t⟫ / c₂⟫ * I),
    ← charFun_apply, ← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, charFun_gaussianReal,
    charFun_gaussianReal, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have q1 : ((vr c₁ : ℝ≥0) : ℝ) = c₁ ^ 2 := rfl
  have q2 : ((vr c₂ : ℝ≥0) : ℝ) = c₂ ^ 2 := rfl
  have r : -‖t'‖ ^ 2 / 2 + (-(c₁ ^ 2 * (⟪n, t⟫ / c₁) ^ 2 / 2) + -(c₂ ^ 2 * (⟪f, t⟫ / c₂) ^ 2 / 2)) = -‖t‖ ^ 2 / 2 := by
    rw [nt]; field_simp; ring
  rw [q1, q2]
  have r' := congrArg (fun x : ℝ => (x : ℂ)) r
  push_cast at r' ⊢
  linear_combination r'

/-- The mean of a function of the noise as an iterated mean. `N₂` is the law of further noise. -/
theorem lint_split {Ω₂ : Type*} [MeasurableSpace Ω₂] {N₂ : Measure Ω₂} [IsProbabilityMeasure N₂] {n f : E} (hn : ‖n‖ = 1) (hf : ‖f‖ = 1)
    (hnf : ⟪n, f⟫ = 0) {c₁ c₂ : ℝ} (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0) {g : E × Ω₂ → ℝ≥0∞} (mg : Measurable g) :
    ∫⁻ p, g p ∂(stdGaussian E).prod N₂ = ∫⁻ p, ∫⁻ z, g (comb n f c₁ c₂ p.1 z, p.2) ∂gg c₁ c₂ ∂(stdGaussian E).prod N₂ := by
  have mc : Measurable fun q : (E × Ω₂) × (ℝ × ℝ) => g (comb n f c₁ c₂ q.1.1 q.2, q.1.2) :=
    mg.comp (((comb_meas n f c₁ c₂).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst))
  rw [lintegral_prod_symm' _ mg, lintegral_prod_symm' _ mc.lintegral_prod_right']
  refine lintegral_congr fun ξ => ?_
  have mξ : Measurable fun ζ : E => g (ζ, ξ) := mg.comp measurable_prodMk_right
  have mq : Measurable fun q : E × (ℝ × ℝ) => g (comb n f c₁ c₂ q.1 q.2, ξ) := mξ.comp (comb_meas n f c₁ c₂)
  conv_lhs => rw [← split hn hf hnf h1 h2]
  rw [lintegral_map mξ (comb_meas n f c₁ c₂), lintegral_prod _ mq.aemeasurable]

/-- **A lower bound for the density of a function of the noise.** -/
theorem spread {Ω₂ : Type*} [MeasurableSpace Ω₂] {N₂ : Measure Ω₂} [IsProbabilityMeasure N₂] {n f : E} (hn : ‖n‖ = 1) (hf : ‖f‖ = 1)
    (hnf : ⟪n, f⟫ = 0) {c₁ c₂ : ℝ} (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0) {ρ Λ m : ℝ} (m0 : 0 < m)
    (hm : ∀ A : Set (ℝ × ℝ), MeasurableSet A → ENNReal.ofReal m * volume {z : ℝ × ℝ | ‖z‖ ≤ ρ ∧ z ∈ A} ≤ gg c₁ c₂ A)
    {F : E × Ω₂ → ℝ × ℝ} (mF : Measurable F) {B G : Set (E × Ω₂)} (mB : MeasurableSet B) (mG : MeasurableSet G)
    (hG : ENNReal.ofReal (1 / 2) ≤ ((stdGaussian E).prod N₂) G)
    (good : ∀ p ∈ G, (∀ z, ‖z‖ ≤ ρ → (comb n f c₁ c₂ p.1 z, p.2) ∈ B) ∧
      (∀ z, ‖z‖ ≤ ρ → ∀ z', ‖z'‖ ≤ ρ → ‖F (comb n f c₁ c₂ p.1 z, p.2) - F (comb n f c₁ c₂ p.1 z', p.2) - (z - z')‖ ≤ 1 / 2 * ‖z - z'‖) ∧
      ‖F (comb n f c₁ c₂ p.1 0, p.2)‖ + Λ ≤ ρ / 2) {A : Set (ℝ × ℝ)} (mA : MeasurableSet A) :
    ENNReal.ofReal (m / 8) * volume (A ∩ closedBall 0 Λ) ≤ ((stdGaussian E).prod N₂) {p | F p ∈ A ∧ p ∈ B} := by
  have mS : MeasurableSet {p | F p ∈ A ∧ p ∈ B} := (mF mA).inter mB
  have ms : ∀ p : E × Ω₂, Measurable fun z : ℝ × ℝ => (comb n f c₁ c₂ p.1 z, p.2) := fun p =>
    ((comb_meas n f c₁ c₂).comp measurable_prodMk_left).prodMk measurable_const
  have key : ∀ p ∈ G, ENNReal.ofReal (m / 4) * volume (A ∩ closedBall 0 Λ) ≤
      ∫⁻ z, {p | F p ∈ A ∧ p ∈ B}.indicator 1 (comb n f c₁ c₂ p.1 z, p.2) ∂gg c₁ c₂ := fun p hp => by
    obtain ⟨g1, g2, g3⟩ := good p hp
    have mT : MeasurableSet {z : ℝ × ℝ | F (comb n f c₁ c₂ p.1 z, p.2) ∈ A ∧ (comb n f c₁ c₂ p.1 z, p.2) ∈ B} := ms p mS
    have e : ∫⁻ z, {p | F p ∈ A ∧ p ∈ B}.indicator (1 : E × Ω₂ → ℝ≥0∞) (comb n f c₁ c₂ p.1 z, p.2) ∂gg c₁ c₂ =
        gg c₁ c₂ {z : ℝ × ℝ | F (comb n f c₁ c₂ p.1 z, p.2) ∈ A ∧ (comb n f c₁ c₂ p.1 z, p.2) ∈ B} := by
      rw [← lintegral_indicator_one mT]; rfl
    rw [e]
    have a := FinDArea.area (r := ρ) (φ := fun z => F (comb n f c₁ c₂ p.1 z, p.2)) g2 A
    have b : A ∩ closedBall 0 Λ ⊆ A ∩ closedBall (F (comb n f c₁ c₂ p.1 0, p.2)) (ρ / 2) := by
      refine Set.inter_subset_inter_right _ (closedBall_subset_closedBall' ?_)
      rw [dist_zero_left]; linarith
    have c : {z : ℝ × ℝ | ‖z‖ ≤ ρ ∧ F (comb n f c₁ c₂ p.1 z, p.2) ∈ A} ⊆
        {z : ℝ × ℝ | ‖z‖ ≤ ρ ∧ z ∈ {z : ℝ × ℝ | F (comb n f c₁ c₂ p.1 z, p.2) ∈ A ∧ (comb n f c₁ c₂ p.1 z, p.2) ∈ B}} :=
      fun z hz => ⟨hz.1, hz.2, g1 z hz.1⟩
    calc ENNReal.ofReal (m / 4) * volume (A ∩ closedBall 0 Λ)
        ≤ ENNReal.ofReal (m / 4) * (4 * volume {z : ℝ × ℝ | ‖z‖ ≤ ρ ∧ F (comb n f c₁ c₂ p.1 z, p.2) ∈ A}) :=
          mul_le_mul_right ((measure_mono b).trans a) _
      _ = ENNReal.ofReal m * volume {z : ℝ × ℝ | ‖z‖ ≤ ρ ∧ F (comb n f c₁ c₂ p.1 z, p.2) ∈ A} := by
          rw [← mul_assoc]; congr 1
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ _ := (mul_le_mul_right (measure_mono c) _).trans (hm _ mT)
  have t : ((stdGaussian E).prod N₂) {p | F p ∈ A ∧ p ∈ B} = ∫⁻ p, {p | F p ∈ A ∧ p ∈ B}.indicator 1 p ∂(stdGaussian E).prod N₂ :=
    (lintegral_indicator_one mS).symm
  rw [t, lint_split hn hf hnf h1 h2 (measurable_one.indicator mS)]
  refine le_trans ?_ (setLIntegral_le_lintegral G _)
  refine le_trans ?_ (setLIntegral_mono' mG key)
  rw [setLIntegral_const]
  calc ENNReal.ofReal (m / 8) * volume (A ∩ closedBall 0 Λ)
      = ENNReal.ofReal (m / 4) * volume (A ∩ closedBall 0 Λ) * ENNReal.ofReal (1 / 2) := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
    _ ≤ _ := mul_le_mul_right hG _

end RTS.ObsNoise
