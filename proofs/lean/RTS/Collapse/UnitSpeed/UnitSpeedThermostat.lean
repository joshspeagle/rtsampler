import RTS.Collapse.UnitSpeed.UnitSpeedSingleDirections
import RTS.Collapse.UnitSpeed.UnitSpeedExistence

/-!
# The unit-speed directional thermostat at a finite step (`thm:unit-speed`)

One step on the target `N(0, I_D)` with step size `0 < h < 2`, refresh factor `c`, `s = √(1 - c²)` and `τ² = (1 - h²/4)⁻¹`:

* refresh `w = τ (c √D v/|v| + s ξ)`,
* half drift `y = x + (h/2) w`,
* `v' = (2P - 1) w + h P (-y + R g)` with `P = (1 + h² R²/4)⁻¹`,
* half drift `x' = y + (h/2) v'`.

`unit_speed` collects the results for a constant noise covariance `R²` with `h² R² ≤ ζ`: a stationary law exists, every
stationary law has a density, and it is coupled with `N(0, I) ⊗ N(0, τ² I)` with an error that is bounded in mean square
and of order `1/√D` in each direction. The constant depends on `h`, `c`, `ζ` only. `SphereDirectionalStep.speed` bounds
the speed when the covariance depends on the midpoint. -/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.SphereDirectional

open Sampler ProductStart GaussOp MidpointLaw CoordPath SphereDirectionalStep SphereDirectionalLinear SphereDirectionalAC
  SphereDirectionalPair SphereDirectionalCoupling SphereDirectionalSingle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {h c s ζ : ℝ} {Z P R : E →L[ℝ] E}

/-- `μ` is coupled with `N(0, I) ⊗ N(0, τ² I)`: the mean square error is at most `C`, and the error in the direction `a`
is at most `C |a| / √D` in mean. -/
def Close (h C : ℝ) (μ : Measure (E × E)) : Prop := ∃ κ : Measure ((E × E) × (E × E)), IsProbabilityMeasure κ ∧
  κ.map Prod.fst = μ ∧ κ.map Prod.snd = Pi0 E h ∧
  ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2) ∂κ ≤ ENNReal.ofReal C ∧
  ∀ a : E, ∫⁻ p, ENNReal.ofReal (|⟪a, p.1.1 - p.2.1⟫| + |⟪a, p.1.2 - p.2.2⟫|) ∂κ ≤
      ENNReal.ofReal (C * ‖a‖ / √(Module.finrank ℝ E))

theorem T_nq (A : Con h c s ζ Z P R) (z : E × E) : nq h (T h c P z) ≤ nq h z := by
  obtain ⟨-, -, m0⟩ := ta_facts A.h0 A.h2
  refine (T_le A.D z).trans ?_
  have : c ^ 2 * ‖z.2‖ ^ 2 ≤ ‖z.2‖ ^ 2 := by nlinarith [A.cs, sq_nonneg s, sq_nonneg ‖z.2‖]
  unfold nq; nlinarith

theorem snd_le (h0 : 0 < h) (h2 : h < 2) (z : E × E) : ‖z.2‖ ≤ ta h * √(nq h z) := by
  obtain ⟨t0, t2, m0⟩ := ta_facts h0 h2
  refine le_of_sq_le_sq ?_ (by positivity) |> fun h => h
  rw [mul_pow, sq_sqrt (nq_nonneg m0.le z)]
  unfold nq
  have : ‖z.2‖ ^ 2 = ta h ^ 2 * (1 - h ^ 2 / 4) * ‖z.2‖ ^ 2 := by rw [t2, one_mul]
  nlinarith [sq_nonneg (ta h * ‖z.1‖)]

theorem fst_le (h0 : 0 < h) (h2 : h < 2) (z : E × E) : ‖z.1‖ ≤ √(nq h z) := by
  obtain ⟨-, -, m0⟩ := ta_facts h0 h2
  refine Real.le_sqrt_of_sq_le ?_
  unfold nq; have : 0 ≤ (1 - h ^ 2 / 4) * ‖z.2‖ ^ 2 := by positivity
  linarith

/-- **`thm:unit-speed`(ii).** -/
theorem unit_speed (h0 : 0 < h) (h2 : h < 2) (c0 : 0 ≤ c) (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) (z0 : 0 ≤ ζ) : ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      [Nontrivial E] (Z P R : E →L[ℝ] E) (e : Dir E), Con h c s ζ Z P R →
      (∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Stat (Pc h c s P R e) (NN E) μ) ∧
      ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat (Pc h c s P R e) (NN E) μ →
        μ ≪ (volume : Measure E).prod volume ∧ Close h C μ ∧
        ∫⁻ z, ENNReal.ofReal ((‖z.2‖ / ta h - √(Module.finrank ℝ E)) ^ 2) ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨C₁, C10, sp⟩ := speed s0 cs
  obtain ⟨t0, t2, m0⟩ := ta_facts h0 h2
  have t1 := ta_one h0 h2
  obtain ⟨a0, a1⟩ := th_facts h0 h2 s0 cs z0
  obtain ⟨r, hr⟩ : ∃ r, r = √(th h s ζ) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr a0
  have r1 : r < 1 := by rw [hr]; exact (sqrt_lt' one_pos).mpr (by simpa using a1)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √r := ⟨_, rfl⟩
  have p0 : 0 < ρ := by rw [hρ]; exact sqrt_pos.mpr r0
  have p1 : ρ < 1 := by rw [hρ]; exact (sqrt_lt' one_pos).mpr (by simpa using r1)
  have p4 : ρ ^ 4 = th h s ζ := by
    rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hρ, sq_sqrt r0.le, hr, sq_sqrt a0.le]
  have r1' : 0 < 1 - r := by linarith
  have p1' : 0 < 1 - ρ := by linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 1 + 2 * ((1 + 2 / (1 - r)) * (1 + r⁻¹)) * C₁ / (1 - r) := ⟨_, rfl⟩
  have C20 : 0 < C₂ := by rw [hC₂]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + ρ * ((ta h ^ 2 + 1) * C₁ + 2 * (1 + C₂)) / (1 - ρ) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = C₁ + ta h ^ 2 * C₂ + K * ((1 + ta h) * (1 + ρ⁻¹)) := ⟨_, rfl⟩
  have b1 : 0 < ta h ^ 2 * C₂ := by positivity
  have b2 : 0 < K * ((1 + ta h) * (1 + ρ⁻¹)) := by positivity
  refine ⟨C, by rw [hC]; positivity, ?_⟩
  intro E _ _ _ _ _ _ Z P R e A
  refine ⟨SphereDirectionalExist.exists_law A e, fun μ pμ st => ?_⟩
  have aμ := ac A e st
  have hD : ∫⁻ z, ENNReal.ofReal (Dq h z.2) ∂μ ≤ ENNReal.ofReal C₁ := sp E h _ _ _ e μ A.par st aμ
  obtain ⟨n₀, hn⟩ := mean_square A e st C10.le hD
  rw [← hr, ← hC₂] at hn
  obtain ⟨n, hnn, sg⟩ := single A e st C10.le hD C20.le hn p0 p1 p4
  rw [← hK] at sg
  obtain ⟨pl, l1, l2⟩ := lam_marg A e st n
  have n0 : ∀ z : E × E, 0 ≤ nq h z := nq_nonneg m0.le
  have vol : Pi0 E h ≪ (volume : Measure E).prod volume := by
    refine RadialFreq.absCont.prod ?_
    refine AbsolutelyContinuous.mk fun B mB hB => ?_
    rw [Measure.map_apply (by fun_prop) mB]
    have := RadialFreq.absCont (null_scale t0.ne' (0 : E) hB)
    simp only [zero_add] at this
    exact this
  refine ⟨aμ.trans vol, ⟨lam h c s P R e μ n, pl, l1, l2, ?_, fun a => ?_⟩, ?_⟩
  · have mn : Measurable fun p : (E × E) × (E × E) => ENNReal.ofReal (nq h (p.1 - p.2)) :=
      ENNReal.measurable_ofReal.comp ((nq_meas h).comp (measurable_fst.sub measurable_snd))
    calc _ ≤ ∫⁻ p, ENNReal.ofReal (ta h ^ 2) * ENNReal.ofReal (nq h (p.1 - p.2)) ∂(lam h c s P R e μ n) := by
          refine lintegral_mono fun p => ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : ta h ^ 2 * nq h (p.1 - p.2) = ta h ^ 2 * ‖p.1.1 - p.2.1‖ ^ 2 +
              ta h ^ 2 * (1 - h ^ 2 / 4) * ‖p.1.2 - p.2.2‖ ^ 2 := by
            unfold nq; simp only [Prod.fst_sub, Prod.snd_sub]; ring
          rw [e1, t2]; nlinarith [sq_nonneg ‖p.1.1 - p.2.1‖]
      _ ≤ ENNReal.ofReal (ta h ^ 2) * ENNReal.ofReal C₂ := by
          rw [lintegral_const_mul _ mn]; exact mul_le_mul_right (hn n hnn) _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]; exact ENNReal.ofReal_le_ofReal (by rw [hC]; linarith)
  · have q1 := sg ((innerSL ℝ a).comp (ContinuousLinearMap.fst ℝ E E)) ‖a‖ ‖a‖ (norm_nonneg _) (norm_nonneg _)
      (fun z => (abs_real_inner_le_norm a z.1).trans (mul_le_mul_of_nonneg_left (fst_le h0 h2 z) (norm_nonneg _)))
      (fun z => (abs_real_inner_le_norm a _).trans (mul_le_mul_of_nonneg_left
        ((fst_le h0 h2 (T h c P z)).trans (sqrt_le_sqrt (T_nq A z))) (norm_nonneg _)))
    have q2 := sg ((innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ E E)) (ta h * ‖a‖) (ta h * ‖a‖) (by positivity) (by positivity)
      (fun z => (abs_real_inner_le_norm a z.2).trans (by
        have := mul_le_mul_of_nonneg_left (snd_le h0 h2 z) (norm_nonneg a); linarith))
      (fun z => (abs_real_inner_le_norm a (T h c P z).2).trans (by
        have h3 := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (T_nq A z)) t0.le
        have := mul_le_mul_of_nonneg_left ((snd_le h0 h2 (T h c P z)).trans h3) (norm_nonneg a); linarith))
    have m1 : Measurable fun p : (E × E) × (E × E) => ENNReal.ofReal |⟪a, p.1.1 - p.2.1⟫| := by fun_prop
    calc _ = ∫⁻ p, ENNReal.ofReal |⟪a, p.1.1 - p.2.1⟫| ∂(lam h c s P R e μ n) +
          ∫⁻ p, ENNReal.ofReal |⟪a, p.1.2 - p.2.2⟫| ∂(lam h c s P R e μ n) := by
          rw [← lintegral_add_left m1]
          exact lintegral_congr fun p => ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ _ := add_le_add q1 q2
      _ ≤ _ := by
          rw [← ENNReal.ofReal_add (by have := (rd_facts (E := E)).1; positivity) (by have := (rd_facts (E := E)).1; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : K / rd E * (‖a‖ + ρ⁻¹ * ‖a‖) + K / rd E * (ta h * ‖a‖ + ρ⁻¹ * (ta h * ‖a‖)) =
              K * ((1 + ta h) * (1 + ρ⁻¹)) * ‖a‖ / √(Module.finrank ℝ E) := by unfold rd; ring
          rw [e1]
          have : K * ((1 + ta h) * (1 + ρ⁻¹)) ≤ C := by rw [hC]; linarith
          gcongr
  · exact hD.trans (ENNReal.ofReal_le_ofReal (by rw [hC]; linarith))

/-! ### Consequences of the coupling -/

theorem sqrt_tri {a b C : ℝ} (b0 : 0 ≤ b) (C0 : 0 < C) (H : ∀ ε : ℝ, 0 < ε → a ≤ (1 + ε) * b + (1 + 1 / ε) * C) :
    √a ≤ √b + √C := by
  rw [sqrt_le_left (by positivity)]
  have sC : 0 < √C := sqrt_pos.mpr C0
  rcases b0.eq_or_lt with z | bp
  · rw [← z, sqrt_zero, zero_add, sq_sqrt C0.le]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := H (C / δ) (by positivity)
    rw [← z, mul_zero, zero_add] at this
    refine this.trans (le_of_eq ?_); field_simp
  · have sb : 0 < √b := sqrt_pos.mpr bp
    have := H (√C / √b) (by positivity)
    refine this.trans (le_of_eq ?_)
    have e1 := sq_sqrt b0
    have e2 := sq_sqrt C0.le
    have e3 : (1 + √C / √b) * b = b + √C * √b := by nth_rewrite 2 [← e1]; field_simp; nlinarith
    have e4 : (1 + 1 / (√C / √b)) * C = C + √b * √C := by nth_rewrite 2 [← e2]; field_simp; nlinarith
    rw [e3, e4]; nlinarith

/-- **The radius**: `|(E|x|²)^{1/2} - √D| ≤ √C`. -/
theorem radius {C : ℝ} (C0 : 0 < C) {μ : Measure (E × E)} [IsProbabilityMeasure μ] (H : Close h C μ) :
    Integrable (fun z : E × E => ‖z.1‖ ^ 2) μ ∧ |√(∫ z, ‖z.1‖ ^ 2 ∂μ) - √(Module.finrank ℝ E)| ≤ √C := by
  obtain ⟨κ, pκ, h1, h2, h3, -⟩ := H
  have n2 : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) := ChiMoments.integrable_norm 2
  have I2 : Integrable (fun z : E × E => ‖z.1‖ ^ 2) (Pi0 E h) := by
    have : IsProbabilityMeasure ((stdGaussian E).map fun x : E => ta h • x) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    exact n2.comp_fst _
  have v2 : ∫ z : E × E, ‖z.1‖ ^ 2 ∂Pi0 E h = Module.finrank ℝ E := by
    have : IsProbabilityMeasure ((stdGaussian E).map fun x : E => ta h • x) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    rw [Pi0, integral_fun_fst (f := fun x : E => ‖x‖ ^ 2)]; simp [SphereMoments.norm_moments.1]
  have J2 : Integrable (fun p : (E × E) × (E × E) => ‖p.2.1‖ ^ 2) κ := by
    rw [← h2] at I2; exact I2.comp_measurable measurable_snd
  have JD : Integrable (fun p : (E × E) × (E × E) => ‖p.1.1 - p.2.1‖ ^ 2) κ := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun p => sq_nonneg _)]
    refine lt_of_le_of_lt ((lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_).trans h3) ENNReal.ofReal_lt_top
    nlinarith [sq_nonneg ‖p.1.2 - p.2.2‖]
  have vD : ∫ p, ‖p.1.1 - p.2.1‖ ^ 2 ∂κ ≤ C := by
    rw [← ENNReal.ofReal_le_ofReal_iff C0.le, ofReal_integral_eq_lintegral_ofReal JD (.of_forall fun p => sq_nonneg _)]
    refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_).trans h3
    nlinarith [sq_nonneg ‖p.1.2 - p.2.2‖]
  have J1 : Integrable (fun p : (E × E) × (E × E) => ‖p.1.1‖ ^ 2) κ := by
    refine ((J2.const_mul 2).add (JD.const_mul 2)).mono' (by fun_prop) (.of_forall fun p => ?_)
    have := norm_sq_add_le one_pos p.2.1 (p.1.1 - p.2.1)
    rw [add_sub_cancel] at this
    rw [norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]; linarith
  have I1 : Integrable (fun z : E × E => ‖z.1‖ ^ 2) μ := by
    rw [← h1, integrable_map_measure (by fun_prop) (by fun_prop)]; exact J1
  refine ⟨I1, ?_⟩
  have w1 : ∫ z, ‖z.1‖ ^ 2 ∂μ = ∫ p, ‖p.1.1‖ ^ 2 ∂κ := by
    rw [← h1, integral_map (by fun_prop) (by fun_prop)]
  have w2 : ∫ p, ‖p.2.1‖ ^ 2 ∂κ = Module.finrank ℝ E := by
    rw [← v2, ← h2, integral_map (by fun_prop) (by fun_prop)]
  rw [w1, abs_le]
  constructor
  · have := sqrt_tri (a := ∫ p, ‖p.2.1‖ ^ 2 ∂κ) (b := ∫ p, ‖p.1.1‖ ^ 2 ∂κ)
        (C := C) (integral_nonneg fun p => sq_nonneg _) C0 fun ε e0 => by
      calc _ ≤ ∫ p, ((1 + ε) * ‖p.1.1‖ ^ 2 + (1 + 1 / ε) * ‖p.1.1 - p.2.1‖ ^ 2) ∂κ := by
            refine integral_mono J2 ((J1.const_mul _).add (JD.const_mul _)) fun p => ?_
            have := norm_sq_add_le e0 p.1.1 (-(p.1.1 - p.2.1))
            rwa [norm_neg, ← sub_eq_add_neg, sub_sub_cancel] at this
        _ ≤ _ := by
            rw [integral_add (J1.const_mul _) (JD.const_mul _), integral_const_mul, integral_const_mul]
            have : 0 ≤ 1 + 1 / ε := by positivity
            nlinarith
    rw [w2] at this; linarith
  · have := sqrt_tri (a := ∫ p, ‖p.1.1‖ ^ 2 ∂κ) (b := ∫ p, ‖p.2.1‖ ^ 2 ∂κ)
        (C := C) (integral_nonneg fun p => sq_nonneg _) C0 fun ε e0 => by
      calc _ ≤ ∫ p, ((1 + ε) * ‖p.2.1‖ ^ 2 + (1 + 1 / ε) * ‖p.1.1 - p.2.1‖ ^ 2) ∂κ := by
            refine integral_mono J1 ((J2.const_mul _).add (JD.const_mul _)) fun p => ?_
            have := norm_sq_add_le e0 p.2.1 (p.1.1 - p.2.1)
            rwa [add_sub_cancel] at this
        _ ≤ _ := by
            rw [integral_add (J2.const_mul _) (JD.const_mul _), integral_const_mul, integral_const_mul]
            have : 0 ≤ 1 + 1 / ε := by positivity
            nlinarith
    rw [w2] at this; linarith

/-- **Finitely many coordinates**: for `f` with `|f y - f y'| ≤ ∑ |yᵢ - y'ᵢ|` the mean of `f(⟪a₁, x⟫, …, ⟪a_k, x⟫)`
differs from its Gaussian value by at most `C ∑ |aᵢ| / √D`. For orthonormal `aᵢ` this bounds the Wasserstein distance of
the `k` coordinates from `N(0, I_k)` by `k C / √D`. -/
theorem marginal {C : ℝ} (C0 : 0 < C) {μ : Measure (E × E)} [IsProbabilityMeasure μ] (H : Close h C μ) {k : ℕ} (a : Fin k → E)
    {f : (Fin k → ℝ) → ℝ} (hf : ∀ y y', |f y - f y'| ≤ ∑ i, |y i - y' i|) :
    |∫ z, f (fun i => ⟪a i, z.1⟫) ∂μ - ∫ x, f (fun i => ⟪a i, x⟫) ∂stdGaussian E| ≤ C * (∑ i, ‖a i‖) / √(Module.finrank ℝ E) := by
  obtain ⟨κ, pκ, h1, h2, -, h4⟩ := H
  have pv : IsProbabilityMeasure ((stdGaussian E).map fun x : E => ta h • x) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have cf : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := k) fun y y' => ?_).continuous
    rw [Real.dist_eq]
    refine (hf y y').trans ?_
    calc _ ≤ ∑ _i : Fin k, dist y y' := Finset.sum_le_sum fun i _ => by rw [← Real.dist_eq]; exact dist_le_pi_dist y y' i
      _ = _ := by simp
  have mA : ∀ g : (E × E) × (E × E) → E, Measurable g → Measurable fun p => f (fun i => ⟪a i, g p⟫) := fun g mg =>
    cf.measurable.comp (measurable_pi_iff.mpr fun i => (measurable_const.inner mg))
  have mf : Measurable fun x : E => f (fun i => ⟪a i, x⟫) :=
    cf.measurable.comp (measurable_pi_iff.mpr fun i => (measurable_const.inner measurable_id))
  have mf1 : Measurable fun z : E × E => f (fun i => ⟪a i, z.1⟫) := mf.comp measurable_fst
  have J : ∀ i, Integrable (fun p : (E × E) × (E × E) => |⟪a i, p.1.1 - p.2.1⟫|) κ := fun i => by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun p => abs_nonneg _)]
    exact lt_of_le_of_lt ((lintegral_mono fun p => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (abs_nonneg _))).trans
        (h4 (a i)))
      ENNReal.ofReal_lt_top
  have vJ : ∀ i, ∫ p, |⟪a i, p.1.1 - p.2.1⟫| ∂κ ≤ C * ‖a i‖ / √(Module.finrank ℝ E) := fun i => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ofReal_integral_eq_lintegral_ofReal (J i) (.of_forall fun p => abs_nonneg _)]
    exact (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (abs_nonneg _))).trans (h4 (a i))
  have IG : Integrable (fun x : E => f (fun i => ⟪a i, x⟫)) (stdGaussian E) := by
    have i1 : ∀ i, Integrable (fun x : E => |⟪a i, x⟫|) (stdGaussian E) :=
        fun i => (NoiseLimit.gm (a i)).1.integrable (by norm_num) |>.abs
    refine ((integrable_const |f 0|).add (integrable_finsetSum Finset.univ fun i _ => i1 i)).mono' mf.aestronglyMeasurable
      (.of_forall fun x => ?_)
    have := hf (fun i => ⟪a i, x⟫) 0
    simp only [Pi.zero_apply, sub_zero] at this
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    have h5 := abs_sub_abs_le_abs_sub (f fun i => ⟪a i, x⟫) (f 0)
    linarith
  have I2 : Integrable (fun p : (E × E) × (E × E) => f (fun i => ⟪a i, p.2.1⟫)) κ := by
    have h5 : Integrable (fun z : E × E => f (fun i => ⟪a i, z.1⟫)) (Pi0 E h) := IG.comp_fst _
    rw [← h2] at h5; exact h5.comp_measurable measurable_snd
  have ID : Integrable (fun p : (E × E) × (E × E) => f (fun i => ⟪a i, p.1.1⟫) - f (fun i => ⟪a i, p.2.1⟫)) κ := by
    refine (integrable_finsetSum Finset.univ fun i _ => J i).mono'
        ((mA _ measurable_fst.fst).sub (mA _ measurable_snd.fst)).aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    refine (hf _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [inner_sub_right]
  have I1 : Integrable (fun p : (E × E) × (E × E) => f (fun i => ⟪a i, p.1.1⟫)) κ := by
    refine (ID.add I2).congr (.of_forall fun p => ?_); simp
  have w1 : ∫ z, f (fun i => ⟪a i, z.1⟫) ∂μ = ∫ p, f (fun i => ⟪a i, p.1.1⟫) ∂κ := by
    rw [← h1, integral_map measurable_fst.aemeasurable mf1.aestronglyMeasurable]
  have w2 : ∫ x, f (fun i => ⟪a i, x⟫) ∂stdGaussian E = ∫ p, f (fun i => ⟪a i, p.2.1⟫) ∂κ := by
    have h5 : ∫ z : E × E, f (fun i => ⟪a i, z.1⟫) ∂Pi0 E h = ∫ x, f (fun i => ⟪a i, x⟫) ∂stdGaussian E := by
      rw [Pi0, integral_fun_fst (f := fun x : E => f (fun i => ⟪a i, x⟫))]; simp
    rw [← h5, ← h2, integral_map measurable_snd.aemeasurable mf1.aestronglyMeasurable]
  rw [w1, w2, ← integral_sub I1 I2]
  calc _ ≤ ∫ p, |f (fun i => ⟪a i, p.1.1⟫) - f (fun i => ⟪a i, p.2.1⟫)| ∂κ := abs_integral_le_integral_abs
    _ ≤ ∫ p, ∑ i, |⟪a i, p.1.1 - p.2.1⟫| ∂κ := by
        refine integral_mono ID.abs (integrable_finsetSum Finset.univ fun i _ => J i) fun p => ?_
        refine (hf _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [inner_sub_right]
    _ = ∑ i, ∫ p, |⟪a i, p.1.1 - p.2.1⟫| ∂κ := integral_finsetSum _ fun i _ => J i
    _ ≤ ∑ i, C * ‖a i‖ / √(Module.finrank ℝ E) := Finset.sum_le_sum fun i _ => vJ i
    _ = _ := by rw [Finset.mul_sum, Finset.sum_div]

/-- The assumptions hold for every noise covariance `R²` with `h² ‖R‖² ≤ ζ`. -/
theorem con_exists (h0 : 0 < h) (h2 : h < 2) (c0 : 0 ≤ c) (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) (R : E →L[ℝ] E)
    (sy : ∀ a b, ⟪R a, b⟫ = ⟪a, R b⟫) (hR : h ^ 2 * ‖R‖ ^ 2 ≤ ζ) : ∃ P, Con h c s ζ (h ^ 2 • R.comp R) P R := by
  obtain ⟨P, D⟩ := Damp.exists (h ^ 2 • R.comp R)
    (fun x y => by
      change ⟪h ^ 2 • R (R x), y⟫ = ⟪x, h ^ 2 • R (R y)⟫
      rw [real_inner_smul_left, real_inner_smul_right, sy, sy])
    (fun x => by
      change 0 ≤ ⟪h ^ 2 • R (R x), x⟫
      rw [real_inner_smul_left, sy, real_inner_self_eq_norm_sq]; positivity)
  refine ⟨P, h0, h2, c0, s0, cs, D, sy, fun a => rfl, le_trans (by positivity) hR, fun x => ?_⟩
  change ‖h ^ 2 • R (R x)‖ ≤ ζ * ‖x‖
  rw [norm_smul, norm_of_nonneg (sq_nonneg h)]
  have h3 := (R.le_opNorm (R x)).trans (mul_le_mul_of_nonneg_left (R.le_opNorm x) (norm_nonneg _))
  calc _ ≤ h ^ 2 * (‖R‖ * (‖R‖ * ‖x‖)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg h)
    _ = h ^ 2 * ‖R‖ ^ 2 * ‖x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)

end RTS.SphereDirectional
