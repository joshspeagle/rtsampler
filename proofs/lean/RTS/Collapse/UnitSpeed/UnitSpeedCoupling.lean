import RTS.Collapse.UnitSpeed.UnitSpeedPair

/-!
# The coupling in mean square and in single directions (finite step, `thm:unit-speed`)

`mean_square`: after enough steps the coupled difference of position and velocity has a mean square that is bounded by a constant.
`single`: a fixed linear function of the difference is of order `1/√D` in mean.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.SphereDirectionalCoupling

open Sampler ProductStart GaussOp MidpointLaw CoordPath SphereDirectionalStep SphereDirectionalLinear SphereDirectionalAC
  SphereDirectionalPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {h c s ζ : ℝ} {Z P R : E →L[ℝ] E}

theorem nq_meas (h : ℝ) : Measurable (nq h : E × E → ℝ) := by unfold nq; fun_prop

theorem V_meas (h c s ζ : ℝ) (P : E →L[ℝ] E) : Measurable (V h c s ζ P) :=
  (nq_meas h).add (((nq_meas h).comp (T h c P).continuous.measurable).const_mul _)

theorem Dq_meas (h : ℝ) : Measurable (Dq h : E → ℝ) := by unfold Dq; fun_prop

theorem Dq_nonneg (h : ℝ) (v : E) : 0 ≤ Dq h v := by unfold Dq; positivity

/-- The coupled law after `n` steps. -/
noncomputable def lam (h c s : ℝ) (P R : E →L[ℝ] E) (e : Dir E) (μ : Measure (E × E)) (n : ℕ) : Measure ((E × E) × (E × E)) :=
  (law (both (Pc h c s P R e) (Pg h c s P R)) (NN E))^[n] (μ.prod (Pi0 E h))

theorem lam_marg (A : Con h c s ζ Z P R) (e : Dir E) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (Pc h c s P R e) (NN E) μ) (n : ℕ) : IsProbabilityMeasure (lam h c s P R e μ n) ∧
      (lam h c s P R e μ n).map Prod.fst = μ ∧ (lam h c s P R e μ n).map Prod.snd = Pi0 E h :=
  marg (Ph_meas A.par e) (Pg_meas A) st (Pg_stat A) n

theorem lam_fst (A : Con h c s ζ Z P R) (e : Dir E) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (Pc h c s P R e) (NN E) μ) (n : ℕ) {f : E × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p.1 ∂lam h c s P R e μ n = ∫⁻ z, f z ∂μ := by
  obtain ⟨-, a, -⟩ := lam_marg A e st n
  have := lintegral_map (μ := lam h c s P R e μ n) hf measurable_fst
  rw [a] at this; exact this.symm

theorem lam_snd (A : Con h c s ζ Z P R) (e : Dir E) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (Pc h c s P R e) (NN E) μ) (n : ℕ) {f : E × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p.2 ∂lam h c s P R e μ n = ∫⁻ z, f z ∂Pi0 E h := by
  obtain ⟨-, -, a⟩ := lam_marg A e st n
  have := lintegral_map (μ := lam h c s P R e μ n) hf measurable_snd
  rw [a] at this; exact this.symm

theorem lam_succ (A : Con h c s ζ Z P R) (e : Dir E) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (Pc h c s P R e) (NN E) μ) (n : ℕ) {f : (E × E) × (E × E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂lam h c s P R e μ (n + 1) =
        ∫⁻ p, ∫⁻ ω, f (both (Pc h c s P R e) (Pg h c s P R) (p, ω)) ∂NN E ∂lam h c s P R e μ n := by
  have := (lam_marg A e st n).1
  unfold lam at this ⊢
  rw [Function.iterate_succ_apply', lint_law (both_meas (Ph_meas A.par e) (Pg_meas A)) hf]
  rfl

/-! ### Moments at the start -/

theorem pi_sq (h : ℝ) (b : E) : ∫⁻ z : E × E, ENNReal.ofReal (⟪b, z.2⟫ ^ 2) ∂Pi0 E h = ENNReal.ofReal (ta h ^ 2 * ‖b‖ ^ 2) := by
  have m1 : Measurable fun z : E × E => ENNReal.ofReal (⟪b, z.2⟫ ^ 2) := by fun_prop
  have m2 : Measurable fun x : E => ENNReal.ofReal (⟪b, x⟫ ^ 2) := by fun_prop
  have ms : Measurable fun x : E => ta h • x := by fun_prop
  have l := lintegral_map (μ := stdGaussian E) m2 ms
  rw [Pi0, lintegral_prod _ m1.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [l]
  have e1 : ∀ x : E, ENNReal.ofReal (⟪b, ta h • x⟫ ^ 2) = ENNReal.ofReal (ta h ^ 2) * ENNReal.ofReal (⟪x, b⟫ ^ 2) := fun x => by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), real_inner_smul_right, real_inner_comm]; congr 1; ring
  have i : Integrable (fun x : E => ⟪x, b⟫ ^ 2) (stdGaussian E) := by
    have := (NoiseLimit.gm b).1.integrable_sq
    refine this.congr (.of_forall fun x => ?_)
    simp only [real_inner_comm]
  simp only [e1]
  rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => sq_nonneg _),
    SphereMoments.gauss_sq, ← ENNReal.ofReal_mul (sq_nonneg _)]

theorem pi_nq (h0 : 0 < h) (h2 : h < 2) : ∫⁻ z : E × E, ENNReal.ofReal (nq h z) ∂Pi0 E h ≠ ∞ := by
  have n2 : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) := ChiMoments.integrable_norm 2
  have i1 : Integrable (fun z : E × E => ‖z.1‖ ^ 2) (Pi0 E h) := n2.comp_fst _
  have j : Integrable (fun x : E => ‖x‖ ^ 2) ((stdGaussian E).map fun x => ta h • x) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    refine (n2.const_mul (ta h ^ 2)).congr (.of_forall fun x => ?_)
    simp only [Function.comp_apply]; rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
  have i2 : Integrable (fun z : E × E => ‖z.2‖ ^ 2) (Pi0 E h) := j.comp_snd _
  have i : Integrable (nq h : E × E → ℝ) (Pi0 E h) := i1.add (i2.const_mul _)
  exact i.lintegral_lt_top.ne

/-- The energy has a mean under every stationary law. -/
theorem mu_nq [Nontrivial E] (A : Con h c s ζ Z P R) (e : Dir E) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (Pc h c s P R e) (NN E) μ) (hD : ∫⁻ z, ENNReal.ofReal (Dq h z.2) ∂μ ≠ ∞) :
    ∫⁻ z, ENNReal.ofReal (nq h z) ∂μ ≠ ∞ := by
  obtain ⟨t0, t2, m0⟩ := ta_facts A.h0 A.h2
  have mD := Dq_meas (E := E) h
  have pt : ∀ z : E × E, ENNReal.ofReal (nq h z) ≤ ENNReal.ofReal (‖z.1‖ ^ 2) + (ENNReal.ofReal 2 * ENNReal.ofReal (Dq h z.2) +
      ENNReal.ofReal (2 * rd E ^ 2)) := fun z => by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by have := Dq_nonneg h z.2; positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by have := Dq_nonneg h z.2; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold nq Dq
    have e1 : (1 - h ^ 2 / 4) * ‖z.2‖ ^ 2 = (‖z.2‖ / ta h) ^ 2 := by
      have : ‖z.2‖ = ta h * (‖z.2‖ / ta h) := by field_simp
      calc _ = (1 - h ^ 2 / 4) * (ta h * (‖z.2‖ / ta h)) ^ 2 := by rw [← this]
        _ = ta h ^ 2 * (1 - h ^ 2 / 4) * (‖z.2‖ / ta h) ^ 2 := by ring
        _ = _ := by rw [t2, one_mul]
    rw [e1]
    nlinarith [sq_nonneg (‖z.2‖ / ta h - 2 * rd E)]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono pt)
  rw [lintegral_add_left (by fun_prop), lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop)]
  refine ENNReal.add_ne_top.mpr ⟨x_moment A e st, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD, ?_⟩⟩
  rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top

theorem nq_sub_le (h0 : 0 < h) (h2 : h < 2) (a b : E × E) : nq h (a - b) ≤ 2 * nq h a + 2 * nq h b := by
  have := nq_add_le (ta_facts h0 h2).2.2.le one_pos a ((-1 : ℝ) • b)
  rw [nq_smul] at this
  have e : a + (-1 : ℝ) • b = a - b := by module
  rw [e] at this; linarith

/-- The energy of the difference has a mean at the start. -/
theorem start_nq [Nontrivial E] (A : Con h c s ζ Z P R) (e : Dir E) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (Pc h c s P R e) (NN E) μ) (hD : ∫⁻ z, ENNReal.ofReal (Dq h z.2) ∂μ ≠ ∞) :
    ∫⁻ p, ENNReal.ofReal (nq h (p.1 - p.2)) ∂lam h c s P R e μ 0 ≠ ∞ := by
  obtain ⟨-, -, m0⟩ := ta_facts A.h0 A.h2
  have mn := nq_meas (E := E) h
  have pt : ∀ p : (E × E) × (E × E), ENNReal.ofReal (nq h (p.1 - p.2)) ≤ ENNReal.ofReal 2 * ENNReal.ofReal (nq h p.1) +
      ENNReal.ofReal 2 * ENNReal.ofReal (nq h p.2) := fun p => by
    have a := nq_nonneg m0.le p.1; have b := nq_nonneg m0.le p.2
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (nq_sub_le A.h0 A.h2 _ _)
  have q1 := lam_fst A e st 0 (f := fun z => ENNReal.ofReal 2 * ENNReal.ofReal (nq h z)) (by fun_prop)
  have q2 := lam_snd A e st 0 (f := fun z => ENNReal.ofReal 2 * ENNReal.ofReal (nq h z)) (by fun_prop)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono pt)
  rw [lintegral_add_left (by fun_prop), q1, q2, lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mu_nq A e st hD),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (pi_nq A.h0 A.h2)⟩

/-- **The difference in mean square.** -/
theorem mean_square [Nontrivial E] (A : Con h c s ζ Z P R) (e : Dir E) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (Pc h c s P R e) (NN E) μ) {C₁ : ℝ} (C0 : 0 ≤ C₁) (hD : ∫⁻ z, ENNReal.ofReal (Dq h z.2) ∂μ ≤ ENNReal.ofReal C₁) :
    ∃ n₀, ∀ n ≥ n₀, ∫⁻ p, ENNReal.ofReal (nq h (p.1 - p.2)) ∂lam h c s P R e μ n ≤ ENNReal.ofReal
      (1 + 2 * ((1 + 2 / (1 - √(th h s ζ))) * (1 + (√(th h s ζ))⁻¹)) * C₁ / (1 - √(th h s ζ))) := by
  obtain ⟨ρ, B, r0, r1, B0, eρ, eB, H⟩ := V_drift A
  obtain ⟨-, -, m0⟩ := ta_facts A.h0 A.h2
  have mV := V_meas h c s ζ P
  have mD := Dq_meas (E := E) h
  have hDf : ∫⁻ z, ENNReal.ofReal (Dq h z.2) ∂μ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD
  have v0 : ∀ z, 0 ≤ V h c s ζ P z := fun z => (nq_nonneg m0.le _).trans (V_bounds A.D A.h0 A.h2 A.s0 A.cs z).1
  let a : ℕ → ℝ≥0∞ := fun n => ∫⁻ p, ENNReal.ofReal (V h c s ζ P (p.1 - p.2)) ∂lam h c s P R e μ n
  have mW : Measurable fun p : (E × E) × (E × E) => ENNReal.ofReal (V h c s ζ P (p.1 - p.2)) :=
    ENNReal.measurable_ofReal.comp (mV.comp (measurable_fst.sub measurable_snd))
  have step : ∀ n, a (n + 1) ≤ ENNReal.ofReal ρ * a n + ENNReal.ofReal (B * C₁) := fun n => by
    have q := lam_fst A e st n (f := fun z => ENNReal.ofReal B * ENNReal.ofReal (Dq h z.2)) (by fun_prop)
    have l : a (n + 1) ≤ ∫⁻ p, (ENNReal.ofReal ρ * ENNReal.ofReal (V h c s ζ P (p.1 - p.2)) +
        ENNReal.ofReal B * ENNReal.ofReal (Dq h p.1.2)) ∂(lam h c s P R e μ n) := by
      refine (lam_succ A e st n mW).trans_le (lintegral_mono fun p => ?_)
      refine Op_le (Φ := both (Pc h c s P R e) (Pg h c s P R))
          (f := fun p => ENNReal.ofReal (V h c s ζ P (p.1 - p.2))) fun ω => ?_
      rw [← ENNReal.ofReal_mul r0, ← ENNReal.ofReal_mul B0,
        ← ENNReal.ofReal_add (mul_nonneg r0 (v0 _)) (mul_nonneg B0 (Dq_nonneg _ _))]
      exact ENNReal.ofReal_le_ofReal (H e p ω)
    refine l.trans ?_
    rw [lintegral_add_left (mW.const_mul _), q, lintegral_const_mul _ mW, lintegral_const_mul _ (by fun_prop),
      ENNReal.ofReal_mul B0]
    exact add_le_add_right (mul_le_mul_right hD _) _
  have a0 : a 0 ≠ ∞ := by
    have k0 : 0 ≤ 1 + (√(th h s ζ))⁻¹ := by positivity
    refine ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (a := ENNReal.ofReal (1 + (√(th h s ζ))⁻¹)) ENNReal.ofReal_ne_top (start_nq A e st hDf)) ?_
    have mn : Measurable fun p : (E × E) × (E × E) => ENNReal.ofReal (nq h (p.1 - p.2)) :=
      ENNReal.measurable_ofReal.comp ((nq_meas h).comp (measurable_fst.sub measurable_snd))
    rw [← lintegral_const_mul _ mn]
    refine lintegral_mono fun p => ?_
    rw [← ENNReal.ofReal_mul k0]
    exact ENNReal.ofReal_le_ofReal (V_bounds A.D A.h0 A.h2 A.s0 A.cs _).2
  obtain ⟨n₀, hn⟩ := forget r0 r1 one_pos a0
  refine ⟨n₀, fun n hn' => ?_⟩
  have ρ0 : 0 < 1 - ρ := by linarith
  have b1 : ∫⁻ p, ENNReal.ofReal (nq h (p.1 - p.2)) ∂(lam h c s P R e μ n) ≤ a n :=
    lintegral_mono fun p => ENNReal.ofReal_le_ofReal (V_bounds A.D A.h0 A.h2 A.s0 A.cs _).1
  have b2 := (recur r0 r1 (mul_nonneg B0 C0) step n).trans (add_le_add_left (hn n hn') _)
  refine (b1.trans b2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add zero_le_one (by positivity), ← eB]
  congr 2
  have e1 : 1 - ρ = (1 - √(th h s ζ)) / 2 := by rw [eρ]; ring
  have e2 : 1 - √(th h s ζ) ≠ 0 := fun h0 => by rw [e1, h0] at ρ0; norm_num at ρ0
  rw [e1]
  field_simp

end RTS.SphereDirectionalCoupling
