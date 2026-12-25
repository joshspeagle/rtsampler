import RTS.Optimality.LowerBound.RunScoreSecondMoment

/-!
# The van Trees inequality for a run (paper: `thm:info`)

Let the parameter `ε` have a prior density `q²` on `[-δ, δ]`, where `q` is continuously differentiable and vanishes at both ends. Its
Fisher information is `4 ∫ q'²`. For every function `m` with a continuous derivative and every function `T` of the start and of the first
`n` answers,
`(∫ m' q²)² ≤ (∫ q² E_ε (T - m(ε))² dε) (4 ∫ q'² + ∫ q² E_ε J dε)`, where `J` is the information of the answers (`Method.trees`).
The proof integrates by parts in `ε` for each fixed run and then uses the Cauchy-Schwarz inequality and `Method.second`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoOracle

open CostSequential CostOracle CostGaussian

/-- The square root `q` of a prior density on `[-δ, δ]`, with its derivative `q'`. -/
structure Root (δ : ℝ) (q q' : ℝ → ℝ) : Prop where
  d : ∀ ε, HasDerivAt q (q' ε) ε
  c : Continuous q'
  left : q (-δ) = 0
  right : q δ = 0

theorem Root.cont {δ : ℝ} {q q' : ℝ → ℝ} (h : Root δ q q') : Continuous q :=
  continuous_iff_continuousAt.mpr fun ε => (h.d ε).continuousAt

/-- The Cauchy-Schwarz inequality. -/
theorem cs {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  calc _ ≤ ((∫⁻ a, f a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, g a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

theorem enorm_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-- Integration by parts in the parameter for a fixed run. -/
theorem parts {δ : ℝ} (hδ : 0 ≤ δ) {q q' m m' : ℝ → ℝ} (hq : Root δ q q') (hm : ∀ ε, HasDerivAt m (m' ε) ε) (cm : Continuous m')
    (T S J : ℝ) : ∫ ε in Set.Icc (-δ) δ, m' ε * q ε ^ 2 * exp (ε * S - ε ^ 2 / 2 * J) =
      ∫ ε in Set.Icc (-δ) δ, ((T - m ε) * q ε) * (2 * q' ε + q ε * (S - ε * J)) * exp (ε * S - ε ^ 2 / 2 * J) := by
  have cq := hq.cont
  have cq' := hq.c
  have c0 : Continuous m := continuous_iff_continuousAt.mpr fun ε => (hm ε).continuousAt
  have dL : ∀ ε, HasDerivAt (fun ε => exp (ε * S - ε ^ 2 / 2 * J)) (exp (ε * S - ε ^ 2 / 2 * J) * (S - ε * J)) ε := fun ε => by
    have h1 : HasDerivAt (fun ε : ℝ => ε * S - ε ^ 2 / 2 * J) (S - ε * J) ε := by
      have a := (hasDerivAt_id ε).mul_const S
      have b := (((hasDerivAt_id ε).pow 2).div_const 2).mul_const J
      refine (a.sub b).congr_deriv ?_
      simp
    exact h1.exp
  have dF : ∀ ε, HasDerivAt (fun ε => (T - m ε) * q ε ^ 2 * exp (ε * S - ε ^ 2 / 2 * J))
      (((T - m ε) * q ε) * (2 * q' ε + q ε * (S - ε * J)) * exp (ε * S - ε ^ 2 / 2 * J) -
        m' ε * q ε ^ 2 * exp (ε * S - ε ^ 2 / 2 * J)) ε := fun ε => by
    refine ((((hm ε).const_sub T).mul ((hq.d ε).pow 2)).mul (dL ε)).congr_deriv ?_
    simp; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -δ) (b := δ) (fun ε _ => dF ε)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), hq.left, hq.right] at h
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_of_le (by linarith)]
  linear_combination -h

/-- The van Trees inequality for a family of laws with the likelihood ratios `exp (ε S - ε² J / 2)`. -/
theorem trees_family {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S J T : Ω → ℝ} (mS : Measurable S)
    (mJ : Measurable J) (mT : Measurable T) (one : ∀ ε : ℝ, ∫⁻ ω, ENNReal.ofReal (exp (ε * S ω - ε ^ 2 / 2 * J ω)) ∂P = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) {q q' m m' : ℝ → ℝ} (hq : Root δ q q') (hm : ∀ ε, HasDerivAt m (m' ε) ε) (cm : Continuous m') :
    ‖∫ ε in Set.Icc (-δ) δ, m' ε * q ε ^ 2‖ₑ ^ 2 ≤
      (∫⁻ ε in Set.Icc (-δ) δ, ∫⁻ ω, ENNReal.ofReal (((T ω - m ε) * q ε) ^ 2) *
        ENNReal.ofReal (exp (ε * S ω - ε ^ 2 / 2 * J ω)) ∂P) *
      ∫⁻ ε in Set.Icc (-δ) δ, ∫⁻ ω, ENNReal.ofReal ((2 * q' ε + q ε * (S ω - ε * J ω)) ^ 2) *
        ENNReal.ofReal (exp (ε * S ω - ε ^ 2 / 2 * J ω)) ∂P := by
  have cq := hq.cont
  have cq' := hq.c
  have c0 : Continuous m := continuous_iff_continuousAt.mpr fun ε => (hm ε).continuousAt
  obtain ⟨I, hI⟩ : ∃ I, I = (volume : Measure ℝ).restrict (Set.Icc (-δ) δ) := ⟨_, rfl⟩
  have fI : IsFiniteMeasure I := by rw [hI]; infer_instance
  have mm := c0.measurable
  have mq := cq.measurable
  have mq' := cq'.measurable
  have mm' := cm.measurable
  obtain ⟨L, hL⟩ : ∃ L : ℝ × Ω → ℝ, L = fun p => exp (p.1 * S p.2 - p.1 ^ 2 / 2 * J p.2) := ⟨_, rfl⟩
  have mL : Measurable L := by rw [hL]; fun_prop
  have L0 : ∀ p, 0 ≤ L p := fun p => by rw [hL]; exact (exp_pos _).le
  have eL : ∀ ε ω, exp (ε * S ω - ε ^ 2 / 2 * J ω) = L (ε, ω) := fun ε ω => by rw [hL]
  simp only [eL] at one ⊢
  have mL1 : ∀ ε, Measurable fun ω => L (ε, ω) := fun ε => by fun_prop
  have L1 : ∀ ε, ∫ ω, L (ε, ω) ∂P = 1 := fun ε => by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω => L0 _) (mL1 ε).aestronglyMeasurable, one, ENNReal.toReal_one]
  -- the two factors
  obtain ⟨g1, h1⟩ : ∃ g1 : ℝ × Ω → ℝ, g1 = fun p => (T p.2 - m p.1) * q p.1 := ⟨_, rfl⟩
  obtain ⟨g2, h2⟩ : ∃ g2 : ℝ × Ω → ℝ, g2 = fun p => 2 * q' p.1 + q p.1 * (S p.2 - p.1 * J p.2) := ⟨_, rfl⟩
  have m1 : Measurable g1 := by rw [h1]; fun_prop
  have m2 : Measurable g2 := by rw [h2]; fun_prop
  -- each run
  have path : ∀ ω, ‖∫ ε, m' ε * q ε ^ 2 * L (ε, ω) ∂I‖ₑ ≤
      ∫⁻ ε, ‖g1 (ε, ω)‖ₑ * ‖g2 (ε, ω)‖ₑ * ENNReal.ofReal (L (ε, ω)) ∂I := fun ω => by
    have h := parts hδ hq hm cm (T ω) (S ω) (J ω)
    rw [← hI] at h
    simp only [eL] at h
    rw [h]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun ε => ?_))
    rw [enorm_mul, enorm_mul, h1, h2, Real.enorm_eq_ofReal (L0 _)]
  -- the mean over the runs
  have ig : Integrable (fun p : Ω × ℝ => m' p.2 * q p.2 ^ 2 * L (p.2, p.1)) (P.prod I) := by
    refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ (by fun_prop)]
    have e : ∀ ε, ∫⁻ ω, ‖m' ε * q ε ^ 2 * L (ε, ω)‖ₑ ∂P = ‖m' ε * q ε ^ 2‖ₑ := fun ε => by
      have a : ∀ ω, ‖m' ε * q ε ^ 2 * L (ε, ω)‖ₑ = ‖m' ε * q ε ^ 2‖ₑ * ENNReal.ofReal (L (ε, ω)) := fun ω => by
        rw [enorm_mul, Real.enorm_eq_ofReal (L0 _)]
      simp only [a]
      rw [lintegral_const_mul _ (mL1 ε).ennreal_ofReal, one, mul_one]
    simp only [e]
    have c : Integrable (fun ε => m' ε * q ε ^ 2) I := by
      rw [hI]; exact (by fun_prop : Continuous fun ε => m' ε * q ε ^ 2).continuousOn.integrableOn_Icc
    exact c.2
  have mean : ∫ ε, m' ε * q ε ^ 2 ∂I = ∫ ω, ∫ ε, m' ε * q ε ^ 2 * L (ε, ω) ∂I ∂P := by
    rw [integral_integral_swap (f := fun ω ε => m' ε * q ε ^ 2 * L (ε, ω)) ig]
    refine integral_congr_ae (.of_forall fun ε => ?_)
    beta_reduce
    rw [integral_const_mul, L1, mul_one]
  have f1 : Measurable fun p : ℝ × Ω => ‖g1 p‖ₑ * ENNReal.ofReal √(L p) := by fun_prop
  have f2 : Measurable fun p : ℝ × Ω => ‖g2 p‖ₑ * ENNReal.ofReal √(L p) := by fun_prop
  rw [← hI]
  calc ‖∫ ε, m' ε * q ε ^ 2 ∂I‖ₑ ^ 2
      ≤ (∫⁻ ω, ∫⁻ ε, ‖g1 (ε, ω)‖ₑ * ‖g2 (ε, ω)‖ₑ * ENNReal.ofReal (L (ε, ω)) ∂I ∂P) ^ 2 := by
        rw [mean]
        gcongr
        exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono path)
    _ = (∫⁻ p, (‖g1 p‖ₑ * ENNReal.ofReal √(L p)) * (‖g2 p‖ₑ * ENNReal.ofReal √(L p)) ∂I.prod P) ^ 2 := by
        rw [lintegral_prod_symm (fun p : ℝ × Ω => (‖g1 p‖ₑ * ENNReal.ofReal √(L p)) * (‖g2 p‖ₑ * ENNReal.ofReal √(L p)))
          (f1.mul f2).aemeasurable]
        congr 1
        refine lintegral_congr fun ω => lintegral_congr fun ε => ?_
        have s : ENNReal.ofReal (L (ε, ω)) = ENNReal.ofReal √(L (ε, ω)) * ENNReal.ofReal √(L (ε, ω)) := by
          rw [← ENNReal.ofReal_mul (sqrt_nonneg _), mul_self_sqrt (L0 _)]
        rw [s]; ring
    _ ≤ _ := cs _ f1.aemeasurable f2.aemeasurable
    _ = _ := by
        rw [lintegral_prod _ (f1.pow_const 2).aemeasurable, lintegral_prod _ (f2.pow_const 2).aemeasurable]
        congr 1
        · refine lintegral_congr fun ε => lintegral_congr fun ω => ?_
          rw [mul_pow, enorm_sq, ← ENNReal.ofReal_pow (sqrt_nonneg _), sq_sqrt (L0 _), h1]
        · refine lintegral_congr fun ε => lintegral_congr fun ω => ?_
          rw [mul_pow, enorm_sq, ← ENNReal.ofReal_pow (sqrt_nonneg _), sq_sqrt (L0 _), h2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Method
variable (M : Method E) (O : Family E)

/-- **The van Trees inequality for the first `n` answers.** The prior density of the parameter is `q²`, and `T` is any function of the
start and of the first `n` answers. -/
theorem trees {δ : ℝ} (hδ : 0 ≤ δ) {q q' m m' : ℝ → ℝ} (hq : Root δ q q') (hm : ∀ ε, HasDerivAt m (m' ε) ε) (cm : Continuous m')
    (n : ℕ) {T : M.W × (ℕ → E) → ℝ} (hT : Measurable T) :
    ‖∫ ε in Set.Icc (-δ) δ, m' ε * q ε ^ 2‖ₑ ^ 2 ≤
      (∫⁻ ε in Set.Icc (-δ) δ, ENNReal.ofReal (q ε ^ 2) * ∫⁻ ω, ENNReal.ofReal ((T (ω.1, M.hist O ε n ω) - m ε) ^ 2) ∂M.P) *
      ∫⁻ ε in Set.Icc (-δ) δ, (ENNReal.ofReal ((2 * q' ε) ^ 2) +
        ENNReal.ofReal (q ε ^ 2) * ∫⁻ ω, ENNReal.ofReal (M.gained O ε n ω) ∂M.P) := by
  have mh : Measurable fun ω : M.W × (ℕ → E) => M.hist O 0 n ω :=
    (M.measurable_hist O n).comp (f := fun ω : M.W × (ℕ → E) => ((0 : ℝ), ω)) (by fun_prop)
  have mT : Measurable fun ω : M.W × (ℕ → E) => T (ω.1, M.hist O 0 n ω) := hT.comp (measurable_fst.prodMk mh)
  have mJ : Measurable fun ω : M.W × (ℕ → E) => M.gained O 0 n ω :=
    (M.measurable_gained O n).comp (f := fun ω : M.W × (ℕ → E) => ((0 : ℝ), ω)) (by fun_prop)
  have h := trees_family (P := M.P) (M.measurable_score O n) mJ mT (fun ε => M.ratio_one O ε n) hδ hq hm cm
  refine h.trans (le_of_eq ?_)
  congr 1
  · refine lintegral_congr fun ε => ?_
    have k := M.law O ε n (F := fun x => ENNReal.ofReal (((T x - m ε) * q ε) ^ 2)) (by fun_prop)
    refine k.symm.trans ?_
    have mT1 : Measurable fun ω : M.W × (ℕ → E) => T (ω.1, M.hist O ε n ω) :=
      hT.comp (measurable_fst.prodMk ((M.measurable_hist O n).comp (f := fun ω : M.W × (ℕ → E) => (ε, ω)) (by fun_prop)))
    rw [← lintegral_const_mul _ ((mT1.sub_const _).pow_const 2).ennreal_ofReal]
    refine lintegral_congr fun ω => ?_
    rw [mul_pow, mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
  · exact lintegral_congr fun ε => M.second O ε (2 * q' ε) (q ε) n

end Method

end RTS.InfoOracle
