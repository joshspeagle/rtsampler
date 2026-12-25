import RTS.Directional.Harris.HarrisExplicitRate

/-!
# The bias of a stationary law from the adjoint of the kernel (paper: `lem:gc-identity`, `thm:gauss-clean`)

`T` is a kernel with geometric decay of means towards its stationary law `μ`, and `w` is the density of `π T` with respect to a reference
law `π`. The sum `pot` of the decaying means solves the Poisson equation of `T`. Its pairing with `w - 1` is the bias of `μ`. If
`w - 1 = κ q + small` and `q = a - P a`, the bias is `κ ∫ a f dπ` up to two terms that contain only `w - 1 - κ q` and the difference
between the adjoint of `T` and `P` on the function `a`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace RTS.BiasAbstract

open BiasHarris StepBias

variable {X : Type*} [MeasurableSpace X]

/-- Geometric decay of the means of functions bounded by `V`, towards the stationary law `μ`. -/
structure Erg (T : Kernel X X) (V : X → ℝ) (C ρ M : ℝ) (μ : Measure X) : Prop where
  prob : IsProbabilityMeasure μ
  stat : T ∘ₘ μ = μ
  uniq : ∀ μ' : Measure X, IsProbabilityMeasure μ' → T ∘ₘ μ' = μ' → μ' = μ
  int : Integrable V μ
  mom : ∫ y, V y ∂μ ≤ M
  C0 : 0 < C
  r0 : 0 < ρ
  r1 : ρ < 1
  dec : ∀ f : X → ℝ, Measurable f → (∀ z, |f z| ≤ V z) → ∀ n z, |∫ y, f y ∂(T ^ n) z - ∫ y, f y ∂μ| ≤ C * ρ ^ n * V z

/-- `BiasHarris.ergodic` in the form used here. -/
theorem erg_of [Nonempty X] {lam K R ε : ℝ} (l0 : 0 ≤ lam) (l1 : lam < 1) (K0 : 0 < K) (ε0 : 0 < ε) {n₀ : ℕ} (hn : 1 ≤ n₀)
    (hR : 4 * (K / (1 - lam)) / (1 - lam) + 1 ≤ R) :
    ∃ C ρ : ℝ, ∀ (T : Kernel X X) [IsMarkovKernel T] (V : X → ℝ), Drift T V lam K →
      (∃ η : Measure X, ENNReal.ofReal ε ≤ η Set.univ ∧ ∀ z, V z ≤ R → η ≤ (T ^ n₀) z) → ∃ μ, Erg T V C ρ (K / (1 - lam)) μ := by
  obtain ⟨C, ρ, C0, r0, r1, h⟩ := ergodic (X := X) l0 l1 K0 ε0 hn hR
  have l2 : 0 < 1 - lam := by linarith
  refine ⟨C, ρ, fun T _ V D hη => ?_⟩
  obtain ⟨μ, pμ, st, un, mo, de⟩ := h T V D hη
  have V0 : ∀ z, 0 ≤ V z := fun z => zero_le_one.trans (D.one z)
  have iV : Integrable V μ := ⟨D.meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall V0)).mpr (mo.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨μ, pμ, st, un, iV, ?_, C0, r0, r1, de⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall V0) D.meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) mo

variable {T : Kernel X X} [IsMarkovKernel T] {V : X → ℝ} {lam K C ρ M : ℝ} {μ : Measure X}

/-- The sum of the decaying means. -/
noncomputable def pot (T : Kernel X X) (μ : Measure X) (f : X → ℝ) (z : X) : ℝ := ∑' n : ℕ, (∫ y, f y ∂(T ^ n) z - ∫ y, f y ∂μ)

theorem Erg.summ (E : Erg T V C ρ M μ) {f : X → ℝ} (mf : Measurable f) (hf : ∀ z, |f z| ≤ V z) (z : X) :
    Summable fun n : ℕ => ∫ y, f y ∂(T ^ n) z - ∫ y, f y ∂μ := by
  refine Summable.of_norm_bounded (g := fun n => C * ρ ^ n * V z) ?_ fun n => E.dec f mf hf n z
  exact ((summable_geometric_of_lt_one E.r0.le E.r1).mul_left C).mul_right (V z)

theorem Erg.pot_meas (E : Erg T V C ρ M μ) {f : X → ℝ} (mf : Measurable f) (hf : ∀ z, |f z| ≤ V z) : Measurable (pot T μ f) := by
  refine measurable_of_tendsto_metrizable (f := fun N z => ∑ n ∈ range N, (∫ y, f y ∂(T ^ n) z - ∫ y, f y ∂μ)) (fun N => ?_) ?_
  · exact Finset.measurable_fun_sum _ fun n _ => ((mf.stronglyMeasurable.integral_kernel).measurable).sub_const _
  · exact tendsto_pi_nhds.mpr fun z => (E.summ mf hf z).hasSum.tendsto_sum_nat

theorem Erg.pot_le (E : Erg T V C ρ M μ) {f : X → ℝ} (mf : Measurable f) (hf : ∀ z, |f z| ≤ V z) (z : X) :
    |pot T μ f z| ≤ C / (1 - ρ) * V z := by
  have s : HasSum (fun n => C * ρ ^ n * V z) (C / (1 - ρ) * V z) := by
    have := ((hasSum_geometric_of_lt_one E.r0.le E.r1).mul_left C).mul_right (V z)
    rwa [div_eq_mul_inv]
  exact tsum_of_norm_bounded (f := fun n : ℕ => ∫ y, f y ∂(T ^ n) z - ∫ y, f y ∂μ) s fun n => E.dec f mf hf n z

/-- The Poisson equation of the kernel. -/
theorem Erg.poisson (E : Erg T V C ρ M μ) (D : Drift T V lam K) {f : X → ℝ} (mf : Measurable f) (hf : ∀ z, |f z| ≤ V z) (z : X) :
    pot T μ f z - ∫ y, pot T μ f y ∂T z = f z - ∫ y, f y ∂μ := by
  have hf1 : ∀ z, |f z| ≤ 1 * V z := fun z => by rw [one_mul]; exact hf z
  have T1 : T ^ 1 = T := pow_one T
  have iV : Integrable V (T z) := by have := (D.int 1 z).1; rwa [T1] at this
  let F : ℕ → X → ℝ := fun n x => ∫ y, f y ∂(T ^ n) x - ∫ y, f y ∂μ
  have mF : ∀ n, Measurable (F n) := fun n => ((mf.stronglyMeasurable.integral_kernel).measurable).sub_const _
  have iF : ∀ n, Integrable (F n) (T z) := fun n =>
    (iV.const_mul (C * ρ ^ n)).mono' (mF n).aestronglyMeasurable (.of_forall fun x => E.dec f mf hf n x)
  have sF : Summable fun n => ∫ x, ‖F n x‖ ∂T z := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_)
      ((((summable_geometric_of_lt_one E.r0.le E.r1).mul_left C).mul_right (∫ x, V x ∂T z)))
    rw [← integral_const_mul]
    exact integral_mono (iF n).norm (iV.const_mul _) fun x => E.dec f mf hf n x
  have e1 : ∫ y, pot T μ f y ∂T z = ∑' n, ∫ x, F n x ∂T z := (integral_tsum_of_summable_integral_norm iF sF).symm
  have e2 : ∀ n, ∫ x, F n x ∂T z = F (n + 1) z := fun n => by
    have i : Integrable f ((T ^ n : Kernel X X) ∘ₘ T z) := by rw [← BiasHarris.pow_apply]; exact (D.fint mf hf1 _ z).1
    obtain ⟨i1, i2⟩ := comp_int (k := T ^ n) (μ := T z) i
    simp only [F]
    rw [integral_sub i1 (integrable_const _), ← i2, ← BiasHarris.pow_apply]; simp
  rw [e1]
  simp only [e2]
  have h0 := (E.summ mf hf z).tsum_eq_zero_add
  have e0 : ∫ y, f y ∂(T ^ 0) z = f z := by
    have : (T ^ 0) z = Measure.dirac z := Kernel.id_apply z
    rw [this, integral_dirac' _ _ mf.stronglyMeasurable]
  change ∑' n, F n z - ∑' n, F (n + 1) z = _
  change ∑' n, F n z = F 0 z + ∑' n, F (n + 1) z at h0
  rw [h0]
  simp only [F, e0]; ring

/-- The bias identity and its bound (paper: `lem:gc-identity`). `w` is the density of `π T`, `a'` the adjoint of `T` on `a`, and `b = P a`. -/
theorem Erg.bias (E : Erg T V C ρ M μ) (D : Drift T V lam K) {pr : Measure X} [IsProbabilityMeasure pr] (iV : Integrable V pr)
    {w a a' b q : X → ℝ} {κ : ℝ} (κ0 : 0 ≤ κ)
    (hw : ∀ G : X → ℝ, Measurable G → (∃ B, ∀ z, |G z| ≤ B * V z) → Integrable (fun z => w z * G z) pr ∧
      ∫ z, ∫ y, G y ∂T z ∂pr = ∫ z, w z * G z ∂pr)
    (ha : ∀ G : X → ℝ, Measurable G → (∃ B, ∀ z, |G z| ≤ B * V z) → Integrable (fun z => a z * ∫ y, G y ∂T z) pr ∧
      Integrable (fun z => a' z * G z) pr ∧ ∫ z, a z * ∫ y, G y ∂T z ∂pr = ∫ z, a' z * G z ∂pr)
    (hq : ∀ z, a z - b z = q z) (a0 : ∫ z, a z ∂pr = 0) (ma : Measurable a) (mw : Measurable w) (ma' : Measurable a') (mb : Measurable b)
    (iw : Integrable (fun z => |w z - 1 - κ * q z| * V z) pr) (ia : Integrable (fun z => |a z| * V z) pr)
    (ib : Integrable (fun z => |a' z - b z| * V z) pr) {f : X → ℝ} (mf : Measurable f) (hf : ∀ z, |f z| ≤ V z) :
    |∫ y, f y ∂μ - ∫ y, f y ∂pr - κ * ∫ z, a z * f z ∂pr| ≤
      C / (1 - ρ) * (∫ z, |w z - 1 - κ * q z| * V z ∂pr + κ * ∫ z, |a' z - b z| * V z ∂pr) := by
  obtain ⟨G, hG⟩ : ∃ G, G = pot T μ f := ⟨_, rfl⟩
  have mG : Measurable G := hG ▸ E.pot_meas mf hf
  have bG : ∀ z, |G z| ≤ C / (1 - ρ) * V z := hG ▸ E.pot_le mf hf
  have pG : ∀ z, G z - ∫ y, G y ∂T z = f z - ∫ y, f y ∂μ := hG ▸ E.poisson D mf hf
  have V0 : ∀ z, 0 ≤ V z := fun z => zero_le_one.trans (D.one z)
  have C1 : 0 ≤ C / (1 - ρ) := div_nonneg E.C0.le (by linarith [E.r1])
  have if' : Integrable f pr := iV.mono' mf.aestronglyMeasurable (.of_forall hf)
  have iG : Integrable G pr := (iV.const_mul _).mono' mG.aestronglyMeasurable (.of_forall bG)
  have ia1 : Integrable a pr := by
    refine ia.mono' ma.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]; exact le_mul_of_one_le_right (abs_nonneg _) (D.one z)
  obtain ⟨w1, w2⟩ := hw G mG ⟨_, bG⟩
  obtain ⟨a1, a2, a3⟩ := ha G mG ⟨_, bG⟩
  have iaf : Integrable (fun z => a z * f z) pr := by
    refine ia.mono' (ma.mul mf).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)
  have iaG : Integrable (fun z => a z * G z) pr := by
    refine (ia.const_mul (C / (1 - ρ))).mono' (ma.mul mG).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (bG z) (abs_nonneg _)).trans_eq (by ring)
  -- the first identity
  have iTG : Integrable (fun z => ∫ y, G y ∂T z) pr := by
    have e : (fun z => ∫ y, G y ∂T z) = fun z => G z - f z + ∫ y, f y ∂μ := by funext z; linarith [pG z]
    rw [e]; exact (iG.sub if').add (integrable_const _)
  have h1 : ∫ z, G z ∂pr - ∫ z, w z * G z ∂pr = ∫ z, f z ∂pr - ∫ y, f y ∂μ := by
    rw [← w2, ← integral_sub iG iTG]
    simp only [pG]
    rw [integral_sub if' (integrable_const _)]; simp
  -- the second identity
  have h2 : ∫ z, a z * G z ∂pr - ∫ z, a' z * G z ∂pr = ∫ z, a z * f z ∂pr := by
    rw [← a3, ← integral_sub iaG a1]
    have e : ∀ z, a z * G z - a z * ∫ y, G y ∂T z = a z * f z - a z * ∫ y, f y ∂μ := fun z => by
      rw [← mul_sub, pG z, mul_sub]
    simp only [e]
    rw [integral_sub iaf (ia1.mul_const _), integral_mul_const, a0]; ring
  -- the remainder
  let r : X → ℝ := fun z => (w z - 1 - κ * q z) * G z + κ * ((a' z - b z) * G z)
  have i1 : Integrable (fun z => (w z - 1 - κ * q z) * G z) pr := by
    refine (iw.const_mul (C / (1 - ρ))).mono' ?_ (.of_forall fun z => ?_)
    · have mq : Measurable q := by
        have : q = fun z => a z - b z := by funext z; exact (hq z).symm
        rw [this]; exact ma.sub mb
      exact (((mw.sub_const 1).sub (mq.const_mul κ)).mul mG).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (bG z) (abs_nonneg _)).trans_eq (by ring)
  have i2 : Integrable (fun z => (a' z - b z) * G z) pr := by
    refine (ib.const_mul (C / (1 - ρ))).mono' ((ma'.sub mb).mul mG).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (bG z) (abs_nonneg _)).trans_eq (by ring)
  have h3 : ∫ y, f y ∂μ - ∫ y, f y ∂pr - κ * ∫ z, a z * f z ∂pr = ∫ z, r z ∂pr := by
    have e : ∀ z, r z = (w z * G z - G z) - κ * (a z * G z - a' z * G z) := fun z => by
      simp only [r]; rw [← hq z]; ring
    simp only [e]
    have s1 : ∫ z, (w z * G z - G z - κ * (a z * G z - a' z * G z)) ∂pr =
        ∫ z, (w z * G z - G z) ∂pr - ∫ z, κ * (a z * G z - a' z * G z) ∂pr :=
      integral_sub (w1.sub iG) ((iaG.sub a2).const_mul κ)
    rw [s1, integral_const_mul, integral_sub w1 iG, integral_sub iaG a2, h2]
    linarith
  rw [h3]
  have bd : ∀ z, ‖r z‖ ≤ C / (1 - ρ) * (|w z - 1 - κ * q z| * V z) + κ * (C / (1 - ρ) * (|a' z - b z| * V z)) := fun z => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (bG z) (abs_nonneg _)).trans_eq (by ring)
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg κ0, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (bG z) (abs_nonneg _)).trans_eq (by ring)) κ0
  refine (norm_integral_le_of_norm_le ((iw.const_mul _).add ((ib.const_mul _).const_mul _)) (.of_forall bd)).trans_eq ?_
  have s2 : ∫ z, (C / (1 - ρ) * (|w z - 1 - κ * q z| * V z) + κ * (C / (1 - ρ) * (|a' z - b z| * V z))) ∂pr =
      ∫ z, C / (1 - ρ) * (|w z - 1 - κ * q z| * V z) ∂pr + ∫ z, κ * (C / (1 - ρ) * (|a' z - b z| * V z)) ∂pr :=
    integral_add (iw.const_mul _) ((ib.const_mul _).const_mul _)
  refine s2.trans ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul]; ring

end RTS.BiasAbstract
