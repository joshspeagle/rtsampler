import RTS.LargeData.WarmUp.AnyErrorBand
import RTS.Paper.Thermostat.NormalPosterior

/-!
# Normal posteriors and errors with any law: Algorithm 1 in the form of the archive

Nothing in this file is needed to read the statements. The errors of the score have any law with mean zero and finite second moments. The
estimate from one half of a batch and the mean of its errors then satisfy the assumptions `AnyError.HalfLaw` (`halfLaw`), and one step of
Algorithm 1 is the step `AnyError.gen` of the archive (`step_gen`).
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace
open RTS.AnyError (HalfLaw gen move Kd)

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type*} [Fintype J] {H Hinv : E →L[ℝ] E} {m : E} {ζ : ι → E}
    {h γ : ℝ}

/-! ### One step -/

theorem halfMean_shift (hB : 2 ≤ Fintype.card J) (a : E) (β : J → ι) : halfMean (fun j => a + ζ (β j)) = a + halfMean fun j => ζ (β j) := by
  have c : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card J ≠ 0)
  simp only [halfMean, sum_add_distrib, sum_const, card_univ, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ c, one_smul]

variable [FiniteDimensional ℝ E]

/-- One step on a normal posterior in the form of the archive. -/
theorem step_move (hB : 2 ≤ Fintype.card J) (z : State E) (b : (J → ι) × (J → ι)) (ξ : E) :
    step h γ (normalScore H m ζ) z (b, ξ) = move (fun β : J → ι => halfCov h fun j => ζ (β j)) (fun β => halfMean fun j => ζ (β j)) H m h
      (exp (-γ * h)) √(1 - exp (-2 * γ * h)) b (z, ξ) := by
  have k : kick h (fun j => normalScore H m ζ (b.1 j) (mid h z)) (fun j => normalScore H m ζ (b.2 j) (mid h z)) z.2 =
      Kd (CutSharp.cutm (3 / 2) (halfCov h fun j => ζ (b.1 j))) (CutSharp.cutm (3 / 2) (halfCov h fun j => ζ (b.2 j))) z.2 +
        h • (-H (z.1 + (h / 2) • z.2 - m) + (1 / 2 : ℝ) • (halfMean (fun j => ζ (b.1 j)) + halfMean fun j => ζ (b.2 j))) := by
    have e : ∀ g₁ g₂ : J → E, batchMean g₁ g₂ = (1 / 2 : ℝ) • (halfMean g₁ + halfMean g₂) := fun g₁ g₂ => by
      rw [batchMean, halfMean, halfMean, ← smul_add, smul_smul, mul_inv]; congr 1; ring
    rw [kick, halfCov_normalScore hB, halfCov_normalScore hB, e, damping_apply, AnyError.Kd_apply, cut_eq, cut_eq, map_sub, map_sub]
    simp only [normalScore]
    rw [halfMean_shift hB, halfMean_shift hB, mid]
    congr 2; module
  rw [step, k]; rfl

variable [MeasurableSpace ι] [MeasurableSpace E] [BorelSpace E] {p : Measure ι} [IsProbabilityMeasure p]

theorem halfMean_measurable (mζ : Measurable ζ) : Measurable fun β : J → ι => halfMean fun j => ζ (β j) :=
  (Finset.measurable_fun_sum univ fun j _ => mζ.comp (measurable_pi_apply j)).const_smul _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem draw_memLp [NormedSpace ℝ E] (hζ : MemLp ζ 2 p) (j : J) : MemLp (fun β : J → ι => ζ (β j)) 2 (Measure.pi fun _ : J => p) :=
  hζ.comp_measurePreserving (measurePreserving_eval (fun _ : J => p) j)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem halfMean_memLp (hζ : MemLp ζ 2 p) : MemLp (fun β : J → ι => halfMean fun j => ζ (β j)) 2 (Measure.pi fun _ : J => p) :=
  (memLp_finsetSum _ fun j _ => draw_memLp hζ j).const_smul _

omit [FiniteDimensional ℝ E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Independent numbers with mean zero: the means of the sum of the squares and of the square of the sum. -/
theorem sum_squares {x : ι → ℝ} (hx : MemLp x 2 p) (x0 : ∫ i, x i ∂p = 0) :
    MemLp (fun β : J → ι => ∑ j, x (β j)) 2 (Measure.pi fun _ : J => p) ∧
    Integrable (fun β : J → ι => ∑ j, x (β j) ^ 2) (Measure.pi fun _ : J => p) ∧
    ∫ β : J → ι, ∑ j, x (β j) ^ 2 ∂(Measure.pi fun _ : J => p) = Fintype.card J * ∫ i, x i ^ 2 ∂p ∧
    ∫ β : J → ι, (∑ j, x (β j)) ^ 2 ∂(Measure.pi fun _ : J => p) = Fintype.card J * ∫ i, x i ^ 2 ∂p := by
  have x2 : ∀ j, MemLp (fun β : J → ι => x (β j)) 2 (Measure.pi fun _ : J => p) := fun j =>
    hx.comp_measurePreserving (measurePreserving_eval (fun _ : J => p) j)
  have z1 : ∀ j, ∫ β : J → ι, x (β j) ∂(Measure.pi fun _ : J => p) = 0 := fun j =>
    (integral_comp_eval (μ := fun _ : J => p) (i := j) hx.aestronglyMeasurable).trans x0
  have S2 : MemLp (fun β : J → ι => ∑ j, x (β j)) 2 (Measure.pi fun _ : J => p) := memLp_finsetSum _ fun j _ => x2 j
  refine ⟨S2, integrable_finsetSum _ fun j _ => (x2 j).integrable_sq, ?_, ?_⟩
  · rw [integral_finsetSum _ fun j _ => (x2 j).integrable_sq]
    have k : ∀ j, ∫ β : J → ι, x (β j) ^ 2 ∂(Measure.pi fun _ : J => p) = ∫ i, x i ^ 2 ∂p := fun j =>
      integral_comp_eval (μ := fun _ : J => p) (i := j) (f := fun i => x i ^ 2) (hx.aestronglyMeasurable.pow 2)
    simp only [k, sum_const, card_univ, nsmul_eq_mul]
  · have v := variance_sum_pi (μ := fun _ : J => p) (X := fun _ => x) fun _ => hx
    have e1 : (∑ j, fun β : J → ι => x (β j)) = fun β => ∑ j, x (β j) := by funext β; simp
    have z : ∫ β : J → ι, ∑ j, x (β j) ∂(Measure.pi fun _ : J => p) = 0 := by
      rw [integral_finsetSum _ fun j _ => (x2 j).integrable one_le_two]; simp [z1]
    rw [e1, variance_eq_sub S2, variance_eq_sub hx, z, x0] at v
    simpa using v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] in
/-- The form of the estimate from one half in the direction `e`. -/
theorem halfCov_form (hB : 2 ≤ Fintype.card J) (h : ℝ) (g : J → E) (e : E) : ⟪halfCov h g e, e⟫ =
    h ^ 2 / (2 * Fintype.card J * (Fintype.card J - 1)) * (∑ j, ⟪e, g j⟫ ^ 2 - (Fintype.card J : ℝ)⁻¹ * (∑ j, ⟪e, g j⟫) ^ 2) := by
  have c : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card J ≠ 0)
  have hm : ⟪e, halfMean g⟫ = (Fintype.card J : ℝ)⁻¹ * ∑ j, ⟪e, g j⟫ := by rw [halfMean, real_inner_smul_right, inner_sum]
  have o : ∀ j, ⟪outer (g j - halfMean g) e, e⟫ = (⟪e, g j⟫ - (Fintype.card J : ℝ)⁻¹ * ∑ j, ⟪e, g j⟫) ^ 2 := fun j => by
    rw [outer_apply, real_inner_smul_left, ← hm, ← inner_sub_right, real_inner_comm e, sq]
  have t : (2 * h ^ 2 / (2 * Fintype.card J * (2 * Fintype.card J - 2)) : ℝ) = h ^ 2 / (2 * Fintype.card J * (Fintype.card J - 1)) := by
    rw [show (2 * Fintype.card J * (2 * Fintype.card J - 2) : ℝ) = 2 * (2 * Fintype.card J * (Fintype.card J - 1)) by ring,
      mul_div_mul_left _ _ two_ne_zero]
  rw [halfCov, _root_.smul_apply, _root_.sum_apply, real_inner_smul_left, sum_inner, t]
  congr 1
  simp only [o]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← mul_sum]
  field_simp; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure p] in
theorem outer_integrable [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → E} (hX : MemLp X 2 P) :
    Integrable (fun ω => outer (X ω)) P :=
  (hX.integrable_norm_pow two_ne_zero).mono' (continuous_outer.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (.of_forall fun ω => (norm_outer _).le)

theorem halfCov_integrable (hζ : MemLp ζ 2 p) (h : ℝ) : Integrable (fun β : J → ι => halfCov h fun j => ζ (β j))
    (Measure.pi fun _ : J => p) := by
  have i : ∀ j, Integrable (fun β : J → ι => outer (ζ (β j) - halfMean fun j => ζ (β j))) (Measure.pi fun _ : J => p) := fun j =>
    outer_integrable ((draw_memLp hζ j).sub (halfMean_memLp hζ))
  simp only [halfCov]
  exact Integrable.fun_smul _ (integrable_finsetSum _ fun j _ => i j)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] in
/-- The capped estimate is a continuous function of the estimates of the score. -/
theorem cut_halfCov_cont (h : ℝ) : Continuous fun g : J → E => cut (halfCov h g) := by
  simp only [cut_eq, halfCov_eq]; exact LamMeth.cut_cont h (3 / 2)

theorem cut_measurable (mζ : Measurable ζ) (h : ℝ) : Measurable fun β : J → ι => CutSharp.cutm (3 / 2) (halfCov h fun j => ζ (β j)) := by
  have mg : Measurable fun (β : J → ι) j => ζ (β j) := by fun_prop
  have k := (cut_halfCov_cont (J := J) (E := E) h).measurable
  simp only [cut_eq] at k
  exact k.comp mg

/-- **The estimate from one half has the mean of the noise of the kick**, for errors with any law with mean zero and finite second moments.
-/
theorem halfLaw (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) (mean0 : ∫ i, ζ i ∂p = 0) (hB : 2 ≤ Fintype.card J) (h : ℝ) :
    HalfLaw (Measure.pi fun _ : J => p) (fun β : J → ι => halfCov h fun j => ζ (β j)) (fun β => halfMean fun j => ζ (β j)) h := by
  have mean1 : ∀ j, ∫ β : J → ι, ζ (β j) ∂(Measure.pi fun _ : J => p) = 0 := fun j =>
    (integral_comp_eval (μ := fun _ : J => p) (i := j) hζ.aestronglyMeasurable).trans mean0
  exact
    { prob := inferInstance
      iR := halfCov_integrable hζ h
      mC := cut_measurable mζ h
      mv := halfMean_measurable mζ
      lv := halfMean_memLp hζ
      sym := fun β => halfCov_sym h _
      nn := fun β => halfCov_nonneg h _
      hv := by
        simp only [halfMean]
        rw [integral_smul, integral_finsetSum _ fun j _ => (draw_memLp hζ j).integrable one_le_two]
        simp [mean1]
      unb := fun e => by
        obtain ⟨s1, s2, s3, s4⟩ := sum_squares (J := J) (hζ.const_inner e) (by
          rw [integral_inner (hζ.integrable one_le_two), mean0, inner_zero_right])
        have hm : ∀ β : J → ι, (h * ⟪e, halfMean fun j => ζ (β j)⟫) ^ 2 = (h * (Fintype.card J : ℝ)⁻¹) ^ 2 * (∑ j, ⟪e, ζ (β j)⟫) ^ 2 :=
            fun β => by
          rw [halfMean, real_inner_smul_right, inner_sum]; ring
        simp only [halfCov_form hB, hm]
        rw [integral_const_mul, integral_sub s2 (s1.integrable_sq.const_mul _), integral_const_mul, integral_const_mul, s3, s4]
        have c2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hB
        have c : (Fintype.card J : ℝ) ≠ 0 := by linarith
        have c3 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
        field_simp }

theorem cut_integrable (mζ : Measurable ζ) (h : ℝ) : Integrable (fun β : J → ι => cut (halfCov h fun j => ζ (β j)))
    (Measure.pi fun _ : J => p) :=
  Integrable.of_bound (cut_measurable mζ h).aestronglyMeasurable (3 / 2)
      (.of_forall fun β => AnyError.cap_norm (halfCov_sym h _) (halfCov_nonneg h _))

/-- One step on a normal posterior is a measurable function of the state and of the random numbers. -/
theorem normalStep_measurable (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) (mean0 : ∫ i, ζ i ∂p = 0) (hB : 2 ≤ Fintype.card J) (h γ : ℝ) :
    Measurable fun q : State E × Draws J ι E => step h γ (normalScore H m ζ) q.1 q.2 := by
  have k := (halfLaw (J := J) mζ hζ mean0 hB h).move_measurable (H := H) (m := m) (c := exp (-γ * h)) (s := √(1 - exp (-2 * γ * h)))
  have mf : Measurable fun q : State E × Draws J ι E => ((q.1, q.2.2), q.2.1) := by fun_prop
  have e : (fun q : State E × Draws J ι E => step h γ (normalScore H m ζ) q.1 q.2) = fun q =>
      move (fun β : J → ι => halfCov h fun j => ζ (β j)) (fun β => halfMean fun j => ζ (β j)) H m h
          (exp (-γ * h)) √(1 - exp (-2 * γ * h)) q.2.1
        (q.1, q.2.2) := funext fun q => step_move hB q.1 q.2.1 q.2.2
  rw [e]
  generalize move (fun β : J → ι => halfCov h fun j => ζ (β j)) (fun β => halfMean fun j => ζ (β j)) H m h (exp (-γ * h))
    √(1 - exp (-2 * γ * h)) = g at k ⊢
  exact k.comp mf

/-- The distribution after one step is the one in the archive. -/
theorem step_gen (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) (mean0 : ∫ i, ζ i ∂p = 0) (hB : 2 ≤ Fintype.card J) (X : Measure (State E))
    [SFinite X] :
    (X.prod (drawLaw J E p)).map (fun q => step h γ (normalScore H m ζ) q.1 q.2) =
      gen (Measure.pi fun _ : J => p) (fun β : J → ι => halfCov h fun j => ζ (β j)) (fun β => halfMean fun j => ζ (β j)) H m h
        (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X := by
  have T := halfLaw (J := J) mζ hζ mean0 hB h
  have mS := normalStep_measurable (J := J) (H := H) (m := m) mζ hζ mean0 hB h γ
  have mw : Measurable fun q : (State E × E) × ((J → ι) × (J → ι)) => (q.1.1, (q.2, q.1.2)) := by fun_prop
  have pr : X.prod (drawLaw J E p) = ((X.prod (stdGaussian E)).prod (batchLaw J p)).map fun q => (q.1.1, (q.2, q.1.2)) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf mw, lintegral_prod _ hf.aemeasurable,
        lintegral_prod (fun q : (State E × E) × ((J → ι) × (J → ι)) => f (q.1.1, (q.2, q.1.2))) (hf.comp mw).aemeasurable]
    refine Eq.trans ?_ (lintegral_prod _ ((hf.comp mw).lintegral_prod_right').aemeasurable).symm
    refine lintegral_congr fun z => ?_
    exact lintegral_prod_symm _ (hf.comp measurable_prodMk_left).aemeasurable
  rw [pr, Measure.map_map mS mw, gen]
  refine congrArg (fun f => Measure.map f _) (funext fun q => ?_)
  exact step_move hB q.1.1 q.2 q.1.2

end RTS.Paper.Thermostat
