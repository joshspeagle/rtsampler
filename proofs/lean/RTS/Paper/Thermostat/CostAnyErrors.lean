import RTS.LargeData.CostLargeData.AnyErrorCost
import RTS.Paper.Thermostat.Calibration

/-!
# The sum of the positions of Algorithm 1 for errors with any law (`thm:cost`)

Nothing in this file is needed to read the statements. The state of Algorithm 1 on a normal posterior, together with the sum of the
centered positions so far, is the chain `AnyError.genS` of the archive (`sum_gen`). `batch_second` is the second moment of the error of the
mean of a batch.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace
open RTS.AnyError (genS moveS)

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J ι : Type*} [Fintype J] [MeasurableSpace ι] {p : Measure ι} [IsProbabilityMeasure p] {H : E →L[ℝ] E} {m : E} {ζ : ι → E} {h γ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] in
/-- A run together with the sum of the centered positions. -/
theorem path_sum (F : State E → Draws J ι E → State E) (z : State E) (u : ℕ → Draws J ι E) (k : ℕ) :
    path (fun (x : State E × E) u => (F x.1 u, x.2 + ((F x.1 u).1 - m))) (z, 0) u k =
      (path F z u k, ∑ j ∈ range k, ((path F z u (j + 1)).1 - m)) := by
  induction k with
  | zero => simp [path]
  | succ k ih => rw [path, ih, sum_range_succ]; rfl

/-- The distribution of the state after `k` steps and of the sum of the centered positions, for errors with any law. -/
theorem sum_gen (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) (mean0 : ∫ i, ζ i ∂p = 0) (hB : 2 ≤ Fintype.card J) (start : Measure (State E))
    [IsProbabilityMeasure start] (k : ℕ) :
    (runLaw J p start).map (fun ω => (state h γ (normalScore H m ζ) k ω, ∑ j ∈ range k, ((state h γ (normalScore H m ζ) (j + 1) ω).1 - m))) =
      (genS (Measure.pi fun _ : J => p) (fun β : J → ι => halfCov h fun j => ζ (β j)) (fun β => halfMean fun j => ζ (β j)) H m h
        (exp (-γ * h)) √(1 - exp (-2 * γ * h)))^[k] (start.prod (Measure.dirac 0)) := by
  have T := halfLaw (J := J) mζ hζ mean0 hB h
  have mS := normalStep_measurable (J := J) (H := H) (m := m) mζ hζ mean0 hB h γ
  let F : State E × E → Draws J ι E → State E × E := fun x u =>
    (step h γ (normalScore H m ζ) x.1 u, x.2 + ((step h γ (normalScore H m ζ) x.1 u).1 - m))
  have mF : Measurable fun q : (State E × E) × Draws J ι E => F q.1 q.2 := by
    have mf : Measurable fun q : (State E × E) × Draws J ι E => (q.1.1, q.2) := by fun_prop
    have k := mS.comp mf
    exact k.prodMk ((by fun_prop : Measurable fun q : (State E × E) × Draws J ι E => q.1.2).add (k.fst.sub_const m))
  -- one step
  have one : ∀ X : Measure (State E × E), IsProbabilityMeasure X → (X.prod (drawLaw J E p)).map (fun q => F q.1 q.2) =
      genS (Measure.pi fun _ : J => p) (fun β : J → ι => halfCov h fun j => ζ (β j)) (fun β => halfMean fun j => ζ (β j)) H m h
        (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X := fun X _ => by
    have mw : Measurable fun q : ((State E × E) × E) × ((J → ι) × (J → ι)) => (q.1.1, (q.2, q.1.2)) := by fun_prop
    have pr : X.prod (drawLaw J E p) = ((X.prod (stdGaussian E)).prod (batchLaw J p)).map fun q => (q.1.1, (q.2, q.1.2)) := by
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      rw [lintegral_map hf mw, lintegral_prod _ hf.aemeasurable,
          lintegral_prod (fun q : ((State E × E) × E) × ((J → ι) × (J → ι)) => f (q.1.1, (q.2, q.1.2))) (hf.comp mw).aemeasurable]
      refine Eq.trans ?_ (lintegral_prod _ ((hf.comp mw).lintegral_prod_right').aemeasurable).symm
      refine lintegral_congr fun z => ?_
      exact lintegral_prod_symm _ (hf.comp measurable_prodMk_left).aemeasurable
    rw [pr, Measure.map_map mF mw, genS]
    refine congrArg (fun f => Measure.map f _) (funext fun q => ?_)
    have e := step_move (J := J) (h := h) (γ := γ) (H := H) (m := m) (ζ := ζ) hB q.1.1.1 q.2 q.1.2
    simp only [Function.comp, F, e, moveS]
  have it : ∀ k, IsProbabilityMeasure ((fun X : Measure (State E × E) => (X.prod (drawLaw J E p)).map fun q => F q.1 q.2)^[k]
      (start.prod (Measure.dirac 0))) ∧ (fun X : Measure (State E × E) => (X.prod (drawLaw J E p)).map fun q => F q.1 q.2)^[k]
      (start.prod (Measure.dirac 0)) =
      (genS (Measure.pi fun _ : J => p) (fun β : J → ι => halfCov h fun j => ζ (β j)) (fun β => halfMean fun j => ζ (β j)) H m h
        (exp (-γ * h)) √(1 - exp (-2 * γ * h)))^[k] (start.prod (Measure.dirac 0)) := fun k => by
    induction k with
    | zero =>
      refine ⟨?_, rfl⟩
      rw [Function.iterate_zero, id]; infer_instance
    | succ k ih =>
      obtain ⟨i1, i2⟩ := ih
      simp only [Function.iterate_succ_apply']
      exact ⟨(Measure.isProbabilityMeasure_map_iff mF.aemeasurable).mpr inferInstance, by rw [one _ i1, i2]⟩
  rw [← (it k).2, ← law_path mF (start.prod (Measure.dirac 0)) k]
  have mi : Measurable fun z : State E => (z, (0 : E)) := by fun_prop
  have pi : MeasurePreserving (fun z : State E => (z, (0 : E))) start (start.prod (Measure.dirac 0)) :=
    ⟨mi, (Measure.prod_dirac (0 : E)).symm⟩
  have pr := pi.prod (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => drawLaw J E p))
  rw [← pr.map_eq, Measure.map_map (path_measurable mF k) pr.measurable]
  refine congrArg (fun f => Measure.map f _) (funext fun ω => ?_)
  exact (path_sum (m := m) (step h γ (normalScore H m ζ)) ω.1 ω.2 k).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The second moment of the error of the mean of a batch** is that of the error of one estimate, divided by the batch size. -/
theorem batch_second [CompleteSpace E] (hζ : MemLp ζ 2 p) (mean0 : ∫ i, ζ i ∂p = 0) (hB : 2 ≤ Fintype.card J) (e : E) :
    ∫ i, ⟪e, ζ i⟫ ^ 2 ∂p = 2 * Fintype.card J *
      ∫ b, ⟪e, (1 / 2 : ℝ) • (halfMean (fun j => ζ (b.1 j)) + halfMean fun j => ζ (b.2 j))⟫ ^ 2 ∂batchLaw J p := by
  have c : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card J ≠ 0)
  have z0 : ∫ i, ⟪e, ζ i⟫ ∂p = 0 := by rw [integral_inner (hζ.integrable one_le_two), mean0, inner_zero_right]
  obtain ⟨s0, -, -, s4⟩ := sum_squares (J := J) (hζ.const_inner e) z0
  obtain ⟨S, hS⟩ : ∃ S : (J → ι) → ℝ, S = fun β => ∑ j, ⟪e, ζ (β j)⟫ := ⟨_, rfl⟩
  have s1 : MemLp S 2 (Measure.pi fun _ : J => p) := by rw [hS]; exact s0
  have s4' : ∫ β, S β ^ 2 ∂(Measure.pi fun _ : J => p) = Fintype.card J * ∫ i, ⟪e, ζ i⟫ ^ 2 ∂p := by rw [hS]; exact s4
  have x2 : ∀ j, MemLp (fun β : J → ι => ⟪e, ζ (β j)⟫) 2 (Measure.pi fun _ : J => p) := fun j =>
    (hζ.const_inner e).comp_measurePreserving (measurePreserving_eval (fun _ : J => p) j)
  have m0 : ∫ β, S β ∂(Measure.pi fun _ : J => p) = 0 := by
    rw [hS, integral_finsetSum _ fun j _ => (x2 j).integrable one_le_two]
    refine sum_eq_zero fun j _ => ?_
    exact (integral_comp_eval (μ := fun _ : J => p) (i := j) (f := fun i => ⟪e, ζ i⟫) (hζ.const_inner e).aestronglyMeasurable).trans z0
  have f : ∀ b : (J → ι) × (J → ι), ⟪e, (1 / 2 : ℝ) • (halfMean (fun j => ζ (b.1 j)) + halfMean fun j => ζ (b.2 j))⟫ ^ 2 =
      (1 / (2 * Fintype.card J)) ^ 2 * (S b.1 ^ 2 + S b.2 ^ 2 + 2 * (S b.1 * S b.2)) := fun b => by
    simp only [hS, halfMean, real_inner_smul_right, inner_add_right, inner_sum]
    field_simp; ring
  have i1 := s1.integrable_sq
  have j1 : Integrable (fun b : (J → ι) × (J → ι) => S b.1 ^ 2) (batchLaw J p) := i1.comp_fst _
  have j2 : Integrable (fun b : (J → ι) × (J → ι) => S b.2 ^ 2) (batchLaw J p) := i1.comp_snd _
  have j3 : Integrable (fun b : (J → ι) × (J → ι) => 2 * (S b.1 * S b.2)) (batchLaw J p) :=
    ((s1.integrable one_le_two).mul_prod (s1.integrable one_le_two)).const_mul 2
  have k1 : ∫ b, S b.1 ^ 2 ∂batchLaw J p = ∫ β, S β ^ 2 ∂(Measure.pi fun _ : J => p) := by
    rw [batchLaw, integral_fun_fst (f := fun β => S β ^ 2)]; simp
  have k2 : ∫ b, S b.2 ^ 2 ∂batchLaw J p = ∫ β, S β ^ 2 ∂(Measure.pi fun _ : J => p) := by
    rw [batchLaw, integral_fun_snd (f := fun β => S β ^ 2)]; simp
  have k3 : ∫ b, S b.1 * S b.2 ∂batchLaw J p = 0 := by rw [batchLaw, integral_prod_mul S S, m0, mul_zero]
  have j12 : Integrable (fun b : (J → ι) × (J → ι) => S b.1 ^ 2 + S b.2 ^ 2) (batchLaw J p) := j1.add j2
  simp only [f]
  rw [integral_const_mul, integral_add j12 j3, integral_add j1 j2, integral_const_mul, k1, k2, k3, s4']
  field_simp; ring

end RTS.Paper.Thermostat
