import RTS.Paper.Thermostat.Algorithm
import RTS.Optimality.BoundAttained.AlgorithmAsMethod

/-!
# Lemmas for the proofs of the front files

Nothing in this file is needed to read the statements. It holds what several of the proofs share: the order of symmetric matrices in terms
of quadratic forms, covariance matrices in terms of the variances along single directions, and the distribution of a chain after `k` steps.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Symmetric matrices -/

/-- The order `A ≼ B` of symmetric matrices in terms of quadratic forms. In Mathlib `A ≤ B` means that `B - A` is symmetric and
positive semidefinite. -/
theorem le_of_form {A B : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (sB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (h : ∀ x, ⟪x, A x⟫ ≤ ⟪x, B x⟫) : A ≤ B := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · change ⟪B x - A x, y⟫ = ⟪x, B y - A y⟫
    rw [inner_sub_left, inner_sub_right, sA, sB]
  · change 0 ≤ ⟪B x - A x, x⟫
    rw [real_inner_comm, inner_sub_right]; linarith [h x]

theorem form_of_le {A B : E →L[ℝ] E} (h : A ≤ B) (x : E) : ⟪x, A x⟫ ≤ ⟪x, B x⟫ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff] at h
  have : 0 ≤ ⟪B x - A x, x⟫ := h.2 x
  rw [real_inner_comm, inner_sub_right] at this; linarith

/-- A positive semidefinite matrix is symmetric. -/
theorem sym_of_nonneg {A : E →L[ℝ] E} (h : 0 ≤ A) (x y : E) : ⟪A x, y⟫ = ⟪x, A y⟫ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff] at h
  exact h.1 x y

/-- Two symmetric matrices with the same quadratic form are equal. -/
theorem ext_of_form {A B : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (sB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (h : ∀ x, ⟪A x, x⟫ = ⟪B x, x⟫) : A = B := by
  ext x
  refine ext_inner_right ℝ fun y => ?_
  have a := h (x + y)
  have b := h x
  have c := h y
  have a1 : ⟪A y, x⟫ = ⟪A x, y⟫ := by rw [sA, real_inner_comm]
  have b1 : ⟪B y, x⟫ = ⟪B x, y⟫ := by rw [sB, real_inner_comm]
  simp only [map_add, inner_add_left, inner_add_right] at a
  linarith

/-! ### Covariance matrices -/

section Cov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem continuous_outer [FiniteDimensional ℝ E] : Continuous (outer : E → E →L[ℝ] E) :=
  continuous_clm_apply.mpr fun y => by change Continuous fun u : E => ⟪u, y⟫ • u; fun_prop

theorem norm_outer (u : E) : ‖outer u‖ = ‖u‖ ^ 2 := by
  rw [outer, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq]

variable [FiniteDimensional ℝ E]

/-- A random vector has finite moments if its components have them. -/
theorem memLp_of_forms {X : Ω → E} {p : ENNReal} (h : ∀ a : E, MemLp (fun ω => ⟪a, X ω⟫) p P) : MemLp X p P := by
  have e : X = fun ω => ∑ i, ⟪stdOrthonormalBasis ℝ E i, X ω⟫ • stdOrthonormalBasis ℝ E i :=
    funext fun ω => ((stdOrthonormalBasis ℝ E).sum_repr' (X ω)).symm
  rw [e]
  exact memLp_finsetSum _ fun i _ => (ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ E i)).comp_memLp' (h _)

variable [IsProbabilityMeasure P] {X : Ω → E}

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure P] in
theorem memLp_form (hX : MemLp X 2 P) (a : E) : MemLp (fun ω => ⟪a, X ω⟫) 2 P := hX.const_inner a

/-- The entries of the covariance matrix. -/
theorem covMatrix_apply (hX : MemLp X 2 P) (a b : E) : ⟪a, covMatrix P X b⟫ = cov[fun ω => ⟪a, X ω⟫, fun ω => ⟪b, X ω⟫; P] := by
  have i1 : Integrable X P := hX.integrable one_le_two
  have mean : ∀ a : E, ∫ ω, ⟪a, X ω⟫ ∂P = ⟪a, ∫ ω, X ω ∂P⟫ := fun a => integral_inner i1 a
  have d : MemLp (fun ω => X ω - ∫ τ, X τ ∂P) 2 P := hX.sub (memLp_const _)
  have io : Integrable (fun ω => outer (X ω - ∫ τ, X τ ∂P)) P :=
    (d.integrable_norm_pow two_ne_zero).mono' (continuous_outer.comp_aestronglyMeasurable d.aestronglyMeasurable)
      (.of_forall fun ω => (norm_outer _).le)
  have k : ⟪a, covMatrix P X b⟫ = ∫ ω, ⟪a, outer (X ω - ∫ τ, X τ ∂P) b⟫ ∂P :=
    (((innerSL ℝ a).comp (ContinuousLinearMap.apply ℝ E b)).integral_comp_comm io).symm
  rw [k, covariance]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change ⟪a, ⟪X ω - ∫ τ, X τ ∂P, b⟫ • (X ω - ∫ τ, X τ ∂P)⟫ = (⟪a, X ω⟫ - ∫ ω, ⟪a, X ω⟫ ∂P) * (⟪b, X ω⟫ - ∫ ω, ⟪b, X ω⟫ ∂P)
  rw [real_inner_smul_right, mean, mean, ← inner_sub_right, ← inner_sub_right, real_inner_comm, mul_comm]

theorem covMatrix_sym (hX : MemLp X 2 P) (a b : E) : ⟪covMatrix P X a, b⟫ = ⟪a, covMatrix P X b⟫ := by
  rw [real_inner_comm, covMatrix_apply hX, covMatrix_apply hX, covariance_comm]

/-- The variance along a direction. -/
theorem covMatrix_form (hX : MemLp X 2 P) (a : E) : ⟪a, covMatrix P X a⟫ = Var[fun ω => ⟪a, X ω⟫; P] := by
  rw [covMatrix_apply hX, covariance_self (memLp_form hX a).aemeasurable]

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure P] in
/-- A symmetric matrix as a combination of finitely many values of its quadratic form. -/
theorem sum_forms [FiniteDimensional ℝ E] {T : E →L[ℝ] E} (sT : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) : T = ∑ j, ∑ i,
    (1 / 4 * (⟪stdOrthonormalBasis ℝ E i + stdOrthonormalBasis ℝ E j, T (stdOrthonormalBasis ℝ E i + stdOrthonormalBasis ℝ E j)⟫ -
      ⟪stdOrthonormalBasis ℝ E i - stdOrthonormalBasis ℝ E j, T (stdOrthonormalBasis ℝ E i - stdOrthonormalBasis ℝ E j)⟫)) •
        (innerSL ℝ (stdOrthonormalBasis ℝ E j)).smulRight (stdOrthonormalBasis ℝ E i) := by
  have pol : ∀ a b, 1 / 4 * (⟪a + b, T (a + b)⟫ - ⟪a - b, T (a - b)⟫) = ⟪a, T b⟫ := fun a b => by
    have : ⟪b, T a⟫ = ⟪a, T b⟫ := by rw [← sT, real_inner_comm]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, this]; ring
  obtain ⟨e, he⟩ : ∃ e, e = stdOrthonormalBasis ℝ E := ⟨_, rfl⟩
  simp only [pol, ← he]
  ext x
  have : T x = ∑ j, ⟪e j, x⟫ • T (e j) := by
    conv_lhs => rw [← e.sum_repr' x, map_sum]
    exact sum_congr rfl fun j _ => map_smul _ _ _
  rw [this]
  simp only [_root_.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← e.sum_repr' (T (e j)), smul_sum]
  refine sum_congr rfl fun i _ => ?_
  change _ = ⟪e i, T (e j)⟫ • (⟪e j, x⟫ • e i)
  rw [smul_smul, smul_smul, mul_comm]

/-- Covariance matrices converge if the variance along every direction converges. -/
theorem covConverges_of_variance {X : ℕ → Ω → E} {S : E →L[ℝ] E} (hX : ∀ k, MemLp (X k) 2 P)
    (sS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) (h : ∀ a, Tendsto (fun k => Var[fun ω => ⟪a, X k ω⟫; P]) atTop (𝓝 ⟪a, S a⟫)) :
    CovConverges P X S := by
  refine ⟨hX, ?_⟩
  rw [sum_forms sS, funext fun k => sum_forms (covMatrix_sym (hX k))]
  simp only [fun k => covMatrix_form (hX k)]
  exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => (((h _).sub (h _)).const_mul _).smul_const _

/-- If the covariance matrices converge, then so does the variance along every direction. -/
theorem CovConverges.variance {X : ℕ → Ω → E} {S : E →L[ℝ] E} (h : CovConverges P X S) (a : E) :
    Tendsto (fun k => Var[fun ω => ⟪a, X k ω⟫; P]) atTop (𝓝 ⟪a, S a⟫) := by
  have c : Continuous fun T : E →L[ℝ] E => ⟪a, T a⟫ := by fun_prop
  refine ((c.tendsto S).comp h.2).congr fun k => ?_
  exact covMatrix_form (h.1 k) a

end Cov

/-! ### Measurability -/

section Measurability

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {J ι : Type*} [Fintype J] [Countable ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι]

/-- One step is a measurable function of the state and of the random numbers. -/
theorem step_measurable {g : ι → E → E} (hg : ∀ i, Measurable (g i)) (h γ : ℝ) :
    Measurable fun q : State E × Draws J ι E => step h γ g q.1 q.2 := by
  have one : Measurable fun q : ((J → ι) × (J → ι)) × (State E × E) => step h γ g q.2.1 (q.1, q.2.2) := by
    refine measurable_from_prod_countable_right fun b => ?_
    have mm : Measurable fun q : State E × E => mid h q.1 := by unfold mid; fun_prop
    have s : ∀ β : J → ι, Measurable fun q : State E × E => fun j => g (β j) (mid h q.1) := fun β =>
      Measurable.of_eval fun j => (hg (β j)).comp mm
    have c := (LamMeth.algo2_cont (E := E) (J := J) h γ (3 / 2)).measurable.comp (((s b.1).prodMk (s b.2)).prodMk measurable_id)
    have e : (fun q : State E × E => step h γ g q.1 (b, q.2)) = fun q => CutSharp.algo2 h γ (3 / 2) (fun _ j => g (b.1 j) (mid h q.1))
        (fun _ j => g (b.2 j) (mid h q.1)) q.1.1 q.1.2 q.2 := funext fun q => by rw [step_eq]; rfl
    exact e ▸ c
  exact one.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

end Measurability

/-! ### The distribution of a chain -/

section Laws

variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] {F : S → U → S} {ρ : Measure U} [IsProbabilityMeasure ρ]

/-- The state after `k` steps is a measurable function of the start and of the random numbers. -/
theorem path_measurable (mF : Measurable fun q : S × U => F q.1 q.2) (k : ℕ) :
    Measurable fun ω : S × (ℕ → U) => path F ω.1 ω.2 k := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih => exact mF.comp (ih.prodMk ((measurable_pi_apply k).comp measurable_snd))

/-- The state after `k` steps is independent of the random numbers of the step `k + 1`. -/
theorem law_pair (mF : Measurable fun q : S × U => F q.1 q.2) (μ : Measure S) [IsProbabilityMeasure μ] (k : ℕ) :
    (μ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map (fun ω => (path F ω.1 ω.2 k, ω.2 k)) =
      ((μ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map fun ω => path F ω.1 ω.2 k).prod ρ := by
  have mk := path_measurable mF k
  have m2 : Measurable fun ω : S × (ℕ → U) => ω.2 k := (measurable_pi_apply k).comp measurable_snd
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (mk.prodMk m2), lintegral_prod _ hf.aemeasurable,
    lintegral_map (f := fun z => ∫⁻ w, f (z, w) ∂ρ) hf.lintegral_prod_right' mk]
  refine (lintegral_prod _ (hf.comp (mk.prodMk m2)).aemeasurable).trans
    (Eq.trans ?_ (lintegral_prod _ (hf.lintegral_prod_right'.comp mk).aemeasurable).symm)
  refine lintegral_congr fun z => ?_
  simp only [path_eq]
  exact CostSequential.next (ν := ρ) (GrowRuns.run_meas mF z k) hf

/-- The distribution of the state after `k` steps, computed step by step. -/
theorem law_path (mF : Measurable fun q : S × U => F q.1 q.2) (μ : Measure S) [IsProbabilityMeasure μ] (k : ℕ) :
    (μ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map (fun ω => path F ω.1 ω.2 k) =
      (fun X : Measure S => (X.prod ρ).map fun q => F q.1 q.2)^[k] μ := by
  induction k with
  | zero => simp only [path, Function.iterate_zero, id_eq]; exact Measure.map_fst_prod.trans (by simp)
  | succ k ih =>
    have m2 : Measurable fun ω : S × (ℕ → U) => ω.2 k := (measurable_pi_apply k).comp measurable_snd
    rw [Function.iterate_succ_apply', ← ih, ← law_pair mF μ k, Measure.map_map mF ((path_measurable mF k).prodMk m2)]
    rfl

/-- The distribution of the state after `k` steps of the algorithm, computed step by step. -/
theorem state_law [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {J ι : Type*} [Fintype J] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : Measure ι) [IsProbabilityMeasure p] {g : ι → E → E} (hg : ∀ i, Measurable (g i)) (h γ : ℝ)
    (start : Measure (State E)) [IsProbabilityMeasure start] (k : ℕ) : (runLaw J p start).map (state h γ g k) =
      (fun X : Measure (State E) => (X.prod (drawLaw J E p)).map fun q => step h γ g q.1 q.2)^[k] start :=
  law_path (step_measurable hg h γ) start k

/-! ### The distribution of the whole path -/

/-- The path up to step `n`. It stays at the state of step `n` afterwards. -/
def frozen (F : S → U → S) (n : ℕ) (ω : S × (ℕ → U)) : ℕ → S := fun k => path F ω.1 ω.2 (min k n)

/-- The path up to step `n + 1` from the path up to step `n`. -/
def extend (F : S → U → S) (n : ℕ) (q : (ℕ → S) × U) : ℕ → S := fun k => if k ≤ n then q.1 k else F (q.1 n) q.2

omit [MeasurableSpace S] [MeasurableSpace U] in
theorem frozen_succ (F : S → U → S) (n : ℕ) (ω : S × (ℕ → U)) : frozen F (n + 1) ω = extend F n (frozen F n ω, ω.2 n) := by
  funext k
  unfold frozen extend
  split_ifs with h
  · simp only [min_eq_left (h.trans n.le_succ), min_eq_left h]
  · simp only [min_eq_right (show n + 1 ≤ k by omega), min_self]; rfl

theorem frozen_measurable (mF : Measurable fun q : S × U => F q.1 q.2) (n : ℕ) : Measurable (frozen F n) :=
  Measurable.of_eval fun k => path_measurable mF (min k n)

theorem extend_measurable (mF : Measurable fun q : S × U => F q.1 q.2) (n : ℕ) : Measurable (extend F n) := by
  refine Measurable.of_eval fun k => ?_
  unfold extend
  split_ifs
  · exact (measurable_pi_apply k).comp measurable_fst
  · exact mF.comp (f := fun q : (ℕ → S) × U => (q.1 n, q.2)) (((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd)

/-- The path up to step `n` is independent of the random numbers of the step `n + 1`. -/
theorem frozen_pair (mF : Measurable fun q : S × U => F q.1 q.2) (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    (μ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map (fun ω => (frozen F n ω, ω.2 n)) =
      ((μ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map (frozen F n)).prod ρ := by
  have mk := frozen_measurable mF n
  have m2 : Measurable fun ω : S × (ℕ → U) => ω.2 n := (measurable_pi_apply n).comp measurable_snd
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (mk.prodMk m2), lintegral_prod _ hf.aemeasurable,
    lintegral_map (f := fun z => ∫⁻ w, f (z, w) ∂ρ) hf.lintegral_prod_right' mk]
  refine (lintegral_prod _ (hf.comp (mk.prodMk m2)).aemeasurable).trans
    (Eq.trans ?_ (lintegral_prod _ (hf.lintegral_prod_right'.comp mk).aemeasurable).symm)
  refine lintegral_congr fun z => ?_
  have pX : Measurable[CostSequential.past U n] fun u : ℕ → U => frozen F n (z, u) := by
    refine @Measurable.of_eval _ _ _ (CostSequential.past U n) _ _ fun k => ?_
    simp only [frozen, path_eq]
    exact (GrowRuns.run_meas mF z (min k n)).mono (CostSequential.past_mono (min_le_right k n)) le_rfl
  exact CostSequential.next (ν := ρ) pX hf

/-- The distribution of the path up to step `n + 1` from the distribution of the path up to step `n`. -/
theorem frozen_law_succ (mF : Measurable fun q : S × U => F q.1 q.2) (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    (μ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map (frozen F (n + 1)) =
      (((μ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map (frozen F n)).prod ρ).map (extend F n) := by
  have m2 : Measurable fun ω : S × (ℕ → U) => ω.2 n := (measurable_pi_apply n).comp measurable_snd
  rw [← frozen_pair mF, Measure.map_map (extend_measurable mF n) ((frozen_measurable mF n).prodMk m2)]
  exact congrArg (fun f => Measure.map f _) (funext fun ω => frozen_succ F n ω)

/-- One more step in terms of the distribution of the step from every state. -/
theorem extend_lintegral (mF : Measurable fun q : S × U => F q.1 q.2) (ν : Measure (ℕ → S)) [IsProbabilityMeasure ν] (n : ℕ)
    {f : (ℕ → S) → ENNReal} (hf : Measurable f) : ∫⁻ x, f x ∂(ν.prod ρ).map (extend F n) =
      ∫⁻ x, ∫⁻ s, f (fun k => if k ≤ n then x k else s) ∂ρ.map (F (x n)) ∂ν := by
  rw [lintegral_map hf (extend_measurable mF n)]
  refine (lintegral_prod _ (hf.comp (extend_measurable mF n)).aemeasurable).trans (lintegral_congr fun x => ?_)
  have mx : Measurable fun (s : S) (k : ℕ) => if k ≤ n then x k else s := by
    refine Measurable.of_eval fun k => ?_
    split_ifs
    · exact measurable_const
    · exact measurable_id
  have mFx : Measurable (F (x n)) := mF.comp (f := fun u => (x n, u)) (measurable_const.prodMk measurable_id)
  exact (lintegral_map (hf.comp mx) mFx).symm

theorem whole_measurable (mF : Measurable fun q : S × U => F q.1 q.2) :
    Measurable fun (ω : S × (ℕ → U)) (k : ℕ) => path F ω.1 ω.2 k := Measurable.of_eval fun k => path_measurable mF k

omit [IsProbabilityMeasure ρ] in
/-- The distribution of finitely many states. -/
theorem whole_restrict (mF : Measurable fun q : S × U => F q.1 q.2) (μ : Measure S) [IsProbabilityMeasure μ] (I : Finset ℕ) :
    ((μ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map (fun ω k => path F ω.1 ω.2 k)).map I.restrict =
      ((μ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map (frozen F (I.sup id))).map I.restrict := by
  rw [Measure.map_map (Finset.measurable_restrict I) (whole_measurable mF),
    Measure.map_map (Finset.measurable_restrict I) (frozen_measurable mF _)]
  refine congrArg (fun f => Measure.map f _) (funext fun ω => funext fun k => ?_)
  have : (k : ℕ) ≤ I.sup id := Finset.le_sup (f := id) k.2
  simp [frozen, min_eq_left this]

/-- **Two chains have the same distribution if their steps have the same distribution from every state.** -/
theorem path_law_congr {V : Type*} [MeasurableSpace V] {G : S → V → S} {σ : Measure V} [IsProbabilityMeasure σ]
    (mF : Measurable fun q : S × U => F q.1 q.2) (mG : Measurable fun q : S × V => G q.1 q.2)
    (same : ∀ z, ρ.map (F z) = σ.map (G z)) (μ : Measure S) [IsProbabilityMeasure μ] :
    (μ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map (fun ω k => path F ω.1 ω.2 k) =
      (μ.prod (Measure.infinitePi fun _ : ℕ => σ)).map (fun ω k => path G ω.1 ω.2 k) := by
  -- the paths up to step `n` have the same distribution
  have fr : ∀ n, (μ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map (frozen F n) =
      (μ.prod (Measure.infinitePi fun _ : ℕ => σ)).map (frozen G n) := fun n => by
    induction n with
    | zero =>
      have m : Measurable fun (x : S) (_ : ℕ) => x := Measurable.of_eval fun _ => measurable_id
      have e1 : frozen F 0 = (fun (x : S) (_ : ℕ) => x) ∘ Prod.fst := by funext ω k; simp [frozen, path]
      have e2 : frozen G 0 = (fun (x : S) (_ : ℕ) => x) ∘ Prod.fst := by funext ω k; simp [frozen, path]
      rw [e1, e2, ← Measure.map_map m measurable_fst, ← Measure.map_map m measurable_fst, Measure.map_fst_prod, Measure.map_fst_prod]
      simp
    | succ n ih =>
      have pn : IsProbabilityMeasure ((μ.prod (Measure.infinitePi fun _ : ℕ => σ)).map (frozen G n)) :=
        (Measure.isProbabilityMeasure_map_iff (frozen_measurable mG n).aemeasurable).mpr inferInstance
      rw [frozen_law_succ mF, frozen_law_succ mG, ih]
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      rw [extend_lintegral mF _ n hf, extend_lintegral mG _ n hf]
      simp only [same]
  have p1 : IsProbabilityMeasure ((μ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map (fun ω k => path F ω.1 ω.2 k)) :=
    (Measure.isProbabilityMeasure_map_iff (whole_measurable mF).aemeasurable).mpr inferInstance
  -- so have the whole paths
  refine IsProjectiveLimit.unique (P := fun I : Finset ℕ =>
    ((μ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map (fun ω k => path F ω.1 ω.2 k)).map I.restrict) (fun I => rfl) fun I => ?_
  change _ = ((μ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map (fun ω k => path F ω.1 ω.2 k)).map I.restrict
  rw [whole_restrict mF, whole_restrict mG, fr]

end Laws

end RTS.Paper.Thermostat
