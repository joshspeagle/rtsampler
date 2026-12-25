import RTS.Basics.LinearChains.ConvergenceInProbability
import RTS.Concentration.UnequalScales.SamplerStep

/-!
# Laws of large numbers for the group averages

This file belongs to `prop:f-unequal-steps`, the bias of the steps for unequal curvatures, in the second online appendix of the constant-speed
paper. Let `ζ` be a standard normal vector in dimension `D → ∞`.

* `small_products`: the averages of the products `u i * ζ i` over a group tend to zero in probability, if `u` is independent of `ζ` and `|u|² / D` is bounded in
  probability,
* `small_squares`: the averages of the squares `ζ i ^ 2` over a group tend to the fraction of the coordinates in this group.
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open RTS.CoordProb

namespace RTS.UnequalScales

section general

variable {J : Type*} {l : Filter J} {Ω Ω' : J → Type*} [∀ j, MeasurableSpace (Ω j)] [∀ j, MeasurableSpace (Ω' j)] {P : ∀ j, Measure (Ω j)}
  {F G : Type*} [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]

theorem small_prodMk {X : ∀ j, Ω j → F} {Y : ∀ j, Ω j → G} (hX : Small l P X) (hY : Small l P Y) : Small l P fun j ω => (X j ω, Y j ω) := by
  refine ((small_norm.mpr hX).add (small_norm.mpr hY)).of_le (.of_forall fun j ω => ?_)
  rw [Real.norm_of_nonneg (by positivity), Prod.norm_mk]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- Convergence in probability under an image measure. -/
theorem small_map {T : ∀ j, Ω j → Ω' j} (mT : ∀ j, Measurable (T j)) {X : ∀ j, Ω' j → F} (mX : ∀ j, Measurable fun ω => ‖X j ω‖)
    (h : Small l P fun j ω => X j (T j ω)) : Small l (fun j => (P j).map (T j)) X := fun ε hε => by
  refine (h ε hε).congr fun j => ?_
  rw [Measure.map_apply (mT j) (measurableSet_le measurable_const (mX j))]; rfl

/-- Convergence in probability of a function of the first one of two independent variables. -/
theorem small_fst {α : ∀ j, Measure (Ω j)} {β : ∀ j, Measure (Ω' j)} [∀ j, SFinite (α j)] [∀ j, IsProbabilityMeasure (β j)] {X : ∀ j, Ω j → F}
    (h : Small l α X) : Small l (fun j => (α j).prod (β j)) fun j q => X j q.1 := by
  have k : ∀ j, ((α j).prod (β j)).map Prod.fst = α j := fun j => by rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact Small.comp (Ω := fun j => Ω j × Ω' j) (P := fun j => (α j).prod (β j)) h (T := fun j => Prod.fst) (fun j => measurable_fst) (.of_forall k)

/-- Convergence in probability of a function of the second one of two independent variables. -/
theorem small_snd {α : ∀ j, Measure (Ω j)} {β : ∀ j, Measure (Ω' j)} [∀ j, IsProbabilityMeasure (α j)] [∀ j, SFinite (β j)] {X : ∀ j, Ω' j → F}
    (h : Small l β X) : Small l (fun j => (α j).prod (β j)) fun j q => X j q.2 := by
  have k : ∀ j, ((α j).prod (β j)).map Prod.snd = β j := fun j => by rw [Measure.map_snd_prod, measure_univ, one_smul]
  exact Small.comp (Ω := fun j => Ω j × Ω' j) (P := fun j => (α j).prod (β j)) h (T := fun j => Prod.snd) (fun j => measurable_snd) (.of_forall k)

/-- A family that converges in probability to a constant is bounded in probability. -/
theorem tight_of_small {X : ∀ j, Ω j → F} {x : F} (h : Small l P fun j ω => X j ω - x) : Tight l P X := by
  have := h.tight.add (tight_const (l := l) (P := P) x)
  simpa using this

end general

variable {ι : Type*} [DecidableEq ι] {d : ℕ}

theorem measurable_av {T : Type*} [MeasurableSpace T] {f f' : T → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hf' : Measurable f')
    (grp : Fin d → ι) (g : ι) : Measurable fun t => av grp (f t) (f' t) g := by
  unfold av
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun i _ => ?_) _
  split_ifs
  · fun_prop
  · exact measurable_const

/-- Chebyshev's inequality for the products of a fixed vector with a standard normal vector. -/
theorem cross_tail (grp : Fin d → ι) (u : EuclideanSpace ℝ (Fin d)) (g : ι) {ε : ℝ} (hε : 0 < ε) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {ζ | ε ≤ ‖av grp u ζ g‖} ≤ ENNReal.ofReal (av grp u u g / d / ε ^ 2) := by
  obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace ℝ (Fin d), a = WithLp.toLp 2 fun i => if grp i = g then u i / d else 0 := ⟨_, rfl⟩
  have e : ∀ ζ, av grp u ζ g = innerSL ℝ a ζ := fun ζ => by
    rw [innerSL_apply_apply, PiLp.inner_apply, av, Finset.sum_div, ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : grp i = g
    · simp [h]; ring
    · simp [h]
  have n : ‖innerSL ℝ a‖ ^ 2 = av grp u u g / d := by
    rw [innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq, av, Finset.sum_div, Finset.sum_div, ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : grp i = g
    · simp [h]; ring
    · simp [h]
  have c := meas_ge_le_variance_div_sq (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d))) (innerSL ℝ a) 2 (by simp)) hε
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, n] at c
  simp only [sub_zero] at c
  refine le_trans (le_of_eq ?_) c
  congr 1; ext ζ
  simp only [mem_ofPred_eq, e, Real.norm_eq_abs]

/-- The variance of the square of a standard normal variable. Only its finiteness is used. -/
noncomputable def varSq : ℝ := Var[fun x : ℝ => x ^ 2; gaussianReal 0 1]

theorem memLp_sq : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
  have h : MemLp id ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine (h.integrable_norm_pow (by norm_num)).congr (.of_forall fun x => ?_)
  simp only [id, Real.norm_eq_abs]
  rw [← pow_mul, show 2 * 2 = 4 by norm_num, Even.pow_abs (by decide)]

theorem integral_sq_gaussian : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_of_integral_eq_zero (X := (id : ℝ → ℝ)) (μ := gaussianReal 0 1) (by fun_prop) (by simp)
  rw [variance_id_gaussianReal] at h
  simpa using h.symm

/-- Chebyshev's inequality for the sum of the squares of a standard normal vector over a group. -/
theorem sq_tail (hd : 0 < d) (grp : Fin d → ι) (g : ι) {ε : ℝ} (hε : 0 < ε) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {ζ | ε ≤ ‖av grp ζ ζ g - ((Finset.univ.filter fun i => grp i = g).card : ℝ) / d‖} ≤
      ENNReal.ofReal (varSq / d / ε ^ 2) := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨c, hc⟩ : ∃ c : Fin d → ℝ, c = fun i => if grp i = g then 1 / (d : ℝ) else 0 := ⟨_, rfl⟩
  have mY : ∀ i, MemLp (fun x : ℝ => c i * x ^ 2) 2 (gaussianReal 0 1) := fun i => memLp_sq.const_mul _
  obtain ⟨X, hX⟩ : ∃ X : (Fin d → ℝ) → ℝ, X = ∑ i, fun ω : Fin d → ℝ => c i * ω i ^ 2 := ⟨_, rfl⟩
  have e : ∀ ω : Fin d → ℝ, av grp (WithLp.toLp 2 ω) (WithLp.toLp 2 ω) g = X ω := fun ω => by
    rw [hX, Finset.sum_apply, av, Finset.sum_div, hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : grp i = g
    · simp [h]; ring
    · simp [h]
  have mX : MemLp X 2 (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
    rw [hX]; exact memLp_finsetSum' _ fun i _ => (mY i).comp_measurePreserving (measurePreserving_eval _ i)
  have mean : ∫ ω, X ω ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) = ((Finset.univ.filter fun i => grp i = g).card : ℝ) / d := by
    simp only [hX, Finset.sum_apply]
    have mi : ∀ i ∈ Finset.univ, Integrable (fun ω : Fin d → ℝ => c i * ω i ^ 2) (Measure.pi fun _ : Fin d => gaussianReal 0 1) := fun i _ =>
      ((mY i).comp_measurePreserving (measurePreserving_eval _ i)).integrable one_le_two
    rw [integral_finsetSum _ mi]
    have : ∀ i : Fin d, ∫ ω : Fin d → ℝ, c i * ω i ^ 2 ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) = c i := fun i => by
      rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (i := i) (f := fun x : ℝ => c i * x ^ 2) (by fun_prop),
        integral_const_mul, integral_sq_gaussian, mul_one]
    simp only [this]
    simp only [hc]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]; ring
  have var : Var[X; Measure.pi fun _ : Fin d => gaussianReal 0 1] ≤ varSq / d := by
    rw [hX, variance_sum_pi mY]
    calc ∑ i, Var[fun x : ℝ => c i * x ^ 2; gaussianReal 0 1] ≤ ∑ _i : Fin d, (1 / (d : ℝ)) ^ 2 * varSq := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [variance_const_mul]
          refine mul_le_mul_of_nonneg_right ?_ (variance_nonneg _ _)
          rw [hc]
          by_cases h : grp i = g
          · simp [h]
          · simp [h]
      _ = varSq / d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have key := (meas_ge_le_variance_div_sq mX hε).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right var (by positivity)))
  have mt : Measurable fun ω : Fin d → ℝ => (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d)) := WithLp.measurable_toLp 2 _
  have mS : MeasurableSet {ζ : EuclideanSpace ℝ (Fin d) | ε ≤ ‖av grp ζ ζ g - ((Finset.univ.filter fun i => grp i = g).card : ℝ) / d‖} :=
    measurableSet_le measurable_const ((measurable_av measurable_id measurable_id grp g).sub_const _).norm
  rw [← map_pi_eq_stdGaussian, Measure.map_apply mt mS]
  refine le_trans (le_of_eq ?_) key
  congr 1
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, e, mean, Real.norm_eq_abs]

/-! ### Convergence in probability -/

variable {J : Type*} {l : Filter J} {D : J → ℕ} {grp : ∀ j, Fin (D j) → ι}

theorem tendsto_div_dim (hD : Tendsto D l atTop) (c e : ℝ) : Tendsto (fun j => ENNReal.ofReal (c / D j / e)) l (𝓝 0) := by
  have h : Tendsto (fun j => c / (D j : ℝ) / e) l (𝓝 0) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hD).const_div_atTop c |>.div_const e
  simpa using ENNReal.tendsto_ofReal h

/-- **Products with an independent normal vector average out.** -/
theorem small_products (hD : Tendsto D l atTop) {T : J → Type*} [∀ j, MeasurableSpace (T j)] {ν : ∀ j, Measure (T j)} [∀ j, IsProbabilityMeasure (ν j)]
    {U : ∀ j, T j → EuclideanSpace ℝ (Fin (D j))} (mU : ∀ j, Measurable (U j)) (g : ι) (hU : Tight l ν fun j t => av (grp j) (U j t) (U j t) g) :
    Small l (fun j => (ν j).prod (stdGaussian (EuclideanSpace ℝ (Fin (D j))))) fun j q => av (grp j) (U j q.1) q.2 g := fun ε hε => by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨M, M0, hM⟩ := hU (δ / 2) (ENNReal.half_pos hδ.ne')
  filter_upwards [hM, ENNReal.tendsto_nhds_zero.mp (tendsto_div_dim hD M (ε ^ 2)) (δ / 2) (ENNReal.half_pos hδ.ne')] with j h1 h2
  have mS : MeasurableSet {q : T j × EuclideanSpace ℝ (Fin (D j)) | ε ≤ ‖av (grp j) (U j q.1) q.2 g‖} :=
    measurableSet_le measurable_const (measurable_av ((mU j).comp measurable_fst) measurable_snd (grp j) g).norm
  have mM : MeasurableSet {t | M ≤ ‖av (grp j) (U j t) (U j t) g‖} := measurableSet_le measurable_const (measurable_av (mU j) (mU j) (grp j) g).norm
  rw [Measure.prod_apply mS]
  refine (lintegral_mono (g := fun t => {t | M ≤ ‖av (grp j) (U j t) (U j t) g‖}.indicator 1 t + ENNReal.ofReal (M / D j / ε ^ 2)) fun t => ?_).trans ?_
  · by_cases ht : t ∈ {t | M ≤ ‖av (grp j) (U j t) (U j t) g‖}
    · simp only [indicator_of_mem ht, Pi.one_apply]
      exact prob_le_one.trans (self_le_add_right _ _)
    · simp only [indicator_of_notMem ht, zero_add]
      refine (cross_tail (grp j) (U j t) g hε).trans (ENNReal.ofReal_le_ofReal ?_)
      have : av (grp j) (U j t) (U j t) g ≤ M := (le_abs_self _).trans (not_le.mp ht).le
      gcongr
  · rw [lintegral_add_right _ measurable_const, lintegral_indicator_one mM, lintegral_const, measure_univ, mul_one]
    exact (add_le_add h1 h2).trans_eq (ENNReal.add_halves δ)

/-- **The squares of a normal vector average to the fraction of the group.** -/
theorem small_squares (hD : Tendsto D l atTop) (g : ι) {p : ℝ}
    (hp : Tendsto (fun j => ((Finset.univ.filter fun i => grp j i = g).card : ℝ) / D j) l (𝓝 p)) :
    Small l (fun j => stdGaussian (EuclideanSpace ℝ (Fin (D j)))) fun j ζ => av (grp j) ζ ζ g - p := by
  have a : Small l (fun j => stdGaussian (EuclideanSpace ℝ (Fin (D j)))) fun j ζ =>
      av (grp j) ζ ζ g - ((Finset.univ.filter fun i => grp j i = g).card : ℝ) / D j := fun ε hε =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_div_dim hD varSq (ε ^ 2)) (.of_forall fun _ => zero_le)
      ((hD.eventually_gt_atTop 0).mono fun j hj => sq_tail hj (grp j) g hε)
  have b : Small l (fun j => stdGaussian (EuclideanSpace ℝ (Fin (D j)))) fun j _ =>
      ((Finset.univ.filter fun i => grp j i = g).card : ℝ) / D j - p := small_det (by simpa using hp.sub_const p)
  simpa using a.add b

end RTS.UnequalScales
