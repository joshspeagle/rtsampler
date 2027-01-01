import RTS.Paper.Thermostat.NormalMoments
import RTS.Accuracy.BiasSize.IndependentDrawsField

/-!
# The mean of a kick (from the text of `sec:thermostat`, with `prop:s-skewed`(i) of the Online Supplement)

The section `sec:thermostat` of the paper explains why the friction acts before the kick:

> Whenever per-observation gradients are skewed, `E[Ẑ ζ̄ | y] ≠ 0`, shifting the stationary posterior mean by `O(h²)`. Applying empirical
> friction strictly before the kick restricts `Ẑ` to act on pre-kick velocity `v`, which is conditionally independent of the fresh mini-batch
> given midpoint `y`. Pre-kick placement therefore preserves exact conditional mean kicks under arbitrary skewness.

The Online Supplement calculates the mean of the product (`eq:s-skew`). If `ζ` is the error of a single estimate and `ζ̄` is the error of the
batch mean, then `E[Ẑ h ζ̄] = (h³ / B²) E[ζ |ζ|²]`. Its proposition `prop:s-skewed` also contains the shifts of the two other methods, and their
formal versions are in the folder `RTS/Directional/OtherKicks` of the archive.

**Where to look.** `skewed_product` is this identity. `kick_mean` is the last sentence of the quote: the mean of the kick of Algorithm 1 is
`E[K] v + h s`, where `K` is the damping matrix and `s` is the mean of the estimates `g_j`. `positions_mean` says what follows on a normal
posterior: the mean of the positions of Algorithm 1 converges to the mean `m` of the posterior.

**Notation.** In `skewed_product` the set `J` is the whole batch, so `B = |J|`. The errors `ζ (β j)` are independent draws with the
distribution of the error `ζ i`, where `i` has the distribution `p` on a finite set. `sampleMean` is `ζ̄`, and `singleCov` is the estimate `Ẑ`
of (14), `eq:one-estimate`, which depends only on the errors. In the other two statements the batch has two halves, as in `Algorithm.lean`.

**Differences from the text.** The errors in `skewed_product` have finitely many values, as they have for data. The paper does not state
`positions_mean` as a theorem. It follows from the proof of the step rule in the appendix `app:rule`, where the first condition of (24)
suffices. Here the condition is `h² λ_max(H) ≤ 1`.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type*} [Fintype J]

/-- The mean `ζ̄` of the vectors `ζ j`. -/
noncomputable def sampleMean (ζ : J → E) : E := (Fintype.card J : ℝ)⁻¹ • ∑ j, ζ j

/-- **The single estimate** `Ẑ = h² / (B (B - 1)) ∑_j (ζ_j - ζ̄)(ζ_j - ζ̄)ᵀ` from the whole batch, with `B = |J|`. -/
noncomputable def singleCov (h : ℝ) (ζ : J → E) : E →L[ℝ] E :=
  (h ^ 2 / (Fintype.card J * (Fintype.card J - 1))) • ∑ j, outer (ζ j - sampleMean ζ)

/-! ### These definitions are those of the archive -/

section Bridge

theorem singleCov_apply [Fintype ι] [DecidableEq J] (h : ℝ) (e : ι → E) (β : J → ι) (x : E) :
    singleCov h (fun j => e (β j)) x = h ^ 2 • BatchVar.Zh e 1 β x := by
  rw [BatchVar.Zh_apply, smul_smul, one_pow, mul_one_div]
  simp only [singleCov, smul_apply, _root_.sum_apply, outer_apply]
  rfl

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The mean of a function of independent draws is a finite sum. -/
theorem integral_draws {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [DecidableEq J] (p : Measure ι)
    [IsProbabilityMeasure p] (f : (J → ι) → F) :
    ∫ β, f β ∂(Measure.pi fun _ : J => p) = ∑ β, BatchVar.pr (fun i => p.real {i}) β • f β := by
  have := integral_first p f
  rwa [batchLaw, integral_fun_fst, probReal_univ, one_smul] at this

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The covariance of one entry of the estimate and one component of the mean, from the diagonal entries in the archive. -/
theorem entry_mean [DecidableEq J] {w : ι → ℝ} {e : ι → E} (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • e i = 0) (hB : 2 ≤ Fintype.card J) (c u : E) :
    ∑ β : J → ι, BatchVar.pr w β * (⟪BatchVar.Zh e 1 β c, u⟫ * ⟪BatchVar.av e β, u⟫) =
      (∑ i, w i * (⟪e i, c⟫ * ⟪e i, u⟫ ^ 2)) / Fintype.card J ^ 2 := by
  have t := fun a : E => ExplThird.Zh_three (J := J) w1 m0 hB a u
  have s : ∀ β : J → ι, ⟪BatchVar.Zh e 1 β c, u⟫ * ⟪BatchVar.av e β, u⟫ =
      1 / 2 * (⟪BatchVar.Zh e 1 β (c + u), c + u⟫ * ⟪BatchVar.av e β, u⟫) - 1 / 2 * (⟪BatchVar.Zh e 1 β c, c⟫ * ⟪BatchVar.av e β, u⟫) -
        1 / 2 * (⟪BatchVar.Zh e 1 β u, u⟫ * ⟪BatchVar.av e β, u⟫) := fun β => by
    have : ⟪BatchVar.Zh e 1 β u, c⟫ = ⟪BatchVar.Zh e 1 β c, u⟫ := by rw [BatchVar.Zh_sym, real_inner_comm]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, this]; ring
  have r : ∑ β : J → ι, BatchVar.pr w β * (⟪BatchVar.Zh e 1 β c, u⟫ * ⟪BatchVar.av e β, u⟫) =
      1 / 2 * BatchVar.Ex w (fun β : J → ι => ⟪BatchVar.Zh e 1 β (c + u), c + u⟫ * ⟪BatchVar.av e β, u⟫) -
        1 / 2 * BatchVar.Ex w (fun β : J → ι => ⟪BatchVar.Zh e 1 β c, c⟫ * ⟪BatchVar.av e β, u⟫) -
        1 / 2 * BatchVar.Ex w (fun β : J → ι => ⟪BatchVar.Zh e 1 β u, u⟫ * ⟪BatchVar.av e β, u⟫) := by
    simp only [s, BatchVar.Ex, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun β _ => by ring
  rw [r, t, t, t]
  have k : 1 / 2 * ExplThird.tri w e (c + u) u - 1 / 2 * ExplThird.tri w e c u - 1 / 2 * ExplThird.tri w e u u =
      ∑ i, w i * (⟪e i, c⟫ * ⟪e i, u⟫ ^ 2) := by
    simp only [ExplThird.tri, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [inner_add_right]; ring
  rw [← k]; ring

end Bridge

/-! ### The identity -/

variable [FiniteDimensional ℝ E] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **The product of the single estimate and the noise of the same batch**: `E[Ẑ h ζ̄] = (h³ / B²) E[ζ |ζ|²]` for errors with mean
zero. -/
theorem skewed_product (hB : 2 ≤ Fintype.card J) (p : Measure ι) [IsProbabilityMeasure p] (ζ : ι → E) (mean_zero : ∫ i, ζ i ∂p = 0) (h : ℝ) :
    ∫ β : J → ι, singleCov h (fun j => ζ (β j)) (h • sampleMean fun j => ζ (β j)) ∂(Measure.pi fun _ : J => p) =
      (h ^ 3 / Fintype.card J ^ 2) • ∫ i, ‖ζ i‖ ^ 2 • ζ i ∂p := by
  classical
  have m0 : ∑ i, p.real {i} • ζ i = 0 := by rw [← integral_fintype Integrable.of_finite]; exact mean_zero
  let b := stdOrthonormalBasis ℝ E
  rw [integral_draws, integral_fintype Integrable.of_finite]
  refine ext_inner_right ℝ fun c => ?_
  have l : ∀ β : J → ι, ⟪BatchVar.pr (fun i => p.real {i}) β • singleCov h (fun j => ζ (β j)) (h • sampleMean fun j => ζ (β j)), c⟫ =
      h ^ 3 * ∑ k, BatchVar.pr (fun i => p.real {i}) β * (⟪BatchVar.Zh ζ 1 β c, b k⟫ * ⟪BatchVar.av ζ β, b k⟫) := fun β => by
    have a : ⟪BatchVar.Zh ζ 1 β (BatchVar.av ζ β), c⟫ = ∑ k, ⟪BatchVar.Zh ζ 1 β c, b k⟫ * ⟪BatchVar.av ζ β, b k⟫ := by
      rw [BatchVar.Zh_sym, real_inner_comm, ← b.sum_inner_mul_inner]
      exact sum_congr rfl fun k _ => by rw [real_inner_comm (BatchVar.av ζ β)]
    have v : (sampleMean fun j => ζ (β j)) = BatchVar.av ζ β := rfl
    rw [singleCov_apply, v, map_smul, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, a, ← mul_sum]; ring
  rw [sum_inner]
  simp only [l]
  rw [← mul_sum, sum_comm]
  simp only [entry_mean (weights_sum (p := p)) m0 hB]
  rw [real_inner_smul_left, sum_inner, ← sum_div, sum_comm]
  have r : ∀ i, ∑ k, p.real {i} * (⟪ζ i, c⟫ * ⟪ζ i, b k⟫ ^ 2) = ⟪p.real {i} • ‖ζ i‖ ^ 2 • ζ i, c⟫ := fun i => by
    have n : ∑ k, ⟪ζ i, b k⟫ ^ 2 = ‖ζ i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
      exact sum_congr rfl fun k _ => by rw [real_inner_comm (ζ i) (b k), pow_two]
    rw [← mul_sum, ← mul_sum, n, real_inner_smul_left, real_inner_smul_left]; ring
  simp only [r]
  ring

/-! ### The mean of the kick of Algorithm 1 -/

omit [FiniteDimensional ℝ E] in
/-- The mean of the average of a batch is the mean of a single estimate. -/
theorem batchMean_integral (hB : 2 ≤ Fintype.card J) (p : Measure ι) [IsProbabilityMeasure p] (g : ι → E) :
    ∫ b : (J → ι) × (J → ι), batchMean (fun j => g (b.1 j)) (fun j => g (b.2 j)) ∂batchLaw J p = ∫ i, g i ∂p := by
  classical
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this.ne'
  have one : ∀ j : J, ∫ β : J → ι, g (β j) ∂(Measure.pi fun _ : J => p) = ∫ i, g i ∂p := fun j =>
    integral_comp_eval (μ := fun _ : J => p) (i := j) (Integrable.of_finite (f := g)).aestronglyMeasurable
  have h1 : ∀ j : J, ∫ b : (J → ι) × (J → ι), g (b.1 j) ∂batchLaw J p = ∫ i, g i ∂p := fun j => by
    rw [batchLaw, integral_fun_fst (fun β : J → ι => g (β j)), probReal_univ, one_smul, one]
  have h2 : ∀ j : J, ∫ b : (J → ι) × (J → ι), g (b.2 j) ∂batchLaw J p = ∫ i, g i ∂p := fun j => by
    rw [batchLaw, integral_fun_snd (fun β : J → ι => g (β j)), probReal_univ, one_smul, one]
  simp only [batchMean]
  rw [integral_smul, integral_add Integrable.of_finite Integrable.of_finite, integral_finsetSum _ fun _ _ => Integrable.of_finite,
    integral_finsetSum _ fun _ _ => Integrable.of_finite]
  simp only [h1, h2, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← add_smul, ← two_mul, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero n0), one_smul]

omit [FiniteDimensional ℝ E] [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Linearity of the mean, for random matrices `A b` and random vectors `y b`. -/
theorem integral_kick {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (A : Ω → E →L[ℝ] E) (y : Ω → E) (h : ℝ) (v : E) : ∫ b, (A b v + h • y b) ∂P = (∫ b, A b ∂P) v + h • ∫ b, y b ∂P := by
  have a : Integrable A P := Integrable.of_finite
  have i1 : Integrable (fun b => A b v) P := Integrable.of_finite
  have i2 : Integrable (fun b => h • y b) P := Integrable.of_finite
  rw [integral_add i1 i2, integral_smul, ContinuousLinearMap.integral_apply a]

/-- **The mean of the kick is `E[K] v + h s`**, where `s` is the mean of the estimates `g i` and `K` is the damping matrix of the batch. No moment
of the errors except for their mean enters the second term. -/
theorem kick_mean (hB : 2 ≤ Fintype.card J) (p : Measure ι) [IsProbabilityMeasure p] (g : ι → E) (h : ℝ) (v : E) :
    ∫ b : (J → ι) × (J → ι), kick h (fun j => g (b.1 j)) (fun j => g (b.2 j)) v ∂batchLaw J p =
      (∫ b : (J → ι) × (J → ι), damping (cut (halfCov h fun j => g (b.1 j))) (cut (halfCov h fun j => g (b.2 j))) ∂batchLaw J p) v +
        h • ∫ i, g i ∂p := by
  have e := integral_kick (batchLaw J p) (fun b : (J → ι) × (J → ι) => damping (cut (halfCov h fun j => g (b.1 j)))
    (cut (halfCov h fun j => g (b.2 j)))) (fun b => batchMean (fun j => g (b.1 j)) fun j => g (b.2 j)) h v
  rw [batchMean_integral hB p g] at e
  exact e

/-! ### The mean of the positions -/

variable [MeasurableSpace E] [BorelSpace E] {p : Measure ι} [IsProbabilityMeasure p] {H Hinv : E →L[ℝ] E} {ζ : ι → E} {γ h : ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace E] in
theorem lin_position (m a : E) (q : E × E) : NoiseLimit.lin m (a, 0) q = ⟪a, q.1 - m⟫ := by simp [NoiseLimit.lin]

/-- The positions have finite second moments. -/
theorem positions_memLp (A : Setting J p H Hinv ζ γ) (m : E) (start : Measure (State E)) [IsProbabilityMeasure start]
    (hs : MemLp id 2 start) (k : ℕ) : MemLp (fun ω => (state h γ (normalScore H m ζ) k ω).1) 2 (runLaw J p start) := by
  classical
  have w0 : ∀ i, 0 ≤ p.real {i} := fun i => measureReal_nonneg
  have T := CutSharp.half_batch (J := J) (h := h) w0 weights_sum A.mean0 A.batch
  have p0 : ∀ b, 0 ≤ CutSharp.pp (BatchVar.pr (J := J) fun i => p.real {i}) b := fun b => mul_nonneg (T.p0 _) (T.p0 _)
  have p1 : ∑ b, CutSharp.pp (BatchVar.pr (J := J) fun i => p.real {i}) b = 1 := by
    rw [Fintype.sum_prod_type]; simp only [CutSharp.pp, ← mul_sum, T.p1, mul_one]
  have f2 : NoiseLimit.Fin2 m (HalvesRule.run J (fun i => p.real {i}) ζ H m h γ start k) := by
    rw [HalvesRule.run_eq A.batch]; exact NfxForm.fin2_law p0 p1 (fin2 hs) k
  have ms : Measurable (state (J := J) h γ (normalScore H m ζ) k) := path_measurable (step_measurable normalScore_measurable h γ) k
  refine memLp_of_forms fun a => ?_
  have L : MemLp (fun ω => ⟪a, (state h γ (normalScore H m ζ) k ω).1 - m⟫) 2 (runLaw J p start) := by
    have := f2.2 (a, 0)
    rw [← normal_law, memLp_map_measure_iff (NoiseLimit.lin_meas _).aestronglyMeasurable ms.aemeasurable] at this
    exact this.congr_norm (((by fun_prop : Measurable fun q : E × E => ⟪a, q.1 - m⟫).comp ms).aestronglyMeasurable)
      (.of_forall fun ω => by rw [Function.comp_apply, lin_position])
  refine (L.add (memLp_const ⟪a, m⟫)).congr_norm ((by fun_prop : Measurable fun q : E × E => ⟪a, q.1⟫).comp ms).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Pi.add_apply, ← inner_add_right, sub_add_cancel]

/-- **The mean of the positions converges to the mean of the posterior.** The posterior is `N(m, H⁻¹)`, the errors do not depend on the position and
may have any distribution with mean zero, and `h² λ_max(H) ≤ 1`. -/
theorem positions_mean (setting : Setting J p H Hinv ζ γ) (m : E) (hh : 0 < h) (curvature : h ^ 2 * largestEigenvalue H ≤ 1)
    (start : Measure (State E)) [IsProbabilityMeasure start] (finite : MemLp id 2 start) :
    Tendsto (fun k => ∫ ω, (state h γ (normalScore H m ζ) k ω).1 ∂runLaw J p start) atTop (𝓝 m) := by
  classical
  have hH := form_le_largest setting.symm (sq_nonneg h) curvature
  let b := stdOrthonormalBasis ℝ E
  have ms : ∀ k, Measurable (state (J := J) h γ (normalScore H m ζ) k) := fun k =>
    path_measurable (step_measurable normalScore_measurable h γ) k
  have c : ∀ i, Tendsto (fun k => ⟪b i, ∫ ω, (state h γ (normalScore H m ζ) k ω).1 ∂runLaw J p start - m⟫) atTop (𝓝 0) := fun i => by
    refine (mean_converges (w := fun i => p.real {i}) (J := J) (fun _ => measureReal_nonneg) weights_sum setting.mean0 setting.batch setting.symm
      setting.pos' hh setting.friction (fun x => by simpa using hH x) (fin2 (m := m) finite) (b i, 0)).congr fun k => ?_
    have i1 : Integrable (fun ω => (state h γ (normalScore H m ζ) k ω).1) (runLaw J p start) :=
      (positions_memLp setting m start finite k).integrable one_le_two
    rw [← normal_law, integral_map (ms k).aemeasurable (NoiseLimit.lin_meas _).aestronglyMeasurable]
    simp only [lin_position]
    have i2 : Integrable (fun ω => (state h γ (normalScore H m ζ) k ω).1 - m) (runLaw J p start) := i1.sub (integrable_const m)
    rw [integral_inner i2, integral_sub i1 (integrable_const m)]
    simp
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_sq ?_)
  have s : ∀ y : E, ‖y‖ ^ 2 = ∑ i, ⟪b i, y⟫ ^ 2 := fun y => by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    exact sum_congr rfl fun k _ => by rw [real_inner_comm (b k) y, pow_two]
  simp only [s]
  simpa using tendsto_finsetSum univ fun i _ => (c i).pow 2

end RTS.Paper.Thermostat
