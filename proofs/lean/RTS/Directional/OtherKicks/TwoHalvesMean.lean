import RTS.Accuracy.Contraction.TwoHalvesContraction
import RTS.Directional.OtherKicks.StationaryMeans

/-!
# The posterior mean of the directional thermostat is exact (paper on the thermostat: `eq:kick`, `sec:relation`, online appendix: `sec:s-skewed`)

The target is `N(m, H⁻¹)`, and the errors of the scores have mean zero and do not depend on the position.

* `mean_exact`: a sampler whose random friction matrix multiplies only the old velocity has the exact mean `m` in every stationary law with finite
  first moments, at every step size. The friction matrix may depend on the errors of the same batch in any way.
* `thermostat_mean`: Algorithm 1, with the two halves of the batch, the cut of the eigenvalues at `ω` and the refresh, is such a sampler.
-/

open MeasureTheory Measure ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.OtherKicks

open CoordPath (Stat)
open AlgoTwo (est est_apply est_sym est_nonneg avg eb ev ev_nonneg)
open CutSharp (cutm hest damp2 algo2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Friction on the old velocity alone.** A step drifts to the midpoint `y = x + (h/2) v`, makes the kick `v₁ = K v + h (H (m - y) + n)`, drifts to
`y + (h/2) v₁` and refreshes the velocity, `v' = c v₁ + r ξ`. The random friction matrix `K`, the error `n` and the vector `ξ` belong to the draws `ω` of
the step, and they may depend on each other. If `n` and `ξ` have mean zero, then the mean position is `m` and the mean velocity is zero in
every stationary law with finite first moments. -/
theorem mean_exact {Ω : Type*} [MeasurableSpace Ω] {N : Measure Ω} [IsProbabilityMeasure N] {K : Ω → E →L[ℝ] E} {n ξ : Ω → E}
    (iK : Integrable K N) (hn : HasMean N n 0) (hξ : HasMean N ξ 0) (H : E ≃L[ℝ] E) (m : E) {h c r : ℝ} (h0 : 0 < h) (c0 : 0 ≤ c)
    {Φ : (E × E) × Ω → E × E} (mΦ : Measurable Φ)
    (h1 : ∀ q, (Φ q).1 = q.1.1 + (h / 2) • q.1.2 +
      (h / 2) • (K q.2 q.1.2 + h • (H (m - (q.1.1 + (h / 2) • q.1.2)) + n q.2)))
    (h2 : ∀ q, (Φ q).2 = c • (K q.2 q.1.2 + h • (H (m - (q.1.1 + (h / 2) • q.1.2)) + n q.2)) + r • ξ q.2)
    {μ : Measure (E × E)} [IsProbabilityMeasure μ] (st : Stat Φ N μ) (first : Integrable (fun z => z) μ) :
    ∫ z, z.1 ∂μ = m ∧ ∫ z, z.2 ∂μ = 0 := by
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ z, z.1 ∂μ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∫ z, z.2 ∂μ := ⟨_, rfl⟩
  have x1 : HasMean μ (fun z => z.1) X := ⟨first.fst, hX.symm⟩
  have v1 : HasMean μ (fun z => z.2) V := ⟨first.snd, hV.symm⟩
  have s1 : HasMean μ (fun z : E × E => (H : E →L[ℝ] E) (m - (z.1 + (h / 2) • z.2))) ((H : E →L[ℝ] E) (m - (X + (h / 2) • V))) :=
    (((HasMean.const m).add ((x1.add (v1.smul (h / 2))).smul (-1))).map (H : E →L[ℝ] E)).of_eq (fun z => by congr 1; module) (by congr 1; module)
  -- the mean of the kick
  obtain ⟨W, hW⟩ : ∃ W, W = (∫ ω, K ω ∂N) V + h • ((H : E →L[ℝ] E) (m - (X + (h / 2) • V)) + 0) := ⟨_, rfl⟩
  have k : HasMean (μ.prod N) (fun q : (E × E) × Ω => K q.2 q.1.2 + h • ((H : E →L[ℝ] E) (m - (q.1.1 + (h / 2) • q.1.2)) + n q.2)) W :=
    ((v1.apply iK).add (((s1.fst (N := N)).add (hn.snd (N := μ))).smul h)).of_eq (fun _ => rfl) hW.symm
  have e1 := mean_next mΦ st measurable_fst
    ((((x1.fst (N := N)).add ((v1.fst (N := N)).smul (h / 2))).add (k.smul (h / 2))).of_eq (fun q => h1 q) rfl)
  have e2 := mean_next mΦ st measurable_snd (((k.smul c).add ((hξ.snd (N := μ)).smul r)).of_eq (fun q => h2 q) rfl)
  rw [← hX] at e1
  rw [← hV, smul_zero, add_zero] at e2
  have w : W = -V := by
    have z : (h / 2) • (V + W) = 0 := by linear_combination (norm := module) -e1
    exact eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp z).resolve_left (by positivity))
  have v0 : V = 0 := by
    have z : (1 + c) • V = 0 := by rw [w] at e2; linear_combination (norm := module) e2
    exact (smul_eq_zero.mp z).resolve_left (by positivity)
  have x0 : (H : E →L[ℝ] E) (m - X) = 0 := by
    rw [w, v0] at hW
    simp only [neg_zero, map_zero, zero_add, smul_zero, add_zero] at hW
    exact (smul_eq_zero.mp hW.symm).resolve_left h0.ne'
  have x2 : m - X = 0 := H.injective (by rw [map_zero]; exact x0)
  exact ⟨by rw [← hX]; exact (sub_eq_zero.mp x2).symm, by rw [← hV]; exact v0⟩

/-! ### The friction matrix of Algorithm 1 -/

variable {J : Type*} [Fintype J] {h γ ω : ℝ}

/-- The cut estimate from one half of the batch. -/
noncomputable def half (h ω : ℝ) (ε : J → E) : E →L[ℝ] E := cutm ω (hest h ε)

/-- **The friction matrix of Algorithm 1**, `I - (X₁ + X₂)/4 - (X₁ - X₂)²/32` for the cut estimates `X₁` and `X₂` of the two halves. -/
noncomputable def friction (h ω : ℝ) (ε : (J → E) × (J → E)) : E →L[ℝ] E :=
  1 - (1 / 4 : ℝ) • (half h ω ε.1 + half h ω ε.2) - (1 / 32 : ℝ) • ((half h ω ε.1 - half h ω ε.2) * (half h ω ε.1 - half h ω ε.2))

theorem hest_sym (h : ℝ) (ε : J → E) (x y : E) : ⟪hest h ε x, y⟫ = ⟪x, hest h ε y⟫ := by
  change ⟪(1 / 2 : ℝ) • est h ε x, y⟫ = ⟪x, (1 / 2 : ℝ) • est h ε y⟫
  rw [real_inner_smul_left, real_inner_smul_right, est_sym]

theorem hest_nonneg (h : ℝ) (ε : J → E) (x : E) : 0 ≤ ⟪hest h ε x, x⟫ := by
  change 0 ≤ ⟪(1 / 2 : ℝ) • est h ε x, x⟫
  rw [real_inner_smul_left]; exact mul_nonneg (by norm_num) (est_nonneg h ε x)

theorem hest_continuous (h : ℝ) (x : E) : Continuous fun ε : J → E => hest h ε x := by
  have : ∀ ε : J → E, hest h ε x = (1 / 2 : ℝ) • ∑ j, ⟪AlgoTwo.qv h ε j, x⟫ • AlgoTwo.qv h ε j := fun ε => by rw [← est_apply]; rfl
  simp only [this, AlgoTwo.qv, avg]
  fun_prop

/-- The cut estimate is a continuous function of the errors. -/
theorem half_continuous (h ω : ℝ) : Continuous fun ε : J → E => half h ω ε := by
  refine continuous_clm_apply.mpr fun x => continuous_iff_continuousAt.mpr fun ε => ?_
  have c : Continuous fun ε' : J → E => √(RateCut.hs (hest h ε' - hest h ε)) * ‖x‖ := by
    refine (Real.continuous_sqrt.comp ?_).mul continuous_const
    change Continuous fun ε' : J → E => ∑ i, ‖hest h ε' (stdOrthonormalBasis ℝ E i) - hest h ε (stdOrthonormalBasis ℝ E i)‖ ^ 2
    exact continuous_finsetSum _ fun i _ => (((hest_continuous h _).sub continuous_const).norm.pow 2)
  have z : √(RateCut.hs (hest h ε - hest h ε)) * ‖x‖ = 0 := by simp [RateCut.hs]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun ε' => ?_) (z ▸ c.tendsto ε))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (RateCut.hs_nonneg _)]
  have s : ∀ u v, ⟪(half h ω ε' - half h ω ε) u, v⟫ = ⟪u, (half h ω ε' - half h ω ε) v⟫ := fun u v => by
    change ⟪half h ω ε' u - half h ω ε u, v⟫ = ⟪u, half h ω ε' v - half h ω ε v⟫
    rw [inner_sub_left, inner_sub_right, half, half, cutm, cutm, CutRule.diag_sym, CutRule.diag_sym]
  exact (RateCut.le_hs s x).trans (mul_le_mul_of_nonneg_right (RateCut.hs_cut (hest_sym h ε') (hest_sym h ε)) (sq_nonneg _))

/-- The eigenvalues of the cut estimate are between `0` and `ω`. -/
theorem half_norm_le (h : ℝ) (ω0 : 0 ≤ ω) (ε : J → E) : ‖half h ω ε‖ ≤ ω := by
  refine ContinuousLinearMap.opNorm_le_bound _ ω0 fun x => le_of_sq_le_sq ?_ (by positivity)
  rw [half, cutm, CutRule.diag_norm, mul_pow, ← (eb (hest h ε)).sum_sq_inner_right x, mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact pow_le_pow_left₀ (le_min (ev_nonneg (hest_sym h ε) (hest_nonneg h ε) i) ω0) (min_le_right _ _) 2

theorem friction_continuous (h ω : ℝ) : Continuous (friction (J := J) (E := E) h ω) := by
  have c₁ : Continuous fun ε : (J → E) × (J → E) => half h ω ε.1 := (half_continuous h ω).comp continuous_fst
  have c₂ : Continuous fun ε : (J → E) × (J → E) => half h ω ε.2 := (half_continuous h ω).comp continuous_snd
  exact (continuous_const.sub ((c₁.add c₂).const_smul (1 / 4 : ℝ))).sub (((c₁.sub c₂).mul (c₁.sub c₂)).const_smul (1 / 32 : ℝ))

theorem friction_norm_le (h : ℝ) (ω0 : 0 ≤ ω) (ε : (J → E) × (J → E)) : ‖friction h ω ε‖ ≤ 1 + ω + ω ^ 2 := by
  have a := half_norm_le h ω0 ε.1
  have b := half_norm_le h ω0 ε.2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have p : ∀ (A : E →L[ℝ] E) (y : E), ‖A‖ ≤ ω → ‖A y‖ ≤ ω * ‖y‖ := fun A y hA => (A.le_opNorm y).trans (by gcongr)
  have pa := p _ x a
  have pb := p _ x b
  obtain ⟨d, hd⟩ : ∃ d, d = half h ω ε.1 x - half h ω ε.2 x := ⟨_, rfl⟩
  have dn : ‖d‖ ≤ 2 * ω * ‖x‖ := by rw [hd]; exact (norm_sub_le _ _).trans (by linarith)
  have qa := (p _ d a).trans (mul_le_mul_of_nonneg_left dn ω0)
  have qb := (p _ d b).trans (mul_le_mul_of_nonneg_left dn ω0)
  have e : friction h ω ε x = x - (1 / 4 : ℝ) • (half h ω ε.1 x + half h ω ε.2 x) - (1 / 32 : ℝ) • (half h ω ε.1 d - half h ω ε.2 d) := by
    rw [hd]; rfl
  have t1 := norm_sub_le (x - (1 / 4 : ℝ) • (half h ω ε.1 x + half h ω ε.2 x)) ((1 / 32 : ℝ) • (half h ω ε.1 d - half h ω ε.2 d))
  have t2 := norm_sub_le x ((1 / 4 : ℝ) • (half h ω ε.1 x + half h ω ε.2 x))
  have t3 := norm_add_le (half h ω ε.1 x) (half h ω ε.2 x)
  have t4 := norm_sub_le (half h ω ε.1 d) (half h ω ε.2 d)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at t1 t2
  rw [e]
  have n0 : 0 ≤ ω * ‖x‖ := by positivity
  have n1 : 0 ≤ ω * (ω * ‖x‖) := by positivity
  nlinarith

/-! ### The algorithm -/

/-- **One step of Algorithm 1** for the target `N(m, H⁻¹)`: the scores of the two halves of the batch are `H (m - y) + ε j`, with errors `ε` that do not
depend on the position `y`. The other draw is the standard normal vector of the refresh, and `ω` is the cut of the eigenvalues. -/
noncomputable def thermostat (H : E →L[ℝ] E) (m : E) (h γ ω : ℝ) (q : (E × E) × ((J → E) × (J → E)) × E) : E × E :=
  algo2 h γ ω (fun y j => H (m - y) + q.2.1.1 j) (fun y j => H (m - y) + q.2.1.2 j) q.1.1 q.1.2 q.2.2

variable (J) in
/-- The law of the draws of a step: independent errors with the law `ν` in both halves, and a standard normal vector. -/
noncomputable def thermostatDraws (ν : Measure E) : Measure (((J → E) × (J → E)) × E) := ((batch J ν).prod (batch J ν)).prod (stdGaussian E)

theorem avg_shift [Nonempty J] (s : E) (ε : J → E) : avg (fun j => s + ε j) = s + mean ε := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, sum_add_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ n0, one_smul, mean]

/-- The estimates do not depend on the score. -/
theorem hest_shift [Nonempty J] (h : ℝ) (s : E) (ε : J → E) : hest h (fun j => s + ε j) = hest h ε := by
  have a : avg ε = mean ε := rfl
  have q : ∀ j, AlgoTwo.qv h (fun j => s + ε j) j = AlgoTwo.qv h ε j := fun j => by
    rw [AlgoTwo.qv, AlgoTwo.qv, avg_shift, a]; congr 1; abel
  rw [hest, hest, est, est]
  simp only [q]

/-- The step in terms of the friction matrix, which multiplies the old velocity alone. -/
theorem thermostat_eq [Nonempty J] (H : E →L[ℝ] E) (m : E) (q : (E × E) × ((J → E) × (J → E)) × E) :
    thermostat H m h γ ω q = (q.1.1 + (h / 2) • q.1.2 + (h / 2) • (friction h ω q.2.1 q.1.2 +
        h • (H (m - (q.1.1 + (h / 2) • q.1.2)) + (1 / 2 : ℝ) • (mean q.2.1.1 + mean q.2.1.2))),
      Real.exp (-γ * h) • (friction h ω q.2.1 q.1.2 + h • (H (m - (q.1.1 + (h / 2) • q.1.2)) + (1 / 2 : ℝ) • (mean q.2.1.1 + mean q.2.1.2))) +
        √(1 - Real.exp (-2 * γ * h)) • q.2.2) := by
  have k : damp2 h ω (fun j => H (m - (q.1.1 + (h / 2) • q.1.2)) + q.2.1.1 j) (fun j => H (m - (q.1.1 + (h / 2) • q.1.2)) + q.2.1.2 j) q.1.2 +
      (h / 2) • (avg (fun j => H (m - (q.1.1 + (h / 2) • q.1.2)) + q.2.1.1 j) + avg (fun j => H (m - (q.1.1 + (h / 2) • q.1.2)) + q.2.1.2 j)) =
      friction h ω q.2.1 q.1.2 + h • (H (m - (q.1.1 + (h / 2) • q.1.2)) + (1 / 2 : ℝ) • (mean q.2.1.1 + mean q.2.1.2)) := by
    have d : damp2 h ω (fun j => H (m - (q.1.1 + (h / 2) • q.1.2)) + q.2.1.1 j) (fun j => H (m - (q.1.1 + (h / 2) • q.1.2)) + q.2.1.2 j) q.1.2 =
        friction h ω q.2.1 q.1.2 := by simp only [damp2, hest_shift]; rfl
    rw [d, avg_shift, avg_shift]
    module
  simp only [thermostat, algo2, k]

theorem thermostat_measurable [Nonempty J] (H : E →L[ℝ] E) (m : E) (h γ ω : ℝ) : Measurable (thermostat (J := J) H m h γ ω) := by
  obtain ⟨F, hF⟩ : ∃ F : (J → E) × (J → E) → E →L[ℝ] E, F = friction h ω := ⟨_, rfl⟩
  have c : Continuous F := by rw [hF]; exact friction_continuous h ω
  have n : Continuous (mean : (J → E) → E) := mean_continuous
  refine Continuous.measurable ?_
  rw [funext (thermostat_eq (h := h) (γ := γ) (ω := ω) H m), ← hF]
  fun_prop

/-- **The posterior mean of Algorithm 1 is exact.** The target is `N(m, H⁻¹)`, and the errors of the scores have any law `ν` with mean zero that does not
depend on the position. In every stationary law with finite first moments the mean position is `m` and the mean velocity is zero, for every step size
`h > 0`, every refresh friction and every cut `ω ≥ 0`. -/
theorem thermostat_mean [Nonempty J] (H : E ≃L[ℝ] E) (m : E) (h0 : 0 < h) (ω0 : 0 ≤ ω) {ν : Measure E} [IsProbabilityMeasure ν]
    (finite : Integrable (fun e => e) ν) (mean_zero : ∫ e, e ∂ν = 0) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (thermostat (J := J) (H : E →L[ℝ] E) m h γ ω) (thermostatDraws J ν) μ) (first : Integrable (fun z => z) μ) :
    ∫ z, z.1 ∂μ = m ∧ ∫ z, z.2 ∂μ = 0 := by
  have p : IsProbabilityMeasure (thermostatDraws J ν) := by unfold thermostatDraws; infer_instance
  have hm : HasMean (batch J ν) (mean : (J → E) → E) 0 := by
    have i : ∀ j, Integrable (fun ε : J → E => ε j) (batch J ν) := fun j => batch_integrable (f := fun e : E => e) finite j
    refine ⟨(integrable_finsetSum _ fun j _ => i j).smul (Fintype.card J : ℝ)⁻¹, ?_⟩
    simp only [mean]
    rw [integral_smul, integral_finsetSum _ fun j _ => i j]
    have z : ∀ j : J, ∫ ε : J → E, ε j ∂batch J ν = 0 := fun j => by
      rw [batch_integral (f := fun x : E => x) (by fun_prop) j, mean_zero]
    simp [z]
  have hn : HasMean (thermostatDraws J ν) (fun ω => (1 / 2 : ℝ) • (mean ω.1.1 + mean ω.1.2)) 0 :=
    ((((hm.fst (N := batch J ν)).add (hm.snd (N := batch J ν))).smul (1 / 2)).fst (N := stdGaussian E)).of_eq (fun _ => rfl) (by simp)
  have hξ : HasMean (thermostatDraws J ν) (fun ω => ω.2) (0 : E) := (normal_mean (E := E)).snd
  have iK : Integrable (fun q : ((J → E) × (J → E)) × E => friction h ω q.1) (thermostatDraws J ν) :=
    Integrable.of_bound ((friction_continuous h ω).comp continuous_fst).aestronglyMeasurable (1 + ω + ω ^ 2)
      (.of_forall fun q => friction_norm_le h ω0 q.1)
  exact mean_exact iK hn hξ H m h0 (Real.exp_pos _).le (thermostat_measurable _ m h γ ω)
    (fun q => by rw [thermostat_eq]; rfl) (fun q => by rw [thermostat_eq]; rfl) st first

end RTS.OtherKicks
