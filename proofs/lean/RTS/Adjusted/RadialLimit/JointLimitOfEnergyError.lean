import RTS.Adjusted.RadialLimit.TrajectoryWithAnyLength
import RTS.Dynamics.ProductTargets.AcceptanceOfGaussian

/-!
# The start, the energy error and the proposal together (paper on constant-speed samplers, online appendix, `thm:f-tested`)

A trajectory on `N(0, I_D)`, `D = n + 1`, starts at `x ~ N(0, I_D)` with a uniform direction. The step is `h = ℓ D^{-1/4}` in the units of the
paper, and the number of steps is any sequence with `K h → ϑ`. For a position `x` the pair is `((|x|² - D)/√(2D), x₁)`.

* `one_trajectory`: the limits of the energy error and of the end along convergent starts and normal vectors.
* `joint_limit`: the pair of the start, the energy error and the pair of the proposal converge together in distribution.
* `error_law`, `acceptance_rate`: the normal limit of the energy error, and the limit of the mean of `min{1, e^{-W}}`.
* `step_limit`, `chain_limit`: the position with the test is a Markov chain, and its pairs converge to the limit chain.
* `rejection_expansion`: the rejection rate of the limit for small `ℓ`, with an explicit error.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.JointLimit

open Sampler GaussianStart RadialStep LargeNoise LargeLimitChain LargeFeller ReversibleChain LargeRadialChain LargeRadialLimit AnyLength
open ProductStart (dir dir_of dir_meas dir_law)

local notation "N" => gaussianReal 0 1

/-! ### Convergent starts and normal vectors -/

/-- The proposal of the limit chain from the pair `p.1 = (r, y)` with the normal numbers `p.2 = (ξ, ξ')`. -/
noncomputable def proposal (ℓ ϑ : ℝ) : R2 × (ℝ × ℝ) → R2 := prop (kap ℓ) (cos (√2 * ϑ)) (cos ϑ) (sin ϑ)

theorem continuous_proposal (ℓ ϑ : ℝ) : Continuous (proposal ℓ ϑ) := by unfold proposal prop p0; fun_prop

theorem sign (ϑ : ℝ) : ∃ σ : ℝ, |sin (√2 * ϑ)| * σ = sin (√2 * ϑ) ∧ σ ^ 2 = 1 := by
  rcases le_total 0 (sin (√2 * ϑ)) with h | h
  · exact ⟨1, by rw [abs_of_nonneg h, mul_one], one_pow 2⟩
  · exact ⟨-1, by rw [abs_of_nonpos h]; ring, by norm_num⟩

/-- The direction of a long normal vector `g` in terms of the triple `(x·g/√D, g₁, (|g|² - D)/√(2D))`. -/
theorem direction_lim {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {x g : ∀ i, LargeNoise.Sp (n i)} {v : R3}
    (hg : Tendsto (fun i => tri (n i) (x i) (g i)) atTop (𝓝 v)) :
    Tendsto (fun i => ⟪x i, (dir (dir0 (n i)) (g i) : LargeNoise.Sp (n i))⟫) atTop (𝓝 (v 0)) ∧
      Tendsto (fun i => √((n i : ℝ) + 1) * (dir (dir0 (n i)) (g i) : LargeNoise.Sp (n i)) 0) atTop (𝓝 (v 1)) := by
  have g0 : Tendsto (fun i => ⟪x i, g i⟫ / √((n i : ℝ) + 1)) atTop (𝓝 (v 0)) :=
    ((by fun_prop : Continuous fun v : R3 => v 0).tendsto v).comp hg
  have g1 : Tendsto (fun i => g i 0) atTop (𝓝 (v 1)) := ((by fun_prop : Continuous fun v : R3 => v 1).tendsto v).comp hg
  have g2 : Tendsto (fun i => rad (n i) (g i)) atTop (𝓝 (v 2)) :=
    ((by fun_prop : Continuous fun v : R3 => v 2).tendsto v).comp hg
  have nl := norm_lim hn g2
  have len : Tendsto (fun i => √((n i : ℝ) + 1) / ‖g i‖) atTop (𝓝 1) := by
    have := (nl.sqrt).inv₀ (by simp)
    rw [sqrt_one, inv_one] at this
    refine this.congr fun i => ?_
    rw [sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg _), inv_div]
  have g00 : ∀ᶠ i in atTop, g i ≠ 0 := by
    filter_upwards [nl.eventually (lt_mem_nhds one_pos)] with i hi h
    rw [h] at hi; simp at hi
  constructor
  · have := g0.mul len
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [g00] with i hi
    have p : 0 < ‖g i‖ := norm_pos_iff.mpr hi
    have s0 : 0 < √((n i : ℝ) + 1) := sqrt_pos.mpr (by positivity)
    rw [dir_of _ hi, inner_smul_right]; field_simp
  · have := g1.mul len
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [g00] with i hi
    rw [dir_of _ hi, PiLp.smul_apply, smul_eq_mul]; ring

variable {ℓ ϑ : ℝ} {K : ℕ → ℕ}

/-- **One trajectory along convergent starts and normal vectors.** The number `σ = ±1` is the sign of `sin √2ϑ`. -/
theorem one_trajectory (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hK : Tendsto (fun n => (K n : ℝ) * (ℓ * EnergyLaw.tt n ^ 2)) atTop (𝓝 ϑ)) {σ : ℝ}
    (hσ : |sin (√2 * ϑ)| * σ = sin (√2 * ϑ)) {n : ℕ → ℕ} {x g : ∀ i, LargeNoise.Sp (n i)} {s : R2} {v : R3} (hn : Tendsto n atTop atTop)
    (hx : Tendsto (fun i => pr (n i) (x i)) atTop (𝓝 s)) (hg : Tendsto (fun i => tri (n i) (x i) (g i)) atTop (𝓝 v)) :
    Tendsto (fun i => err ℓ (K (n i)) (n i) (x i, dir (dir0 (n i)) (g i))) atTop
        (𝓝 (kap ℓ * (s 0 - proposal ℓ ϑ (s, (σ * v 0 + 0 * v 2, v 1)) 0))) ∧
      Tendsto (fun i => pr (n i) (last ℓ (K (n i)) (n i) (x i, dir (dir0 (n i)) (g i)))) atTop
        (𝓝 (proposal ℓ ϑ (s, (σ * v 0 + 0 * v 2, v 1)))) := by
  obtain ⟨ha, hb⟩ := direction_lim hn hg
  have sq : √(1 - cos (√2 * ϑ) ^ 2) = |sin (√2 * ϑ)| := by
    rw [← sqrt_sq_eq_abs]; congr 1; linarith [sin_sq_add_cos_sq (√2 * ϑ)]
  have hr : proposal ℓ ϑ (s, (σ * v 0 + 0 * v 2, v 1)) 0 = -kap ℓ + (s 0 + kap ℓ) * cos (√2 * ϑ) + v 0 * sin (√2 * ϑ) := by
    change p0 _ _ _ = _
    rw [p0, sq]
    simp only
    linear_combination (v 0) * hσ
  have := det_any hℓ hϑ hn (K := fun i => K (n i)) (hK.comp hn) hx ha hb hr
  exact ⟨this.1, this.2⟩

/-! ### The joint limit -/

/-- The pair of the start, the energy error and the pair of the end of the trajectory from `p = (x, u)`. -/
noncomputable def triple (ℓ : ℝ) (K n : ℕ) (p : LargeNoise.Sp n × Dir (LargeNoise.Sp n)) : R2 × ℝ × R2 :=
  (pr n p.1, err ℓ K n p, pr n (last ℓ K n p))

/-- The limit: the pair `(r, y)`, the number `κ (r - r')` and the proposal `(r', y')`. -/
noncomputable def limitTriple (ℓ ϑ : ℝ) (p : R2 × (ℝ × ℝ)) : R2 × ℝ × R2 := (p.1, kap ℓ * (p.1 0 - proposal ℓ ϑ p 0), proposal ℓ ϑ p)

theorem measurable_triple (ℓ : ℝ) (K n : ℕ) : Measurable (triple ℓ K n) :=
  ((measurable_pr n).comp measurable_fst).prodMk ((measurable_err ℓ K n).prodMk ((measurable_pr n).comp (measurable_last ℓ K n)))

theorem continuous_limitTriple (ℓ ϑ : ℝ) : Continuous (limitTriple ℓ ϑ) := by
  have := continuous_proposal ℓ ϑ
  unfold limitTriple; fun_prop

set_option maxHeartbeats 1000000 in
/-- **The joint limit of the start, the energy error and the proposal** for the start `x ~ N(0, I_D)` with a uniform direction. -/
theorem joint_limit (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hK : Tendsto (fun n => (K n : ℝ) * (ℓ * EnergyLaw.tt n ^ 2)) atTop (𝓝 ϑ)) :
    TendstoInDistribution (fun n => triple ℓ (K n) n) atTop (limitTriple ℓ ϑ)
      (fun n => (stdGaussian (LargeNoise.Sp n)).prod (unif (LargeNoise.Sp n))) ((stdGaussian R2).prod (Measure.prod N N)) := by
  obtain ⟨σ, hσ, hσ2⟩ := sign ϑ
  have mt : ∀ n, Measurable (triple ℓ (K n) n) := fun n => measurable_triple _ _ _
  have ct := continuous_limitTriple ℓ ϑ
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ (fun n => (mt n).aemeasurable) ct.aemeasurable).mpr fun f => ?_
  have b : ∀ q, ‖f q‖ ≤ ‖f‖ := f.norm_coe_le_norm
  have cf := f.continuous
  have mf := cf.measurable
  have cft : Continuous fun p => f (limitTriple ℓ ϑ p) := cf.comp ct
  let φ : R3 → ℝ × ℝ := fun v => (σ * v 0 + 0 * v 2, v 1)
  have cφ : Continuous φ := by unfold φ; fun_prop
  let J : ∀ n, LargeNoise.Sp n → ℂ := fun n x => ∫ u, f (triple ℓ (K n) n (x, u)) ∂unif (LargeNoise.Sp n)
  let j : R2 → ℂ := fun s => ∫ ω, f (limitTriple ℓ ϑ (s, ω)) ∂Measure.prod N N
  -- the mean over the start and the mean over the direction
  have e1 : ∀ n, ∫ p, f (triple ℓ (K n) n p) ∂(stdGaussian (LargeNoise.Sp n)).prod (unif (LargeNoise.Sp n)) =
      ∫ x, J n x ∂stdGaussian (LargeNoise.Sp n) := fun n =>
    integral_prod (fun p => f (triple ℓ (K n) n p)) (.of_bound (mf.comp (mt n)).aestronglyMeasurable ‖f‖ (.of_forall fun p => b _))
  have e2 : ∫ p, f (limitTriple ℓ ϑ p) ∂(stdGaussian R2).prod (Measure.prod N N) = ∫ s, j s ∂stdGaussian R2 :=
    integral_prod (fun p => f (limitTriple ℓ ϑ p)) (.of_bound cft.measurable.aestronglyMeasurable ‖f‖ (.of_forall fun p => b _))
  simp only [e1, e2]
  have mJ : ∀ n, Measurable (J n) := fun n => ((mf.comp (mt n)).stronglyMeasurable.integral_prod_right').measurable
  have cj : Continuous j := continuous_of_dominated (bound := fun _ => ‖f‖)
    (fun s => (cft.comp (Continuous.prodMk_right s)).aestronglyMeasurable) (fun s => .of_forall fun ω => b _) (integrable_const _)
    (.of_forall fun ω => cft.comp (Continuous.prodMk_left ω))
  -- the mean over the direction along convergent starts
  have conv : Conv (fun n => pr n) J j := fun n x s hn hx => by
    have d1 : ∀ i, J (n i) (x i) = ∫ g, f (triple ℓ (K (n i)) (n i) (x i, dir (dir0 (n i)) g)) ∂stdGaussian (LargeNoise.Sp (n i)) := fun i => by
      have m : Measurable fun u => f (triple ℓ (K (n i)) (n i) (x i, u)) := (mf.comp (mt _)).comp measurable_prodMk_left
      have := integral_map (μ := stdGaussian (LargeNoise.Sp (n i))) (dir_meas (dir0 (n i))).aemeasurable m.aestronglyMeasurable
      rw [dir_law] at this
      exact this
    have d2 : j s = ∫ v, f (limitTriple ℓ ϑ (s, φ v)) ∂stdGaussian R3 := by
      have m : Measurable fun ω => f (limitTriple ℓ ϑ (s, ω)) := (cft.comp (Continuous.prodMk_right s)).measurable
      have := integral_map (μ := stdGaussian R3) cφ.measurable.aemeasurable m.aestronglyMeasurable
      rw [pair3 (a := σ) (b := 0) (by rw [hσ2]; norm_num)] at this
      exact this
    simp only [d1, d2]
    have c0 : Tendsto (fun i => rad (n i) (x i)) atTop (𝓝 (s 0)) := ((by fun_prop : Continuous fun v : R2 => v 0).tendsto s).comp hx
    have c1 : Tendsto (fun i => x i 0) atTop (𝓝 (s 1)) := ((by fun_prop : Continuous fun v : R2 => v 1).tendsto s).comp hx
    have T := noise hn (norm_lim hn c0) (c1.div_atTop (tendsto_sqrt_atTop.comp (D_tendsto hn)))
    have hν := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ (fun j => (measurable_tri _ _).aemeasurable)
      aemeasurable_id).mp T
    have inner : Conv (X := fun i => LargeNoise.Sp (n i)) (fun i => tri (n i) (x i))
        (fun i g => f (triple ℓ (K (n i)) (n i) (x i, dir (dir0 (n i)) g))) fun v => f (limitTriple ℓ ϑ (s, φ v)) := fun m g v hm hg => by
      obtain ⟨d1, d2⟩ := one_trajectory hℓ hϑ hK hσ (hn.comp hm) (hx.comp hm) hg
      exact (cf.tendsto _).comp ((hx.comp hm).prodMk_nhds (d1.prodMk_nhds d2))
    exact inner.integral (fun i => measurable_tri _ _)
      (fun i => (mf.comp (mt _)).comp (measurable_prodMk_left.comp (dir_meas _)))
      (cft.comp ((Continuous.prodMk_right s).comp cφ)) (B := ‖f‖) (fun i g => b _) (fun v => b _) (n := id) tendsto_id
      (ν := fun i => stdGaussian (LargeNoise.Sp (n i))) (μ := stdGaussian R3) fun h ch bh => by
        obtain ⟨B, hB⟩ := bh
        exact hν (BoundedContinuousFunction.ofNormedAddCommGroup h ch B hB)
  -- the mean over the start
  have hν := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ (fun n => (measurable_pr n).aemeasurable) aemeasurable_id).mp
    stationary_start
  exact conv.integral measurable_pr mJ cj (B := ‖f‖)
    (fun n x => (norm_integral_le_of_norm_le_const (.of_forall fun u => b _)).trans_eq (by simp))
    (fun s => (norm_integral_le_of_norm_le_const (.of_forall fun ω => b _)).trans_eq (by simp)) (n := id) tendsto_id
    (ν := fun n => stdGaussian (LargeNoise.Sp n)) (μ := stdGaussian R2) fun h ch bh => by
      obtain ⟨B, hB⟩ := bh
      exact hν (BoundedContinuousFunction.ofNormedAddCommGroup h ch B hB)

/-! ### The normal limit of the energy error -/

/-- For `(r, y) ~ N(0, I₂)` the number `κ (r - r')` has a normal distribution whose mean is one half of its variance. -/
theorem limit_error_law (ℓ ϑ : ℝ) {v : NNReal} (hv : (v : ℝ) = 2 * kap ℓ ^ 2 * (1 - cos (√2 * ϑ))) :
    ((stdGaussian R2).prod (Measure.prod N N)).map (fun p => kap ℓ * (p.1 0 - proposal ℓ ϑ p 0)) = gaussianReal (v / 2) v := by
  have c1 : cos (arccos (cos (√2 * ϑ))) = cos (√2 * ϑ) := cos_arccos (neg_one_le_cos _) (cos_le_one _)
  have m0 : Measurable fun x : R2 => x 0 := by fun_prop
  have mF : Measurable (EnergyLimit.Finf (kap ℓ) (arccos (cos (√2 * ϑ)))) := by unfold EnergyLimit.Finf; fun_prop
  have e : (fun p : R2 × (ℝ × ℝ) => kap ℓ * (p.1 0 - proposal ℓ ϑ p 0)) =
      EnergyLimit.Finf (kap ℓ) (arccos (cos (√2 * ϑ))) ∘ Prod.map (fun x : R2 => x 0) Prod.fst := by
    funext p
    change kap ℓ * (p.1 0 - p0 (kap ℓ) (cos (√2 * ϑ)) (p.1 0, p.2.1)) = _
    simp only [p0, EnergyLimit.Finf, Function.comp_apply, Prod.map_fst, Prod.map_snd, sin_arccos, c1]
    ring
  have l1 : (stdGaussian R2).map (fun x : R2 => x 0) = N := by
    rw [std2, Measure.map_map m0 (by fun_prop)]
    have : ((fun x : R2 => x 0) ∘ fun p : ℝ × ℝ => !₂[p.1, p.2]) = Prod.fst := by funext p; simp
    rw [this, Measure.map_fst_prod]; simp
  have l2 : (Measure.prod N N).map Prod.fst = N := by rw [Measure.map_fst_prod]; simp
  rw [e, ← Measure.map_map mF (m0.prodMap measurable_fst), ← Measure.map_prod_map _ _ m0 measurable_fst, l1, l2]
  exact EnergyLimit.law_Finf _ _ (by rw [hv, c1])

/-- **The energy error** converges in distribution to `N(σ²/2, σ²)` with `σ² = ℓ⁴ sin²(ϑ/√2)/18`. -/
theorem error_law (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hK : Tendsto (fun n => (K n : ℝ) * (ℓ * EnergyLaw.tt n ^ 2)) atTop (𝓝 ϑ)) {σ : NNReal}
    (hσ : (σ : ℝ) ^ 2 = ℓ ^ 4 * (1 / 18 * sin (ϑ / √2) ^ 2)) :
    TendstoInDistribution (fun n => err ℓ (K n) n) atTop (id : ℝ → ℝ)
      (fun n => (stdGaussian (LargeNoise.Sp n)).prod (unif (LargeNoise.Sp n))) (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)) := by
  have hv : ((σ ^ 2 : NNReal) : ℝ) = 2 * kap ℓ ^ 2 * (1 - cos (√2 * ϑ)) := by
    have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have : √2 * ϑ / 2 = ϑ / √2 := by
      rw [div_eq_div_iff two_ne_zero (by positivity)]; linear_combination ϑ * h2
    rw [kap, EnergyLimit.variance_profile, this]; push_cast; exact hσ
  have L := limit_error_law ℓ ϑ hv
  have T := (joint_limit hℓ hϑ hK).continuous_comp (g := fun q : R2 × ℝ × R2 => q.2.1) (by fun_prop)
  refine ⟨fun n => (measurable_err _ _ _).aemeasurable, aemeasurable_id, ?_⟩
  have e : ((stdGaussian R2).prod (Measure.prod N N)).map ((fun q : R2 × ℝ × R2 => q.2.1) ∘ limitTriple ℓ ϑ) =
      (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)).map id := by
    rw [Measure.map_id]
    refine Eq.trans ?_ (L.trans ?_)
    · rfl
    · push_cast; rfl
  have G := T.tendsto
  rw [show (((stdGaussian R2).prod (Measure.prod N N)).map ((fun q : R2 × ℝ × R2 => q.2.1) ∘ limitTriple ℓ ϑ)).toProbabilityMeasure =
    ((gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)).map id).toProbabilityMeasure from Subtype.ext e] at G
  exact G

/-- The mean of `min{1, e^{-W}}` for energy errors with this limit. The probability spaces may change along the sequence. -/
theorem rate_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : ∀ n, Ω n → ℝ} {σ : NNReal} (D : TendstoInDistribution W atTop (id : ℝ → ℝ) P (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2))) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (min 1 (exp (-W n ω))) ∂P n) atTop (𝓝 (2 * gaussianReal 0 1 (Set.Iic (-(σ : ℝ) / 2)))) := by
  have cf : Continuous fun x : ℝ => (min 1 (exp (-x))).toNNReal := by fun_prop
  let f : BoundedContinuousFunction ℝ NNReal := BoundedContinuousFunction.mkOfBound ⟨_, cf⟩ 1 fun x y => by
    have a : ∀ x : ℝ, 0 ≤ min 1 (exp (-x)) ∧ min 1 (exp (-x)) ≤ 1 := fun x => ⟨le_min zero_le_one (exp_pos _).le, min_le_left _ _⟩
    rw [NNReal.dist_eq, ContinuousMap.coe_mk, Real.coe_toNNReal _ (a x).1, Real.coe_toNNReal _ (a y).1, abs_le]
    constructor <;> linarith [(a x).1, (a x).2, (a y).1, (a y).2]
  have A := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp D.tendsto) f
  rw [← EnergyLimit.meanAcc_gaussian σ]
  have e : ∀ μ : Measure ℝ, ∫⁻ x, (f x : ENNReal) ∂μ = Acceptance.meanAcc μ := fun μ => rfl
  simp only [Measure.coe_toProbabilityMeasure, e, Measure.map_id] at A
  refine A.congr fun n => ?_
  rw [Acceptance.meanAcc, lintegral_map' (by fun_prop) (D.forall_aemeasurable n)]

/-! ### The position as a Markov chain -/

/-- The probability that the test accepts. -/
noncomputable def accept (ℓ : ℝ) (K n : ℕ) (p : LargeNoise.Sp n × Dir (LargeNoise.Sp n)) : ℝ≥0∞ := ENNReal.ofReal (min 1 (exp (-err ℓ K n p)))

theorem measurable_accept (ℓ : ℝ) (K n : ℕ) : Measurable (accept ℓ K n) := by
  have := measurable_err ℓ K n
  unfold accept; fun_prop

theorem accept_le (ℓ : ℝ) (K n : ℕ) (p : LargeNoise.Sp n × Dir (LargeNoise.Sp n)) : accept ℓ K n p ≤ 1 := by
  rw [accept, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- One trajectory with a full refresh before it and with the test after it, as a kernel for the position. -/
noncomputable def testK (ℓ : ℝ) (K n : ℕ) : Kernel (LargeNoise.Sp n) (LargeNoise.Sp n) :=
  ExactChain.draw (unif (LargeNoise.Sp n)) (accept ℓ K n) (last ℓ K n) Prod.fst (measurable_accept ℓ K n) (measurable_last ℓ K n) measurable_fst

instance (ℓ : ℝ) (K n : ℕ) : IsMarkovKernel (testK ℓ K n) := ExactChain.markov_draw _ _ _ (accept_le ℓ K n)

/-- One step of the chain converges to one step of the limit chain. -/
theorem step_limit (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hK : Tendsto (fun n => (K n : ℝ) * (ℓ * EnergyLaw.tt n ^ 2)) atTop (𝓝 ϑ)) :
    StepLimit (fun n => pr n) (fun n => testK ℓ (K n) n) (limK (kap ℓ) (cos (√2 * ϑ)) (cos ϑ) (sin ϑ)) := by
  obtain ⟨σ, hσ, hσ2⟩ := sign ϑ
  exact step_limit_of (τ := fun n => dir (dir0 n)) (fun n => dir_meas _) (fun n => dir_law _) (w := fun n => err ℓ (K n) n)
    (fun n => measurable_last ℓ (K n) n) (fun n p => rfl) (fun n => measurable_accept ℓ (K n) n) (α := σ) (β := 0) (by rw [hσ2]; norm_num)
    fun n x g s v hn hx hg => one_trajectory hℓ hϑ hK hσ hn hx hg

variable {Ω : ℕ → Type*} {m0 : ∀ n, MeasurableSpace (Ω n)} {Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Q n)]
  {ℱ : ∀ n, Filtration ℕ (m0 n)} {ν : ∀ n, Measure (LargeNoise.Sp n)} [∀ n, IsProbabilityMeasure (ν n)]
  {x : ∀ n, ℕ → Ω n → LargeNoise.Sp n} {Ω' : Type*} {m' : MeasurableSpace Ω'} {Q' : Measure Ω'} [IsProbabilityMeasure Q']
  {ℱ' : Filtration ℕ m'} {μ : Measure R2} [IsProbabilityMeasure μ] {ζ : ℕ → Ω' → R2}

/-- **The limit of the chain** for every sequence of numbers of steps with `K h → ϑ`. -/
theorem chain_limit (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hK : Tendsto (fun n => (K n : ℝ) * (ℓ * EnergyLaw.tt n ^ 2)) atTop (𝓝 ϑ))
    (C : ∀ n, Chain (Q n) (ℱ n) (testK ℓ (K n) n) (ν n) (x n)) (C' : Chain Q' ℱ' (limK (kap ℓ) (cos (√2 * ϑ)) (cos ϑ) (sin ϑ)) μ ζ)
    (h0 : TendstoInDistribution (fun n => pr n) atTop (id : R2 → R2) ν μ) (m : ℕ) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 fun k : Fin (m + 1) => pr n (x n k ω)) atTop
      (fun ω => WithLp.toLp 2 fun k : Fin (m + 1) => ζ k ω) Q Q' :=
  fdd C C' measurable_pr (step_limit hℓ hϑ hK) (limK_feller _ _ _ _) h0 m

/-! ### The rejection rate for small steps -/

section Rejection

open Tuning

theorem Phi_half : Phi 0 = 1 / 2 := by
  have h : ENNReal.ofReal (Phi 0) = gaussianReal 0 1 (Set.Iic 0) := ofReal_cdf _ _
  rw [FluctAll.half] at h
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (Phi_pos 0).le] at this
  rw [this]; simp

theorem Phi_reflect (x : ℝ) : Phi (-x) = 1 - Phi x := by
  have d : ∀ y, HasDerivAt (fun y => Phi (-y) + Phi y) 0 y := fun y => by
    have h := ((hasDerivAt_Phi (-y)).comp y (hasDerivAt_neg y)).add (hasDerivAt_Phi y)
    rw [phi_neg] at h
    exact h.congr_deriv (by ring)
  have c := is_const_of_deriv_eq_zero (fun y => (d y).differentiableAt) (fun y => (d y).deriv) x 0
  simp only [neg_zero, Phi_half] at c
  linarith

/-- The distribution function near zero, from `1 - x²/2 ≤ e^{-x²/2} ≤ 1`. -/
theorem Phi_near_zero {a : ℝ} (ha : 0 ≤ a) : |Phi a - 1 / 2 - a / √(2 * π)| ≤ a ^ 3 / (6 * √(2 * π)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = (√(2 * π))⁻¹ := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have ph : ∀ x, phi x = c * exp (-x ^ 2 / 2) := fun x => by rw [phi_eq, hc]
  have up : Antitone fun x => Phi x - c * x := by
    have d : ∀ x, HasDerivAt (fun x => Phi x - c * x) (phi x - c * 1) x := fun x => (hasDerivAt_Phi x).sub ((hasDerivAt_id x).const_mul c)
    refine antitone_of_deriv_nonpos (fun x => (d x).differentiableAt) fun x => ?_
    rw [(d x).deriv, ph]
    have : exp (-x ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    nlinarith
  have low : Monotone fun x => Phi x - c * (x - x ^ 3 / 6) := by
    have d : ∀ x, HasDerivAt (fun x => Phi x - c * (x - x ^ 3 / 6)) (phi x - c * (1 - x ^ 2 / 2)) x := fun x => by
      have h3 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - x ^ 2 / 2) x :=
        ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by norm_num; ring)
      exact (hasDerivAt_Phi x).sub (h3.const_mul c)
    refine monotone_of_deriv_nonneg (fun x => (d x).differentiableAt) fun x => ?_
    rw [(d x).deriv, ph]
    have := add_one_le_exp (-x ^ 2 / 2)
    nlinarith
  have h1 := up ha
  have h2 := low ha
  simp only [Phi_half, mul_zero] at h1 h2
  have e1 : a / √(2 * π) = c * a := by rw [hc]; ring
  have e2 : a ^ 3 / (6 * √(2 * π)) = c * (a ^ 3 / 6) := by rw [hc]; field_simp
  rw [e1, e2, abs_le]
  constructor <;> nlinarith

/-- **The rejection rate of the limit for small steps**: it is `|sin(ϑ/√2)| ℓ²/(6√π)` up to an error of at most `ℓ⁶/1000`. -/
theorem rejection_expansion {ℓ ϑ σ : ℝ} (σ0 : 0 ≤ σ) (hσ : σ ^ 2 = 1 / 18 * ℓ ^ 4 * sin (ϑ / √2) ^ 2) :
    |2 * Phi (σ / 2) - 1 - |sin (ϑ / √2)| / (6 * √π) * ℓ ^ 2| ≤ ℓ ^ 6 / 1000 := by
  obtain ⟨s, hs⟩ : ∃ s, s = |sin (ϑ / √2)| := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact abs_nonneg _
  have s1 : s ≤ 1 := by rw [hs]; exact abs_sin_le_one _
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have r2 : 0 < √2 := by positivity
  have eσ : σ = ℓ ^ 2 * s / (3 * √2) := by
    refine (sq_eq_sq₀ σ0 (by positivity)).mp ?_
    rw [hσ, ← sq_abs (sin _), ← hs, div_pow, mul_pow, mul_pow, sq √2, h2]; ring
  have σ1 : σ ≤ ℓ ^ 2 / 4 := by
    have : 4 ≤ 3 * √2 := by nlinarith
    rw [eσ]
    calc ℓ ^ 2 * s / (3 * √2) ≤ ℓ ^ 2 * 1 / 4 := by gcongr
      _ = _ := by ring
  have r : 2 ≤ √(2 * π) := by
    rw [le_sqrt (by norm_num) (by positivity)]; nlinarith [pi_gt_three]
  have e : 2 * Phi (σ / 2) - 1 - s / (6 * √π) * ℓ ^ 2 = 2 * (Phi (σ / 2) - 1 / 2 - σ / 2 / √(2 * π)) := by
    have : σ / √(2 * π) = s / (6 * √π) * ℓ ^ 2 := by
      rw [eσ, sqrt_mul two_pos.le, div_div, show 3 * √2 * (√2 * √π) = 6 * √π by linear_combination 3 * √π * h2]; ring
    rw [← this]; ring
  rw [← hs, e, abs_mul, abs_two]
  have p : 0 ≤ ℓ ^ 6 := by positivity
  calc 2 * |Phi (σ / 2) - 1 / 2 - σ / 2 / √(2 * π)| ≤ 2 * ((σ / 2) ^ 3 / (6 * √(2 * π))) :=
        mul_le_mul_of_nonneg_left (Phi_near_zero (by linarith)) two_pos.le
    _ ≤ 2 * ((ℓ ^ 2 / 4 / 2) ^ 3 / (6 * 2)) := by gcongr
    _ = ℓ ^ 6 / 3072 := by ring
    _ ≤ ℓ ^ 6 / 1000 := by linarith

end Rejection

end RTS.JointLimit
