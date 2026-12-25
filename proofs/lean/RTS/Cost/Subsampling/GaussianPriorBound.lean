import RTS.Cost.Subsampling.RandomParameterBound

/-! # The information bound with a Gaussian prior, and Gaussian score noise of any covariance (paper: `thm:information`,
`cor:direction`)

`bayes_gaussian`: the general bound for a parameter `c₀ + A θ` with a standard Gaussian vector `θ`. `informed`: score noise with
covariance `S S*`, which may be singular. `direction`: the bound for one linear function `⟪w, c⟫` of the center, with the value
`w · H⁻¹ S S* H⁻¹ w` that the damped sampler attains.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.CostGaussian

open CostSequential CostOracle CostBayes GaussianStart
open Oracle (lawOf chi ratio lintegral_lawOf)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Shifts of the standard Gaussian -/

/-- The likelihood ratio of the shift by `u`. -/
noncomputable def lik (u z : E) : ℝ := exp (⟪z, u⟫ - ‖u‖ ^ 2 / 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lik_eq (u z : E) : lik u z = ShiftedNoise.dens (-u) z := by
  rw [lik, ShiftedNoise.dens, inner_neg_right, norm_neg]; ring_nf

theorem measurable_lik (u : E) : Measurable (lik u : E → ℝ) := by unfold lik; fun_prop

theorem lik_shift (u : E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (z + u) ∂stdGaussian E = ∫⁻ z, f z * ENNReal.ofReal (lik u z) ∂stdGaussian E := by
  rw [← ShiftedNoise.lintegral_shift (-u) (f := fun z => f (z + u)) (hf.comp (measurable_id.add_const u))]
  refine lintegral_congr fun z => ?_
  rw [neg_add_cancel_right, lik_eq, mul_comm]

theorem lik_sq (u : E) : ∫⁻ z, ENNReal.ofReal (lik u z ^ 2) ∂stdGaussian E = ENNReal.ofReal (exp (‖u‖ ^ 2)) := by
  have e : ∀ z : E, ENNReal.ofReal (lik u z ^ 2) = ENNReal.ofReal (exp (-‖u‖ ^ 2)) * ENNReal.ofReal (exp ⟪z, (2:ℝ) • u⟫) :=
      fun z => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, lik, ← exp_nat_mul, real_inner_smul_right]
    congr 2; push_cast; ring
  simp only [e]
  rw [lintegral_const_mul _ (by fun_prop), ShiftedNoise.lintegral_exp_inner, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
      norm_smul]
  congr 2; norm_num; ring

theorem lik_one (u : E) : ∫⁻ z, ENNReal.ofReal (lik u z) ∂stdGaussian E = 1 := by
  have := lik_shift u (f := fun _ => 1) measurable_const
  simpa using this.symm

theorem slope_exp (s : ℝ) : Tendsto (fun t : ℝ => (exp (t ^ 2 * s) - 1) / t ^ 2) (𝓝[≠] 0) (𝓝 s) := by
  have h : HasDerivAt (fun x : ℝ => exp (x * s)) s 0 := by
    have := ((hasDerivAt_id (0:ℝ)).mul_const s).exp
    simpa using this
  have h1 := hasDerivAt_iff_tendsto_slope_zero.mp h
  have h2 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨sq_tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact pow_ne_zero 2 ht
  refine (h1.comp h2).congr fun t => ?_
  simp only [Function.comp_apply, zero_add, zero_mul, exp_zero, smul_eq_mul]
  ring

/-- The density of the standard Gaussian. -/
noncomputable def phi (y : E) : ℝ := exp (-L0 y)

theorem lawOf_phi : lawOf (phi : E → ℝ) = stdGaussian E := withDensity_L0

instance : IsProbabilityMeasure (lawOf (phi : E → ℝ)) := by rw [lawOf_phi]; infer_instance

theorem measurable_phi : Measurable (phi : E → ℝ) := by have := measurable_L0 (E := E); unfold phi; fun_prop

/-- The information of the standard Gaussian for shifts along `δ` is `‖δ‖²`. -/
theorem chi_phi (u : E) : chi (phi : E → ℝ) u = ENNReal.ofReal (exp (‖u‖ ^ 2) - 1) := by
  have p0 : ∀ y : E, 0 < phi y := fun y => exp_pos _
  have r : ∀ y : E, phi (y - u) = phi y * lik u y := fun y => by
    simp only [phi, lik, L0]
    rw [← exp_add, norm_sub_sq_real]; congr 1; ring
  have m := measurable_lik u
  have e1 : chi (phi : E → ℝ) u = ∫⁻ y, ENNReal.ofReal ((lik u y - 1) ^ 2) ∂stdGaussian E := by
    rw [← lawOf_phi, lintegral_lawOf measurable_phi (by fun_prop), chi]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul (p0 y).le, r]
    congr 1
    have := (p0 y).ne'
    field_simp
  have l2 : MemLp (lik u : E → ℝ) 2 (stdGaussian E) := by
    refine (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr ⟨(m.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y => sq_nonneg _), lik_sq]
    exact ENNReal.ofReal_lt_top
  have i1 : ∫ y, lik u y ∂stdGaussian E = 1 := by
    have h := integral_eq_lintegral_of_nonneg_ae (μ := stdGaussian E) (f := lik u)
        (.of_forall fun y => (exp_pos _).le) m.aestronglyMeasurable
    rw [h, lik_one, ENNReal.toReal_one]
  have i2 : ∫ y, lik u y ^ 2 ∂stdGaussian E = exp (‖u‖ ^ 2) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => sq_nonneg _) (m.pow_const 2).aestronglyMeasurable, lik_sq,
      ENNReal.toReal_ofReal (exp_pos _).le]
  have l1 := l2.integrable one_le_two
  have l3 : MemLp (fun y => lik u y - 1) 2 (stdGaussian E) := l2.sub (memLp_const 1)
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal l3.integrable_sq (.of_forall fun y => sq_nonneg _)]
  congr 1
  have e : ∀ y : E, (lik u y - 1) ^ 2 = lik u y ^ 2 - (2 * lik u y - 1) := fun y => by ring
  have j : Integrable (fun y => 2 * lik u y - 1) (stdGaussian E) := (l1.const_mul 2).sub (integrable_const 1)
  simp only [e]
  rw [integral_sub l2.integrable_sq j, integral_sub (l1.const_mul 2) (integrable_const 1), integral_const_mul, i1, i2]
  simp; norm_num

theorem info_phi (δ : E) : Tendsto (fun t : ℝ => chi (phi : E → ℝ) (t • δ) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0)
    (𝓝 (ENNReal.ofReal (‖δ‖ ^ 2))) := by
  refine ((ENNReal.continuous_ofReal.tendsto _).comp (slope_exp (‖δ‖ ^ 2))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  rw [Function.comp_apply, chi_phi, ← ENNReal.ofReal_div_of_pos (by positivity), norm_smul, mul_pow, norm_eq_abs, sq_abs]

/-! ### The bound with a Gaussian prior -/

variable {Z A Q W : Type*} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Q] [MeasurableSpace W]

/-- An affine change of the parameter. -/
theorem scale {ν : Measure Z} [IsProbabilityMeasure ν] {G : E → Q → Z → A} {δ : E} {Λ : ℝ → E → Q → Z → ℝ} {b : Q → ℝ} {I : ℝ}
    (H : Informed ν G δ Λ b I) (c₀ : E) {s : ℝ} (s0 : s ≠ 0) :
    Informed ν (fun θ => G (c₀ + s • θ)) (s⁻¹ • δ) (fun t θ => Λ t (c₀ + s • θ)) b I where
  mG := H.mG.comp (((by fun_prop : Measurable fun p : (E × Q) × Z => c₀ +
      s • p.1.1).prodMk measurable_fst.snd).prodMk measurable_snd)
  mΛ t := (H.mΛ t).comp (((by fun_prop : Measurable fun p : (E × Q) × Z => c₀ +
      s • p.1.1).prodMk measurable_fst.snd).prodMk measurable_snd)
  nn t θ q z := H.nn _ _ _ _
  mb := H.mb
  b0 := H.b0
  law t θ q F hF := by
    have : c₀ + s • (θ + t • s⁻¹ • δ) = c₀ + s • θ + t • δ := by
      rw [smul_add, smul_smul, smul_smul, show s * t * s⁻¹ = t by field_simp]; abel
    simp only [this]
    exact H.law t _ q F hF
  info := by
    obtain ⟨κ, h1, h2⟩ := H.info
    exact ⟨κ, h1, h2.mono fun t h => ⟨h.1, fun θ q => h.2 _ q⟩⟩

/-- `thm:information`(ii): the center is `c = c₀ + s θ` with a standard Gaussian `θ`. `S` estimates `⟪w, c⟫` from the start and
the answers, with any stopping rule, and `N` bounds the expected number of datum-gradients. -/
theorem bayes_gaussian {ν : Measure Z} [IsProbabilityMeasure ν] {G : E → Q → Z → A} {δ : E} {Λ : ℝ → E → Q → Z → ℝ} {b : Q → ℝ}
    {I : ℝ}
    (H : Informed ν G δ Λ b I) (c₀ : E) {s : ℝ} (s0 : 0 < s) {μ : Measure W} [IsProbabilityMeasure μ]
        {rule : ℕ → W × (ℕ → A) → Q}
    (mr : ∀ k, Measurable (rule k)) (a₀ : A) {B : ℕ → ℝ} (hB : ∀ n c x ζ, used rule (G c) a₀ b n x ζ ≤ B n) (w : E)
        {st : ℕ → Set (W × (ℕ → A))}
    (mst : ∀ n, MeasurableSet (st n)) {T : ℕ → W × (ℕ → A) → ℝ} (mT : ∀ n, Measurable (T n)) {S : (E × W) × (ℕ → Z) → ℝ}
    (hS : ∀ n (ω : (E × W) × (ℕ → Z)), (ω.1.2, run rule (G (c₀ + s • ω.1.1)) a₀ ω.1.2 ω.2 n) ∈ st n →
      T n (ω.1.2, run rule (G (c₀ + s • ω.1.1)) a₀ ω.1.2 ω.2 n) = S ω)
    (stop : ∀ᵐ ω : (E × W) × (ℕ → Z) ∂((stdGaussian E).prod μ).prod (draws ν),
      ∀ᶠ n in atTop, (ω.1.2, run rule (G (c₀ + s • ω.1.1)) a₀ ω.1.2 ω.2 n) ∈ st n)
    (h2 : MemLp (fun ω : (E × W) × (ℕ → Z) => S ω - ⟪w, c₀ + s • ω.1.1⟫) 2 (((stdGaussian E).prod μ).prod (draws ν))) {N : ℝ}
    (hN : ∀ n, ∫ ω : (E × W) × (ℕ → Z), used rule (G (c₀ +
        s • ω.1.1)) a₀ b n ω.1.2 ω.2 ∂((stdGaussian E).prod μ).prod (draws ν) ≤ N) :
    ⟪w, δ⟫ ^ 2 ≤ (∫ ω : (E × W) × (ℕ → Z), (S ω - ⟪w, c₀ + s • ω.1.1⟫) ^ 2 ∂((stdGaussian E).prod μ).prod (draws ν)) *
      (‖δ‖ ^ 2 / s ^ 2 + I * N) := by
  have lw : MemLp (fun θ : E => ⟪w, c₀ + s • θ⟫) 2 (stdGaussian E) := by
    have h : MemLp (id : E → E) 2 (stdGaussian E) := IsGaussian.memLp_two_id
    have h1 : MemLp (fun θ : E => ⟪w, θ⟫) 2 (stdGaussian E) := h.const_inner w
    have h3 : MemLp (fun θ : E => ⟪w, c₀⟫ + s * ⟪w, θ⟫) 2 (stdGaussian E) := (memLp_const _).add (h1.const_mul s)
    refine h3.ae_eq (.of_forall fun θ => ?_)
    simp only [inner_add_right, real_inner_smul_right]
  have := bayes_stopping (p := (phi : E → ℝ)) (scale H c₀ s0.ne') measurable_phi (fun y => exp_pos _) (Ip := ‖s⁻¹ • δ‖ ^ 2)
      (sq_nonneg _)
    (info_phi _) (μ := μ) mr a₀ (fun n θ x ζ => hB n _ x ζ) (ψ := fun θ => ⟪w, c₀ + s • θ⟫) (by fun_prop) (c := ⟪w, δ⟫)
        (fun θ t => by
      simp only [inner_add_right, real_inner_smul_right, smul_add]
      field_simp; ring) (by rw [lawOf_phi]; exact lw) mst mT (S := S) hS (by rw [lawOf_phi]; exact stop)
          (by rw [lawOf_phi]; exact h2)
    (N := N) (by rw [lawOf_phi]; exact hN)
  rw [lawOf_phi] at this
  refine this.trans (le_of_eq ?_)
  rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
  congr 2
  rw [inv_pow]; ring

/-! ### Gaussian score noise -/

/-- The answer at the point `y`: the score `-H (y - c)` of the Gaussian target with center `c`, with the error `S z`. -/
noncomputable def ans (H S : E →L[ℝ] E) (c y z : E) : E := -H (y - c) + S z

/-- Gaussian score noise with covariance `S S*`. If `H δ = S v`, the information in the direction `δ` is `‖v‖²` for each
datum-gradient. -/
theorem informed (H S : E →L[ℝ] E) {δ v : E} (h : H δ = S v) :
    Informed (stdGaussian E) (ans H S) δ (fun t _ _ z => lik (t • v) z) (fun _ => 1) (‖v‖ ^ 2) where
  mG := by unfold ans; fun_prop
  mΛ t := (measurable_lik (t • v)).comp measurable_snd
  nn _ _ _ _ := (exp_pos _).le
  mb := measurable_const
  b0 _ := zero_le_one
  law t c y F hF := by
    have m : Measurable fun z => F (ans H S c y z) := hF.comp (by unfold ans; fun_prop)
    rw [← lik_shift (t • v) m]
    refine lintegral_congr fun z => ?_
    congr 1
    simp only [ans, map_sub, map_add, map_smul, h]; abel
  info := by
    refine ⟨fun t => t ^ 2 * ‖v‖ ^ 2, ?_, .of_forall fun t => ⟨by positivity, fun _ _ => ?_⟩⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : t ≠ 0 := ht
      field_simp
    · rw [lik_sq, norm_smul, mul_pow, norm_eq_abs, sq_abs, mul_one]

/-- The mean of the first `p.1.2` entries of `p.2`. -/
noncomputable def avg (p : (E × ℕ) × (ℕ → E)) : E := (p.1.2 : ℝ)⁻¹ • ∑ j ∈ range p.1.2, p.2 j

theorem measurable_avg_fixed (m : ℕ) : Measurable fun a : ℕ → E => (m : ℝ)⁻¹ • ∑ j ∈ range m, a j := by
  have h : Measurable fun a : ℕ → E => ∑ j ∈ range m, a j := Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j
  exact h.const_smul (m : ℝ)⁻¹

theorem measurable_avg : Measurable (avg : (E × ℕ) × (ℕ → E) → E) := by
  have h1 : Measurable fun p : (ℕ → E) × ℕ => (p.2 : ℝ)⁻¹ • ∑ j ∈ range p.2, p.1 j :=
    measurable_from_prod_countable_left fun m => measurable_avg_fixed m
  have h2 : Measurable fun p : (E × ℕ) × (ℕ → E) => (p.2, p.1.2) := measurable_snd.prodMk measurable_fst.snd
  have h3 := h1.comp h2
  exact h3

/-- The mean of a batch of `q.2` answers at the point `q.1`. -/
noncomputable def batchAns (H S : E →L[ℝ] E) (c : E) (q : E × ℕ) (ζ : ℕ → E) : E := (q.2 : ℝ)⁻¹ • ∑ j ∈ range q.2,
    ans H S c q.1 (ζ j)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem avg_run (H S : E →L[ℝ] E) (c : E) (q : E × ℕ) (ζ : ℕ → E) :
    avg (q, run (fun _ (_ : Unit × (ℕ → E)) => q.1) (ans H S c) 0 () ζ q.2) = batchAns H S c q ζ := by
  simp only [avg, batchAns, run_const]
  congr 1
  exact sum_congr rfl fun j hj => by rw [if_pos (mem_range.mp hj)]

/-- Batch means, with the batch size chosen as the run goes. A batch of size zero gives no information and costs nothing. -/
theorem informed_batch (H S : E →L[ℝ] E) {δ v : E} (h : H δ = S v) :
    ∃ Λ, Informed (draws (stdGaussian E)) (batchAns H S) δ Λ (fun q : E × ℕ => (q.2 : ℝ)) (‖v‖ ^ 2) := by
  have h1 := ((informed H S h).batch 0).map measurable_avg
  simp only [avg_run, mul_one] at h1
  exact ⟨_, h1⟩

/-- The direction in which the noise hides `⟪w, c⟫` best. `J` is the inverse of `H` and `S S*` the covariance of the error. -/
theorem worst_shift {H S J : E →L[ℝ] E} (HJ : ∀ x, H (J x) = x) (sJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫) (w : E) :
    H (J (S (S.adjoint (J w)))) = S (S.adjoint (J w)) ∧ ⟪w, J (S (S.adjoint (J w)))⟫ = ‖S.adjoint (J w)‖ ^ 2 := by
  refine ⟨HJ _, ?_⟩
  rw [← sJ, ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- `cor:direction`: Gaussian noise with covariance `S S*` per datum-gradient, batches whose sizes are chosen as the run goes,
and any stopping rule. The center is `c₀ + s θ` with a standard Gaussian `θ`, and `X` is any estimate of `⟪w, c⟫`. With
`s² = ‖S* J w‖² = w · H⁻¹ S S* H⁻¹ w`, the mean squared error times the expected number of datum-gradients is at least `s²`, up
to the information in the prior. -/
theorem direction {H S J : E →L[ℝ] E} (HJ : ∀ x, H (J x) = x) (sJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫) (w c₀ : E) {s : ℝ} (s0 : 0 < s)
    {μ : Measure W} [IsProbabilityMeasure μ] {rule : ℕ → W × (ℕ → E) → E × ℕ} (mr : ∀ k, Measurable (rule k)) {B : ℕ → ℝ}
    (hB : ∀ n c x ζ, used rule (batchAns H S c) 0 (fun q => (q.2 : ℝ)) n x ζ ≤ B n) {st : ℕ → Set (W × (ℕ → E))}
    (mst : ∀ n, MeasurableSet (st n)) {T : ℕ → W × (ℕ → E) → ℝ} (mT : ∀ n, Measurable (T n)) {X : (E × W) × (ℕ → ℕ → E) → ℝ}
    (hX : ∀ n (ω : (E × W) × (ℕ → ℕ → E)), (ω.1.2, run rule (batchAns H S (c₀ + s • ω.1.1)) 0 ω.1.2 ω.2 n) ∈ st n →
      T n (ω.1.2, run rule (batchAns H S (c₀ + s • ω.1.1)) 0 ω.1.2 ω.2 n) = X ω)
    (stop : ∀ᵐ ω : (E × W) × (ℕ → ℕ → E) ∂((stdGaussian E).prod μ).prod (draws (draws (stdGaussian E))),
      ∀ᶠ n in atTop, (ω.1.2, run rule (batchAns H S (c₀ + s • ω.1.1)) 0 ω.1.2 ω.2 n) ∈ st n)
    (h2 : MemLp (fun ω : (E × W) × (ℕ → ℕ → E) => X ω - ⟪w, c₀ + s • ω.1.1⟫) 2
      (((stdGaussian E).prod μ).prod (draws (draws (stdGaussian E))))) {N : ℝ}
    (hN : ∀ n, ∫ ω : (E × W) × (ℕ → ℕ → E), used rule (batchAns H S (c₀ + s • ω.1.1)) 0 (fun q => (q.2 : ℝ)) n ω.1.2 ω.2
      ∂((stdGaussian E).prod μ).prod (draws (draws (stdGaussian E))) ≤ N) :
    (‖S.adjoint (J w)‖ ^ 2) ^ 2 ≤ (∫ ω : (E × W) × (ℕ → ℕ → E), (X ω - ⟪w, c₀ + s • ω.1.1⟫) ^ 2
      ∂((stdGaussian E).prod μ).prod (draws (draws (stdGaussian E)))) *
        (‖J (S (S.adjoint (J w)))‖ ^ 2 / s ^ 2 + ‖S.adjoint (J w)‖ ^ 2 * N) := by
  obtain ⟨h1, h2'⟩ := worst_shift (S := S) HJ sJ w
  obtain ⟨Λ, hΛ⟩ := informed_batch H S h1
  have := bayes_gaussian hΛ c₀ s0 (μ := μ) mr 0 hB w mst mT hX stop h2 hN
  rwa [h2'] at this

/-- `cor:direction` for runs of growing length: `n · mse → avar` and `cost / n → crec` give `avar · crec ≥ s²`. -/
theorem direction_long_run {v N : ℕ → ℝ} {s2 Ip avar crec : ℝ} (s0 : 0 < s2) (h : ∀ n, 0 < n → s2 ^ 2 ≤ v n * (Ip + s2 * N n))
    (hv : Tendsto (fun n : ℕ => n * v n) atTop (𝓝 avar)) (hN : Tendsto (fun n : ℕ => N n / n) atTop (𝓝 crec)) : s2 ≤ avar *
        crec := by
  have := long_run h hv hN
  rw [sq] at this
  exact le_of_mul_le_mul_right this s0

end RTS.CostGaussian
