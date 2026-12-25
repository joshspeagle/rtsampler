import RTS.Paper.Thermostat.EpochHeat
import RTS.Accuracy.Epochs.IndependentBatchesCase

/-!
# Shuffled-epoch duality (`prop:epochs`, Proposition 5)

The paper (writing `γ_r` for refresh friction and `r(t)` for position autocorrelation, called `γ` and `ρ(t)` in the Lean definitions below):

> **Proposition 5 (Shuffled-epoch duality).** Suppose `L` and the per-observation gradient errors satisfy the bounded-derivative conditions of
> Appendix B (such as logistic regression with a Gaussian prior). Let each epoch traverse the `N` observations in an independent random
> permutation, fix `γ_r > 0` and the number of steps per epoch `N/B`, and let `h → 0`.
>
> (i) Under the undamped kick `v⁺ = v + h ḡ(y)`, the stationary bias of every smooth observable `f` as in Theorem 4 is `O(h²)`.
>
> (ii) Under the directional kick, the stationary bias is `O(h)` in general. For `π = N(0, I_D)` with position-independent errors, the
> stationary variance along any unit vector `u ∈ ℝ^D` satisfies
>
> `1 - (h/(2γ_r)) (N/(N - 1)) (uᵀ Σ₁ u)/B + O(h²)`.
>
> (iii) Let `π = N(0, I_D)` with position-independent errors, and take `h → 0` while holding the epoch duration `τ = hN/B` fixed. Averaged
> across steps within an epoch, the undamped kick retains the exact fraction
>
> `1 - (2/τ²) ∫_0^τ (τ - t) r(t) dt`
>
> of the excess variance produced by independent batches, where `r(t)` is the position autocorrelation function of a coordinate of the Langevin
> dynamics. This retained fraction is at most `(1/12) τ²` for every `γ_r > 0`. Along any principal axis of a general Gaussian target with
> standard deviation `σ`, the same formula holds with `τ/σ` and `γ_r σ` replacing `τ` and `γ_r`.
>
> For independent mini-batches, parts (i) and (ii) reverse: the undamped kick has `O(h)` bias, whereas the directional kick achieves `O(h²)` bias.

**Where to look.** The epochs are defined in `EpochChain.lean`: `epoch S` makes the `m` steps of one epoch with the one-step map `S`, and
`epochLaw` is the distribution of its random numbers, in which all orders of the data are equally likely. `undampedStep` is the step with the
undamped kick, and `step` is Algorithm 1. The theorems are
* `plain_kick`: part (i),
* `friction_shuffled`: the first sentence of part (ii), that the bias is `h c_f + O(h²)`,
* `friction_shuffled_normal`: the second sentence of part (ii), which also shows that `c_f` is not zero in general,
* `shuffled_heat`: part (iii) for one step size. The shuffled epochs retain the fraction `heatFraction γ h m B` of the amount by which
  independent batches increase the variance,
* `shuffled_heat_limit`: the limit of this fraction for `h → 0` and `m h → τ`, and the bound `τ²/12`,
* `shuffled_heat_axis` and `shuffled_heat_axis_limit`: the last sentence of part (iii),
* `plain_independent` and `plain_independent_normal`: the undamped kick with independent batches.
The kick (14) with independent batches is Theorem 4 (`Bias.lean`) and, under the assumptions of parts (i) and (ii), Theorem 11
(`Coefficient.lean`). The definitions for part (iii) are in `EpochHeat.lean`: `epochVariance` is the mean of a variance over the steps of an
epoch, and `Autocorrelation γ ρ` says what `ρ` is.

**Notation.** `N` is the number `Fintype.card ι` of observations, `B = 2 |J|`, and `m = N/B` is the number of steps per epoch. The distribution
`p` of a single draw gives every observation the probability `1/N`, so that `covMatrix p` is `Σ₁`. For the normal target the score is `-x`, and
the estimate from the observation `i` is `-x + ζ i`. The three distributions in part (iii) are `μ` for shuffled epochs, `ν` for independent
batches, and `ν₀` for the undamped kick with exact scores, which is the case `ζ = 0`. The amount by which the errors of a chain increase the
variance of `u · x`, compared with `ν₀`, is called the heat of the chain.

**Differences from the paper.**
* The stationary distribution in parts (i) and (ii) is that of the state at the end of an epoch, because the state inside an epoch depends on
  the batches that remain. The theorem `EpoRec.records` in the file `RTS/Accuracy/Epochs/StatesInsideEpoch.lean` of the archive says that the
  mean of `f` after any other number of steps differs from this one by `O(h²)`, so the orders in both parts are the same at every step.
* The functions `f` in parts (i) and (ii) belong to the class `𝒮` of Appendix B, which contains the functions of Theorem 4
  (`ExponentialGrowth.slow`).
* Part (iii) compares the variances with that of the chain with exact scores, which differs from the variance of the target by `O(h²)`. The
  paper does not say with what it compares. Lean has the variance along every unit vector `u` in place of the variance of a parameter.
* Part (iii) has one statement for every step size `h < 2` and one for the limit, which together say more than the paper. The fraction depends
  neither on the errors nor on the direction `u`, and `m h` may converge to `τ` in place of being equal to it.
* For the other normal targets the statement is about any stationary distributions with finite second moments, and the mean of the target is
  zero. For `N(0, I)` Lean also says that every chain has exactly one stationary distribution.

**The assumptions can hold.** A logistic regression with a normal prior satisfies those of parts (i) and (ii) (`logistic_setting`), for every
number of observations that is a multiple of `B`. The example at the end of the file has data for part (iii). The function `ρ` exists
(`autocorrelation_exists`).
-/

open MeasureTheory Measure ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.Paper.Thermostat

/-- **The mean of `f` under `μ h` is `E_π f + h c + O(h²)`**, for all `h ≤ h₁`. -/
def BiasFirst {E : Type*} [MeasurableSpace E] (μ : ℝ → Measure (State E)) (h₁ : ℝ) (π : Measure E) (f : E → ℝ) (c : ℝ) : Prop :=
  ∃ C : ℝ, ∀ h, 0 < h → h ≤ h₁ → Integrable (fun z => f z.1) (μ h) ∧ |∫ z, f z.1 ∂μ h - (∫ x, f x ∂π + h * c)| ≤ C * h ^ 2

/-! ### These chains are those of the archive -/

section Bridge

open EpoWord (wk mx)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem biasFirst_of_order [MeasurableSpace E] {U : Type*} [MeasurableSpace U] {ρ : Measure U} [IsProbabilityMeasure ρ]
    {T : ℝ → State E → U → State E} (mT : ∀ h, Measurable fun q : State E × U => T h q.1 q.2) {k : ℝ → Kernel (State E) (State E)}
    (hk : ∀ h z, k h z = ρ.map (T h z)) {h₁ : ℝ} {μ : ℝ → Measure (State E)} (hμ : ∀ h, 0 < h → h ≤ h₁ → OnlyStationary (T h) ρ (μ h))
    {π : Measure E} {f : E → ℝ} {c b : ℝ} (O : EpoMain.Order12 {0} π k h₁ f c b) : BiasFirst μ h₁ π f c := by
  obtain ⟨D, D0, H⟩ := O
  refine ⟨D * h₁ + |b|, fun h a a' => ?_⟩
  obtain ⟨i, e⟩ := H h a a' (μ h) (hμ h a a').1 ((hμ h a a').stat (mT h) (hk h))
  refine ⟨i, ?_⟩
  have t : ∫ z, f z.1 ∂μ h - (∫ x, f x ∂π + h * c) = (∫ z, f z.1 ∂μ h - (∫ x, f x ∂π + h * c + h ^ 2 * b)) + h ^ 2 * b := by ring
  have b' : |h ^ 2 * b| = h ^ 2 * |b| := by rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
  have d : D * h ^ 3 ≤ D * h₁ * h ^ 2 := by
    calc D * h ^ 3 = D * h ^ 2 * h := by ring
      _ ≤ D * h ^ 2 * h₁ := mul_le_mul_of_nonneg_left a' (mul_nonneg D0 (sq_nonneg h))
      _ = _ := by ring
  rw [t]
  refine (abs_add_le _ _).trans ?_
  rw [b', add_mul]
  linarith

/-- For the standard normal target, the means of `u · x` and `(u · x)²` give the variance of `u · x`. -/
theorem variance_first [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : ℝ → Measure (State E)} {h₁ : ℝ}
    (pr : ∀ h, 0 < h → h ≤ h₁ → IsProbabilityMeasure (μ h)) {u : E} {c c₁ : ℝ} (m2 : ∫ x, ⟪u, x⟫ ^ 2 ∂stdGaussian E = 1)
    (sq : BiasFirst μ h₁ (stdGaussian E) (fun x => ⟪u, x⟫ ^ 2) c) (lin : BiasFirst μ h₁ (stdGaussian E) (fun x => ⟪u, x⟫) c₁) :
    ∃ C : ℝ, ∀ h, 0 < h → h ≤ h₁ → |Var[fun z : State E => ⟪u, z.1⟫; μ h] - (1 + h * c)| ≤ C * h ^ 2 := by
  obtain ⟨C₂, H₂⟩ := sq
  obtain ⟨C₁, H₁⟩ := lin
  have m1 : ∫ x, ⟪u, x⟫ ∂stdGaussian E = 0 := integral_strongDual_stdGaussian (innerSL ℝ u)
  obtain ⟨K, hK⟩ : ∃ K, K = |c₁| + C₁ * h₁ := ⟨_, rfl⟩
  refine ⟨C₂ + K ^ 2, fun h a b => ?_⟩
  have := pr h a b
  obtain ⟨i2, e2⟩ := H₂ h a b
  obtain ⟨i1, e1⟩ := H₁ h a b
  have v := variance_eq_sub ((memLp_two_iff_integrable_sq i1.aestronglyMeasurable).mpr i2)
  simp only [Pi.pow_apply] at v
  rw [v]
  rw [m1, zero_add] at e1
  rw [m2] at e2
  generalize ∫ z : State E, ⟪u, z.1⟫ ^ 2 ∂μ h = A at e2 ⊢
  generalize ∫ z : State E, ⟪u, z.1⟫ ∂μ h = M at e1 ⊢
  have C0 : 0 ≤ C₁ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans e1) (by positivity)
  have bM : |M| ≤ K * h := by
    have t : M = (M - h * c₁) + h * c₁ := by ring
    have q : C₁ * h ^ 2 ≤ C₁ * h₁ * h := by
      calc C₁ * h ^ 2 = C₁ * h * h := by ring
        _ ≤ C₁ * h * h₁ := mul_le_mul_of_nonneg_left b (mul_nonneg C0 a.le)
        _ = _ := by ring
    rw [t]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos a, hK, add_mul]
    linarith
  have sM : M ^ 2 ≤ (K * h) ^ 2 := by rw [← sq_abs M]; exact pow_le_pow_left₀ (abs_nonneg _) bM 2
  have k : (C₂ + K ^ 2) * h ^ 2 = C₂ * h ^ 2 + (K * h) ^ 2 := by ring
  obtain ⟨l, r⟩ := abs_le.mp e2
  have s0 := sq_nonneg M
  rw [k, abs_le]
  constructor <;> linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {p : Measure ι} {L : E → ℝ} {g : ι → E → E} {m : ℕ}

omit [Fintype ι] [MeasurableSingletonClass ι] in
theorem SmoothSetting.target (A : SmoothSetting L p g) {γ : ℝ} (hγ : 0 < γ) :
    EpoMain.Target (fun z : E × E => ‖z‖ ^ 2) {0} (posterior L) (score L) γ := by
  obtain ⟨S, hs⟩ := A.force
  obtain ⟨α, ζ, α0, inw⟩ := A.inward
  exact EpoMain.target_space hγ A.smooth (grad_score L) hs α0 inw

omit [MeasurableSpace E] [BorelSpace E] in
theorem SmoothSetting.sum_zero [IsProbabilityMeasure p] (A : SmoothSetting L p g) (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι) (x : E) :
    ∑ i, (g i x - score L x) = 0 := by
  have z := A.mean_zero x
  have : Nonempty ι := nonempty_of_isProbabilityMeasure p
  simp only [uniform, ← smul_sum] at z
  exact (smul_eq_zero.mp z).resolve_left (one_div_ne_zero (by exact_mod_cast Fintype.card_ne_zero))

/-- The variance of the error of a batch along `u`. -/
theorem batch_variance [DecidableEq J] [IsProbabilityMeasure p] (hB : 2 ≤ Fintype.card J) {ζ : ι → E} (mean0 : ∑ i, p.real {i} • ζ i = 0) (u : E) :
    ∑ b : (J → ι) × (J → ι), (batchLaw J p).real {b} * ⟪CutSharp.nv (BatchVar.av ζ) b, u⟫ ^ 2 =
      ⟪u, covMatrix p ζ u⟫ / (2 * Fintype.card J) := by
  have w0 : ∀ i, 0 ≤ p.real {i} := fun _ => measureReal_nonneg
  have T := (CutSharp.half_batch (J := J) (h := 1) w0 (weights_sum (p := p)) mean0 hB).noise_cov u
  have k := CutSharp.half_cov (J := J) (h := 1) w0 (weights_sum (p := p)) mean0 hB u
  have e := T.trans k
  simp only [one_mul, one_pow] at e
  have c : ⟪u, covMatrix p ζ u⟫ = ⟪BatchVar.Cv (fun i => p.real {i}) ζ u, u⟫ := by rw [cov_form mean0, BatchVar.Cv_form]
  have l : ∀ b : (J → ι) × (J → ι), (batchLaw J p).real {b} * ⟪CutSharp.nv (BatchVar.av ζ) b, u⟫ ^ 2 =
      CutSharp.pp (BatchVar.pr fun i => p.real {i}) b * ⟪u, CutSharp.nv (BatchVar.av ζ) b⟫ ^ 2 := fun b => by
    rw [batch_prob, real_inner_comm]
  simp only [l]
  rw [e, c, real_inner_smul_left]
  ring

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- One step of Algorithm 1 in the archive. -/
theorem step_mv (hB : 2 ≤ Fintype.card J) {s : E → E} {ξ g : ι → E → E} (hg : ∀ i x, g i x = s x + ξ i x) (h γ : ℝ)
    (b : (J → ι) × (J → ι)) (z : State E) (ζ : E) :
    step h γ g z (b, ζ) = KineticRefresh.mv (ChainStep.GG s (EpoData.nA ξ) (EpoData.KA (3 / 2) ξ) h b z) (RefreshExpansion.ca γ h)
      (RefreshExpansion.cs γ h) ζ := by
  classical
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have e : g = fun i y => s y + ξ i y := funext fun i => funext fun y => hg i y
  rw [step_eq, e]
  exact CutSharp.algo2_step hB s h γ b z.1 z.2 ζ

variable [DecidableEq J] [DecidableEq ι]

/-- **The epochs with the undamped kick** in the archive. -/
theorem plain_epoch [Nonempty J] [Nonempty (Order m J ι)] {s : E → E} (cs : Continuous s) {ξ g : ι → E → E} (cξ : ∀ i, Continuous (ξ i))
    (hg : ∀ i x, g i x = s x + ξ i x) (h γ : ℝ) (z : State E) :
    EpoLaw.epoch s (fun (b : J ⊕ J → ι) x => BatchVar.av (fun d => ξ d x) b) (fun _ _ _ => 1) γ (EpoData.pe m (J ⊕ J) ι)
      (fun σ => EpoCases.pass (id σ)) h z = (epochLaw m J ι E).map (epoch (undampedStep h γ g) z) := by
  have cg : ∀ i, Continuous (g i) := fun i => (cs.add (cξ i)).congr fun x => (hg i x).symm
  have M : GrowKernel.Msr s (fun (b : J ⊕ J → ι) x => BatchVar.av (fun d => ξ d x) b) (fun (_ : J ⊕ J → ι) (_ : E) => (1 : E →L[ℝ] E)) :=
    ⟨cs.measurable, fun b => ((continuous_finsetSum _ fun j _ => cξ (b j)).const_smul ((Fintype.card (J ⊕ J) : ℝ)⁻¹)).measurable,
      fun _ => measurable_snd⟩
  exact epoch_kernel (T := fun (b : J ⊕ J → ι) z ζ => undampedStep h γ g z ((fun j => b (Sum.inl j), fun j => b (Sum.inr j)), ζ))
    (fun b => undampedStep_measurable cg h γ _)
    (fun b z => fixed_kernel (Kh := fun _ _ _ => 1) M γ b (undampedStep_measurable cg h γ _)
      (fun z ζ => undampedStep_mv hg (fun x => av_sum _ b) h γ z ζ) z) (fun σ e k => σ (e, k)) (fun σ e z ξ => rfl) z

/-- **The epochs of Algorithm 1** in the archive. -/
theorem friction_epoch [Nonempty (Order m J ι)] (hB : 2 ≤ Fintype.card J) {s : E → E} (cs : Continuous s) {ξ g : ι → E → E}
    (cξ : ∀ i, Continuous (ξ i)) (hg : ∀ i x, g i x = s x + ξ i x) (h γ : ℝ) (z : State E) :
    EpoLaw.epoch s (EpoData.nA ξ) (EpoData.KA (3 / 2) ξ) γ (EpoData.pe m (J ⊕ J) ι) (fun σ => EpoCases.halves (id σ)) h z =
      (epochLaw m J ι E).map (epoch (step h γ g) z) := by
  have cg : ∀ i, Continuous (g i) := fun i => (cs.add (cξ i)).congr fun x => (hg i x).symm
  have mT : ∀ b : (J → ι) × (J → ι), Measurable fun q : State E × E => step h γ g q.1 (b, q.2) := fun b =>
    (step_measurable (fun i => (cg i).measurable) h γ).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact epoch_kernel (T := fun (b : (J → ι) × (J → ι)) z ζ => step h γ g z (b, ζ)) mT
    (fun b z => fixed_kernel (Kh := EpoData.KA (3 / 2) ξ) (algorithm_msr cs cξ h) γ b (mT b) (fun z ζ => step_mv hB hg h γ b z ζ) z)
    (fun σ e => batchOf σ e) (fun σ e z ξ => rfl) z

omit [DecidableEq J] [DecidableEq ι] in
/-- **Independent batches with the undamped kick** in the archive. -/
theorem plain_kernel [Nonempty J] [IsProbabilityMeasure p] {s : E → E} (cs : Continuous s) {ξ g : ι → E → E} (cξ : ∀ i, Continuous (ξ i))
    (hg : ∀ i x, g i x = s x + ξ i x) (h γ : ℝ) (z : State E) :
    ChainStep.Pk s (fun (b : (J → ι) × (J → ι)) x => CutSharp.nv (BatchVar.av fun i => ξ i x) b) (batchLaw J p) (fun _ _ _ => 1) γ h z =
      (drawLaw J E p).map (undampedStep h γ g z) := by
  classical
  have cg : ∀ i, Continuous (g i) := fun i => (cs.add (cξ i)).congr fun x => (hg i x).symm
  have M : GrowKernel.Msr s (fun (b : (J → ι) × (J → ι)) x => CutSharp.nv (BatchVar.av fun i => ξ i x) b)
      (fun (_ : (J → ι) × (J → ι)) (_ : E) => (1 : E →L[ℝ] E)) := ⟨cs.measurable, (algorithm_msr cs cξ h).2, fun _ => measurable_snd⟩
  have me : Measurable (undampedStep (J := J) h γ g z) := (measurable_of_batches (undampedStep_measurable cg h γ)).comp measurable_prodMk_left
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  have mm : Measurable fun u : Draws J ι E => f (undampedStep h γ g z u) := mf.comp me
  rw [lintegral_map mf me, GrowKernel.lint_Pk (Kh := fun _ _ _ => 1) M γ mf, drawLaw, lintegral_prod _ mm.aemeasurable, lintegral_fintype]
  refine sum_congr rfl fun b _ => ?_
  congr 1
  exact lintegral_congr fun ζ => by
    rw [undampedStep_mv (n := fun (b : (J → ι) × (J → ι)) x => CutSharp.nv (BatchVar.av fun i => ξ i x) b) (b := b) hg
      (fun x => nv_mean (fun i => ξ i x) b)]

end Bridge

/-! ### Shuffled epochs -/

section Shuffled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  -- the distribution of an observation in a batch, and `m = N/B` steps per epoch
  {p : Measure ι} [IsProbabilityMeasure p] {m : ℕ} {L : E → ℝ} {g : ι → E → E} {γ : ℝ}

/-- **Proposition 5 (i)** (`prop:epochs`). With the undamped kick the bias on shuffled data is `h² b_f + O(h³)`. -/
theorem plain_kick (A : SmoothSetting L p g) (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι) (hγ : 0 < γ)
    (steps : Fintype.card ι = m * (2 * Fintype.card J)) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ μ : ℝ → Measure (State E),
      -- for all small `h`, `μ h` is the only stationary distribution of the chain of epochs
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (epoch (undampedStep h γ g)) (epochLaw m J ι E) (μ h)) ∧
      ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) → ∃ b : ℝ, BiasSecond μ h₁ (posterior L) f b := by
  let dJ : DecidableEq J := Classical.decEq J
  let dι : DecidableEq ι := Classical.decEq ι
  obtain ⟨hD, m0, nJ, nO⟩ := epoch_counts (J := J) p steps
  have cξ : ∀ i, Continuous fun x => g i x - score L x := fun i => (A.errors i).1.continuous
  have hg : ∀ i x, g i x = score L x + (g i x - score L x) := fun i x => (add_sub_cancel _ _).symm
  obtain ⟨h₁, h10, one, H⟩ := EpoData.shuffled (K := J ⊕ J) (A.target hγ) A.errors
    (fun d b hb x => by rw [Set.mem_singleton_iff.mp hb, add_zero]) (A.sum_zero uniform) (EpoData.pe_wt hD) m0 id
  have k := fun h z => plain_epoch (m := m) (J := J) A.continuous_score cξ hg h γ z
  have mT : ∀ h, Measurable fun q : State E × (Order m J ι × (Fin m → E)) => epoch (undampedStep h γ g) q.1 q.2 := fun h =>
    epoch_measurable (T := fun (b : (J → ι) × (J → ι)) z ξ => undampedStep h γ g z (b, ξ)) (undampedStep_measurable A.continuous h γ)
      (fun σ e => batchOf σ e) fun _ _ _ _ => rfl
  obtain ⟨μ, hμ⟩ := choose_laws mT k one
  exact ⟨h₁, h10, μ, hμ, fun f hf => let ⟨b, O⟩ := H f (slowGrowth_iff.mp hf); ⟨b, biasSecond_of_order mT k hμ O⟩⟩

/-- **Proposition 5 (ii), the order.** With the kick (14) the bias on shuffled data is `h c_f + O(h²)`. -/
theorem friction_shuffled (A : SmoothSetting L p g) (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι) (hB : 2 ≤ Fintype.card J) (hγ : 0 < γ)
    (steps : Fintype.card ι = m * (2 * Fintype.card J)) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ μ : ℝ → Measure (State E),
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (epoch (step h γ g)) (epochLaw m J ι E) (μ h)) ∧
      ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) → ∃ c : ℝ, BiasFirst μ h₁ (posterior L) f c := by
  let dJ : DecidableEq J := Classical.decEq J
  let dι : DecidableEq ι := Classical.decEq ι
  obtain ⟨hD, m0, nJ, nO⟩ := epoch_counts (J := J) p steps
  have nι : Nonempty ι := nonempty_of_isProbabilityMeasure p
  have cξ : ∀ i, Continuous fun x => g i x - score L x := fun i => (A.errors i).1.continuous
  have hg : ∀ i x, g i x = score L x + (g i x - score L x) := fun i x => (add_sub_cancel _ _).symm
  obtain ⟨h₁, h10, one, H⟩ := EpoData.algo2 (J := J) (κ := 3 / 2) (A.target hγ) hB (by norm_num) A.errors
    (fun d b hb x => by rw [Set.mem_singleton_iff.mp hb, add_zero]) (A.sum_zero uniform) (EpoData.pe_wt hD) m0 id
  have k := fun h z => friction_epoch (m := m) hB A.continuous_score cξ hg h γ z
  have mS : ∀ h (b : (J → ι) × (J → ι)), Measurable fun q : State E × E => step h γ g q.1 (b, q.2) := fun h b =>
    (step_measurable (fun i => (A.continuous i).measurable) h γ).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have mT : ∀ h, Measurable fun q : State E × (Order m J ι × (Fin m → E)) => epoch (step h γ g) q.1 q.2 := fun h =>
    epoch_measurable (T := fun (b : (J → ι) × (J → ι)) z ξ => step h γ g z (b, ξ)) (mS h) (fun σ e => batchOf σ e) fun _ _ _ _ => rfl
  obtain ⟨μ, hμ⟩ := choose_laws mT k one
  refine ⟨h₁, h10, μ, hμ, fun f hf => ?_⟩
  obtain ⟨⟨φ, tφ, qφ⟩, K⟩ := H f (slowGrowth_iff.mp hf)
  obtain ⟨⟨v, tv, qv⟩, K⟩ := K φ tφ qφ
  exact ⟨_, biasFirst_of_order mT k hμ (K v tv qv)⟩

/-- **Proposition 5 (ii), the normal target.** The target is `N(0, I)`, the errors `ζ i` do not depend on the position, and `u` is a unit vector.
The variance of `u · x` is too small by a term of order `h`, unless `uᵀ Σ₁ u = 0`. -/
theorem friction_shuffled_normal {ζ : ι → E} (mean_zero : ∑ i, ζ i = 0) (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι)
    (hB : 2 ≤ Fintype.card J) (hγ : 0 < γ) (steps : Fintype.card ι = m * (2 * Fintype.card J)) {u : E} (hu : ‖u‖ = 1) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ μ : ℝ → Measure (State E),
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (epoch (step h γ fun i x => -x + ζ i)) (epochLaw m J ι E) (μ h)) ∧
      ∃ C : ℝ, ∀ h, 0 < h → h ≤ h₁ → |Var[fun z : State E => ⟪u, z.1⟫; μ h] -
        (1 - h / (2 * γ) * (Fintype.card ι / (Fintype.card ι - 1)) * (⟪u, covMatrix p ζ u⟫ / (2 * Fintype.card J)))| ≤ C * h ^ 2 := by
  let dJ : DecidableEq J := Classical.decEq J
  let dι : DecidableEq ι := Classical.decEq ι
  obtain ⟨hD, m0, nJ, nO⟩ := epoch_counts (J := J) p steps
  have nι : Nonempty ι := nonempty_of_isProbabilityMeasure p
  have cs : Continuous fun x : E => -x := continuous_neg
  have cξ : ∀ i, Continuous fun _ : E => ζ i := fun _ => continuous_const
  obtain ⟨h₁, b, h10, one, m2, O, -⟩ := EpoEx.shuffled_gauss (J := J) (κ := 3 / 2) hγ (by norm_num) hB m0 hD mean_zero u
  obtain ⟨h₂, h20, -, H⟩ := EpoData.algo2 (J := J) (κ := 3 / 2) (EpoEx.target_gauss (E := E) hγ) hB (by norm_num) (ξ := fun d _ => ζ d)
    (fun d => CutSharp.BD.const (ζ d)) (fun _ _ _ _ => rfl) (fun _ => mean_zero) (EpoData.pe_wt hD) m0 id
  obtain ⟨⟨φ, tφ, qφ⟩, K⟩ := H (fun x => ⟪u, x⟫) (ExplSize.mean_fn u).1
  obtain ⟨⟨v, tv, qv⟩, K⟩ := K φ tφ qφ
  have small : ∀ {f : E → ℝ} {k : ℝ → Kernel (E × E) (E × E)} {c b h₀ : ℝ}, min h₁ h₂ ≤ h₀ → EpoMain.Order12 {0} (stdGaussian E) k h₀ f c b →
      EpoMain.Order12 {0} (stdGaussian E) k (min h₁ h₂) f c b := fun le ⟨D, D0, H⟩ => ⟨D, D0, fun h a a' => H h a (a'.trans le)⟩
  have k := fun h z => friction_epoch (m := m) hB cs cξ (g := fun i x => -x + ζ i) (fun _ _ => rfl) h γ z
  have mS : ∀ h (b : (J → ι) × (J → ι)), Measurable fun q : State E × E => step h γ (fun i x => -x + ζ i) q.1 (b, q.2) := fun h b =>
    (step_measurable (fun i => (cs.add (cξ i)).measurable) h γ).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have mT : ∀ h, Measurable fun q : State E × (Order m J ι × (Fin m → E)) => epoch (step h γ fun i x => -x + ζ i) q.1 q.2 := fun h =>
    epoch_measurable (T := fun (b : (J → ι) × (J → ι)) z ξ => step h γ (fun i x => -x + ζ i) z (b, ξ)) (mS h) (fun σ e => batchOf σ e)
      fun _ _ _ _ => rfl
  obtain ⟨μ, hμ⟩ := choose_laws mT k fun h a a' => one h a (a'.trans (min_le_left _ _))
  refine ⟨min h₁ h₂, lt_min h10 h20, μ, hμ, ?_⟩
  obtain ⟨C, hC⟩ := variance_first (fun h a a' => (hμ h a a').1) (by rw [m2, hu, one_pow])
    (biasFirst_of_order mT k hμ (small (min_le_left _ _) O)) (biasFirst_of_order mT k hμ (small (min_le_right _ _) (K v tv qv)))
  refine ⟨C, fun h a a' => (le_of_eq ?_).trans (hC h a a')⟩
  have N2 : 2 ≤ Fintype.card ι := by rw [steps]; nlinarith
  have N1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast N2
                                               linarith
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have J0 : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have z : ∑ i, p.real {i} • ζ i = 0 := by simp only [uniform, ← smul_sum, mean_zero, smul_zero]
  rw [cov_form z]
  simp only [uniform, ← mul_sum]
  congr 2
  field_simp
  ring

end Shuffled

/-! ### Epochs of a fixed duration -/

section Duration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p] {m : ℕ}
  {ζ : ι → E} {γ : ℝ}

/-- **Proposition 5 (iii), for one step size `h < 2`.** The target is `N(0, I)`, the errors `ζ i` do not depend on the position, and an epoch
has `m = N/B ≥ 2` steps. Averaged over the steps of an epoch, the heat of the shuffled epochs is the fraction `heatFraction γ h m B` of the heat
of independent batches. -/
theorem shuffled_heat {h : ℝ} (mean_zero : ∑ i, ζ i = 0) (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι) (hγ : 0 < γ) (h0 : 0 < h)
    (h2 : h < 2) (two : 2 ≤ m) (steps : Fintype.card ι = m * (2 * Fintype.card J)) :
    ∃ μ ν ν₀ : Measure (State E),
      -- the only stationary distributions with shuffled epochs, with independent batches, and with exact scores
      OnlyStationary (epoch (undampedStep h γ fun i x => -x + ζ i)) (epochLaw m J ι E) μ ∧
      OnlyStationary (undampedStep h γ fun i x => -x + ζ i) (drawLaw J E p) ν ∧
      OnlyStationary (undampedStep h γ fun _ x => -x) (drawLaw J E p) ν₀ ∧
      ∀ u : E, ‖u‖ = 1 →
        epochVariance m (undampedStep (J := J) h γ fun i x => -x + ζ i) μ u - Var[fun z : State E => ⟪u, z.1⟫; ν₀] =
          heatFraction γ h m (2 * Fintype.card J) * (Var[fun z : State E => ⟪u, z.1⟫; ν] - Var[fun z : State E => ⟪u, z.1⟫; ν₀]) ∧
        -- independent batches cause heat, unless the errors have no part along `u`
        (⟪u, covMatrix p ζ u⟫ ≠ 0 → Var[fun z : State E => ⟪u, z.1⟫; ν₀] < Var[fun z : State E => ⟪u, z.1⟫; ν]) := by
  obtain ⟨⟨μ, hμ, M⟩, ν, hν, N⟩ := heat_laws (J := J) (p := p) hγ h0 h2 steps ζ
  obtain ⟨-, ν₀, hν₀, N₀⟩ := heat_laws (J := J) (p := p) hγ h0 h2 steps fun _ => (0 : E)
  simp only [add_zero] at hν₀
  refine ⟨μ, ν, ν₀, hμ, hν, hν₀, fun u hu => ?_⟩
  have := hμ.1; have := hν.1; have := hν₀.1
  have k := heat_axis (Λ := ContinuousLinearMap.id ℝ E) (σ := 1) (fun x y => rfl) hu one_pos (by simp) mean_zero uniform hγ h0 (by linarith) two
    steps M N N₀ ((hμ.2 μ hμ.1).mpr rfl) ((hν.2 ν hν.1).mpr rfl) ((hν₀.2 ν₀ hν₀.1).mpr rfl)
  simpa only [ContinuousLinearMap.id_apply, mul_one, div_one] using k

/-- **Proposition 5 (iii), the limit.** Let `h → 0`, and let the duration `m h` of the epochs converge to `τ`. The fraction of the heat that
remains converges to `1 - (2/τ²) ∫₀^τ (τ - t) ρ(t) dt`, and this number is at most `τ²/12` for every friction `γ`. -/
theorem shuffled_heat_limit {ρ : ℝ → ℝ} (autocorrelation : Autocorrelation γ ρ) (hγ : 0 < γ) {h : ℕ → ℝ} {m B : ℕ → ℕ} {τ : ℝ} (hτ : 0 < τ)
    (pos : ∀ n, 0 < h n) (small : Tendsto h atTop (𝓝 0)) (duration : Tendsto (fun n => m n * h n) atTop (𝓝 τ)) (hB : ∀ n, 1 ≤ B n) :
    Tendsto (fun n => heatFraction γ (h n) (m n) (B n)) atTop (𝓝 (1 - 2 / τ ^ 2 * ∫ t in (0 : ℝ)..τ, (τ - t) * ρ t)) ∧
      1 - 2 / τ ^ 2 * ∫ t in (0 : ℝ)..τ, (τ - t) * ρ t ≤ τ ^ 2 / 12 :=
  fraction_limit hγ autocorrelation hτ pos small duration hB

/-- **Proposition 5 (iii), other normal targets, for one step size.** The target is `N(0, Λ⁻¹)`, and the unit vector `u` is a principal axis with
the standard deviation `σ`. The distributions `μ`, `ν` and `ν₀` are stationary with shuffled epochs, with independent batches and with exact
scores. The fraction is that of the target `N(0, I)` for the friction `γσ` and the step size `h/σ`. -/
theorem shuffled_heat_axis {Λ : E →L[ℝ] E} (symmetric : ∀ x y, ⟪Λ x, y⟫ = ⟪x, Λ y⟫) {u : E} (hu : ‖u‖ = 1) {σ : ℝ} (hσ : 0 < σ)
    (axis : Λ u = (σ ^ 2)⁻¹ • u) {h : ℝ} (mean_zero : ∑ i, ζ i = 0) (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι) (hγ : 0 < γ)
    (h0 : 0 < h) (h2 : h < 2 * σ) (two : 2 ≤ m) (steps : Fintype.card ι = m * (2 * Fintype.card J)) {μ ν ν₀ : Measure (State E)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν₀]
    (moments : MemLp id 2 μ ∧ MemLp id 2 ν ∧ MemLp id 2 ν₀)
    (shuffled : Stationary (epoch (undampedStep h γ fun i x => -Λ x + ζ i)) (epochLaw m J ι E) μ)
    (independent : Stationary (undampedStep h γ fun i x => -Λ x + ζ i) (drawLaw J E p) ν)
    (exact_scores : Stationary (undampedStep h γ fun _ x => -Λ x) (drawLaw J E p) ν₀) :
    epochVariance m (undampedStep (J := J) h γ fun i x => -Λ x + ζ i) μ u - Var[fun z : State E => ⟪u, z.1⟫; ν₀] =
        heatFraction (γ * σ) (h / σ) m (2 * Fintype.card J) * (Var[fun z : State E => ⟪u, z.1⟫; ν] - Var[fun z : State E => ⟪u, z.1⟫; ν₀]) ∧
      (⟪u, covMatrix p ζ u⟫ ≠ 0 → Var[fun z : State E => ⟪u, z.1⟫; ν₀] < Var[fun z : State E => ⟪u, z.1⟫; ν]) :=
  heat_axis symmetric hu hσ axis mean_zero uniform hγ h0 h2 two steps moments.1 moments.2.1 moments.2.2 shuffled independent exact_scores

/-- **Proposition 5 (iii), other normal targets, the limit.** It is the number of `shuffled_heat_limit` with `τ/σ` and `γσ` in place of `τ` and
`γ`. -/
theorem shuffled_heat_axis_limit {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ → ℝ} (autocorrelation : Autocorrelation (γ * σ) ρ) (hγ : 0 < γ) {h : ℕ → ℝ}
    {m B : ℕ → ℕ} {τ : ℝ} (hτ : 0 < τ) (pos : ∀ n, 0 < h n) (small : Tendsto h atTop (𝓝 0))
    (duration : Tendsto (fun n => m n * h n) atTop (𝓝 τ)) (hB : ∀ n, 1 ≤ B n) :
    Tendsto (fun n => heatFraction (γ * σ) (h n / σ) (m n) (B n)) atTop
        (𝓝 (1 - 2 / (τ / σ) ^ 2 * ∫ t in (0 : ℝ)..τ / σ, (τ / σ - t) * ρ t)) ∧
      1 - 2 / (τ / σ) ^ 2 * ∫ t in (0 : ℝ)..τ / σ, (τ / σ - t) * ρ t ≤ (τ / σ) ^ 2 / 12 :=
  fraction_limit (mul_pos hγ hσ) autocorrelation (div_pos hτ hσ) (fun n => div_pos (pos n) hσ) (by simpa using small.div_const σ)
    ((duration.div_const σ).congr fun n => by ring) hB

/-- The assumptions of `shuffled_heat` can hold together, with errors that cause heat: four observations with the errors `1, -1, 1, -1`,
batches of two observations and two steps per epoch, for example with `γ = h = 1`. -/
example : ∃ (p : Measure (Fin 4)) (ζ : Fin 4 → ℝ), IsProbabilityMeasure p ∧ ∑ i, ζ i = 0 ∧
    (∀ i, p.real {i} = 1 / Fintype.card (Fin 4)) ∧ Fintype.card (Fin 4) = 2 * (2 * Fintype.card Unit) ∧
    ⟪(1 : ℝ), covMatrix p ζ 1⟫ ≠ 0 := by
  have pr : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 4))) := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have w : ∀ i, (uniformOn (Set.univ : Set (Fin 4))).real {i} = 1 / 4 := fun i => by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton]; simp
  refine ⟨uniformOn Set.univ, ![1, -1, 1, -1], pr, by simp [Fin.sum_univ_four], fun i => by rw [w]; simp, by simp, ?_⟩
  rw [cov_form (by simp [w, Fin.sum_univ_four])]
  simp only [w, Fin.sum_univ_four]
  norm_num

end Duration

/-! ### Independent batches with the undamped kick -/

section Independent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p]
  {L : E → ℝ} {g : ι → E → E} {γ : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The errors of a batch have mean zero. -/
theorem noise_zero [DecidableEq J] (hB : 2 ≤ Fintype.card J) {ζ : ι → E} (mean0 : ∑ i, p.real {i} • ζ i = 0) :
    ∑ b : (J → ι) × (J → ι), (batchLaw J p).real {b} • CutSharp.nv (BatchVar.av ζ) b = 0 := by
  simp only [batch_prob]
  exact (CutSharp.half_batch (J := J) (h := 1) (fun _ => measureReal_nonneg) (weights_sum (p := p)) mean0 hB).noise_mean

/-- **Independent batches without friction**: the bias is `h c_f + O(h²)`. -/
theorem plain_independent (A : SmoothSetting L p g) (hB : 2 ≤ Fintype.card J) (hγ : 0 < γ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ μ : ℝ → Measure (State E),
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (undampedStep h γ g) (drawLaw J E p) (μ h)) ∧
      ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) → ∃ c : ℝ, BiasFirst μ h₁ (posterior L) f c := by
  classical
  have nJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have cξ : ∀ i, Continuous fun x => g i x - score L x := fun i => (A.errors i).1.continuous
  have hg : ∀ i x, g i x = score L x + (g i x - score L x) := fun i x => (add_sub_cancel _ _).symm
  have bd : ∀ b : (J → ι) × (J → ι), CutSharp.BD fun x => CutSharp.nv (BatchVar.av fun i => g i x - score L x) b := fun b =>
    ((CutSharp.bd_av A.errors b.1).add (CutSharp.bd_av A.errors b.2)).smul _
  obtain ⟨h₁, h10, one, H⟩ := EpoOne.independent (ν := batchLaw J p) (A.target hγ) bd
    (fun d b hb x => by rw [Set.mem_singleton_iff.mp hb, add_zero]) fun x => noise_zero hB (A.mean_zero x)
  have k := fun h z => plain_kernel (p := p) (J := J) A.continuous_score cξ hg h γ z
  have mT : ∀ h, Measurable fun q : State E × Draws J ι E => undampedStep h γ g q.1 q.2 := fun h =>
    measurable_of_batches (undampedStep_measurable A.continuous h γ)
  obtain ⟨μ, hμ⟩ := choose_laws mT k one
  refine ⟨h₁, h10, μ, hμ, fun f hf => ?_⟩
  obtain ⟨⟨φ, tφ, qφ⟩, K⟩ := H f (slowGrowth_iff.mp hf)
  obtain ⟨b, O⟩ := K φ tφ qφ
  exact ⟨_, biasFirst_of_order mT k hμ O⟩

/-- **Independent batches without friction, for the target `N(0, I)`**: the variance along a unit vector `u` is
`1 + (h / 2γ) uᵀ Σ₁ u / B + O(h²)`. -/
theorem plain_independent_normal {ζ : ι → E} (mean_zero : ∫ i, ζ i ∂p = 0) (hB : 2 ≤ Fintype.card J) (hγ : 0 < γ) {u : E} (hu : ‖u‖ = 1) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ μ : ℝ → Measure (State E),
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (undampedStep h γ fun i x => -x + ζ i) (drawLaw J E p) (μ h)) ∧
      ∃ C : ℝ, ∀ h, 0 < h → h ≤ h₁ → |Var[fun z : State E => ⟪u, z.1⟫; μ h] -
        (1 + h / (2 * γ) * (⟪u, covMatrix p ζ u⟫ / (2 * Fintype.card J)))| ≤ C * h ^ 2 := by
  classical
  have nJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have cs : Continuous fun x : E => -x := continuous_neg
  have cξ : ∀ i, Continuous fun _ : E => ζ i := fun _ => continuous_const
  have z : ∑ i, p.real {i} • ζ i = 0 := by rw [← integral_fintype Integrable.of_finite]; exact mean_zero
  have z' := noise_zero (J := J) hB z
  obtain ⟨h₁, b, h10, one, m2, O⟩ := EpoOne.independent_gauss (ν := batchLaw J p) (ξ := fun b => CutSharp.nv (BatchVar.av ζ) b) hγ z' u
  obtain ⟨h₂, h20, -, H⟩ := EpoOne.independent (ν := batchLaw J p) (n := fun b (_ : E) => CutSharp.nv (BatchVar.av ζ) b)
    (EpoEx.target_gauss (E := E) hγ) (fun b => CutSharp.BD.const _) (fun _ _ _ _ => rfl) fun _ => z'
  obtain ⟨⟨φ, tφ, qφ⟩, K⟩ := H (fun x => ⟪u, x⟫) (ExplSize.mean_fn u).1
  obtain ⟨b', O'⟩ := K φ tφ qφ
  have small : ∀ {f : E → ℝ} {k : ℝ → Kernel (E × E) (E × E)} {c b h₀ : ℝ}, min h₁ h₂ ≤ h₀ → EpoMain.Order12 {0} (stdGaussian E) k h₀ f c b →
      EpoMain.Order12 {0} (stdGaussian E) k (min h₁ h₂) f c b := fun le ⟨D, D0, H⟩ => ⟨D, D0, fun h a a' => H h a (a'.trans le)⟩
  have k := fun h z => plain_kernel (p := p) (J := J) cs cξ (g := fun i x => -x + ζ i) (fun _ _ => rfl) h γ z
  have mT : ∀ h, Measurable fun q : State E × Draws J ι E => undampedStep h γ (fun i x => -x + ζ i) q.1 q.2 := fun h =>
    measurable_of_batches (undampedStep_measurable (fun i => cs.add (cξ i)) h γ)
  obtain ⟨μ, hμ⟩ := choose_laws mT k fun h a a' => one h a (a'.trans (min_le_left _ _))
  refine ⟨min h₁ h₂, lt_min h10 h20, μ, hμ, ?_⟩
  obtain ⟨C, hC⟩ := variance_first (fun h a a' => (hμ h a a').1) (by rw [m2, hu, one_pow])
    (biasFirst_of_order mT k hμ (small (min_le_left _ _) O)) (biasFirst_of_order mT k hμ (small (min_le_right _ _) O'))
  refine ⟨C, fun h a a' => (le_of_eq ?_).trans (hC h a a')⟩
  rw [batch_variance hB z]
  congr 2
  ring

end Independent

end RTS.Paper.Thermostat
