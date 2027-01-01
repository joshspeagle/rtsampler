import RTS.Paper.Thermostat.EpochBias
import RTS.Accuracy.Epochs.HeatLeftBound
import RTS.Accuracy.Epochs.IndependentBatchesCase

/-!
# Shuffled-epoch duality (`prop:epochs`, Proposition 5)

The paper (writing `γ_r` for refresh friction and `r(t)` for position autocorrelation, called `γ` and `ρ(t)` in the Lean definitions below):

> **Proposition 5 (Shuffled-epoch duality).** Suppose `L` and per-observation gradient errors satisfy the bounded-derivative conditions of
> Appendix B. Let each epoch traverse the `N` observations in an independent random permutation, fix `γ_r > 0` and `N/B`, and let `h → 0`.
> Let `f` be as in Theorem 4, and let `φ` solve `𝓛 φ = f - E_π[f]`. In parts (i) and (ii) the stationary distribution is that of the states
> at the ends of the epochs, and the same expansions hold for the states after each earlier step of an epoch.
>
> (i) Under the undamped kick `v⁺ = v + h ḡ(y)`, the stationary bias of `f` is `h² b_f^sh + O(h³)` with the coefficient `b_f^sh` of Online
> Supplement, Equation (S72). For every other distribution of the order, such as the same fixed order in all epochs, the bias is `O(h²)` as
> well.
>
> (ii) Under the directional kick (17), the stationary bias of `f` is `h c_f + O(h²)` with
>
> `c_f = (N/(N - 1)) (1/(2B)) E[(Σ₁ v) · ∇_v φ]`, `(x, v) ~ ρ`.
>
> For `π = N(0, I_D)` with position-independent errors, the stationary variance along any unit vector `u ∈ ℝ^D` satisfies
>
> `1 - (h/(2γ_r)) (N/(N - 1)) (uᵀ Σ₁ u)/B + O(h²)`.
>
> (iii) Let `π = N(0, I_D)` with position-independent errors, and let `τ = hN/B` be the epoch duration. Averaged over steps within an epoch,
> the undamped kick retains at most the fraction `(N/(N - 1)) (τ² - h²)/12` of the variance that independent batches add to the chain with exact
> gradients, for every `γ_r > 0`, `h < 2`, and `N/B ≥ 2`. For `h → 0` with fixed `τ` the retained fraction converges to
>
> `1 - (2/τ²) ∫_0^τ (τ - t) r(t) dt ≤ τ²/12`,
>
> where `r(t)` is the position autocorrelation function of a coordinate of (3). Along any principal axis of a general Gaussian target with
> standard deviation `σ`, the same formulas hold with `τ/σ`, `h/σ`, and `γ_r σ` replacing `τ`, `h`, and `γ_r`.
>
> For independent mini-batches, parts (i) and (ii) reverse: the undamped kick has the bias `-((N - 1)/N) h c_f + O(h²)`, whereas (17)
> achieves `O(h²)` bias.

With `m = N/B` and the coefficient `b_f⁰` of Theorem 11 for exact scores, equation (S72) is
`b_f^sh = b_f⁰ + ((m² - 1)/(6 (N - 1))) E[(1/N) ∑_i ((ζ_i · ∇_x) ζ_i) · ∇_v φ]`.

**Where to look.** The epochs are defined in `EpochChain.lean`: `epoch S` makes the `m` steps of one epoch with the one-step map `S`, and
`epochLaw` is the distribution of its random numbers, in which all orders of the data are equally likely. `afterSteps S j μ` is the
distribution of the state after the first `j` steps of an epoch. `undampedStep` is the step with the undamped kick, and `step` is that
of Algorithm 1. The theorems are
* `plain_kick`: part (i), for every distribution of the order,
* `plain_shuffled`: the coefficient of `h²` in part (i) for a random order, which is the same after every step of an epoch,
* `friction_shuffled`: the first formula of part (ii), after every step of an epoch,
* `plain_independent` and `plain_independent_normal`: the undamped kick with independent batches,
* `friction_shuffled_normal`: the second formula of part (ii), which also shows that `c_f` is not zero in general,
* `shuffled_heat`: part (iii) for one step size. The shuffled epochs retain the fraction `heatFraction γ h m B` of the amount by which
  independent batches increase the variance,
* `shuffled_heat_bound`: the bound for this fraction at every step size,
* `shuffled_heat_limit`: its limit for `h → 0` and `m h → τ`, and the bound `τ²/12`,
* `shuffled_heat_axis` and `shuffled_heat_axis_limit`: the last sentence of part (iii).
The kick (17) with independent batches is Theorem 4 (`Bias.lean`) and, under the assumptions of parts (i) and (ii), Theorem 11
(`Coefficient.lean`). The definitions for part (iii) are in `EpochHeat.lean`: `epochVariance` is the mean of a variance over the steps of an
epoch, and `Autocorrelation γ ρ` says what `ρ` is (the function `r(t)` of the paper). The definitions for parts (i) and (ii) are in
`EpochBias.lean`: `BiasFirst` says that a bias is `h c + O(h²)`, the number `batchHeat J L p g φ` is `(1/(2B)) E[(Σ₁ v) · ∇_v φ]`, and
`errorDrift` is the vector `(1/N) ∑_i (ζ_i · ∇_x) ζ_i`.

**Notation.** `N` is the number `Fintype.card ι` of observations, `B = 2 |J|`, and `m = N/B` is the number of steps per epoch. The
distribution `p` of a single draw gives every observation the probability `1/N`, so that `covMatrix p` is `Σ₁`. For the normal target the
score is `-x`, and the estimate from the observation `i` is `-x + ζ i`. The three distributions in part (iii) are `μ` for shuffled epochs,
`ν` for independent batches, and `ν₀` for the undamped kick with exact scores, which is the case `ζ = 0`. The amount by which the errors of
a chain increase the variance of `u · x`, compared with `ν₀`, is called the heat of the chain.

**Differences from the paper.**
* The stationary distribution in parts (i) and (ii) is that of the state at the end of an epoch, because the state inside an epoch depends
  on the batches that remain. For a random order the theorems say that the same coefficients hold after every step. For a fixed order the
  mean of `f` after any other number of steps differs from this one by `O(h²)` (`EpoRec.records` in the archive).
* The functions `f` in parts (i) and (ii) belong to the class `𝒮` of Appendix B, as in Theorem 4. The solution `φ` of the Poisson equation
  exists (`bias_coefficient`), and the formulas hold for every solution. The means in the coefficients exist (`SmoothSetting.shuffled_field`
  and `SmoothSetting.heat_integrable` in `EpochBias.lean`).
* Part (iii) compares the variances with that of the chain with exact scores, which differs from the variance of the target by `O(h²)`. Lean
  has the variance along every unit vector `u` in place of the variance of a parameter.
* In part (iii) the fraction depends neither on the errors nor on the direction `u`, and `m h` may converge to `τ`.
* For the other normal targets the statement is about any stationary distributions with finite second moments, and the mean of the target is
  zero. For `N(0, I)` Lean also says that every chain has exactly one stationary distribution.

**The assumptions can hold.** A logistic regression with a normal prior satisfies those of parts (i) and (ii) (`logistic_setting`), for
every number of observations that is a multiple of `B`. The example at the end of the file has data for part (iii). The function `ρ` exists
(`autocorrelation_exists`).
-/

open MeasureTheory Measure ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.Paper.Thermostat

/-! ### Shuffled epochs -/

section Shuffled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  -- the distribution of an observation in a batch, and `m = N/B` steps per epoch
  {p : Measure ι} [IsProbabilityMeasure p] {m : ℕ} {L : E → ℝ} {g : ι → E → E} {γ : ℝ}

/-- **Proposition 5 (i)** (`prop:epochs`). With the undamped kick the bias on the epochs is `h² b_f + O(h³)`, for every distribution `q` of the
order of the data. The order may be random, or the same in all epochs. -/
theorem plain_kick (A : SmoothSetting L p g) (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι) (hγ : 0 < γ)
    (steps : Fintype.card ι = m * (2 * Fintype.card J)) (q : Measure (Order m J ι)) [IsProbabilityMeasure q] :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ μ : ℝ → Measure (State E),
      -- for all small `h`, `μ h` is the only stationary distribution of the chain of epochs
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (epoch (undampedStep h γ g)) (q.prod (Measure.pi fun _ : Fin m => stdGaussian E)) (μ h)) ∧
      ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) → ∃ b : ℝ, BiasSecond μ h₁ (posterior L) f b := by
  let dJ : DecidableEq J := Classical.decEq J
  let dι : DecidableEq ι := Classical.decEq ι
  obtain ⟨-, m0, nJ, -⟩ := epoch_counts (J := J) p steps
  have wt : EpoWord.Wt fun σ : Order m J ι => q.real {σ} := ⟨fun _ => measureReal_nonneg, weights_sum (p := q)⟩
  obtain ⟨h₁, h10, one, H⟩ := EpoData.shuffled (K := J ⊕ J) (A.target hγ) A.errors
    (fun d b hb x => by rw [Set.mem_singleton_iff.mp hb, add_zero]) (A.sum_zero uniform) wt m0 id
  have k := fun h z => plain_epoch (m := m) (J := J) q A.continuous_score A.continuous_error A.split h γ z
  have mT := fun h => epoch_measurable (m := m) (T := fun (b : (J → ι) × (J → ι)) z ξ => undampedStep h γ g z (b, ξ))
    (undampedStep_measurable A.continuous h γ) (fun σ e => batchOf σ e) fun _ _ _ _ => rfl
  obtain ⟨μ, hμ⟩ := choose_laws mT k one
  exact ⟨h₁, h10, μ, hμ, fun f hf => let ⟨b, O⟩ := H f (slowGrowth_iff.mp hf); ⟨b, biasSecond_of_order mT k hμ O⟩⟩

/-- **Proposition 5 (i), a random order.** If all orders are equally likely, the state after every number `j ≤ m` of steps of an epoch has the same
coefficient `b_f = -E[∇_v φ · (W₀ - (m² - 1)/(6 (N - 1)) (1/N) ∑ (ζ_i · ∇) ζ_i)]`, where `W₀` is the field of the chain with exact scores
(`fullField`) and `φ` is any solution of the Poisson equation. If the errors do not depend on the position, this is the coefficient of
the chain with exact scores. -/
theorem plain_shuffled (A : SmoothSetting L p g) (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι) (hγ : 0 < γ)
    (steps : Fintype.card ι = m * (2 * Fintype.card J)) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ μ : ℝ → Measure (State E),
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (epoch (undampedStep h γ g)) (epochLaw m J ι E) (μ h)) ∧
      ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) → ∀ φ, Poisson L γ f φ → ∀ j ≤ m,
        BiasSecond (fun h => afterSteps (m := m) (undampedStep (J := J) h γ g) j (μ h)) h₁ (posterior L) f
          (-∫ z, ⟪velocityGradient φ z, fullField L z -
            (((m : ℝ) ^ 2 - 1) / (6 * (Fintype.card ι - 1))) • errorDrift L g z.1⟫ ∂(posterior L).prod (stdGaussian E)) := by
  let dJ : DecidableEq J := Classical.decEq J
  let dι : DecidableEq ι := Classical.decEq ι
  obtain ⟨hD, m0, nJ, nO⟩ := epoch_counts (J := J) p steps
  have N2 : 2 ≤ Fintype.card ι := by have : 0 < Fintype.card J := Fintype.card_pos
                                     rw [steps]; nlinarith
  have per : ∀ (d : ι) (b : E), b ∈ ({0} : Set E) → ∀ x, g d (x + b) - score L (x + b) = g d x - score L x := fun d b hb x => by
    rw [Set.mem_singleton_iff.mp hb, add_zero]
  obtain ⟨h₁, h10, one, H⟩ := EpoShuffle.shuffled_coef (K := J ⊕ J) (A.target hγ) A.errors per (A.sum_zero uniform) m0 N2 hD
  obtain ⟨M, B⟩ := EpoCases.bat_free (Γ := ({0} : Set E)) (n := fun (b : J ⊕ J → ι) x => BatchVar.av (fun d => g d x - score L x) b)
    (fun b => CutSharp.bd_av A.errors b) fun b u hu x => by simp only [per _ u hu]
  obtain ⟨h₂, h20, R⟩ := EpoSame.records_third (v := EpoShuffle.blk (m := m) (K := J ⊕ J) (D := ι)) (A.target hγ) B (EpoData.pe_wt hD) m0
    fun i x => EpoShuffle.block_mean (A.sum_zero uniform) i x
  have k := fun h z => plain_epoch (m := m) (J := J) (uniformOn Set.univ) A.continuous_score A.continuous_error A.split h γ z
  rw [uniform_order] at k
  have mT := fun h => epoch_measurable (m := m) (T := fun (b : (J → ι) × (J → ι)) z ξ => undampedStep h γ g z (b, ξ))
    (undampedStep_measurable A.continuous h γ) (fun σ e => batchOf σ e) fun _ _ _ _ => rfl
  obtain ⟨μ, hμ⟩ := choose_laws mT k fun h a a' => one h a (a'.trans (min_le_left h₁ h₂))
  refine ⟨min h₁ h₂, lt_min h10 h20, μ, hμ, fun f hf φ hφ j hj => ?_⟩
  have t := slowGrowth_iff.mp hf
  obtain ⟨D, -, hD'⟩ := R f t
  have O := (H f t).2 φ (slowGrowth_iff.mp hφ.1) fun z => by rw [← generator_eq]; exact hφ.2 z
  have O := biasSecond_of_order mT k hμ (O.mono (min_le_left h₁ h₂))
  rw [show -∫ z, MinibatchBias.T0 (score L) γ φ z ∂(posterior L).prod (stdGaussian E) + _ = _ from (A.shuffled_field hγ hφ.1 _).2] at O
  refine O.move (D := D) fun h a a' => ?_
  rw [← plain_stage A.continuous_score A.continuous_error A.split h γ j]
  exact hD' h a (a'.trans (min_le_right _ _)) (μ h) (hμ h a a').1 ((hμ h a a').stat (mT h) (k h)) j hj

/-- **Proposition 5 (ii), the order.** With the kick (17) the bias on shuffled data is `h c_f + O(h²)`, after every number `j ≤ m` of steps of an
epoch, with `c_f = (N/(N - 1)) (1/2) E[(Σ v) · ∇_v φ]` for any solution `φ` of the Poisson equation. This is `-N/(N - 1)` times the coefficient of
the undamped kick with independent batches (`plain_independent`). -/
theorem friction_shuffled (A : SmoothSetting L p g) (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι) (hB : 2 ≤ Fintype.card J) (hγ : 0 < γ)
    (steps : Fintype.card ι = m * (2 * Fintype.card J)) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ μ : ℝ → Measure (State E),
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (epoch (step h γ g)) (epochLaw m J ι E) (μ h)) ∧
      ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) → ∀ φ, Poisson L γ f φ → ∀ j ≤ m,
        BiasFirst (fun h => afterSteps (m := m) (step (J := J) h γ g) j (μ h)) h₁ (posterior L) f
          (Fintype.card ι / (Fintype.card ι - 1) * batchHeat J L p g φ) := by
  let dJ : DecidableEq J := Classical.decEq J
  let dι : DecidableEq ι := Classical.decEq ι
  obtain ⟨hD, m0, nJ, nO⟩ := epoch_counts (J := J) p steps
  have nι : Nonempty ι := nonempty_of_isProbabilityMeasure p
  have per : ∀ (d : ι) (b : E), b ∈ ({0} : Set E) → ∀ x, g d (x + b) - score L (x + b) = g d x - score L x := fun d b hb x => by
    rw [Set.mem_singleton_iff.mp hb, add_zero]
  obtain ⟨h₁, h10, one, H⟩ := EpoData.algo2 (J := J) (κ := 3 / 2) (A.target hγ) hB (by norm_num) A.errors per (A.sum_zero uniform)
    (EpoData.pe_wt hD) m0 id
  obtain ⟨M, h₀, R, B⟩ := EpoData.bat_algo (J := J) (Γ := ({0} : Set E)) hB (by norm_num : (0 : ℝ) < 3 / 2) A.errors per (A.sum_zero uniform)
  obtain ⟨h₂, h20, S⟩ := EpoRec.records (A.target hγ) B (EpoData.pe_wt hD) m0 (w := fun σ : Order m J ι => List.ofFn (batchOf σ))
    (fun σ => List.length_ofFn) fun x => sum_eq_zero fun σ _ => by
      rw [show EpoCoeff.nS (EpoData.nA fun i x => g i x - score L x) (List.ofFn (batchOf σ)) x = 0 from
        EpoCases.halves_sum (A.sum_zero uniform) σ x, smul_zero]
  have k := fun h z => friction_epoch (m := m) hB A.continuous_score A.continuous_error A.split h γ z
  have mT := fun h => epoch_measurable (m := m) (T := fun (b : (J → ι) × (J → ι)) z ξ => step h γ g z (b, ξ)) (step_batch A.continuous h γ)
    (fun σ e => batchOf σ e) fun _ _ _ _ => rfl
  obtain ⟨μ, hμ⟩ := choose_laws mT k fun h a a' => one h a (a'.trans (min_le_left h₁ h₂))
  refine ⟨min h₁ h₂, lt_min h10 h20, μ, hμ, fun f hf φ hφ j hj => ?_⟩
  have t := slowGrowth_iff.mp hf
  obtain ⟨D, -, hD'⟩ := S f t
  obtain ⟨⟨v, tv, qv⟩, K⟩ := (H f t).2 φ (slowGrowth_iff.mp hφ.1) fun z => by rw [← generator_eq]; exact hφ.2 z
  obtain ⟨C, C0, hC⟩ := K v tv qv
  have O := biasFirst_of_order mT k hμ ⟨C, C0, fun h a a' => hC h a (a'.trans (min_le_left _ _))⟩
  change BiasFirst _ _ _ _ (EpoBias.cool _ m _ EpoCases.halves _ _ φ) at O
  rw [EpoData.cool_uniform m0 hB hD (A.sum_zero uniform), A.heat_eq uniform hφ.1] at O
  refine O.move (D := D) fun h a a' => ?_
  rw [← friction_stage hB A.continuous_score A.continuous_error A.split h γ j]
  exact hD' h a (a'.trans (min_le_right _ _)) (μ h) (hμ h a a').1 ((hμ h a a').stat (mT h) (k h)) j hj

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

/-- **Proposition 5 (iii), a bound at every step size.** For `h < 2`, epochs of `m ≥ 2` steps with the duration `τ = m h`, batches of the size `B`
and `N = m B` observations, the fraction of the heat that remains is at most `(N/(N - 1)) (τ² - h²) / 12`. -/
theorem shuffled_heat_bound {h : ℝ} (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2) {B : ℕ} (two : 2 ≤ m) (hB : 1 ≤ B) :
    heatFraction γ h m B ≤ (m * B : ℝ) / (m * B - 1) * (((m * h) ^ 2 - h ^ 2) / 12) := EpoHeatBound.share_le hγ h0 h2 two hB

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

/-- **Independent batches without friction**: the bias is `h c_f + O(h²)` with `c_f = -(1/2) E[(Σ v) · ∇_v φ]` for any solution `φ` of the Poisson
equation. -/
theorem plain_independent (A : SmoothSetting L p g) (hB : 2 ≤ Fintype.card J) (hγ : 0 < γ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ μ : ℝ → Measure (State E),
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (undampedStep h γ g) (drawLaw J E p) (μ h)) ∧
      ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) → ∀ φ, Poisson L γ f φ →
        BiasFirst μ h₁ (posterior L) f (-batchHeat J L p g φ) := by
  classical
  have nJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have bd : ∀ b : (J → ι) × (J → ι), CutSharp.BD fun x => CutSharp.nv (BatchVar.av fun i => g i x - score L x) b := fun b =>
    ((CutSharp.bd_av A.errors b.1).add (CutSharp.bd_av A.errors b.2)).smul _
  obtain ⟨h₁, h10, one, H⟩ := EpoOne.independent (ν := batchLaw J p) (A.target hγ) bd
    (fun d b hb x => by rw [Set.mem_singleton_iff.mp hb, add_zero]) fun x => noise_zero hB (A.mean_zero x)
  have k := fun h z => plain_kernel (p := p) (J := J) A.continuous_score A.continuous_error A.split h γ z
  have mT : ∀ h, Measurable fun q : State E × Draws J ι E => undampedStep h γ g q.1 q.2 := fun h =>
    measurable_of_batches (undampedStep_measurable A.continuous h γ)
  obtain ⟨μ, hμ⟩ := choose_laws mT k one
  refine ⟨h₁, h10, μ, hμ, fun f hf φ hφ => ?_⟩
  obtain ⟨b, O⟩ := (H f (slowGrowth_iff.mp hf)).2 φ (slowGrowth_iff.mp hφ.1) fun z => by rw [← generator_eq]; exact hφ.2 z
  have O := biasFirst_of_order mT k hμ O
  have eg : ∀ z, velocityGradient φ z = ExplGrad.gv φ z := velocityGradient_eq hφ.1.1
  simp only [A.batch_cov hB, ← ExplGrad.gv_inner, ← eg] at O
  rwa [show -batchHeat J L p g φ = -(1 / 2) * _ from (neg_mul _ _).symm]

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
