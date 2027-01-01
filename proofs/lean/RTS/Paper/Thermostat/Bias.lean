import RTS.Paper.Thermostat.Table
import RTS.Paper.Thermostat.BiasField
import RTS.Models.ModelAlgorithm.ModelsTwoSidedAverages

/-!
# Theorem 4 (`thm:bias`): second-order weak error

The paper (writing `γ_r` for refresh friction and `n` for run length, called `γ` and `K` in the Lean definitions below):

> **Theorem 4 (Second-order weak error).** Let `π` be the posterior of any model in the upper section of Table 2, and fix `γ_r > 0` and an
> even batch size `B ≥ 4`. Let `f : ℝ^D → ℝ` be smooth, and let `f` and all its partial derivatives be `O(e^{θ |x|²})` for every `θ > 0`,
> which includes at most exponential growth.
>
> (i) Augment Algorithm 1 with a reset that replaces any state satisfying `|x|² + |v|² > A (log (1/h))^{3/2}` by a fixed state,
> for any `A > 0`. For all sufficiently small `h`, the chain has a unique stationary distribution `μ_h`, and
>
> `E_{μ_h}[f] = E_π[f] + h² b_f + O(h³)`
>
> with the explicit coefficient `b_f = -E[∇_v φ · W]` of Theorem 11, where `φ` solves the Poisson equation `𝓛 φ = f - E_π[f]`. Under `μ_h`,
> the reset triggers with probability smaller than every power of `h`.
>
> (ii) For the unmodified Algorithm 1 without the reset, let `f̄_n` be the average of `f` over the first `n` steps from a fixed start,
> with `T = n h ≥ 1`. For every `q > 0`, there exists `C > 0` such that for all sufficiently small `h`, all `n ≥ 1/h`, and all
> `δ > 0`,
>
> `P(|f̄_n - E_π[f]| ≥ δ) ≤ C n h^q + (C / δ²) (T^{-1/2} + h²)²`.

**Where to look.** `SecondOrder` is the conclusion of the theorem. It uses `OnlyStationary` and `BiasSecond` from `StationaryLaw.lean`. The
theorem has one part for each row of the table. The field `W` is `biasField` in `BiasField.lean`, and `SolvesPoisson` is the equation for
`φ`:

| Row of Table 2 | Lean |
|---|---|
| Generalized linear models | `bias_linear` |
| Networks of any depth and width, also with weights shared within a layer | `bias_network` |
| Hierarchical models, non-centered | `bias_nonCentered` |
| Hierarchical linear models, centered | `bias_centered` |
| Unknown noise levels, linear mean | `bias_noise_linear` |
| Unknown noise levels, non-centered mean | `bias_noise_nonCentered` |
| Unknown noise levels, network mean | `bias_noise_network` |

The models are defined in `Table.lean`, and the algorithm in `Algorithm.lean`. `regression_example` and `network_example` apply the
theorem to a softmax regression and to a network with the activation function tanh.

**Notation.** `B = 2 |J|`. The observations are numbered by `ι`, and a batch draws them with equal probabilities. The loss of observation
`i` is `L_i = ℓ_i + R / N` with its negative log likelihood `ℓ_i` and the negative log prior `R` (`withPrior`), and its estimate of the
score is `-N ∇L_i` (`dataScore`).

**Differences from the paper.**
* The words "for all small `h`" are `∃ h₁ > 0, ∀ h ∈ (0, h₁]`. In part (i) the number `h₁` does not depend on `f`, and `b_f` does not depend
  on `A` and on the fixed state. In part (ii) `h₁` depends neither on `f` nor on `q` nor on the start. All of this is more than the paper
  says.
* The functions `f` belong to the class `𝒮` of Theorem 11, which contains the functions with exponential growth (`ExponentialGrowth.slow`).
  The derivatives of `φ` are `O(e^{θ (L(x) + |v|²)})` for every `θ > 0`, and `φ` exists. The formula for `b_f` holds for every such `φ`.
* Lean gives the value `0` to the integral of a function that is not integrable. The statement therefore says that `f` is integrable under
  `π` and under `μ_h`, and that `∇_v φ · W` is integrable under `ρ`.
* The average in part (ii) is over the positions after the steps `1, …, K`.
* The rule acts on the state before a step. Under `μ_h`, the distribution of the state after a step, the probability of a state on
  which it acts is at most `C h^q` for every `q`.
-/

open MeasureTheory Measure ProbabilityTheory Finset
open Real (exp log)
open scoped RealInnerProductSpace ContDiff

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

/-! ### The rule and the conclusion -/

/-- The threshold `A (log (1/h))^{3/2}` of the rule. -/
noncomputable def threshold (A h : ℝ) : ℝ := A * log (1 / h) ^ (3 / 2 : ℝ)

/-- **One step with the rule of part (i).** If the state `z = (x, v)` satisfies `|x|² + |v|² > A (log (1/h))^{3/2}`, the step starts at the
fixed state `z₀` instead. -/
noncomputable def stepWithRule {J : Type*} [Fintype J] (A : ℝ) (z₀ : State E) (h γ : ℝ) (g : ι → E → E) (z : State E) (u : Draws J ι E) :
    State E := step h γ g (if ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ threshold A h then z else z₀) u

/-- **`φ` solves the Poisson equation** `𝓛 φ = f - E_π f` of the target with `L = L(x)`. The function `φ` is smooth, and `φ` and all its
derivatives are `O(e^{θ (L(x) + |v|²)})` for every `θ > 0`. -/
structure SolvesPoisson [MeasurableSpace E] [BorelSpace E] (L : E → ℝ) (γ : ℝ) (f : E → ℝ) (φ : State E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  growth : ∀ (k : ℕ) (θ : ℝ), 0 < θ → ∃ A : ℝ, ∀ z, ‖iteratedFDeriv ℝ k φ z‖ ≤ A * exp (θ * (L z.1 + ‖z.2‖ ^ 2))
  equation : ∀ z, generator L γ φ z = f z.1 - ∫ x, f x ∂posterior L

/-- **The conclusion of Theorem 4** for the algorithm with the losses `L_i = loss i`, the refresh friction `γ` and batches of the size
`B = 2 |J|`. The number `b f` is the coefficient `b_f`. The functions `f` belong to the class `𝒮` of the appendix `app:bias`: `f` and all its
derivatives are `O(e^{θ |x|²})` for every `θ > 0`. -/
structure SecondOrder (J : Type*) [Fintype J] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] (p : Measure ι)
    [IsProbabilityMeasure p] (loss : ι → E → ℝ) (γ : ℝ) (b : (E → ℝ) → ℝ) : Prop where
  /-- The means `E_π f` exist. -/
  integrable : ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) → Integrable f (posterior (total loss))
  /-- The Poisson equation has a solution `φ`. For every solution the mean of `∇_v φ · W` exists, with the field `W` of `BiasField.lean`, and
  `b_f = -E[∇_v φ · W]`. -/
  coefficient : ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) → (∃ φ, SolvesPoisson (total loss) γ f φ) ∧
    ∀ φ, SolvesPoisson (total loss) γ f φ →
      Integrable (fun z => ⟪velocityGradient φ z, biasField J (total loss) p (dataScore loss) z⟫)
        ((posterior (total loss)).prod (stdGaussian E)) ∧
      b f = -∫ z, ⟪velocityGradient φ z, biasField J (total loss) p (dataScore loss) z⟫ ∂(posterior (total loss)).prod (stdGaussian E)
  /-- (i) With the rule, for every constant `A` and every fixed state `z₀`, and for all small `h`: -/
  with_rule : ∀ A : ℝ, 0 < A → ∀ z₀ : State E, ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ μ : ℝ → Measure (State E),
    -- `μ h` is the only stationary distribution,
    (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (stepWithRule A z₀ h γ (dataScore loss)) (drawLaw J E p) (μ h)) ∧
    -- the bias of `f` is `h² b_f + O(h³)`,
    (∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) → BiasSecond μ h₁ (posterior (total loss)) f (b f)) ∧
    -- and the rule acts with a probability smaller than every power of `h`.
    ∀ q : ℕ, ∃ C : ℝ, ∀ h, 0 < h → h ≤ h₁ → (μ h).real {z | threshold A h < ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2} ≤ C * h ^ q
  /-- (ii) Without the rule, from every start `z₀` and with the random numbers `u` of the steps -/
  without_rule : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ (z₀ : State E) (f : E → ℝ), SlowGrowth (fun z : State E => f z.1) →
    ∀ q : ℕ, ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ h₁ →
    ∀ K : ℕ, 1 ≤ K * h → ∀ δ : ℝ, 0 < δ →
      (infinitePi fun _ : ℕ => drawLaw J E p).real
        {u | δ ≤ |(∑ k ∈ range K, f (path (step h γ (dataScore loss)) z₀ u (k + 1)).1) / K - ∫ x, f x ∂posterior (total loss)|} ≤
          C * K * h ^ q + C / δ ^ 2 * (1 / √(K * h) + h ^ 2) ^ 2

/-! ### The theorem for every posterior that the archive covers -/

section Bridge

open MdlDefs (Nm)
open MdlRunMain (coeff)
open MdlRunBatch (ms)
open MdlNetRun (pot)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι] {J : Type*} [Fintype J]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- If the loss grows at least quadratically, the functions of the class `𝒮` that depend on the position are test functions of the archive. -/
theorem SlowGrowth.test {L : E → ℝ} (one : ∀ x, 1 ≤ L x) {ρ C : ℝ} (ρ0 : 0 < ρ) (low : ∀ x, ρ * ‖x‖ ^ 2 ≤ L x + C) {f : E → ℝ}
    (hf : SlowGrowth fun z : State E => f z.1) : StepExpansion.Test (Nm L) {0} fun z : E × E => f z.1 := by
  have cf : ContDiff ℝ ∞ f := hf.1.comp (contDiff_id.prodMk (contDiff_const (c := (0 : E))))
  refine ⟨MdlRunBatch.sc_fst one cf fun k θ θ0 => ?_, fun u hu z => by rw [Set.mem_singleton_iff.mp hu]; exact congrArg f (add_zero z.1)⟩
  obtain ⟨A, hA⟩ := hf.2 k (θ * ρ) (mul_pos θ0 ρ0)
  refine ⟨|A| * exp (θ * C), fun x => ?_⟩
  have e : iteratedFDeriv ℝ k f x =
      (iteratedFDeriv ℝ k (fun z : State E => f z.1) (x, 0)).compContinuousLinearMap fun _ => ContinuousLinearMap.inl ℝ E E :=
    (ContinuousLinearMap.inl ℝ E E).iteratedFDeriv_comp_right hf.1 x (i := k) (by exact_mod_cast le_top)
  have a : ‖iteratedFDeriv ℝ k f x‖ ≤ ‖iteratedFDeriv ℝ k (fun z : State E => f z.1) (x, 0)‖ := by
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [prod_const]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E E))
  have b := hA (x, 0)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at b
  calc _ ≤ |A| * exp (θ * ρ * ‖x‖ ^ 2) := (a.trans b).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le)
    _ ≤ |A| * (exp (θ * C) * exp (θ * L x)) := by
      rw [← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg A)
      nlinarith [mul_le_mul_of_nonneg_left (low x) θ0.le]
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The growth condition of `SolvesPoisson` is that of the archive. -/
theorem growth_iff {L : E → ℝ} {c : ℝ} (one : ∀ x, 1 ≤ c + L x) {φ : State E → ℝ} :
    (ContDiff ℝ ∞ φ ∧ ∀ (k : ℕ) (θ : ℝ), 0 < θ → ∃ A : ℝ, ∀ z, ‖iteratedFDeriv ℝ k φ z‖ ≤ A * exp (θ * (L z.1 + ‖z.2‖ ^ 2))) ↔
      StepExpansion.Test (Nm fun x => c + L x) {0} φ := by
  have e : ∀ (θ : ℝ) (z : State E), exp (θ * Nm (fun x => c + L x) z) = exp (θ * c) * exp (θ * (L z.1 + ‖z.2‖ ^ 2)) := fun θ z => by
    rw [← Real.exp_add, Nm]; congr 1; ring
  constructor
  · rintro ⟨s, g⟩
    refine ⟨⟨s, fun k => ?_⟩, fun u hu z => by rw [Set.mem_singleton_iff.mp hu, Prod.mk_zero_zero, add_zero]⟩
    refine StepExpansion.Slow.sum (range (k + 1)) (MdlCutLaw.Nm_nonneg one) fun i _ θ θ0 => ?_
    obtain ⟨A, hA⟩ := g i θ θ0
    refine ⟨|A| * exp (-(θ * c)), by positivity, fun z => ?_⟩
    rw [abs_norm, e, mul_assoc, ← mul_assoc (exp (-(θ * c))), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    exact (hA z).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le)
  · rintro ⟨⟨s, g⟩, -⟩
    refine ⟨s, fun k θ θ0 => ?_⟩
    obtain ⟨A, -, hA⟩ := g k θ θ0
    exact ⟨A * exp (θ * c), fun z => (DerivNorm.le_dn le_rfl φ z).trans (((le_abs_self _).trans (hA z)).trans_eq (by rw [e]; ring))⟩

/-- The elementary estimate for part (ii). -/
theorem error_bound {I b C h T : ℝ} (C0 : 0 ≤ C) (h0 : 0 < h) (h1 : h ≤ 1) (hT : 1 ≤ T) :
    √(I / T) + h ^ 2 * |b| + C * (1 / T + h / √T + h ^ 3) ≤ (√I + |b| + 2 * C) * (1 / √T + h ^ 2) := by
  have T0 : 0 < T := by linarith
  have r1 : 1 ≤ √T := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT
  have r0 : 0 < √T := by linarith
  have a1 : √(I / T) = √I * (1 / √T) := by rw [Real.sqrt_div' _ T0.le, mul_one_div]
  have a2 : 1 / T ≤ 1 / √T := one_div_le_one_div_of_le r0 (by nlinarith [Real.sq_sqrt T0.le])
  have a3 : h / √T ≤ 1 / √T := by gcongr
  have a4 : h ^ 3 ≤ h ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have p1 : 0 < 1 / √T := by positivity
  have e1 := mul_nonneg C0 (by linarith : 0 ≤ 2 * (1 / √T) + h ^ 2 - (1 / T + h / √T + h ^ 3))
  have e2 : 0 ≤ √I * h ^ 2 := by positivity
  have e3 : 0 ≤ |b| * (1 / √T) := by positivity
  have e4 : 0 ≤ C * h ^ 2 := by positivity
  rw [a1]; nlinarith

/-- **Theorem 4 for every posterior that the archive covers.** -/
theorem bias_covered {ℓ : ι → E → ℝ} {R : E → ℝ} (cov : Covered ℓ R) {p : Measure ι} [IsProbabilityMeasure p]
    (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι) (hB : 2 ≤ Fintype.card J) {γ : ℝ} (hγ : 0 < γ) :
    ∃ b, SecondOrder J p (withPrior ℓ R) γ b := by
  classical
  obtain ⟨F, c, P⟩ := cov
  have p1 : ∑ i, p.real {i} = 1 := by simp
  have ne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; simp at p1
  have p0 : ∀ i, 0 < p.real {i} := fun i => by rw [uniform]; have := Fintype.card_pos (α := ι); positivity
  obtain ⟨ρ, C₀, ρ0, low⟩ := P.low
  -- the potential, the target and the scores of the archive
  obtain ⟨L, hL⟩ : ∃ L, L = pot c ℓ R := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = MdlRunGrow.score R ℓ fun i => p.real {i} := ⟨_, rfl⟩
  have eL : posterior (total (withPrior ℓ R)) = volume.tilted fun x => -L x := by
    rw [← posterior_const_add c, hL]; unfold posterior; congr 1; funext x
    change -(c + total (withPrior ℓ R) x) = -pot c ℓ R x
    rw [total_withPrior, pot]; ring
  have eg : dataScore (withPrior ℓ R) = g := by
    rw [hg]; funext i x
    rw [dataScore_withPrior (fun i => (P.loss i).1.differentiable (by simp)) (P.prior.1.differentiable (by simp)), MdlRunGrow.score, uniform, one_div,
      inv_inv]
  have M : MdlDefs.Model L F := by rw [hL]; exact P.model
  have U : MdlRunBatch.Split L F (fun i => p.real {i}) g := by
    rw [hL, hg]; exact MdlRunGrow.split P.model (fun x => rfl) P.slow p0 p1
  have test : ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) → StepExpansion.Test (Nm L) {0} fun z : E × E => f z.1 := fun f hf =>
    hf.test M.one ρ0 (by rw [hL]; exact low)
  have W : ∀ K, 0 < K → ∀ z₀, MdlRunTwo.WorksTwo.{0} L (fun x => ‖x‖ ^ 2) (fun i => p.real {i}) g (batchLaw J p) γ (3 / 2)
      (MdlRunRadius.radius K) z₀ := fun K K0 z₀ => by
    rw [hL, hg]; exact MdlRunTwo.posterior P p0 p1 hB (batch_prob p) hγ (by norm_num) K0 z₀
  -- one solution of the Poisson equation for every function
  have sol : ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) → ∃ φ, StepExpansion.Test (Nm L) {0} φ ∧
      ∀ z, ChainGenerator.gen (ms (fun i => p.real {i}) g) γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -L x := by
    obtain ⟨h₁, k, -, -, -, -, H, -⟩ := W 1 one_pos 0
    exact fun f hf => let ⟨φ, t, q, _⟩ := (H f (test f hf)).1; ⟨φ, t, q⟩
  choose! φ tφ qφ using sol
  refine ⟨fun f => coeff L (fun i => p.real {i}) g (batchLaw J p) γ (φ f), fun f hf => ?_, fun f hf => ?_, fun K K0 z₀ => ?_, ?_⟩
  · rw [eL]; exact test_integrable M (test f hf)
  · -- the coefficient is a mean of `⟨∇_v φ, W⟩`
    have cL : ContDiff ℝ ∞ (total (withPrior ℓ R)) := by
      have : total (withPrior ℓ R) = fun x => L x - c := funext fun x => by rw [hL, pot, total_withPrior]; ring
      rw [this]; exact M.smooth.sub contDiff_const
    have eL' : L = fun x => c + total (withPrior ℓ R) x := funext fun x => by rw [hL, pot, total_withPrior]; ring
    have es : ms (fun i => p.real {i}) g = score (total (withPrior ℓ R)) := funext fun x => ext_inner_right ℝ fun u => by
      have a := U.mean x u
      have b := grad_score (total (withPrior ℓ R)) x u
      rw [eL', fderiv_const_add] at a
      exact neg_injective (a.symm.trans b)
    have gr : ∀ z ψ, generator (total (withPrior ℓ R)) γ ψ z = ChainGenerator.gen (ms (fun i => p.real {i}) g) γ ψ z := fun z ψ => by
      rw [generator_eq, es]
    have one : ∀ x, 1 ≤ c + total (withPrior ℓ R) x := fun x => by have := M.one x; rwa [eL'] at this
    have iff := fun ψ : State E → ℝ => growth_iff (φ := ψ) one
    rw [← eL'] at iff
    refine ⟨⟨φ f, ((iff _).mpr (tφ f hf)).1, ((iff _).mpr (tφ f hf)).2, fun z => by rw [gr, eL]; exact qφ f hf z⟩, fun ψ hψ => ?_⟩
    have tψ := (iff ψ).mp ⟨hψ.smooth, hψ.growth⟩
    obtain ⟨h₁, k, h0, hk, ⟨B₁, _, one⟩, rare, bia, -⟩ := W 1 one_pos 0
    have z0 : ∀ x, ∑ i, p.real {i} • (g i x - score (total (withPrior ℓ R)) x) = 0 := fun x => by rw [← es]; exact U.zero x
    have same : coeff L (fun i => p.real {i}) g (batchLaw J p) γ (φ f) = coeff L (fun i => p.real {i}) g (batchLaw J p) γ ψ :=
      NfxBias.Order2.unique h0 (fun h a b => let ⟨μ, pμ, s, _⟩ := one h a b; ⟨μ, pμ, s⟩) ((bia f (test f hf)).2 (φ f) (tφ f hf) (qφ f hf)).1
        ((bia f (test f hf)).2 ψ tψ fun z => by rw [← gr, ← eL]; exact hψ.equation z).1
    have field := MdlRunField.coeff_field U hB (batch_prob p) γ tψ
    have ew : ∀ z, velocityGradient ψ z = ExplGrad.gv ψ z := velocityGradient_eq hψ.smooth
    have ee : MdlRunBatch.er (fun i => p.real {i}) g = fun i x => g i x - score (total (withPrior ℓ R)) x :=
      funext fun i => funext fun x => by rw [MdlRunBatch.er, es]
    beta_reduce
    rw [same, eL, eg]
    simp only [ew, biasField, fullField_eq cL, batchField_eq hB z0]
    simp only [es, ee] at field
    exact field
  · obtain ⟨h₁, k, h0, hk, ⟨B₁, _, one⟩, rare, bia, -⟩ := W K K0 z₀
    have ec : ∀ h, stepWithRule (J := J) K z₀ h γ (dataScore (withPrior ℓ R)) =
        MdlRunSame.checked (fun x => ‖x‖ ^ 2) (MdlRunRadius.radius K) z₀ h γ (3 / 2) g := fun h => by
      funext z u; rw [eg]; exact step_eq _ _ _ _ _
    have mT : ∀ h, Measurable fun q : State E × Draws J ι E => stepWithRule K z₀ h γ (dataScore (withPrior ℓ R)) q.1 q.2 := fun h => by
      simp only [ec]; exact MdlRunSame.checked_meas U (by fun_prop) hB _ z₀ h γ (3 / 2)
    have hk' : ∀ h z, k h z = (drawLaw J E p).map (stepWithRule K z₀ h γ (dataScore (withPrior ℓ R)) z) := fun h z => by rw [hk, ec]; rfl
    have st : ∀ h μ, Stationary (stepWithRule (J := J) K z₀ h γ (dataScore (withPrior ℓ R))) (drawLaw J E p) μ ↔ StepBias.Stat {0} (k h) μ :=
      fun h μ => stationary_iff (mT h) (hk' h)
    choose! μ μp μs μu _ using one
    refine ⟨h₁, h0, μ, fun h a b => ⟨μp h a b, fun ν pν => ⟨fun s => μu h a b ν pν ((st h ν).mp s), fun e => (st h ν).mpr ?_⟩⟩,
      fun f hf => ?_, fun q => ?_⟩
    · rw [e]; exact μs h a b
    · obtain ⟨⟨D, _, HD⟩, -⟩ := (bia f (test f hf)).2 (φ f) (tφ f hf) (qφ f hf)
      refine ⟨D, fun h a b => ?_⟩
      rw [eL]
      exact HD h a b (μ h) (μp h a b) (μs h a b)
    · obtain ⟨D, _, HD⟩ := rare q
      exact ⟨D, fun h a b => HD h a b (μ h) (μp h a b) (μs h a b)⟩
  · obtain ⟨h₁, h0, H⟩ := MdlRunCor.tail (J := J) (κ := 3 / 2) U hB (batch_prob p) hγ (by norm_num)
    refine ⟨min h₁ 1, lt_min h0 one_pos, fun z₀ f hf q => ?_⟩
    obtain ⟨D, D0, HD⟩ := H f (φ f) (test f hf) (tφ f hf) (qφ f hf) q 1 one_pos
    obtain ⟨e, he⟩ : ∃ e, e = exp (1 * Nm L z₀) := ⟨_, rfl⟩
    have e0 : 0 < e := by rw [he]; exact Real.exp_pos _
    obtain ⟨I, hI⟩ : ∃ I, I = 2 * γ * ∫ z, ‖ExplGrad.gv (φ f) z‖ ^ 2 ∂(volume.tilted fun x => -L x).prod (stdGaussian E) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = coeff L (fun i => p.real {i}) g (batchLaw J p) γ (φ f) := ⟨_, rfl⟩
    refine ⟨D * e + (√I + |b| + 2 * (D * e)) ^ 2, fun h a b' n hn δ δ0 => ?_⟩
    have n0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with z | z
      · rw [z, Nat.cast_zero, zero_mul] at hn; linarith
      · exact z
    have key := HD h a (b'.trans (min_le_left _ _)) z₀ n n0 δ δ0
    have es : ∀ u : ℕ → Draws J ι E, MdlRunCor.avg h γ (3 / 2) g f z₀ n u =
        (∑ k ∈ range n, f (path (step h γ (dataScore (withPrior ℓ R))) z₀ u (k + 1)).1) / n := fun u => by
      have em : step (J := J) h γ (dataScore (withPrior ℓ R)) = GrowRuns.move h γ (3 / 2) g := by
        funext z u; rw [eg]; exact step_eq _ _ _ _ _
      simp only [MdlRunCor.avg, path_eq, em]
    simp only [es, ← he] at key
    rw [eL]
    refine key.trans ?_
    have eb : MdlRunCor.err L (fun i => p.real {i}) g (batchLaw J p) γ (φ f) (D * e) h n ≤
        (√I + |b| + 2 * (D * e)) * (1 / √(n * h) + h ^ 2) := by
      rw [MdlRunCor.err, ← hI, ← hb]
      exact error_bound (by positivity) a (b'.trans (min_le_right _ _)) hn
    have e1 : 0 ≤ MdlRunCor.err L (fun i => p.real {i}) g (batchLaw J p) γ (φ f) (D * e) h n := by
      unfold MdlRunCor.err; positivity
    have e2 : (MdlRunCor.err L (fun i => p.real {i}) g (batchLaw J p) γ (φ f) (D * e) h n / δ) ^ 2 ≤
        (√I + |b| + 2 * (D * e)) ^ 2 / δ ^ 2 * (1 / √(n * h) + h ^ 2) ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, ← mul_pow]
      gcongr
    have e3 : 0 ≤ (√I + |b| + 2 * (D * e)) ^ 2 * n * h ^ q := by positivity
    have e4 : 0 ≤ D * e / δ ^ 2 * (1 / √(n * h) + h ^ 2) ^ 2 := by positivity
    calc _ ≤ D * n * h ^ q * e + (√I + |b| + 2 * (D * e)) ^ 2 / δ ^ 2 * (1 / √(n * h) + h ^ 2) ^ 2 := by gcongr
      _ ≤ _ := by rw [add_div, add_mul]; nlinarith

end Bridge

/-! ### Theorem 4 for the rows of the table -/

section Theorem

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {J : Type*} [Fintype J] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {P A Q G K : Type*} [Fintype P] [Fintype A] [Fintype Q] [Fintype G] [Fintype K]
  -- a batch draws the observations with equal probabilities, `B = 2 |J| ≥ 4` and `γ > 0`
  {p : Measure ι} [IsProbabilityMeasure p] (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι) (hB : 2 ≤ Fintype.card J) {γ : ℝ} (hγ : 0 < γ)

include uniform hB hγ

/-- **Theorem 4 for generalized linear models.** Observation `i` has the covariates `X i` and the loss `ψ i` of the class in the appendix
`app:bias`, which grows at most exponentially. The coefficients have the priors `N(m_j, v_j)`. -/
theorem bias_linear (X : ι → P → H) {ψ : ι → H → ℝ} (hψ : ∀ i, LossClass (ψ i)) (growth : ∀ i, Exponential (ψ i)) (m : P → ℝ)
    {v : P → ℝ} (v0 : ∀ j, 0 < v j) :
    ∃ b, SecondOrder J p (withPrior (fun i (β : EuclideanSpace ℝ P) => ψ i (linear (X i) β)) fun β => normalPrior m v β) γ b :=
  bias_covered (covered_linear X hψ growth m v0) uniform hB hγ

/-- **Theorem 4 for networks** of any depth and width, also with weights shared within a layer, with the activation function `σ`, the
inputs `a i` and losses `ψ i` of the class in the appendix `app:bias` that grow at most polynomially. -/
theorem bias_network {U : ℕ → Type*} [∀ k, Fintype (U k)] {l : ℕ} (N : Network P U l) {σ : ℝ → ℝ} (hσ : Activation σ) (a : ι → U 0 → ℝ)
    {ψ : ι → (U (l + 1) → ℝ) → ℝ} (hψ : ∀ i, LossClass (ψ i)) (growth : ∀ i, Polynomial (ψ i)) (m : P → ℝ) {v : P → ℝ}
    (v0 : ∀ j, 0 < v j) :
    ∃ b, SecondOrder J p (withPrior (fun i (θ : EuclideanSpace ℝ P) => ψ i (N.output σ θ (a i))) fun θ => normalPrior m v θ) γ b :=
  bias_covered (covered_network N hσ a hψ growth m v0) uniform hB hγ

/-- **Theorem 4 for hierarchical models in non-centered form**, with the same losses as for networks. -/
theorem bias_nonCentered (X : ι → A → H) (Z : ι → Q → H) (group : Q → G) {ψ : ι → H → ℝ} (hψ : ∀ i, LossClass (ψ i))
    (growth : ∀ i, Polynomial (ψ i)) (m : A → ℝ) {v : A → ℝ} (v0 : ∀ a, 0 < v a) (t : G → ℝ) {w : G → ℝ} (w0 : ∀ g, 0 < w g) :
    ∃ b, SecondOrder J p (withPrior (fun i (x : Hierarchy A Q G) => ψ i (nonCentered (X i) (Z i) group x))
      (nonCenteredPrior m v t w)) γ b :=
  bias_covered (covered_nonCentered X Z group hψ growth m v0 t w0) uniform hB hγ

/-- **Theorem 4 for hierarchical linear models in centered form.** The observations `y_i ~ N(∑_a X_ia μ_a + ∑_r Z_ir ϑ_r, u_i)` have known
variances `u_i > 0`, and they inform every effect: if `∑_r Z_ir b_r = 0` for all `i`, then `b = 0`. -/
theorem bias_centered (X : ι → A → ℝ) (Z : ι → Q → ℝ) (inform : ∀ b : Q → ℝ, (∀ i, ∑ r, Z i r * b r = 0) → b = 0) (y : ι → ℝ)
    {u : ι → ℝ} (u0 : ∀ i, 0 < u i) (D : Q → A → ℝ) (group : Q → G) (m : A → ℝ) {v : A → ℝ} (v0 : ∀ a, 0 < v a) (t : G → ℝ)
    {w : G → ℝ} (w0 : ∀ g, 0 < w g) :
    ∃ b, SecondOrder J p (withPrior (fun i (x : Hierarchy A Q G) =>
      (∑ a, X i a * coefficient x a + ∑ r, Z i r * effect x r - y i) ^ 2 / (2 * u i)) (centeredPrior D group m v t w)) γ b :=
  bias_covered (covered_centered X Z inform y u0 D group m v0 t w0) uniform hB hγ

/-- **Theorem 4 for unknown noise levels with a linear mean.** The observation `y_i` has the variance `u_i + e^{2 ν_{g(i)}}` with a known
`u_i ≥ 0`, and the logarithms `ν_g` of the noise levels have the priors `N(s_g, q_g)`. -/
theorem bias_noise_linear (X : ι → P → ℝ) (m : P → ℝ) {v : P → ℝ} (v0 : ∀ j, 0 < v j) (level : ι → K) (y : ι → ℝ) {u : ι → ℝ}
    (u0 : ∀ i, 0 ≤ u i) (s : K → ℝ) {q : K → ℝ} (q0 : ∀ g, 0 < q g) :
    ∃ b, SecondOrder J p (withPrior (fun i (z : WithNoise (EuclideanSpace ℝ P) K) =>
      noiseLoss (u i) (y i) (linear (X i) z.fst) (z.snd (level i))) fun z => normalPrior m v z.fst + normalPrior s q z.snd) γ b :=
  bias_covered (covered_linear_noise X m v0 level y u0 s q0) uniform hB hγ

/-- **Theorem 4 for unknown noise levels with a non-centered mean.** -/
theorem bias_noise_nonCentered (X : ι → A → ℝ) (Z : ι → Q → ℝ) (group : Q → G) (m : A → ℝ) {v : A → ℝ} (v0 : ∀ a, 0 < v a)
    (t : G → ℝ) {w : G → ℝ} (w0 : ∀ g, 0 < w g) (level : ι → K) (y : ι → ℝ) {u : ι → ℝ} (u0 : ∀ i, 0 ≤ u i) (s : K → ℝ) {q : K → ℝ}
    (q0 : ∀ g, 0 < q g) :
    ∃ b, SecondOrder J p (withPrior (fun i (z : WithNoise (Hierarchy A Q G) K) =>
      noiseLoss (u i) (y i) (nonCentered (X i) (Z i) group z.fst) (z.snd (level i)))
        fun z => nonCenteredPrior m v t w z.fst + normalPrior s q z.snd) γ b :=
  bias_covered (covered_nonCentered_noise X Z group m v0 t w0 level y u0 s q0) uniform hB hγ

/-- **Theorem 4 for unknown noise levels with a network mean.** Observation `i` belongs to the output `o i` of the network. -/
theorem bias_noise_network {U : ℕ → Type*} [∀ k, Fintype (U k)] {l : ℕ} (N : Network P U l) {σ : ℝ → ℝ} (hσ : Activation σ)
    (a : ι → U 0 → ℝ) (o : ι → U (l + 1)) (m : P → ℝ) {v : P → ℝ} (v0 : ∀ p, 0 < v p) (level : ι → K) (y : ι → ℝ) {u : ι → ℝ}
    (u0 : ∀ i, 0 ≤ u i) (s : K → ℝ) {q : K → ℝ} (q0 : ∀ g, 0 < q g) :
    ∃ b, SecondOrder J p (withPrior (fun i (z : WithNoise (EuclideanSpace ℝ P) K) =>
      noiseLoss (u i) (y i) (N.output σ z.fst (a i) (o i)) (z.snd (level i)))
        fun z => normalPrior m v z.fst + normalPrior s q z.snd) γ b :=
  bias_covered (covered_network_noise N hσ a o m v0 level y u0 s q0) uniform hB hγ

/-! ### Two examples -/

/-- **Softmax regression** with the classes in the finite set `Out`. The parameter `(c, j)` is the coefficient of the covariate `x_ij` for the
class `c`, the priors are standard normal, and `y i` is the class of observation `i`. -/
theorem regression_example {Out C : Type*} [Fintype Out] [Fintype C] [DecidableEq Out] (x : ι → C → ℝ) (y : ι → Out) :
    ∃ b, SecondOrder J p (withPrior (fun i (β : EuclideanSpace ℝ (Out × C)) =>
      (fun t : Out → ℝ => log (∑ c, exp (t c)) - t (y i)) (linear (fun a : Out × C => Pi.single a.1 (x i a.2)) β))
        fun β => normalPrior (fun _ => 0) (fun _ => 1) β) γ b :=
  bias_linear uniform hB hγ _ (fun i => ((likelihoods (Out := Out)).2.2.2.1 (y i)).1)
    (fun i => ((likelihoods (Out := Out)).2.2.2.1 (y i)).2.exponential) _ fun _ => one_pos

/-- **A fully connected network** with the activation function tanh, any number of hidden layers and any widths `U k`, for classification with
a softmax likelihood and standard normal priors. -/
theorem network_example (U : ℕ → Type*) [∀ k, Fintype (U k)] (l : ℕ) (x : ι → U 0 → ℝ) (y : ι → U (l + 1)) :
    ∃ b, SecondOrder J p (withPrior (fun i (θ : EuclideanSpace ℝ (Σ k : Fin (l + 1), U (k + 1) × Option (U k))) =>
      (fun t : U (l + 1) → ℝ => log (∑ c, exp (t c)) - t (y i)) ((fullyConnected U l).output Real.tanh θ (x i)))
        fun θ => normalPrior (fun _ => 0) (fun _ => 1) θ) γ b :=
  bias_network uniform hB hγ _ activations.1 x (fun i => ((likelihoods (Out := U (l + 1))).2.2.2.1 (y i)).1)
    (fun i => ((likelihoods (Out := U (l + 1))).2.2.2.1 (y i)).2) _ fun _ => one_pos

end Theorem

end RTS.Paper.Thermostat
