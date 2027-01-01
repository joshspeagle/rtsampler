import RTS.Paper.Thermostat.BiasField
import RTS.Accuracy.Blocks.BlockPoisson

/-!
# Theorem 11 (`thm:coefficient`): explicit second-order bias coefficient

Appendix B (`app:bias`) of the paper (writing `γ_r` for refresh friction, called `γ` in the Lean definitions below):

> Suppose `L` is smooth with bounded derivatives of order two and higher, satisfies `x · s(x) ≤ -α |x|² + β` (`α > 0`, `β ∈ ℝ`), and has
> bounded per-observation score errors with bounded derivatives. Write `Σ̂(x) = 1/(2h²) (X₁ + X₂)` for the empirical estimate of
> `Σ(x) = (1/B) Σ₁(x)`. Let `𝒮` be the smooth functions on `ℝ^{2D}` whose derivatives are `O(e^{θ(|x|² + |v|²)})` for all `θ > 0`. The
> generator of (3),
>
> `𝓛 = v · ∇_x + s · ∇_v + γ_r (Δ_v - v · ∇_v)`,
>
> leaves `ρ = π ⊗ N(0, I_D)` invariant.
>
> **Theorem 11 (Explicit second-order bias coefficient).** Fix `γ_r > 0` and an even batch size `B ≥ 4`. Under the bounded-derivative
> assumptions above, for all sufficiently small `h` the chain of Algorithm 1 has a unique stationary distribution `μ_h`. For every
> observable `f ∈ 𝒮` depending on `x` alone,
>
> `E_{μ_h}[f] = E_π[f] + h² b_f + O(h³)`, `b_f = -E[∇_v φ · W]`,
>
> `W(x, v) = (1/4) (H + Σ) s + ∇_x [ΔL/12 + v · H v/24] - (1/(3B²)) E_ζ[((ζ · v)² - |ζ|²) ζ]`,
>
> where `φ ∈ 𝒮` is any solution of `𝓛 φ = f - E_π[f]` and the outer expectation is over `(x, v) ~ ρ`. The matrices `H = ∇²L` and `Σ`, the
> score `s`, and the error `ζ` of a single estimate are taken at `x`. For exact scores the same formula without `Σ` and `ζ` gives the
> coefficient `b_f⁰`.

**Where to look.** The theorem is `bias_coefficient` at the end. The operator `𝓛` (`generator`) and the field `W` (`biasField`, with the
parts `fullField` for exact scores and `batchField` for the batches) are defined in `BiasField.lean`, where `laws_exist` gives the
stationary distributions. `Poisson` is the equation for `φ`. The assumptions are `SmoothSetting` in `SmoothPosterior.lean`, and
`OnlyStationary` and `BiasSecond` are defined in `StationaryLaw.lean`. The corollary `coefficient_logistic` applies the theorem to a
logistic regression with a normal prior, so its assumptions can hold.

The theorem `coefficient_split` belongs to the proof in the paper. With the error `ζ̄` of a batch and the operator `T₁` of equation (53) it
says that `b_f - b_f⁰` is `-∫ T₁φ dρ`, that is

`-E[(1/4) (Σ s) · ∇_v φ + (1/6) (ζ̄ · ∇_v)³ φ - (1/2) (Σ̂ v · ∇_v)(ζ̄ · ∇_v) φ]`,

and `batchTerm` is this expectation.

**Notation.** `B = 2 |J|`, `score L` is `s`, `batchError L g b` is `ζ̄`, `batchCov J p g` is `Σ`, `covEstimate g b` is `Σ̂`, and `b` is a
batch. `velocityDeriv X φ` is `(X · ∇_v) φ` for a vector field `X(x)`. The derivative of `φ` at `z` in the direction `(a, b)` is
`fderiv ℝ φ z (a, b)`, so `fderiv ℝ φ z (0, b)` is `b · ∇_v φ(z)`.

**Differences from the paper.**
* The number `h₁` that says what "small `h`" means does not depend on `f`.
* The theorem also states that the chain with exact scores has exactly one stationary distribution, that `f` is integrable under the
  posterior, that the equation for `φ` has a solution in `𝒮`, and that the means in both coefficients exist.
-/

open MeasureTheory Measure ProbabilityTheory Finset
open Real (exp log)
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.Paper.Thermostat

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative `(X·∇_v) φ` in the velocity along a vector `X(x)` that depends on the position. -/
noncomputable def velocityDeriv (X : E → E) (φ : State E → ℝ) (z : State E) : ℝ := fderiv ℝ φ z (0, X z.1)

variable [FiniteDimensional ℝ E]

/-- `φ ∈ 𝒮` solves the Poisson equation `𝓛 φ = f - E_π f`. -/
def Poisson [MeasurableSpace E] [BorelSpace E] (L : E → ℝ) (γ : ℝ) (f : E → ℝ) (φ : State E → ℝ) : Prop :=
  SlowGrowth φ ∧ ∀ z, generator L γ φ z = f z.1 - ∫ x, f x ∂posterior L

variable {J ι : Type*} [Fintype J] [MeasurableSpace ι]

/-- The error `ζ̄(x)` of the mean of the batch `b`. -/
noncomputable def batchError (L : E → ℝ) (g : ι → E → E) (b : (J → ι) × (J → ι)) (x : E) : E :=
  batchMean (fun j => g (b.1 j) x) (fun j => g (b.2 j) x) - score L x

omit [FiniteDimensional ℝ E] in
/-- The estimate `Σ̂(x) = (X₁ + X₂) / (2h²)` from the batch `b`. It does not depend on `h`, and we compute it with `h = 1`. -/
noncomputable def covEstimate (g : ι → E → E) (b : (J → ι) × (J → ι)) (x : E) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (halfCov 1 (fun j => g (b.1 j) x) + halfCov 1 fun j => g (b.2 j) x)

/-- **The expectation in the formula** for `b_f`, over a state `z = (x, v)` with the distribution `π ⊗ N(0, I_D)` and a batch `b` at
`x`: `E[(1/4) (Σ s) · ∇_v φ + (1/6) (ζ̄ · ∇_v)³ φ - (1/2) (Σ̂ v · ∇_v)(ζ̄ · ∇_v) φ]`. -/
noncomputable def batchTerm [MeasurableSpace E] [BorelSpace E] (J : Type*) [Fintype J] (L : E → ℝ) (p : Measure ι) (g : ι → E → E)
    (φ : State E → ℝ) : ℝ :=
  ∫ z, ∫ b, (1 / 4 * fderiv ℝ φ z (0, batchCov J p g z.1 (score L z.1)) +
      1 / 6 * velocityDeriv (batchError L g b) (velocityDeriv (batchError L g b) (velocityDeriv (batchError L g b) φ)) z -
      1 / 2 * fderiv ℝ (velocityDeriv (batchError L g b) φ) z (0, covEstimate g b z.1 z.2))
    ∂batchLaw J p ∂(posterior L).prod (stdGaussian E)

end Definitions

/-! ### These definitions are those of the archive -/

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p]
  {L : E → ℝ} {g : ι → E → E}

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The error of the batch mean is the mean of the errors. -/
theorem batchError_eq (hB : 2 ≤ Fintype.card J) (b : (J → ι) × (J → ι)) (x : E) :
    batchError L g b x = CutSharp.nv (BatchVar.av fun i => g i x - score L x) b := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this.ne'
  have a : ∀ β : J → ι, BatchVar.av (fun i => g i x - score L x) β = AlgoTwo.avg (fun j => g (β j) x) - score L x := fun β => by
    simp only [BatchVar.av, AlgoTwo.avg, sum_sub_distrib, smul_sub, sum_const, card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ n0]
  have m := batchMean_eq 1 (fun j => g (b.1 j) x) fun j => g (b.2 j) x
  rw [one_smul] at m
  rw [batchError, m, CutSharp.nv, a, a, smul_add, smul_add, smul_sub, smul_sub]
  have : score L x = (1 / 2 : ℝ) • score L x + (1 / 2 : ℝ) • score L x := by rw [← add_smul]; norm_num
  nth_rewrite 1 [this]; abel

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The estimate of the covariance depends only on the errors. -/
theorem covEstimate_eq (hB : 2 ≤ Fintype.card J) (b : (J → ι) × (J → ι)) (x : E) : covEstimate g b x =
    (1 / 2 : ℝ) • (CutSharp.Rb (fun i => g i x - score L x) 1 b.1 + CutSharp.Rb (fun i => g i x - score L x) 1 b.2) := by
  have h : ∀ β : J → ι, halfCov 1 (fun j => g (β j) x) = CutSharp.Rb (fun i => g i x - score L x) 1 β := fun β => by
    classical
    rw [← halfCov_errors 1 (fun i => g i x - score L x) hB β, ← halfCov_shift hB 1 (score L x) (fun i => g i x - score L x) β]
    congr 1; funext j; exact (add_sub_cancel _ _).symm
  rw [covEstimate, h, h]

/-- The mean of the estimate `Σ̂` is `Σ`. -/
theorem covEstimate_mean (hB : 2 ≤ Fintype.card J) (x : E) : ∫ b, covEstimate g b x ∂batchLaw J p = batchCov J p g x := by
  have h1 := (halves_of_batch (J := J) hB p (fun i => g i x) 1).2.2.2
  have h2 : ∫ b : (J → ι) × (J → ι), halfCov 1 (fun j => g (b.2 j) x) ∂batchLaw J p =
      ∫ b : (J → ι) × (J → ι), halfCov 1 (fun j => g (b.1 j) x) ∂batchLaw J p := by
    rw [batchLaw, integral_fun_snd (fun β : J → ι => halfCov 1 fun j => g (β j) x),
      integral_fun_fst (fun β : J → ι => halfCov 1 fun j => g (β j) x)]
  simp only [covEstimate]
  rw [integral_smul, integral_add Integrable.of_finite Integrable.of_finite, h2, h1, ← two_smul ℝ, smul_smul, batchCov, one_pow,
    one_div, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]

omit [FiniteDimensional ℝ E] in
/-- The noise term of the archive in the notation of this file. -/
theorem noiseTerm_eq {β : Type*} [Fintype β] [MeasurableSpace β] (s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (ν : Measure β)
    (φ : State E → ℝ) (z : State E) : BiasFormula.noiseTerm s n S ν φ z = ∑ b, ν.real {b} * (1 / 4 * fderiv ℝ φ z (0, S b z.1 (s z.1)) +
      1 / 6 * velocityDeriv (n b) (velocityDeriv (n b) (velocityDeriv (n b) φ)) z -
      1 / 2 * fderiv ℝ (velocityDeriv (n b) φ) z (0, S b z.1 z.2)) := rfl

omit [Fintype ι] [MeasurableSingletonClass ι] in
/-- A mean over the batches, where the first term may be replaced by any function with the same mean. -/
theorem mean_of_terms {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] (P : Measure β) [IsProbabilityMeasure P]
    {c : ℝ} {c' : β → ℝ} (F G : β → ℝ) (hc : c = ∫ b, c' b ∂P) :
    ∫ b, (1 / 4 * c + F b - G b) ∂P = ∑ b, P.real {b} * (1 / 4 * c' b + F b - G b) := by
  have w : ∑ b, P.real {b} = 1 := weights_sum (p := P)
  rw [integral_fintype Integrable.of_finite] at hc ⊢
  simp only [smul_eq_mul] at hc ⊢
  have e : ∑ b, P.real {b} * (1 / 4 * c) = ∑ b, P.real {b} * (1 / 4 * c' b) := by
    rw [← sum_mul, w, one_mul, hc, mul_sum]; exact sum_congr rfl fun b _ => by ring
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, e]

/-- The first term of the formula is the mean of its estimates. -/
theorem cov_term (hB : 2 ≤ Fintype.card J) (φ : State E → ℝ) (z : State E) : fderiv ℝ φ z (0, batchCov J p g z.1 (score L z.1)) =
    ∫ b : (J → ι) × (J → ι), fderiv ℝ φ z (0, covEstimate g b z.1 (score L z.1)) ∂batchLaw J p := by
  obtain ⟨T, hT⟩ : ∃ T : (E →L[ℝ] E) →L[ℝ] ℝ, ∀ A, T A = fderiv ℝ φ z (0, A (score L z.1)) :=
    ⟨(fderiv ℝ φ z).comp ((ContinuousLinearMap.inr ℝ E E).comp (ContinuousLinearMap.apply ℝ E (score L z.1))), fun A => rfl⟩
  have e := T.integral_comp_comm (μ := batchLaw J p) (φ := fun b : (J → ι) × (J → ι) => covEstimate g b z.1) Integrable.of_finite
  rw [covEstimate_mean hB, hT] at e
  simp only [hT] at e
  exact e.symm

/-- The mean over the batches at one state. -/
theorem noise_point [DecidableEq J] (hB : 2 ≤ Fintype.card J) (φ : State E → ℝ) (z : State E) :
    ∫ b, (1 / 4 * fderiv ℝ φ z (0, batchCov J p g z.1 (score L z.1)) +
        1 / 6 * velocityDeriv (batchError L g b) (velocityDeriv (batchError L g b) (velocityDeriv (batchError L g b) φ)) z -
        1 / 2 * fderiv ℝ (velocityDeriv (batchError L g b) φ) z (0, covEstimate g b z.1 z.2)) ∂batchLaw J p =
      BiasFormula.noiseTerm (score L) (fun b x => CutSharp.nv (BatchVar.av fun i => g i x - score L x) b)
        (fun (b : (J → ι) × (J → ι)) x => (1 / 2 : ℝ) • (CutSharp.Rb (fun i => g i x - score L x) 1 b.1 +
          CutSharp.Rb (fun i => g i x - score L x) 1 b.2)) (batchLaw J p) φ z := by
  have n : ∀ b : (J → ι) × (J → ι), batchError L g b = fun x => CutSharp.nv (BatchVar.av fun i => g i x - score L x) b := fun b =>
    funext fun x => batchError_eq hB b x
  have c : ∀ b : (J → ι) × (J → ι), covEstimate g b z.1 = (1 / 2 : ℝ) • (CutSharp.Rb (fun i => g i z.1 - score L z.1) 1 b.1 +
    CutSharp.Rb (fun i => g i z.1 - score L z.1) 1 b.2) := fun b => covEstimate_eq hB b z.1
  rw [noiseTerm_eq]
  refine (mean_of_terms (batchLaw J p) _ _ (cov_term hB φ z)).trans (sum_congr rfl fun b _ => ?_)
  simp only [n b, c b]

variable [MeasurableSpace E] [BorelSpace E]

/-- The expectation in the formula is the integral of the noise term of the archive. -/
theorem batchTerm_eq [DecidableEq J] (hB : 2 ≤ Fintype.card J) (φ : State E → ℝ) : batchTerm J L p g φ =
    ∫ z, BiasFormula.noiseTerm (score L) (fun b x => CutSharp.nv (BatchVar.av fun i => g i x - score L x) b)
      (fun (b : (J → ι) × (J → ι)) x => (1 / 2 : ℝ) • (CutSharp.Rb (fun i => g i x - score L x) 1 b.1 +
        CutSharp.Rb (fun i => g i x - score L x) 1 b.2)) (batchLaw J p) φ z ∂(posterior L).prod (stdGaussian E) := by
  rw [batchTerm]
  exact congrArg (fun F : State E → ℝ => ∫ z, F z ∂(posterior L).prod (stdGaussian E)) (funext fun z => noise_point hB φ z)

/-- The noise of the batches and its covariance satisfy the conditions of the archive. -/
theorem SmoothSetting.batch [DecidableEq J] (A : SmoothSetting L p g) (hB : 2 ≤ Fintype.card J) :
    ∃ M h₀ R, CutSharp.BatchP ({0} : Set E) (fun b x => CutSharp.nv (BatchVar.av fun i => g i x - score L x) b)
      (fun (b : (J → ι) × (J → ι)) x => (1 / 2 : ℝ) • (CutSharp.Rb (fun i => g i x - score L x) 1 b.1 +
        CutSharp.Rb (fun i => g i x - score L x) 1 b.2)) (batchLaw J p)
      (CutSharp.Kx (3 / 2) fun (a : J → ι) x => CutSharp.Rb (fun i => g i x - score L x) 1 a) M h₀ R :=
  CutSharp.batch_ok (S := fun (a : J → ι) x => CutSharp.Rb (fun i => g i x - score L x) 1 a)
    (v := fun a x => BatchVar.av (fun i => g i x - score L x) a)
    (fun x => CutSharp.half_batch (h := 1) (fun i => measureReal_nonneg) (weights_sum (p := p)) (A.mean_zero x) hB) (by norm_num)
    (fun a => CutSharp.bd_av A.errors a) (fun a => CutSharp.bd_Rb A.errors a)
    (fun a u hu x => by rw [Set.mem_singleton_iff.mp hu, add_zero]) (fun a u hu x => by rw [Set.mem_singleton_iff.mp hu, add_zero])
    (batch_prob p)

/-- The covariance of the error of a batch is `Σ = Σ₁ / B`. -/
theorem SmoothSetting.batch_cov [DecidableEq J] (A : SmoothSetting L p g) (hB : 2 ≤ Fintype.card J) (x w : E) :
    ∑ b, (batchLaw J p).real {b} • ⟪CutSharp.nv (BatchVar.av fun i => g i x - score L x) b, w⟫ •
      CutSharp.nv (BatchVar.av fun i => g i x - score L x) b = batchCov J p g x w := by
  obtain ⟨M, h₀, R, B⟩ := A.batch (J := J) hB
  rw [← B.cov x w, ← covEstimate_mean hB, integral_fintype Integrable.of_finite, _root_.sum_apply]
  exact sum_congr rfl fun b _ => by rw [covEstimate_eq (L := L) hB b x]; rfl

/-- **Integration by parts for the chain with exact scores.** The mean of the third-order term of its step is the mean of
`⟨∇_v φ, W₀⟩` with the field `W₀`. -/
theorem full_mean (A : SmoothSetting L p g) {γ : ℝ} (hγ : 0 < γ) {φ : State E → ℝ} (hφ : SlowGrowth φ) :
    Integrable (fun z => ⟪velocityGradient φ z, fullField L z⟫) ((posterior L).prod (stdGaussian E)) ∧
    ∫ z, MinibatchBias.T0 (score L) γ φ z ∂(posterior L).prod (stdGaussian E) =
      ∫ z, ⟪velocityGradient φ z, fullField L z⟫ ∂(posterior L).prod (stdGaussian E) := by
  obtain ⟨S, hs⟩ := A.force
  obtain ⟨α, ζ, α0, inw⟩ := A.inward
  obtain ⟨c, G⟩ := MinibatchInstances.good_space hγ A.smooth (grad_score L) hs α0 inw
  have t := slowGrowth_iff.mp hφ
  obtain ⟨-, sW, e₁, e₂⟩ := BlkAlgo.coef_in G (NfxBias.batch0 ({0} : Set E)) (A.smooth.add contDiff_const)
    (fun x w => by rw [fderiv_add_const, grad_score]) hs.smooth t
  rw [MinibatchInstances.tilt_const] at e₁ e₂
  have x0 : ExplNoise.X (score L) (fun (_ : Unit) (_ : E) => (0 : E)) (fun _ _ => 0) (dirac ()) = fun _ => 0 := funext fun z =>
    sum_eq_zero fun b _ => by simp [ExplNoise.Xb]
  have P := GrowTheorem.prd_space one_pos A.smooth (grad_score L) hs α0 inw
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun _ => sq_nonneg _
  have iW := P.int _ (ExplGrad.SC_inner V0 (ExplGrad.SC_gv V0 t.1) sW)
  simp only [x0, inner_zero_right, integral_zero, add_zero] at e₁ e₂ iW
  rw [e₁, add_zero] at e₂
  have eg : ∀ z, velocityGradient φ z = ExplGrad.gv φ z := velocityGradient_eq hφ.1
  simp only [eg, fullField_eq A.smooth]
  exact ⟨iW, e₂⟩

/-- **Integration by parts for the batches.** The mean of the noise term is the mean of `⟨∇_v φ, ·⟩` for the field of the batches. -/
theorem batch_mean [DecidableEq J] (A : SmoothSetting L p g) (hB : 2 ≤ Fintype.card J) {φ : State E → ℝ} (hφ : SlowGrowth φ) :
    Integrable (fun z => ⟪velocityGradient φ z, batchField J L p g z⟫) ((posterior L).prod (stdGaussian E)) ∧
    batchTerm J L p g φ = ∫ z, ⟪velocityGradient φ z, batchField J L p g z⟫ ∂(posterior L).prod (stdGaussian E) := by
  obtain ⟨S, hs⟩ := A.force
  obtain ⟨α, ζ, α0, inw⟩ := A.inward
  obtain ⟨M', h₀, R, B⟩ := A.batch (J := J) hB
  obtain ⟨c, G⟩ := MinibatchInstances.good_space one_pos A.smooth (grad_score L) hs α0 inw
  have t := slowGrowth_iff.mp hφ
  obtain ⟨sX, -, e₁, -⟩ := BlkAlgo.coef_in G B (A.smooth.add contDiff_const) (fun x w => by rw [fderiv_add_const, grad_score]) hs.smooth t
  rw [MinibatchInstances.tilt_const] at e₁
  have P := GrowTheorem.prd_space one_pos A.smooth (grad_score L) hs α0 inw
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun _ => sq_nonneg _
  have eg : ∀ z, velocityGradient φ z = ExplGrad.gv φ z := velocityGradient_eq hφ.1
  rw [batchTerm_eq hB]
  simp only [eg, batchField_eq hB A.mean_zero]
  exact ⟨P.int _ (ExplGrad.SC_inner V0 (ExplGrad.SC_gv V0 t.1) sX), e₁⟩

/-- **The coefficient in two parts**, equation (53): that of the chain with exact scores, and the expectation `batchTerm` with three derivatives
of `φ`. -/
theorem coefficient_split (A : SmoothSetting L p g) (hB : 2 ≤ Fintype.card J) {γ : ℝ} (hγ : 0 < γ) {φ : State E → ℝ} (hφ : SlowGrowth φ) :
    Integrable (fun z => ⟪velocityGradient φ z, biasField J L p g z⟫) ((posterior L).prod (stdGaussian E)) ∧
    -∫ z, ⟪velocityGradient φ z, biasField J L p g z⟫ ∂(posterior L).prod (stdGaussian E) =
      -∫ z, ⟪velocityGradient φ z, fullField L z⟫ ∂(posterior L).prod (stdGaussian E) - batchTerm J L p g φ := by
  classical
  obtain ⟨i₀, -⟩ := full_mean A hγ hφ
  obtain ⟨i₁, e⟩ := batch_mean (J := J) A hB hφ
  simp only [biasField, inner_add_right]
  exact ⟨i₀.add i₁, by rw [e, ← neg_add', ← integral_add i₀ i₁]⟩

end Bridge

/-! ### The theorem -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p]

/-- **Theorem 11** (`thm:coefficient`). The estimates `g i` of the score of `L` satisfy the assumptions of the appendix `app:bias`, and `p` is the
distribution of an observation in a batch. -/
theorem bias_coefficient {L : E → ℝ} {g : ι → E → E} (A : SmoothSetting L p g) {γ : ℝ} (hγ : 0 < γ) (hB : 2 ≤ Fintype.card J) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ μ μ₀ : ℝ → Measure (State E),
      -- for all small `h`, `μ h` is the only stationary distribution of Algorithm 1, and `μ₀ h` that of the chain with full scores
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (step h γ g) (drawLaw J E p) (μ h) ∧
        OnlyStationary (fullStep L h γ) (stdGaussian E) (μ₀ h)) ∧
      ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) →
        -- the Poisson equation has a solution
        Integrable f (posterior L) ∧ (∃ φ, Poisson L γ f φ) ∧
        -- for every solution `φ` the means of `∇_v φ · W` and `∇_v φ · W₀` exist,
        ∀ φ, Poisson L γ f φ →
          (Integrable (fun z => ⟪velocityGradient φ z, biasField J L p g z⟫) ((posterior L).prod (stdGaussian E)) ∧
            Integrable (fun z => ⟪velocityGradient φ z, fullField L z⟫) ((posterior L).prod (stdGaussian E))) ∧
          -- and they give the coefficients of both chains
          BiasSecond μ h₁ (posterior L) f
            (-∫ z, ⟪velocityGradient φ z, biasField J L p g z⟫ ∂(posterior L).prod (stdGaussian E)) ∧
          BiasSecond μ₀ h₁ (posterior L) f
            (-∫ z, ⟪velocityGradient φ z, fullField L z⟫ ∂(posterior L).prod (stdGaussian E)) := by
  classical
  obtain ⟨S, hs⟩ := A.force
  obtain ⟨α, ζ, α0, inw⟩ := A.inward
  obtain ⟨h₁, h10, one, H⟩ := NfxBias.algo2 (κ := 3 / 2) (ν := batchLaw J p) (ξ := fun i x => g i x - score L x) hγ A.smooth
    (grad_score L) hs α0 inw (by norm_num) hB (fun i => measureReal_nonneg) (weights_sum (p := p)) A.errors A.mean_zero (batch_prob p)
  obtain ⟨μ, μ₀, hμ, or⟩ := laws_exist (J := J) A hB one
  refine ⟨h₁, h10, μ, μ₀, hμ, fun f hf => ?_⟩
  obtain ⟨⟨φ, t, e⟩, b₀, O, K⟩ := H f (slowGrowth_iff.mp hf)
  refine ⟨A.integrable.2 f hf, ⟨φ, slowGrowth_iff.mpr t, fun z => by rw [generator_eq]; exact e z⟩, fun φ hφ => ?_⟩
  obtain ⟨i₀, e₀⟩ := full_mean A hγ hφ.1
  obtain ⟨q, o, -⟩ := K φ (slowGrowth_iff.mp hφ.1) fun z => by rw [← generator_eq]; exact hφ.2 z
  have q' : b₀ = -∫ z, ⟪velocityGradient φ z, fullField L z⟫ ∂(posterior L).prod (stdGaussian E) := q.trans (congrArg _ e₀)
  obtain ⟨i, split⟩ := coefficient_split (J := J) A hB hγ hφ.1
  rw [split, ← q', batchTerm_eq hB]
  exact ⟨⟨i, i₀⟩, (or f _).1 o, (or f b₀).2 O⟩

/-- **An example.** The theorem holds for a logistic regression with the prior `N(0, I / lam)` and observations
that are drawn uniformly. -/
theorem coefficient_logistic [Nonempty ι] (a : ι → E) (y : ι → ℝ) {lam γ : ℝ} (l0 : 0 < lam) (hγ : 0 < γ) (hB : 2 ≤ Fintype.card J)
    (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι) (f : E → ℝ) (hf : SlowGrowth fun z : State E => f z.1) :
    ∃ (h₁ : ℝ) (μ : ℝ → Measure (State E)) (b : ℝ), 0 < h₁ ∧
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (step h γ (dataScore (logisticPosterior a y lam))) (drawLaw J E p) (μ h)) ∧
      BiasSecond μ h₁ (posterior (total (logisticPosterior a y lam))) f b := by
  obtain ⟨h₁, h10, μ, μ₀, o, H⟩ := bias_coefficient (J := J) (logistic_setting a y lam uniform l0) hγ hB
  obtain ⟨-, ⟨φ, hφ⟩, K⟩ := H f hf
  exact ⟨h₁, μ, _, h10, fun h a b => (o h a b).1, (K φ hφ).2.1⟩

end RTS.Paper.Thermostat
