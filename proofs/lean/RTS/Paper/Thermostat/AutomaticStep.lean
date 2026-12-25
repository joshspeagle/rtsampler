import RTS.Paper.Thermostat.StepRule
import RTS.LargeData.WarmUp.SafeStepExample

/-!
# Finite-sample automatic step guarantee (`thm:automatic`, Theorem 7, with Algorithm 2, `alg:step`)

The paper (writing `γ_r` for refresh friction, called `γ` in the Lean definitions below):

> **Theorem 7 (Finite-sample automatic step guarantee).** In the setting of Theorem 6 with nonzero noise, let `h₊` be the largest step size
> satisfying
>
> `E[λ̄] ≤ (4/3) · 0.4`, `E[X₁ - X̂₁] ≼ 0.03 E[X̂₁] + (4/3) · 0.41 tanh (γ_r h/2) I`.
>
> (i) For every step size `h ≤ h₊` with `h² λ_max(H) ≤ 1/2`, the position covariance matrix of Algorithm 1 converges from every start with
> finite second moments to a matrix `S` satisfying
>
> `0.716 H⁻¹ ≼ S ≼ 1.267 H⁻¹`.
>
> (ii) Let `p₊` be the probability that empirical averages over `R` independent batches satisfy the last two inequalities of Algorithm 2 at
> step size `h₊`. Then the step size returned by Algorithm 2 from `R` batches satisfies part (i) with probability at least `1 - p₊ - 4 · 10⁻⁶ √D`.

The mean square of the velocity converges in every direction to a value between `0.716` and `1.767`. The theorem contains this statement too.

The measurement in Algorithm 2: *Estimate the largest curvature by `Λ̂ = |H¹¹u| / |H¹⁰u|` with the Hessian `H` of `L` at the current position
and a random direction `u`. For each of the last `R` batches compute the largest eigenvalues `λ₁`, `λ₂` and `λ̄` of `X₁`, `X₂` and
`(1/2) (X₁ + X₂)` at `h = 1`. Let `h` be the largest number that satisfies, with averages `⟨·⟩` over these batches and `a = 1, 2`,
`h ≤ 0.4 Λ̂^{-1/2}`, `h² ⟨λ̄⟩ ≤ 0.4` and `⟨max {h² λ_a - 3/2, 0}⟩ ≤ 0.41 tanh (γh/2)`.*

**Where to look.** `Measured` are the three measured conditions, and `automaticStep` is the step of Algorithm 2. `Safe` is the condition (20),
`warmUpFailure` is the number `p₊`, and `Accurate` is the conclusion of part (i) for one step size. `automatic_step` is the theorem.
`exists_largest_step` says that the step `h₊` exists, and `two_directions_step` computes it in an example.

**Notation.** The random numbers of the warm-up are a pair `ω`: the `R` batches `ω.1` and the direction `u = ω.2`, which is a standard
normal vector. The length of `u` does not matter for `Λ̂`, so only its direction enters, and this direction is uniform. `D` is
`Module.finrank ℝ E`, and `Hinv` is the matrix `H⁻¹`. For symmetric matrices `A ≤ A'` is the order `A ≼ A'`, and `1` is the matrix `I`. The
matrix `X̂₁` is `cut (halfCov h …)`.

**Differences from the paper.**
* All `R` batches are drawn at one position `x₀`, which is any point. On a normal posterior with errors that do not depend on the
  position, the eigenvalues are the same at every position, so the moves of the chain between the batches do not change them.
* The step size is positive, which the paper takes for granted.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J ι : Type*} [Fintype J]

/-! ### The measurement of Algorithm 2 -/

/-- The average `⟨f⟩` over the `R` batches `b`. -/
noncomputable def average {R : ℕ} (f : (J → ι) × (J → ι) → ℝ) (b : Fin R → (J → ι) × (J → ι)) : ℝ := (∑ r, f (b r)) / R

/-- The estimate `Λ̂ = |H¹¹u| / |H¹⁰u|` of the largest curvature. -/
noncomputable def curvatureEstimate (H : E →L[ℝ] E) (u : E) : ℝ := ‖(H ^ 11) u‖ / ‖(H ^ 10) u‖

/-- The largest eigenvalue `λ_a` of `X_a` at `h = 1`, for the half `β` of a batch. The observation `i` gives the estimate `g i` of the
score. -/
noncomputable def halfEigenvalue (g : ι → E) (β : J → ι) : ℝ := largestEigenvalue (halfCov 1 fun j => g (β j))

/-- **The three measured conditions** for the step `h`, with the curvature estimate `Λhat = Λ̂` and the batches `b`. -/
structure Measured {R : ℕ} (g : ι → E) (γ Λhat : ℝ) (b : Fin R → (J → ι) × (J → ι)) (h : ℝ) : Prop where
  /-- `h ≤ 0.4 Λ̂^{-1/2}` -/
  curvature : h ≤ 0.4 / √Λhat
  /-- `h² ⟨λ̄⟩ ≤ 0.4` -/
  heat : h ^ 2 * average (meanEigenvalue 1 g) b ≤ 0.4
  /-- `⟨max {h² λ_a - 3/2, 0}⟩ ≤ 0.41 tanh (γh/2)`, averaged over the batches and over `a = 1, 2` -/
  tail : average (fun b => (max (h ^ 2 * halfEigenvalue g b.1 - 3 / 2) 0 + max (h ^ 2 * halfEigenvalue g b.2 - 3 / 2) 0) / 2) b ≤
    0.41 * tanh (γ * h / 2)

/-- **The step of Algorithm 2**, the largest one that satisfies the three measured conditions (see `automaticStep_largest`). The matrix
`H` is the Hessian of `L`, and `g i` is the estimate of the score from the observation `i`, both at the position of the measurement. -/
noncomputable def automaticStep {R : ℕ} (H : E →L[ℝ] E) (g : ι → E) (γ : ℝ) (ω : (Fin R → (J → ι) × (J → ι)) × E) : ℝ :=
  sSup {h | 0 < h ∧ Measured g γ (curvatureEstimate H ω.2) ω.1 h}

variable [MeasurableSpace ι]

/-- The distribution of the random numbers of the warm-up: `R` independent batches and an independent standard normal vector `u`. -/
noncomputable def warmUpLaw (J : Type*) [Fintype J] (p : Measure ι) (R : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure ((Fin R → (J → ι) × (J → ι)) × E) :=
  (Measure.pi fun _ : Fin R => batchLaw J p).prod (stdGaussian E)

instance {R : ℕ} {p : Measure ι} [IsProbabilityMeasure p] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : IsProbabilityMeasure (warmUpLaw J p R E) := by
  unfold warmUpLaw; infer_instance

/-! ### The step `h₊` and the probability `p₊` -/

/-- **The condition (20)** on the step `h`. The step `h₊` is the largest one that satisfies it. The matrix `X₁` is `halfCov h …` for the first
half `b.1` of a batch, and `X̂₁` is `cut (halfCov h …)`, which has the eigenvalues above `3/2` replaced by `3/2`. -/
structure Safe (J : Type*) [Fintype J] (p : Measure ι) (ζ : ι → E) (γ h : ℝ) : Prop where
  /-- `E λ̄ ≤ (4/3) · 0.4` -/
  heat : ∫ b, meanEigenvalue h ζ b ∂batchLaw J p ≤ 4 / 3 * 0.4
  /-- `E[X₁ - X̂₁] ≼ 0.03 E X̂₁ + (4/3) · 0.41 tanh (γh/2) I` -/
  tail : ∫ b, (halfCov h (fun j => ζ (b.1 j)) - cut (halfCov h fun j => ζ (b.1 j))) ∂batchLaw J p ≤
    (0.03 : ℝ) • ∫ b, cut (halfCov h fun j => ζ (b.1 j)) ∂batchLaw J p + (4 / 3 * (0.41 * tanh (γ * h / 2))) • (1 : E →L[ℝ] E)

/-- **The number `p₊`** for the step `h = h₊`: the probability that the averages over `R` independent batches satisfy the last two conditions of
Algorithm 2 at the step `h`. These are the conditions `heat` and `tail` in `Measured`. -/
noncomputable def warmUpFailure (J : Type*) [Fintype J] (p : Measure ι) (ζ : ι → E) (γ : ℝ) (R : ℕ) (h : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin R => batchLaw J p).real {b | h ^ 2 * average (meanEigenvalue 1 ζ) b ≤ 0.4 ∧
    average (fun b => (max (h ^ 2 * halfEigenvalue ζ b.1 - 3 / 2) 0 + max (h ^ 2 * halfEigenvalue ζ b.2 - 3 / 2) 0) / 2) b ≤
      0.41 * tanh (γ * h / 2)}

/-! ### The conclusion for one step size -/

variable [MeasurableSpace E] [BorelSpace E]

/-- **The band (21) and the bounds for the velocities** at the step size `h`, from every start with finite second moments. -/
structure Accurate (J : Type*) [Fintype J] (p : Measure ι) [IsProbabilityMeasure p] (H Hinv : E →L[ℝ] E) (m : E) (ζ : ι → E) (γ h : ℝ) :
    Prop where
  /-- The covariance matrices of the positions converge to one matrix `S` with `0.716 H⁻¹ ≼ S ≼ 1.267 H⁻¹`. -/
  positions : ∃ S : E →L[ℝ] E, (0.716 : ℝ) • Hinv ≤ S ∧ S ≤ (1.267 : ℝ) • Hinv ∧
    ∀ start : Measure (State E), IsProbabilityMeasure start → MemLp id 2 start →
      CovConverges (runLaw J p start) (fun k ω => (state h γ (normalScore H m ζ) k ω).1) S
  /-- In every direction `b` with `|b| = 1` the mean square of the velocity converges to a number `T b` between `0.716` and `1.767`. -/
  velocities : ∃ T : E → ℝ, (∀ b, ‖b‖ = 1 → 0.716 ≤ T b ∧ T b ≤ 1.767) ∧
    ∀ start : Measure (State E), IsProbabilityMeasure start → MemLp id 2 start → ∀ b, ‖b‖ = 1 →
      Tendsto (fun k => ∫ ω, ⟪b, (state h γ (normalScore H m ζ) k ω).2⟫ ^ 2 ∂runLaw J p start) atTop (𝓝 (T b))

/-! ### These definitions are those of the archive -/

section Bridge

variable [Fintype ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p] {H Hinv : E →L[ℝ] E} {ζ : ι → E} {γ h : ℝ}
  {m : E}

omit [MeasurableSpace ι] [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass ι] in
theorem halfEigenvalue_eq (hB : 2 ≤ Fintype.card J) (β : J → ι) : halfEigenvalue ζ β = HalvesRule.top ζ β := by
  classical
  rw [halfEigenvalue, halfCov_errors 1 ζ hB]; rfl

omit [MeasurableSpace ι] [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass ι] in
theorem meanEigenvalue_one (hB : 2 ≤ Fintype.card J) (b : (J → ι) × (J → ι)) : meanEigenvalue 1 ζ b = HalvesRule.both ζ b := by
  classical
  rw [meanEigenvalue, halfCov_errors 1 ζ hB, halfCov_errors 1 ζ hB]; rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace ι] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [MeasurableSingletonClass ι] in
theorem curvatureEstimate_eq (u : E) : curvatureEstimate H u = WarmPower.est H 10 u := by
  rw [curvatureEstimate, WarmPower.est, FunLike.coe_pow_eq_iterate, FunLike.coe_pow_eq_iterate]

omit [MeasurableSpace ι] [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass ι] in
theorem measured_iff (hB : 2 ≤ Fintype.card J) {R : ℕ} (ω : (Fin R → (J → ι) × (J → ι)) × E) :
    Measured ζ γ (curvatureEstimate H ω.2) ω.1 h ↔ WarmUp.Passes ζ H γ ω h := by
  have e1 : meanEigenvalue 1 ζ = HalvesRule.both (J := J) ζ := funext (meanEigenvalue_one hB)
  have e2 : halfEigenvalue ζ = HalvesRule.top (J := J) ζ := funext (halfEigenvalue_eq hB)
  rw [curvatureEstimate_eq]
  constructor
  · rintro ⟨a, b, c⟩
    rw [e1] at b; rw [e2] at c
    exact ⟨a, b, c⟩
  · rintro ⟨a, b, c⟩
    refine ⟨a, ?_, ?_⟩
    · rw [e1]; exact b
    · rw [e2]; exact c

omit [MeasurableSpace ι] [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass ι] in
theorem automaticStep_eq (hB : 2 ≤ Fintype.card J) {R : ℕ} (ω : (Fin R → (J → ι) × (J → ι)) × E) :
    automaticStep H ζ γ ω = WarmUp.step ζ H γ ω := by
  rw [automaticStep, WarmUp.step, WarmRule.pick]
  exact congrArg sSup (Set.ext fun h => and_congr_right fun _ => measured_iff hB ω)

omit [MeasurableSpace ι] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [MeasurableSingletonClass ι] in
/-- A vector that is the same for all observations does not change the step. -/
theorem automaticStep_shift (hB : 2 ≤ Fintype.card J) (a : E) {R : ℕ} (ω : (Fin R → (J → ι) × (J → ι)) × E) :
    automaticStep H (fun i => a + ζ i) γ ω = automaticStep H ζ γ ω := by
  have e1 : halfEigenvalue (J := J) (fun i => a + ζ i) = halfEigenvalue ζ := funext fun β => by
    rw [halfEigenvalue, halfEigenvalue, halfCov_shift hB]
  have e2 : meanEigenvalue (J := J) 1 (fun i => a + ζ i) = meanEigenvalue 1 ζ := funext fun b => by
    rw [meanEigenvalue, meanEigenvalue, halfCov_shift hB, halfCov_shift hB]
  refine congrArg sSup (Set.ext fun h => and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨x, y, z⟩; rw [e2] at y; rw [e1] at z; exact ⟨x, y, z⟩
  · rintro ⟨x, y, z⟩; exact ⟨x, by rw [e2]; exact y, by rw [e1]; exact z⟩

omit [Fintype ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure p] in
theorem warmUpLaw_eq (R : ℕ) : warmUpLaw J p R E = WarmUp.draws R (WarmUp.batch J p) E := rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass ι] [IsProbabilityMeasure p] in
theorem warmUpFailure_eq (hB : 2 ≤ Fintype.card J) (R : ℕ) :
    warmUpFailure J p ζ γ R h = SafeStep.failure (WarmUp.batch J p) (HalvesRule.both ζ) (HalvesRule.top ζ) γ R h := by
  have e1 : meanEigenvalue 1 ζ = HalvesRule.both (J := J) ζ := funext (meanEigenvalue_one hB)
  have e2 : halfEigenvalue ζ = HalvesRule.top (J := J) ζ := funext (halfEigenvalue_eq hB)
  rw [warmUpFailure, e1, e2]; rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weighted_symm {κ : Type*} [Fintype κ] {c : κ → ℝ} {M : κ → E →L[ℝ] E} (sM : ∀ k x y, ⟪M k x, y⟫ = ⟪x, M k y⟫) (x y : E) :
    ⟪(∑ k, c k • M k) x, y⟫ = ⟪x, (∑ k, c k • M k) y⟫ := by
  rw [_root_.sum_apply, _root_.sum_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun k _ => ?_
  change ⟪c k • M k x, y⟫ = ⟪x, c k • M k y⟫
  rw [real_inner_smul_left, real_inner_smul_right, sM]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weighted_form {κ : Type*} [Fintype κ] {c : κ → ℝ} {M : κ → E →L[ℝ] E} (x : E) :
    ⟪x, (∑ k, c k • M k) x⟫ = ∑ k, c k * ⟪M k x, x⟫ := by
  rw [_root_.sum_apply, inner_sum]
  refine sum_congr rfl fun k _ => ?_
  change ⟪x, c k • M k x⟫ = _
  rw [real_inner_smul_right, real_inner_comm]

variable [DecidableEq J]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The condition (20) in the archive, where both sides are written as quadratic forms. -/
theorem safe_iff (setting : Setting J p H Hinv ζ γ) : Safe J p ζ γ h ↔
    SafeStep.Safe (BatchVar.pr fun i => p.real {i}) (fun β : J → ι => CutSharp.Rb ζ 1 β) γ h := by
  have T := CutSharp.half_batch (J := J) (h := 1) (fun _ => measureReal_nonneg) weights_sum setting.mean0 setting.batch
  obtain ⟨X, hX⟩ : ∃ X : (J → ι) → E →L[ℝ] E, X = fun β => h ^ 2 • CutSharp.Rb ζ 1 β := ⟨_, rfl⟩
  have e : ∀ β : J → ι, halfCov h (fun j => ζ (β j)) = X β := fun β => by
    rw [halfCov_errors h ζ setting.batch, hX]; exact ContinuousLinearMap.ext (HalvesRule.Rb_scale h β)
  have sX : ∀ β x y, ⟪X β x, y⟫ = ⟪x, X β y⟫ := fun β => by rw [hX]; exact SafeStep.smul_sym (T.sym β) _
  have sC : ∀ β x y, ⟪cut (X β) x, y⟫ = ⟪x, cut (X β) y⟫ := fun β => CutRule.diag_sym _ _
  have sL : ∀ β x y, ⟪(X β - cut (X β)) x, y⟫ = ⟪x, (X β - cut (X β)) y⟫ := fun β x y => by
    change ⟪X β x - cut (X β) x, y⟫ = ⟪x, X β y - cut (X β) y⟫
    rw [inner_sub_left, inner_sub_right, sX, sC]
  -- both means as sums over the halves
  have m1 : ∫ b, (halfCov h (fun j => ζ (b.1 j)) - cut (halfCov h fun j => ζ (b.1 j))) ∂batchLaw J p =
      ∑ β : J → ι, BatchVar.pr (fun i => p.real {i}) β • (X β - cut (X β)) := by
    rw [integral_first p fun β => halfCov h (fun j => ζ (β j)) - cut (halfCov h fun j => ζ (β j))]; simp only [e]
  have m2 : ∫ b, cut (halfCov h fun j => ζ (b.1 j)) ∂batchLaw J p = ∑ β : J → ι, BatchVar.pr (fun i => p.real {i}) β • cut (X β) := by
    rw [integral_first p fun β => cut (halfCov h fun j => ζ (β j))]; simp only [e]
  -- their quadratic forms
  have f1 : ∀ x, ⟪x, (∑ β : J → ι, BatchVar.pr (fun i => p.real {i}) β • (X β - cut (X β))) x⟫ =
      SafeStep.lost (BatchVar.pr fun i => p.real {i}) (fun β : J → ι => CutSharp.Rb ζ 1 β) h x := fun x => by
    rw [weighted_form, SafeStep.lost, hX]
    refine sum_congr rfl fun β _ => ?_
    rw [SafeStep.removed, ← inner_sub_left]; rfl
  have f2 : ∀ x, ⟪x, ((0.03 : ℝ) • (∑ β : J → ι, BatchVar.pr (fun i => p.real {i}) β • cut (X β)) +
      (4 / 3 * (0.41 * tanh (γ * h / 2))) • (1 : E →L[ℝ] E)) x⟫ =
      0.03 * SafeStep.kept (BatchVar.pr fun i => p.real {i}) (fun β : J → ι => CutSharp.Rb ζ 1 β) h x +
        4 / 3 * (0.41 * tanh (γ * h / 2)) * ‖x‖ ^ 2 := fun x => by
    change ⟪x, (0.03 : ℝ) • (∑ β : J → ι, BatchVar.pr (fun i => p.real {i}) β • cut (X β)) x + (4 / 3 * (0.41 * tanh (γ * h / 2))) • x⟫ = _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, weighted_form, SafeStep.kept, hX]
    rfl
  constructor
  · rintro ⟨a, b⟩
    refine ⟨?_, fun x => ?_⟩
    · rw [integral_meanEigenvalue setting.batch setting] at a; exact a
    · have k := form_of_le b x
      rw [m1, m2, f1, f2] at k; exact k
  · rintro ⟨a, b⟩
    refine ⟨by rw [integral_meanEigenvalue setting.batch setting]; exact a, ?_⟩
    rw [m1, m2]
    refine le_of_form (weighted_symm sL) (fun x y => ?_) fun x => by rw [f1, f2]; exact b x
    change ⟪(0.03 : ℝ) • (∑ β : J → ι, BatchVar.pr (fun i => p.real {i}) β • cut (X β)) x + (4 / 3 * (0.41 * tanh (γ * h / 2))) • x, y⟫ =
      ⟪x, (0.03 : ℝ) • (∑ β : J → ι, BatchVar.pr (fun i => p.real {i}) β • cut (X β)) y + (4 / 3 * (0.41 * tanh (γ * h / 2))) • y⟫
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      weighted_symm sC]

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [DecidableEq J] in
/-- The noise in the archive. -/
theorem noise_pos (noise : 0 < ∫ i, ‖ζ i‖ ^ 2 ∂p) : 0 < BatchVar.tr (fun i => p.real {i}) ζ ∧ Nontrivial E := by
  rw [integral_fintype (Integrable.of_finite)] at noise
  refine ⟨noise, ?_⟩
  by_contra k
  rw [not_nontrivial_iff_subsingleton] at k
  refine absurd noise (not_lt.mpr (le_of_eq (sum_eq_zero fun i _ => ?_)))
  rw [Subsingleton.elim (ζ i) 0]; simp

/-- The bounds of the archive give the conclusion for a step size. -/
theorem accurate_of_keeps (setting : Setting J p H Hinv ζ γ) (h0 : 0 < h) (hh : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ ‖x‖ ^ 2)
    (k : WarmBounds.Keeps m H (HalvesRule.run J (fun i => p.real {i}) ζ H m h γ) 0.716 1.267 1.767) : Accurate J p H Hinv m ζ γ h := by
  obtain ⟨⟨I, S, inv, sS, b, conv⟩, T, bT, cT⟩ := k
  obtain rfl := setting.unique inv
  have sc : ∀ (c : ℝ) (x y : E), ⟪(c • I) x, y⟫ = ⟪x, (c • I) y⟫ := fun c x y => by
    change ⟪c • I x, y⟫ = ⟪x, c • I y⟫
    rw [real_inner_smul_left, real_inner_smul_right, setting.symC]
  refine ⟨⟨S, le_of_form (sc _) sS fun u => ?_, le_of_form sS (sc _) fun u => ?_, fun start _ hs => ?_⟩, T, fun b hb => ?_,
    fun start _ hs b hb => ?_⟩
  · change ⟪u, (0.716 : ℝ) • I u⟫ ≤ _; rw [real_inner_smul_right]; exact (b u).1
  · change _ ≤ ⟪u, (1.267 : ℝ) • I u⟫; rw [real_inner_smul_right]; exact (b u).2
  · refine covConverges_of_second_moments setting h0 hh sS start hs fun a => ?_
    obtain ⟨G, ρ, G0, ρ0, ρ1, c⟩ := conv start (fin2 hs)
    refine tendsto_of_geometric ρ0 ρ1 (G := G) (B := ⟪a, I a⟫ + ⟪a, I a⟫) fun k => ?_
    have := c k a a
    simpa only [← pow_two] using this
  · have := bT b; rw [hb] at this; norm_num at this; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · obtain ⟨G, ρ, G0, ρ0, ρ1, c⟩ := cT start (fin2 hs)
    have e : ∀ k, ∫ ω, ⟪b, (state h γ (normalScore H m ζ) k ω).2⟫ ^ 2 ∂runLaw J p start =
        ∫ w, ⟪b, w.2⟫ ^ 2 ∂HalvesRule.run J (fun i => p.real {i}) ζ H m h γ start k := fun k => by
      have q : AEStronglyMeasurable (fun w : E × E => ⟪b, w.2⟫ ^ 2)
          ((runLaw J p start).map (state h γ (normalScore H m ζ) k)) := by fun_prop
      have mS : AEMeasurable (state h γ (normalScore H m ζ) k) (runLaw J p start) :=
        (path_measurable (step_measurable normalScore_measurable h γ) k).aemeasurable
      rw [← normal_law, integral_map mS q]
    simp only [e]
    exact tendsto_of_geometric ρ0 ρ1 (G := G) (B := ‖b‖ ^ 2) fun k => c k b

end Bridge

/-! ### The theorem -/

variable [Fintype ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p] {H Hinv : E →L[ℝ] E} {ζ : ι → E} {γ : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure p] in
/-- **The step of Algorithm 2 is the largest one that satisfies the measured conditions**, for every direction `u ≠ 0`. -/
theorem automaticStep_largest [IsProbabilityMeasure p] (setting : Setting J p H Hinv ζ γ) {R : ℕ} (ω : (Fin R → (J → ι) × (J → ι)) × E)
    (hu : ω.2 ≠ 0) :
    IsGreatest {h | 0 < h ∧ Measured ζ γ (curvatureEstimate H ω.2) ω.1 h} (automaticStep H ζ γ ω) := by
  classical
  have nt : Nontrivial E := ⟨ω.2, 0, hu⟩
  obtain ⟨Λ, e, e1, e2, e3⟩ := WarmPower.exists_top setting.symm
  have w0 : ∀ i, 0 ≤ p.real {i} := fun i => measureReal_nonneg
  obtain ⟨a, b⟩ := WarmRule.pick_spec (s := HalvesRule.both (J := J) ζ) (l := HalvesRule.top ζ) (γ := γ) (ρ := WarmPower.est H 10 ω.2)
    (HalvesRule.both_nonneg w0 weights_sum setting.mean0 setting.batch) (HalvesRule.top_nonneg w0 weights_sum setting.mean0 setting.batch)
    setting.friction (WarmPower.est_spec setting.symm setting.pos' e1 e2 e3 10 hu).1 ω.1
  rw [automaticStep_eq setting.batch]
  exact ⟨⟨a, (measured_iff setting.batch ω).mpr ((b _ a).mpr le_rfl)⟩, fun h hh => (b h hh.1).mp ((measured_iff setting.batch ω).mp hh.2)⟩

/-- **Theorem 7** (`thm:automatic`). -/
theorem automatic_step (setting : Setting J p H Hinv ζ γ) (m x₀ : E) (noise : 0 < ∫ i, ‖ζ i‖ ^ 2 ∂p)
    -- the step `h₊`
    {hp : ℝ} (largest : IsGreatest {h | 0 < h ∧ Safe J p ζ γ h} hp) :
    -- (i)
    (∀ h, 0 < h → h ≤ hp → h ^ 2 * largestEigenvalue H ≤ 1 / 2 → Accurate J p H Hinv m ζ γ h) ∧
    -- (ii)
    ∀ R : ℕ, 1 - warmUpFailure J p ζ γ R hp - 4e-6 * √(Module.finrank ℝ E) ≤
      (warmUpLaw J p R E).real {ω | 0 < automaticStep H (fun i => normalScore H m ζ i x₀) γ ω ∧
        automaticStep H (fun i => normalScore H m ζ i x₀) γ ω ≤ hp ∧
        automaticStep H (fun i => normalScore H m ζ i x₀) γ ω ^ 2 * largestEigenvalue H ≤ 1 / 2} := by
  classical
  have T := WarmUp.halves (J := J) (ξ := ζ) (fun i => measureReal_nonneg) weights_sum setting.mean0 setting.batch
  have T1 := WarmUp.half_one T
  obtain ⟨⟨p0, safe⟩, -⟩ := largest
  refine ⟨fun h h0 le cur => ?_, fun R => ?_⟩
  · have S := ((safe_iff setting).mp safe).shrink T1 setting.friction p0 (θ := h / hp) (by positivity) ((div_le_one p0).mpr le)
    rw [div_mul_cancel₀ _ p0.ne'] at S
    have c := form_le_largest setting.symm (sq_nonneg h) cur
    have keep := S.keeps (m := m) T setting.symm setting.pos' setting.friction h0 c
    rw [← WarmUp.run_chain setting.batch] at keep
    exact accurate_of_keeps setting h0 (fun x => (c x).trans (by linarith [sq_nonneg ‖x‖])) keep
  · have shift : ∀ ω : (Fin R → (J → ι) × (J → ι)) × E, automaticStep H (fun i => normalScore H m ζ i x₀) γ ω = WarmUp.step ζ H γ ω :=
      fun ω => (automaticStep_shift setting.batch _ ω).trans (automaticStep_eq setting.batch ω)
    simp only [shift]
    have top : ∀ a : ℝ, (∀ x, a ^ 2 * ⟪H x, x⟫ ≤ 1 / 2 * ‖x‖ ^ 2) → a ^ 2 * largestEigenvalue H ≤ 1 / 2 := fun a k => by
      rw [largestEigenvalue, Real.mul_iSup_of_nonneg (sq_nonneg a)]
      refine Real.iSup_le (fun i => ?_) (by norm_num)
      have := k (AlgoTwo.eb H i)
      rw [(AlgoTwo.eb H).orthonormal.1 i, one_pow, mul_one] at this
      change a ^ 2 * AlgoTwo.ev H i ≤ _
      rwa [AlgoTwo.ev_form setting.symm]
    have k := SafeStep.rarely_long (Q := WarmUp.batch J p) T1 setting.symm setting.pos' setting.friction (noise_pos noise).2 p0 R
    have k' : (warmUpLaw J p R E).real {ω | ¬ (0 < WarmUp.step ζ H γ ω ∧ WarmUp.step ζ H γ ω ≤ hp ∧
        WarmUp.step ζ H γ ω ^ 2 * largestEigenvalue H ≤ 1 / 2)} ≤ warmUpFailure J p ζ γ R hp + 3.7e-6 * √(Module.finrank ℝ E) := by
      rw [warmUpFailure_eq setting.batch]
      exact le_trans (measureReal_mono fun ω hω => fun ⟨a, _, b, c⟩ => hω ⟨a, b, top _ c⟩) k
    have u := measureReal_union_le (μ := warmUpLaw J p R E) {ω | 0 < WarmUp.step ζ H γ ω ∧ WarmUp.step ζ H γ ω ≤ hp ∧
      WarmUp.step ζ H γ ω ^ 2 * largestEigenvalue H ≤ 1 / 2} {ω | ¬ (0 < WarmUp.step ζ H γ ω ∧ WarmUp.step ζ H γ ω ≤ hp ∧
        WarmUp.step ζ H γ ω ^ 2 * largestEigenvalue H ≤ 1 / 2)}
    rw [show {ω | 0 < WarmUp.step ζ H γ ω ∧ WarmUp.step ζ H γ ω ≤ hp ∧ WarmUp.step ζ H γ ω ^ 2 * largestEigenvalue H ≤ 1 / 2} ∪
      {ω | ¬ (0 < WarmUp.step ζ H γ ω ∧ WarmUp.step ζ H γ ω ≤ hp ∧ WarmUp.step ζ H γ ω ^ 2 * largestEigenvalue H ≤ 1 / 2)} =
        (Set.univ : Set ((Fin R → (J → ι) × (J → ι)) × E)) from Set.ext fun ω => iff_of_true (em _) trivial, probReal_univ] at u
    linarith [Real.sqrt_nonneg (Module.finrank ℝ E : ℝ)]

/-! ### The assumptions can hold -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The step `h₊` exists** for every posterior and every noise of the setting that is not zero. -/
theorem exists_largest_step (setting : Setting J p H Hinv ζ γ) (noise : 0 < ∫ i, ‖ζ i‖ ^ 2 ∂p) :
    ∃ hp, IsGreatest {h | 0 < h ∧ Safe J p ζ γ h} hp := by
  classical
  have w0 : ∀ i, 0 ≤ p.real {i} := fun i => measureReal_nonneg
  have T1 := CutSharp.half_batch (J := J) (h := 1) w0 weights_sum setting.mean0 setting.batch
  obtain ⟨hp, p0, p1, -⟩ := SafeStep.exists_largest T1 setting.friction (HalvesRule.mean_pos w0 weights_sum setting.mean0 setting.batch (noise_pos noise).1)
  exact ⟨hp, ⟨p0, (safe_iff setting).mpr ((p1 hp p0).mpr le_rfl)⟩, fun h hh => (p1 h hh.1).mp ((safe_iff setting).mp hh.2)⟩

/-- **An example with explicit numbers.** In the setting of `two_directions_setting`, where the batches push along the first of two
coordinates by `1` or `-1`, the step `h₊` is `√(32/15)`, and `p₊` is at most `exp (-R / 19)`. -/
theorem two_directions_step :
    IsGreatest {h | 0 < h ∧ Safe (Fin 2) (uniformOn (Set.univ : Set Bool))
      (fun b => (if b then 1 else -1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 0.7 h} √(32 / 15) ∧
    ∀ R : ℕ, warmUpFailure (Fin 2) (uniformOn (Set.univ : Set Bool))
      (fun b => (if b then 1 else -1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 0.7 R √(32 / 15) ≤ exp (-(R / 19)) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have e1 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have w : (fun i => (uniformOn (Set.univ : Set Bool)).real {i}) = SafeStep.fair := funext SafeStep.coin_law
  have s0 : 0 < √(32 / 15 : ℝ) := by positivity
  have k : ∀ h, 0 < h → (Safe (Fin 2) (uniformOn (Set.univ : Set Bool))
      (fun b => (if b then 1 else -1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 0.7 h ↔ h ≤ √(32 / 15)) := fun h h0 => by
    rw [safe_iff two_directions_setting, w]
    exact SafeStep.pm_safe e1 (by norm_num) h0
  refine ⟨⟨⟨s0, (k _ s0).mpr le_rfl⟩, fun h hh => (k h hh.1).mp hh.2⟩, fun R => ?_⟩
  rw [warmUpFailure_eq (by simp)]
  exact SafeStep.pm_failure e1 (by norm_num) R

end RTS.Paper.Thermostat
