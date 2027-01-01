import RTS.Paper.Thermostat.StepRule
import RTS.Paper.Thermostat.SafeForms
import RTS.LargeData.WarmUp.SafeStepExample

/-!
# Finite-sample automatic step guarantee (`thm:automatic`, Theorem 7, with Algorithm 2, `alg:step`)

The paper (writing `γ_r` for refresh friction, called `γ` in the Lean definitions below):

> **Theorem 7 (Finite-sample automatic step guarantee).** In the setting of Theorem 6 with nonzero noise, let `h₊` be the largest step size
> satisfying
>
> `E[λ̄] ≤ (4/3) · 0.4`, `E[X₁ - X̂₁] ≼ 0.03 E[X̂₁] + (4/3) · 0.41 tanh (γ_r h/2) I`.
>
> (i) For every `h ≤ h₊` with `h² λ_max(H) ≤ 1/2`, Algorithm 1 has exactly one stationary distribution. Its mean is `(x_⋆, 0)`, its covariance
> matrices satisfy
>
> `0.716 H⁻¹ ≼ S ≼ 1.267 H⁻¹`, `0.716 I ≼ S_v ≼ 1.767 I`,
>
> and the means and covariance matrices converge to these stationary values from every start with finite second moments.
>
> (ii) Let `p₊` be the probability that empirical averages over `R` independent batches satisfy the last two inequalities of Algorithm 2 at
> step size `h₊`. Then the step size returned by Algorithm 2 from `R` batches satisfies part (i) with probability at least `1 - p₊ - 4 · 10⁻⁶ √D`.

The measurement in Algorithm 2: *Estimate the largest curvature by `Λ̂ = |H¹¹u| / |H¹⁰u|` with the Hessian `H` of `L` at the current
position and a random direction `u`. For each of the last `R` batches compute the largest eigenvalues `λ₁`, `λ₂` and `λ̄` of `X₁`, `X₂` and
`(1/2) (X₁ + X₂)` at `h = 1`. Let `h` be the largest number that satisfies, with averages `⟨·⟩` over these batches and `a = 1, 2`, `h ≤ 0.4
Λ̂^{-1/2}`, `h² ⟨λ̄⟩ ≤ 0.4` and `⟨max {h² λ_a - 3/2, 0}⟩ ≤ 0.41 tanh (γh/2)`.*

**Where to look.** `Measured` are the three measured conditions, and `automaticStep` is the step of Algorithm 2. `Safe` is the condition
(27), `eq:safe`, `warmUpFailure` is the number `p₊`, and `Calibrated` in the file `Calibration.lean` is the conclusion of part (i) for one
step size.
`automatic_step` is the theorem. `exists_largest_step` says that the step `h₊` exists, and `two_directions_step` computes it in an example.

**Notation.** The random numbers of the warm-up are a pair `ω`: the `R` batches `ω.1` and the direction `u = ω.2`, which is a standard
normal vector. The length of `u` does not matter for `Λ̂`, so only its direction enters, and this direction is uniform. `D` is
`Module.finrank ℝ E`, and `Hinv` is the matrix `H⁻¹`. For symmetric matrices `A ≤ A'` is the order `A ≼ A'`, and `1` is the matrix `I`. The
matrix `X̂₁` is `cut (halfCov h …)`.

**Differences from the paper.**
* All `R` batches are drawn at one position `x₀`, which is any point. On a normal posterior with errors that do not depend on the position,
  the eigenvalues are the same at every position, so the moves of the chain between the batches do not change them.
* Part (ii) says that the opposite event has at most the probability `p₊ + 4 · 10⁻⁶ √D`.
* The step size is positive, which the paper takes for granted. `Measurable ζ` says that the error is a random vector.
* In part (i) the means and the covariance matrices converge geometrically, as the Online Supplement says for `S` (`thm:s-automatic`).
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

/-- **The condition (27)**, `eq:safe`, on the step `h`. The step `h₊` is the largest one that satisfies it. The matrix `X₁` is
`halfCov h …` for the first half `b.1` of a batch, and `X̂₁` is `cut (halfCov h …)`, which has the eigenvalues above `3/2` replaced by `3/2`. -/
structure Safe (J : Type*) [Fintype J] (p : Measure ι) (ζ : ι → E) (γ h : ℝ) : Prop where
  /-- `E λ̄ ≤ (4/3) · 0.4` -/
  heat : ∫ b, meanEigenvalue h ζ b ∂batchLaw J p ≤ 4 / 3 * 0.4
  /-- `E[X₁ - X̂₁] ≼ 0.03 E X̂₁ + (4/3) · 0.41 tanh (γh/2) I` -/
  tail : ∫ b, (halfCov h (fun j => ζ (b.1 j)) - cut (halfCov h fun j => ζ (b.1 j))) ∂batchLaw J p ≤
    (0.03 : ℝ) • ∫ b, cut (halfCov h fun j => ζ (b.1 j)) ∂batchLaw J p + (4 / 3 * (0.41 * tanh (γ * h / 2))) • (1 : E →L[ℝ] E)

/-- **The number `p₊`** for the step `h = h₊`: the probability that the averages over `R` independent batches satisfy the last two
conditions of Algorithm 2 at the step `h`. These are the conditions `heat` and `tail` in `Measured`. -/
noncomputable def warmUpFailure (J : Type*) [Fintype J] (p : Measure ι) (ζ : ι → E) (γ : ℝ) (R : ℕ) (h : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin R => batchLaw J p).real {b | h ^ 2 * average (meanEigenvalue 1 ζ) b ≤ 0.4 ∧
    average (fun b => (max (h ^ 2 * halfEigenvalue ζ b.1 - 3 / 2) 0 + max (h ^ 2 * halfEigenvalue ζ b.2 - 3 / 2) 0) / 2) b ≤
      0.41 * tanh (γ * h / 2)}

/-! ### The measured conditions in the archive -/

variable {H Hinv : E →L[ℝ] E} {ζ : ι → E} {γ h : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace ι] in
theorem curvatureEstimate_eq (u : E) : curvatureEstimate H u = WarmPower.est H 10 u := by
  rw [curvatureEstimate, WarmPower.est, FunLike.coe_pow_eq_iterate, FunLike.coe_pow_eq_iterate]

omit [MeasurableSpace ι] in
theorem measured_iff {R : ℕ} (ω : (Fin R → (J → ι) × (J → ι)) × E) : Measured ζ γ (curvatureEstimate H ω.2) ω.1 h ↔
    WarmRule.Meas (meanEigenvalue 1 ζ) (halfEigenvalue ζ) γ (WarmPower.est H 10 ω.2) ω.1 h := by
  rw [curvatureEstimate_eq]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

omit [MeasurableSpace ι] in
theorem automaticStep_pick {R : ℕ} (ω : (Fin R → (J → ι) × (J → ι)) × E) :
    automaticStep H ζ γ ω = WarmRule.pick (meanEigenvalue 1 ζ) (halfEigenvalue ζ) γ (WarmPower.est H 10 ω.2) ω.1 :=
  congrArg sSup (Set.ext fun _ => and_congr_right fun _ => measured_iff ω)

omit [MeasurableSpace ι] in
/-- A vector that is the same for all observations does not change the step. -/
theorem automaticStep_shift (hB : 2 ≤ Fintype.card J) (a : E) {R : ℕ} (ω : (Fin R → (J → ι) × (J → ι)) × E) :
    automaticStep H (fun i => a + ζ i) γ ω = automaticStep H ζ γ ω := by
  have e1 : halfEigenvalue (J := J) (fun i => a + ζ i) = halfEigenvalue ζ := funext fun β => by
    rw [halfEigenvalue, halfEigenvalue, halfCov_shift hB]
  have e2 : meanEigenvalue (J := J) 1 (fun i => a + ζ i) = meanEigenvalue 1 ζ := funext fun b => by
    rw [meanEigenvalue, meanEigenvalue, halfCov_shift hB, halfCov_shift hB]
  rw [automaticStep_pick, automaticStep_pick, e1, e2]

omit [MeasurableSpace ι] in
theorem halfEigenvalue_nonneg (ζ : ι → E) (β : J → ι) : 0 ≤ halfEigenvalue ζ β :=
  CutSharp.lmax_nonneg (halfCov_sym 1 _) (halfCov_nonneg 1 _)

variable [MeasurableSpace E] [BorelSpace E] {p : Measure ι} [IsProbabilityMeasure p]

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure p] in
/-- **The step of Algorithm 2 is the largest one that satisfies the measured conditions**, for every direction `u ≠ 0`. -/
theorem automaticStep_largest (setting : Setting J p H Hinv ζ γ) {R : ℕ} (ω : (Fin R → (J → ι) × (J → ι)) × E) (hu : ω.2 ≠ 0) :
    IsGreatest {h | 0 < h ∧ Measured ζ γ (curvatureEstimate H ω.2) ω.1 h} (automaticStep H ζ γ ω) := by
  have nt : Nontrivial E := ⟨ω.2, 0, hu⟩
  obtain ⟨Λ, e, e1, e2, e3⟩ := WarmPower.exists_top setting.symm
  obtain ⟨a, b⟩ := WarmRule.pick_spec (meanEigenvalue_nonneg (J := J) 1 ζ) (halfEigenvalue_nonneg ζ) setting.friction
    (WarmPower.est_spec setting.symm setting.pos' e1 e2 e3 10 hu).1 ω.1
  rw [automaticStep_pick]
  exact ⟨⟨a, (measured_iff ω).mpr ((b _ a).mpr le_rfl)⟩, fun h hh => (b h hh.1).mp ((measured_iff ω).mp hh.2)⟩

/-- **The condition (27) in terms of quadratic forms.** -/
theorem safe_forms (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) : Safe J p ζ γ h ↔ SafeForms J p ζ γ h := by
  have i1 := halfCov_integrable (J := J) hζ h
  have i2 := cut_integrable (J := J) (p := p) mζ h
  have hs := halfCov_sym (E := E) (J := J) h
  have e1 : ∫ b, (halfCov h (fun j => ζ (b.1 j)) - cut (halfCov h fun j => ζ (b.1 j))) ∂batchLaw J p =
      ∫ β : J → ι, (halfCov h (fun j => ζ (β j)) - cut (halfCov h fun j => ζ (β j))) ∂(Measure.pi fun _ : J => p) := by
    rw [batchLaw, integral_fun_fst (fun β : J → ι => halfCov h (fun j => ζ (β j)) - cut (halfCov h fun j => ζ (β j))), probReal_univ,
        one_smul]
  have e2 : ∫ b, cut (halfCov h fun j => ζ (b.1 j)) ∂batchLaw J p = ∫ β : J → ι,
      cut (halfCov h fun j => ζ (β j)) ∂(Measure.pi fun _ : J => p) := by
    rw [batchLaw, integral_fun_fst (fun β : J → ι => cut (halfCov h fun j => ζ (β j))), probReal_univ, one_smul]
  have sym : ∀ {G : (J → ι) → E →L[ℝ] E}, Integrable G (Measure.pi fun _ : J => p) → ∀ x y, ⟪(∫ β, G β ∂(Measure.pi fun _ : J => p)) x, y⟫ =
      ∫ β, ⟪G β x, y⟫ ∂(Measure.pi fun _ : J => p) := fun {G} hG x y => by
    rw [ContinuousLinearMap.integral_apply hG, real_inner_comm, ← integral_inner (hG.apply_continuousLinearMap x)]
    simp only [real_inner_comm]
  have sc : ∀ β : J → ι, ∀ x y, ⟪cut (halfCov h fun j => ζ (β j)) x, y⟫ = ⟪x, cut (halfCov h fun j => ζ (β j)) y⟫ :=
      fun β => CutRule.diag_sym _ _
  have symI : ∀ {G : (J → ι) → E →L[ℝ] E}, Integrable G (Measure.pi fun _ : J => p) → (∀ β x y, ⟪G β x, y⟫ = ⟪x, G β y⟫) →
      ∀ x y, ⟪(∫ β, G β ∂(Measure.pi fun _ : J => p)) x, y⟫ = ⟪x, (∫ β, G β ∂(Measure.pi fun _ : J => p)) y⟫ := fun {G} hG sG x y => by
    rw [sym hG, real_inner_comm, sym hG]
    exact integral_congr_ae (.of_forall fun β => (sG β x y).trans (real_inner_comm _ _))
  have s1 := symI i1 fun β => hs _
  have s2 := symI i2 sc
  have f1 : ∀ x, ⟪(∫ β : J → ι, halfCov h (fun j => ζ (β j)) ∂(Measure.pi fun _ : J => p)) x, x⟫ = h ^ 2 * heatForm J p ζ x := fun x => by
    rw [sym i1, heatForm_scale]
  have f2 : ∀ x, ⟪(∫ β : J → ι, cut (halfCov h fun j => ζ (β j)) ∂(Measure.pi fun _ : J => p)) x, x⟫ = cutForm J p ζ h x :=
      fun x => sym i2 x x
  have g1 : ∀ (A B : E →L[ℝ] E) (x y : E), ⟪(A - B) x, y⟫ = ⟪A x, y⟫ - ⟪B x, y⟫ := fun A B x y => inner_sub_left _ _ _
  have g2 : ∀ (a b : ℝ) (A : E →L[ℝ] E) (x y : E), ⟪(a • A + b • (1 : E →L[ℝ] E)) x, y⟫ = a * ⟪A x, y⟫ + b * ⟪x, y⟫ := fun a b A x y => by
    change ⟪a • A x + b • x, y⟫ = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have g3 : ∀ (A B : E →L[ℝ] E) (x y : E), ⟪x, (A - B) y⟫ = ⟪x, A y⟫ - ⟪x, B y⟫ := fun A B x y => inner_sub_right _ _ _
  have g4 : ∀ (a b : ℝ) (A : E →L[ℝ] E) (x y : E), ⟪x, (a • A + b • (1 : E →L[ℝ] E)) y⟫ = a * ⟪x, A y⟫ + b * ⟪x, y⟫ := fun a b A x y => by
    change ⟪x, a • A y + b • y⟫ = _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨by rwa [meanEigenvalue_mean] at a, fun x => ?_⟩
    rw [e1, e2, integral_sub i1 i2] at b
    have k := form_of_le b x
    rw [g3, g4, ← s1, ← s2, f1, f2, real_inner_self_eq_norm_sq] at k
    linarith
  · rintro ⟨a, b⟩
    refine ⟨by rwa [meanEigenvalue_mean], ?_⟩
    rw [e1, e2, integral_sub i1 i2]
    refine le_of_form (fun x y => ?_) (fun x y => ?_) fun x => ?_
    · rw [g1, g3, s1, s2]
    · rw [g2, g4, s2]
    · rw [g3, g4, ← s1, ← s2, f1, f2, real_inner_self_eq_norm_sq]
      linarith [b x]

/-! ### The theorem -/

/-- **Theorem 7** (`thm:automatic`). Let `hp` be the largest step that satisfies the condition (27).
(i) Every step `h ≤ hp` with `h² λ_max(H) ≤ 1/2` has the conclusion of the step rule with the factors `0.716`, `1.267` and `1.767`.
(ii) The step of Algorithm 2 from `R` batches is positive, at most `hp`, and satisfies `h² λ_max(H) ≤ 1/2`, except on an event with a
probability of at most `p₊ + 4 · 10⁻⁶ √D`. -/
theorem automatic_step (setting : Setting J p H Hinv ζ γ) (mζ : Measurable ζ) (finite : MemLp ζ 2 p) (m x₀ : E)
    (noise : 0 < ∫ i, ‖ζ i‖ ^ 2 ∂p)
    -- the step `h₊`
    {hp : ℝ} (largest : IsGreatest {h | 0 < h ∧ Safe J p ζ γ h} hp) :
    -- (i)
    (∀ h, 0 < h → h ≤ hp → h ^ 2 * largestEigenvalue H ≤ 1 / 2 → ∃ μ, Calibrated J p H Hinv m ζ γ h 0.716 1.267 1.767 μ) ∧
    -- (ii)
    ∀ R : ℕ, (warmUpLaw J p R E).real {ω | ¬ (0 < automaticStep H (fun i => normalScore H m ζ i x₀) γ ω ∧
        automaticStep H (fun i => normalScore H m ζ i x₀) γ ω ≤ hp ∧
        automaticStep H (fun i => normalScore H m ζ i x₀) γ ω ^ 2 * largestEigenvalue H ≤ 1 / 2)} ≤
      warmUpFailure J p ζ γ R hp + 4e-6 * √(Module.finrank ℝ E) := by
  obtain ⟨⟨p0, safe⟩, -⟩ := largest
  refine ⟨fun h h0 le cur => (((safe_forms mζ finite).mp safe).smaller mζ setting.friction h0 le).calibrated setting mζ finite m h0 cur,
      fun R => ?_⟩
  have nt : Nontrivial E := by
    by_contra k
    rw [not_nontrivial_iff_subsingleton] at k
    exact absurd noise (not_lt.mpr (le_of_eq (by simp [Subsingleton.elim _ (0 : E)])))
  have shift : ∀ ω : (Fin R → (J → ι) × (J → ι)) × E, automaticStep H (fun i => normalScore H m ζ i x₀) γ ω =
      WarmRule.pick (meanEigenvalue 1 ζ) (halfEigenvalue ζ) γ (WarmPower.est H 10 ω.2) ω.1 := fun ω =>
    (automaticStep_shift setting.batch _ ω).trans (automaticStep_pick ω)
  simp only [shift]
  have k := SafeStep.rarely_long (Q := batchLaw J p) (meanEigenvalue_nonneg (J := J) 1 ζ)
      (halfEigenvalue_nonneg ζ) setting.symm setting.pos'
    setting.friction nt p0 R
  refine (measureReal_mono fun ω hω => fun ⟨a, _, b, c⟩ => hω ⟨a, b, largest_le_of_form setting.symm (sq_nonneg _) (by norm_num) c⟩).trans
    (k.trans ?_)
  rw [warmUpFailure]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

/-! ### The assumptions can hold -/

/-- **The step `h₊` exists** for every posterior and every noise of the setting that is not zero. -/
theorem exists_largest_step (setting : Setting J p H Hinv ζ γ) (mζ : Measurable ζ) (finite : MemLp ζ 2 p) (noise : 0 < ∫ i, ‖ζ i‖ ^ 2 ∂p) :
    ∃ hp, IsGreatest {h | 0 < h ∧ Safe J p ζ γ h} hp := by
  simp only [safe_forms mζ finite]
  exact SafeForms.exists_largest setting mζ finite noise

/-! ### The archive uses finitely many errors -/

section Bridge

variable [Fintype ι]

omit [MeasurableSpace ι] [MeasurableSpace E] [BorelSpace E] in
theorem halfEigenvalue_eq (hB : 2 ≤ Fintype.card J) (β : J → ι) : halfEigenvalue ζ β = HalvesRule.top ζ β := by
  classical
  rw [halfEigenvalue, halfCov_errors 1 ζ hB]; rfl

omit [MeasurableSpace ι] [MeasurableSpace E] [BorelSpace E] in
theorem meanEigenvalue_one (hB : 2 ≤ Fintype.card J) (b : (J → ι) × (J → ι)) : meanEigenvalue 1 ζ b = HalvesRule.both ζ b := by
  classical
  rw [meanEigenvalue, halfCov_errors 1 ζ hB, halfCov_errors 1 ζ hB]; rfl

omit [MeasurableSpace ι] [MeasurableSpace E] [BorelSpace E] in
theorem automaticStep_eq (hB : 2 ≤ Fintype.card J) {R : ℕ} (ω : (Fin R → (J → ι) × (J → ι)) × E) :
    automaticStep H ζ γ ω = WarmUp.step ζ H γ ω := by
  rw [automaticStep_pick, funext (meanEigenvalue_one hB), funext (halfEigenvalue_eq hB)]; rfl

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure p] in
theorem warmUpFailure_eq (hB : 2 ≤ Fintype.card J) (R : ℕ) :
    warmUpFailure J p ζ γ R h = SafeStep.failure (WarmUp.batch J p) (HalvesRule.both ζ) (HalvesRule.top ζ) γ R h := by
  rw [warmUpFailure, funext (meanEigenvalue_one hB), funext (halfEigenvalue_eq hB)]; rfl

/-- The condition (27) in the archive, where both sides are written as quadratic forms. -/
theorem safe_iff [DecidableEq J] [MeasurableSingletonClass ι] (setting : Setting J p H Hinv ζ γ) : Safe J p ζ γ h ↔
    SafeStep.Safe (BatchVar.pr fun i => p.real {i}) (fun β : J → ι => CutSharp.Rb ζ 1 β) γ h := by
  have sum : ∀ f : (J → ι) → ℝ, ∫ β, f β ∂(Measure.pi fun _ : J => p) = ∑ β, BatchVar.pr (fun i => p.real {i}) β * f β := fun f => by
    have := integral_first (J := J) p f
    rwa [batchLaw, integral_fun_fst, probReal_univ, one_smul] at this
  have e1 : ∀ x, h ^ 2 * heatForm J p ζ x = SafeStep.lost (BatchVar.pr fun i => p.real {i}) (fun β : J → ι => CutSharp.Rb ζ 1 β) h x +
      SafeStep.kept (BatchVar.pr fun i => p.real {i}) (fun β : J → ι => CutSharp.Rb ζ 1 β) h x := fun x => by
    rw [← heatForm_scale, sum, ← SafeStep.lost_add_kept]
    exact sum_congr rfl fun β _ => by rw [halfCov_scale h, halfCov_errors 1 ζ setting.batch]
  have e2 : ∀ x, cutForm J p ζ h x = SafeStep.kept (BatchVar.pr fun i => p.real {i}) (fun β : J → ι => CutSharp.Rb ζ 1 β) h x := fun x => by
    rw [cutForm, sum, SafeStep.kept]
    exact sum_congr rfl fun β _ => by rw [halfCov_scale h, halfCov_errors 1 ζ setting.batch, cut_eq]
  have e3 : h ^ 2 * ∫ b, meanEigenvalue 1 ζ b ∂batchLaw J p = h ^ 2 * ∑ c, CutSharp.pp (BatchVar.pr fun i => p.real {i}) c *
      CutSharp.lmax (CutSharp.pool (fun β : J → ι => CutSharp.Rb ζ 1 β) c) :=
          by rw [← meanEigenvalue_mean]; exact integral_meanEigenvalue setting.batch setting
  rw [safe_forms (measurable_of_finite ζ) .of_discrete, SafeForms, e3]
  constructor
  · exact fun ⟨a, b⟩ => ⟨a, fun x => by have := b x; rw [e1, e2] at this; linarith⟩
  · exact fun ⟨a, b⟩ => ⟨a, fun x => by rw [e1, e2]; linarith [b x]⟩

end Bridge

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
      (fun b => (if b then 1 else -1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 0.7 h ↔ h ≤ √(32 / 15)) :=
          fun h h0 => by
    rw [safe_iff two_directions_setting, w]
    exact SafeStep.pm_safe e1 (by norm_num) h0
  refine ⟨⟨⟨s0, (k _ s0).mpr le_rfl⟩, fun h hh => (k h hh.1).mp hh.2⟩, fun R => ?_⟩
  rw [warmUpFailure_eq (by simp)]
  exact SafeStep.pm_failure e1 (by norm_num) R

end RTS.Paper.Thermostat
