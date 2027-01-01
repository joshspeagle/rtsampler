import RTS.Directional.StepRule.StepRuleStatement
import RTS.Accuracy.GrowingNoise.SmallBatchRuns

/-!
# The algorithm (`alg:thermostat`, Algorithm 1)

The paper (writing `γ_r` for the refresh friction, called `γ` in the Lean definitions below):

> **Algorithm 1 (One step of the matrix-free directional friction sampler).** Input: position `x` and velocity `v` in `ℝ^D`, step size `h`
> (from Algorithm 2), refresh friction `γ_r` (default `0.7` for standard Gaussian priors), even batch size `B ≥ 4` (default `16`)
> 1. Move to the midpoint `y = x + (h/2) v`
> 2. Draw `B` observations independently and compute the estimates `g_j = -N ∇L_{i_j}(y)` of the score, their mean `ḡ`, and the means
>    `ḡ₁` and `ḡ₂` of the two halves
> 3. For each half `a`, find the eigenvalues and eigenvectors of `X_a` from the `B/2 × B/2` matrix of inner products of the
>    `g_j - ḡ_a`, and replace every eigenvalue above `3/2` by `3/2`, yielding `X̂_a`
> 4. Damp and kick the velocity, `v⁺ = (I - (1/4) (X̂₁ + X̂₂) - (1/32) (X̂₁ - X̂₂)²) v + h ḡ`
> 5. Move to `x' = y + (h/2) v⁺` and record `x'`
> 6. Refresh the velocity, `v' = e^{-γ_r h} v⁺ + (1 - e^{-2γ_r h})^{1/2} ξ` with `ξ ~ N(0, I_D)`
>
> Output: the state `(x', v')`, the directional thermometer reading `(v · û)²`, and the excess `max {λ_max(X_a) - 3/2, 0}` for `a = 1, 2`

Equation (16), `eq:halves`, is `X_a = 2h² / (B (B - 2)) ∑_{j ∈ a} (g_j - ḡ_a)(g_j - ḡ_a)ᵀ`, and the direction in (10),
`eq:thermometer`, is `û = (ḡ₁ - ḡ₂) / |ḡ₁ - ḡ₂|`.

**Where to look.** `halfCov` is `X_a`, `cut` replaces the eigenvalues above the cap `3/2`, `damping` is the damping matrix, which
multiplies the velocity in line 4, `kick` is line 4, and `step` is one step of the algorithm. `state` is the state after `k` steps. All
theorems in the folder `RTS/Paper/Thermostat` are about these definitions.

**Notation.** `ℝ^D` is a Euclidean space `E` of any finite dimension, a matrix is a linear map `E →L[ℝ] E`, and `u · v` is written
`⟪u, v⟫`. The observations are numbered by a finite set `ι`, and `g i y` is the estimate `-N ∇L_i(y)` of the score from the observation
`i`. The finite set `J` numbers the draws of one half of the batch, so `B = 2 |J|`, and `B ≥ 4` means `2 ≤ |J|`. The probability
measure `p` on `ι` is the distribution of one draw. The word `Law` in the name of a definition stands for a distribution.

**Differences from the paper.**
* The distribution `p` of a draw is arbitrary. The paper draws uniformly, so `p {i} = 1/N`.
* The matrices `X_a` are written down as they stand in (16). The paper finds their eigenvectors from the inner products of the
  gradients. This gives the same matrix `X̂_a`, because `X_a` is zero on the complement of the span of the vectors `g_j - ḡ_a`.
* If `ḡ₁ = ḡ₂`, the reading of the thermometer is zero here, because Lean sets `1/0 = 0`.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

/-! ### Matrices -/

section Matrices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The matrix `u uᵀ`. It maps `x` to `(u · x) u`. -/
noncomputable def outer (u : E) : E →L[ℝ] E := (innerSL ℝ u).smulRight u

/-- **The damping matrix** `I - (X₁ + X₂) / 4 - (X₁ - X₂)² / 32`. -/
noncomputable def damping (X₁ X₂ : E →L[ℝ] E) : E →L[ℝ] E :=
  1 - (1 / 4 : ℝ) • (X₁ + X₂) - (1 / 32 : ℝ) • (X₁ - X₂) ^ 2

/-- **The covariance matrix** `E (X - E X)(X - E X)ᵀ` of a random vector `X` with finite second moments. -/
noncomputable def covMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → E) : E →L[ℝ] E :=
  ∫ ω, outer (X ω - ∫ τ, X τ ∂P) ∂P

/-- **The covariance matrices converge.** The random vectors `X 0, X 1, …` have finite second moments, and their covariance matrices
converge to the matrix `S`. -/
def CovConverges {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → E) (S : E →L[ℝ] E) : Prop :=
  (∀ k, MemLp (X k) 2 P) ∧ Filter.Tendsto (fun k => covMatrix P (X k)) Filter.atTop (nhds S)

variable [FiniteDimensional ℝ E]

open Classical in
/-- Orthonormal eigenvectors of a symmetric matrix `X`, from Mathlib. We use the definition for symmetric matrices only. -/
noncomputable def eigenvector (X : E →L[ℝ] E) : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E :=
  if h : (X : E →ₗ[ℝ] E).IsSymmetric then h.eigenvectorBasis rfl else stdOrthonormalBasis ℝ E

open Classical in
/-- The eigenvalues of a symmetric matrix `X`, in the order of the eigenvectors `eigenvector X`. -/
noncomputable def eigenvalue (X : E →L[ℝ] E) : Fin (Module.finrank ℝ E) → ℝ :=
  if h : (X : E →ₗ[ℝ] E).IsSymmetric then h.eigenvalues rfl else 0

/-- The largest eigenvalue `λ_max(X)`. -/
noncomputable def largestEigenvalue (X : E →L[ℝ] E) : ℝ := ⨆ i, eigenvalue X i

/-- **The matrix `X̂`** has the eigenvectors of `X`, and every eigenvalue above the cap `3/2` is replaced by `3/2`. -/
noncomputable def cut (X : E →L[ℝ] E) : E →L[ℝ] E := ∑ i, min (eigenvalue X i) (3 / 2) • outer (eigenvector X i)

end Matrices

/-! ### What the algorithm computes from a batch -/

section Batch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type*} [Fintype J]

/-- The mean `ḡ_a` of the estimates `g j` in one half of the batch. -/
noncomputable def halfMean (g : J → E) : E := (Fintype.card J : ℝ)⁻¹ • ∑ j, g j

/-- The mean `ḡ` of the whole batch, whose halves have the estimates `g₁ j` and `g₂ j`. -/
noncomputable def batchMean (g₁ g₂ : J → E) : E := (2 * Fintype.card J : ℝ)⁻¹ • (∑ j, g₁ j + ∑ j, g₂ j)

/-- **The estimate from one half**, `X_a = 2h² / (B (B - 2)) ∑_j (g_j - ḡ_a)(g_j - ḡ_a)ᵀ` with `B = 2 |J|`. -/
noncomputable def halfCov (h : ℝ) (g : J → E) : E →L[ℝ] E :=
  (2 * h ^ 2 / (2 * Fintype.card J * (2 * Fintype.card J - 2))) • ∑ j, outer (g j - halfMean g)

/-- The reading `(v · û)²` of the thermometer with `û = (ḡ₁ - ḡ₂) / |ḡ₁ - ḡ₂|`. -/
noncomputable def reading (g₁ g₂ : J → E) (v : E) : ℝ :=
  ⟪v, ‖halfMean g₁ - halfMean g₂‖⁻¹ • (halfMean g₁ - halfMean g₂)⟫ ^ 2

variable [FiniteDimensional ℝ E]

/-- The excess `max {λ_max(X_a) - 3/2, 0}` of one half over the cap. -/
noncomputable def excess (h : ℝ) (g : J → E) : ℝ := max (largestEigenvalue (halfCov h g) - 3 / 2) 0

/-- **The damped kick** `v⁺ = (I - (X̂₁ + X̂₂) / 4 - (X̂₁ - X̂₂)² / 32) v + h ḡ`. -/
noncomputable def kick (h : ℝ) (g₁ g₂ : J → E) (v : E) : E :=
  damping (cut (halfCov h g₁)) (cut (halfCov h g₂)) v + h • batchMean g₁ g₂

end Batch

/-! ### One step -/

section Step

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A state `z = (x, v)`: the position `x = z.1` and the velocity `v = z.2`. -/
abbrev State (E : Type*) := E × E

/-- The random numbers `u` of one step: the observations `u.1.1 j` in the first half of the batch, the observations `u.1.2 j` in the
second half, and the refresh vector `ξ = u.2`. -/
abbrev Draws (J ι E : Type*) := ((J → ι) × (J → ι)) × E

/-- The midpoint `y = x + (h/2) v`. -/
noncomputable def mid (h : ℝ) (z : State E) : E := z.1 + (h / 2) • z.2

/-- The end of a step, from the midpoint `y` and the new velocity `v⁺`: the move to `x' = y + (h/2) v⁺` and the refresh
`v' = e^{-γh} v⁺ + (1 - e^{-2γh})^{1/2} ξ`. -/
noncomputable def driftRefresh (h γ : ℝ) (y v ξ : E) : State E :=
  (y + (h / 2) • v, exp (-γ * h) • v + √(1 - exp (-2 * γ * h)) • ξ)

variable [FiniteDimensional ℝ E] {J ι : Type*} [Fintype J]

/-- **One step of the directional thermostat** (Algorithm 1) from the state `z` with the random numbers `u`. -/
noncomputable def step (h γ : ℝ) (g : ι → E → E) (z : State E) (u : Draws J ι E) : State E :=
  driftRefresh h γ (mid h z) (kick h (fun j => g (u.1.1 j) (mid h z)) (fun j => g (u.1.2 j) (mid h z)) z.2) u.2

end Step

/-! ### Runs -/

section Runs

/-- **The states of a chain.** The state after `k` steps, if the chain starts at `z` and the step `k + 1` uses the random numbers
`u k`. -/
def path {S U : Type*} (F : S → U → S) (z : S) (u : ℕ → U) : ℕ → S
  | 0 => z
  | k + 1 => F (path F z u k) (u k)

/-- A distribution `μ` is **stationary** if the state after a step has the distribution `μ` whenever the state before it has this
distribution. The random numbers of the step have the distribution `ρ` and are independent of the state. -/
def Stationary {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] (F : S → U → S) (ρ : Measure U) (μ : Measure S) : Prop :=
  (μ.prod ρ).map (fun q => F q.1 q.2) = μ

variable {ι : Type*} [MeasurableSpace ι]

/-- The distribution of a batch: `2 |J|` independent draws with the distribution `p`. -/
noncomputable def batchLaw (J : Type*) [Fintype J] (p : Measure ι) : Measure ((J → ι) × (J → ι)) :=
  (Measure.pi fun _ : J => p).prod (Measure.pi fun _ : J => p)

instance {J : Type*} [Fintype J] {p : Measure ι} [IsProbabilityMeasure p] : IsProbabilityMeasure (batchLaw J p) := by
  unfold batchLaw; infer_instance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The distribution of the random numbers of one step: a batch and an independent vector `ξ ~ N(0, I_D)`. -/
noncomputable def drawLaw (J : Type*) [Fintype J] (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (p : Measure ι) : Measure (Draws J ι E) := (batchLaw J p).prod (stdGaussian E)

instance {J : Type*} [Fintype J] {p : Measure ι} [IsProbabilityMeasure p] : IsProbabilityMeasure (drawLaw J E p) := by
  unfold drawLaw; infer_instance

/-- **The distribution of all random numbers of a run**: a start with the distribution `start`, and independent random numbers for
every step. -/
noncomputable def runLaw (J : Type*) [Fintype J] (p : Measure ι) [IsProbabilityMeasure p] (start : Measure (State E)) :
    Measure (State E × (ℕ → Draws J ι E)) := start.prod (Measure.infinitePi fun _ => drawLaw J E p)

variable {J : Type*} [Fintype J]

omit [MeasurableSpace ι] [MeasurableSpace E] [BorelSpace E] in
/-- **The state after `k` steps.** The pair `ω` consists of the start and of the random numbers of all steps. -/
noncomputable def state (h γ : ℝ) (g : ι → E → E) (k : ℕ) (ω : State E × (ℕ → Draws J ι E)) : State E :=
  path (step h γ g) ω.1 ω.2 k

end Runs

/-! ### These definitions are those of the archive -/

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type*} [Fintype J] {ι : Type*}

theorem outer_apply (u x : E) : outer u x = ⟪u, x⟫ • u := rfl

theorem damping_apply (X₁ X₂ : E →L[ℝ] E) (v : E) : damping X₁ X₂ v =
    v - (1 / 4 : ℝ) • (X₁ v + X₂ v) - (1 / 32 : ℝ) • (X₁ (X₁ v - X₂ v) - X₂ (X₁ v - X₂ v)) := by
  rw [damping, pow_two]; rfl

/-- The archive writes the estimate of a half with the factor `h² / (2 |J| (|J| - 1))`. -/
theorem halfCov_eq (h : ℝ) (g : J → E) : halfCov h g = CutSharp.hest h g := by
  ext e
  have n0 : (0 : ℝ) ≤ Fintype.card J * (Fintype.card J - 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card J) with a | a
    · simp [a]
    · have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast a
      exact mul_nonneg (by linarith) (by linarith)
  have k : h / √(Fintype.card J * (Fintype.card J - 1)) * (h / √(Fintype.card J * (Fintype.card J - 1))) =
      h ^ 2 / (Fintype.card J * (Fintype.card J - 1)) := by rw [div_mul_div_comm, Real.mul_self_sqrt n0, sq]
  have c : (2 * h ^ 2 / (2 * Fintype.card J * (2 * Fintype.card J - 2)) : ℝ) =
      1 / 2 * (h ^ 2 / (Fintype.card J * (Fintype.card J - 1))) := by
    rw [show (2 * Fintype.card J * (2 * Fintype.card J - 2) : ℝ) = 2 * (2 * (Fintype.card J * (Fintype.card J - 1))) by ring,
      mul_div_mul_left _ _ two_ne_zero, div_mul_div_comm, one_mul]
  have e1 : CutSharp.hest h g e = (1 / 2 : ℝ) • AlgoTwo.est h g e := rfl
  have e2 : halfCov h g e = (2 * h ^ 2 / (2 * Fintype.card J * (2 * Fintype.card J - 2)) : ℝ) •
      ∑ j, ⟪g j - halfMean g, e⟫ • (g j - halfMean g) := by simp [halfCov, outer, inner_sub_left]
  rw [e1, e2, AlgoTwo.est_apply, c, mul_smul, smul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  change _ = ⟪(h / √(Fintype.card J * (Fintype.card J - 1))) • (g j - halfMean g), e⟫ •
    (h / √(Fintype.card J * (Fintype.card J - 1))) • (g j - halfMean g)
  rw [real_inner_smul_left, smul_smul, smul_smul, mul_right_comm, k]

theorem batchMean_eq (h : ℝ) (g₁ g₂ : J → E) : h • batchMean g₁ g₂ = (h / 2) • (AlgoTwo.avg g₁ + AlgoTwo.avg g₂) := by
  change h • ((2 * Fintype.card J : ℝ)⁻¹ • (∑ j, g₁ j + ∑ j, g₂ j)) =
    (h / 2) • ((Fintype.card J : ℝ)⁻¹ • ∑ j, g₁ j + (Fintype.card J : ℝ)⁻¹ • ∑ j, g₂ j)
  rw [← smul_add, smul_smul, smul_smul, mul_inv]; congr 1; ring

variable [FiniteDimensional ℝ E]

theorem cut_eq (X : E →L[ℝ] E) : cut X = CutSharp.cutm (3 / 2) X := rfl

theorem kick_eq (h : ℝ) (g₁ g₂ : J → E) (v : E) : kick h g₁ g₂ v =
    CutSharp.damp2 h (3 / 2) g₁ g₂ v + (h / 2) • (AlgoTwo.avg g₁ + AlgoTwo.avg g₂) := by
  rw [kick, batchMean_eq, damping_apply, cut_eq, cut_eq, halfCov_eq, halfCov_eq]; rfl

/-- One step of the algorithm in the archive. -/
theorem step_eq (h γ : ℝ) (g : ι → E → E) (z : State E) (u : Draws J ι E) : step h γ g z u = GrowRuns.move h γ (3 / 2) g z u := by
  rw [step, kick_eq]; rfl

theorem path_eq {S U : Type*} (F : S → U → S) (z : S) (u : ℕ → U) (k : ℕ) : path F z u k = GrowRuns.run F z u k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [path, ih, GrowRuns.run]

theorem state_eq (h γ : ℝ) (g : ι → E → E) (k : ℕ) (ω : State E × (ℕ → Draws J ι E)) :
    state h γ g k ω = GrowRuns.run (GrowRuns.move h γ (3 / 2) g) ω.1 ω.2 k := by
  rw [state, path_eq, show step (J := J) h γ g = GrowRuns.move h γ (3 / 2) g from funext₂ (step_eq h γ g)]

/-- The probability of a batch is the product of the probabilities of its observations. -/
theorem batch_prob [MeasurableSpace ι] [MeasurableSingletonClass ι] (p : Measure ι) [IsProbabilityMeasure p]
    (b : (J → ι) × (J → ι)) : (batchLaw J p).real {b} = CutSharp.pp (BatchVar.pr fun i => p.real {i}) b := by
  have h : ∀ β : J → ι, (Measure.pi fun _ : J => p).real {β} = ∏ j, p.real {β j} := fun β => by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; rfl
  have e : ({b} : Set ((J → ι) × (J → ι))) = {b.1} ×ˢ {b.2} := by rw [Set.singleton_prod_singleton]
  rw [e, batchLaw, measureReal_prod_prod, h, h]; rfl

end Bridge

end RTS.Paper.Thermostat
