import RTS.Dynamics.Flow.FlowMap
import RTS.Dynamics.Step.KickEquation
import RTS.Dynamics.Step.TurnAngle
import RTS.Langevin.GeneralTargets.PartialRefreshRayTracer
import RTS.Concentration.FixedStep.NoisyStepMoments
import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Accuracy.BiasSize.PoissonGradientEveryFriction

/-!
# The algorithm (`alg:raytracer`, Algorithm 1)

The paper:

> The symmetric drift-kick-drift step of size `h > 0` is `y = x + (h/2) v`, `v' = 𝒦_h(v; ŝ(y))`, `x' = y + (h/2) v'`. (4) Here `y ∈ ℝ^D`
> is the midpoint and `ŝ(y) ∈ ℝ^D` is either the exact score or a stochastic estimate of it. The map `𝒦_h(v; g)` is the exact solution of
> the velocity equation in (1) over time `h` under a constant vector `g ∈ ℝ^D`. Setting `u = v/√D` and `e = g/|g|`, it is
> `𝒦_h(v; g) = √D (u + [sinh δ + (cosh δ - 1)(u · e)] e) / z_h`, `z_h = cosh δ + (u · e) sinh δ`, (5) with the turn strength
> `δ = √D h |g|/(D - 1)`.
>
> Partial refreshment with friction rate `γ_r ≥ 0` perturbs `v` after every step via `v ← √D (v + √(2 γ_r h) ξ) / |v + √(2 γ_r h) ξ|`,
> `ξ ~ N(0, I)`. (6)
>
> **Algorithm 1 (A trajectory of the ray tracer).** Input: position `x`, velocity `v` with `|v| = √D`, step size `h`, step count `K`,
> refresh friction `γ_r ≥ 0`, score or stochastic estimator `ŝ`.
> 1. If full refreshment: draw `ξ ~ N(0, I)` and set `v ← √D ξ/|ξ|`.
> 2. For `k = 1, …, K`:
> 3. `y ← x + (h/2) v`
> 4. `v ← 𝒦_h(v; ŝ(y))` via (5), drawing a fresh mini-batch if `ŝ` is stochastic
> 5. `x ← y + (h/2) v`
> 6. if `γ_r > 0`: apply partial refreshment (6) to `v`
>
> Output: updated state `(x, v)`.

**Where to look.** `turn` is the map `𝒦_h` with the normalizer `Z` for `z_h`, `step` is one step (4), `pass` is one pass through the loop, and `trajectory` is Algorithm 1.
`path` lists the states of a chain, and `Stationary` and `StationaryLaw` say what a stationary distribution is. All theorems in the
folder `RTS/Paper/RayTracer` are about these definitions.

**Notation.** `ℝ^D` is a Euclidean space `E` of any finite dimension, and `dim E` is the dimension `D`. The inner product `u · v` is
written `⟪u, v⟫`. An estimate of the score is a function `s b y` of the position `y` and of a random input `b`, which can be a batch or an
error. For the score with normal errors of the paper it is `noisy s σ`, with `noisy s σ ζ y = s y + σ ζ`. The standard normal distribution
`N(0, I)` is the target with `L(x) = |x|²/2` (`target_normal`), and its score is `-x` (`score_normal`). The word `Law` in a name stands
for a distribution.

**Differences from the paper.**
* The turn is defined by the formula (5). The theorem `turn_solves` says that it is the exact solution of the second equation in (1) for a
  constant vector `g`, and that this equation has no other solution.
* A state is a pair of any two vectors. The condition `|v| = √D` on the input stands in the theorems.
* If a vector of length zero has to be brought to the length `√D`, the definition keeps the old velocity. For the normal vectors of the
  algorithm this has the probability zero.
* The partial refresh is made for `γ_r = 0` as well. It changes nothing then (`refresh_zero`).
* If `g = 0`, the direction `e` is zero here, because Lean sets `1/0 = 0`. Then `δ = 0`, and the turn changes nothing (`turn_zero`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace RTS.Paper.RayTracer

/-! ### One step -/

section Step

/-- The dimension `D` of the space `E`. -/
noncomputable abbrev dim (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ := (Module.finrank ℝ E : ℝ)

/-- A state `z = (x, v)`: the position `x = z.1` and the velocity `v = z.2`. -/
abbrev State (E : Type*) := E × E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The number `δ = √D h |g| / (D - 1)` of a turn. -/
noncomputable def delta (h : ℝ) (g : E) : ℝ := √(dim E) * h * ‖g‖ / (dim E - 1)

/-- The number `u · e` with `u = v/√D` and `e = g/|g|`. -/
noncomputable def cosine (v g : E) : ℝ := ⟪(√(dim E))⁻¹ • v, ‖g‖⁻¹ • g⟫

/-- The denominator `Z = cosh δ + (u · e) sinh δ`. -/
noncomputable def Z (h : ℝ) (v g : E) : ℝ := cosh (delta h g) + cosine v g * sinh (delta h g)

/-- **The turn** `𝒦_h(v; g) = √D (u + [sinh δ + (cosh δ - 1)(u · e)] e) / Z` with `u = v/√D` and `e = g/|g|`. -/
noncomputable def turn (h : ℝ) (v g : E) : E :=
  √(dim E) • (Z h v g)⁻¹ • ((√(dim E))⁻¹ • v + (sinh (delta h g) + (cosh (delta h g) - 1) * cosine v g) • ‖g‖⁻¹ • g)

/-- The midpoint `y = x + (h/2) v`. -/
noncomputable def mid (h : ℝ) (z : State E) : E := z.1 + (h / 2) • z.2

/-- **One step** from the state `z = (x, v)` with the score or estimate `s`: the velocity becomes `v' = 𝒦_h(v; s(y))`, and the position
becomes `x' = y + (h/2) v'`. -/
noncomputable def step (h : ℝ) (s : E → E) (z : State E) : State E :=
  (mid h z + (h / 2) • turn h z.2 (s (mid h z)), turn h z.2 (s (mid h z)))

/-! ### Refreshes and trajectories -/

open Classical in
/-- The vector `√D w/|w|`, which has the direction of `w` and the length `√D`. For `w = 0` it is the old velocity `v`. -/
noncomputable def rescale (v w : E) : E := if w = 0 then v else (√(dim E) / ‖w‖) • w

/-- **The full refresh** `v ← √D ξ/|ξ|`. -/
noncomputable def fullRefresh (z : State E) (ξ : E) : State E := (z.1, rescale z.2 ξ)

/-- **The partial refresh** `v ← √D (v + √(2 γ_r h) ξ) / |v + √(2 γ_r h) ξ|`. -/
noncomputable def refresh (γr h : ℝ) (z : State E) (ξ : E) : State E := (z.1, rescale z.2 (z.2 + √(2 * γr * h) • ξ))

variable {B : Type*}

/-- **One pass through the loop** of Algorithm 1: a step and a partial refresh. The random numbers are the input `ω.1` of the estimate of
the score and the vector `ξ = ω.2` of the refresh. -/
noncomputable def pass (h γr : ℝ) (s : B → E → E) (z : State E) (ω : B × E) : State E :=
  refresh γr h (step h (s ω.1) z) ω.2

/-- **The states of a chain.** The state after `k` steps, if the chain starts at `z` and the step `k + 1` uses the random numbers `ω k`. -/
def path {S Ω : Type*} (F : S → Ω → S) (z : S) (ω : ℕ → Ω) : ℕ → S
  | 0 => z
  | k + 1 => F (path F z ω k) (ω k)

/-- **Algorithm 1**: a trajectory of `K` steps from the state `z`. The random numbers are the vector `ω.1` of the full refresh and the
random numbers `ω.2 k` of the steps. -/
noncomputable def trajectory (full : Bool) (h γr : ℝ) (s : B → E → E) (K : ℕ) (z : State E) (ω : E × (ℕ → B × E)) : State E :=
  path (pass h γr s) (if full then fullRefresh z ω.1 else z) ω.2 K

/-- **The score** `s = -∇L` of the target `π ∝ e^{-L}`. -/
noncomputable def score [CompleteSpace E] (L : E → ℝ) (x : E) : E := -gradient L x

/-- **The score with normal errors**, `ŝ(y) = s(y) + σ ζ`. -/
def noisy (s : E → E) (σ : ℝ) (ζ y : E) : E := s y + σ • ζ

/-- **The noise friction** `γ_n = σ² h / 2`. -/
noncomputable def noiseFriction (σ h : ℝ) : ℝ := σ ^ 2 * h / 2

end Step

/-! ### Distributions -/

section Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The target** `π ∝ e^{-L}`: the distribution with the density `e^{-L(x)} / ∫ e^{-L}`. -/
noncomputable def target (L : E → ℝ) : Measure E := volume.tilted fun x => -L x

/-- **The distribution of a velocity with a uniform direction**: the velocity `v = √D u`, where `u` is uniform on the unit sphere. The
uniform distribution is the surface measure divided by the total surface. -/
noncomputable def uniformVelocity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : Measure E :=
  (((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere).map fun u : Metric.sphere (0 : E) 1 => √(dim E) • (u : E)

/-- **The joint distribution in Proposition 1(i)**: the position `x` has the density `π`, and `v/√D` is uniform on the unit sphere and
independent of `x`. -/
noncomputable def equilibrium (L : E → ℝ) : Measure (State E) := (target L).prod (uniformVelocity E)

/-- The distribution of the random numbers of one pass with normal errors: `ζ` and `ξ` are independent standard normal vectors. -/
noncomputable def normalDraws (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : Measure (E × E) := (stdGaussian E).prod (stdGaussian E)

instance : IsProbabilityMeasure (normalDraws E) := by unfold normalDraws; infer_instance

/-- The distribution of the random numbers of one trajectory with normal errors: the vector of the full refresh, and independent random
numbers for every step. -/
noncomputable def trajectoryDraws (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : Measure (E × (ℕ → E × E)) := (stdGaussian E).prod (Measure.infinitePi fun _ => normalDraws E)

instance : IsProbabilityMeasure (trajectoryDraws E) := by unfold trajectoryDraws; infer_instance

/-- **A stationary distribution** `μ` of the chain with the step `F`, whose random numbers have the distribution `ρ`. The state after a step
has the distribution `μ` if the state before it has this distribution and is independent of the random numbers of the step. -/
structure Stationary {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (F : S → Ω → S) (ρ : Measure Ω) (μ : Measure S) : Prop where
  prob : IsProbabilityMeasure μ
  step : (μ.prod ρ).map (fun q => F q.1 q.2) = μ

/-- **A stationary distribution of the ray tracer** is a stationary distribution on the states with the speed `√D`. -/
structure StationaryLaw {Ω : Type*} [MeasurableSpace Ω] (F : State E → Ω → State E) (ρ : Measure Ω) (μ : Measure (State E)) : Prop
    extends Stationary F ρ μ where
  speed : ∀ᵐ z ∂μ, ‖z.2‖ = √(dim E)

/-- **The distribution of all random numbers of a run**: a start with the distribution `start`, and for every step independent random numbers
with the distribution `ρ`. -/
noncomputable def runLaw {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (start : Measure S) (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] : Measure (S × (ℕ → Ω)) := start.prod (Measure.infinitePi fun _ => ρ)

end Distributions

/-! ### Remarks on the definitions -/

section Remarks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The turn with `g = 0` changes nothing. -/
theorem turn_zero (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (v : E) : turn h v (0 : E) = v := by
  have d0 : √(dim E) ≠ 0 := (sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Module.finrank ℝ E))).ne'
  simp [turn, Z, delta, smul_smul, mul_inv_cancel₀ d0]

open FlowMap in
/-- **The turn is the exact solution of the second equation in (1)** if the score is replaced by a constant vector `g`: the function
`w(t) = 𝒦_t(v; g)` of the time `t` solves `w' = (D/(D - 1)) (I - w wᵀ/D) g` with the start `w(0) = v`, and it is the only solution. -/
theorem turn_solves (hD : 2 ≤ Module.finrank ℝ E) {v : E} (hv : ‖v‖ = √(dim E)) (g : E) (w : ℝ → E) :
    (w 0 = v ∧ ∀ t, HasDerivAt w ((dim E / (dim E - 1)) • (g - (⟪w t, g⟫ / dim E) • w t)) t) ↔ ∀ t, w t = turn t v g := by
  have d0 : 0 < dim E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have d1 : 0 < dim E - 1 := by linarith [show (1 : ℝ) < dim E by exact_mod_cast (by omega : 1 < Module.finrank ℝ E)]
  have d0' := d0.ne'
  have d1' := d1.ne'
  have r0 : 0 < √(dim E) := sqrt_pos.mpr d0
  have q : √(dim E) * √(dim E) = dim E := mul_self_sqrt d0.le
  have hu : ‖(√(dim E))⁻¹ • v‖ = 1 := by rw [norm_smul, hv, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_cancel₀ r0.ne']
  -- The turn in the form of the archive, `√D kick (t a) e u` with `a e = (√D/(D - 1)) g`.
  obtain ⟨a, e, he, ae, T⟩ : ∃ (a : ℝ) (e : E), ‖e‖ = 1 ∧ a • e = (√(dim E) / (dim E - 1)) • g ∧
      ∀ t, turn t v g = √(dim E) • RTS.kick (t * a) e ((√(dim E))⁻¹ • v) := by
    rcases eq_or_ne g 0 with rfl | hg
    · refine ⟨0, (√(dim E))⁻¹ • v, hu, by simp, fun t => ?_⟩
      rw [turn_zero hD, mul_zero]
      simp [RTS.kick, RTS.Z, smul_smul, mul_inv_cancel₀ r0.ne']
    · have n0 := norm_ne_zero_iff.mpr hg
      refine ⟨√(dim E) / (dim E - 1) * ‖g‖, ‖g‖⁻¹ • g, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0], ?_, fun t => ?_⟩
      · rw [smul_smul, mul_assoc, mul_inv_cancel₀ n0, mul_one]
      · have dl : delta t g = t * (√(dim E) / (dim E - 1) * ‖g‖) := by rw [delta]; ring
        rw [turn, Z, cosine, dl]; rfl
  have T0 : turn 0 v g = v := by
    rw [T, zero_mul]; simp [RTS.kick, RTS.Z, smul_smul, mul_inv_cancel₀ r0.ne']
  have field : ∀ y : E, √(dim E) • (a • e - ⟪y, a • e⟫ • y) = (dim E / (dim E - 1)) • (g - (⟪√(dim E) • y, g⟫ / dim E) • √(dim E) • y) := by
    intro y
    have c1 : √(dim E) * (√(dim E) / (dim E - 1)) = dim E / (dim E - 1) := by rw [← mul_div_assoc, q]
    rw [ae, inner_smul_right, real_inner_smul_left, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, c1]
    congr 2
    have : √(dim E) * ⟪y, g⟫ / dim E * √(dim E) = ⟪y, g⟫ := by rw [mul_div_right_comm, mul_right_comm, div_mul_eq_mul_div, q, div_self d0.ne', one_mul]
    rw [mul_assoc, this, ← mul_assoc, c1]
  constructor
  · rintro ⟨w0, hw⟩
    have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
    -- The length stays constant.
    have sp : ∀ t, ‖w t‖ = √(dim E) := fun t => by
      let b : ℝ → ℝ := fun t => -(2 / (dim E - 1)) * ⟪w t, g⟫
      have cb : Continuous b := by fun_prop
      have T1 : 0 < |t| + 1 := by positivity
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(|t| + 1)) (b := |t| + 1)).exists_bound_of_continuousOn cb.continuousOn
      have key := zero_of_linear (w := fun t => ‖w t‖ ^ 2 - dim E) (b := b) (T := |t| + 1) (C := C) T1
        (fun r hr => hC r ⟨hr.1.le, hr.2.le⟩) (fun r _ => by
          refine ((hw r).norm_sq.sub_const (dim E)).congr_deriv ?_
          simp only [b, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
          field_simp
          ring) (by rw [w0, hv, sq_sqrt d0.le, sub_self]) t (abs_lt.mp (by linarith))
      have k : ‖w t‖ ^ 2 = dim E := by linarith [key]
      rw [← k, sqrt_sq (norm_nonneg _)]
    have back : ∀ t, w t = √(dim E) • (√(dim E))⁻¹ • w t := fun t => by rw [smul_smul, mul_inv_cancel₀ r0.ne', one_smul]
    intro t
    have U := KickSolve.unique a he hu (w := fun t => (√(dim E))⁻¹ • w t) (congrArg ((√(dim E))⁻¹ • ·) w0)
      (fun t => by rw [norm_smul, sp, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_cancel₀ r0.ne']) (fun t => by
        refine ((hw t).const_smul (√(dim E))⁻¹).congr_deriv ?_
        have f := field ((√(dim E))⁻¹ • w t)
        rw [← back] at f
        rw [← f, smul_smul, inv_mul_cancel₀ r0.ne', one_smul]; rfl) t
    rw [T, ← U]; exact back t
  · intro H
    obtain rfl : w = fun t => turn t v g := funext H
    refine ⟨T0, fun t => ?_⟩
    have k := ((RTS.hasDerivAt_kick a t he hu).const_smul √(dim E)).congr_deriv (field (RTS.kick (t * a) e ((√(dim E))⁻¹ • v)))
    rw [← T t] at k
    exact k.congr_of_eventuallyEq (.of_forall T)

/-- The partial refresh with `γ_r = 0` changes nothing. -/
theorem refresh_zero (h : ℝ) (z : State E) (ξ : E) (hz : ‖z.2‖ = √(dim E)) : refresh 0 h z ξ = z := by
  rw [refresh, mul_zero, zero_mul, sqrt_zero, zero_smul, add_zero, rescale]
  split_ifs with h0
  · rfl
  · rw [← hz, div_self (norm_ne_zero_iff.mpr h0), one_smul]

/-- The score of the standard normal distribution is `-x`. -/
theorem score_normal [CompleteSpace E] : score (fun x : E => ‖x‖ ^ 2 / 2) = fun x => -x := by
  funext x
  have h : HasFDerivAt (fun x : E => ‖x‖ ^ 2 / 2) (InnerProductSpace.toDual ℝ E x) x := by
    have a := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
    refine (a.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_fderiv ?_
    · change ‖y‖ ^ 2 / 2 = 1 / 2 * ‖y‖ ^ 2; ring
    · ext w; simp
  rw [score, (hasGradientAt_iff_hasFDerivAt.mpr h).gradient]

/-- The standard normal distribution `N(0, I)` is the target with `L(x) = |x|²/2`. -/
theorem target_normal [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    target (fun x : E => ‖x‖ ^ 2 / 2) = stdGaussian E := HypoGrad.gauss_law

end Remarks

/-! ### These definitions are those of the archive

The archive works with the unit vector `u = v/√D` and with the length `h √D` of the path in one step. -/

section Bridge

set_option linter.unusedSectionVars false

open Sampler (Phase KK DKD Sub)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The state `(x, √D u)` that belongs to the state `(x, u)` of the archive. -/
noncomputable def ofUnit (z : Phase E) : State E := (z.1, √(dim E) • (z.2 : E))

/-- The state `(√D X, √D u)` that belongs to the state `(X, u)` of the archive for the standard normal target. -/
noncomputable def ofScaled (z : Phase E) : State E := (√(dim E) • z.1, √(dim E) • (z.2 : E))

theorem dim_pos (hD : 2 ≤ Module.finrank ℝ E) : 0 < dim E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)

theorem one_lt_dim (hD : 2 ≤ Module.finrank ℝ E) : 1 < dim E := by exact_mod_cast (by omega : 1 < Module.finrank ℝ E)

theorem root_pos (hD : 2 ≤ Module.finrank ℝ E) : 0 < √(dim E) := sqrt_pos.mpr (dim_pos hD)

/-- The turn in the units of the archive. -/
theorem turn_eq (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (u : Dir E) (g : E) :
    turn h (√(dim E) • (u : E)) g = √(dim E) • (KK ((h * √(dim E)) • (dim E - 1)⁻¹ • g) u : E) ∧
      Z h (√(dim E) • (u : E)) g = Sampler.ZK ((h * √(dim E)) • (dim E - 1)⁻¹ • g) u := by
  have r0 := root_pos hD
  have d1 : 0 < dim E - 1 := by linarith [one_lt_dim hD]
  have c0 : 0 < h * √(dim E) * (dim E - 1)⁻¹ := by positivity
  have n1 : ‖(h * √(dim E)) • (dim E - 1)⁻¹ • g‖ = delta h g := by
    rw [smul_smul, norm_smul, Real.norm_of_nonneg c0.le, delta]; field_simp
  have n2 : ‖(h * √(dim E)) • (dim E - 1)⁻¹ • g‖⁻¹ • (h * √(dim E)) • (dim E - 1)⁻¹ • g = ‖g‖⁻¹ • g := by
    rw [smul_smul (h * √(dim E)), norm_smul, Real.norm_of_nonneg c0.le, smul_smul, mul_inv, mul_comm _⁻¹ ‖g‖⁻¹, mul_assoc,
      inv_mul_cancel₀ c0.ne', mul_one]
  have u1 : (√(dim E))⁻¹ • √(dim E) • (u : E) = u := by rw [smul_smul, inv_mul_cancel₀ r0.ne', one_smul]
  have e : Z h (√(dim E) • (u : E)) g = Sampler.ZK ((h * √(dim E)) • (dim E - 1)⁻¹ • g) u := by
    rw [Z, cosine, u1, Sampler.ZK, RTS.Z, n2, n1]
  refine ⟨?_, e⟩
  rw [turn, e, cosine, u1]
  change _ = √(dim E) • RTS.kick _ _ _
  rw [RTS.kick, n2, n1, Sampler.ZK, n2, n1]

/-- **A turn rotates the velocity by an angle of at most `δ = √D h |g|/(D - 1)`**, for every score `g`. -/
theorem turn_angle (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) {v : E} (hv : ‖v‖ = √(dim E)) (g : E) :
    InnerProductGeometry.angle v (turn h v g) ≤ delta h g := by
  have r0 := root_pos hD
  have d1 : 0 < dim E - 1 := by linarith [one_lt_dim hD]
  obtain ⟨u, rfl⟩ : ∃ u : Dir E, v = √(dim E) • (u : E) := ⟨⟨(√(dim E))⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg r0.le, hv, inv_mul_cancel₀ r0.ne']⟩, by
    rw [smul_smul, mul_inv_cancel₀ r0.ne', one_smul]⟩
  rw [(turn_eq hD h0 u g).1, InnerProductGeometry.angle_smul_smul r0.ne']
  refine (TurnAngle.angle_turn_le _ u).trans (le_of_eq ?_)
  rw [smul_smul, norm_smul, Real.norm_of_nonneg (by positivity), delta]; field_simp

/-- **One step of the paper is one step of the archive** with the arc length `h √D`, for every estimate `s` of the score. -/
theorem step_eq (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (s : E → E) (z : Phase E) {B : Type*} (g : B → E → E) (b : B)
    (hg : ∀ y, g b y = (dim E - 1)⁻¹ • s y) :
    step h s (ofUnit z) = ofUnit (Sampler.run g ((DKD (h * √(dim E))).map fun m => (m, b)) z) := by
  have m : mid h (ofUnit z) = z.1 + (h * √(dim E) / 2) • (z.2 : E) := by
    simp only [mid, ofUnit, smul_smul]; congr 2; ring
  have t := (turn_eq hD h0 z.2 (s (mid h (ofUnit z)))).1
  have c : (h / 2) • √(dim E) • (KK ((h * √(dim E)) • (dim E - 1)⁻¹ • s (mid h (ofUnit z))) z.2 : E) =
      (h * √(dim E) / 2) • (KK ((h * √(dim E)) • (dim E - 1)⁻¹ • s (mid h (ofUnit z))) z.2 : E) := by
    rw [smul_smul]; congr 1; ring
  change (_, _) = _
  rw [show (ofUnit z).2 = √(dim E) • (z.2 : E) from rfl, t, c, m]
  simp only [DKD, List.map, Sampler.run, Sampler.act, ofUnit, hg]

/-- The refresh in the units of the archive, with `ν² = 2 γ_r h / D`. -/
theorem rescale_eq (hD : 2 ≤ Module.finrank ℝ E) (γr h : ℝ) (u : Dir E) (ξ : E) :
    rescale (√(dim E) • (u : E)) (√(dim E) • (u : E) + √(2 * γr * h) • ξ) =
      √(dim E) • (NoisyStep.nrm u ((u : E) + √(2 * γr * h / dim E) • ξ) : E) := by
  have r0 := root_pos hD
  have e : √(dim E) • (u : E) + √(2 * γr * h) • ξ = √(dim E) • ((u : E) + √(2 * γr * h / dim E) • ξ) := by
    rw [smul_add, smul_smul, sqrt_div' _ (dim_pos hD).le, mul_div_cancel₀ _ r0.ne']
  rw [e, rescale]
  by_cases w : (u : E) + √(2 * γr * h / dim E) • ξ = 0
  · rw [w, smul_zero, ite_eq_left rfl]; simp [NoisyStep.nrm]
  · rw [ite_eq_right (smul_ne_zero r0.ne' w), NoisyStep.nrm_coe w, norm_smul, Real.norm_of_nonneg r0.le, smul_smul, smul_smul]
    congr 1
    have := norm_ne_zero_iff.mpr w
    field_simp

/-- **One pass with normal errors is one step of the archive** with the refresh `ν² = 2 γ_r h / D`. -/
theorem pass_eq (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (γr σ : ℝ) (s : E → E) (z : Phase E) (ω : E × E) :
    pass h γr (noisy s σ) (ofUnit z) ω = ofUnit (GelPrRay.rayP s h σ √(2 * γr * h / dim E) z ω) := by
  have e := step_eq hD h0 (noisy s σ ω.1) z (fun (ζ : E) (y : E) => (dim E - 1)⁻¹ • (s y + σ • ζ)) ω.1 fun _ => rfl
  rw [pass, e]
  change (_, _) = _
  rw [show (ofUnit (Sampler.run (fun (ζ : E) (y : E) => (dim E - 1)⁻¹ • (s y + σ • ζ)) ((DKD (h * √(dim E))).map fun m => (m, ω.1)) z)).2 =
    √(dim E) • ((GelRay.ray s h σ z ω.1).2 : E) from rfl, rescale_eq hD]
  rfl

/-- **One pass on the standard normal target is one step of the archive** for the state `(X, u) = (x/√D, v/√D)`. The error has the form
`σ K ζ` with a matrix `K`. -/
theorem pass_scaled (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (γr σ : ℝ) (K : E → E) (z : Phase E) (ω : E × E) :
    pass h γr (fun ζ y => -y + σ • K ζ) (ofScaled z) ω =
      ofScaled (NoisyStep.step h σ √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E) z (K ω.1, ω.2)) := by
  have r0 := root_pos hD
  have d1 : 0 < dim E - 1 := by linarith [one_lt_dim hD]
  have m : mid h (ofScaled z) = √(dim E) • NoisyStep.mid h z.1 z.2 := by
    simp only [mid, ofScaled, NoisyStep.mid, smul_add, smul_smul]; congr 2; ring
  have w : (h * √(dim E)) • (dim E - 1)⁻¹ • (-mid h (ofScaled z) + σ • K ω.1) =
      (dim E / (dim E - 1) * h) • (-NoisyStep.mid h z.1 z.2 + (σ / √(dim E)) • K ω.1) := by
    have q : dim E = √(dim E) * √(dim E) := (mul_self_sqrt (dim_pos hD).le).symm
    have a1 : h * √(dim E) * (dim E - 1)⁻¹ * √(dim E) = dim E / (dim E - 1) * h := by
      nth_rewrite 4 [q]; field_simp
    have a2 : h * √(dim E) * (dim E - 1)⁻¹ * σ = dim E / (dim E - 1) * h * (σ / √(dim E)) := by
      rw [← a1]; field_simp
    rw [m, smul_add, smul_add, smul_add, ← smul_neg, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, a1, a2]
  have t : turn h (ofScaled z).2 (-mid h (ofScaled z) + σ • K ω.1) =
      √(dim E) • (NoisyStep.dirK h σ √(dim E) (dim E / (dim E - 1)) z.1 z.2 (K ω.1) : E) := by
    rw [show (ofScaled z).2 = √(dim E) • (z.2 : E) from rfl, (turn_eq hD h0 z.2 _).1, w]; rfl
  have p : mid h (ofScaled z) + (h / 2) • turn h (ofScaled z).2 (-mid h (ofScaled z) + σ • K ω.1) =
      √(dim E) • (NoisyStep.mid h z.1 z.2 + (h / 2) • (NoisyStep.dirK h σ √(dim E) (dim E / (dim E - 1)) z.1 z.2 (K ω.1) : E)) := by
    rw [t, m, smul_add, smul_smul, smul_smul, mul_comm (h / 2)]
  change (mid h (ofScaled z) + (h / 2) • turn h (ofScaled z).2 (-mid h (ofScaled z) + σ • K ω.1),
    rescale (turn h (ofScaled z).2 (-mid h (ofScaled z) + σ • K ω.1))
      (turn h (ofScaled z).2 (-mid h (ofScaled z) + σ • K ω.1) + √(2 * γr * h) • ω.2)) = _
  rw [p, t, rescale_eq hD]
  rfl

/-- Two chains whose steps correspond to each other have corresponding paths. -/
theorem path_map {S S' Ω : Type*} {F : S → Ω → S} {F' : S' → Ω → S'} {J : S' → S} (H : ∀ z ω, F (J z) ω = J (F' z ω)) (z : S')
    (ω : ℕ → Ω) (k : ℕ) : path F (J z) ω k = J (GrowRuns.run F' z ω k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [path, ih, H]; rfl

theorem path_eq {S Ω : Type*} (F : S → Ω → S) (z : S) (ω : ℕ → Ω) (k : ℕ) : path F z ω k = GrowRuns.run F z ω k :=
  path_map (F := F) (F' := F) (J := id) (fun _ _ => rfl) z ω k

theorem cod_eq (hD : 2 ≤ Module.finrank ℝ E) : (Sampler.cod E : ℝ) = dim E - 1 := by
  rw [Sampler.cod, Nat.cast_sub (by omega), Nat.cast_one]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem uniformVelocity_eq : uniformVelocity E = (Sampler.unif E).map fun u : Dir E => √(dim E) • (u : E) := rfl

/-- The target of the paper is the normalized distribution of the archive. -/
theorem target_eq (L : E → ℝ) : target L =
    ENNReal.ofReal (∫ x, exp (-L x))⁻¹ • (volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x)) := by
  rw [target, Measure.tilted, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (integral_nonneg fun _ => (exp_pos _).le)), div_eq_inv_mul]

/-- The state of the archive that belongs to a state with the speed `√D`. -/
noncomputable def toUnit (e : Dir E) (z : State E) : Phase E := (z.1, ProductStart.dir e z.2)

theorem ofUnit_toUnit (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) {z : State E} (hz : ‖z.2‖ = √(dim E)) : ofUnit (toUnit e z) = z := by
  have n0 : z.2 ≠ 0 := norm_ne_zero_iff.mp (hz ▸ (root_pos hD).ne')
  refine Prod.ext rfl ?_
  change √(dim E) • (ProductStart.dir e z.2 : E) = z.2
  rw [ProductStart.dir_of e n0, hz, smul_smul, mul_inv_cancel₀ (root_pos hD).ne', one_smul]

theorem toUnit_ofUnit (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) (z : Phase E) : toUnit e (ofUnit z) = z := by
  have r0 := root_pos hD
  have n1 : ‖(ofUnit z).2‖ = √(dim E) := by
    rw [ofUnit, norm_smul, Sampler.norm_dir, mul_one, Real.norm_of_nonneg r0.le]
  have n0 : (ofUnit z).2 ≠ 0 := norm_ne_zero_iff.mp (n1 ▸ r0.ne')
  refine Prod.ext rfl (Subtype.ext ?_)
  change (ProductStart.dir e (ofUnit z).2 : E) = z.2
  rw [ProductStart.dir_of e n0, n1, ofUnit, smul_smul, inv_mul_cancel₀ r0.ne', one_smul]

theorem toUnit_meas (e : Dir E) : Measurable (toUnit e : State E → Phase E) :=
  measurable_fst.prodMk ((ProductStart.dir_meas e).comp measurable_snd)

theorem ofUnit_meas : Measurable (ofUnit : Phase E → State E) := by unfold ofUnit; fun_prop

theorem ofScaled_meas : Measurable (ofScaled : Phase E → State E) := by unfold ofScaled; fun_prop

theorem ofUnit_emb (hD : 2 ≤ Module.finrank ℝ E) : MeasurableEmbedding (ofUnit : Phase E → State E) := by
  refine ofUnit_meas.measurableEmbedding fun z w e => ?_
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  exact Prod.ext e1 (Subtype.ext (smul_right_injective E (root_pos hD).ne' e2))

theorem ofScaled_emb (hD : 2 ≤ Module.finrank ℝ E) : MeasurableEmbedding (ofScaled : Phase E → State E) := by
  refine ofScaled_meas.measurableEmbedding fun z w e => ?_
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  exact Prod.ext (smul_right_injective E (root_pos hD).ne' e1) (Subtype.ext (smul_right_injective E (root_pos hD).ne' e2))

theorem speed_ofUnit (z : Phase E) : ‖(ofUnit z).2‖ = √(dim E) := by
  rw [ofUnit, norm_smul, Sampler.norm_dir, mul_one, Real.norm_of_nonneg (sqrt_nonneg _)]

theorem speed_ofScaled (z : Phase E) : ‖(ofScaled z).2‖ = √(dim E) := by
  rw [ofScaled, norm_smul, Sampler.norm_dir, mul_one, Real.norm_of_nonneg (sqrt_nonneg _)]

theorem range_ofUnit (hD : 2 ≤ Module.finrank ℝ E) {z : State E} (hz : ‖z.2‖ = √(dim E)) : z ∈ Set.range (ofUnit : Phase E → State E) := by
  have r0 := root_pos hD
  refine ⟨(z.1, ⟨(√(dim E))⁻¹ • z.2, ?_⟩), ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, hz, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_cancel₀ r0.ne']
  · refine Prod.ext rfl ?_
    change √(dim E) • (√(dim E))⁻¹ • z.2 = z.2
    rw [smul_smul, mul_inv_cancel₀ r0.ne', one_smul]

theorem range_ofScaled (hD : 2 ≤ Module.finrank ℝ E) {z : State E} (hz : ‖z.2‖ = √(dim E)) :
    z ∈ Set.range (ofScaled : Phase E → State E) := by
  have r0 := root_pos hD
  obtain ⟨w, hw⟩ := range_ofUnit hD hz
  refine ⟨((√(dim E))⁻¹ • w.1, w.2), ?_⟩
  rw [← hw]
  refine Prod.ext ?_ rfl
  change √(dim E) • (√(dim E))⁻¹ • w.1 = w.1
  rw [smul_smul, mul_inv_cancel₀ r0.ne', one_smul]

/-- **Stationary distributions in the units of the archive.** If the step `F` of the paper is the step `F'` of the archive after the change of
units `J`, the stationary distributions of `F` are the images of the stationary distributions of `F'`. -/
theorem stationary_iff {Ω : Type*} [MeasurableSpace Ω] {F : State E → Ω → State E} {F' : Phase E → Ω → Phase E} {J : Phase E → State E}
    (hJ : MeasurableEmbedding J) (sp : ∀ z, ‖(J z).2‖ = √(dim E)) (rg : ∀ z : State E, ‖z.2‖ = √(dim E) → z ∈ Set.range J)
    (mF' : Measurable fun q : Phase E × Ω => F' q.1 q.2) (mF : Measurable fun q : State E × Ω => F q.1 q.2)
    (H : ∀ z ω, F (J z) ω = J (F' z ω)) {ρ : Measure Ω} [IsProbabilityMeasure ρ] {μ : Measure (State E)} :
    StationaryLaw F ρ μ ↔ ∃ μ' : Measure (Phase E), IsProbabilityMeasure μ' ∧ (μ'.prod ρ).map (fun q => F' q.1 q.2) = μ' ∧ μ = μ'.map J := by
  have key : ∀ μ' : Measure (Phase E), IsProbabilityMeasure μ' →
      ((μ'.map J).prod ρ).map (fun q => F q.1 q.2) = ((μ'.prod ρ).map fun q => F' q.1 q.2).map J := fun μ' _ => by
    have e : (μ'.map J).prod ρ = (μ'.prod ρ).map (Prod.map J id) := by
      rw [← Measure.map_prod_map _ _ hJ.measurable measurable_id, Measure.map_id]
    rw [e, Measure.map_map mF (hJ.measurable.prodMap measurable_id), Measure.map_map hJ.measurable mF']
    exact congrArg (fun f => (μ'.prod ρ).map f) (funext fun q => H q.1 q.2)
  constructor
  · rintro ⟨⟨pr, st⟩, spd⟩
    have back : (μ.comap J).map J = μ := by
      rw [hJ.map_comap]
      refine Measure.restrict_eq_self_of_ae_mem ?_
      filter_upwards [spd] with z hz using rg z hz
    have p' : IsProbabilityMeasure (μ.comap J) := by
      refine (Measure.isProbabilityMeasure_map_iff hJ.measurable.aemeasurable).mp ?_
      rw [back]; exact pr
    refine ⟨μ.comap J, p', ?_, back.symm⟩
    have k := key (μ.comap J) p'
    rw [back, st] at k
    nth_rewrite 2 [k]
    rw [hJ.comap_map]
  · rintro ⟨μ', p', st, rfl⟩
    refine ⟨⟨(Measure.isProbabilityMeasure_map_iff hJ.measurable.aemeasurable).mpr p', ?_⟩, ?_⟩
    · rw [key μ' p', st]
    · exact (ae_map_iff hJ.measurable.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)).mpr (.of_forall sp)

/-- A product distribution in the units of the paper. -/
theorem prod_ofUnit (τ : Measure E) [SFinite τ] (ν : Measure (Dir E)) [SFinite ν] :
    τ.prod (ν.map fun u : Dir E => √(dim E) • (u : E)) = (τ.prod ν).map ofUnit := by
  have m : Measurable fun u : Dir E => √(dim E) • (u : E) := by fun_prop
  have h := Measure.map_prod_map τ ν measurable_id m
  rw [Measure.map_id] at h
  exact h

instance (L : E → ℝ) : SFinite (target L) := by unfold target; infer_instance

/-- The distribution in Proposition 1(i) in the units of the archive. -/
theorem equilibrium_eq [Nontrivial E] (L : E → ℝ) : equilibrium L =
    (ENNReal.ofReal (∫ x, exp (-L x))⁻¹ • Sampler.rho L).map ofUnit := by
  rw [equilibrium, uniformVelocity_eq, prod_ofUnit, target_eq, Measure.prod_smul_left]
  rfl

/-- The distribution of a run in the units of the archive. -/
theorem runLaw_map {S S' Ω : Type*} [MeasurableSpace S] [MeasurableSpace S'] [MeasurableSpace Ω] {J : S' → S} (hJ : Measurable J)
    (start : Measure S') [SFinite start] (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
    runLaw (start.map J) ρ = (runLaw start ρ).map (Prod.map J id) := by
  rw [runLaw, runLaw, ← Measure.map_prod_map _ _ hJ measurable_id, Measure.map_id]

/-! ### Measurability -/

section Meas

variable {B : Type*} [MeasurableSpace B]

theorem Z_meas (h : ℝ) : Measurable fun p : E × E => Z h p.1 p.2 := by unfold Z delta cosine; fun_prop

theorem turn_meas (h : ℝ) : Measurable fun p : E × E => turn h p.1 p.2 := by unfold turn Z delta cosine; fun_prop

theorem mid_meas (h : ℝ) : Measurable fun z : State E => mid h z := by unfold mid; fun_prop

theorem step_meas (h : ℝ) {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2) :
    Measurable fun q : State E × B => step h (s q.2) q.1 := by
  have m1 : Measurable fun q : State E × B => mid h q.1 := (mid_meas h).comp measurable_fst
  have m0 : Measurable fun q : State E × B => s q.2 (mid h q.1) := hs.comp (measurable_snd.prodMk m1)
  have m3 : Measurable fun q : State E × B => (q.1.2, s q.2 (mid h q.1)) := (measurable_snd.comp measurable_fst).prodMk m0
  have m2 : Measurable fun q : State E × B => turn h q.1.2 (s q.2 (mid h q.1)) := by
    have := (turn_meas h).comp m3
    exact this
  have m4 : Measurable fun q : State E × B => mid h q.1 + (h / 2) • turn h q.1.2 (s q.2 (mid h q.1)) := m1.add (m2.const_smul (h / 2))
  unfold step
  exact m4.prodMk m2

theorem rescale_meas : Measurable fun p : E × E => rescale p.1 p.2 := by
  unfold rescale
  exact Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_fst (by fun_prop)

theorem refresh_meas (γr h : ℝ) : Measurable fun q : State E × E => refresh γr h q.1 q.2 :=
  (measurable_fst.comp measurable_fst).prodMk (rescale_meas.comp (by fun_prop : Measurable fun q : State E × E =>
    (q.1.2, q.1.2 + √(2 * γr * h) • q.2)))

theorem fullRefresh_meas : Measurable fun q : State E × E => fullRefresh q.1 q.2 :=
  (measurable_fst.comp measurable_fst).prodMk (rescale_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem pass_meas (h γr : ℝ) {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2) :
    Measurable fun q : State E × (B × E) => pass h γr s q.1 q.2 :=
  (refresh_meas γr h).comp (((step_meas h hs).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd))

theorem noisy_meas {s : E → E} (hs : Measurable s) (σ : ℝ) : Measurable fun p : E × E => noisy s σ p.1 p.2 := by
  unfold noisy; fun_prop

/-- The states of a chain are measurable functions of the start and of the random numbers. -/
theorem path_meas {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {F : S → Ω → S} (hF : Measurable fun q : S × Ω => F q.1 q.2)
    (k : ℕ) : Measurable fun q : S × (ℕ → Ω) => path F q.1 q.2 k := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih => exact hF.comp (ih.prodMk ((measurable_pi_apply k).comp measurable_snd))

end Meas

/-- The full refresh draws a velocity with a uniform direction. -/
theorem fullRefresh_law (hD : 2 ≤ Module.finrank ℝ E) (v : E) : (stdGaussian E).map (fun ξ => rescale v ξ) = uniformVelocity E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  have m : Measurable fun u : Dir E => √(dim E) • (u : E) := by fun_prop
  rw [uniformVelocity_eq, ← ProductStart.dir_law e, Measure.map_map m (ProductStart.dir_meas e)]
  refine Measure.map_congr ?_
  have h0 : ∀ᵐ ξ ∂stdGaussian E, ξ ≠ 0 := by
    rw [← GaussianStart.withDensity_L0]
    exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne (volume : Measure E) 0)
  filter_upwards [h0] with ξ hξ
  rw [rescale, ite_eq_right hξ, Function.comp_apply, ProductStart.dir_of e hξ, smul_smul, div_eq_mul_inv]

end Bridge

end RTS.Paper.RayTracer
