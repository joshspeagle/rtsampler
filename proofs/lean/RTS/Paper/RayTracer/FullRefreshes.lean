import RTS.Paper.RayTracer.Endpoints
import RTS.Paper.RayTracer.RefreshCorrelations
import RTS.Paper.RayTracer.Refreshes
import RTS.Dynamics.LinearLangevin.CostAtEveryRefreshTime

/-!
# Full refreshes (`prop:s-full-refreshes`, a statement of the Online Supplement)

The paper says after Proposition 6 that for small `γ_n` full refreshes at tuned trajectory lengths can be more efficient than partial ones on isotropic normal
targets. The Online Supplement states the comparison in its section on refreshes:

> **Proposition (Full refreshes).** Let `π = N(0, I)`, let the errors be Gaussian with `σ² = σ₁²/B`, and let `D → ∞` and then `h → 0` at a fixed
> `γ_n > 0`, where `γ_n < 2` in (i) to (iii).
>
> (i) Full refreshes after the time `ϑ₀(γ_n) = (π/2 + arcsin(γ_n/2)) / √(1 - γ_n²/4)` make the values of `x₁` at successive refreshes independent.
>
> (ii) The positions at the refreshes then cost `½ ϑ₀(γ_n) σ₁²/γ_n` gradients per effective sample.
>
> (iii) For `γ_n < 1` this is less than the cost `σ₁²/γ_n` with the best partial refresh exactly if `γ_n < γ_c`. The best partial refresh always costs less than
> `4/π ≈ 1.273` times as much as these full refreshes.
>
> (iv) Consider `x₁` and `x₁²` at full refreshes after any time `ϑ > 0`, in the limit
> `x^{(j+1)} = 𝒞(ϑ) x^{(j)} + (1 - 𝒞(ϑ)²)^{1/2} ξ_j`. Both autocorrelation times are finite, and the larger of the two costs per
> effective sample is
> `(σ₁²/(2γ_n)) ϑ max{(1 + 𝒞(ϑ))/(1 - 𝒞(ϑ)), (1 + 𝒞(ϑ)²)/(1 - 𝒞(ϑ)²)}`. For `γ_n ≤ 1` it has its only minimum at `ϑ = ϑ₀(γ_n)`.
> For `γ_n < 2` the time `ϑ₀ = ϑ₀(γ_n)` is the best one if and only if `e^{γ_n ϑ₀/2} ≤ 2ϑ₀`, and it is then the only best one.
> For every `γ_n > 0` there is a time at which full refreshes cost less than the best partial refresh if and only if
> `γ_n < γ_c`.

Here `γ_c` is the number with `ϑ₀(γ_c) = 2`, which is `0.638` to three digits, and `𝒞` solves `𝒞'' + γ_n 𝒞' + 𝒞 = 0` with
`𝒞(0) = 1` and `𝒞'(0) = 0`.

**Where to look.** `firstZero` is `ϑ₀`, `Oscillator γ_n 𝒞` is the equation for `𝒞`, `refreshStep` is a step of the limit chain
in (iv), `refreshCost` is the larger cost in (iv), and `full_refreshes` is the statement. The cost with partial refreshes is in
`Refreshes.lean`. By `autocorrelations_converge` the autocorrelations of the ray tracer at the refreshes converge to those of
the limit chain. `every_refresh_time` is the bound `π/4` of `sec:f-full` for the cost at every refresh time.

**Proof of (iv).** At a time `ϑ > ϑ₀` the second fraction is at least one. For `ϑ < ϑ₀` let `s = ϑ₀ - ϑ`, `a = γ_n/2` and
`ω² = 1 - a²`. The cost of `x₁` is higher than the cost at `ϑ₀` if and only if `(2ϑ₀ - s) sin(ω s)/(ω s) > e^{a (ϑ₀ - s)}`
(`FirstZero.gap_eq`). The logarithm of the left side is strictly concave in `s`, and the logarithm of the right side is linear.
Both sides are equal at `s = ϑ₀`, and at `s = 0` they are `2ϑ₀` and `e^{a ϑ₀}`. For `γ_n ≥ 1` the cost of `x₁` is at least `σ₁²`
by the Cauchy-Schwarz inequality (`CostAtEveryRefreshTime.one_le_cost`).

**Notation.** `E` is `ℝ^D`, and `Module.finrank ℝ E` is `D`. A trajectory of `K` steps with a full refresh at its start and without partial refreshes is
`trajectory true h 0 ŝ K`, and `noisy (fun y => -y) σ` is the score of `N(0, I)` with the errors `σ ζ`. A coordinate `x₁` is `⟪e, x⟫` with a vector `e` of length
one. `⌊a⌋₊` is the number `a ≥ 0` rounded down.

**Differences from the text.**
* A trajectory has a whole number of steps, namely `ϑ₀(γ_n)/h` rounded down.
* "`D → ∞` and then `h → 0`" is written out in (i) with distributions `ρ j`, which are the limits for `D → ∞` at a step `h j`. In (ii) the number of gradients does
  not depend on `D`, and its distance from the limit is at most `h σ₁²/(2γ_n)`.
* "`0.638` to three digits" means that the number lies between `0.6375` and `0.6385`.
* For `γ_n ≥ 1` the best partial refresh is none, by Proposition 6(i). The last sentence of (iii) therefore contains the cost `σ₁²/min{1, γ_n}`.
* The theorem also says that the stationary distributions exist.
* Costs are divided by `σ₁²`. In (iv) the autocorrelation times are those of the limit chain. The autocorrelations of the ray
  tracer converge at every lag, and it is not proved that their sums over all lags converge.

**The conditions can hold.** They are conditions on numbers, for example `σ₁ = √(2 γ_n B/h)`, and the theorem gives the
stationary distributions. The equation for `𝒞` is solved by the function `Langevin.C γ_n` of the library (`oscillator_exists`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.RayTracer

/-! ### Definitions for the statement -/

/-- **The time** `ϑ₀(γ_n) = (π/2 + arcsin(γ_n/2)) / √(1 - γ_n²/4)` after which the velocity is refreshed. -/
noncomputable def firstZero (γn : ℝ) : ℝ := (Real.pi / 2 + Real.arcsin (γn / 2)) / √(1 - γn ^ 2 / 4)

/-- **The equation** `𝒞'' + γ_n 𝒞' + 𝒞 = 0` with `𝒞(0) = 1` and `𝒞'(0) = 0`, written as a system for `𝒞` and `𝒞'`. -/
def Oscillator (γn : ℝ) (c : ℝ → ℝ) : Prop :=
  ∃ c' : ℝ → ℝ, (∀ t, HasDerivAt c (c' t) t) ∧ (∀ t, HasDerivAt c' (-γn * c' t - c t) t) ∧ c 0 = 1 ∧ c' 0 = 0

/-- **The limit chain** `x' = r x + √(1 - r²) ξ` of `x₁` at the refreshes, where `r` is the correlation `𝒞(ϑ)`. -/
noncomputable def refreshStep (r x ξ : ℝ) : ℝ := r * x + √(1 - r ^ 2) * ξ

/-- **The cost of a draw** of `x₁` or of `x₁²`, whichever is higher, divided by `σ₁²`. A unit of time costs `σ₁²/(2γ_n)`
gradients (`unit_cost`), a step of the limit chain takes the time `ϑ`, and its correlation is `r`. -/
noncomputable def refreshCost (γn ϑ r : ℝ) : ℝ :=
  1 / (2 * γn) * max (autocorrelationTime ϑ (refreshStep r) (gaussianReal 0 1) (gaussianReal 0 1) fun x => x)
    (autocorrelationTime ϑ (refreshStep r) (gaussianReal 0 1) (gaussianReal 0 1) fun x => x ^ 2)

/-! ### From the archive to these definitions -/

section Bridge

open DampingChoice (theta0)

theorem firstZero_eq (γn : ℝ) : firstZero γn = theta0 γn := by
  rw [firstZero, theta0, FirstZero.zero, Real.cos_arcsin]
  congr 3
  ring

theorem firstZero_pos {γn : ℝ} (gn : 0 < γn) (g2 : γn < 2) : 0 < firstZero γn := by
  have a : 0 ≤ Real.arcsin (γn / 2) := Real.arcsin_nonneg.mpr (by linarith)
  have b : 0 < 1 - γn ^ 2 / 4 := by nlinarith
  have := Real.pi_pos
  rw [firstZero]
  positivity

/-- The time `ϑ₀(γ_n)` is longer than a quarter turn. -/
theorem quarter_lt_firstZero {γn : ℝ} (gn : 0 < γn) (g2 : γn < 2) : Real.pi / 2 < firstZero γn := by
  rw [firstZero_eq, ← DampingChoice.theta0_zero]
  exact DampingChoice.theta0_strictMono ⟨le_rfl, two_pos⟩ ⟨gn.le, g2⟩ gn

/-- The time `ϑ₀(γ_n)` is longer than `γ_n` quarter turns. -/
theorem slope_lt_firstZero {γn : ℝ} (gn : 0 < γn) (g2 : γn < 2) : Real.pi / 2 * γn < firstZero γn := by
  have b : 0 < 1 - γn ^ 2 / 4 := by nlinarith
  have s2 := Real.sq_sqrt b.le
  have a : 0 < Real.arcsin (γn / 2) := Real.arcsin_pos.mpr (by linarith)
  have k : γn * √(1 - γn ^ 2 / 4) ≤ 1 := by nlinarith [sq_nonneg (γn / 2 - √(1 - γn ^ 2 / 4))]
  rw [firstZero, lt_div_iff₀ (Real.sqrt_pos.mpr b), mul_assoc]
  linarith [mul_le_mul_of_nonneg_left k (half_pos Real.pi_pos).le]

/-- **The number of gradients of a trajectory** with the duration `ϑ`. -/
theorem trajectory_cost {γn h σ₁ ϑ : ℝ} {B : ℕ} (gn : 0 < γn) (h0 : 0 < h) (s0 : 0 < σ₁) (hB : 0 < B) (hϑ : 0 ≤ ϑ)
    (e : noiseFriction (σ₁ / √B) h = γn) : |(⌊ϑ / h⌋₊ * B : ℝ) / σ₁ ^ 2 - 1 / 2 * ϑ / γn| ≤ h / (2 * γn) := by
  have u := unit_cost gn h0 hB e
  have s2 : 0 < σ₁ ^ 2 := by positivity
  have b : (B : ℝ) = h * (σ₁ ^ 2 / (2 * γn)) := by rw [← u]; field_simp
  have l1 : (⌊ϑ / h⌋₊ : ℝ) * h ≤ ϑ := by
    have := Nat.floor_le (div_nonneg hϑ h0.le)
    rwa [le_div_iff₀ h0] at this
  have l2 : ϑ < (⌊ϑ / h⌋₊ : ℝ) * h + h := by
    have := Nat.lt_floor_add_one (ϑ / h)
    rw [div_lt_iff₀ h0] at this
    linarith
  have r : (⌊ϑ / h⌋₊ * B : ℝ) / σ₁ ^ 2 - 1 / 2 * ϑ / γn = ((⌊ϑ / h⌋₊ : ℝ) * h - ϑ) / (2 * γn) := by
    rw [b]; field_simp
  rw [r, abs_div, abs_of_pos (by positivity : 0 < 2 * γn)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [abs_le]; constructor <;> linarith

/-- **The values of `x₁` at the refreshes** become independent, and the stationary distributions exist. -/
theorem independent_values {γn : ℝ} (gn : 0 < γn) (g2 : γn < 2) : ∃ h₀ : ℝ, 0 < h₀ ∧
    (∀ h σ : ℝ, 0 < h → h ≤ h₀ → 0 < σ → noiseFriction σ h = γn → ∃ D₀ : ℕ,
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], D₀ ≤ Module.finrank ℝ E →
        ∃ μ, StationaryLaw (trajectory true h 0 (noisy (fun y => -y) σ) ⌊firstZero γn / h⌋₊) (trajectoryDraws E) μ) ∧
    ∀ h σ : ℕ → ℝ, (∀ j, 0 < h j) → (∀ j, h j ≤ h₀) → Tendsto h atTop (𝓝 0) → (∀ j, 0 < σ j) → (∀ j, noiseFriction (σ j) (h j) = γn) →
      ∀ n : ℕ, ∃ ρ : ℕ → ProbabilityMeasure (Fin (n + 1) → ℝ),
        (∀ (j : ℕ) (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
            [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (e : ∀ i, E i) (μ : ∀ i, Measure (State (E i))) [∀ i, IsProbabilityMeasure (μ i)],
          Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop → (∀ i, ‖e i‖ = 1) →
          (∀ i, StationaryLaw (trajectory true (h j) 0 (noisy (fun y => -y) (σ j)) ⌊firstZero γn / h j⌋₊) (trajectoryDraws (E i)) (μ i)) →
            TendstoInDistribution
              (fun i q (m : Fin (n + 1)) => ⟪e i, (path (trajectory true (h j) 0 (noisy (fun y => -y) (σ j)) ⌊firstZero γn / h j⌋₊) q.1 q.2 (m + 1)).1⟫)
              atTop (fun y : Fin (n + 1) → ℝ => y) (fun i => runLaw (μ i) (trajectoryDraws (E i))) (ρ j : Measure (Fin (n + 1) → ℝ))) ∧
        Tendsto ρ atTop (𝓝 (ProbabilityMeasure.pi fun _ => ⟨gaussianReal 0 1, inferInstance⟩)) := by
  have ϑ0 := firstZero_pos gn g2
  have z : Langevin.C γn (firstZero γn) = 0 := by rw [firstZero_eq]; exact (DampingChoice.theta0_spec gn.le g2).1
  obtain ⟨Ω, _, P, B, _, hB⟩ := CoordBrownian.exists_good
  obtain ⟨h₁, h10, L⟩ := CoordRefreshedMain.langevin_refreshed gn ϑ0 le_rfl
  obtain ⟨h₂, h20, C₀, -, X⟩ := CoordRefreshHigh.high gn (half_pos ϑ0) ϑ0.le
  refine ⟨min h₁ (min h₂ (firstZero γn / 2)), lt_min h10 (lt_min h20 (half_pos ϑ0)), fun h σ h0 hh s0 e => ?_, fun h σ h0 hh hl s0 e n => ?_⟩
  · obtain ⟨R, -, -, -, X⟩ := X h σ h0 (hh.trans ((min_le_right _ _).trans (min_le_left _ _))) s0 (sq_of_friction e)
    obtain ⟨X, -⟩ := X Unit (fun _ => ⌊firstZero γn / h⌋₊) measurable_const
      (fun _ => CoordRefreshedMain.steps_lower h0 (hh.trans ((min_le_right _ _).trans (min_le_right _ _))) le_rfl)
      (fun _ => CoordRefreshedMain.steps_upper h0 ϑ0.le le_rfl) (Measure.dirac ())
    obtain ⟨D₀, X⟩ := X 1
    refine ⟨max 16 ⌈D₀ ^ 2⌉₊, fun E _ _ _ _ _ hD => ?_⟩
    have D16 : 16 ≤ Module.finrank ℝ E := (le_max_left _ _).trans hD
    have big : D₀ ≤ √(dim E) := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hD))
    have p := par_of (E := E) D16 h0 s0 (γr := 0) le_rfl (T := 0) (by ring)
    obtain ⟨ν, _, st⟩ := X E √(dim E) (dim E / (dim E - 1)) 1 (by simpa using p) CoordNoise.nrm_one big
    exact exists_stationary (by omega) h0 σ _ st
  · obtain ⟨ν, _, -, -, L⟩ := L h σ h0 (fun j => (hh j).trans (min_le_left _ _)) hl s0 (fun j => sq_of_friction (e j)) Unit (fun _ => firstZero γn)
      measurable_const (fun _ => le_rfl) (fun _ => le_rfl) (Measure.dirac ()) 1 (fun _ => 1) Ω P B hB
    obtain ⟨ρ, ρ1, ρ2⟩ := L 0 (Fin.elim0 : Fin 0 → ℝ) (fun q => q.elim0) n
    refine ⟨fun j => (ρ j).map endValues, fun j E _ _ _ _ _ e₁ μ _ hE he st => ?_, ?_⟩
    · have H := ρ1 j
      rw [show (fun q : Fin 0 => ⌊(Fin.elim0 : Fin 0 → ℝ) q / h j⌋₊) = (Fin.elim0 : Fin 0 → ℕ) from funext fun q => q.elim0] at H
      exact refreshed_high (h0 j) (s0 j) _ H he hE st
    · have t := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ρ2 endValues_cont
      refine t.trans_eq (congrArg 𝓝 (Subtype.ext ?_))
      exact limit_ends gn ϑ0.le z hB (by simp only [mul_one]; exact Real.sq_sqrt (by positivity)) (Fin.elim0 : Fin 0 → ℝ) ν n

/-! ### The cost at every refresh time -/

/-- The equation for `𝒞` has a solution. -/
theorem oscillator_exists (γn : ℝ) : Oscillator γn (Langevin.C γn) :=
  ⟨fun t => -Langevin.S γn t, Langevin.hasDerivAt_C γn, fun t => (Langevin.hasDerivAt_S γn t).fun_neg.congr_deriv (by ring),
    Langevin.C_zero γn, by simp [Langevin.S_zero]⟩

section Cost

variable {γn ϑ : ℝ} {c : ℝ → ℝ}

theorem Oscillator.eq (hc : Oscillator γn c) (gn : 0 < γn) (h : 0 ≤ ϑ) : c ϑ = Langevin.C γn ϑ :=
  let ⟨_, h1, h2, c0, c0'⟩ := hc
  oscillator_unique gn.le h1 h2 c0 c0' h

theorem Oscillator.abs_lt (hc : Oscillator γn c) (gn : 0 < γn) (h : 0 < ϑ) : |c ϑ| < 1 := by
  rw [hc.eq gn h.le, ← sq_lt_one_iff_abs_lt_one]; exact Langevin.C_sq_lt gn h

variable {r : ℝ}

theorem refreshStep_stationary (hr : |r| < 1) : Stationary (refreshStep r) (gaussianReal 0 1) (gaussianReal 0 1) := by
  refine ⟨inferInstance, ?_⟩
  have q := Real.sq_sqrt (by linarith [(sq_lt_one_iff_abs_lt_one r).mpr hr] : 0 ≤ 1 - r ^ 2)
  have h := (Reference.arStep_eq_iff (E := ℝ) (s := 1) hr (by rw [q]; ring) (gaussianReal 0 1)).mpr CoordRecords.gauss_line.symm
  rwa [Reference.arStep, show stdGaussian ℝ = gaussianReal 0 1 by rw [← CoordRecords.gauss_line, Reference.gauss]; simp] at h

/-- The autocorrelations of `x₁` and of `x₁²` in the limit chain are `r^k` and `r^{2k}`. -/
theorem refreshStep_autocorrelation (hr : |r| < 1) (k : ℕ) :
    autocorrelation (refreshStep r) (gaussianReal 0 1) (gaussianReal 0 1) (fun x => x) k = r ^ k ∧
      autocorrelation (refreshStep r) (gaussianReal 0 1) (gaussianReal 0 1) (fun x => x ^ 2) k = (r ^ 2) ^ k := by
  have q := (sq_lt_one_iff_abs_lt_one r).mpr hr
  have mF : Measurable fun p : ℝ × ℝ => refreshStep r p.1 p.2 := by unfold refreshStep; fun_prop
  have st : CoordPath.Stat (fun p : ℝ × ℝ => refreshStep r p.1 p.2) (gaussianReal 0 1) (gaussianReal 0 1) :=
    (refreshStep_stationary hr).step
  have hl : HasLaw (fun x : ℝ => x) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  have l1 : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by simp)
  have i1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := l1.integrable (by norm_num)
  have m1 : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  simp only [autocorrelation, path_run]
  refine ⟨corr_geometric (g := fun x => x) mF st measurable_id l1 (a := 0) (fun s => ?_) m1 (by simp) k,
    corr_geometric (g := fun x => x ^ 2) mF st (by fun_prop) (EnergyLaw.memLp_sq hl) (a := 1) (fun s => ?_)
      (EnergyLaw.mean_sq hl) (by rw [EnergyLaw.var_sq hl]; norm_num) k⟩
  · simp only [refreshStep, sub_zero]
    rw [integral_add (integrable_const _) (i1.const_mul _), integral_const_mul (√(1 - r ^ 2)), m1]; simp
  · have e : ∀ w, refreshStep r s w ^ 2 - 1 = r ^ 2 * s ^ 2 - 1 + (2 * (r * s) * √(1 - r ^ 2) * w + (1 - r ^ 2) * w ^ 2) :=
      fun w => by
        rw [refreshStep]; linear_combination w ^ 2 * Real.sq_sqrt (by linarith : 0 ≤ 1 - r ^ 2)
    simp only [e]
    rw [integral_add (integrable_const _) ((i1.const_mul _).fun_add (l1.integrable_sq.const_mul _)),
      integral_add (i1.const_mul _) (l1.integrable_sq.const_mul _), integral_const_mul, integral_const_mul, m1,
      EnergyLaw.mean_sq hl]
    simp only [integral_const, probReal_univ, one_smul]; ring

/-- **The autocorrelations of `x₁` and of `x₁²` at the refreshes converge to those of the limit chain**, for `D → ∞` and then
`h → 0`. The stationary distributions exist (`refresh_correlations`). -/
theorem autocorrelations_converge (gn : 0 < γn) (t0 : 0 < ϑ) (hc : Oscillator γn c) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h σ : ℝ, 0 < h → h ≤ h₁ → 0 < σ → noiseFriction σ h = γn → ∃ D₁ : ℕ,
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
        D₁ ≤ Module.finrank ℝ E →
          ∀ μ, StationaryLaw (trajectory true h 0 (noisy (fun y => -y) σ) ⌊ϑ / h⌋₊) (trajectoryDraws E) μ → ∀ e : E, ‖e‖ = 1 →
            ∀ g ∈ ({fun x => x, fun x => x ^ 2} : Set (ℝ → ℝ)),
              |autocorrelation (trajectory true h 0 (noisy (fun y => -y) σ) ⌊ϑ / h⌋₊) (trajectoryDraws E) μ
                  (fun z => g ⟪e, z.1⟫) j -
                autocorrelation (refreshStep (c ϑ)) (gaussianReal 0 1) (gaussianReal 0 1) g j| ≤ ε := by
  have r1 := hc.abs_lt gn t0
  obtain ⟨c', h1, h2, c0, c0'⟩ := hc
  obtain ⟨a1, a2⟩ := refreshStep_autocorrelation r1 j
  obtain ⟨h₁, h10, H⟩ := refresh_correlations gn t0 h1 h2 c0 c0' j hε
  refine ⟨h₁, h10, fun h σ h0 hh s0 e => (H h σ h0 hh s0 e).imp fun D₁ H E _ _ _ _ _ hD μ hμ e he g hg => ?_⟩
  obtain ⟨b1, b2⟩ := (H E hD).2 μ hμ e he
  rcases hg with rfl | rfl
  · rwa [a1]
  · rwa [a2, ← pow_mul]

/-- The autocorrelations of the limit chain have finite sums, and these give the formula for the cost. -/
theorem refreshCost_formula (gn : 0 < γn) (h : 0 < ϑ) (hr : |r| < 1) :
    (∀ g ∈ ({fun x => x, fun x => x ^ 2} : Set (ℝ → ℝ)),
      Summable fun k => |autocorrelation (refreshStep r) (gaussianReal 0 1) (gaussianReal 0 1) g k|) ∧
    refreshCost γn ϑ r = ϑ / (2 * γn) * max ((1 + r) / (1 - r)) ((1 + r ^ 2) / (1 - r ^ 2)) := by
  have q : |r ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg r)]; exact (sq_lt_one_iff_abs_lt_one r).mpr hr
  constructor
  · rintro g (rfl | rfl)
    · simp only [refreshStep_autocorrelation hr]; exact (summable_geometric_of_abs_lt_one hr).abs
    · simp only [refreshStep_autocorrelation hr]; exact (summable_geometric_of_abs_lt_one q).abs
  rw [mul_max_of_nonneg _ _ (by positivity), ← CostAtEveryRefreshTime.drawCost_eq _ _ hr,
    ← CostAtEveryRefreshTime.drawCost_eq _ _ q, refreshCost, mul_max_of_nonneg _ _ (by positivity)]
  simp only [autocorrelationTime, refreshStep_autocorrelation hr, CostAtEveryRefreshTime.drawCost]
  congr 1 <;> ring

/-- For `γ_n ≤ 1` the time `ϑ₀` lies between `1` and `3`, and the condition of (iv) holds. -/
theorem exp_le_firstZero (gn : 0 < γn) (g1 : γn ≤ 1) :
    Real.exp (γn * firstZero γn / 2) ≤ 2 * firstZero γn := by
  have lo : 1 < firstZero γn := by linarith [quarter_lt_firstZero gn (by linarith), Real.pi_gt_three]
  have hi : firstZero γn < 3 := by
    have a : Real.arcsin (γn / 2) ≤ Real.pi / 6 := by
      have := Real.pi_pos
      rw [Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, Real.sin_pi_div_six]
      linarith
    have b : (3 / 4 : ℝ) ≤ √(1 - γn ^ 2 / 4) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [firstZero, div_lt_iff₀ (by linarith)]
    linarith [Real.pi_lt_d2]
  -- `e^{y - 1} (2 - y) ≤ 1` for `y = ϑ₀/2`
  obtain ⟨y, hy⟩ : ∃ y, y = firstZero γn / 2 := ⟨_, rfl⟩
  have i := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 - y)) (Real.exp_pos (y - 1)).le
  rw [← Real.exp_add, show y - 1 + (1 - y) = 0 by ring, Real.exp_zero] at i
  refine (Real.exp_le_exp.mpr (by nlinarith : γn * firstZero γn / 2 ≤ 1 + (y - 1))).trans ?_
  rw [Real.exp_add, show firstZero γn = 2 * y by linarith]
  nlinarith [Real.exp_one_lt_three, Real.exp_pos (y - 1), mul_pos (by linarith : 0 < 2 * y - 1) (by linarith : 0 < 3 - 2 * y)]

/-- With `γ_n = 2 sin α` the correlation is the explicit one of `OscillatorFirstZero.lean`. -/
theorem oscillator_angle (hc : Oscillator γn c) (gn : 0 < γn) (g2 : γn < 2) : ∃ α, 0 ≤ α ∧ α < Real.pi / 2 ∧
    firstZero γn = FirstZero.zero α ∧ γn * firstZero γn / 2 = firstZero γn * Real.sin α ∧
      ∀ t, 0 ≤ t → c t = FirstZero.C α t := by
  obtain ⟨a0, a1⟩ := DampingChoice.angle_mem gn.le g2
  have s := DampingChoice.two_sin gn.le g2
  refine ⟨_, a0, a1, firstZero_eq γn, by linear_combination (-firstZero γn / 2) * s, fun t ht => ?_⟩
  rw [hc.eq gn ht, ← Langevin.explicit (FirstZero.cos_pos' a0 a1).ne' t, s]

/-- At the time `ϑ₀` the cost is the one of (ii). -/
theorem refreshCost_firstZero (hc : Oscillator γn c) (gn : 0 < γn) (g2 : γn < 2) :
    refreshCost γn (firstZero γn) (c (firstZero γn)) = 1 / 2 * firstZero γn / γn := by
  have z : c (firstZero γn) = 0 := by
    rw [hc.eq gn (firstZero_pos gn g2).le, firstZero_eq]; exact (DampingChoice.theta0_spec gn.le g2).1
  rw [z, (refreshCost_formula gn (firstZero_pos gn g2) (by simp)).2]
  simp only [zero_pow two_ne_zero, add_zero, sub_zero, div_one, max_self, mul_one]
  ring

/-- If `e^{γ_n ϑ₀/2} ≤ 2 ϑ₀`, every time other than `ϑ₀` has a higher cost. -/
theorem lt_refreshCost (hc : Oscillator γn c) (gn : 0 < γn) (g2 : γn < 2)
    (hz : Real.exp (γn * firstZero γn / 2) ≤ 2 * firstZero γn) (h : 0 < ϑ) (ne : ϑ ≠ firstZero γn) :
    1 / 2 * firstZero γn / γn < refreshCost γn ϑ (c ϑ) := by
  obtain ⟨α, a0, a1, ez, ex, eC⟩ := oscillator_angle hc gn g2
  have r1 := hc.abs_lt gn h
  have l1 := (abs_lt.mp r1).2
  rw [(refreshCost_formula gn h r1).2, show 1 / 2 * firstZero γn / γn = firstZero γn / (2 * γn) by ring, div_mul_eq_mul_div]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  rcases ne.lt_or_gt with l | l
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) h.le)
    have b := FirstZero.before a0 a1 ez (by rwa [ex] at hz) h l
    rw [← eC ϑ h.le] at b
    rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]
    linarith
  · refine lt_of_lt_of_le l (le_trans (le_mul_of_one_le_right h.le ?_) (mul_le_mul_of_nonneg_left (le_max_right _ _) h.le))
    rw [one_le_div (by linarith [(sq_lt_one_iff_abs_lt_one _).mpr r1])]
    linarith [sq_nonneg (c ϑ)]

/-- If `e^{γ_n ϑ₀/2} > 2 ϑ₀`, a time shorter than `ϑ₀` has a lower cost. -/
theorem exists_refreshCost_lt (hc : Oscillator γn c) (gn : 0 < γn) (g2 : γn < 2)
    (hz : 2 * firstZero γn < Real.exp (γn * firstZero γn / 2)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ < firstZero γn ∧ refreshCost γn ϑ (c ϑ) < 1 / 2 * firstZero γn / γn := by
  obtain ⟨α, a0, a1, ez, ex, eC⟩ := oscillator_angle hc gn g2
  obtain ⟨ϑ, h, l, b⟩ := FirstZero.before_fails a0 a1 ez (by rwa [ex] at hz)
  have r0 := (FirstZero.first_zero a0 a1).2 ϑ h.le (by rwa [← ez])
  rw [← eC ϑ h.le] at b r0
  have r1 := hc.abs_lt gn h
  have l1 : 0 < 1 - c ϑ := by linarith [(abs_lt.mp r1).2]
  have m : (1 + c ϑ ^ 2) / (1 - c ϑ ^ 2) ≤ (1 + c ϑ) / (1 - c ϑ) := by
    have : c ϑ ^ 2 ≤ c ϑ := by nlinarith
    gcongr
  refine ⟨ϑ, h, l, ?_⟩
  rw [(refreshCost_formula gn h r1).2, max_eq_left m,
    show 1 / 2 * firstZero γn / γn = firstZero γn / (2 * γn) by ring, div_mul_eq_mul_div]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  rw [← mul_div_assoc, div_lt_iff₀ l1]
  linarith

/-- **Every refresh time.** At every friction and every refresh time the cost is more than `π/4` times the cost `1/min{1, γ_n}`
with the best partial refresh (`refreshes`), and for `γ_n ≥ 1` it is at least this cost. -/
theorem every_refresh_time (hc : Oscillator γn c) (gn : 0 < γn) (h : 0 < ϑ) :
    Real.pi / 4 * (1 / min 1 γn) < refreshCost γn ϑ (c ϑ) ∧ (1 ≤ γn → 1 / min 1 γn ≤ refreshCost γn ϑ (c ϑ)) := by
  have r1 := hc.abs_lt gn h
  have strong : 1 ≤ refreshCost γn ϑ (c ϑ) := by
    have f := CostAtEveryRefreshTime.one_le_cost gn h
    rw [← hc.eq gn h.le] at f
    rw [(refreshCost_formula gn h r1).2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos (by linarith) (by linarith [(abs_lt.mp r1).2]))]
    linarith
  rcases le_or_gt 1 γn with g1 | g1
  · rw [min_eq_left g1, div_one]
    exact ⟨by linarith [Real.pi_lt_four], fun _ => strong⟩
  refine ⟨?_, fun g => absurd g g1.not_ge⟩
  have g2 : γn < 2 := by linarith
  have l : 1 / 2 * firstZero γn / γn ≤ refreshCost γn ϑ (c ϑ) := by
    rcases eq_or_ne ϑ (firstZero γn) with e | e
    · rw [e, refreshCost_firstZero hc gn g2]
    · exact (lt_refreshCost hc gn g2 (exp_le_firstZero gn g1.le) h e).le
  refine lt_of_lt_of_le ?_ l
  rw [min_eq_right g1.le, mul_one_div]
  refine div_lt_div_of_pos_right ?_ gn
  linarith [quarter_lt_firstZero gn g2]

/-- Full refreshes at some time cost less than the best partial refresh if and only if `γ_n < 1` and the time `ϑ₀` is such a
time. -/
theorem beats_partial_iff (hc : Oscillator γn c) (gn : 0 < γn) :
    (∃ ϑ : ℝ, 0 < ϑ ∧ refreshCost γn ϑ (c ϑ) < 1 / min 1 γn) ↔ γn < 1 ∧ 1 / 2 * firstZero γn / γn < 1 / γn := by
  constructor
  · rintro ⟨ϑ, h, k⟩
    have g1 : γn < 1 := lt_of_not_ge fun g => absurd k (not_lt.mpr ((every_refresh_time hc gn h).2 g))
    rw [min_eq_right g1.le] at k
    refine ⟨g1, ?_⟩
    rcases eq_or_ne ϑ (firstZero γn) with e | e
    · rwa [e, refreshCost_firstZero hc gn (by linarith)] at k
    · exact (lt_refreshCost hc gn (by linarith) (exp_le_firstZero gn g1.le) h e).trans k
  · rintro ⟨g1, k⟩
    exact ⟨_, firstZero_pos gn (by linarith), by rwa [refreshCost_firstZero hc gn (by linarith), min_eq_right g1.le]⟩

end Cost

end Bridge

/-! ### The statement -/

/-- **Full refreshes** after the time `ϑ₀(γ_n)` in (i) to (iii), and after any time in (iv). -/
theorem full_refreshes :
    (∀ γn : ℝ, 0 < γn → γn < 2 →
      -- (i) Take trajectories of the duration `ϑ₀(γ_n)` that start with a full refresh.
      (∃ h₀ : ℝ, 0 < h₀ ∧
        -- For every step `h ≤ h₀` there are stationary distributions in all large dimensions.
        (∀ h σ : ℝ, 0 < h → h ≤ h₀ → 0 < σ → noiseFriction σ h = γn → ∃ D₀ : ℕ,
          ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
            D₀ ≤ Module.finrank ℝ E →
              ∃ μ, StationaryLaw (trajectory true h 0 (noisy (fun y => -y) σ) ⌊firstZero γn / h⌋₊) (trajectoryDraws E) μ) ∧
        -- Let `h j → 0` be step sizes at the fixed `γ_n`.
        ∀ h σ : ℕ → ℝ, (∀ j, 0 < h j) → (∀ j, h j ≤ h₀) → Tendsto h atTop (𝓝 0) → (∀ j, 0 < σ j) → (∀ j, noiseFriction (σ j) (h j) = γn) →
          ∀ n : ℕ, ∃ ρ : ℕ → ProbabilityMeasure (Fin (n + 1) → ℝ),
            -- For `D → ∞` at the step `h j` the values of `x₁` after the trajectories `1, …, n + 1` converge in distribution to `ρ j` for stationary chains,
            (∀ (j : ℕ) (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
                [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (e : ∀ i, E i) (μ : ∀ i, Measure (State (E i))) [∀ i, IsProbabilityMeasure (μ i)],
              Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop → (∀ i, ‖e i‖ = 1) →
              (∀ i, StationaryLaw (trajectory true (h j) 0 (noisy (fun y => -y) (σ j)) ⌊firstZero γn / h j⌋₊) (trajectoryDraws (E i)) (μ i)) →
                TendstoInDistribution
                  (fun i q (m : Fin (n + 1)) => ⟪e i, (path (trajectory true (h j) 0 (noisy (fun y => -y) (σ j)) ⌊firstZero γn / h j⌋₊) q.1 q.2 (m + 1)).1⟫)
                  atTop (fun y : Fin (n + 1) → ℝ => y) (fun i => runLaw (μ i) (trajectoryDraws (E i))) (ρ j : Measure (Fin (n + 1) → ℝ))) ∧
            -- and for `h j → 0` the distributions `ρ j` converge to the distribution of `n + 1` independent numbers with the distribution `N(0, 1)`.
            Tendsto ρ atTop (𝓝 (ProbabilityMeasure.pi fun _ => ⟨gaussianReal 0 1, inferInstance⟩))) ∧
      -- (ii) A trajectory evaluates `K B` gradients, where `K` is its number of steps. Divided by `σ₁²` this converges to `½ ϑ₀(γ_n)/γ_n`.
      ∀ (h σ₁ : ℝ) (B : ℕ), 0 < h → 0 < σ₁ → 0 < B → noiseFriction (σ₁ / √B) h = γn →
        |(⌊firstZero γn / h⌋₊ * B : ℝ) / σ₁ ^ 2 - 1 / 2 * firstZero γn / γn| ≤ h / (2 * γn)) ∧
    -- (iii) For `γ_n < 1` this is less than the cost `σ₁²/γ_n` with the best partial refresh exactly if
    -- `γ_n < g`. The number `g` is `0.638` to three digits.
    (∃ g : ℝ, firstZero g = 2 ∧ 0.6375 < g ∧ g < 0.6385 ∧
      (∀ γn : ℝ, 0 < γn → γn < 1 → (1 / 2 * firstZero γn / γn < 1 / γn ↔ γn < g)) ∧
      -- This is the last sentence of (iv), where `c` is the correlation `𝒞`. Full refreshes after some time cost less than the best
      -- partial refresh, which costs `σ₁²/min{1, γ_n}`, exactly if `γ_n < g`.
      ∀ (γn : ℝ) (c : ℝ → ℝ), 0 < γn → Oscillator γn c →
        ((∃ ϑ : ℝ, 0 < ϑ ∧ refreshCost γn ϑ (c ϑ) < 1 / min 1 γn) ↔ γn < g)) ∧
    -- The cost `σ₁²/min{1, γ_n}` with the best partial refresh is always less than `4/π` times as high as with these full refreshes.
    (∀ γn : ℝ, 0 < γn → γn < 2 → 1 / min 1 γn < 4 / Real.pi * (1 / 2 * firstZero γn / γn)) ∧
    -- (iv) Let `c = 𝒞` be the correlation. At every time `ϑ > 0` the autocorrelations of `x₁` and of `x₁²` in the limit chain
    -- have finite sums, and the formula for the larger cost holds.
    (∀ (γn : ℝ) (c : ℝ → ℝ), 0 < γn → Oscillator γn c →
      ∀ ϑ : ℝ, 0 < ϑ → |c ϑ| < 1 ∧
        (∀ f ∈ ({fun x => x, fun x => x ^ 2} : Set (ℝ → ℝ)),
          Summable fun k => |autocorrelation (refreshStep (c ϑ)) (gaussianReal 0 1) (gaussianReal 0 1) f k|) ∧
        refreshCost γn ϑ (c ϑ) = ϑ / (2 * γn) * max ((1 + c ϑ) / (1 - c ϑ)) ((1 + c ϑ ^ 2) / (1 - c ϑ ^ 2))) ∧
    ∀ (γn : ℝ) (c : ℝ → ℝ), 0 < γn → γn < 2 → Oscillator γn c →
      -- For `γ_n < 2` the larger cost at the time `ϑ₀` is the cost in (ii).
      refreshCost γn (firstZero γn) (c (firstZero γn)) = 1 / 2 * firstZero γn / γn ∧
      -- If `e^{γ_n ϑ₀/2} ≤ 2 ϑ₀`, every other time has a higher cost, and otherwise a shorter time has a lower cost.
      (Real.exp (γn * firstZero γn / 2) ≤ 2 * firstZero γn →
        ∀ ϑ : ℝ, 0 < ϑ → ϑ ≠ firstZero γn → 1 / 2 * firstZero γn / γn < refreshCost γn ϑ (c ϑ)) ∧
      (2 * firstZero γn < Real.exp (γn * firstZero γn / 2) →
        ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ < firstZero γn ∧ refreshCost γn ϑ (c ϑ) < 1 / 2 * firstZero γn / γn) ∧
      -- The condition holds for `γ_n ≤ 1`.
      (γn ≤ 1 → Real.exp (γn * firstZero γn / 2) ≤ 2 * firstZero γn) := by
  refine ⟨fun γn gn g2 => ⟨independent_values gn g2, fun h σ₁ B h0 s0 hB e =>
      trajectory_cost gn h0 s0 hB (firstZero_pos gn g2).le e⟩, ?_, fun γn gn g2 => ?_,
    fun γn c gn hc ϑ h => ⟨hc.abs_lt gn h, refreshCost_formula gn h (hc.abs_lt gn h)⟩, fun γn c gn g2 hc =>
    ⟨refreshCost_firstZero hc gn g2,
      fun hz ϑ h ne => lt_refreshCost hc gn g2 hz h ne, exists_refreshCost_lt hc gn g2, exp_le_firstZero gn⟩⟩
  · obtain ⟨g, -, c2, c3, c4, H⟩ := DampingChoice.full_refresh
    have K : ∀ γn : ℝ, 0 < γn → γn < 1 → (1 / 2 * firstZero γn / γn < 1 / γn ↔ γn < g) := fun γn gn g1 => by
      have := H 1 γn one_pos gn (by linarith)
      rwa [(DampingChoice.partial_refresh one_pos gn).1, mul_one, ← firstZero_eq] at this
    refine ⟨g, (firstZero_eq g).trans c2, c3, c4, K, fun γn c gn hc => (beats_partial_iff hc gn).trans ?_⟩
    exact ⟨fun ⟨g1, k⟩ => (K γn gn g1).mp k, fun k => ⟨by linarith, (K γn gn (by linarith)).mpr k⟩⟩
  · have e : 4 / Real.pi * (1 / 2 * firstZero γn / γn) = firstZero γn / (Real.pi / 2 * γn) := by field_simp; ring
    have p := Real.pi_pos
    rw [e, div_lt_div_iff₀ (lt_min one_pos gn) (by positivity), one_mul]
    rcases le_total 1 γn with h | h
    · rw [min_eq_left h, mul_one]; exact slope_lt_firstZero gn g2
    · rw [min_eq_right h]; exact mul_lt_mul_of_pos_right (quarter_lt_firstZero gn g2) gn

end RTS.Paper.RayTracer
