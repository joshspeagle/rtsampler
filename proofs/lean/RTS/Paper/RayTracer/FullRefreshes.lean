import RTS.Paper.RayTracer.Endpoints
import RTS.Paper.RayTracer.Refreshes

/-!
# Full refreshes (`prop:s-full-refreshes`, a statement of the Online Supplement)

The paper says after Proposition 6 that for small `γ_n` full refreshes at tuned trajectory lengths can be more efficient than partial ones on isotropic normal
targets. The Online Supplement states the comparison in its section on refreshes:

> **Proposition (Full refreshes).** Let `π = N(0, I)`, let the errors be Gaussian with `σ² = σ₁²/B`, and let `D → ∞` and then `h → 0` at a fixed `γ_n` with
> `0 < γ_n < 2`.
>
> (i) Full refreshes after the time `ϑ₀(γ_n) = (π/2 + arcsin(γ_n/2)) / √(1 - γ_n²/4)` make the values of `x₁` at successive refreshes independent.
>
> (ii) The positions at the refreshes then cost `½ ϑ₀(γ_n) σ₁²/γ_n` gradients per effective sample.
>
> (iii) For `γ_n < 1` this is less than the cost `σ₁²/γ_n` with the best partial refresh exactly if `γ_n < γ_c`. The best partial refresh always costs less than
> `4/π ≈ 1.273` times as much as these full refreshes.

Here `γ_c` is the number with `ϑ₀(γ_c) = 2`, which is `0.638` to three digits.

**Where to look.** `firstZero` is `ϑ₀`, and `full_refreshes` is the statement. The cost with partial refreshes is in `Refreshes.lean`, and the autocorrelations for
refreshes at other times are in `RefreshCorrelations.lean`.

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

**The conditions can hold.** They are conditions on numbers, for example `σ₁ = √(2 γ_n B/h)`, and the theorem gives the stationary distributions.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.RayTracer

/-! ### Definition for the statement -/

/-- **The time** `ϑ₀(γ_n) = (π/2 + arcsin(γ_n/2)) / √(1 - γ_n²/4)` after which the velocity is refreshed. -/
noncomputable def firstZero (γn : ℝ) : ℝ := (Real.pi / 2 + Real.arcsin (γn / 2)) / √(1 - γn ^ 2 / 4)

/-! ### From the archive to this definition -/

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

end Bridge

/-! ### The statement -/

/-- **Full refreshes** after the time `ϑ₀(γ_n)`. -/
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
    -- (iii) For `γ_n < 1` this is less than the cost `σ₁²/γ_n` with the best partial refresh exactly if `γ_n < c`. The number `c` is `0.638` to three digits.
    (∃ c : ℝ, firstZero c = 2 ∧ 0.6375 < c ∧ c < 0.6385 ∧ ∀ γn : ℝ, 0 < γn → γn < 1 → (1 / 2 * firstZero γn / γn < 1 / γn ↔ γn < c)) ∧
    -- The cost `σ₁²/min{1, γ_n}` with the best partial refresh is always less than `4/π` times as high as with these full refreshes.
    ∀ γn : ℝ, 0 < γn → γn < 2 → 1 / min 1 γn < 4 / Real.pi * (1 / 2 * firstZero γn / γn) := by
  refine ⟨fun γn gn g2 => ⟨independent_values gn g2, fun h σ₁ B h0 s0 hB e => trajectory_cost gn h0 s0 hB (firstZero_pos gn g2).le e⟩, ?_, fun γn gn g2 => ?_⟩
  · obtain ⟨c, -, c2, c3, c4, H⟩ := DampingChoice.full_refresh
    refine ⟨c, (firstZero_eq c).trans c2, c3, c4, fun γn gn g1 => ?_⟩
    have := H 1 γn one_pos gn (by linarith)
    rwa [(DampingChoice.partial_refresh one_pos gn).1, mul_one, ← firstZero_eq] at this
  · have e : 4 / Real.pi * (1 / 2 * firstZero γn / γn) = firstZero γn / (Real.pi / 2 * γn) := by field_simp; ring
    have p := Real.pi_pos
    rw [e, div_lt_div_iff₀ (lt_min one_pos gn) (by positivity), one_mul]
    rcases le_total 1 γn with h | h
    · rw [min_eq_left h, mul_one]; exact slope_lt_firstZero gn g2
    · rw [min_eq_right h]; exact mul_lt_mul_of_pos_right (quarter_lt_firstZero gn g2) gn

end RTS.Paper.RayTracer
