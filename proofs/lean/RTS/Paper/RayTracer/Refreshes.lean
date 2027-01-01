import RTS.Paper.RayTracer.Times
import RTS.Langevin.GaussianLangevin.OptimalDamping

/-!
# Optimal partial refreshment (`prop:refreshes`, Proposition 6)

The paper:

> Averaging over a mini-batch of `B` observations sampled with replacement reduces the variance to `σ² = σ₁²/B`. Because the chain takes
> `1/h` steps per unit integration time and evaluates `B` per-observation gradients per step, one unit of integration time costs
> `B/h = σ₁²/(2γ_n)` (21) per-observation gradient evaluations.
>
> **Proposition 6 (Optimal partial refreshment).** Let `π = N(0, I)` with Gaussian gradient errors of variance `σ² = σ₁²/B`, and take
> `D → ∞` followed by `h → 0` at fixed `γ_n > 0`. Consider the maximum gradient cost per effective sample across `x₁` and `x₁²`.
>
> (i) If `γ_n ≥ 1`, the unrefreshed chain (`γ_r = 0`) achieves cost `σ₁²`, and any `γ_r > 0` increases this cost.
>
> (ii) If `γ_n < 1`, the unique optimal partial refresh friction is `γ_r = 1 - γ_n`, which achieves cost `σ₁²/γ_n`. Every other partial
> refresh friction and the unrefreshed chain have strictly higher cost.

**Where to look.** `cost` is the gradient cost of an effective sample (a draw), `LimitCost` says what its limit is, and `refreshes` is the proposition. The autocorrelation time `τ(g)` is
defined in `Times.lean`, and Algorithm 1 with its stationary distributions in `Algorithm.lean`. The comparison with full refreshes is a statement of the Online
Supplement, and it is in `FullRefreshes.lean`.

**Notation.** `E` is `ℝ^D`, and `Module.finrank ℝ E` is `D`. One pass through the loop of Algorithm 1 is `pass h γr ŝ`, and `noisy (fun y => -y) σ` is the score of
`N(0, I)` with the errors `σ ζ`. A coordinate `x₁` is `⟪e, x⟫` with a vector `e` of length one.

**Differences from the paper.**
* "`D → ∞` followed by `h → 0`" is written out in `LimitCost`, with an error `ε`, a largest step `h₁` and a smallest dimension `D₁`.
* A higher cost is a limit `c σ₁²` with a larger number `c`. The unrefreshed chain is the case `γ_r = 0`.
* The theorem also says that the stationary distributions exist.

**The conditions can hold.** They are conditions on numbers, for example `σ₁ = √(2 γ_n B/h)`, and the proposition gives the stationary distributions.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.RayTracer

/-! ### Definitions for the statement -/

section Definitions

/-- **The cost of a draw of the statistic `g`**: the chain evaluates `B/h` gradients of single data in one unit of time, and a draw takes `τ(g)` units of time. The
errors have the variance `σ₁²/B`, and `μ` is a stationary distribution of the chain. -/
noncomputable def cost {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (B : ℕ)
    (σ₁ h γr : ℝ) (μ : Measure (State E)) (g : State E → ℝ) : ℝ :=
  B / h * autocorrelationTime h (pass h γr (noisy (fun y => -y) (σ₁ / √B))) (normalDraws E) μ g

/-- **The cost of a draw of `x₁` or of `x₁²`, whichever is higher, converges to `c σ₁²`** as `D → ∞` and then `h → 0`, at the noise friction `γ_n` and the friction
`γ_r` of the partial refreshes: for every `ε > 0`, every small step `h` and every large dimension there are stationary distributions, and under each of them this
cost divided by `σ₁²` differs from `c` by at most `ε`. -/
def LimitCost (γn γr c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ (h σ₁ : ℝ) (B : ℕ), 0 < h → h ≤ h₁ → 0 < σ₁ → 0 < B → noiseFriction (σ₁ / √B) h = γn → ∃ D₁ : ℕ,
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], D₁ ≤ Module.finrank ℝ E →
      (∃ μ, StationaryLaw (pass h γr (noisy (fun y => -y) (σ₁ / √B))) (normalDraws E) μ) ∧
      ∀ μ, StationaryLaw (pass h γr (noisy (fun y => -y) (σ₁ / √B))) (normalDraws E) μ → ∀ e : E, ‖e‖ = 1 →
        |max (cost B σ₁ h γr μ fun z => ⟪e, z.1⟫) (cost B σ₁ h γr μ fun z => ⟪e, z.1⟫ ^ 2) / σ₁ ^ 2 - c| ≤ ε

end Definitions

/-! ### From the archive to these definitions -/

section Bridge

open DampingChoice (worst)

/-- One unit of time costs `B/h = σ₁²/(2γ_n)` gradients. -/
theorem unit_cost {γn h σ₁ : ℝ} {B : ℕ} (gn : 0 < γn) (h0 : 0 < h) (hB : 0 < B) (e : noiseFriction (σ₁ / √B) h = γn) :
    (B : ℝ) / h = σ₁ ^ 2 / (2 * γn) := by
  have b0 : (0 : ℝ) < B := by exact_mod_cast hB
  have s := sq_of_friction e
  rw [div_pow, Real.sq_sqrt b0.le] at s
  rw [div_eq_div_iff h0.ne' (by positivity), ← s]
  field_simp

/-- **The limit of the cost** in terms of the total friction. -/
theorem limitCost {γn γr : ℝ} (gn : 0 < γn) (gr : 0 ≤ γr) : LimitCost γn γr (worst 1 γn (γn + γr)) := by
  intro ε hε
  obtain ⟨⟨h₀, D₀, C, h00, X⟩, T⟩ := times gn gr
  obtain ⟨h₁, h10, T⟩ := T (2 * γn * ε) (by positivity)
  refine ⟨min h₀ h₁, lt_min h00 h10, fun h σ₁ B h0 hh s0 hB e => ?_⟩
  have b0 : (0 : ℝ) < B := by exact_mod_cast hB
  have σ0 : 0 < σ₁ / √B := div_pos s0 (Real.sqrt_pos.mpr b0)
  obtain ⟨D₁, T⟩ := T h (σ₁ / √B) h0 (hh.trans (min_le_right _ _)) σ0 e
  refine ⟨max D₁ ⌈D₀⌉₊, fun E _ _ _ _ _ hD => ⟨?_, fun μ hμ e₁ he => ?_⟩⟩
  · have big : D₀ ≤ dim E := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hD)
    exact (X E h (σ₁ / √B) h0 (hh.trans (min_le_left _ _)) big σ0 e).1
  · obtain ⟨t1, t2, -⟩ := T E ((le_max_left _ _).trans hD) μ hμ e₁ he
    have s2 : 0 < σ₁ ^ 2 := by positivity
    have c : ∀ g : State E → ℝ, cost B σ₁ h γr μ g / σ₁ ^ 2 =
        autocorrelationTime h (pass h γr (noisy (fun y => -y) (σ₁ / √B))) (normalDraws E) μ g / (2 * γn) := fun g => by
      rw [cost, unit_cost gn h0 hB e]; field_simp
    have w : worst 1 γn (γn + γr) = max (2 * (γn + γr) / (2 * γn)) ((γn + γr + 1 / (γn + γr)) / (2 * γn)) := by
      rw [worst]; congr 1
      · field_simp
      · rw [one_mul, one_div]
    rw [← max_div_div_right s2.le, c, c, w]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * γn), div_le_iff₀ (by positivity)]
      linarith [t1.near]
    · rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * γn), div_le_iff₀ (by positivity)]
      linarith [t2.near]

end Bridge

/-! ### The proposition -/

/-- **Proposition 6 (Optimal partial refreshment).** -/
theorem refreshes {γn : ℝ} (gn : 0 < γn) :
    -- (i) If `γ_n ≥ 1`, the cost without refreshes is `σ₁²`, and every partial refresh increases it.
    (1 ≤ γn → LimitCost γn 0 1 ∧ ∀ γr, 0 < γr → ∃ c, 1 < c ∧ LimitCost γn γr c) ∧
    -- (ii) If `γ_n < 1`, the cost with `γ_r = 1 - γ_n` is `σ₁²/γ_n`, and it is higher for every other `γ_r ≥ 0`.
    (γn < 1 → LimitCost γn (1 - γn) (1 / γn) ∧ ∀ γr, 0 ≤ γr → γr ≠ 1 - γn → ∃ c, 1 / γn < c ∧ LimitCost γn γr c) := by
  refine ⟨fun g1 => ⟨?_, fun γr gr => ?_⟩, fun g1 => ⟨?_, fun γr gr ne => ?_⟩⟩
  · have l := limitCost gn le_rfl (γr := 0)
    rwa [add_zero, (DampingChoice.refresh_free one_pos gn).1.mpr g1] at l
  · refine ⟨_, ?_, limitCost gn gr.le⟩
    rw [DampingChoice.worst_of_one_le one_pos gn (by linarith), mul_one, lt_div_iff₀ gn]
    linarith
  · have l := limitCost gn (sub_nonneg.mpr g1.le)
    rwa [add_sub_cancel, (DampingChoice.partial_refresh one_pos gn).1] at l
  · exact ⟨_, DampingChoice.lt_worst one_pos gn (by linarith) fun c => ne (by linarith), limitCost gn gr⟩

end RTS.Paper.RayTracer
