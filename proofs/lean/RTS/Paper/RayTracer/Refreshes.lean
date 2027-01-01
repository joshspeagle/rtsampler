import RTS.Paper.RayTracer.Times
import RTS.Langevin.GaussianLangevin.OptimalDamping

/-!
# Optimal partial refreshment (`prop:refreshes`, Proposition 6)

The paper:

> Averaging over a mini-batch of `B` observations sampled with replacement reduces the variance to `σ² = σ₁²/B`. Because the chain takes `1/h` steps per unit
> integration time and evaluates `B` per-observation gradients per step, one unit of integration time costs `B/h = σ₁²/(2γ_n)` (21) per-observation gradient
> evaluations.
>
> **Proposition 6 (Optimal partial refreshment).** Let `π = N(0, I)` with Gaussian gradient errors of variance `σ² = σ₁²/B`, and take `D → ∞` followed by `h →
> 0` at fixed `γ_n > 0` and `γ_r ≥ 0`, with `γ = γ_n + γ_r`. The maximum gradient cost per effective sample across `x₁` and `x₁²` converges to `(σ₁²/γ_n)
> max{γ, ½ (γ + 1/γ)} ≥ σ₁²/min{1, γ_n}`, (24) with equality if and only if `γ_r = max{0, 1 - γ_n}`.

**Where to look.** `cost` is the gradient cost of an effective sample (a draw), `LimitCost` says what its limit is, and `refreshes` is the proposition. The autocorrelation time `τ(g)` is
defined in `Times.lean`, and Algorithm 1 with its stationary distributions in `Algorithm.lean`. The comparison with full refreshes is a statement of the Online
Supplement, and it is in `FullRefreshes.lean`.

**Notation.** `E` is `ℝ^D`, and `Module.finrank ℝ E` is `D`. One pass through the loop of Algorithm 1 is `pass h γr ŝ`, and `noisy (fun y => -y) σ` is the score of
`N(0, I)` with the errors `σ ζ`. A coordinate `x₁` is `⟪e, x⟫` with a vector `e` of length one.

**Differences from the paper.**
* "`D → ∞` and then `h → 0`" is written out in `LimitCost`, with an error `ε`, a largest step `h₁` and a smallest dimension `D₁`.
* The theorem also says that the limit is unique, so the comparison of the numbers is a comparison of the costs.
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
    have w : DampingChoice.worst 1 γn (γn + γr) = max (2 * (γn + γr) / (2 * γn)) ((γn + γr + 1 / (γn + γr)) / (2 * γn)) := by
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

/-- The limit of the cost is unique. -/
theorem LimitCost.unique {γn γr c c' : ℝ} (gn : 0 < γn) (H : LimitCost γn γr c) (H' : LimitCost γn γr c') : c = c' := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨h₁, h10, X⟩ := H (ε / 2) (by positivity)
  obtain ⟨h₂, h20, X'⟩ := H' (ε / 2) (by positivity)
  have h0 := lt_min h10 h20
  have s0 : 0 < √(2 * γn / min h₁ h₂) := Real.sqrt_pos.mpr (by positivity)
  have e : noiseFriction (√(2 * γn / min h₁ h₂) / √(1 : ℕ)) (min h₁ h₂) = γn := by
    rw [noiseFriction, Nat.cast_one, Real.sqrt_one, div_one, Real.sq_sqrt (by positivity)]; field_simp
  obtain ⟨D₁, X⟩ := X _ _ 1 h0 (min_le_left _ _) s0 one_pos e
  obtain ⟨D₂, X'⟩ := X' _ _ 1 h0 (min_le_right _ _) s0 one_pos e
  have fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (max (max D₁ D₂) 1))) = max (max D₁ D₂) 1 := finrank_euclideanSpace_fin
  obtain ⟨⟨μ, hμ⟩, Y⟩ := X (EuclideanSpace ℝ (Fin (max (max D₁ D₂) 1))) (by rw [fr]; exact (le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨-, Y'⟩ := X' (EuclideanSpace ℝ (Fin (max (max D₁ D₂) 1))) (by rw [fr]; exact (le_max_right _ _).trans (le_max_left _ _))
  have he := (EuclideanSpace.basisFun (Fin (max (max D₁ D₂) 1)) ℝ).norm_eq_one ⟨0, by omega⟩
  have a := abs_sub_le_iff.mp (Y μ hμ _ he)
  have b := abs_sub_le_iff.mp (Y' μ hμ _ he)
  exact abs_sub_le_iff.mpr ⟨by linarith [a.1, a.2, b.1, b.2], by linarith [a.1, a.2, b.1, b.2]⟩

/-- **Proposition 6 (Optimal partial refreshment).** Let `γ = γ_n + γ_r`. -/
theorem refreshes {γn γr : ℝ} (gn : 0 < γn) (gr : 0 ≤ γr) :
    -- The cost is `σ₁² max{γ, (γ + 1/γ)/2}/γ_n`, and it has no other limit.
    LimitCost γn γr (max (γn + γr) ((γn + γr + 1 / (γn + γr)) / 2) / γn) ∧
    (∀ c, LimitCost γn γr c → c = max (γn + γr) ((γn + γr + 1 / (γn + γr)) / 2) / γn) ∧
    -- It is at least `σ₁²/min{1, γ_n}`, with equality if and only if `γ_r = max{0, 1 - γ_n}`.
    1 / min 1 γn ≤ max (γn + γr) ((γn + γr + 1 / (γn + γr)) / 2) / γn ∧
    (max (γn + γr) ((γn + γr + 1 / (γn + γr)) / 2) / γn = 1 / min 1 γn ↔ γr = max 0 (1 - γn)) := by
  have g0 : 0 < γn + γr := by linarith
  have w : DampingChoice.worst 1 γn (γn + γr) = max (γn + γr) ((γn + γr + 1 / (γn + γr)) / 2) / γn := by
    rw [DampingChoice.worst, ← max_div_div_right gn.le]; congr 1
    · rw [mul_one]
    · rw [one_mul, one_div, div_div]
  have l := limitCost gn gr
  rw [w] at l
  have m : 1 / min 1 γn = max 1 γn / γn := by
    rcases le_total 1 γn with h | h
    · rw [min_eq_left h, max_eq_right h, div_one, div_self gn.ne']
    · rw [min_eq_right h, max_eq_left h]
  -- `(γ + 1/γ)/2 ≥ 1`, with equality for `γ = 1` only.
  obtain ⟨g, hg⟩ : ∃ g, g = γn + γr := ⟨_, rfl⟩
  rw [← hg] at g0 l ⊢
  have sq : (g + 1 / g) / 2 - 1 = (g - 1) ^ 2 / (2 * g) := by field_simp; ring
  have ge : 1 ≤ (g + 1 / g) / 2 := by linarith [div_nonneg (sq_nonneg (g - 1)) (by linarith : 0 ≤ 2 * g)]
  refine ⟨l, fun c hc => hc.unique gn l, ?_, ?_⟩
  · rw [m]
    exact div_le_div_of_nonneg_right (max_le (ge.trans (le_max_right _ _)) ((by linarith : γn ≤ g).trans (le_max_left _ _))) gn.le
  · rw [m, div_left_inj₀ gn.ne']
    constructor
    · intro h
      rcases le_total 1 γn with h1 | h1
      · rw [max_eq_right h1] at h
        rw [max_eq_left (by linarith)]
        linarith [le_max_left g ((g + 1 / g) / 2)]
      · rw [max_eq_left h1] at h
        have z : (g - 1) ^ 2 / (2 * g) = 0 := le_antisymm (by linarith [le_max_right g ((g + 1 / g) / 2)]) (by positivity)
        rcases div_eq_zero_iff.mp z with z | z
        · rw [max_eq_right (by linarith)]; linarith [pow_eq_zero_iff two_ne_zero |>.mp z]
        · linarith
    · intro h
      have eg : g = max 1 γn := by
        rcases le_total 1 γn with h1 | h1
        · rw [max_eq_left (by linarith)] at h; rw [max_eq_right h1]; linarith
        · rw [max_eq_right (by linarith)] at h; rw [max_eq_left h1]; linarith
      have g1 : 1 ≤ g := eg ▸ le_max_left _ _
      have inv : 1 / g ≤ g := (div_le_one g0).mpr g1 |>.trans g1
      rw [max_eq_left (by linarith), eg]

end RTS.Paper.RayTracer
