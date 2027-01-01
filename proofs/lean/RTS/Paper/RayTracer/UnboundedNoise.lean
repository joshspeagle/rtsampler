import RTS.Bias.ReferenceSamplers.ExponentialNoiseWithRefreshes
import RTS.Paper.RayTracer.NoiseByPosition

/-!
# Unbounded noise levels (`prop:f-unbounded`(ii), a statement of the Online Supplement)

The paper:

> Let the error of the score at position `y` be `σ(y) ζ` with a fresh `ζ ~ N(0, I)` in every step. Let `D ≥ 2`, let `|s(y)| ≤ A (1 + |y|)`, and let
> `σ(y) ≥ A⁻¹ e^{β y·e}` for all `y` with a unit vector `e` and numbers `A, β > 0`. The ray tracer without full refreshes has no stationary distribution, for every step
> and every friction `γ_r ≥ 0` of the partial refreshes.

**Where to look.** `pass` is one step of Algorithm 1 with its partial refresh, `noisyAt` is the score with errors that depend on the position, and
`no_stationary_law` is the statement.

**Differences from the paper.** The Lean statement has the two constants `K` and `S` in place of `A` and `A⁻¹`. The friction `γr` can be any real number, and a
number below zero acts as zero.

**The conditions can hold.** `no_stationary_law_normal` is the case of the normal distribution with the variance `σ̄² e^{β y·e - β²/2}`.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace RTS.Paper.RayTracer

open Sampler (Phase)
open TextDirRefresh (nextRefresh)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One pass of the paper with errors that depend on the position** is a step followed by the refresh of the strength
`ν = √(2 γ_r h / D)`. -/
theorem pass_noisyAt (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (γr : ℝ) (g : E → E) (σ : E → ℝ) (z : Phase E)
    (ω : E × E) : pass h γr (noisyAt g σ) (ofUnit z) ω =
      ofUnit (nextRefresh (fun (u : Dir E) ξ => NoisyStep.nrm u ((u : E) + √(2 * γr * h / dim E) • ξ))
        (h * √(dim E)) (dim E - 1)⁻¹ g σ z ω) := by
  have e := step_eq hD h0 (noisyAt g σ ω.1) z (fun (ζ y : E) => (dim E - 1)⁻¹ • (g y + σ y • ζ)) ω.1 fun _ => rfl
  rw [← TextDirEscape.next_run] at e
  rw [pass, e, refresh]
  refine Prod.ext rfl ?_
  exact rescale_eq hD γr h _ ω.2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The ray tracer with partial refreshes has no stationary distribution when the noise level grows exponentially in one
direction.** One step is a pass of Algorithm 1: a drift `h/2`, the turn with the noisy score `g(y) + σ(y) ζ` at the midpoint
`y`, a drift `h/2`, and the partial refresh with the friction `γ_r`. The noise level is at least `S e^{β y·b}` for a unit
vector `b`, the score grows at most linearly, and the step `h > 0`, the friction `γ_r` and the dimension `D ≥ 2` are
arbitrary. The value `γ_r = 0` is the sampler without refreshes. -/
theorem no_stationary_law (hD : 2 ≤ Module.finrank ℝ E) {K S β h : ℝ} (γr : ℝ) {g : E → E} {σ : E → ℝ} (h0 : 0 < h) (K0 : 0 ≤ K)
    (mg : Measurable g) (hg : ∀ y, ‖g y‖ ≤ K * (1 + ‖y‖)) (mσ : Measurable σ) (S0 : 0 < S) (β0 : 0 < β) {b : E} (hb : ‖b‖ = 1)
    (hσ : ∀ y, S * exp (β * ⟪y, b⟫) ≤ σ y) (μ : Measure (State E)) :
    ¬ StationaryLaw (pass h γr (noisyAt g σ)) (normalDraws E) μ := by
  intro st
  obtain ⟨Λ, H⟩ := TextDirRefresh.partial_refresh hD (sqrt_nonneg (2 * γr * h / dim E))
  have m : Measurable fun p : E × E => noisyAt g σ p.1 p.2 := by unfold noisyAt; fun_prop
  obtain ⟨μ', p', st', -⟩ := (stationary_iff (ofUnit_emb hD) speed_ofUnit (fun z hz => range_ofUnit hD hz)
    (TextDirRefresh.measurable_nextRefresh H mg mσ) (pass_meas h γr m) (pass_noisyAt hD h0 γr g σ)).mp st
  exact TextDirRefresh.loglinear_refresh hD H (mul_pos h0 (root_pos hD)) (inv_pos.mpr (by linarith [one_lt_dim hD]))
    K0 mg hg mσ S0 β0 hb hσ μ' st'

/-- **The log-linear profile** `σ²(x) = σ̄² exp(β x·b - β²/2)` on `N(0, I)`, with `s = σ̄² > 0`: the ray tracer has no
stationary distribution for every slope `β > 0`, every step `h > 0` and every refresh friction `γ_r`. -/
theorem no_stationary_law_normal (hD : 2 ≤ Module.finrank ℝ E) {h s β : ℝ} (γr : ℝ) (h0 : 0 < h) (s0 : 0 < s)
    (β0 : 0 < β) {b : E} (hb : ‖b‖ = 1) (μ : Measure (State E)) :
    ¬ StationaryLaw (pass h γr (noisyAt (fun y => -y) fun y => √(s * exp (β * ⟪y, b⟫ - β ^ 2 / 2)))) (normalDraws E) μ := by
  refine no_stationary_law hD (K := 1) (S := √(s * exp (-(β ^ 2 / 2)))) (β := β / 2) γr h0 zero_le_one measurable_neg
    (fun y => by rw [norm_neg]; linarith) (by fun_prop) (by positivity) (by positivity) hb (fun y => le_of_eq ?_) μ
  have e : s * exp (β * ⟪y, b⟫ - β ^ 2 / 2) = s * exp (-(β ^ 2 / 2)) * exp (β / 2 * ⟪y, b⟫) ^ 2 := by
    rw [← exp_natCast_mul, mul_assoc, ← exp_add]; congr 2; push_cast; ring
  rw [e, sqrt_mul (by positivity : 0 ≤ s * exp (-(β ^ 2 / 2))) (exp (β / 2 * ⟪y, b⟫) ^ 2), sqrt_sq (exp_pos _).le]

end RTS.Paper.RayTracer
