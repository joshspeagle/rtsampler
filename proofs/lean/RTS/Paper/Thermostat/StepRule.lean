import RTS.Paper.Thermostat.NormalMoments
import RTS.Directional.StepRule.StepRuleOneMatrix

/-!
# Finite-step variance guarantee (`thm:rule`, Theorem 6)

The paper (writing `x_⋆` for the Gaussian mean and `γ_r` for refresh friction, called `m` and `γ` in the Lean definitions below):

> **Theorem 6 (Finite-step variance guarantee).** Let `π = N(x_⋆, H⁻¹)`, and let per-observation gradient errors have mean zero, finite support
> (as in sampling from a finite dataset), and a distribution independent of `x`. Fix an even batch size `B ≥ 4` and refresh friction `γ_r > 0`,
> and let `λ₁` and `λ̄` denote the largest eigenvalues of `X₁` and `(1/2) (X₁ + X₂)` for a single batch. If the step size `h > 0` satisfies
>
> `h² λ_max(H) ≤ 0.16`, `E[λ̄] ≤ 0.4`, `E[max {λ₁ - 3/2, 0}] ≤ 0.41 tanh (γ_r h/2)`,
>
> then from every initial state with finite second moments, the position covariance matrix of Algorithm 1 converges to a unique matrix `S` obeying
>
> `0.841 H⁻¹ ≼ S ≼ 1.146 H⁻¹`.

**Where to look.** `step_rule` is the theorem. The assumptions on the posterior and on the errors stand in `Setting`, and the three
conditions (18) in `StepRule`, both in the file `NormalPosterior.lean`. The algorithm is `state` in the file `Algorithm.lean`.

**Notation.** The matrix `Hinv` is `H⁻¹`. For symmetric matrices `A ≤ A'` is the order `A ≼ A'`, that is `u · A u ≤ u · A' u` for all `u`.
`CovConverges P X S` says that the random vectors `X 0, X 1, …` have finite second moments and that their covariance matrices converge to
`S`. `MemLp id 2 start` says that the start has finite second moments.

**Differences from the paper.**
* The errors take the value `ζ i` with the probability `p {i}`, for a finite set of indices `i`. This is the general form of a distribution
  with finitely many values.
* The step size is positive, which the paper takes for granted.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable {p : Measure ι} [IsProbabilityMeasure p] {H Hinv : E →L[ℝ] E} {ζ : ι → E} {γ h : ℝ}

/-- **Theorem 6** (`thm:rule`). -/
theorem step_rule (setting : Setting J p H Hinv ζ γ) (m : E) (hh : 0 < h) (rule : StepRule J p H ζ γ h) :
    ∃ S : E →L[ℝ] E, (0.841 : ℝ) • Hinv ≤ S ∧ S ≤ (1.146 : ℝ) • Hinv ∧
      ∀ start : Measure (State E), IsProbabilityMeasure start → MemLp id 2 start →
        CovConverges (runLaw J p start) (fun k ω => (state h γ (normalScore H m ζ) k ω).1) S := by
  classical
  obtain ⟨I, inv, main, -⟩ := NfxRule.step_rule (J := J) (m := m) (w := fun i => p.real {i}) (fun _ => measureReal_nonneg) weights_sum
    setting.mean0 setting.batch setting.symm setting.pos' setting.friction
  obtain rfl := setting.unique inv
  have hH := form_le_largest setting.symm (sq_nonneg h) rule.curvature
  obtain ⟨S, sS, conv, -, bounds⟩ := main h hh hH
  have b := bounds ((rule_iff setting.batch setting).mp ⟨rule.heat, rule.tail⟩)
  have sc : ∀ (c : ℝ) (x y : E), ⟪(c • I) x, y⟫ = ⟪x, (c • I) y⟫ := fun c x y => by
    change ⟪c • I x, y⟫ = ⟪x, c • I y⟫
    rw [real_inner_smul_left, real_inner_smul_right, setting.symC]
  refine ⟨S, le_of_form (sc _) sS fun u => ?_, le_of_form sS (sc _) fun u => ?_, fun start _ hs => ?_⟩
  · change ⟪u, (0.841 : ℝ) • I u⟫ ≤ _; rw [real_inner_smul_right]; exact (b u).1
  · change _ ≤ ⟪u, (1.146 : ℝ) • I u⟫; rw [real_inner_smul_right]; exact (b u).2
  · refine covConverges_of_second_moments setting hh (fun x => (hH x).trans (by linarith [sq_nonneg ‖x‖])) sS start hs fun a => ?_
    obtain ⟨G, ρ, G0, ρ0, ρ1, c⟩ := conv start (fin2 hs)
    refine tendsto_of_geometric ρ0 ρ1 (G := G) (B := ⟪a, I a⟫ + ⟪a, I a⟫) fun k => ?_
    have := c k a a
    simpa only [← pow_two] using this

/-! ### The assumptions can hold -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Every small step satisfies the three conditions**, whatever the posterior and the errors are. -/
theorem small_steps (setting : Setting J p H Hinv ζ γ) : ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → StepRule J p H ζ γ h := by
  classical
  -- one number that bounds the curvature, the mean of the largest eigenvalue, and all largest eigenvalues
  obtain ⟨M, hM⟩ : ∃ M, M = |largestEigenvalue H| + |∑ b : (J → ι) × (J → ι), CutSharp.pp (BatchVar.pr fun i => p.real {i}) b *
    HalvesRule.both ζ b| + ∑ β : J → ι, |HalvesRule.top ζ β| + 1 := ⟨_, rfl⟩
  have n1 := abs_nonneg (largestEigenvalue H)
  have n2 := abs_nonneg (∑ b : (J → ι) × (J → ι), CutSharp.pp (BatchVar.pr fun i => p.real {i}) b * HalvesRule.both ζ b)
  have n3 : 0 ≤ ∑ β : J → ι, |HalvesRule.top ζ β| := sum_nonneg fun _ _ => abs_nonneg _
  have M0 : 0 < M := by rw [hM]; linarith
  refine ⟨√(0.16 / M), Real.sqrt_pos.mpr (by positivity), fun h h0 hh => ?_⟩
  have sq : h ^ 2 * M ≤ 0.16 := by
    have := pow_le_pow_left₀ h0.le hh 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ M0] at this
    exact this
  have small : ∀ t, t ≤ M → h ^ 2 * t ≤ 0.16 := fun t ht => (mul_le_mul_of_nonneg_left ht (sq_nonneg h)).trans sq
  have th : 0 ≤ tanh (γ * h / 2) := by
    have : 0 ≤ γ * h / 2 := by have := setting.friction; positivity
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr this) (Real.cosh_pos _).le
  refine ⟨small _ (by rw [hM]; linarith [le_abs_self (largestEigenvalue H)]), ?_, ?_⟩
  · have e : ∫ b, meanEigenvalue h ζ b ∂batchLaw J p =
        h ^ 2 * ∑ b : (J → ι) × (J → ι), CutSharp.pp (BatchVar.pr fun i => p.real {i}) b * HalvesRule.both ζ b := by
      rw [integral_batch, mul_sum]
      exact sum_congr rfl fun b _ => by rw [meanEigenvalue_eq setting.batch setting]; ring
    rw [e]
    exact (small _ (by rw [hM]; linarith [le_abs_self (∑ b : (J → ι) × (J → ι), CutSharp.pp (BatchVar.pr fun i => p.real {i}) b *
      HalvesRule.both ζ b)])).trans (by norm_num)
  · have e : ∀ b : (J → ι) × (J → ι), excess h (fun j => ζ (b.1 j)) = 0 := fun b => by
      rw [excess_eq setting.batch setting, max_eq_right]
      have : HalvesRule.top ζ b.1 ≤ M := by
        have := single_le_sum (f := fun β : J → ι => |HalvesRule.top ζ β|) (fun _ _ => abs_nonneg _) (mem_univ b.1)
        rw [hM]; linarith [le_abs_self (HalvesRule.top ζ b.1)]
      linarith [small _ this]
    simp only [e, integral_zero]
    positivity

/-- The two parameters of `sec:heating`: the posterior is standard normal, and the batches push along the first coordinate alone, by `1` or
by `-1` with equal probability. A batch has four observations. -/
theorem two_directions_setting : Setting (Fin 2) (uniformOn (Set.univ : Set Bool))
    (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 1 (fun b => (if b then 1 else -1 : ℝ) • EuclideanSpace.single 0 1)
    0.7 where
  symm := fun x y => rfl
  pos := fun x hx => by
    change 0 < ⟪x, x⟫
    rw [real_inner_self_eq_norm_sq]; have := norm_pos_iff.mpr hx; positivity
  inverse := one_mul 1
  mean_zero := by
    have e : ∀ b : Bool, (uniformOn (Set.univ : Set Bool)).real {b} = 1 / 2 := fun b => by
      rw [measureReal_def, uniformOn_univ, Measure.count_singleton]; simp
    rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool, e, e]
    simp
  batch := by simp
  friction := by norm_num

end RTS.Paper.Thermostat
