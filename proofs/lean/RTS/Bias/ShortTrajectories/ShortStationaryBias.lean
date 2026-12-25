import RTS.Bias.ShortTrajectories.ShortPoissonLimit

/-!
# The stationary bias of the discrete chain for short trajectories (paper: `thm:clean-general`)

* `HasBias L l S f δ`: for all large `K` the chain with `K` steps of size `h = S/K` has exactly one stationary law, and the mean of `f` under it is
  `E_π f + δ h² + o(h²)`.
* `bias_small`: every regular target, every scheme of the class and every short length have this property, with `δ = ⟨a_S, f⟩` for the only solution `a_S`
  of the Poisson equation.
* `clean_general`: the limit of `δ` as the length goes to zero, and the next coefficient.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal ContDiff Laplacian

namespace RTS.GapBias

open Sampler FlowMap BiasTame BiasSource BiasKernel BiasMain BiasPot BiasErgodic BiasGauss BiasHarris BiasAbstract BiasLimit GapGrow GapSmall GapExp GapFirst GapSecond
  ShadowWord
open FlowOmega (lieN)
open ShadowDensity (fld)
open ShadowThm (scr Hess)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ} {l : List Sub}

/-- **The leading bias of the stationary law.** For all large `K` the chain with `K` steps of size `S/K` has exactly one stationary law, `f` is integrable under it, and
its mean is `E_π f + δ (S/K)² + o(K⁻²)`. -/
structure HasBias (L : E → ℝ) (l : List Sub) (S : ℝ) (f : E → ℝ) (δ : ℝ) : Prop where
  law : ∀ᶠ K : ℕ in atTop, ∃! μ : Measure E, IsProbabilityMeasure μ ∧ Tk L l S K ∘ₘ μ = μ
  int : ∀ μ : ℕ → Measure E, (∀ᶠ K : ℕ in atTop, IsProbabilityMeasure (μ K) ∧ Tk L l S K ∘ₘ μ K = μ K) → ∀ᶠ K : ℕ in atTop, Integrable f (μ K)
  lim : ∀ μ : ℕ → Measure E, (∀ᶠ K : ℕ in atTop, IsProbabilityMeasure (μ K) ∧ Tk L l S K ∘ₘ μ K = μ K) →
    Tendsto (fun K : ℕ => (∫ x, f x ∂μ K - ∫ x, f x ∂pos L) / (S / K) ^ 2) atTop (𝓝 δ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem eg_wt {f : E → ℝ} {A B : ℝ} (A0 : 0 ≤ A) (hf : ∀ x, |f x| ≤ A * exp (B * ‖x‖)) {lam : ℝ} (hl : B ≤ lam) (x : E) : |f x| ≤ A * wt lam x := by
  refine (hf x).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) A0)
  exact mul_le_mul_of_nonneg_right hl (norm_nonneg x)

variable [Nontrivial E]

/-- **The bias of the chain with short trajectories.** The Poisson equation has exactly one solution `a_S` of mean zero with at most exponential growth, and the
leading bias of every function `f` with at most exponential growth is `⟨a_S, f⟩`. -/
theorem bias_small (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : Scheme L l) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ S, 0 < S → S ≤ S₀ → ∃ a, Sol L l S a ∧ (∀ a', Sol L l S a' → a' = a) ∧ ∀ f, Eg f → HasBias L l S f (∫ x, a x * f x ∂pos L) := by
  obtain ⟨S₁, S10, S11, H⟩ := GapErg.clean_small h hD hl
  obtain ⟨S₂, S20, S21, H'⟩ := GapErg.erg_small h hD hl
  refine ⟨min S₁ S₂, lt_min S10 S20, (min_le_left _ _).trans S11, fun S S0 Sm => ?_⟩
  have H := H S S0 (Sm.trans (min_le_left _ _))
  have H' := H' S S0 (Sm.trans (min_le_right _ _))
  obtain ⟨-, -, -, -, -, a, -, -, ca, ⟨A, hA⟩, eqa, ma, sa, -⟩ := H 1 one_pos
  have A0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    simpa [wt] using this
  have ha : Sol L l S a := ⟨⟨ca, A, 1, A0, zero_le_one, hA⟩, eqa, ma⟩
  refine ⟨a, ha, fun a' ha' => ?_, fun f hf => ?_⟩
  · obtain ⟨ca', A', B', A0', B0', hA'⟩ := ha'.eg
    obtain ⟨q, K₁, C, ρ, M', K₀, μ, Dr, Er, -⟩ := H' (max 1 B') (lt_max_of_lt_left one_pos)
    haveI := markov_Pk h S
    exact solve_unique Er Dr ca'.measurable ca.measurable (eg_wt A0' hA' (le_max_right _ _)) (eg_wt (B := 1) A0 hA (le_max_left _ _)) ha'.eq eqa ha'.mean ma
  · obtain ⟨cf, A', B', A0', B0', hA'⟩ := hf
    obtain ⟨C, ρ, M', K₀, μ, a', -, Er, -, -, -, -, sa', lim⟩ := H (B' + 1) (by linarith)
    have e : a' = a := funext fun x => (sa' x).unique (sa x)
    subst e
    have bf : ∀ x, |f x| ≤ A' * wt (B' + 1) x := eg_wt A0' hA' (by linarith)
    have eqμ : ∀ ν : ℕ → Measure E, (∀ᶠ K : ℕ in atTop, IsProbabilityMeasure (ν K) ∧ Tk L l S K ∘ₘ ν K = ν K) → ∀ᶠ K : ℕ in atTop, ν K = μ K := fun ν hν => by
      filter_upwards [hν, eventually_ge_atTop K₀] with K h1 h2
      exact (Er K h2).uniq _ h1.1 h1.2
    refine ⟨?_, fun ν hν => ?_, fun ν hν => ?_⟩
    · filter_upwards [eventually_ge_atTop K₀] with K hK
      exact ⟨μ K, ⟨(Er K hK).prob, (Er K hK).stat⟩, fun ν hν => (Er K hK).uniq _ hν.1 hν.2⟩
    · filter_upwards [eqμ ν hν, eventually_ge_atTop K₀] with K h1 h2
      rw [h1]
      exact ((Er K h2).int.const_mul A').mono' cf.aestronglyMeasurable (.of_forall bf)
    · have AA : 0 < A' + 1 := by linarith
      rw [Metric.tendsto_atTop]
      intro ε ε0
      obtain ⟨N, hN⟩ := eventually_atTop.mp (((lim (ε / (2 * (A' + 1))) (by positivity)).and (eqμ ν hν)).and (eventually_ge_atTop 1))
      refine ⟨N, fun K hK => ?_⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := hN K hK
      have K0 : (0:ℝ) < K := by exact_mod_cast h3
      have hh : 0 < (S / K) ^ 2 := by positivity
      have e1 := h1 (fun x => (A' + 1)⁻¹ * f x) (cf.measurable.const_mul _) (fun x => by
        rw [abs_mul, abs_of_pos (inv_pos.mpr AA), inv_mul_le_iff₀ AA]
        refine (bf x).trans ?_
        have : 0 ≤ wt (B' + 1) x := (exp_pos _).le
        nlinarith)
      have e2 : ∫ x, a' x * ((A' + 1)⁻¹ * f x) ∂pos L = (A' + 1)⁻¹ * ∫ x, a' x * f x ∂pos L := by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x => by ring)
      rw [integral_const_mul, integral_const_mul, e2] at e1
      rw [Real.dist_eq, h2]
      set P := ∫ x, f x ∂μ K
      set Q := ∫ x, f x ∂pos L
      set R := ∫ x, a' x * f x ∂pos L
      have q1 : (P - Q) / (S / K) ^ 2 - R = (A' + 1) * ((A' + 1)⁻¹ * P - (A' + 1)⁻¹ * Q - (S / K) ^ 2 * ((A' + 1)⁻¹ * R)) / (S / K) ^ 2 := by
        field_simp
      rw [q1, abs_div, abs_mul, abs_of_pos AA, abs_of_pos hh, div_lt_iff₀ hh]
      calc _ ≤ (A' + 1) * (ε / (2 * (A' + 1)) * (S / K) ^ 2) := by gcongr
        _ = ε / 2 * (S / K) ^ 2 := by field_simp
        _ < ε * (S / K) ^ 2 := by gcongr; linarith

end RTS.GapBias
