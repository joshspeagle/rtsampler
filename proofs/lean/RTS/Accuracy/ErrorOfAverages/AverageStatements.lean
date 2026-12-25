import RTS.Accuracy.ErrorOfAverages.AverageConstants

/-!
# The statement in the paper, part by part (paper: `thm:averages`)

* `parts`: parts (i) and (ii) for every batch of `thm:minibatch` on the whole space and every Markov chain with its kernel, with
  the start at a point `z₀` in part (ii);
* `third_all`: part (iii) for every solution of the Poisson equation, whatever the batch, and `third` for `Hess U ≥ m > 0`;
* `tau_min`: the bound `max (4 / γ) (2 γ / m)` of the time per independent draw is smallest at `γ = √(2 m)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.TavgPart

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds BiasFormula MinibatchBias ExplGrad
  TavgChain TavgSpace TavgCor CutSharp HypoGrad
open NfxBias (One Order2)
open ReversibleChain (Chain)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Parts (i) and (ii) for every batch of the theorem.** The Markov chains `x` have the kernel `Pk`. The step bound `h₂` does
not depend on `f`. -/
theorem parts {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {U : E → ℝ} {s : E → E} {S : ℕ → ℝ}
    {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E}
    {M : ℕ → ℝ} {h₀ R γ : ℝ} (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S)
    {α ζ : ℝ} (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (B : BatchP ({0} : Set E) n Sh ν Kh M h₀ R) :
    ∃ h₂, 0 < h₂ ∧ (∀ h, 0 < h → h ≤ h₂ → One {0} (Pk s n ν Kh γ h)) ∧
      ∀ f : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) →
        (∃ φ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧
          (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -U x) ∧
          ∫ z, φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = 0) ∧
        ∀ φ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ → (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -U x) →
          ∃ b, b = -∫ z, T0 s γ φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) -
              ∫ z, noiseTerm s n Sh ν φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ∧
            Order2 {0} (volume.tilted fun x => -U x) (Pk s n ν Kh γ) h₂ f b ∧
            (∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
              (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (μ : Measure (E × E)), IsProbabilityMeasure μ →
              Stat {0} (Pk s n ν Kh γ h) μ → Chain Q ℱ (Pk s n ν Kh γ h) μ x → ∀ k : ℕ, 0 < k →
              √(∫ o, ((∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂Q) ≤
                √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) / (k * h)) +
                  2 / (k * h) * √(∫ z, φ z ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) + h ^ 2 * |b| +
                  C * (h / √(k * h) + h / (k * h) + h ^ 3)) ∧
            ∀ θ, 0 < θ → ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
              [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (z₀ : E × E),
              Chain Q ℱ (Pk s n ν Kh γ h) (dirac z₀) x → ∀ k : ℕ, 0 < k →
              √(∫ o, ((∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂Q) ≤
                √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) / (k * h)) + h ^ 2 * |b| +
                  C * exp (θ * ‖z₀‖ ^ 2) * (1 / (k * h) + h / √(k * h) + h ^ 3) := by
  obtain ⟨h₂, h20, O, A⟩ := space.{w} hγ hU gr hs α0 inw B
  refine ⟨h₂, h20, O, fun f hf => ⟨(A f hf).1, fun φ t e => ?_⟩⟩
  obtain ⟨b, hb, O2, ⟨C, C0, H⟩, D⟩ := (A f hf).2 φ t e
  refine ⟨b, hb, O2, ⟨C, C0, fun h k0 k1 {Ω m0} Q _ ℱ x μ hμ sμ hc k hk => (H h k0 k1 Q ℱ x μ hμ sμ hc k hk).2⟩, fun θ θ0 => ?_⟩
  obtain ⟨C, C0, H⟩ := D θ θ0
  refine ⟨C, C0, fun h k0 k1 {Ω m0} Q _ ℱ x z₀ hc k hk => ?_⟩
  refine (H h k0 k1 Q ℱ x (dirac z₀) hc (exp (θ * ‖z₀‖ ^ 2)) (one_le_exp (by positivity)) (le_of_eq ?_) k hk).2
  rw [lintegral_dirac' _ (by fun_prop)]

/-- **Part (iii) for every target with a Poincaré constant.** With the constant `C = Cg η lam γ` of `prop:bias-size` and
`τ = 2 γ C²` the leading term is at most `(τ Var f / T)^(1/2)`, and the first two terms of part (i) are at most
`(τ Var f / T)^(1/2) (1 + (2 (1 + γ² C²) / (γ T))^(1/2))`. The batch does not enter. -/
theorem third_all {U : E → ℝ} {s : E → E} {η lam γ : ℝ} (T : HypoSize.Target U s η lam) (γ0 : 0 < γ) {φ : E × E → ℝ}
    (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ z = f z.1 - c)
    (z0 : ∫ z, φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = 0) :
    2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) ≤ 2 * γ * Cg η lam γ ^ 2 *
        ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) ∧
      ∀ T, 0 < T → √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) / T) +
          2 / T * √(∫ z, φ z ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) ≤
        √(2 * γ * Cg η lam γ ^ 2 * (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x) / T) *
          (1 + √(2 * (1 + γ ^ 2 * Cg η lam γ ^ 2) / (γ * T))) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨g1, g2⟩ := space_grad T.smooth T.grad hs α0 inw T.hess T.pos T.poinc γ0 h e
  refine ⟨?_, fun t t0 => lead γ0 (Cg_pos T.pos γ0) t0 g1 (g2 z0)⟩
  rw [mul_assoc (2 * γ)]
  exact mul_le_mul_of_nonneg_left g1 (by positivity)

/-- **Part (iii).** For `Hess U ≥ m > 0` the leading term is at most `(τ Var f / T)^(1/2)` with `τ = max (4 / γ) (2 γ / m)`, and
the first two terms of part (i) are at most `(τ Var f / T)^(1/2) (1 + (2 (1 + γ² C²) / (γ T))^(1/2))` with
`C = max (√2 / γ) (1 / √m)`. The batch does not enter. -/
theorem third {U : E → ℝ} {s : E → E} {S : ℕ → ℝ} {m γ : ℝ} (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    (hs : Force s S) (m0 : 0 < m) (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (γ0 : 0 < γ) {φ : E × E → ℝ}
    (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ z = f z.1 - c)
    (z0 : ∫ z, φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = 0) :
    2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) ≤ max (4 / γ) (2 * γ / m) *
        ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) ∧
      ∀ T, 0 < T → √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) / T) +
          2 / T * √(∫ z, φ z ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) ≤
        √(max (4 / γ) (2 * γ / m) * (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x) / T) *
          (1 + √(2 * (1 + γ ^ 2 * max (√2 / γ) (1 / √m) ^ 2) / (γ * T))) := by
  obtain ⟨g1, g2⟩ := space_low hU gr hs m0 lo γ0 h e
  have K0 : 0 < max (√2 / γ) (1 / √m) := lt_max_of_lt_left (by positivity)
  refine ⟨?_, fun T T0 => ?_⟩
  · rw [← tau_low m0 γ0, mul_assoc (2 * γ)]
    exact mul_le_mul_of_nonneg_left g1 (by positivity)
  · rw [← tau_low m0 γ0]
    exact lead γ0 K0 T0 g1 (g2 z0)

/-- **The best friction for the bound.** The time per independent draw `max (4 / γ) (2 γ / m)` is at least `2 √2 / √m`, with
equality at `γ = √(2 m)`. -/
theorem tau_min {m : ℝ} (m0 : 0 < m) : (∀ γ, 0 < γ → 2 * √2 / √m ≤ max (4 / γ) (2 * γ / m)) ∧
    max (4 / √(2 * m)) (2 * √(2 * m) / m) = 2 * √2 / √m := by
  have s0 : 0 < √m := sqrt_pos.mpr m0
  have t0 : 0 < √2 := by positivity
  have s2 : √m ^ 2 = m := sq_sqrt m0.le
  have t2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  refine ⟨fun γ γ0 => ?_, ?_⟩
  · rcases le_total (γ * √m) (√2 * m) with h | h
    · refine le_max_of_le_left ?_
      rw [div_le_div_iff₀ s0 γ0]
      have : γ ≤ √2 * √m := by
        refine le_of_mul_le_mul_right (h.trans (le_of_eq ?_)) s0
        rw [mul_assoc, ← sq, s2]
      nlinarith
    · refine le_max_of_le_right ?_
      rw [div_le_div_iff₀ s0 m0]
      nlinarith
  · have a : 4 / √(2 * m) = 2 * √2 / √m := by
      rw [sqrt_mul zero_le_two, div_eq_div_iff (by positivity) s0.ne']
      linear_combination (-2 * √m) * t2
    have b : 2 * √(2 * m) / m = 2 * √2 / √m := by
      rw [sqrt_mul zero_le_two, div_eq_div_iff m0.ne' s0.ne']
      linear_combination (2 * √2) * s2
    rw [a, b, max_self]

end RTS.TavgPart
