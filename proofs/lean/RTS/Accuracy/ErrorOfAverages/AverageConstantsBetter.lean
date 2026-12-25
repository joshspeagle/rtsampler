import RTS.Accuracy.TwoSided.TwoSidedWholeSpace
import RTS.Accuracy.ErrorOfAverages.AverageStatements

/-!
# The error of averages with the better constant (paper: `thm:averages`)

With `C = Cd η lam γ` of the module `DuoConst` the time per independent draw is `τ = 2 γ C²`. For `Hess U ≥ m > 0` it is
`max (2 / γ) (2 γ / m)` by `tau_low`, and its smallest value `2 / √m` is at `γ = √m` by `tau_min`.
* `third_all`, `third`: part (iii) of the theorem.
* `explicit`, `explicit_low`: all parts together for runs of Algorithm 2. The statement is `TavgCor.Explicit` with the new constant.
* `concave`, `logistic`: log-concave likelihoods with bounded scores and a Gaussian prior, and logistic regression.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.DuoAvg

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds BiasFormula MinibatchBias ExplGrad ExplAlgo
  ExplBound
  TavgChain TavgRun TavgSpace TavgAlgo TavgCor CutSharp AlgoTwo BatchVar GrowData GrowKernel GrowRuns HypoSize DuoConst
open NfxBias (One Order2 Order2.unique)
open LogisticBias (err score loss)

universe w

/-! ### The arithmetic of the constants -/

theorem max_sq {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) : max a b ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ a0 h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ b0 h 2)]

/-- **The time per independent draw** for `Hess U ≥ m > 0`. -/
theorem tau_low {m γ : ℝ} (m0 : 0 < m) (γ0 : 0 < γ) : 2 * γ * max (1 / γ) (1 / √m) ^ 2 = max (2 / γ) (2 * γ / m) := by
  rw [max_sq (by positivity) (by positivity), mul_max_of_nonneg _ _ (by positivity)]
  congr 1
  · field_simp
  · rw [div_pow, sq_sqrt m0.le]; ring

/-- With the default friction `7 / 10` and `Hess U ≥ 1` the constant is `10 / 7 < 1.43`. -/
theorem Cd_default {m : ℝ} (m1 : 1 ≤ m) : max (1 / (7 / 10)) (1 / √m) = 10 / 7 ∧ (10 / 7 : ℝ) < 1.43 := by
  refine ⟨?_, by norm_num⟩
  have : 1 / √m ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_sqrt.mpr m1
  rw [max_eq_left (this.trans (by norm_num))]; norm_num

/-- With the default friction `7 / 10` and `Hess U ≥ 1` the time per independent draw is `20 / 7 < 2.86`. -/
theorem tau_default {m : ℝ} (m1 : 1 ≤ m) : 2 * (7 / 10) * max (1 / (7 / 10)) (1 / √m) ^ 2 = 20 / 7 ∧ (20 / 7 : ℝ) < 2.86 := by
  refine ⟨?_, by norm_num⟩
  rw [(Cd_default m1).1]; norm_num

/-- **The best friction for the bound.** The time per independent draw `max (2 / γ) (2 γ / m)` is at least `2 / √m`, with
equality at `γ = √m`. -/
theorem tau_min {m : ℝ} (m0 : 0 < m) : (∀ γ, 0 < γ → 2 / √m ≤ max (2 / γ) (2 * γ / m)) ∧
    max (2 / √m) (2 * √m / m) = 2 / √m := by
  have s0 : 0 < √m := sqrt_pos.mpr m0
  have s2 : √m ^ 2 = m := sq_sqrt m0.le
  refine ⟨fun γ γ0 => ?_, ?_⟩
  · rcases le_total γ (√m) with h | h
    · exact le_max_of_le_left (div_le_div_of_nonneg_left (by norm_num) γ0 h)
    · refine le_max_of_le_right ?_
      rw [div_le_div_iff₀ s0 m0]
      nlinarith
  · have b : 2 * √m / m = 2 / √m := by rw [div_eq_div_iff m0.ne' s0.ne']; linear_combination 2 * s2
    rw [b, max_self]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Part (iii) -/

section third
variable {U : E → ℝ} {s : E → E} {φ : E × E → ℝ} {f : E → ℝ} {c γ : ℝ}

/-- **Part (iii) for every target with a Poincaré constant.** With the constant `C = Cd η lam γ` of `prop:bias-size` and
`τ = 2 γ C²` the leading term is at most `(τ Var f / T)^(1/2)`, and the first two terms of part (i) are at most
`(τ Var f / T)^(1/2) (1 + (2 (1 + γ² C²) / (γ T))^(1/2))`. The batch does not enter. -/
theorem third_all {η lam : ℝ} (T : HypoSize.Target U s η lam) (γ0 : 0 < γ)
    (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (e : ∀ z, gen s γ φ z = f z.1 - c)
    (z0 : ∫ z, φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = 0) :
    2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) ≤ 2 * γ * Cd η lam γ ^ 2 *
        ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) ∧
      ∀ T, 0 < T → √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) / T) +
          2 / T * √(∫ z, φ z ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) ≤
        √(2 * γ * Cd η lam γ ^ 2 * (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x) / T) *
          (1 + √(2 * (1 + γ ^ 2 * Cd η lam γ ^ 2) / (γ * T))) := by
  obtain ⟨g1, g2⟩ := DuoSize.target_grad T γ0 h e
  refine ⟨?_, fun t t0 => lead γ0 (Cd_pos T.pos γ0) t0 g1 (g2 z0)⟩
  rw [mul_assoc (2 * γ)]
  exact mul_le_mul_of_nonneg_left g1 (by positivity)

/-- **Part (iii).** For `Hess U ≥ m > 0` the leading term is at most `(τ Var f / T)^(1/2)` with `τ = max (2 / γ) (2 γ / m)`, and
the first two terms of part (i) are at most `(τ Var f / T)^(1/2) (1 + (2 (1 + γ² C²) / (γ T))^(1/2))` with
`C = max (1 / γ) (1 / √m)`. The batch does not enter. -/
theorem third {S : ℕ → ℝ} {m : ℝ} (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    (hs : Force s S) (m0 : 0 < m) (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (γ0 : 0 < γ)
    (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (e : ∀ z, gen s γ φ z = f z.1 - c)
    (z0 : ∫ z, φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = 0) :
    2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) ≤ max (2 / γ) (2 * γ / m) *
        ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) ∧
      ∀ T, 0 < T → √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) / T) +
          2 / T * √(∫ z, φ z ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) ≤
        √(max (2 / γ) (2 * γ / m) * (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x) / T) *
          (1 + √(2 * (1 + γ ^ 2 * max (1 / γ) (1 / √m) ^ 2) / (γ * T))) := by
  rw [← tau_low m0 γ0, ← Cd_low m0 γ0]
  exact third_all (target_low hU gr hs m0 lo) γ0 h e z0

end third

/-! ### Runs of the algorithm -/

section runs
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {κ γ : ℝ} {s : E → E} {ξ : ι → E → E} {U : E → ℝ} {w' : ι → ℝ}

/-- **The explicit error of averages of Algorithm 2** for a target with `Hess U ≥ η` and the Poincaré constant `lam`, at every
friction. The time per independent draw is `2 γ K²` with `K = Cd η lam γ`. -/
theorem explicit {η lam : ℝ} (T : Target U s η lam) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i)
    (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w' i • ξ i x = 0) (hν : ∀ b, ν.real {b} = pp (pr w') b) :
    Explicit.{w} (J := J) ν κ γ w' s ξ (volume.tilted fun x => -U x) (Cd η lam γ) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  exact combine γ0 (Cd_pos T.pos γ0) (TavgAlgo.algo2.{w} γ0 T.smooth T.grad hs α0 inw κ0 hN w0 w1 hξ mz hν)
    (DuoSize.algo_size T γ0 κ0 hN w0 w1 hξ mz hν) fun φ f t e => DuoSize.target_grad T γ0 t e

/-- **The explicit error of averages of Algorithm 2 for `Hess U ≥ m > 0`**, at every friction. By `tau_low` the time per
independent draw is `max (2 / γ) (2 γ / m)`. -/
theorem explicit_low {S : ℕ → ℝ} {m : ℝ} (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S)
    (m0 : 0 < m) (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w' i • ξ i x = 0)
    (hν : ∀ b, ν.real {b} = pp (pr w') b) :
    Explicit.{w} (J := J) ν κ γ w' s ξ (volume.tilted fun x => -U x) (max (1 / γ) (1 / √m)) := by
  rw [← Cd_low m0 γ0]; exact explicit (target_low hU gr hs m0 lo) γ0 κ0 hN w0 w1 hξ mz hν

end runs

section models
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {κ γ : ℝ}

/-- **Log-concave likelihoods with bounded scores and a Gaussian prior** with precision `lam`. The data points are drawn with
equal probabilities, and the constant is `max (1 / γ) (1 / √lam)`, whatever the data. -/
theorem concave [Nonempty ι] {l : ι → E → ℝ} {r : ι → E → E} (hl : ∀ i, ContDiff ℝ ∞ (l i)) (hr : ∀ i, BD (r i))
    (gr : ∀ i x w, fderiv ℝ (l i) x w = -⟪r i x, w⟫) (cc : ∀ i x w, 0 ≤ -⟪fderiv ℝ (r i) x w, w⟫) {lam : ℝ} (l0 : 0 < lam)
    (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → ι) × (J → ι))) (_ : IsProbabilityMeasure ν),
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      Explicit.{w} (J := J) ν κ γ (fun _ => (Fintype.card ι : ℝ)⁻¹) (LogisticBias.full r lam) (err r)
        (volume.tilted fun x => -(∑ i, l i x + lam / 2 * ‖x‖ ^ 2)) (max (1 / γ) (1 / √lam)) := by
  obtain ⟨ν, hν, h, -⟩ := TavgCor.concave.{w} (J := J) hl hr gr cc l0 γ0 κ0 hN
  obtain ⟨w0, w1, bξ, mz⟩ := DuoSize.err_ok hr
  refine ⟨ν, hν, h, ?_⟩
  rw [← Cd_low l0 γ0]
  exact explicit (concave_target hl hr gr cc l0) γ0 κ0 hN w0 w1 bξ mz h

/-- **Logistic regression with a Gaussian prior** of precision `lam`: the explicit error of averages of Algorithm 2 at every
friction. The time per independent draw is `max (2 / γ) (2 γ / lam)`, whatever the data. -/
theorem logistic [Nonempty ι] (a : ι → E) (y : ι → ℝ) {lam : ℝ} (l0 : 0 < lam) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → ι) × (J → ι))) (_ : IsProbabilityMeasure ν),
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      Explicit.{w} (J := J) ν κ γ (fun _ => (Fintype.card ι : ℝ)⁻¹) (LogisticBias.full (fun i => score (a i) (y i)) lam)
        (err fun i => score (a i) (y i))
        (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2)) (max (1 / γ) (1 / √lam)) :=
  concave (l := fun i => loss (a i) (y i)) (fun i => LogisticBias.loss_smooth _ _) (fun i => LogisticBias.score_bd _ _)
    (fun i => LogisticBias.loss_grad _ _) (fun i x w => logistic_concave _ _ x w) l0 γ0 κ0 hN

end models

end RTS.DuoAvg
