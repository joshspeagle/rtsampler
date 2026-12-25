import RTS.Accuracy.ErrorOfAverages.AlgorithmAverages
import RTS.Accuracy.BiasSize.BiasSizeEveryFriction

/-!
# Explicit constants in the error of averages (paper: `thm:averages`)

`lead`: a bound `G ≤ K² V` for the velocity gradient and a bound `(1 + γ² K²) K² V` for the second moment of the solution make
the first two terms of the error explicit, `V` is the variance of `f`. `Explicit` is the statement for runs of the algorithm with
a constant `K`: `2 γ K²` is the time per independent draw. `explicit` proves it for every target with `Hess U ≥ η` and the
Poincaré constant `lam`, `explicit_low` for `Hess U ≥ m > 0`, where `tau_low` gives `2 γ K² = max (4 / γ) (2 γ / m)`.
`concave` is the case of log-concave likelihoods with bounded scores and a Gaussian prior, and `logistic` logistic regression.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.TavgCor

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds BiasFormula MinibatchBias ExplGrad ExplAlgo
  ExplBound
  TavgChain TavgRun TavgSpace TavgAlgo CutSharp AlgoTwo BatchVar GrowData GrowKernel GrowRuns HypoGrad HypoSize
open NfxBias (One Order2 Order2.unique)
open LogisticBias (err score loss)

universe w

/-! ### The arithmetic of the constants -/

/-- **The two leading terms.** `G` is the mean of `|∇_v φ|²`, `P` the mean of `φ²` and `V` the variance of `f`. -/
theorem lead {G P V K γ T : ℝ} (γ0 : 0 < γ) (K0 : 0 < K) (T0 : 0 < T) (hG : G ≤ K ^ 2 * V)
    (hP : P ≤ (1 + γ ^ 2 * K ^ 2) * K ^ 2 * V) :
    √(2 * γ * G / T) + 2 / T * √P ≤ √(2 * γ * K ^ 2 * V / T) * (1 + √(2 * (1 + γ ^ 2 * K ^ 2) / (γ * T))) := by
  have a : √(2 * γ * G / T) ≤ √(2 * γ * K ^ 2 * V / T) := by
    refine sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ T0.le)
    calc 2 * γ * G ≤ 2 * γ * (K ^ 2 * V) := by gcongr
      _ = 2 * γ * K ^ 2 * V := by ring
  have b : 2 / T * √P ≤ √(2 * γ * K ^ 2 * V / T) * √(2 * (1 + γ ^ 2 * K ^ 2) / (γ * T)) := by
    rw [← sqrt_mul' _ (by positivity), show (2 / T : ℝ) = √((2 / T) ^ 2) from (sqrt_sq (by positivity)).symm,
      ← sqrt_mul (by positivity)]
    refine sqrt_le_sqrt ?_
    calc (2 / T) ^ 2 * P ≤ (2 / T) ^ 2 * ((1 + γ ^ 2 * K ^ 2) * K ^ 2 * V) := by gcongr
      _ = 2 * γ * K ^ 2 * V / T * (2 * (1 + γ ^ 2 * K ^ 2) / (γ * T)) := by field_simp
  linarith

/-- The time per independent draw for `Hess U ≥ m > 0`. -/
theorem tau_low {m γ : ℝ} (m0 : 0 < m) (γ0 : 0 < γ) : 2 * γ * max (√2 / γ) (1 / √m) ^ 2 = max (4 / γ) (2 * γ / m) := by
  have a : max (√2 / γ) (1 / √m) ^ 2 = max ((√2 / γ) ^ 2) ((1 / √m) ^ 2) := by
    rcases le_total (√2 / γ) (1 / √m) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (by positivity) h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (by positivity) h 2)]
  rw [a, mul_max_of_nonneg _ _ (by positivity)]
  congr 1
  · rw [div_pow, sq_sqrt zero_le_two]; field_simp; norm_num
  · rw [div_pow, sq_sqrt m0.le]; ring

/-- With the default friction `7 / 10` and `Hess U ≥ 1` the time per independent draw is at most `40 / 7 < 5.72`. -/
theorem tau_default {m : ℝ} (m1 : 1 ≤ m) : 2 * (7 / 10) * max (√2 / (7 / 10)) (1 / √m) ^ 2 = 40 / 7 ∧ (40 / 7 : ℝ) < 5.72 := by
  have m0 : 0 < m := by linarith
  refine ⟨?_, by norm_num⟩
  rw [tau_low m0 (by norm_num), max_eq_left]
  · norm_num
  · rw [div_le_div_iff₀ m0 (by norm_num)]; nlinarith

/-! ### The statement -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]

/-- **The explicit statement** for runs of the algorithm with the target `pr`, the scores `s y + ξ i y` with the probabilities
`w i`, and a constant `K`. The number `h²|b|` is the size of the leading bias. -/
def Explicit (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (κ γ : ℝ) (w' : ι → ℝ) (s : E → E) (ξ : ι → E → E)
    (pr : Measure E) (K : ℝ) : Prop :=
  ∃ h₂, 0 < h₂ ∧ (∀ h, 0 < h → h ≤ h₂ → One {0} (Pk s (nB ξ) ν (KB κ fun _ => ξ) γ h)) ∧
    ∀ f : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) → ∃ b,
      Order2 {0} pr (Pk s (nB ξ) ν (KB κ fun _ => ξ) γ) h₂ f b ∧
      |b| ≤ K * √(∫ x, (f x - ∫ y, f y ∂pr) ^ 2 ∂pr) *
        √(∫ x, (‖dd s w' ξ (2 * Fintype.card J) x‖ ^ 2 + 2 * G3 s w' ξ (2 * Fintype.card J) x) ∂pr) ∧
      (∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
        (ℱ : Filtration ℕ m0) (μ : Measure (E × E)) (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        IsProbabilityMeasure μ → Stat {0} (Pk s (nB ξ) ν (KB κ fun _ => ξ) γ h) μ →
        Run Q ℱ (fun i y => s y + ξ i y) ν h γ κ μ u z → ∀ k : ℕ, 0 < k →
        MemLp (fun o => (∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) 2 Q ∧
        √(∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
          √(2 * γ * K ^ 2 * (∫ x, (f x - ∫ y, f y ∂pr) ^ 2 ∂pr) / (k * h)) *
            (1 + √(2 * (1 + γ ^ 2 * K ^ 2) / (γ * (k * h)))) + h ^ 2 * |b| +
            C * (h / √(k * h) + h / (k * h) + h ^ 3)) ∧
      ∀ θ, 0 < θ → ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
        [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (z₀ : E × E) (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        Run Q ℱ (fun i y => s y + ξ i y) ν h γ κ (dirac z₀) u z → ∀ k : ℕ, 0 < k →
        MemLp (fun o => (∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) 2 Q ∧
        √(∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
          √(2 * γ * K ^ 2 * (∫ x, (f x - ∫ y, f y ∂pr) ^ 2 ∂pr) / (k * h)) + h ^ 2 * |b| +
            C * exp (θ * ‖z₀‖ ^ 2) * (1 / (k * h) + h / √(k * h) + h ^ 3)

variable [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {κ γ : ℝ} {s : E → E} {ξ : ι → E → E} {U : E → ℝ} {w' : ι → ℝ}

omit [MeasurableSingletonClass ((J → ι) × (J → ι))] in
/-- **From the two bounds for the solution to the explicit statement.** `Ha` is the theorem for runs, `Hs` the bound for the
bias coefficient, and `Hg` contains the bounds for the velocity gradient and for the second moment of the solution. -/
theorem combine {K : ℝ} (γ0 : 0 < γ) (K0 : 0 < K) (Ha : AveragesRun.{w} (J := J) ν κ γ s ξ (volume.tilted fun x => -U x))
    (Hs : Size (J := J) U s w' ξ ν κ γ K)
    (Hg : ∀ (φ : E × E → ℝ) (f : E → ℝ), Test (fun z : E × E => ‖z‖ ^ 2) {0} φ →
      (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -U x) →
      ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
          K ^ 2 * ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) ∧
        (∫ z, φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = 0 →
          ∫ z, φ z ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤ (1 + γ ^ 2 * K ^ 2) * K ^ 2 *
            ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x))) :
    Explicit.{w} (J := J) ν κ γ w' s ξ (volume.tilted fun x => -U x) K := by
  obtain ⟨h₂, h20, O, A⟩ := Ha
  obtain ⟨h₁, h10, _, F⟩ := Hs
  refine ⟨min h₂ h₁, lt_min h20 h10, fun h k0 k1 => O h k0 (k1.trans (min_le_left _ _)), fun f hf => ?_⟩
  obtain ⟨φ, t, e, c⟩ := (A f hf).1
  obtain ⟨b, -, O2, ⟨C, C0, H⟩, D⟩ := (A f hf).2 φ t e
  obtain ⟨-, b', -, O2', -, sb⟩ := F f hf
  obtain ⟨g1, g2⟩ := Hg φ f t e
  have m0 : 0 < min h₂ h₁ := lt_min h20 h10
  have bb : b = b' := Order2.unique m0 (fun h k0 k1 => (O h k0 (k1.trans (min_le_left _ _))).1) (O2.mono (min_le_left _ _))
    (O2'.mono (min_le_right _ _))
  refine ⟨b, O2.mono (min_le_left _ _), bb ▸ sb, ⟨C, C0, fun h k0 k1 {Ω m0} Q _ ℱ μ u z hμ sμ hR k hk => ?_⟩, fun θ θ0 => ?_⟩
  · obtain ⟨i1, i2⟩ := H h k0 (k1.trans (min_le_left _ _)) Q ℱ μ u z hμ sμ hR k hk
    have T0 : 0 < (k : ℝ) * h := mul_pos (by exact_mod_cast hk) k0
    exact ⟨i1, i2.trans (by gcongr; exact lead γ0 K0 T0 g1 (g2 c))⟩
  · obtain ⟨C, C0, H⟩ := D θ θ0
    refine ⟨C, C0, fun h k0 k1 {Ω m0} Q _ ℱ z₀ u z hR k hk => ?_⟩
    obtain ⟨i1, i2⟩ := H h k0 (k1.trans (min_le_left _ _)) Q ℱ z₀ u z hR k hk
    have T0 : 0 < (k : ℝ) * h := mul_pos (by exact_mod_cast hk) k0
    refine ⟨i1, i2.trans ?_⟩
    have : 2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) ≤
        2 * γ * K ^ 2 * (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x) := by
      rw [mul_assoc (2 * γ)]; gcongr
    gcongr

/-- The constant is positive. -/
theorem Cg_pos {η lam γ : ℝ} (l0 : 0 < lam) (γ0 : 0 < γ) : 0 < Cg η lam γ := by unfold Cg; positivity

/-- **The explicit error of averages of Algorithm 2** for a target with `Hess U ≥ η` and the Poincaré constant `lam`, at every
friction. The time per independent draw is `2 γ K²` with `K = Cg η lam γ`. -/
theorem explicit {η lam : ℝ} (T : Target U s η lam) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i)
    (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w' i • ξ i x = 0) (hν : ∀ b, ν.real {b} = pp (pr w') b) :
    Explicit.{w} (J := J) ν κ γ w' s ξ (volume.tilted fun x => -U x) (Cg η lam γ) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  exact combine γ0 (Cg_pos T.pos γ0) (TavgAlgo.algo2.{w} γ0 T.smooth T.grad hs α0 inw κ0 hN w0 w1 hξ mz hν)
    (algo_size T γ0 κ0 hN w0 w1 hξ mz hν) fun φ f t e => space_grad T.smooth T.grad hs α0 inw T.hess T.pos T.poinc γ0 t e

/-- **The explicit error of averages of Algorithm 2 for `Hess U ≥ m > 0`**, at every friction. By `tau_low` the time per
independent draw is `max (4 / γ) (2 γ / m)`. -/
theorem explicit_low {S : ℕ → ℝ} {m : ℝ} (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S)
    (m0 : 0 < m) (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w' i • ξ i x = 0)
    (hν : ∀ b, ν.real {b} = pp (pr w') b) :
    Explicit.{w} (J := J) ν κ γ w' s ξ (volume.tilted fun x => -U x) (max (√2 / γ) (1 / √m)) := by
  rw [← Cg_low m0 γ0]; exact explicit (target_low hU gr hs m0 lo) γ0 κ0 hN w0 w1 hξ mz hν

/-! ### Bayesian models -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The score computed from the data point `i` is `N` times its own score plus the score of the prior. -/
theorem datum_score [Nonempty ι] (r : ι → E → E) (lam : ℝ) (i : ι) (y : E) :
    LogisticBias.full r lam y + err r i y = (Fintype.card ι : ℝ) • r i y - lam • y := by
  unfold LogisticBias.full err; abel

/-- **Log-concave likelihoods with bounded scores and a Gaussian prior** with precision `lam`. The data points are drawn with
equal probabilities, and the constant is `max (√2 / γ) (1 / √lam)`, whatever the data. -/
theorem concave [Nonempty ι] {l : ι → E → ℝ} {r : ι → E → E} (hl : ∀ i, ContDiff ℝ ∞ (l i)) (hr : ∀ i, BD (r i))
    (gr : ∀ i x w, fderiv ℝ (l i) x w = -⟪r i x, w⟫) (cc : ∀ i x w, 0 ≤ -⟪fderiv ℝ (r i) x w, w⟫) {lam : ℝ} (l0 : 0 < lam)
    (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → ι) × (J → ι))) (_ : IsProbabilityMeasure ν),
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      Explicit.{w} (J := J) ν κ γ (fun _ => (Fintype.card ι : ℝ)⁻¹) (LogisticBias.full r lam) (err r)
        (volume.tilted fun x => -(∑ i, l i x + lam / 2 * ‖x‖ ^ 2)) (max (√2 / γ) (1 / √lam)) := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have w0 : ∀ _ : ι, 0 ≤ (Fintype.card ι : ℝ)⁻¹ := fun _ => by positivity
  have w1 : ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by simp [N0]
  have bP : BD fun x => ∑ i, r i x := BD.sum fun i _ => hr i
  have bξ : ∀ i, BD (err r i) := fun i => ((hr i).smul _).sub bP
  have mz : ∀ x, ∑ i, (Fintype.card ι : ℝ)⁻¹ • err r i x = 0 := fun x => by
    simp only [err, ← smul_sum, smul_sub, sum_sub_distrib, sum_const, card_univ]
    rw [smul_smul, inv_mul_cancel₀ N0, one_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ N0, one_smul, sub_self]
  have pp0 : ∀ b : (J → ι) × (J → ι), 0 ≤ pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b := fun b =>
    mul_nonneg (prod_nonneg fun j _ => w0 (b.1 j)) (prod_nonneg fun j _ => w0 (b.2 j))
  have pr1 : ∑ β : J → ι, pr (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) β = 1 := pr_sum w1
  have pp1 : ∑ b : (J → ι) × (J → ι), pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b = 1 := by
    simp only [pp, Fintype.sum_prod_type, ← mul_sum, pr1, mul_one]
  obtain ⟨ν, hν, h⟩ := law_batch pp0 pp1
  refine ⟨ν, hν, h, ?_⟩
  rw [← Cg_low l0 γ0]
  exact explicit (concave_target hl hr gr cc l0) γ0 κ0 hN w0 w1 bξ mz h

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The likelihood of logistic regression is log-concave. -/
theorem logistic_concave (a : E) (y : ℝ) (x w : E) : 0 ≤ -⟪fderiv ℝ (score a y) x w, w⟫ := by
  have d : HasFDerivAt (score a y) (((-(sigmoid (-(y * ⟪a, x⟫)) * (1 - sigmoid (-(y * ⟪a, x⟫)))) * y ^ 2) •
      innerSL ℝ a).smulRight a) x := by
    have h1 : HasFDerivAt (fun x => -(y * ⟪a, x⟫)) (-(y • innerSL ℝ a)) x := ((innerSL ℝ a).hasFDerivAt.const_mul y).neg
    have h2 := ((hasDerivAt_sigmoid (-(y * ⟪a, x⟫))).comp_hasFDerivAt x h1).mul_const y
    refine (h2.smul_const a).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, _root_.neg_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1; ring
  rw [d.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
  have q := (RateExample.quarter (-(y * ⟪a, x⟫))).1
  have : 0 ≤ sigmoid (-(y * ⟪a, x⟫)) * (1 - sigmoid (-(y * ⟪a, x⟫))) * (y ^ 2 * ⟪a, w⟫ ^ 2) := by positivity
  linarith

/-- **Logistic regression with a Gaussian prior** of precision `lam`: the explicit error of averages of Algorithm 2 at every
friction. The time per independent draw is `max (4 / γ) (2 γ / lam)`, whatever the data. -/
theorem logistic [Nonempty ι] (a : ι → E) (y : ι → ℝ) {lam : ℝ} (l0 : 0 < lam) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → ι) × (J → ι))) (_ : IsProbabilityMeasure ν),
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      Explicit.{w} (J := J) ν κ γ (fun _ => (Fintype.card ι : ℝ)⁻¹) (LogisticBias.full (fun i => score (a i) (y i)) lam)
        (err fun i => score (a i) (y i))
        (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2)) (max (√2 / γ) (1 / √lam)) :=
  concave (l := fun i => loss (a i) (y i)) (fun i => LogisticBias.loss_smooth _ _) (fun i => LogisticBias.score_bd _ _)
    (fun i => LogisticBias.loss_grad _ _) (fun i x w => logistic_concave _ _ x w) l0 γ0 κ0 hN

omit [DecidableEq J] [MeasurableSingletonClass ((J → ι) × (J → ι))] [Fintype ι] in
/-- **The hypotheses on a run can hold.** From every probability measure, in particular from a stationary law and from every
point, there is a run of the algorithm. -/
theorem runs_exist {h : ℝ} (O : One {0} (Pk s (nB (J := J) ξ) ν (KB κ fun _ => ξ) γ h)) :
    (∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Stat {0} (Pk s (nB (J := J) ξ) ν (KB κ fun _ => ξ) γ h) μ ∧
      ∃ (Q : Measure ((E × E) × (ℕ → ((J → ι) × (J → ι)) × E))) (ℱ : Filtration ℕ inferInstance) (u : _) (z : _),
        IsProbabilityMeasure Q ∧ Run Q ℱ (fun i y => s y + ξ i y) ν h γ κ μ u z) ∧
      ∀ z₀ : E × E, ∃ (Q : Measure ((E × E) × (ℕ → ((J → ι) × (J → ι)) × E))) (ℱ : Filtration ℕ inferInstance) (u : _) (z : _),
        IsProbabilityMeasure Q ∧ Run Q ℱ (fun i y => s y + ξ i y) ν h γ κ (dirac z₀) u z := by
  refine ⟨?_, fun z₀ => run_exists _ h γ κ (dirac z₀)⟩
  obtain ⟨μ, hμ, sμ⟩ := O.1
  exact ⟨μ, hμ, sμ, run_exists _ h γ κ μ⟩

end RTS.TavgCor
