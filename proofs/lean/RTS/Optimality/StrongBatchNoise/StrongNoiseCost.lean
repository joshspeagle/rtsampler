import RTS.Optimality.StrongBatchNoise.StrongNoiseAlgorithm

/-!
# The cost in gradients of single data points (paper: `cor:strong-cost`)

A run of `k` steps with the batch size `B = 2 |J|` uses `k B` gradients of single data points. The error of one of them has the
covariance `σ₁² I` with `σ₁² = 2 B γn / h`. `cost` says that `k B` times the mean squared error of the average is at most
`σ₁² (γ / γn E |∇_v φ|² + ε)` for all runs with a small step `h`, a long time `T = k h` and a small `T h ^ j`. The batch size
does not appear in this bound.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnCost

open StepExpansion StepBias ChainStep ChainGenerator ChainBounds ExplGrad TavgAlgo GrowData StrnAlgo

universe w

/-- **The arithmetic.** The number `y` is the root mean squared error, `T` the time and `x` the order of the error. -/
theorem square {T y a D x r ε : ℝ} (T0 : 0 < T) (y0 : 0 ≤ y) (a0 : 0 ≤ a) (D0 : 0 ≤ D) (x0 : 0 ≤ x) (r0 : 0 < r) (r1 : r ≤ 1)
    (H : y ≤ √(a / T) + D * (1 / T + x)) (h1 : 1 ≤ r ^ 2 * T) (h2 : T * x ^ 2 ≤ r ^ 2)
    (hr : r * (4 * √a * D + 4 * D ^ 2) ≤ ε) : T * y ^ 2 ≤ a + ε := by
  obtain ⟨t, ht⟩ : ∃ t, t = √T := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact sqrt_pos.mpr T0
  have t2 : t ^ 2 = T := by rw [ht]; exact sq_sqrt T0.le
  have e1 : t * √(a / T) = √a := by rw [sqrt_div a0, ← ht]; field_simp
  have e2 : t * (1 / T) ≤ r := by
    have a1 : t * (1 / T) = 1 / t := by rw [← t2]; field_simp
    rw [a1, div_le_iff₀ t0]
    have : 1 ≤ (r * t) ^ 2 := by rw [mul_pow, t2]; exact h1
    exact (one_le_sq_iff₀ (by positivity)).mp this
  have e3 : t * x ≤ r := by
    refine (pow_le_pow_iff_left₀ (by positivity) r0.le two_ne_zero).mp ?_
    rw [mul_pow, t2]; exact h2
  have b : t * y ≤ √a + 2 * D * r := by
    calc t * y ≤ t * (√(a / T) + D * (1 / T + x)) := by gcongr
      _ = t * √(a / T) + D * (t * (1 / T) + t * x) := by ring
      _ ≤ √a + D * (r + r) := by rw [e1]; gcongr
      _ = _ := by ring
  have s : √a ^ 2 = a := sq_sqrt a0
  have q : 0 ≤ √a := sqrt_nonneg a
  calc T * y ^ 2 = (t * y) ^ 2 := by rw [mul_pow, t2]
    _ ≤ (√a + 2 * D * r) ^ 2 := by gcongr
    _ = a + r * (4 * √a * D + 4 * D ^ 2 * r) := by rw [add_sq, s]; ring
    _ ≤ a + r * (4 * √a * D + 4 * D ^ 2) := by
        have : 4 * D ^ 2 * r ≤ 4 * D ^ 2 := mul_le_of_le_one_right (by positivity) r1
        gcongr
    _ ≤ a + ε := by gcongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]
variable {ν : Measure ((J → ι) × (J → ι))} {κ γr γn : ℝ} {s : E → E} {ξ : ι → E → E} {pr : Measure E} {j : ℕ}

/-- **The cost.** The number of gradients of single data points is `k (2 |J|)`, and `2 (2 |J|) γn / h` is the variance of the error
of one of them in every direction. -/
theorem cost (H : StrongRun.{w} (J := J) ν κ γr γn s ξ pr j) (g1 : 0 ≤ γr) (g2 : 0 < γn) {f : E → ℝ}
    (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1)) {p : ℕ} {A : ℝ} (hA : ∀ x, |f x| ≤ A * (1 + ‖x‖ ^ 2) ^ p)
    {φ : E × E → ℝ} (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (e : ∀ z, gen s (γr + γn) φ z = f z.1 - ∫ x, f x ∂pr)
    (z₀ : E × E) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ k : ℕ, 0 < k → 1 ≤ δ * (k * h) → k * h * h ^ j ≤ δ →
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0)
        (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        Run Q ℱ (fun i y => s y + loud J γn ξ h i y) ν h γr κ (dirac z₀) u z →
        k * (2 * Fintype.card J) * ∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q ≤
          2 * (2 * Fintype.card J) * γn / h * ((γr + γn) / γn * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) + ε) := by
  obtain ⟨h₂, h20, -, C, C0, D⟩ := (H f hf p A hA).2 φ t e 1 one_pos
  obtain ⟨G, hG⟩ : ∃ G, G = ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; exact integral_nonneg fun z => by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (γr + γn) * G := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = C * exp (1 * ‖z₀‖ ^ 2) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * √a * K + 4 * K ^ 2 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = min 1 (min √h₂ (2 * γn * ε / (M + 1))) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r1 : r ≤ 1 := by rw [hr]; exact min_le_left _ _
  have r2 : r ≤ √h₂ := by rw [hr]; exact (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r * M ≤ 2 * γn * ε := by
    have : r ≤ 2 * γn * ε / (M + 1) := by rw [hr]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ (by positivity)).mp this
    nlinarith
  have r4 : r ^ 2 ≤ h₂ := by rw [← sq_sqrt h20.le]; gcongr
  refine ⟨r ^ 2, by positivity, fun h h0 hh k hk c1 c2 {Ω m0} Q _ ℱ u z hR => ?_⟩
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, b⟩ := (D h h0 (hh.trans r4)).2 Q ℱ z₀ u z hR k hk
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q := ⟨_, rfl⟩
  have m0' : 0 ≤ m := by rw [hm]; exact integral_nonneg fun o => by positivity
  rw [← hm, ← hG, ← ha, ← hK] at b
  rw [← hm, ← hG]
  have x2 : (√h ^ j) ^ 2 = h ^ j := by rw [← pow_mul, mul_comm, pow_mul, sq_sqrt h0.le]
  have := square (by positivity) (sqrt_nonneg m) a0 K0 (by positivity) r0 r1 b c1 (by rw [x2]; exact c2) (hM ▸ r3)
  rw [sq_sqrt m0', ha] at this
  have e1 : k * (2 * Fintype.card J) * m = 2 * Fintype.card J / h * (k * h * m) := by field_simp
  have e2 : 2 * (2 * Fintype.card J) * γn / h * ((γr + γn) / γn * G + ε) =
      2 * Fintype.card J / h * (2 * (γr + γn) * G + 2 * γn * ε) := by field_simp
  rw [e1, e2]
  gcongr

end RTS.StrnCost
