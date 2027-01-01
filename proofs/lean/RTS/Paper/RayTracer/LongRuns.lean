import RTS.Paper.RayTracer.Lemmas
import RTS.LargeData.AllTimes.LongRunsTheorem

/-!
# Averages over long runs for functions with several values (`thm:s-strong`(iii), a statement of the Online Supplement)

The part (ii) of Theorem 4 is a statement about `D` averages at once, one for each coordinate. The Online Supplement proves it for all functions `f` with
values in a Euclidean space, and `StrongNoise.lean` applies this to `f(x) = (g_1(x_1), …, g_D(x_D)) / (2 √D)`. Its statement there:

> **Theorem (Strong noise, full version).** Let `x₀ ~ π` and let `u₀` be uniform and independent of `x₀`. […]
>
> (ii) Let `m |a|² ≤ aᵀ H(x) a ≤ M |a|²` for all `x, a ∈ ℝ^D` with `m > 0`, let `κ = M/m`, and let
> `γ ≥ min{3 √M max{(κ - 1)^{1/3}, κ - 1}, 2 M/√m}`. There are a constant `C`
> that depends only on `m`, `M` and `γ`, and for every integer `r ≥ 1` a constant `C_r` that also depends on `r`, such that with `Ξ_r(t) = C ε + C_r t ε^r` for all
> `n ≥ 1` […]
>
> (iii) In the setting of (ii) let `f : ℝ^D → ℝ^q` satisfy `|f(x) - f(y)| ≤ min{1, D^{-1/2} |x - y|}` for all `x` and `y`. Then, with constants that do not
> depend on `f` or on `q ≥ 1`, `|E f(x_n) - E_π f|² ≤ Ξ_r(n h)` and `E |(1/n) ∑_{k=1}^n f(x_k) - E_π f|² ≤ Ξ_r(n h) + C/(n h)`.

Here `ε = 1/D + h²`, `H` is the Hessian of `L`, and the setting is that of Theorem 4: standard normal errors, `D ≥ 2`, `h ≤ 1`, no full refreshes, and fixed
frictions `γ_n, γ_r ≥ 0` with the sum `γ > 0`.

**Where to look.** `long_runs` at the end is the part (iii). The constants do not depend on the target, on `D`, `q`, `h` and `n`, and they do not depend on the
way in which `γ` is split into `γ_n` and `γ_r`. `average` is the bound for the average from every start with a bounded density.

**Steps of the proof**, as in the supplement. The comparison chain alternates Hamiltonian motion with the friction and the pushes of the Langevin equation. It
keeps the distribution `π ⊗ N(0, I)`. The first two steps are theorems of the archive about the chains alone, without a function `f`.
1. The ray tracer stays close to the comparison chain with the same random numbers (`lem:s-long-distance`, here `LngMain.long_of`).
2. Two copies of the comparison chain with the same random numbers approach each other (`lem:s-two-copies`, here `LngFor.forget` and `copies_near`).
3. Let `f_0 = f - E_π f`, and let `g_j(w)` be the mean of `f_0` after `j` steps from the state `w`. For two independent stationary starts `w` and `w'` the second
   step gives `2 E |g_j(w)|² = E |g_j(w) - g_j(w')|² ≤ C (1 - c h)^j` (`later_means`). The file works with the components of `f`.
4. The Cauchy-Schwarz inequality bounds the covariance of `f_0` at two times with the distance `j` by `C (1 - c h)^{j/2}` (`lag_sum`), and the sum over all
   pairs of times by `C n/h` (`sum_second_moment`, `comparison_sum`).
5. The error of the average is at most the distance of the two chains plus the error along the comparison chain (`mean_error`, `coupled_average`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.Paper.RayTracer.LongRuns

open RandomStep RateTransport RateStationary RateEss BigCostSum BigCostPath LngSum
open GrowRuns (run)
open GelRun (run_joint)
open CostSequential (draws)

/-! ### Sums along a stationary run, for a finite family of functions -/

section Sums

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ] {G : Z → W → Z}
variable {μs : Measure Z} [IsProbabilityMeasure μs] {c r : ℝ} {ι : Type*} [Fintype ι] {f : ι → Z → ℝ}

/-- **Two copies come together.** `Q` is the joint distribution of the starts, and the copies use the same random numbers. The mean of
`∑ i, (f i (X_j) - f i (X'_j))²` is at most `c² (1 - r)^j`. -/
def NearAll (ρ : Measure W) (G : Z → W → Z) (f : ι → Z → ℝ) (c r : ℝ) (Q : Measure (Z × Z)) : Prop :=
  ∀ j : ℕ, ∫⁻ q, ENNReal.ofReal (∑ i, (f i q.1 - f i q.2) ^ 2) ∂((Pk2 ρ G ^ j : Kernel (Z × Z) (Z × Z)) ∘ₘ Q) ≤ ENNReal.ofReal (c ^ 2 * (1 - r) ^ j)

/-- The means after `n` steps as functions of the start. The sum of their second moments is at most `c² (1 - r)^n`. -/
theorem later_means (mG : Measurable fun q : Z × W => G q.1 q.2) (mf : ∀ i, Measurable (f i)) (inv : Pk ρ G ∘ₘ μs = μs) (f2 : ∀ i, MemLp (f i) 2 μs)
    (f0 : ∀ i, ∫ z, f i z ∂μs = 0) (r1 : r ≤ 1) (hs : NearAll ρ G f c r (μs.prod μs)) (n : ℕ) :
    (∀ i, MemLp (up (Pk ρ G) (f i) n) 2 μs) ∧ ∑ i, ∫ z, up (Pk ρ G) (f i) n z ^ 2 ∂μs ≤ c ^ 2 * (1 - r) ^ n := by
  have mk := rk_markov (ν := ρ) mG
  have mkn := RateTransport.pow_markov (Pk ρ G) n
  have invn := inv_pow inv n
  have p0 : 0 ≤ (1 - r) ^ n := pow_nonneg (by linarith) n
  have m1 : (μs.prod μs).map Prod.fst = μs := by simp
  have m2 : (μs.prod μs).map Prod.snd = μs := by simp
  have u2 : ∀ i, MemLp (up (Pk ρ G) (f i) n) 2 μs := fun i => (up_memLp mG (mf i) n (by rw [invn]; exact f2 i)).2
  have mean : ∀ i, ∫ z, up (Pk ρ G) (f i) n z ∂μs = 0 := fun i => by
    have := int_comp (Pk ρ G ^ n : Kernel Z Z) μs (f := f i) (by rw [invn]; exact (f2 i).integrable one_le_two)
    rw [invn, f0 i] at this
    exact this.symm
  have pos : ∀ i, 0 ≤ ∫ z, up (Pk ρ G) (f i) n z ^ 2 ∂μs := fun i => integral_nonneg fun _ => sq_nonneg _
  have k : ∀ i, ENNReal.ofReal (2 * ∫ z, up (Pk ρ G) (f i) n z ^ 2 ∂μs) ≤
      ∫⁻ q, ENNReal.ofReal ((f i q.1 - f i q.2) ^ 2) ∂((Pk2 ρ G ^ n : Kernel (Z × Z) (Z × Z)) ∘ₘ (μs.prod μs)) := fun i => by
    obtain ⟨j, e⟩ := two_copies (u2 i)
    rw [mean i] at e
    simp only [sub_zero] at e
    rw [← e, ofReal_integral_eq_lintegral_ofReal j (.of_forall fun x => sq_nonneg _)]
    exact up_pair mG (mf i) (Q := μs.prod μs) n (by rw [m1, invn]; exact f2 i) (by rw [m2, invn]; exact f2 i)
  have mq : ∀ i, Measurable fun q : Z × Z => ENNReal.ofReal ((f i q.1 - f i q.2) ^ 2) := fun i =>
    ((((mf i).comp measurable_fst).sub ((mf i).comp measurable_snd)).pow_const 2).ennreal_ofReal
  have s : ENNReal.ofReal (∑ i, 2 * ∫ z, up (Pk ρ G) (f i) n z ^ 2 ∂μs) ≤ ENNReal.ofReal (c ^ 2 * (1 - r) ^ n) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg zero_le_two (pos i)]
    refine (sum_le_sum fun i _ => k i).trans (le_trans (le_of_eq ?_) (hs n))
    rw [← lintegral_finsetSum _ fun i _ => mq i]
    exact lintegral_congr fun q => (ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _).symm
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_sum] at s
  have p : 0 ≤ ∑ i, ∫ z, up (Pk ρ G) (f i) n z ^ 2 ∂μs := sum_nonneg fun i _ => pos i
  exact ⟨u2, by linarith⟩

/-- **The sum of the autocovariances at the lag `n`** is at most `c² (1 - r)^{n/2}`. -/
theorem lag_sum (mG : Measurable fun q : Z × W => G q.1 q.2) (mf : ∀ i, Measurable (f i)) (inv : Pk ρ G ∘ₘ μs = μs) (f2 : ∀ i, MemLp (f i) 2 μs)
    (f0 : ∀ i, ∫ z, f i z ∂μs = 0) (c0 : 0 ≤ c) (r1 : r ≤ 1) (hs : NearAll ρ G f c r (μs.prod μs)) (n : ℕ) :
    ∑ i, ∫ z, f i z * up (Pk ρ G) (f i) n z ∂μs ≤ c ^ 2 * √(1 - r) ^ n := by
  have a := (later_means mG mf inv f2 f0 r1 hs 0).2
  obtain ⟨u2, b⟩ := later_means mG mf inv f2 f0 r1 hs n
  simp only [up_zero (mf _), pow_zero, mul_one] at a
  have p1 : ∀ i, 0 ≤ ∫ z, f i z ^ 2 ∂μs := fun i => integral_nonneg fun _ => sq_nonneg _
  have p2 : ∀ i, 0 ≤ ∫ z, up (Pk ρ G) (f i) n z ^ 2 ∂μs := fun i => integral_nonneg fun _ => sq_nonneg _
  have one : ∀ i, ∫ z, f i z * up (Pk ρ G) (f i) n z ∂μs ≤ √(∫ z, f i z ^ 2 ∂μs) * √(∫ z, up (Pk ρ G) (f i) n z ^ 2 ∂μs) := fun i =>
    (le_abs_self _).trans (abs_prod_le (f2 i) (u2 i) (sqrt_nonneg _) (sqrt_nonneg _) (sq_sqrt (p1 i)).ge (sq_sqrt (p2 i)).ge)
  have e : √((1 - r) ^ n) = √(1 - r) ^ n := by
    rw [← sqrt_sq (pow_nonneg (sqrt_nonneg (1 - r)) n), ← pow_mul, mul_comm n 2, pow_mul, sq_sqrt (by linarith)]
  calc ∑ i, ∫ z, f i z * up (Pk ρ G) (f i) n z ∂μs
      ≤ ∑ i, √(∫ z, f i z ^ 2 ∂μs) * √(∫ z, up (Pk ρ G) (f i) n z ^ 2 ∂μs) := sum_le_sum fun i _ => one i
    _ ≤ √(∑ i, ∫ z, f i z ^ 2 ∂μs) * √(∑ i, ∫ z, up (Pk ρ G) (f i) n z ^ 2 ∂μs) := sum_sqrt_mul_sqrt_le _ p1 p2
    _ ≤ √(c ^ 2) * √(c ^ 2 * (1 - r) ^ n) := mul_le_mul (sqrt_le_sqrt a) (sqrt_le_sqrt b) (sqrt_nonneg _) (sqrt_nonneg _)
    _ = c ^ 2 * √(1 - r) ^ n := by rw [sqrt_mul (sq_nonneg c), sqrt_sq c0, e]; ring

/-- **The second moment of a sum along a stationary run** grows at most linearly with the number of steps. -/
theorem sum_second_moment (mG : Measurable fun q : Z × W => G q.1 q.2) (mf : ∀ i, Measurable (f i)) (inv : Pk ρ G ∘ₘ μs = μs)
    (f2 : ∀ i, MemLp (f i) 2 μs) (f0 : ∀ i, ∫ z, f i z ∂μs = 0) (c0 : 0 ≤ c) (r0 : 0 < r) (r1 : r ≤ 1) (hs : NearAll ρ G f c r (μs.prod μs)) :
    (∀ (a : ι) (i : ℕ), MemLp (fun o : Z × (ℕ → W) => f a (run G o.1 o.2 i)) 2 (μs.prod (draws ρ))) ∧ ∀ k : ℕ,
      ∑ a, ∫ o : Z × (ℕ → W), (∑ j ∈ range k, f a (run G o.1 o.2 (j + 1))) ^ 2 ∂μs.prod (draws ρ) ≤ k * (4 * c ^ 2 / r) := by
  obtain ⟨q0, q1, q2, -⟩ := gap_sq r0 r1
  have hA := fun n => lag_sum mG mf inv f2 f0 c0 r1 hs n
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 - r) := ⟨_, rfl⟩
  rw [← hq] at q0 q1 q2
  simp only [← hq] at hA
  have fi : ∀ (a : ι) (i : ℕ), MemLp (f a) 2 ((Pk ρ G ^ i : Kernel Z Z) ∘ₘ μs) := fun a i => by rw [inv_pow inv i]; exact f2 a
  have L : ∀ (a : ι) (i : ℕ), MemLp (fun o : Z × (ℕ → W) => f a (run G o.1 o.2 i)) 2 (μs.prod (draws ρ)) := fun a i =>
    (run_memLp mG (mf a) μs i).mpr (fi a i)
  -- the autocovariances
  obtain ⟨A, hAd⟩ : ∃ A : ι → ℕ → ℝ, A = fun a n => ∫ z, f a z * up (Pk ρ G) (f a) n z ∂μs := ⟨_, rfl⟩
  have two : ∀ (a : ι) (i n : ℕ), ∫ o : Z × (ℕ → W), f a (run G o.1 o.2 i) * f a (run G o.1 o.2 (i + n)) ∂μs.prod (draws ρ) = A a n := fun a i n => by
    rw [mean_two mG (mf a) μs i n (fi a _) (fi a _), inv_pow inv i, hAd]
  have hA' : ∀ n, ∑ a, A a n ≤ c ^ 2 * q ^ n := fun n => by rw [hAd]; exact hA n
  -- one more term of the sum
  have more : ∀ (a : ι) (k : ℕ), ∫ o : Z × (ℕ → W), (∑ j ∈ range (k + 1), f a (run G o.1 o.2 (j + 1))) ^ 2 ∂μs.prod (draws ρ) =
      ∫ o : Z × (ℕ → W), (∑ j ∈ range k, f a (run G o.1 o.2 (j + 1))) ^ 2 ∂μs.prod (draws ρ) + A a 0 + 2 * ∑ i ∈ range k, A a (k - i) := fun a k => by
    have i1 : ∀ i, Integrable (fun o : Z × (ℕ → W) => f a (run G o.1 o.2 (i + 1)) * f a (run G o.1 o.2 (k + 1))) (μs.prod (draws ρ)) :=
      fun i => (L a _).integrable_mul (L a _)
    have M : MemLp (fun o : Z × (ℕ → W) => ∑ j ∈ range k, f a (run G o.1 o.2 (j + 1))) 2 (μs.prod (draws ρ)) := memLp_finsetSum _ fun j _ => L a (j + 1)
    have e : ∀ o : Z × (ℕ → W), (∑ j ∈ range (k + 1), f a (run G o.1 o.2 (j + 1))) ^ 2 = (∑ j ∈ range k, f a (run G o.1 o.2 (j + 1))) ^ 2 +
        f a (run G o.1 o.2 (k + 1)) ^ 2 + 2 * ∑ j ∈ range k, f a (run G o.1 o.2 (j + 1)) * f a (run G o.1 o.2 (k + 1)) := fun o => by
      rw [sum_range_succ, ← sum_mul]; ring
    have d : ∫ o : Z × (ℕ → W), f a (run G o.1 o.2 (k + 1)) ^ 2 ∂μs.prod (draws ρ) = A a 0 := by
      have := two a (k + 1) 0
      simpa only [add_zero, ← pow_two] using this
    have v : ∀ i ∈ range k, ∫ o : Z × (ℕ → W), f a (run G o.1 o.2 (i + 1)) * f a (run G o.1 o.2 (k + 1)) ∂μs.prod (draws ρ) = A a (k - i) := fun i hi => by
      have := two a (i + 1) (k - i)
      rwa [show i + 1 + (k - i) = k + 1 by have := mem_range.mp hi; omega] at this
    simp only [e]
    rw [int3 M.integrable_sq (L a (k + 1)).integrable_sq ((integrable_finsetSum _ fun i _ => i1 i).const_mul 2), integral_const_mul,
      integral_finsetSum _ fun i _ => i1 i, d, sum_congr rfl v]
  refine ⟨L, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [more]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, Finset.sum_comm (f := fun a i => A a (k - i))]
    have g := geo_back q0 k
    have v : ∑ i ∈ range k, ∑ a, A a (k - i) ≤ c ^ 2 * ∑ i ∈ range k, q ^ (k - i) := by
      rw [mul_sum]; exact sum_le_sum fun i _ => hA' (k - i)
    have d := hA' 0
    rw [pow_zero, mul_one] at d
    obtain ⟨H, hH⟩ : ∃ H, H = ∑ i ∈ range k, q ^ (k - i) := ⟨_, rfl⟩
    rw [← hH] at v g
    have b : 1 + 2 * H ≤ 4 / r := by
      rw [le_div_iff₀ r0]
      have r' : r = (1 - q) * (1 + q) := by linarith [q2, (by ring : (1 - q) * (1 + q) = 1 - q ^ 2)]
      have g' : (1 + 2 * H) * (1 - q) ≤ 1 + q := by linarith
      calc (1 + 2 * H) * r = (1 + 2 * H) * (1 - q) * (1 + q) := by rw [r']; ring
        _ ≤ (1 + q) * (1 + q) := by gcongr
        _ ≤ 4 := by nlinarith
    have w : c ^ 2 * (1 + 2 * H) ≤ 4 * c ^ 2 / r := by
      calc _ ≤ c ^ 2 * (4 / r) := by gcongr
        _ = _ := by ring
    push_cast
    linarith

end Sums

/-! ### The error of an average -/

section Error

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The error of an average**, split into the distance of two sequences and the error of the second one. -/
theorem split_error {N : ℕ} (hN : 1 ≤ N) (A B : ℕ → F) (g : ℕ → ℝ) (a : F) (H : ∀ j, ‖A j - B j‖ ^ 2 ≤ g j) :
    ‖(N : ℝ)⁻¹ • ∑ j ∈ range N, A j - a‖ ^ 2 ≤ 2 / N * ∑ j ∈ range N, g j + 2 / N ^ 2 * ‖∑ j ∈ range N, (B j - a)‖ ^ 2 := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (N : ℝ)⁻¹ • ∑ j ∈ range N, A j - a = (N : ℝ)⁻¹ • ∑ j ∈ range N, (A j - B j) + (N : ℝ)⁻¹ • ∑ j ∈ range N, (B j - a) := by
    have : (N : ℝ)⁻¹ • (N • a) = a := by rw [← Nat.cast_smul_eq_nsmul ℝ N a, smul_smul, inv_mul_cancel₀ n0.ne', one_smul]
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, smul_sub, smul_sub, this]
    abel
  have c1 : ‖∑ j ∈ range N, (A j - B j)‖ ^ 2 ≤ N * ∑ j ∈ range N, g j := by
    calc ‖∑ j ∈ range N, (A j - B j)‖ ^ 2 ≤ (∑ j ∈ range N, ‖A j - B j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (range N).card * ∑ j ∈ range N, ‖A j - B j‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ N * ∑ j ∈ range N, g j := by rw [card_range]; gcongr with j; exact H j
  have t : ∀ x y : F, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y => by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have s : ∀ x : F, ‖(N : ℝ)⁻¹ • x‖ ^ 2 = 1 / N ^ 2 * ‖x‖ ^ 2 := fun x => by
    rw [norm_smul, norm_inv, Real.norm_natCast, mul_pow, _root_.inv_pow, one_div]
  rw [e]
  refine (t _ _).trans ?_
  rw [s, s]
  calc _ ≤ 2 * (1 / N ^ 2 * (N * ∑ j ∈ range N, g j)) + 2 * (1 / N ^ 2 * ‖∑ j ∈ range N, (B j - a)‖ ^ 2) := by gcongr
    _ = _ := by field_simp

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The mean of the squared error of an average. The sequences `A` and `B` are close, and `K` bounds the means of the squared distances. -/
theorem mean_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B : ℕ → Ω → F} {g : ℕ → Ω → ℝ} (mB : ∀ j, Measurable (B j))
    (mg : ∀ j, Measurable (g j)) (g0 : ∀ j o, 0 ≤ g j o) (H : ∀ j o, ‖A j o - B j o‖ ^ 2 ≤ g j o) {N : ℕ} (hN : 1 ≤ N) (a : F) {K : ℝ≥0∞}
    (hK : ∀ j ∈ range N, ∫⁻ o, ENNReal.ofReal (g j o) ∂P ≤ K) :
    ∫⁻ o, ENNReal.ofReal (‖(N : ℝ)⁻¹ • ∑ j ∈ range N, A j o - a‖ ^ 2) ∂P ≤
      2 * K + ENNReal.ofReal (2 / N ^ 2) * ∫⁻ o, ENNReal.ofReal (‖∑ j ∈ range N, (B j o - a)‖ ^ 2) ∂P := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have mG : ∀ j, Measurable fun o => ENNReal.ofReal (g j o) := fun j => (mg j).ennreal_ofReal
  have m1 : Measurable fun o => ∑ j ∈ range N, ENNReal.ofReal (g j o) := Finset.measurable_sum _ fun j _ => mG j
  have m2 : Measurable fun o => ENNReal.ofReal (‖∑ j ∈ range N, (B j o - a)‖ ^ 2) :=
    ((Finset.measurable_sum _ fun j _ => (mB j).sub_const a).norm.pow_const 2).ennreal_ofReal
  have pt : ∀ o, ENNReal.ofReal (‖(N : ℝ)⁻¹ • ∑ j ∈ range N, A j o - a‖ ^ 2) ≤ ENNReal.ofReal (2 / N) * ∑ j ∈ range N, ENNReal.ofReal (g j o) +
      ENNReal.ofReal (2 / N ^ 2) * ENNReal.ofReal (‖∑ j ∈ range N, (B j o - a)‖ ^ 2) := fun o => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => g0 j o, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (sum_nonneg fun j _ => g0 j o)) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (split_error hN (fun j => A j o) (fun j => B j o) (fun j => g j o) a fun j => H j o)
  have c : ENNReal.ofReal (2 / N) * ∑ _j ∈ range N, K = 2 * K := by
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ n0.ne',
      ENNReal.ofReal_ofNat]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m2, lintegral_finsetSum _ fun j _ => mG j, ← c]
  exact add_le_add (mul_le_mul_right (sum_le_sum hK) _) le_rfl

/-- The squared distance of two means is at most the mean squared distance. -/
theorem two_means {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → F} (mA : Measurable A) (mB : Measurable B)
    (iA : Integrable A P) (iB : Integrable B P) :
    ENNReal.ofReal (‖∫ o, A o ∂P - ∫ o, B o ∂P‖ ^ 2) ≤ ∫⁻ o, ENNReal.ofReal (‖A o - B o‖ ^ 2) ∂P := by
  rw [← integral_sub iA iB]
  exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2)).trans (jens (mA.sub mB).norm)

/-- The mean of a function of a measure preserving map. -/
theorem mean_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {T : Ω → Ω'} (hT : MeasurePreserving T P Q)
    {g : Ω' → F} (mg : Measurable g) : ∫ o, g (T o) ∂P = ∫ y, g y ∂Q := by
  rw [← hT.map_eq, integral_map hT.measurable.aemeasurable mg.aestronglyMeasurable]

end Error

/-! ### The functions `f` -/

section Functions

open GelRay (gap)
open Sampler (Phase)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → F}

/-- **The functions of the statement**: `|f(x) - f(y)| ≤ min{1, D^{-1/2} |x - y|}` for a function `f` with values in a Euclidean space `F`. -/
def Moderate (f : E → F) : Prop := ∀ x y, ‖f x - f y‖ ≤ min 1 (‖x - y‖ / √(dim E))

theorem Moderate.cont (hf : Moderate f) : Continuous f := by
  refine LipschitzWith.continuous (K := (√(dim E))⁻¹.toNNReal) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), ← div_eq_inv_mul]
  exact (hf x y).trans (min_le_right _ _)

theorem Moderate.sq (hf : Moderate f) (x y : E) : ‖f x - f y‖ ^ 2 ≤ min 1 (‖x - y‖ ^ 2 / dim E) := by
  have D0 : (0 : ℝ) ≤ dim E := Nat.cast_nonneg _
  have t0 : 0 ≤ ‖x - y‖ / √(dim E) := by positivity
  have c0 : 0 ≤ min 1 (‖x - y‖ / √(dim E)) := le_min zero_le_one t0
  refine (pow_le_pow_left₀ (norm_nonneg _) (hf x y) 2).trans (le_min (pow_le_one₀ c0 (min_le_left _ _)) ?_)
  refine (pow_le_pow_left₀ c0 (min_le_right _ _) 2).trans (le_of_eq ?_)
  rw [div_pow, sq_sqrt D0]

theorem Moderate.of_gap (hf : Moderate f) (z : Phase E) (w : E × E) : ‖f z.1 - f w.1‖ ^ 2 ≤ min 1 (gap z w) := by
  refine (hf.sq _ _).trans (min_le_min le_rfl ?_)
  rw [gap]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (Nat.cast_nonneg _)

theorem Moderate.of_dst (hf : Moderate f) (w w' : E × E) : ‖f w.1 - f w'.1‖ ^ 2 ≤ LngFor.dst w w' := by
  refine ((hf.sq _ _).trans (min_le_right _ _)).trans ?_
  rw [LngFor.dst]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (Nat.cast_nonneg _)

theorem Moderate.bdd (hf : Moderate f) (x : E) : ‖f x‖ ≤ ‖f 0‖ + 1 := by
  have a := (hf x 0).trans (min_le_left _ _)
  have b := norm_sub_norm_le (f x) (f 0)
  linarith

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem Moderate.int (hf : Moderate f) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} (mX : Measurable X) :
    Integrable (fun o => f (X o)) P :=
  .of_bound (hf.cont.measurable.comp mX).aestronglyMeasurable (‖f 0‖ + 1) (.of_forall fun _ => hf.bdd _)

/-- The squared error of an average is at most one. -/
theorem Moderate.error_one (hf : Moderate f) {ν : Measure E} [IsProbabilityMeasure ν] {N : ℕ} (hN : 1 ≤ N) (x : ℕ → E) :
    ‖(N : ℝ)⁻¹ • ∑ j ∈ range N, f (x j) - ∫ y, f y ∂ν‖ ^ 2 ≤ 1 := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have i1 : Integrable f ν := hf.int measurable_id
  have one : ∀ z, ‖f z - ∫ y, f y ∂ν‖ ≤ 1 := fun z => by
    have e : f z - ∫ y, f y ∂ν = ∫ y, (f z - f y) ∂ν := by rw [integral_sub (integrable_const _) i1]; simp
    rw [e]
    refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun y => (hf z y).trans (min_le_left _ _))).trans (le_of_eq ?_)
    rw [one_mul, probReal_univ]
  have e : (N : ℝ)⁻¹ • ∑ j ∈ range N, f (x j) - ∫ y, f y ∂ν = (N : ℝ)⁻¹ • ∑ j ∈ range N, (f (x j) - ∫ y, f y ∂ν) := by
    have : (N : ℝ)⁻¹ • (N • ∫ y, f y ∂ν) = ∫ y, f y ∂ν := by
      rw [← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, inv_mul_cancel₀ n0.ne', one_smul]
    rw [sum_sub_distrib, sum_const, card_range, smul_sub, this]
  have b : ‖∑ j ∈ range N, (f (x j) - ∫ y, f y ∂ν)‖ ≤ N := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => one (x j)).trans (le_of_eq ?_))
    simp
  rw [e, norm_smul, norm_inv, Real.norm_natCast]
  refine pow_le_one₀ (by positivity) ?_
  rw [inv_mul_eq_div, div_le_one n0]
  exact b

end Functions

/-! ### The comparison chain and the ray tracer in the units of the archive -/

section Chains

open Sampler GelScore GelRay GelPrRay LngDefs LngClose LngFor LngTwo LngCor LngRec
open LngMain (good long_of)
open LngAvg (cV)
open GelRun (run_pres)
open GelMain (start start_meas start_law)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {f : E → F}
variable {s : E → E} {U : E → ℝ} {m M γ h c₁ c₂ : ℝ} {k : LngDefs.Num}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- **Two copies of the comparison chain** with independent stationary starts and the same random numbers come together, measured by the components of `f`. -/
theorem copies_near {ι : Type*} [Fintype ι] (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (h0 : 0 < h)
    (hh : h ≤ hr m M γ k.ε) (hf : Moderate f) (a : F) (b : OrthonormalBasis ι ℝ F) :
    NearAll ((stdGaussian E).prod (stdGaussian E)) (refP s γ h c₁ c₂) (fun i (w : E × E) => ⟪b i, f w.1 - a⟫) √(cF k * cD m M) (rt m M γ k.ε * h)
      (((law U).prod (stdGaussian E)).prod ((law U).prod (stdGaussian E))) := by
  have := T.prob
  intro j
  have mG : Measurable fun q : (E × E) × (E × E) => refP s γ h c₁ c₂ q.1 q.2 := refP_meas T.toTar.fld
  have mT := two_meas mG mG
  have c0 := mul_pos (cF_pos ok T.m0 T.M0 g0) (cD_pos T.m0 T.M0)
  have e : (Pk2 ((stdGaussian E).prod (stdGaussian E)) (refP s γ h c₁ c₂) ^ j : Kernel ((E × E) × (E × E)) ((E × E) × (E × E))) ∘ₘ
      (((law U).prod (stdGaussian E)).prod ((law U).prod (stdGaussian E))) =
        ((((law U).prod (stdGaussian E)).prod ((law U).prod (stdGaussian E))).prod (draws ((stdGaussian E).prod (stdGaussian E)))).map
          (fun o => run (two (refP s γ h c₁ c₂) (refP s γ h c₁ c₂)) o.1 o.2 j) := (BigWinGlue.law_run mT _ j).symm
  have en : ∀ q : (E × E) × (E × E), ∑ i, (⟪b i, f q.1.1 - a⟫ - ⟪b i, f q.2.1 - a⟫) ^ 2 = ‖f q.1.1 - f q.2.1‖ ^ 2 := fun q => by
    rw [← b.sum_sq_inner_right]
    refine sum_congr rfl fun i _ => ?_
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  simp only [en]
  have mf := hf.cont.measurable
  have mg : Measurable fun q : (E × E) × (E × E) => ENNReal.ofReal (‖f q.1.1 - f q.2.1‖ ^ 2) :=
    (((mf.comp measurable_fst.fst).sub (mf.comp measurable_snd.fst)).norm.pow_const 2).ennreal_ofReal
  have mr := run_joint mT j
  have mgr : Measurable fun o : ((E × E) × (E × E)) × (ℕ → E × E) =>
      ENNReal.ofReal (‖f (run (two (refP s γ h c₁ c₂) (refP s γ h c₁ c₂)) o.1 o.2 j).1.1 -
        f (run (two (refP s γ h c₁ c₂) (refP s γ h c₁ c₂)) o.1 o.2 j).2.1‖ ^ 2) := mg.comp mr
  rw [e, lintegral_map mg mr, sq_sqrt c0.le, lintegral_prod _ mgr.aemeasurable]
  have L := forget (c₁ := c₁) (c₂ := c₂) T hD g0 ok h0 hh (κ := 1) (ρ := (law U).prod (stdGaussian E)) (by rw [one_smul]) j
  rw [one_mul] at L
  refine le_trans (lintegral_mono fun q => lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) L
  rw [run_two]
  exact hf.of_dst _ _

/-- **The second moment of a sum along a stationary run of the comparison chain.** -/
theorem comparison_sum (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (h0 : 0 < h) (hh : h ≤ hr m M γ k.ε)
    (hs : c₁ ^ 2 + c₂ ^ 2 = 1) (hf : Moderate f) (N : ℕ) :
    ∫⁻ q, ENNReal.ofReal (‖∑ j ∈ range N, (f (run (refP s γ h c₁ c₂) q.1 q.2 (j + 1)).1 - ∫ x, f x ∂law U)‖ ^ 2)
        ∂((law U).prod (stdGaussian E)).prod (draws ((stdGaussian E).prod (stdGaussian E))) ≤
      ENNReal.ofReal (N * (4 * (cF k * cD m M) / (rt m M γ k.ε * h))) := by
  have := T.prob
  obtain ⟨t0, t1⟩ := rate_le ok T.m0 T.mM h0 hh
  have c0 := mul_pos (cF_pos ok T.m0 T.M0 g0) (cD_pos T.m0 T.M0)
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ x, f x ∂law U := ⟨_, rfl⟩
  obtain ⟨b, -⟩ : ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F, b = stdOrthonormalBasis ℝ F := ⟨_, rfl⟩
  have mG : Measurable fun q : (E × E) × (E × E) => refP s γ h c₁ c₂ q.1 q.2 := refP_meas T.toTar.fld
  have mφ : ∀ i, Measurable fun w : E × E => ⟪b i, f w.1 - a⟫ := fun i =>
    (continuous_const.inner ((hf.cont.comp continuous_fst).sub continuous_const)).measurable
  have bd : ∀ i (w : E × E), ‖⟪b i, f w.1 - a⟫‖ ≤ ‖f 0‖ + 1 + ‖a‖ := fun i w => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [b.norm_eq_one i, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hf.bdd _) le_rfl)
  have φ2 : ∀ i, MemLp (fun w : E × E => ⟪b i, f w.1 - a⟫) 2 ((law U).prod (stdGaussian E)) := fun i =>
    .of_bound (mφ i).aestronglyMeasurable _ (.of_forall (bd i))
  have φ0 : ∀ i, ∫ w : E × E, ⟪b i, f w.1 - a⟫ ∂(law U).prod (stdGaussian E) = 0 := fun i => by
    have e : ∫ w : E × E, f w.1 ∂(law U).prod (stdGaussian E) = a := by rw [ha]; exact mean_comp measurePreserving_fst hf.cont.measurable
    have j := hf.int (P := (law U).prod (stdGaussian E)) measurable_fst
    have j' : Integrable (fun w : E × E => f w.1 - a) ((law U).prod (stdGaussian E)) := j.sub (integrable_const a)
    rw [integral_inner j' (b i), integral_sub j (integrable_const _), e]
    simp
  have inv := GsrDrift.stat_rk mG (refP_pres (c₁ := c₁) (c₂ := c₂) T.toTar g0.le h0.le hs).map_eq
  obtain ⟨L, R⟩ := sum_second_moment mG mφ inv φ2 φ0 (sqrt_nonneg _) t0 t1 (copies_near (c₁ := c₁) (c₂ := c₂) T hD g0 ok h0 hh hf a b)
  have K := R N
  rw [sq_sqrt c0.le] at K
  have S2 : ∀ i, MemLp (fun o : (E × E) × (ℕ → E × E) => ∑ j ∈ range N, ⟪b i, f (run (refP s γ h c₁ c₂) o.1 o.2 (j + 1)).1 - a⟫) 2
      (((law U).prod (stdGaussian E)).prod (draws ((stdGaussian E).prod (stdGaussian E)))) := fun i => memLp_finsetSum _ fun j _ => L i (j + 1)
  have pt : ∀ o : (E × E) × (ℕ → E × E), ENNReal.ofReal (‖∑ j ∈ range N, (f (run (refP s γ h c₁ c₂) o.1 o.2 (j + 1)).1 - a)‖ ^ 2) =
      ∑ i, ENNReal.ofReal ((∑ j ∈ range N, ⟪b i, f (run (refP s γ h c₁ c₂) o.1 o.2 (j + 1)).1 - a⟫) ^ 2) := fun o => by
    rw [← b.sum_sq_inner_right, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    simp only [inner_sum]
  have mS : ∀ i, Measurable fun o : (E × E) × (ℕ → E × E) =>
      ENNReal.ofReal ((∑ j ∈ range N, ⟪b i, f (run (refP s γ h c₁ c₂) o.1 o.2 (j + 1)).1 - a⟫) ^ 2) := fun i =>
    ((Finset.measurable_sum _ fun j _ => (mφ i).comp (run_joint mG (j + 1))).pow_const 2).ennreal_ofReal
  rw [← ha]
  simp only [pt]
  rw [lintegral_finsetSum _ fun i _ => mS i]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal K)
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _]
  exact sum_congr rfl fun i _ => (ofReal_integral_eq_lintegral_ofReal (S2 i).integrable_sq (.of_forall fun _ => sq_nonneg _)).symm

/-- **The error of the average over the comparison chain** from any start with a density of at most `κ`. -/
theorem comparison_average (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (h0 : 0 < h) (hh : h ≤ hr m M γ k.ε)
    (hs : c₁ ^ 2 + c₂ ^ 2 = 1) {κ : ℝ≥0∞} {ρ : Measure (E × E)} [SFinite ρ] (hρ : ρ ≤ κ • (law U).prod (stdGaussian E)) (hf : Moderate f) {N : ℕ}
    (hN : 1 ≤ N) :
    ENNReal.ofReal (2 / N ^ 2) * ∫⁻ q, ENNReal.ofReal (‖∑ j ∈ range N, (f (run (refP s γ h c₁ c₂) q.1 q.2 (j + 1)).1 - ∫ x, f x ∂law U)‖ ^ 2)
        ∂ρ.prod (draws ((stdGaussian E).prod (stdGaussian E))) ≤ κ * ENNReal.ofReal (cV k m M γ / (N * h)) := by
  have := T.prob
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨-, -, -, -, r0, -⟩ := consts T.m0 T.mM ok.ε0 ok.ε1
  have a : ∫⁻ q, ENNReal.ofReal (‖∑ j ∈ range N, (f (run (refP s γ h c₁ c₂) q.1 q.2 (j + 1)).1 - ∫ x, f x ∂law U)‖ ^ 2)
      ∂ρ.prod (draws ((stdGaussian E).prod (stdGaussian E))) ≤
        κ * ENNReal.ofReal (N * (4 * (cF k * cD m M) / (rt m M γ k.ε * h))) := by
    refine (lintegral_mono' (Measure.prod_mono hρ le_rfl) le_rfl).trans ?_
    rw [Measure.prod_smul_left, lintegral_smul_measure, smul_eq_mul]
    exact mul_le_mul_right (comparison_sum T hD g0 ok h0 hh hs hf N) κ
  refine (mul_le_mul_right a _).trans ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) κ
  rw [cV]
  field_simp; ring

/-- The error of an average for two chains with coupled starts. `K` bounds the mean distance of the chains at the times `1, …, N`. -/
theorem coupled_average {R : Type*} [MeasurableSpace R] {η : Measure R} [IsProbabilityMeasure η] {A : Phase E → R → Phase E} {G : E × E → R → E × E}
    (mA : Measurable fun q : Phase E × R => A q.1 q.2) (mG : Measurable fun q : (E × E) × R => G q.1 q.2) {μ : Measure (Phase E)} [SFinite μ]
    (hf : Moderate f) {N : ℕ} (hN : 1 ≤ N) (a : F) {K : ℝ≥0∞}
    (hK : ∀ j ∈ range N, ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (min 1 (gap (run A q.1 ω (j + 1)) (run G (start q) ω (j + 1)))) ∂draws η
      ∂μ.prod (stdGaussian E) ≤ K) :
    ∫⁻ q, ENNReal.ofReal (‖(N : ℝ)⁻¹ • ∑ j ∈ range N, f (run A q.1 q.2 (j + 1)).1 - a‖ ^ 2) ∂μ.prod (draws η) ≤ 2 * K +
      ENNReal.ofReal (2 / N ^ 2) * ∫⁻ q, ENNReal.ofReal (‖∑ j ∈ range N, (f (run G q.1 q.2 (j + 1)).1 - a)‖ ^ 2)
        ∂((μ.prod (stdGaussian E)).map start).prod (draws η) := by
  have mf := hf.cont.measurable
  have t₀ : MeasurePreserving (start : Phase E × E → E × E) (μ.prod (stdGaussian E)) ((μ.prod (stdGaussian E)).map start) := ⟨start_meas, rfl⟩
  have t₁ : MeasurePreserving (Prod.map Prod.fst id : (Phase E × E) × (ℕ → R) → Phase E × (ℕ → R)) ((μ.prod (stdGaussian E)).prod (draws η))
      (μ.prod (draws η)) := measurePreserving_fst.prod (MeasurePreserving.id _)
  have t₂ : MeasurePreserving (Prod.map start id : (Phase E × E) × (ℕ → R) → (E × E) × (ℕ → R)) ((μ.prod (stdGaussian E)).prod (draws η))
      (((μ.prod (stdGaussian E)).map start).prod (draws η)) := t₀.prod (MeasurePreserving.id _)
  have m1 : Measurable fun q : Phase E × (ℕ → R) => ENNReal.ofReal (‖(N : ℝ)⁻¹ • ∑ j ∈ range N, f (run A q.1 q.2 (j + 1)).1 - a‖ ^ 2) :=
    ((((Finset.measurable_sum _ fun j _ => mf.comp (run_joint mA (j + 1)).fst).const_smul _).sub_const a).norm.pow_const 2).ennreal_ofReal
  have m2 : Measurable fun q : (E × E) × (ℕ → R) => ENNReal.ofReal (‖∑ j ∈ range N, (f (run G q.1 q.2 (j + 1)).1 - a)‖ ^ 2) :=
    ((Finset.measurable_sum _ fun j _ => (mf.comp (run_joint mG (j + 1)).fst).sub_const a).norm.pow_const 2).ennreal_ofReal
  rw [← t₁.lintegral_comp m1, ← t₂.lintegral_comp m2]
  refine mean_error (A := fun j (o : (Phase E × E) × (ℕ → R)) => f (run A o.1.1 o.2 (j + 1)).1)
    (B := fun j (o : (Phase E × E) × (ℕ → R)) => f (run G (start o.1) o.2 (j + 1)).1)
    (g := fun j o => min 1 (gap (run A o.1.1 o.2 (j + 1)) (run G (start o.1) o.2 (j + 1))))
    (fun j => (mf.comp (run_joint mG (j + 1)).fst).comp t₂.measurable) (fun j => LngAvg.gap_run_meas mA mG (j + 1))
    (fun j o => le_min zero_le_one (gap_nonneg _ _)) (fun j o => hf.of_gap _ _) hN a fun j hj => ?_
  rw [lintegral_prod _ (LngAvg.gap_run_meas mA mG (j + 1)).ennreal_ofReal.aemeasurable]
  exact hK j hj

/-- **Averages along a run of the ray tracer** in the units of the archive. The start has a density of at most `κ` with respect to `π ⊗ Unif`. The mean
squared error of the average over the positions after the steps `1, …, N` has a part from the distance of the two chains and a statistical part of the order
`1/(N h)`. -/
theorem average (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (st : k.Step.{u} m M γ) (h0 : 0 < h) (h1 : h ≤ 1)
    (hc : 0 ≤ c₁) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) {κ : ℝ≥0∞} {μ : Measure (Phase E)} [IsProbabilityMeasure μ] (hμ : μ ≤ κ • (law U).prod (unif E))
    (hf : Moderate f) {p : ℕ} (p1 : 1 ≤ p) {N : ℕ} (hN : 1 ≤ N) :
    ∫⁻ q, ENNReal.ofReal (‖(N : ℝ)⁻¹ • ∑ j ∈ range N, f (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd))) q.1 q.2 (j + 1)).1 -
        ∫ x, f x ∂law U‖ ^ 2) ∂μ.prod (draws ((stdGaussian E).prod (stdGaussian E))) ≤
      κ * ENNReal.ofReal (cT k m M γ * (1 / dd + h ^ 2) + 2 * cB k M p * (N * h) * (1 / dd + h ^ 2) ^ p + cV k m M γ / (N * h)) := by
  have := T.prob
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have M0 := T.M0
  have go := good ok T.m0 M0 g0
  have A0 := cA_nonneg go M0.le
  have B0 := cB_nonneg go M0.le p
  have c0 := mul_pos (cF_pos ok T.m0 T.M0 g0) (cD_pos T.m0 T.M0)
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨-, -, r0, -, t0, -⟩ := consts T.m0 T.mM ok.ε0 ok.ε1
  have V0 : 0 < cV k m M γ := by unfold cV; positivity
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have κ1 := LngCor.one_le hμ
  have x1 : 0 ≤ 2 * cA k M * (1 / dd + h ^ 2) + 1 / hr m M γ k.ε ^ 2 * (1 / dd) := by positivity
  have x2 : 0 ≤ 2 * cB k M p * (N * h) * (1 / dd + h ^ 2) ^ p := by positivity
  have x3 : 0 ≤ cV k m M γ / (N * h) := by positivity
  have x4 : 0 ≤ 1 / hr m M γ k.ε ^ 2 * h ^ 2 := by positivity
  have e0 : cT k m M γ * (1 / dd + h ^ 2) = 2 * cA k M * (1 / dd + h ^ 2) + 1 / hr m M γ k.ε ^ 2 * (1 / dd) + 1 / hr m M γ k.ε ^ 2 * h ^ 2 := by
    rw [cT]; ring
  rcases lt_or_ge (hr m M γ k.ε) h with hh | hh
  · -- For large steps the bound holds because the error is at most one.
    refine (lintegral_mono fun q => ENNReal.ofReal_le_ofReal (hf.error_one hN _)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    refine large_step ok T.m0 T.mM hh κ1 le_rfl ?_
    rw [e0]; linarith
  · have R := comparison_average T hD g0 ok h0 hh hs (start_dens T hD hμ) hf hN
    have L : ∀ j ∈ range N, ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (min 1 (gap (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd))) q.1 ω (j + 1))
        (run (refP s γ h c₁ c₂) (start q) ω (j + 1)))) ∂draws ((stdGaussian E).prod (stdGaussian E)) ∂μ.prod (stdGaussian E) ≤
          κ * ENNReal.ofReal (cA k M * (1 / dd + h ^ 2) + cB k M p * (N * h) * (1 / dd + h ^ 2) ^ p) := fun j hj => by
      refine (long_of T hD g0 ok st h0 h1 hc hs hμ p1 (j + 1)).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) κ)
      have : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast mem_range.mp hj
      gcongr
    refine (coupled_average (rayP_meas T.cont) (refP_meas T.toTar.fld) hf hN _ L).trans ((add_le_add le_rfl R).trans ?_)
    have two : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by simp
    rw [mul_left_comm 2 κ, ← mul_add, two, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) κ
    have e3 : 0 ≤ 1 / hr m M γ k.ε ^ 2 * (1 / dd) := by positivity
    rw [e0]
    linarith

/-- **The mean after `n` steps** from the start `π ⊗ Unif`, in the units of the archive. -/
theorem mean_at (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (st : k.Step.{u} m M γ) (h0 : 0 < h) (h1 : h ≤ 1)
    (hc : 0 ≤ c₁) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) (hf : Moderate f) {p : ℕ} (p1 : 1 ≤ p) (n : ℕ) :
    ‖∫ q, f (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd))) q.1 q.2 n).1
        ∂((law U).prod (unif E)).prod (draws ((stdGaussian E).prod (stdGaussian E))) - ∫ x, f x ∂law U‖ ^ 2 ≤
      cA k M * (1 / dd + h ^ 2) + cB k M p * (n * h) * (1 / dd + h ^ 2) ^ p := by
  have := T.prob
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have M0 := T.M0
  have go := good ok T.m0 M0 g0
  have A0 := cA_nonneg go M0.le
  have B0 := cB_nonneg go M0.le p
  have mf := hf.cont.measurable
  have mA := rayP_meas (h := h) (σ := √(2 * (c₁ ^ 2 * γ) / h)) (ν := c₂ * (√(2 * γ * h) / √dd)) T.cont
  have mG : Measurable fun q : (E × E) × (E × E) => refP s γ h c₁ c₂ q.1 q.2 := refP_meas T.toTar.fld
  have L := long_of T hD g0 ok st h0 h1 hc hs (κ := 1) (μ := (law U).prod (unif E)) (by rw [one_smul]) p1 n
  rw [one_mul] at L
  -- Both means are means over the same start and the same random numbers.
  have m1 : Measurable fun o : ((Phase E) × E) × (ℕ → E × E) => (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd))) o.1.1 o.2 n).1 :=
    ((run_joint mA n).comp (measurable_fst.fst.prodMk measurable_snd)).fst
  have m2 : Measurable fun o : ((Phase E) × E) × (ℕ → E × E) => (run (refP s γ h c₁ c₂) (start o.1) o.2 n).1 :=
    ((run_joint mG n).comp ((start_meas.comp measurable_fst).prodMk measurable_snd)).fst
  have eA := mean_comp (P := (((law U).prod (unif E)).prod (stdGaussian E)).prod (draws ((stdGaussian E).prod (stdGaussian E))))
    (Q := ((law U).prod (unif E)).prod (draws ((stdGaussian E).prod (stdGaussian E))))
    (measurePreserving_fst.prod (MeasurePreserving.id _))
    (g := fun q : Phase E × (ℕ → E × E) => f (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd))) q.1 q.2 n).1)
    (mf.comp (run_joint mA n).fst)
  have eB : ∫ o, f (run (refP s γ h c₁ c₂) (start o.1) o.2 n).1
      ∂(((law U).prod (unif E)).prod (stdGaussian E)).prod (draws ((stdGaussian E).prod (stdGaussian E))) = ∫ x, f x ∂law U := by
    have a := (start_law (law U)).prod (MeasurePreserving.id (draws ((stdGaussian E).prod (stdGaussian E))))
    have b := run_pres mG (refP_pres (c₁ := c₁) (c₂ := c₂) T.toTar g0.le h0.le hs) n
    exact mean_comp (measurePreserving_fst.comp (b.comp a)) mf
  have J := two_means (P := (((law U).prod (unif E)).prod (stdGaussian E)).prod (draws ((stdGaussian E).prod (stdGaussian E))))
    (mf.comp m1) (mf.comp m2) (hf.int m1) (hf.int m2)
  rw [← eA, ← eB, ← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine J.trans (le_trans ?_ L)
  have m3 : Measurable fun o : ((Phase E) × E) × (ℕ → E × E) =>
      ENNReal.ofReal (‖f (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd))) o.1.1 o.2 n).1 -
        f (run (refP s γ h c₁ c₂) (start o.1) o.2 n).1‖ ^ 2) := (((mf.comp m1).sub (mf.comp m2)).norm.pow_const 2).ennreal_ofReal
  refine (lintegral_prod _ m3.aemeasurable).trans_le ?_
  exact lintegral_mono fun q => lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hf.of_gap _ _)

end Chains

end RTS.Paper.RayTracer.LongRuns

/-! ### The statement in the units of the paper -/

namespace RTS.Paper.RayTracer

open Sampler (Phase)

universe u v

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The assumptions on the score in the form of the archive. -/
theorem tar_of {L : E → ℝ} {M : ℝ} (smooth : ContDiff ℝ 2 L) (int : Integrable fun x => exp (-L x)) (M0 : 0 < M)
    (lip : ∀ x y, ‖score L x - score L y‖ ≤ M * ‖x - y‖) : GelScore.Tar L (score L) M where
  grad x := by
    rw [score, neg_neg]
    exact (smooth.differentiable (by norm_num) x).hasGradientAt
  C1 := by
    have h : ContDiff ℝ 1 (gradient L) :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (smooth.fderiv_right (m := 1) (by norm_num))
    exact h.neg
  M0 := M0
  lip := lip
  int := int

/-- The chain of the paper with noisy scores is the chain of the archive. -/
theorem noisy_path (hD : 2 ≤ Module.finrank ℝ E) {h σ γn : ℝ} (h0 : 0 < h) (hσ : 0 ≤ σ) (e : noiseFriction σ h = γn) (γr : ℝ) (s : E → E)
    (z : Phase E) (ω : ℕ → E × E) (n : ℕ) : path (pass h γr (noisy s σ)) (ofUnit z) ω n =
      ofUnit (GrowRuns.run (GelPrRay.rayP s h √(2 * γn / h) √(2 * γr * h / dim E)) z ω n) := by
  rw [← size_of_friction h0 hσ e]
  exact path_map (fun z ω => pass_eq hD h0 γr σ s z ω) _ _ _

end Bridge

/-- **Averages over long runs** (`thm:s-strong`(iii) of the Online Supplement, the statement in the head of this file). The start and the random numbers have the
distribution `runLaw (equilibrium L) (normalDraws E)`: `x₀ ~ π`, a uniform direction, and independent standard normal vectors in every step. The functions have
values in a Euclidean space `F`, which is `ℝ^q` in the text. -/
theorem long_runs {m M γ : ℝ} (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ)
    (hγ : min (3 * √M * max ((M / m - 1) ^ (1 / 3 : ℝ)) (M / m - 1)) (2 * M / √m) ≤ γ) :
    ∃ (C : ℝ) (C' : ℕ → ℝ), 0 ≤ C ∧ (∀ r, 0 ≤ C' r) ∧ ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (L : E → ℝ) (γn γr h σ : ℝ) (f : E → F) (r n : ℕ), 2 ≤ Module.finrank ℝ E → ContDiff ℝ 2 L → (Integrable fun x => exp (-L x)) →
        -- The score has the Lipschitz constant `M`, and the eigenvalues of the Hessian of `L` are at least `m`.
        (∀ x y, ‖score L x - score L y‖ ≤ M * ‖x - y‖) → (∀ x v, m * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient L) x v, v⟫) →
        0 ≤ γn → 0 ≤ γr → γn + γr = γ → 0 < h → h ≤ 1 → 0 ≤ σ → noiseFriction σ h = γn →
        (∀ x y, ‖f x - f y‖ ≤ min 1 (‖x - y‖ / √(dim E))) → 1 ≤ r → 1 ≤ n →
          -- The mean of `f` after `n` steps.
          ‖∫ q, f (path (pass h γr (noisy (score L) σ)) q.1 q.2 n).1 ∂runLaw (equilibrium L) (normalDraws E) - ∫ x, f x ∂target L‖ ^ 2 ≤
            C * (1 / dim E + h ^ 2) + C' r * (n * h) * (1 / dim E + h ^ 2) ^ r ∧
          -- The average of `f` over the steps `1, …, n`.
          ∫⁻ q, ENNReal.ofReal (‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f (path (pass h γr (noisy (score L) σ)) q.1 q.2 (k + 1)).1 -
              ∫ x, f x ∂target L‖ ^ 2) ∂runLaw (equilibrium L) (normalDraws E) ≤
            ENNReal.ofReal (C * (1 / dim E + h ^ 2) + C' r * (n * h) * (1 / dim E + h ^ 2) ^ r + C / (n * h)) := by
  obtain ⟨k, ok, st⟩ := LngStep.one_step.{u} m0 mM g0 hγ
  have M0 : 0 < M := m0.trans_le mM
  have go := LngMain.good ok m0 M0 g0
  have A0 := LngClose.cA_nonneg go M0.le
  have B0 := LngClose.cB_nonneg go M0.le
  have F0 := LngFor.cF_pos ok m0 M0 g0
  have D1 := LngFor.cD_pos m0 M0
  obtain ⟨-, -, r0, -, t0, -⟩ := LngTwo.consts m0 mM ok.ε0 ok.ε1
  have T0 : LngClose.cA k M ≤ LngCor.cT k m M γ := by
    have : 0 ≤ 1 / LngTwo.hr m M γ k.ε ^ 2 := by positivity
    unfold LngCor.cT; linarith
  have V0 : 0 ≤ LngAvg.cV k m M γ := by unfold LngAvg.cV; positivity
  refine ⟨LngCor.cT k m M γ + LngAvg.cV k m M γ, fun r => 2 * LngClose.cB k M r, by linarith, fun r => mul_nonneg zero_le_two (B0 r),
    fun E _ _ _ _ _ F _ _ _ L γn γr h σ f r n hD sm int lip lo gn gr gs h0 h1 hσ e hf r1 n1 => ?_⟩
  borelize F
  have T' := tar_of sm int M0 lip
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have pT : IsProbabilityMeasure (target L) := isProbabilityMeasure_tilted int
  have lo' : ∀ x v, m * ‖v‖ ^ 2 ≤ ⟪-(fderiv ℝ (score L) x v), v⟫ := fun x v => by
    have : fderiv ℝ (score L) x = -fderiv ℝ (gradient L) x := fderiv_neg (f := gradient L)
    have e : -(fderiv ℝ (score L) x v) = fderiv ℝ (gradient L) x v := by
      rw [this]; exact neg_neg (fderiv ℝ (gradient L) x v)
    rw [e]
    exact lo x v
  have T := LngEx.of_hess T' m0 mM lo'
  have hf' : LongRuns.Moderate f := hf
  have mf := hf'.cont.measurable
  have d0 : 0 < dim E := dim_pos hD
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  -- The shares of the friction.
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = √(γn / γ) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = √(γr / γ) := ⟨_, rfl⟩
  have c10 : 0 ≤ c₁ := by rw [hc₁]; exact sqrt_nonneg _
  have c20 : 0 ≤ c₂ := by rw [hc₂]; exact sqrt_nonneg _
  have q1 : c₁ ^ 2 * γ = γn := by rw [hc₁, sq_sqrt (by positivity)]; field_simp
  have q2 : c₂ ^ 2 * γ = γr := by rw [hc₂, sq_sqrt (by positivity)]; field_simp
  have hs : c₁ ^ 2 + c₂ ^ 2 = 1 := by
    have : (c₁ ^ 2 + c₂ ^ 2) * γ = 1 * γ := by rw [add_mul, q1, q2, gs, one_mul]
    exact mul_right_cancel₀ g0.ne' this
  have a := LongRuns.mean_at T hD g0 ok st h0 h1 c10 hs hf' r1 n
  have b := LongRuns.average T hD g0 ok st h0 h1 c10 hs (κ := 1) (μ := (target L).prod (Sampler.unif E)) (by rw [one_smul]; exact le_rfl) hf' r1 n1
  rw [GelPrLang.nu_eq c20 _ d0.le, q1, q2] at a b
  rw [one_mul] at b
  -- The start and the random numbers in the units of the paper.
  have law : runLaw (equilibrium L) (normalDraws E) =
      (runLaw ((target L).prod (Sampler.unif E)) (normalDraws E)).map (Prod.map ofUnit id) := by
    rw [equilibrium, uniformVelocity_eq, prod_ofUnit, runLaw_map ofUnit_meas]
  have mu : Measurable (Prod.map (ofUnit : Phase E → State E) (id : (ℕ → E × E) → ℕ → E × E)) := ofUnit_meas.prodMap measurable_id
  have mp : ∀ i, Measurable fun q : State E × (ℕ → E × E) => f (path (pass h γr (noisy (score L) σ)) q.1 q.2 i).1 := fun i =>
    mf.comp (path_meas (pass_meas h γr (noisy_meas T'.C1.continuous.measurable σ)) i).fst
  have z0 : 0 ≤ 1 / dim E + h ^ 2 := by positivity
  constructor
  · rw [law, integral_map mu.aemeasurable (mp n).aestronglyMeasurable]
    simp only [Prod.map, id, noisy_path hD h0 hσ e]
    refine a.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) z0) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)))
    linarith [B0 r]
  · have ms : Measurable fun q : State E × (ℕ → E × E) => ENNReal.ofReal (‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        f (path (pass h γr (noisy (score L) σ)) q.1 q.2 (k + 1)).1 - ∫ x, f x ∂target L‖ ^ 2) :=
      ((((Finset.measurable_sum _ fun k _ => mp (k + 1)).const_smul _).sub_const _).norm.pow_const 2).ennreal_ofReal
    rw [law, lintegral_map ms mu]
    refine le_trans (le_of_eq ?_) (b.trans (ENNReal.ofReal_le_ofReal (add_le_add (add_le_add ?_ le_rfl) ?_)))
    · refine lintegral_congr fun q => ?_
      simp only [Prod.map, id, noisy_path hD h0 hσ e]
      rfl
    · exact mul_le_mul_of_nonneg_right (by linarith) z0
    · exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end RTS.Paper.RayTracer
