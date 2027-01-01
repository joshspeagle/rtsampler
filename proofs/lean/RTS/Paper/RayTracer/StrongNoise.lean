import RTS.Paper.RayTracer.LongRuns
import RTS.Langevin.GeneralTargets.PartialRefreshExamples

/-!
# Strong-noise Langevin limit (`thm:strong`, Theorem 4)

The paper:

> **Theorem 4 (Strong-noise Langevin limit).** Let the score `s` be continuously differentiable with Lipschitz constant `M > 0`, and let the gradient errors
> `ζ` in (7) be standard Gaussian. Run Algorithm 1 without full refreshment from `x₀ ~ π` and a uniform velocity direction, with `h ≤ 1` and fixed frictions
> `γ_n ≥ 0` and `γ_r ≥ 0`, setting `γ = γ_n + γ_r`.
>
> (i) There exists a stationary solution `(X_t, V_t)` of (15), with `X_t ~ π` independent of `V_t ~ N(0, I)` at every `t ≥ 0`, such that for every horizon
> `t_max > 0`, `(1/D) E[|x_n - X_{nh}|² + |v_n - V_{nh}|²] ≤ c₁ (1/D + h²)` for all `n h ≤ t_max`, (16) where the constant `c₁` depends only on `M`, `γ`, and
> `t_max`.
>
> (ii) Suppose in addition that the eigenvalues of `∇²L(x)` lie in `[m, M]` everywhere with `m > 0`, and let `κ = M/m`. If `γ > 0` and `γ ≥ √M min{3 max{(κ -
> 1)^{1/3}, κ - 1}, 2 √κ}`, then for every `r ≥ 1` there exists a constant `c₂` depending only on `m`, `M`, `γ`, and `r` such that `(1/D) ∑_{i=1}^D E((1/n)
> ∑_{k=1}^n g_i(x_{k,i}) - E_π g_i(x_i))² ≤ c₂ (ε + 1/(n h))`, `ε = 1/D + h²`, (17) for all `n` satisfying `n h ≤ ε^{-r}` and all 1-Lipschitz functions `g_1,
> …, g_D : ℝ → [-1, 1]`, where `x_{k,i}` denotes coordinate `i` of `x_k`.

**Where to look.** `LipschitzTarget` is the first assumption, `LangevinSolution` says what a solution of (15) is, and `strong_noise` is the
theorem. The proof of the part (ii) for functions with values in a Euclidean space is in `LongRuns.lean`.

**Notation.** `L` is the negative log density of the target, so `score L` is `s = -∇L`. The noise friction is `noiseFriction σ h = σ² h/2`.
`path (pass h γr (noisy (score L) σ)) z₀ ω n` is the state `(x_n, v_n)` of Algorithm 1 without full refreshes after `n` steps from the state
`z₀` with the random numbers `ω 0, ω 1, …`. `runLaw (equilibrium L) (normalDraws E)` is the distribution of the start and of the random
numbers: `x₀ ~ π`, a uniform direction, and independent standard normal vectors `ζ`, `ξ` in every step.
`∫⁻ a, ENNReal.ofReal (g a) ∂P` is the expectation of `g ≥ 0` in the form that has the value `∞` if the expectation is infinite. The coordinate
`i` of `x` is `⟪b i, x⟫` with an orthonormal basis `b`, whose `D` vectors have the indices `i : Fin (Module.finrank ℝ E)`.

**Differences from the paper.**
* In (i) one solution serves all step sizes `h ≤ 1` at once. The random numbers of the chain with the step `h` are functions of the
  Brownian motions of the solution, and they are written as `ω h`.
* In (i) the start `(X_0, V_0)` is independent of `W`, as is usual for an equation of this form.
* The score of a target has a continuous derivative exactly if `L` has two continuous derivatives. The condition on `L` is used here.
* Either friction can be zero. In (i) both can be zero, and (15) is then the Hamiltonian motion. Without noise and refreshes the chain of (i) is the
  one with exact scores.
* In (ii) the upper bound of the eigenvalues follows from the Lipschitz constant. Both bounds are written down, as in the paper.
* In (ii) `r` can be any real number with `r ≥ 1`.
* The part (ii) holds for the coordinates in every orthonormal basis. The paper takes the standard basis of `ℝ^D`.

**The conditions can hold**, for example for the standard normal target (`strong_noise_normal`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace RTS.Paper.RayTracer

set_option linter.unusedSectionVars false

universe u

/-! ### Definitions for the statement -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The target** `π(x) ∝ e^{-L(x)}` has a score with a continuous derivative and with the Lipschitz constant `M > 0`. -/
structure LipschitzTarget (L : E → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ 2 L
  integrable : Integrable fun x => exp (-L x)
  pos : 0 < M
  lipschitz : ∀ x y, ‖score L x - score L y‖ ≤ M * ‖x - y‖

/-- **`W` is a Brownian motion in `ℝ^D`** on the probability space `(Ω, P)`: its paths are continuous and start at zero, and its increments
`W_{t(n+1)} - W_{t(n)}` over consecutive intervals are independent with the distributions `N(0, (t(n+1) - t(n)) I)`. -/
structure BrownianMotion (W : Ω → ℝ → E) (P : Measure Ω) : Prop where
  measurable : ∀ t, Measurable fun a => W a t
  continuous : ∀ a, Continuous (W a)
  zero : ∀ a, W a 0 = 0
  increments : ∀ t : ℕ → ℝ, 0 ≤ t 0 → Monotone t → P.map (fun a n => W a (t (n + 1)) - W a (t n)) =
    Measure.infinitePi fun n => (stdGaussian E).map fun ζ => √(t (n + 1) - t n) • ζ

/-- **`(X, V)` solves the Langevin equation (15)** with the score `s`, the friction `γ` and the Brownian motion `W`. The start `(X_0, V_0)` is
independent of `W`, and `X_t = X_0 + ∫_0^t V_r dr` and `V_t = V_0 + ∫_0^t (s(X_r) - γ V_r) dr + √(2 γ) W_t` for all `t ≥ 0`. -/
structure LangevinSolution (s : E → E) (γ : ℝ) (W X V : Ω → ℝ → E) (P : Measure Ω) : Prop where
  brownian : BrownianMotion W P
  start : IndepFun (fun a => (X a 0, V a 0)) W P
  continuous : ∀ a, Continuous (X a) ∧ Continuous (V a)
  position : ∀ a t, 0 ≤ t → X a t = X a 0 + ∫ r in (0 : ℝ)..t, V a r
  velocity : ∀ a t, 0 ≤ t → V a t = V a 0 + (∫ r in (0 : ℝ)..t, (s (X a r) - γ • V a r)) + √(2 * γ) • W a t

end Definitions

/-! ### From the archive to these definitions -/

section Bridge

open Sampler (Phase)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem LipschitzTarget.tar {L : E → ℝ} {M : ℝ} (T : LipschitzTarget L M) : GelScore.Tar L (score L) M :=
  tar_of T.smooth T.integrable T.pos T.lipschitz

theorem LipschitzTarget.score_meas {L : E → ℝ} {M : ℝ} (T : LipschitzTarget L M) : Measurable (score L) := T.tar.C1.continuous.measurable

theorem brownian_of {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure A}
    [IsProbabilityMeasure Q] {W : Ω → ℝ → E} (H : GelBm.BM W P) : BrownianMotion (fun p : A × Ω => W p.2) (Q.prod P) where
  measurable t := (H.meas t).comp measurable_snd
  continuous p := H.cont p.2
  zero p := H.zero p.2
  increments t t0 mt := by
    have m : Measurable fun (ω : Ω) (n : ℕ) => W ω (t (n + 1)) - W ω (t n) :=
      measurable_pi_iff.mpr fun n => (H.meas _).sub (H.meas _)
    have e : (Q.prod P).map (fun (p : A × Ω) (n : ℕ) => W p.2 (t (n + 1)) - W p.2 (t n)) =
        P.map fun (ω : Ω) (n : ℕ) => W ω (t (n + 1)) - W ω (t n) := by
      have := Measure.map_map (μ := Q.prod P) m measurable_snd
      rw [measurePreserving_snd.map_eq] at this
      exact this.symm
    rw [e, H.inc t t0 mt]
    exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => stdGaussian E) (f := fun n (z : E) => √(t (n + 1) - t n) • z)
      fun n => by fun_prop

end Bridge

/-! ### The two parts -/

section Parts

open Sampler (Phase)

/-- The part (i) with the constant of the archive. -/
theorem follows_langevin {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {L : E → ℝ} {M γn γr : ℝ} (hD : 2 ≤ Module.finrank ℝ E) (T : LipschitzTarget L M) (gn : 0 ≤ γn) (gr : 0 ≤ γr) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (W X V : Ω → ℝ → E) (z₀ : Ω → State E) (ω : ℝ → Ω → ℕ → E × E),
      IsProbabilityMeasure P ∧ LangevinSolution (score L) (γn + γr) W X V P ∧
      (∀ t, 0 ≤ t → P.map (fun a => (X a t, V a t)) = (target L).prod (stdGaussian E)) ∧
      ∀ h σ : ℝ, 0 < h → h ≤ 1 → 0 ≤ σ → noiseFriction σ h = γn →
        P.map (fun a => (z₀ a, ω h a)) = runLaw (equilibrium L) (normalDraws E) ∧
        ∀ (T₀ : ℝ) (n : ℕ), n * h ≤ T₀ →
          ∫⁻ a, (let z := path (pass h γr (noisy (score L) σ)) (z₀ a) (ω h a) n
            ENNReal.ofReal (1 / dim E * (‖z.1 - X a (n * h)‖ ^ 2 + ‖z.2 - V a (n * h)‖ ^ 2))) ∂P ≤
            ENNReal.ofReal (GelPrLang.cP M (γn + γr) T₀ * (1 / dim E + h ^ 2)) := by
  have T' := T.tar
  obtain ⟨c₁, c₂, c10, c20, cs, e1, e2⟩ := GelPrLang.split gn gr
  obtain ⟨Ω, mΩ, P, W₁, W₂, y, pP, H, hy, my⟩ := GelPrLang.exists_langevin T' (γn + γr) c₁ c₂
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have pT : IsProbabilityMeasure (target L) := isProbabilityMeasure_tilted T.integrable
  have g0 : 0 ≤ γn + γr := by positivity
  have HB := H.comb cs
  let Q : Measure (Phase E × E) := ((target L).prod (Sampler.unif E)).prod (stdGaussian E)
  have pQ : IsProbabilityMeasure Q := inferInstance
  refine ⟨(Phase E × E) × Ω, inferInstance, Q.prod P, fun p t => c₁ • W₁ p.2 t + c₂ • W₂ p.2 t, fun p t => (y p.1 p.2 t).1,
    fun p t => (y p.1 p.2 t).2, fun p => ofUnit p.1.1, fun h p => GelPrLang.nz2 h (W₁ p.2) (W₂ p.2), inferInstance,
    ⟨brownian_of HB, ?_, fun p => ⟨(hy p.1 p.2).1.cx, (hy p.1 p.2).1.cv⟩, fun p t t0 => (hy p.1 p.2).1.hx t t0,
      fun p t t0 => (hy p.1 p.2).1.hv t t0⟩, fun t t0 => ?_, fun h σ h0 h1 hσ e => ⟨?_, fun T₀ n hn => ?_⟩⟩
  · -- The start is independent of the Brownian motion.
    have s : (fun p : (Phase E × E) × Ω => ((y p.1 p.2 0).1, (y p.1 p.2 0).2)) = fun p => GelMain.start p.1 :=
      funext fun p => (hy p.1 p.2).2
    rw [s]
    exact indepFun_prod (X := GelMain.start) (Y := fun ω t => c₁ • W₁ ω t + c₂ • W₂ ω t) GelMain.start_meas
      (measurable_pi_iff.mpr fun t => HB.meas t)
  · exact GelStat.equi_law T' (by omega) g0 HB hy t0 (my t)
  · -- The distribution of the start and of the random numbers of the chain.
    have m1 : Measurable fun q : Phase E × E => (ofUnit q.1 : State E) := ofUnit_meas.comp measurable_fst
    have n2 := H.nz_law h0
    have a1 : Q.map (fun q : Phase E × E => (ofUnit q.1 : State E)) = equilibrium L := by
      have := Measure.map_map (μ := Q) ofUnit_meas (measurable_fst : Measurable (Prod.fst : Phase E × E → Phase E))
      rw [measurePreserving_fst.map_eq] at this
      rw [equilibrium, uniformVelocity_eq, prod_ofUnit]
      exact this.symm
    have k := Measure.map_prod_map Q P m1 n2.measurable
    rw [a1, n2.map_eq] at k
    exact k.symm
  · have b := GelPrLang.langevin T' hD g0 c10 c20 cs H h0 h1 hn (κ := 1) (μ := (target L).prod (Sampler.unif E))
      (by rw [one_smul]; exact le_rfl) hy
    rw [e1, e2, one_mul] at b
    refine le_trans (le_of_eq ?_) b
    have mz : Measurable fun p : (Phase E × E) × Ω =>
        path (pass h γr (noisy (score L) σ)) (ofUnit p.1.1) (GelPrLang.nz2 h (W₁ p.2) (W₂ p.2)) n :=
      (path_meas (pass_meas h γr (noisy_meas T.score_meas σ)) n).comp ((ofUnit_meas.comp (measurable_fst.comp measurable_fst)).prodMk
        ((H.nz_law h0).measurable.comp measurable_snd))
    have mf : Measurable fun p : (Phase E × E) × Ω => ENNReal.ofReal (1 / dim E *
        (‖(path (pass h γr (noisy (score L) σ)) (ofUnit p.1.1) (GelPrLang.nz2 h (W₁ p.2) (W₂ p.2)) n).1 - (y p.1 p.2 (n * h)).1‖ ^ 2 +
          ‖(path (pass h γr (noisy (score L) σ)) (ofUnit p.1.1) (GelPrLang.nz2 h (W₁ p.2) (W₂ p.2)) n).2 - (y p.1 p.2 (n * h)).2‖ ^ 2)) :=
      ((((mz.fst.sub (my (n * h)).fst).norm.pow_const 2).add ((mz.snd.sub (my (n * h)).snd).norm.pow_const 2)).const_mul _).ennreal_ofReal
    refine (lintegral_prod _ mf.aemeasurable).trans (lintegral_congr fun q => lintegral_congr fun ω => ?_)
    rw [noisy_path hD h0 hσ e, GelRay.gap, one_div, inv_mul_eq_div]
    rfl

end Parts

/-! ### The part (ii): from functions with values in `ℝ^D` to the coordinates -/

section Coordinates

/-- `n h ε^p ≤ (3/2) ε` for `n h ≤ ε^{-r}` and `p = ⌈r⌉ + 1`, where `ε = 1/D + h²`. Here `t` is the time `n h`. -/
theorem long_time {D h r t : ℝ} (D2 : 2 ≤ D) (h0 : 0 < h) (h1 : h ≤ 1) (hr : 1 ≤ r) (ht : t ≤ (1 / D + h ^ 2) ^ (-r)) :
    t * (1 / D + h ^ 2) ^ (⌈r⌉₊ + 1) ≤ 3 / 2 * (1 / D + h ^ 2) := by
  have D0 : 0 < D := by linarith
  set ε : ℝ := 1 / D + h ^ 2 with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 3 / 2 := by
    have a1 : 1 / D ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) D2
    have a2 : h ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
    linarith
  have r1 : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  have r2 : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
  calc t * ε ^ (⌈r⌉₊ + 1) ≤ ε ^ (-r) * ε ^ (⌈r⌉₊ + 1) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = ε ^ ((⌈r⌉₊ : ℝ) - r) * ε := by
      rw [← rpow_natCast, ← rpow_add ε0]
      nth_rewrite 3 [← rpow_one ε]
      rw [← rpow_add ε0]
      congr 1
      push_cast; ring
    _ ≤ 3 / 2 * ε := by
      refine mul_le_mul_of_nonneg_right ?_ ε0.le
      calc ε ^ ((⌈r⌉₊ : ℝ) - r) ≤ (3 / 2 : ℝ) ^ ((⌈r⌉₊ : ℝ) - r) := rpow_le_rpow ε0.le ε1 (by linarith)
        _ ≤ (3 / 2 : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 3 / 2 := rpow_one _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The function `f(x) = (g_1(x_1), …, g_D(x_D)) / (2 √D)` with values in `ℝ^D`. -/
noncomputable def allCoordinates (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (g : Fin (Module.finrank ℝ E) → ℝ → ℝ) (x : E) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := WithLp.toLp 2 fun i => (2 * √(dim E))⁻¹ * g i ⟪b i, x⟫

theorem factor_sq (hD : 2 ≤ Module.finrank ℝ E) : ((2 * √(dim E))⁻¹) ^ 2 = (4 * dim E)⁻¹ := by
  rw [inv_pow, mul_pow, sq_sqrt (dim_pos hD).le]; norm_num

/-- `f` satisfies `|f(x) - f(y)| ≤ min{1, D^{-1/2} |x - y|}`. -/
theorem allCoordinates_lipschitz (hD : 2 ≤ Module.finrank ℝ E) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {g : Fin (Module.finrank ℝ E) → ℝ → ℝ} (g1 : ∀ i t, |g i t| ≤ 1) (g2 : ∀ i s t, |g i s - g i t| ≤ |s - t|) (x y : E) :
    ‖allCoordinates b g x - allCoordinates b g y‖ ≤ min 1 (‖x - y‖ / √(dim E)) := by
  have d0 : 0 < dim E := dim_pos hD
  have e : ‖allCoordinates b g x - allCoordinates b g y‖ ^ 2 = (4 * dim E)⁻¹ * ∑ i, (g i ⟪b i, x⟫ - g i ⟪b i, y⟫) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (allCoordinates b g x - allCoordinates b g y) i = (2 * √(dim E))⁻¹ * (g i ⟪b i, x⟫ - g i ⟪b i, y⟫) := by
      rw [mul_sub]; rfl
    rw [this, mul_pow, factor_sq hD]
  have a1 : ∑ i, (g i ⟪b i, x⟫ - g i ⟪b i, y⟫) ^ 2 ≤ 4 * dim E := by
    have : ∀ i, (g i ⟪b i, x⟫ - g i ⟪b i, y⟫) ^ 2 ≤ 4 := fun i => by
      obtain ⟨p1, p2⟩ := abs_le.mp (g1 i ⟪b i, x⟫)
      obtain ⟨q1, q2⟩ := abs_le.mp (g1 i ⟪b i, y⟫)
      nlinarith
    refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have a2 : ∑ i, (g i ⟪b i, x⟫ - g i ⟪b i, y⟫) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [← b.sum_sq_inner_right]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inner_sub_right]
    exact sq_le_sq.mpr (g2 i _ _)
  refine le_min ((sq_le_one_iff₀ (norm_nonneg _)).mp ?_) ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_)
  · rw [e, inv_mul_le_iff₀ (by positivity), mul_one]
    exact a1
  · rw [e, div_pow, sq_sqrt d0.le, inv_mul_eq_div, div_le_div_iff₀ (by positivity) d0]
    nlinarith [sq_nonneg ‖x - y‖, mul_le_mul_of_nonneg_right a2 d0.le, mul_nonneg (sq_nonneg ‖x - y‖) d0.le]

variable [MeasurableSpace E] [BorelSpace E]

/-- The left side of (17) without the expectation is four times the squared error for `f`. -/
theorem allCoordinates_error (hD : 2 ≤ Module.finrank ℝ E) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {g : Fin (Module.finrank ℝ E) → ℝ → ℝ} (gc : ∀ i, Continuous (g i)) (g1 : ∀ i t, |g i t| ≤ 1) {ν : Measure E} [IsProbabilityMeasure ν]
    (n : ℕ) (x : ℕ → E) : 1 / dim E * ∑ i, ((∑ k ∈ Finset.range n, g i ⟪b i, x k⟫) / n - ∫ y, g i ⟪b i, y⟫ ∂ν) ^ 2 =
      4 * ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, allCoordinates b g (x k) - ∫ y, allCoordinates b g y ∂ν‖ ^ 2 := by
  have d0 : 0 < dim E := dim_pos hD
  have int : ∀ i, Integrable (fun y => (2 * √(dim E))⁻¹ * g i ⟪b i, y⟫) ν := fun i =>
    (Integrable.of_bound ((gc i).comp (by fun_prop)).aestronglyMeasurable 1 (.of_forall fun y => g1 i _)).const_mul _
  have e1 : ∀ i, (∫ y, allCoordinates b g y ∂ν) i = (2 * √(dim E))⁻¹ * ∫ y, g i ⟪b i, y⟫ ∂ν := fun i => by
    rw [eval_integral_piLp int i, ← integral_const_mul]
    rfl
  have e2 : ∀ i, (∑ k ∈ Finset.range n, allCoordinates b g (x k)) i = (2 * √(dim E))⁻¹ * ∑ k ∈ Finset.range n, g i ⟪b i, x k⟫ := fun i => by
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
    rfl
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, allCoordinates b g (x k) - ∫ y, allCoordinates b g y ∂ν) i =
      (2 * √(dim E))⁻¹ * ((∑ k ∈ Finset.range n, g i ⟪b i, x k⟫) / n - ∫ y, g i ⟪b i, y⟫ ∂ν) := by
    rw [PiLp.sub_apply, PiLp.smul_apply, e1, e2, smul_eq_mul]; ring
  rw [this, mul_pow, factor_sq hD]
  field_simp

end Coordinates

/-- The part (ii) without the upper bound of the eigenvalues. -/
theorem coordinate_averages {m M γ r : ℝ} (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ)
    (hγ : min (3 * √M * max ((M / m - 1) ^ (1 / 3 : ℝ)) (M / m - 1)) (2 * M / √m) ≤ γ) (hr : 1 ≤ r) :
    ∃ C : ℝ, ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (L : E → ℝ) (γn γr h σ : ℝ) (n : ℕ) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (g : Fin (Module.finrank ℝ E) → ℝ → ℝ),
        2 ≤ Module.finrank ℝ E → LipschitzTarget L M → (∀ x v, m * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient L) x v, v⟫) →
          0 ≤ γn → 0 ≤ γr → γn + γr = γ → 0 < h → h ≤ 1 → 0 ≤ σ → noiseFriction σ h = γn → 1 ≤ n → n * h ≤ (1 / dim E + h ^ 2) ^ (-r) →
            (∀ i t, |g i t| ≤ 1) → (∀ i s t, |g i s - g i t| ≤ |s - t|) →
              ENNReal.ofReal (1 / dim E) * ∑ i, ∫⁻ q, ENNReal.ofReal (((∑ k ∈ Finset.range n,
                  g i ⟪b i, (path (pass h γr (noisy (score L) σ)) q.1 q.2 (k + 1)).1⟫) / n - ∫ x, g i ⟪b i, x⟫ ∂target L) ^ 2)
                    ∂runLaw (equilibrium L) (normalDraws E) ≤ ENNReal.ofReal (C * ((1 / dim E + h ^ 2) + 1 / (n * h))) := by
  obtain ⟨C, C', C0, C0', H⟩ := long_runs.{u, 0} m0 mM g0 hγ
  let p : ℕ := ⌈r⌉₊ + 1
  refine ⟨4 * (C + C' p * (3 / 2)), fun E _ _ _ _ _ L γn γr h σ n b g hD T lo gn gr gs h0 h1 hσ e n1 hn g1 g2 => ?_⟩
  have pT : IsProbabilityMeasure (target L) := isProbabilityMeasure_tilted T.integrable
  have d0 : 0 < dim E := dim_pos hD
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have gc : ∀ i, Continuous (g i) := fun i => by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun s t => ?_)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact g2 i s t
  have a := (H E (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) L γn γr h σ (allCoordinates b g) p n hD T.smooth T.integrable T.lipschitz lo gn gr gs h0 h1
    hσ e (allCoordinates_lipschitz hD b g1 g2) (by omega) n1).2
  -- The left side is four times the mean squared error of `allCoordinates b g`.
  have mi : ∀ i, Measurable fun q : State E × (ℕ → E × E) => ENNReal.ofReal (((∑ k ∈ Finset.range n,
      g i ⟪b i, (path (pass h γr (noisy (score L) σ)) q.1 q.2 (k + 1)).1⟫) / n - ∫ x, g i ⟪b i, x⟫ ∂target L) ^ 2) := fun i => by
    refine (((Finset.measurable_sum _ fun k _ => ?_).div_const _).sub_const _).pow_const 2 |>.ennreal_ofReal
    exact ((gc i).comp (by fun_prop : Continuous fun x : E => ⟪b i, x⟫)).measurable.comp
      (path_meas (pass_meas h γr (noisy_meas T.score_meas σ)) (k + 1)).fst
  have pt : ∀ q : State E × (ℕ → E × E), ENNReal.ofReal (1 / dim E) * ∑ i, ENNReal.ofReal (((∑ k ∈ Finset.range n,
      g i ⟪b i, (path (pass h γr (noisy (score L) σ)) q.1 q.2 (k + 1)).1⟫) / n - ∫ x, g i ⟪b i, x⟫ ∂target L) ^ 2) =
        ENNReal.ofReal 4 * ENNReal.ofReal (‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
          allCoordinates b g (path (pass h γr (noisy (score L) σ)) q.1 q.2 (k + 1)).1 - ∫ x, allCoordinates b g x ∂target L‖ ^ 2) := fun q => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      allCoordinates_error hD b gc g1 n fun k => (path (pass h γr (noisy (score L) σ)) q.1 q.2 (k + 1)).1]
  rw [← lintegral_finsetSum _ fun i _ => mi i, ← lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => mi i)]
  simp only [pt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right a _).trans ?_
  rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- `C ε + C_p n h ε^p + C/(n h) ≤ (C + (3/2) C_p) (ε + 1/(n h))`
  have key := long_time (by exact_mod_cast hD) h0 h1 hr hn
  have z0 : 0 ≤ 1 / dim E + h ^ 2 := by positivity
  have t0 : 0 ≤ 1 / (n * h) := by positivity
  have k1 : C' p * (n * h) * (1 / dim E + h ^ 2) ^ p ≤ C' p * (3 / 2 * (1 / dim E + h ^ 2)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left key (C0' p)
  have k2 : C / (n * h) = C * (1 / (n * h)) := by ring
  have k3 : 0 ≤ C' p * (3 / 2) * (1 / (n * h)) := mul_nonneg (mul_nonneg (C0' p) (by norm_num)) t0
  have k4 : 4 * (C + C' p * (3 / 2)) * (1 / dim E + h ^ 2 + 1 / (n * h)) = 4 * (C * (1 / dim E + h ^ 2) + C' p * (3 / 2 * (1 / dim E + h ^ 2)) +
      C * (1 / (n * h)) + C' p * (3 / 2) * (1 / (n * h))) := by ring
  rw [k2, k4]
  linarith

/-! ### The theorem -/

section Theorem

/-- **Theorem 4 (Strong-noise Langevin limit).** -/
theorem strong_noise :
    -- (i) There is one function `C` of `M`, `γ` and `T` for all targets.
    (∃ C : ℝ → ℝ → ℝ → ℝ, ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
      [BorelSpace E] (L : E → ℝ) (M γn γr : ℝ), 2 ≤ Module.finrank ℝ E → LipschitzTarget L M → 0 ≤ γn → 0 ≤ γr →
      -- There are a stationary solution `(X, V)`, a start `z₀` of the chain, and random numbers `ω h` for every step `h`,
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (W X V : Ω → ℝ → E) (z₀ : Ω → State E) (ω : ℝ → Ω → ℕ → E × E),
        IsProbabilityMeasure P ∧ LangevinSolution (score L) (γn + γr) W X V P ∧
        (∀ t, 0 ≤ t → P.map (fun a => (X a t, V a t)) = (target L).prod (stdGaussian E)) ∧
        ∀ h σ : ℝ, 0 < h → h ≤ 1 → 0 ≤ σ → noiseFriction σ h = γn →
          -- such that `z₀` and `ω h` are distributed like the start and the random numbers in Algorithm 1,
          P.map (fun a => (z₀ a, ω h a)) = runLaw (equilibrium L) (normalDraws E) ∧
          -- and such that the chain is close to the solution.
          ∀ (T : ℝ) (n : ℕ), n * h ≤ T →
            ∫⁻ a, (let z := path (pass h γr (noisy (score L) σ)) (z₀ a) (ω h a) n
              ENNReal.ofReal (1 / dim E * (‖z.1 - X a (n * h)‖ ^ 2 + ‖z.2 - V a (n * h)‖ ^ 2))) ∂P ≤
              ENNReal.ofReal (C M (γn + γr) T * (1 / dim E + h ^ 2))) ∧
    -- (ii) There is one constant `C` for all targets with the same `m` and `M`.
    (∀ m M γ r : ℝ, 0 < m → m ≤ M → 0 < γ → min (3 * √M * max ((M / m - 1) ^ (1 / 3 : ℝ)) (M / m - 1)) (2 * M / √m) ≤ γ → 1 ≤ r →
      ∃ C : ℝ, ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (L : E → ℝ) (γn γr h σ : ℝ) (n : ℕ) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (g : Fin (Module.finrank ℝ E) → ℝ → ℝ),
          2 ≤ Module.finrank ℝ E → LipschitzTarget L M →
          -- The eigenvalues of the Hessian of `L` lie between `m` and `M`.
          (∀ x v, m * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient L) x v, v⟫ ∧ ⟪fderiv ℝ (gradient L) x v, v⟫ ≤ M * ‖v‖ ^ 2) →
          0 ≤ γn → 0 ≤ γr → γn + γr = γ → 0 < h → h ≤ 1 → 0 ≤ σ → noiseFriction σ h = γn → 1 ≤ n → n * h ≤ (1 / dim E + h ^ 2) ^ (-r) →
          -- The functions `g i` have values in `[-1, 1]` and the Lipschitz constant one.
          (∀ i t, |g i t| ≤ 1) → (∀ i s t, |g i s - g i t| ≤ |s - t|) →
            ENNReal.ofReal (1 / dim E) * ∑ i, ∫⁻ q, ENNReal.ofReal (((∑ k ∈ Finset.range n,
              g i ⟪b i, (path (pass h γr (noisy (score L) σ)) q.1 q.2 (k + 1)).1⟫) / n - ∫ x, g i ⟪b i, x⟫ ∂target L) ^ 2)
                ∂runLaw (equilibrium L) (normalDraws E) ≤ ENNReal.ofReal (C * ((1 / dim E + h ^ 2) + 1 / (n * h)))) := by
  refine ⟨⟨GelPrLang.cP, fun E _ _ _ _ _ L M γn γr hD T gn gr => follows_langevin hD T gn gr⟩, fun m M γ r m0 mM g0 hγ hr => ?_⟩
  obtain ⟨C, H⟩ := coordinate_averages.{u} m0 mM g0 hγ hr
  exact ⟨C, fun E _ _ _ _ _ L γn γr h σ n b g hD T hes => H E L γn γr h σ n b g hD T fun x v => (hes x v).1⟩

end Theorem

/-! ### Example -/

section Example

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The standard normal distribution** satisfies the assumptions of both parts with `m = M = 1`, and then every friction `γ > 0` is large enough
for the part (ii). The sine is an example of a function `g_i`. For `D = 2`, `h = 1/2` and `r = 1` the numbers `n ≤ 2` are allowed. -/
theorem strong_noise_normal : LipschitzTarget (fun x : E => ‖x‖ ^ 2 / 2) 1 ∧
    (∀ x v : E, 1 * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient fun x : E => ‖x‖ ^ 2 / 2) x v, v⟫ ∧
      ⟪fderiv ℝ (gradient fun x : E => ‖x‖ ^ 2 / 2) x v, v⟫ ≤ 1 * ‖v‖ ^ 2) ∧
    min (3 * √1 * max (((1 : ℝ) / 1 - 1) ^ (1 / 3 : ℝ)) (1 / 1 - 1)) (2 * 1 / √1) = 0 ∧
    ((∀ t : ℝ, |sin t| ≤ 1) ∧ ∀ s t : ℝ, |sin s - sin t| ≤ |s - t|) ∧ (2 : ℝ) * (1 / 2) ≤ (1 / 2 + (1 / 2) ^ 2) ^ (-1 : ℝ) := by
  have g : gradient (fun x : E => ‖x‖ ^ 2 / 2) = fun x => x := by
    funext x
    have := congrFun (score_normal (E := E)) x
    rw [score] at this
    exact neg_injective this
  refine ⟨⟨(contDiff_norm_sq ℝ).div_const 2, GelScore.gauss_tar.int, one_pos, fun x y => ?_⟩, fun x v => ?_, by norm_num,
    ⟨abs_sin_le_one, abs_sin_sub_sin_le⟩, by rw [rpow_neg_one]; norm_num⟩
  · rw [score_normal, one_mul, ← norm_neg]; simp [sub_eq_add_neg, add_comm]
  · rw [g, fderiv_fun_id]
    simp

end Example

end RTS.Paper.RayTracer
