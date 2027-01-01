import RTS.Paper.RayTracer.Lemmas
import RTS.Cost.Subsampling.BoundForBatchMethods
import RTS.Langevin.CoordinateTimes.LimitChainAutocorrelationTime

/-!
# Minimax oracle lower bound (`thm:floor`, Theorem 7)

The paper (the unknown center `x_⋆` is `m` in Lean, and below):

> Let the target be `N(x_⋆, I)` with unknown center `x_⋆ ∈ ℝ^D`. At each round, an arbitrary algorithm may query any point `x` and any
> batch size `B ≥ 1`, observing the noisy score `x_⋆ - x + σ₁ B^{-1/2} ζ` with fresh `ζ ~ N(0, I)`. Both the query sequence and the finite
> stopping time may depend adaptively on all past oracle outputs and auxiliary randomness, while initialization is independent of `x_⋆`.
>
> **Theorem 7 (Minimax oracle lower bound).**
>
> (i) Any adaptive algorithm that uses at most `n` observations on average and estimates `x_{⋆,1}` with mean squared error at most `1/k`
> for all `x_⋆ ∈ ℝ^D` must satisfy `n ≥ k σ₁²`.
>
> (ii) Run the unrefreshed ray tracer (`γ_r = 0`) from `x₀ ~ N(x_⋆, I)` and a uniform velocity direction at fixed `γ_n > 0`, with batch
> size `B` and step size `h = 2 γ_n B/σ₁²`. There exists `h₁ > 0`, depending only on `γ_n`, such that for every `h ≤ h₁` and `ε > 0`, all
> sufficiently large `D`, and all runs with sufficiently many steps, the sample mean `x̄₁` of a run that uses `n` total observations
> satisfies `E x̄₁ = x_{⋆,1}` and `|n Var(x̄₁) - σ₁²| ≤ ε σ₁²`. The necessary `D` depends only on `γ_n`, `h`, and `ε`, and the necessary
> number of steps depends only on these three numbers and `D`.

**Where to look.** `BatchMethods.Method` says what a method is, and the definitions after it say what happens when it runs: `Method.answers`
are the noisy scores that it receives, `Method.batches` is the number of batches after which it stops, `Method.data` is the number of data
that it uses, and `Method.result` is its estimate. In this file `reply` is the noisy score, `centered m` is the function `L` of the target
`N(m, I)`, and `floor` is the theorem.

**Notation.** `w` stands for the start of a method and all of its additional random numbers. Its distribution `μ` is the same for every
center `m`. `runLaw μ (stdGaussian E)` is the distribution of `ω = (w, ζ)`, where `w` has the distribution `μ` and `ζ 0, ζ 1, …` are
independent draws from `N(0, I)`. The coordinate is `⟪e, m⟫` with any vector `e` of length one. `∫⁻` is the expectation in the form that has
the value `∞` if the expectation is infinite.

**Differences from the paper.**
* A batch may also be empty. Its answer is then the zero vector and costs nothing.
* The coordinate can be taken along any direction `e`, and `k` can be any positive number.
* In (i) the center lies in a known set `C`, and the bounds for the method are assumed for the centers in `C` only. The set has to contain a
  line in the direction `e`. The paper has `C = ℝ^D`. For a single line the method knows all the other coordinates of the center, and this
  does not help it.
* In (ii) the average is taken over the states `x_0, …, x_{N-1}`, and the run is charged with `n = N B` data.
* In (ii) the necessary number of steps does not depend on `D`. The paper says this in a remark after its proof.

`floor_example` shows that the conditions of the part (i) can hold.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.Paper.RayTracer

open BatchMethods (Method)

/-! ### Definitions for the statement -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The answer** `m - x + σ₁ B^{-1/2} ζ` to the question `q = (x, B)`, for the center `m` and a normal vector `ζ`. An empty batch has the
answer zero. -/
noncomputable def reply (σ₁ : ℝ) (m : E) (q : E × ℕ) (ζ : E) : E := if q.2 = 0 then 0 else m - q.1 + (σ₁ / √q.2) • ζ

/-- The function `L` of the target `N(m, I)`. -/
noncomputable def centered (m x : E) : ℝ := ‖x - m‖ ^ 2 / 2

end Definitions

/-! ### Remarks on the target -/

section Remarks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The score of `N(m, I)` is `m - x`. -/
theorem score_centered [CompleteSpace E] (m : E) : score (centered m) = fun x => m - x := by
  funext x
  have h : HasFDerivAt (centered m) (InnerProductSpace.toDual ℝ E (x - m)) x := by
    have a := ((hasStrictFDerivAt_norm_sq (x - m)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const m)).const_mul (1 / 2 : ℝ)
    refine (a.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_fderiv ?_
    · change ‖y - m‖ ^ 2 / 2 = 1 / 2 * ‖y - m‖ ^ 2; ring
    · ext w; simp
  rw [score, (hasGradientAt_iff_hasFDerivAt.mpr h).gradient, neg_sub]

/-- The target with the function `centered m` is the distribution of `m + y` with `y ~ N(0, I)`. -/
theorem target_centered [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : E) :
    target (centered m) = (stdGaussian E).map fun y => m + y := by
  have mm : Measurable fun y : E => m + y := by fun_prop
  have z : ∫ x : E, exp (-centered m x) = ∫ x : E, exp (-(‖x‖ ^ 2 / 2)) := by
    have := integral_add_left_eq_self (μ := (volume : Measure E)) (fun x : E => exp (-centered m x)) m
    rw [← this]
    simp only [centered, add_sub_cancel_left]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf mm, ← target_normal, target, target, lintegral_tilted, lintegral_tilted,
    ← lintegral_add_left_eq_self (μ := (volume : Measure E))
      (fun x => ENNReal.ofReal (exp (-centered m x) / ∫ x, exp (-centered m x)) * f x) m, z]
  simp only [centered, add_sub_cancel_left]

end Remarks

/-! ### The information in an answer -/

section Methods

open CostOracle (Informed)
open CostGaussian (lik lik_shift lik_sq lik_one)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem reply_meas (σ₁ : ℝ) : Measurable fun p : (E × (E × ℕ)) × E => reply σ₁ p.1.1 p.1.2 p.2 := by
  have mq : Measurable fun p : (E × (E × ℕ)) × E => (p.1.2.2 : ℝ) :=
    (measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp measurable_fst.snd.snd
  unfold reply
  exact Measurable.ite (measurable_fst.snd.snd (measurableSet_singleton 0)) measurable_const
    ((measurable_fst.fst.sub measurable_fst.snd.fst).add ((measurable_const.div mq.sqrt).smul measurable_snd))

/-- **The information in one answer** about the coordinate along `e` is `B/σ₁²`, at every point. -/
theorem informed_reply {σ₁ : ℝ} (hσ : 0 < σ₁) {e : E} (he : ‖e‖ = 1) :
    Informed (stdGaussian E) (reply σ₁) e (fun t _ q z => lik (t • (√(q.2 : ℝ) / σ₁) • e) z) (fun q : E × ℕ => (q.2 : ℝ)) (1 / σ₁ ^ 2) := by
  have mb : Measurable fun q : E × ℕ => (q.2 : ℝ) := (measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp measurable_snd
  have mq : Measurable fun p : (E × (E × ℕ)) × E => (p.1.2.2 : ℝ) := mb.comp measurable_fst.snd
  have mr := reply_meas (E := E) σ₁
  refine ⟨mr, fun t => ?_, fun _ _ _ _ => (exp_pos _).le, mb, fun q => Nat.cast_nonneg _, fun t θ q F hF => ?_, ?_⟩
  · have mu : Measurable fun p : (E × (E × ℕ)) × E => t • (√(p.1.2.2 : ℝ) / σ₁) • e :=
      ((mq.sqrt.div_const σ₁).smul_const e).const_smul t
    unfold CostGaussian.lik
    exact measurable_exp.comp ((measurable_snd.inner mu).sub ((mu.norm.pow_const 2).div_const 2))
  · by_cases h0 : q.2 = 0
    · simp only [reply, h0, ite_true, Nat.cast_zero, sqrt_zero, zero_div, zero_smul, smul_zero]
      rw [lintegral_const_mul _ (by unfold CostGaussian.lik; fun_prop), lik_one, lintegral_const, measure_univ]
    · have p0 : 0 < √(q.2 : ℝ) := sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero h0)
      have m : Measurable fun z => F (reply σ₁ θ q z) :=
        hF.comp (mr.comp ((measurable_const (a := (θ, q))).prodMk measurable_id))
      rw [← lik_shift (t • (√(q.2 : ℝ) / σ₁) • e) m]
      refine lintegral_congr fun z => ?_
      congr 1
      simp only [reply, ite_eq_right h0]
      have : (σ₁ / √(q.2 : ℝ)) • (z + t • (√(q.2 : ℝ) / σ₁) • e) = (σ₁ / √(q.2 : ℝ)) • z + t • e := by
        rw [smul_add, smul_smul, smul_smul]
        congr 2; field_simp
      rw [this]; abel
  · refine ⟨fun t => t ^ 2 * (1 / σ₁ ^ 2), ?_, .of_forall fun t => ⟨by positivity, fun _ q => ?_⟩⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : t ≠ 0 := ht
      field_simp
    · rw [lik_sq, norm_smul, norm_smul, he, mul_one, mul_pow, norm_eq_abs, sq_abs, norm_eq_abs, sq_abs, div_pow,
        sq_sqrt (Nat.cast_nonneg _)]
      refine le_of_eq ?_
      congr 2; ring

end Methods

/-! ### From the archive to these definitions: the ray tracer -/

section Tracer

open Sampler (Phase KK DKD)
open RevFCenter (pstep prun pstart)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A pass without a refresh for the target `N(m, I)` in the units of the archive. -/
theorem pass_centered (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (σ : ℝ) (m : E) (z : Phase E) (ω : E × E) :
    pass h 0 (noisy (fun y => m - y) σ) (ofUnit z) ω = ofUnit (pstep (√(dim E) * h) σ (dim E) m z ω.1) := by
  have e : step h (noisy (fun y => m - y) σ ω.1) (ofUnit z) = ofUnit (pstep (√(dim E) * h) σ (dim E) m z ω.1) := by
    have k := step_eq hD h0 (noisy (fun y => m - y) σ ω.1) z
      (fun (ζ : E) (y : E) => (dim E - 1)⁻¹ • (-(y - m) + σ • ζ)) ω.1 fun y => by rw [noisy, neg_sub]
    rw [k, mul_comm h]
    rfl
  change refresh 0 h (step h (noisy (fun y => m - y) σ ω.1) (ofUnit z)) ω.2 = _
  rw [e]
  exact refresh_zero h _ _ (speed_ofUnit _)

theorem path_centered (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (σ : ℝ) (m : E) (z : Phase E) (ω : ℕ → E × E) (k : ℕ) :
    path (pass h 0 (noisy (fun y => m - y) σ)) (ofUnit z) ω k = ofUnit (prun (√(dim E) * h) σ (dim E) m z ω k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [path, ih, pass_centered hD h0]; rfl

/-- **The part (ii).** -/
theorem attained {γn : ℝ} (hγ : 0 < γn) : ∃ h₁, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ ε : ℝ, 0 < ε → ∃ D₀ N₀ : ℕ,
    ∀ D, D₀ ≤ D → ∀ N, N₀ ≤ N → ∀ m e : EuclideanSpace ℝ (Fin D), ‖e‖ = 1 → ∀ (B : ℕ) (σ₁ : ℝ), 0 < B → 0 < σ₁ →
      h = 2 * γn * B / σ₁ ^ 2 →
        let P := runLaw (equilibrium (centered m)) (normalDraws (EuclideanSpace ℝ (Fin D)))
        let mean := fun q : State (EuclideanSpace ℝ (Fin D)) × (ℕ → EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) =>
          (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ⟪e, (path (pass h 0 (noisy (score (centered m)) (σ₁ / √B))) q.1 q.2 i).1⟫
        ∫ q, mean q ∂P = ⟪e, m⟫ ∧ |N * B * Var[mean; P] - σ₁ ^ 2| ≤ ε * σ₁ ^ 2 := by
  obtain ⟨h₁, h1, H⟩ := RevFExact.attained hγ
  refine ⟨h₁, h1, fun h h0 hle ε hε => ?_⟩
  obtain ⟨D₀, N₀, K⟩ := H h h0 hle ε hε
  refine ⟨max D₀ 2, N₀, fun D hD N hN m e he B σ₁ hB hσ hh => ?_⟩
  have fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) = D := finrank_euclideanSpace_fin
  have hD2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) := by rw [fr]; exact (le_max_right _ _).trans hD
  have dD : dim (EuclideanSpace ℝ (Fin D)) = D := by rw [dim, fr]
  have nt : Nontrivial (EuclideanSpace ℝ (Fin D)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨k1, k2⟩ := K D ((le_max_left _ _).trans hD) N hN e m he B σ₁ (by exact_mod_cast hB) hσ hh
  intro P mean
  obtain ⟨P', hP'⟩ : ∃ P', P' = (pstart (EuclideanSpace ℝ (Fin D)) m).prod (Measure.infinitePi fun _ : ℕ =>
    normalDraws (EuclideanSpace ℝ (Fin D))) := ⟨_, rfl⟩
  have pS : IsProbabilityMeasure (pstart (EuclideanSpace ℝ (Fin D)) m) := by
    have : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin D))).map fun y => m + y) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    unfold RevFCenter.pstart; infer_instance
  have mT : Measurable (Prod.map (ofUnit (E := EuclideanSpace ℝ (Fin D))) (id : (ℕ → EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) → _)) :=
    ofUnit_meas.prodMap measurable_id
  have eP : P = P'.map (Prod.map ofUnit id) := by
    have : equilibrium (centered m) = (pstart (EuclideanSpace ℝ (Fin D)) m).map ofUnit := by
      rw [equilibrium, uniformVelocity_eq, target_centered, prod_ofUnit]; rfl
    change runLaw _ _ = _
    rw [this, runLaw_map ofUnit_meas, hP']; rfl
  have mm : Measurable mean := by
    refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
    have s : Measurable (score (centered m)) := by rw [score_centered]; fun_prop
    exact (path_meas (pass_meas h 0 (noisy_meas s _)) i).fst.const_inner
  have em : ∀ p, mean (Prod.map ofUnit id p) =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ⟪e, (prun (√(D : ℝ) * h) (σ₁ / √B) D m p.1 p.2 i).1⟫ := fun p => by
    simp only [mean, score_centered, Prod.map_fst, Prod.map_snd, id]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [path_centered hD2 h0, dD]; rfl
  have em' : mean ∘ Prod.map ofUnit id = fun p => (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ⟪e, (prun (√(D : ℝ) * h) (σ₁ / √B) D m p.1 p.2 i).1⟫ :=
    funext em
  rw [eP, integral_map mT.aemeasurable mm.aestronglyMeasurable, variance_map mm.aemeasurable mT.aemeasurable, em']
  simp only [em]
  rw [hP']
  exact ⟨k1, k2⟩

end Tracer

/-! ### The theorem -/

/-- **Theorem 7 (Minimax oracle lower bound).** (i) A method that estimates the coordinate of the center `m` along `e` with a mean squared error
of at most `1/k`, for all `m` on a line in the direction `e`, uses at least `k σ₁²` data on average. (ii) For small steps the average of the ray
tracer over `N` steps with `N B` data has the mean `⟪e, m⟫` and a variance within `ε σ₁²/(N B)` of `σ₁²/(N B)`, for all `D ≥ D₀` and `N ≥ N₀`,
where `D₀` and `N₀` depend only on `γ_n`, `h` and `ε`. -/
theorem floor :
    -- (i) The center `m` lies in a set `C` that contains a line in the direction `e`, such as the whole space. A method that estimates the
    -- coordinate of `m` along `e` with a mean squared error of at most `1/k`, for every `m` in `C`,
    (∀ {W E : Type*} [MeasurableSpace W] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
        [BorelSpace E] (A : Method W E E) (μ : Measure W) [IsProbabilityMeasure μ] (σ₁ k n : ℝ) (e x : E) (C : Set E), 0 < σ₁ → 0 < k → ‖e‖ = 1 →
      (∀ t : ℝ, x + t • e ∈ C) →
      (∀ m ∈ C, ∀ᵐ ω ∂runLaw μ (stdGaussian E), A.Stops (reply σ₁ m) ω) →
      (∀ m ∈ C, ∫⁻ ω, (A.data (reply σ₁ m) ω : ℝ≥0∞) ∂runLaw μ (stdGaussian E) ≤ ENNReal.ofReal n) →
      (∀ m ∈ C, ∫⁻ ω, ENNReal.ofReal ((A.result (reply σ₁ m) ω - ⟪e, m⟫) ^ 2) ∂runLaw μ (stdGaussian E) ≤ ENNReal.ofReal (1 / k)) →
        -- uses at least `k σ₁²` data on average.
        k * σ₁ ^ 2 ≤ n) ∧
    -- (ii) The ray tracer without refreshes, from a draw of the target and a uniform direction,
    (∀ γn : ℝ, 0 < γn → ∃ h₁, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ ε : ℝ, 0 < ε → ∃ D₀ N₀ : ℕ,
      ∀ D, D₀ ≤ D → ∀ N, N₀ ≤ N → ∀ m e : EuclideanSpace ℝ (Fin D), ‖e‖ = 1 → ∀ (B : ℕ) (σ₁ : ℝ), 0 < B → 0 < σ₁ →
        h = 2 * γn * B / σ₁ ^ 2 →
          let P := runLaw (equilibrium (centered m)) (normalDraws (EuclideanSpace ℝ (Fin D)))
          let mean := fun q : State (EuclideanSpace ℝ (Fin D)) × (ℕ → EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) =>
            (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ⟪e, (path (pass h 0 (noisy (score (centered m)) (σ₁ / √B))) q.1 q.2 i).1⟫
          -- has the average `mean` over `N` steps with `N B` data, whose variance is `σ₁² / (N B)` up to the factor `1 ± ε`.
          ∫ q, mean q ∂P = ⟪e, m⟫ ∧ |N * B * Var[mean; P] - σ₁ ^ 2| ≤ ε * σ₁ ^ 2) := by
  refine ⟨fun A μ _ σ₁ k n e x C hσ hk he hC stops data error => ?_, fun _ hγ => attained hγ⟩
  have key := BatchBound.coordinate_bound (informed_reply hσ he) he A μ hC hk stops data error
  rwa [div_div_eq_mul_div, div_one] at key

/-! ### The conditions of the part (i) can hold -/

section Example

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The method that asks once, at the point zero and with a batch of `B` data, and returns the coordinate of the answer. -/
noncomputable def askOnce (e : E) (B : ℕ) : Method Unit E E := BatchMethods.once Unit 0 B (f := fun a => ⟪e, a⟫) (by fun_prop)

/-- **The conditions of the part (i) can hold, and the bound is attained** for every number `B ≥ 1` of data. The method `askOnce` uses `B`
data, and its mean squared error is `σ₁²/B` for every center. With `n = B` and `k = B/σ₁²` the bound `k σ₁² ≤ n` is an equality. -/
theorem floor_example {σ₁ : ℝ} {e : E} (he : ‖e‖ = 1) {B : ℕ} (hB : 1 ≤ B) (m : E) :
    (∀ᵐ ω ∂runLaw (Measure.dirac ()) (stdGaussian E), (askOnce e B).Stops (reply σ₁ m) ω) ∧
    ∫⁻ ω, ((askOnce e B).data (reply σ₁ m) ω : ℝ≥0∞) ∂runLaw (Measure.dirac ()) (stdGaussian E) = B ∧
    ∫⁻ ω, ENNReal.ofReal (((askOnce e B).result (reply σ₁ m) ω - ⟪e, m⟫) ^ 2) ∂runLaw (Measure.dirac ()) (stdGaussian E) =
      ENNReal.ofReal (σ₁ ^ 2 / B) := by
  have mg : Measurable (reply σ₁ m (0, B)) := (reply_meas σ₁).comp ((measurable_const (a := (m, ((0 : E), B)))).prodMk measurable_id)
  obtain ⟨h1, h2, h3⟩ := BatchMethods.once_mean (0 : E) B (f := fun a : E => ⟪e, a⟫) (by fun_prop) (reply σ₁ m) (ν := stdGaussian E)
    (Measure.dirac ()) mg (F := fun y => ENNReal.ofReal ((y - ⟪e, m⟫) ^ 2)) (by fun_prop)
  refine ⟨h1, h2, h3.trans ?_⟩
  have r : ∀ z : E, (⟪e, reply σ₁ m (0, B) z⟫ - ⟪e, m⟫) ^ 2 = σ₁ ^ 2 / B * ⟪e, z⟫ ^ 2 := fun z => by
    have : B ≠ 0 := by omega
    rw [reply, ite_eq_right this, sub_zero, inner_add_right, real_inner_smul_right, add_sub_cancel_left, mul_pow,
      div_pow, sq_sqrt (Nat.cast_nonneg _)]
  have i : Integrable (fun z : E => σ₁ ^ 2 / B * ⟪e, z⟫ ^ 2) (stdGaussian E) :=
    ((IsGaussian.memLp_two_id (μ := stdGaussian E)).const_inner e).integrable_sq.const_mul _
  have s := SphereMoments.gauss_sq e
  simp only [real_inner_comm] at s
  simp only [r]
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => by positivity), integral_const_mul, s, he, one_pow, mul_one]

end Example

end RTS.Paper.RayTracer
