import RTS.Paper.Thermostat.AutomaticStep
import RTS.Paper.Thermostat.Posterior
import RTS.LargeData.LongRuns.LongRunWarmUp
import RTS.LargeData.Window.StationaryCovPosterior

/-!
# Large-sample variance guarantee (`thm:many`, Theorem 8)

The paper (writing `x_⋆` for the mode and `γ_r` for refresh friction, called `m` and `γ` in the Lean definitions below):

> [...] assume continuously differentiable `L_i` and constants `M ≥ 1` and `λ, ς, r > 0` such that for all `i` and all `x, x'` within `r` of
> `x_⋆`,
>
> `|∇L_i(x_⋆)| ≤ M`, `|∇L_i(x) - ∇L_i(x')| ≤ M |x - x'|`,
> `‖∇²L(x) - H‖ ≤ N M |x - x_⋆|`,
> `N λ I ≼ H ≼ N M I`, `∑_{i=1}^N ∇L_i(x_⋆) ∇L_i(x_⋆)ᵀ ≽ N ς I`.
>
> **Theorem 8 (Large-sample variance guarantee).** Assume (29), and fix `D`, even `B ≥ 4`, `γ_r > 0`, and `p ≥ 1`. Let Algorithm 2 choose
> `h` from `R` batches at `q₀` with `|q₀ - x_⋆| ≤ C₀ N^{-1/2}`, and start Algorithm 1 at `q₀` with standard Gaussian velocity. There exist
> `β₀, β₁, c, C > 0`, and for every `ε ∈ (0, 1/2]` a threshold `N₀`, depending on the data only through `(M, λ, ς, r, C₀)`, such that for
> `N ≥ N₀` the following holds outside a warm-up event of probability at most `e^{-cR}`. The step size satisfies `β₀/N ≤ h ≤ β₁/N`, and
> there is one distribution `ν` with mean `x_⋆` and covariance `S` satisfying
>
> `0.841 H⁻¹ ≼ S ≼ 1.146 H⁻¹`
>
> such that for every `k` with `C log(1/ε) N ≤ k ≤ N^p` the position `x_k` lies, with probability at least `1 - ε`, within `ε N^{-1/2}` of a
> random vector with distribution `ν`. The same holds for every smaller step size down to `β₀/N`, with a distribution `ν` that depends on
> the step size. If `L` is convex, the exact posterior covariance replaces `H⁻¹` after widening the factors by `ε`, and the posterior mean
> lies within `ε N^{-1/2}` of `x_⋆`.

**Where to look.** `Regular` is the condition (29). `Near` says that a random vector is close to one with a given distribution.
`NearPosterior` is the conclusion for one step size, and `many_data` is the theorem.

**Notation.** The observations are the elements of a finite set `ι`, so `N` is `Fintype.card ι`. The loss `loss i` is `L_i`, and
`total loss` is `L`. `Hinv` is `H⁻¹`. The numbers `M`, `λ`, `ς`, `r` are `M`, `lam`, `ς`, `r`.

**Differences from the paper.**
* `L` needs only a local minimum at `m`.
* The power `p` is a natural number, and `β₀`, `β₁`, `c` and `C` do not depend on it.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

universe u v w

/-! ### The posterior -/

section Posterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

/-- The Hessian matrix `∇²L(x)`. -/
noncomputable def hessian (L : E → ℝ) (x : E) : E →L[ℝ] E := fderiv ℝ (gradient L) x

/-- **Condition (29).** The losses are smooth near `m`, and the data inform every direction. -/
structure Regular {ι : Type*} [Fintype ι] (loss : ι → E → ℝ) (m : E) (M lam ς r : ℝ) : Prop where
  one_le : 1 ≤ M
  lam_pos : 0 < lam
  ς_pos : 0 < ς
  r_pos : 0 < r
  /-- The losses are continuously differentiable, and `L` is twice differentiable near `m`. -/
  smooth : ∀ i, ContDiff ℝ 1 (loss i)
  twice : ∀ x, ‖x - m‖ ≤ r → DifferentiableAt ℝ (gradient (total loss)) x
  /-- `L` has a minimum at `m`. -/
  minimum : IsLocalMin (total loss) m
  /-- `|∇L_i(m)| ≤ M` -/
  size : ∀ i, ‖gradient (loss i) m‖ ≤ M
  /-- `|∇L_i(x) - ∇L_i(x')| ≤ M |x - x'|` -/
  lipschitz : ∀ i x x', ‖x - m‖ ≤ r → ‖x' - m‖ ≤ r → ‖gradient (loss i) x - gradient (loss i) x'‖ ≤ M * ‖x - x'‖
  /-- `‖∇²L(x) - H‖ ≤ N M |x - m|`, with the operator norm of a matrix -/
  hessian_near : ∀ x, ‖x - m‖ ≤ r → ‖hessian (total loss) x - hessian (total loss) m‖ ≤ Fintype.card ι * M * ‖x - m‖
  /-- `N λ I ≼ H ≼ N M I` -/
  lower : (Fintype.card ι * lam) • (1 : E →L[ℝ] E) ≤ hessian (total loss) m
  upper : hessian (total loss) m ≤ (Fintype.card ι * M) • (1 : E →L[ℝ] E)
  /-- `∑_i ∇L_i(m) ∇L_i(m)ᵀ ≽ N ς I` -/
  vary : (Fintype.card ι * ς) • (1 : E →L[ℝ] E) ≤ ∑ i, outer (gradient (loss i) m)

end Posterior

/-! ### The conclusion for one step size -/

section Conclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Close to a random vector with the distribution `ν`.** The measure `Q` is the joint distribution of a pair `(x, y)`. Here `x` has the
distribution of the random vector `X`, the vector `y` has the distribution `ν`, and `|x - y| < d` holds with a probability of at least
`1 - ε`. -/
def Near {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → E) (ν : Measure E) (d ε : ℝ) : Prop :=
  ∃ Q : Measure (E × E), IsProbabilityMeasure Q ∧ Q.map Prod.fst = P.map X ∧ Q.map Prod.snd = ν ∧ Q.real {q | d ≤ ‖q.1 - q.2‖} ≤ ε

variable (J : Type*) [Fintype J] {ι : Type*} [Fintype ι] [MeasurableSpace ι]

/-- **The conclusion of Theorem 8 for the step size `h`.** One distribution `ν` describes the positions at all steps between `k₀` and `k₁`.
The run starts at `q₀` with a standard normal velocity. -/
def NearPosterior (p : Measure ι) [IsProbabilityMeasure p] (loss : ι → E → ℝ) (m q₀ : E) (Hinv : E →L[ℝ] E) (γ ε k₀ k₁ h : ℝ) : Prop :=
  ∃ ν : Measure E, IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧ ∫ y, y ∂ν = m ∧
    -- `0.841 H⁻¹ ≼ S ≼ 1.146 H⁻¹` for the covariance matrix `S` of `ν`
    ((0.841 : ℝ) • Hinv ≤ covMatrix ν id ∧ covMatrix ν id ≤ (1.146 : ℝ) • Hinv) ∧
    -- if `L` is convex, `m` is near the mean of the posterior, and `S` is compared with the covariance matrix of the posterior
    (ConvexOn ℝ Set.univ (total loss) → ‖∫ x, x ∂posterior (total loss) - m‖ ≤ ε / √(Fintype.card ι) ∧
      (0.841 - ε) • covMatrix (posterior (total loss)) id ≤ covMatrix ν id ∧
      covMatrix ν id ≤ (1.146 + ε) • covMatrix (posterior (total loss)) id) ∧
    -- the position after `k` steps
    ∀ k : ℕ, k₀ ≤ k → k ≤ k₁ → Near (runLaw J p ((Measure.dirac q₀).prod (stdGaussian E)))
      (fun ω => (state h γ (dataScore loss) k ω).1) ν (ε / √(Fintype.card ι)) ε

end Conclusion

/-! ### These definitions are those of the archive -/

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

/-- The Hessian is a symmetric matrix. -/
theorem hessian_sym {L : E → ℝ} (h : ContDiff ℝ 1 L) {x : E} (t : DifferentiableAt ℝ (gradient L) x) (a b : E) :
    ⟪hessian L x a, b⟫ = ⟪a, hessian L x b⟫ := by
  -- the map that sends `u` to the linear function `x ↦ u · x`
  let T : E →L[ℝ] E →L[ℝ] ℝ := ⟨⟨⟨fun u => innerSL ℝ u, map_add _⟩, fun c u => by ext; simp⟩, (innerSL ℝ).continuous⟩
  have e : fderiv ℝ L = fun y => T (gradient L y) := funext fun y => by
    ext u; exact InnerProductSpace.toDual_symm_apply.symm
  have d : HasFDerivAt (fderiv ℝ L) (T.comp (hessian L x)) x := by
    rw [e]; exact T.hasFDerivAt.comp x t.hasFDerivAt
  have s := second_derivative_symmetric_of_eventually
    (Eventually.of_forall fun y => (h.differentiable (by norm_num)).differentiableAt.hasFDerivAt) d a b
  have s' : ⟪hessian L x a, b⟫ = ⟪hessian L x b, a⟫ := s
  rw [s', real_inner_comm]

variable {loss : ι → E → ℝ} {m : E} {M lam ς r : ℝ}

namespace Regular

theorem total_smooth (A : Regular loss m M lam ς r) : ContDiff ℝ 1 (total loss) := ContDiff.sum fun i _ => A.smooth i

theorem mode (A : Regular loss m M lam ς r) : ∑ i, gradient (loss i) m = 0 := by
  rw [← gradient_total A.smooth, gradient, A.minimum.fderiv_eq_zero, map_zero]

theorem sym (A : Regular loss m M lam ς r) {x : E} (hx : ‖x - m‖ ≤ r) (a b : E) :
    ⟪hessian (total loss) x a, b⟫ = ⟪a, hessian (total loss) x b⟫ := hessian_sym A.total_smooth (A.twice x hx) a b

theorem sym_m (A : Regular loss m M lam ς r) (a b : E) : ⟪hessian (total loss) m a, b⟫ = ⟪a, hessian (total loss) m b⟫ :=
  A.sym (by simpa using A.r_pos.le) a b

theorem low (A : Regular loss m M lam ς r) (x : E) : Fintype.card ι * lam * ‖x‖ ^ 2 ≤ ⟪hessian (total loss) m x, x⟫ := by
  have := form_of_le A.lower x
  change ⟪x, (Fintype.card ι * lam) • x⟫ ≤ _ at this
  rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm] at this

theorem up (A : Regular loss m M lam ς r) (x : E) : ⟪hessian (total loss) m x, x⟫ ≤ Fintype.card ι * M * ‖x‖ ^ 2 := by
  have := form_of_le A.upper x
  change _ ≤ ⟪x, (Fintype.card ι * M) • x⟫ at this
  rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm] at this

/-- The remainder of the gradient. -/
theorem remainder (A : Regular loss m M lam ς r) {x : E} (hx : ‖x - m‖ ≤ r) :
    ‖gradient (total loss) x - hessian (total loss) m (x - m)‖ ≤ Fintype.card ι * (M * ‖x - m‖ ^ 2) := by
  have κ0 := zero_le_one.trans A.one_le
  have g0 : gradient (total loss) m = 0 := by rw [gradient_total A.smooth, A.mode]
  have k := (convex_closedBall m ‖x - m‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun y => gradient (total loss) y - hessian (total loss) m (y - m)) (f' := fun y => hessian (total loss) y - hessian (total loss) m)
    (C := Fintype.card ι * M * ‖x - m‖) (x := m) (y := x) (fun y hy => ?_) (fun y hy => ?_) (by simp) (by simp [dist_eq_norm])
  · simp only [sub_self, map_zero, g0, sub_zero] at k
    calc _ ≤ _ := k
      _ = _ := by ring
  · have hy' : ‖y - m‖ ≤ r := by rw [Metric.mem_closedBall, dist_eq_norm] at hy; exact hy.trans hx
    refine (HasFDerivAt.sub (A.twice y hy').hasFDerivAt ?_).hasFDerivWithinAt
    exact (hessian (total loss) m).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const m)
  · have hy' : ‖y - m‖ ≤ ‖x - m‖ := by rw [Metric.mem_closedBall, dist_eq_norm] at hy; exact hy
    exact (A.hessian_near y (hy'.trans hx)).trans (by gcongr)

/-- The Hessian at a point near `m`. -/
theorem near (A : Regular loss m M lam ς r) {q : E} (hq : ‖q - m‖ ≤ r) (x : E) :
    Fintype.card ι * (lam - M * ‖q - m‖) * ‖x‖ ^ 2 ≤ ⟪hessian (total loss) q x, x⟫ ∧
      ⟪hessian (total loss) q x, x⟫ ≤ Fintype.card ι * (M * (1 + r)) * ‖x‖ ^ 2 := by
  have κ0 := zero_le_one.trans A.one_le
  have d : |⟪hessian (total loss) q x, x⟫ - ⟪hessian (total loss) m x, x⟫| ≤ Fintype.card ι * M * ‖q - m‖ * ‖x‖ ^ 2 := by
    rw [← inner_sub_left]
    calc |⟪hessian (total loss) q x - hessian (total loss) m x, x⟫| ≤ ‖(hessian (total loss) q - hessian (total loss) m) x‖ * ‖x‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖hessian (total loss) q - hessian (total loss) m‖ * ‖x‖ * ‖x‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ Fintype.card ι * M * ‖q - m‖ * ‖x‖ * ‖x‖ := by gcongr; exact A.hessian_near q hq
      _ = _ := by ring
  obtain ⟨d1, d2⟩ := abs_le.mp d
  have a := A.low x
  have b := A.up x
  have c : Fintype.card ι * M * ‖q - m‖ * ‖x‖ ^ 2 ≤ Fintype.card ι * M * r * ‖x‖ ^ 2 := by gcongr
  constructor <;> nlinarith

/-- **Condition (29) gives the assumptions of the archive**, in which `H` is the mean of the Hessians of the losses. -/
theorem data (A : Regular loss m M lam ς r) (N0 : 0 < Fintype.card ι) :
    BigDefs.Data (fun i => gradient (loss i)) m ((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m) M lam ς r := by
  have N1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast N0
  have κ0 := zero_le_one.trans A.one_le
  have ap : ∀ x, ((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m) x = (Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m x := fun _ => rfl
  have s : ∀ x y, ⟪((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m) x, y⟫ = ⟪x, ((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m) y⟫ :=
    fun x y => by rw [ap, ap, real_inner_smul_left, real_inner_smul_right, A.sym_m]
  have f : ∀ x, ⟪((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m) x, x⟫ = (Fintype.card ι : ℝ)⁻¹ * ⟪hessian (total loss) m x, x⟫ :=
    fun x => by rw [ap, real_inner_smul_left]
  have lo : ∀ x, lam * ‖x‖ ^ 2 ≤ ⟪((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m) x, x⟫ := fun x => by
    rw [f, ← div_eq_inv_mul, le_div_iff₀ N1]; linarith [A.low x]
  have hi : ∀ x, ⟪((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m) x, x⟫ ≤ M * ‖x‖ ^ 2 := fun x => by
    rw [f, ← div_eq_inv_mul, div_le_iff₀ N1]; linarith [A.up x]
  refine ⟨A.one_le, A.lam_pos, A.ς_pos, A.r_pos, fun i => gradient_continuous (A.smooth i), A.mode, A.size, A.lipschitz, fun x hx => ?_, s,
    lo, fun x => ?_, fun x => ?_⟩
  · have := A.remainder hx
    rw [gradient_total A.smooth] at this
    rwa [ap, smul_smul, mul_inv_cancel₀ N1.ne', one_smul]
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rcases eq_or_ne x 0 with x0 | x0
    · simp [x0]
    have κ1 : 0 < M := by
      have a := (lo x).trans (hi x)
      have b : 0 < ‖x‖ := norm_pos_iff.mpr x0
      exact A.lam_pos.trans_le (le_of_mul_le_mul_right a (by positivity))
    calc _ ≤ M * ⟪((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m) x, x⟫ :=
          DampCov.cs s (fun y => (by have := A.lam_pos; positivity : (0 : ℝ) ≤ lam * ‖y‖ ^ 2).trans (lo y)) hi κ1 x
      _ ≤ M * (M * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (hi x) κ0
      _ = _ := by ring
  · have := form_of_le A.vary x
    change ⟪x, (Fintype.card ι * ς) • x⟫ ≤ _ at this
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, _root_.sum_apply, inner_sum] at this
    calc _ = Fintype.card ι * ς * ‖x‖ ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := sum_congr rfl fun i _ => by rw [outer_apply, real_inner_smul_right, real_inner_comm x, sq]

end Regular

theorem dataScore_eq (i : ι) (x : E) : dataScore loss i x =
    BigDefs.score (fun i => gradient (loss i)) x + BigDefs.err (fun i => gradient (loss i)) i x :=
  (BigDefs.score_add_err (fun i => gradient (loss i)) i x).symm

variable [MeasurableSpace E] [BorelSpace E] {J : Type*} [Fintype J] [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem dataScore_measurable (h : ∀ i, ContDiff ℝ 1 (loss i)) (i : ι) : Measurable (dataScore loss i) :=
  ((gradient_continuous (h i)).const_smul (-(Fintype.card ι : ℝ))).measurable

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace E] [BorelSpace E] in
theorem state_data (h γ : ℝ) (k : ℕ) (ω : State E × (ℕ → Draws J ι E)) :
    state h γ (dataScore loss) k ω = GrowRuns.run (BigDefs.alg (fun i => gradient (loss i)) h γ) ω.1 ω.2 k := state_eq h γ _ k ω

omit [MeasurableSingletonClass ι] in
theorem uniform_weights {p : Measure ι} (hp : ∀ i, p.real {i} = 1 / Fintype.card ι) : (fun i => p.real {i}) = BigDefs.unif ι :=
  funext fun i => by rw [hp, one_div]; rfl

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype J] [Fintype ι] in
/-- The covariance matrix depends only on the distribution of a random vector. -/
theorem covMatrix_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {f : Ω → Ω'} (hf : Measurable f) {X : Ω' → E}
    (hX : Measurable X) : covMatrix (P.map f) X = covMatrix P fun ω => X (f ω) := by
  have a : ∫ τ, X τ ∂P.map f = ∫ τ, X (f τ) ∂P := integral_map hf.aemeasurable hX.aestronglyMeasurable
  rw [covMatrix, a]
  exact integral_map hf.aemeasurable (continuous_outer.comp_aestronglyMeasurable (hX.sub_const _).aestronglyMeasurable)

omit [Fintype J] [Fintype ι] [MeasurableSingletonClass ι] in
/-- The coupling of the archive gives a random vector near the position. -/
theorem near_of_coupling {μ μs : Measure (E × E)} [IsProbabilityMeasure μ] {ν : Measure (Draws J ι E)} [IsProbabilityMeasure ν]
    {F : E × E → Draws J ι E → E × E} (mF : Measurable fun q : (E × E) × Draws J ι E => F q.1 q.2) {k : ℕ} [IsProbabilityMeasure μs]
    {N ε : ℝ} (N0 : 0 < N) {Q : Measure ((E × E) × (E × E))}
    (hQ : Q ∈ RateTransport.Cpl ((μ.prod (Measure.infinitePi fun _ : ℕ => ν)).map fun o => path F o.1 o.2 k) μs)
    (small : Q.real {o | ε ≤ √N * ‖o.1.1 - o.2.1‖} ≤ ε) :
    Near (μ.prod (Measure.infinitePi fun _ : ℕ => ν)) (fun ω => (path F ω.1 ω.2 k).1) (μs.map Prod.fst) (ε / √N) ε := by
  obtain ⟨h1, h2⟩ := hQ
  have mp := path_measurable mF k
  have pQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mp (h2 ▸ inferInstance)
  have mf : Measurable fun o : (E × E) × (E × E) => (o.1.1, o.2.1) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have sq : 0 < √N := sqrt_pos.mpr N0
  refine ⟨Q.map fun o => (o.1.1, o.2.1), (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr pQ, ?_, ?_, ?_⟩
  · have e1 : (Q.map fun o => (o.1.1, o.2.1)).map Prod.fst = (Q.map Prod.fst).map Prod.fst := by
      rw [Measure.map_map measurable_fst mf, Measure.map_map measurable_fst measurable_fst]; rfl
    rw [e1, h1, Measure.map_map measurable_fst mp]; rfl
  · rw [← h2, Measure.map_map measurable_snd mf, Measure.map_map measurable_fst measurable_snd]; rfl
  · have ms : MeasurableSet {q : E × E | ε / √N ≤ ‖q.1 - q.2‖} := measurableSet_le measurable_const (measurable_fst.sub measurable_snd).norm
    rw [map_measureReal_apply mf ms]
    refine le_trans (le_of_eq ?_) small
    congr 1
    ext o
    change ε / √N ≤ ‖o.1.1 - o.2.1‖ ↔ ε ≤ √N * ‖o.1.1 - o.2.1‖
    rw [div_le_iff₀' sq]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- For a convex `L` the posterior is a probability measure with finite second moments. -/
theorem posterior_moments {m : E} {M lam ς r : ℝ} (A : Regular loss m M lam ς r) (N0 : 0 < Fintype.card ι)
    (cv : ConvexOn ℝ Set.univ (total loss)) :
    IsProbabilityMeasure (posterior (total loss)) ∧ MemLp id 2 (posterior (total loss)) := by
  have ne : Nonempty ι := Fintype.card_pos_iff.mp N0
  have gr : ∀ x, HasGradientAt (total loss) (∑ i, gradient (loss i) x) x := fun x => by
    rw [← gradient_total A.smooth]; exact (A.total_smooth.differentiable (by norm_num)).differentiableAt.hasGradientAt
  obtain ⟨_, -, h⟩ := BigPost.rate (E := E) M lam r
  obtain ⟨pr, m2, -⟩ := h (A.data N0) gr cv
  have := pr
  have k := m2.add (memLp_const m)
  have e : (fun x : E => x - m) + (fun _ => m) = id := funext fun x => sub_add_cancel x m
  rw [e] at k
  exact ⟨pr, k⟩

/-- The conclusion for one step size, from the archive. -/
theorem nearPosterior_of_win {m q₀ : E} {M lam ς r γ ε k₀ k₁ h : ℝ} {Hinv : E →L[ℝ] E}
    (A : Regular loss m M lam ς r) (N0 : 0 < Fintype.card ι) (inverse : hessian (total loss) m * Hinv = 1) {p : Measure ι}
    [IsProbabilityMeasure p] {T₀ T : ℝ} (e0 : k₀ = T₀ * Fintype.card ι) (e1 : k₁ = T * Fintype.card ι)
    (W : BigWin.Win (fun i => gradient (loss i)) m ((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m) q₀ (batchLaw J p) h γ
      ((Measure.dirac q₀).prod (stdGaussian E)) 0.841 1.146 ε T₀ T)
    (cov : ConvexOn ℝ Set.univ (total loss) → BigPost.Cov (BigPostGen.post (total loss)) (fun i => gradient (loss i)) m
      ((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m) q₀ (batchLaw J p) h γ (0.841 - ε) (1.146 + ε))
    (mode : ConvexOn ℝ Set.univ (total loss) → ‖∫ x, x ∂posterior (total loss) - m‖ ≤ ε / √(Fintype.card ι)) :
    NearPosterior J p loss m q₀ Hinv γ ε k₀ k₁ h := by
  have N1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast N0
  obtain ⟨μs, ⟨pμ, f2⟩, st, -, mean, ⟨I, hI, band⟩, near⟩ := W
  have inv : ∀ x, hessian (total loss) m (Hinv x) = x := fun x => congrArg (fun T : E →L[ℝ] E => T x) inverse
  -- the positions of the stationary distribution have finite second moments
  have fst2 : MemLp Prod.fst 2 μs := by
    refine memLp_of_forms fun a => ?_
    have := (f2 (a, 0)).add (memLp_const ⟪a, m⟫)
    refine this.congr_norm ((measurable_const.inner measurable_fst).aestronglyMeasurable) (.of_forall fun w => ?_)
    simp [NoiseLimit.lin, inner_sub_right]
  have mm : ∀ y, ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs = ⟪y, covMatrix μs Prod.fst y⟫ := fun y => by
    rw [covMatrix_form fst2, variance_eq_integral (memLp_form fst2 y).aemeasurable, mean]
    simp only [inner_sub_right]
  -- the inverse of the mean Hessian
  have hN : ∀ x, I x = (Fintype.card ι : ℝ) • Hinv x := fun x => by
    have a : hessian (total loss) m (I x - (Fintype.card ι : ℝ) • Hinv x) = 0 := by
      have := hI x
      change (Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m (I x) = x at this
      rw [map_sub, map_smul, inv, sub_eq_zero, ← this, smul_smul, mul_inv_cancel₀ N1.ne', one_smul, this]
    have b := A.low (I x - (Fintype.card ι : ℝ) • Hinv x)
    rw [a, inner_zero_left] at b
    have c : 0 < Fintype.card ι * lam := mul_pos N1 A.lam_pos
    have d : ‖I x - (Fintype.card ι : ℝ) • Hinv x‖ ^ 2 ≤ 0 := by
      by_contra k; push Not at k; exact absurd b (not_le.mpr (mul_pos c k))
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm d (sq_nonneg _))))
  have symI : ∀ x y, ⟪Hinv x, y⟫ = ⟪x, Hinv y⟫ := fun x y => by conv_lhs => rw [← inv y, ← A.sym_m, inv]
  have sI : ∀ (t : ℝ) x y, ⟪(t • Hinv) x, y⟫ = ⟪x, (t • Hinv) y⟫ := fun t x y => by
    change ⟪t • Hinv x, y⟫ = ⟪x, t • Hinv y⟫; rw [real_inner_smul_left, real_inner_smul_right, symI]
  have sS := covMatrix_sym fst2
  have eS : covMatrix (μs.map Prod.fst) id = covMatrix μs Prod.fst := covMatrix_map measurable_fst measurable_id
  refine ⟨μs.map Prod.fst, (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr pμ,
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr fst2, ?_, ?_, fun cv => ⟨mode cv, ?_⟩, fun k a b => ?_⟩
  · rw [integral_map (f := fun y : E => y) measurable_fst.aemeasurable aestronglyMeasurable_id]
    refine ext_inner_left ℝ fun y => ?_
    rw [← mean y, integral_inner (fst2.integrable one_le_two)]
  · rw [eS]
    refine ⟨le_of_form (sI _) sS fun y => ?_, le_of_form sS (sI _) fun y => ?_⟩
    · have := (band y).1
      rw [hN, mm, real_inner_smul_right] at this
      change ⟪y, (0.841 : ℝ) • Hinv y⟫ ≤ _
      rw [real_inner_smul_right]
      exact le_of_mul_le_mul_left (by linarith) N1
    · have := (band y).2
      rw [hN, mm, real_inner_smul_right] at this
      change _ ≤ ⟪y, (1.146 : ℝ) • Hinv y⟫
      rw [real_inner_smul_right]
      exact le_of_mul_le_mul_left (by linarith) N1
  · rw [eS]
    have K := cov cv μs pμ st
    obtain ⟨pr, F⟩ := posterior_moments A N0 cv
    have sP : ∀ (t : ℝ) x y, ⟪(t • covMatrix (posterior (total loss)) id) x, y⟫ = ⟪x, (t • covMatrix (posterior (total loss)) id) y⟫ :=
      fun t x y => by
        change ⟪t • covMatrix (posterior (total loss)) id x, y⟫ = ⟪x, t • covMatrix (posterior (total loss)) id y⟫
        rw [real_inner_smul_left, real_inner_smul_right, covMatrix_sym F]
    have v : ∀ y, ⟪y, covMatrix (posterior (total loss)) id y⟫ = Var[fun x => ⟪y, x⟫; BigPostGen.post (total loss)] := fun y => covMatrix_form F y
    constructor
    · refine le_of_form (sP _) sS fun y => ?_
      change ⟪y, (0.841 - ε) • covMatrix (posterior (total loss)) id y⟫ ≤ _
      rw [real_inner_smul_right, v, ← mm]; exact (K y).1
    · refine le_of_form sS (sP _) fun y => ?_
      change _ ≤ ⟪y, (1.146 + ε) • covMatrix (posterior (total loss)) id y⟫
      rw [real_inner_smul_right, v, ← mm]; exact (K y).2
  · obtain ⟨Q, hQ, small⟩ := near k (e0 ▸ a) (e1 ▸ b)
    have e : (fun o : State E × (ℕ → Draws J ι E) => GrowRuns.run (BigDefs.alg (fun i => gradient (loss i)) h γ) o.1 o.2 k) =
        fun o => path (step h γ (dataScore loss)) o.1 o.2 k := funext fun o => (state_data h γ k o).symm
    rw [e] at hQ
    exact near_of_coupling (step_measurable (dataScore_measurable A.smooth) h γ) N1 hQ small

end Bridge

/-! ### The theorem -/

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- For many observations the start is so near to `m` that the Hessian there is a matrix for the power iteration. -/
theorem start_facts (M lam ς r C₀ : ℝ) : ∃ n : ℕ, ∀ {ι : Type u} [Fintype ι], n ≤ Fintype.card ι → ∀ {loss : ι → E → ℝ} {m : E},
    Regular loss m M lam ς r → ∀ q₀, ‖q₀ - m‖ ≤ C₀ / √(Fintype.card ι) → 0 < Fintype.card ι ∧ √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ ∧
      (∀ x y, ⟪hessian (total loss) q₀ x, y⟫ = ⟪x, hessian (total loss) q₀ y⟫) ∧ (∀ x, x ≠ 0 → 0 < ⟪hessian (total loss) q₀ x, x⟫) ∧
      ∀ x, ⟪hessian (total loss) q₀ x, x⟫ ≤ Fintype.card ι * (M * (1 + r)) * ‖x‖ ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ k : ℕ, n ≤ k → 0 < lam → 0 < r → C₀ / √k ≤ r ∧ M * (C₀ / √k) < lam := by
    have t : Tendsto (fun n : ℕ => C₀ / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    by_cases h : 0 < lam ∧ 0 < r
    · have a := t.eventually (gt_mem_nhds h.2)
      have b := (t.const_mul M).eventually (gt_mem_nhds (show M * 0 < lam by simpa using h.1))
      obtain ⟨n, hn⟩ := eventually_atTop.mp (a.and b)
      exact ⟨n, fun k hk _ _ => ⟨(hn k hk).1.le, (hn k hk).2⟩⟩
    · exact ⟨0, fun k _ a b => absurd ⟨a, b⟩ h⟩
  refine ⟨max n 1, fun {ι} _ hN {loss m} A q₀ hq => ?_⟩
  have N0 : 0 < Fintype.card ι := (le_max_right _ _).trans hN
  have N0' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast N0
  have κ0 := zero_le_one.trans A.one_le
  obtain ⟨q1, q2⟩ := hn _ ((le_max_left _ _).trans hN) A.lam_pos A.r_pos
  have near := A.near (hq.trans q1)
  refine ⟨N0, ?_, A.sym (hq.trans q1), fun x hx => lt_of_lt_of_le ?_ (near x).1, fun x => (near x).2⟩
  · rw [le_div_iff₀' (sqrt_pos.mpr N0')] at hq; exact hq
  · have a : M * ‖q₀ - m‖ < lam := (mul_le_mul_of_nonneg_left hq κ0).trans_lt q2
    have b : 0 < lam - M * ‖q₀ - m‖ := by linarith
    have c : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity

omit [MeasurableSpace E] [BorelSpace E] in
/-- The automatic step of the archive. -/
theorem automaticStep_data {J : Type*} [Fintype J] (hB : 2 ≤ Fintype.card J) {ι : Type*} [Fintype ι] (loss : ι → E → ℝ) (q₀ : E) (γ : ℝ)
    {R : ℕ} (ω : (Fin R → (J → ι) × (J → ι)) × E) :
    automaticStep (hessian (total loss) q₀) (fun i => dataScore loss i q₀) γ ω =
      WarmUp.step (fun i => BigDefs.err (fun i => gradient (loss i)) i q₀) (hessian (total loss) q₀) γ ω := by
  simp only [dataScore_eq]
  rw [automaticStep_shift hB, automaticStep_eq hB]

omit [MeasurableSpace E] [BorelSpace E] in
theorem total_gradient {ι : Type*} [Fintype ι] {loss : ι → E → ℝ} {m : E} {M lam ς r : ℝ} (A : Regular loss m M lam ς r) (x : E) :
    HasGradientAt (total loss) (∑ i, gradient (loss i) x) x := by
  rw [← gradient_total A.smooth]; exact (A.total_smooth.differentiable (by norm_num)).differentiableAt.hasGradientAt

/-- For a convex loss the distance of the mean of the posterior from the mode is of the order `1 / N`. -/
theorem mean_near (M lam r : ℝ) {ε : ℝ} (e0 : 0 < ε) : ∃ n : ℕ, ∀ {ι : Type u} [Fintype ι], n ≤ Fintype.card ι → ∀ {loss : ι → E → ℝ} {m : E}
    {ς : ℝ}, Regular loss m M lam ς r → ConvexOn ℝ Set.univ (total loss) → ‖∫ x, x ∂posterior (total loss) - m‖ ≤ ε / √(Fintype.card ι) := by
  obtain ⟨C, -, hC⟩ := BigPost.rate.{u} (E := E) M lam r
  refine ⟨max ⌈(C / ε) ^ 2⌉₊ 1, fun {ι} _ hN {loss m ς} A cv => ?_⟩
  have N0 : 0 < Fintype.card ι := (le_max_right _ _).trans hN
  have ne : Nonempty ι := Fintype.card_pos_iff.mp N0
  have s0 : 0 < √(Fintype.card ι : ℝ) := sqrt_pos.mpr (by exact_mod_cast N0)
  have big : C / ε ≤ √(Fintype.card ι) :=
    le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN))
  obtain ⟨-, -, -, -, -, h⟩ := hC (A.data N0) (total_gradient A) cv
  obtain ⟨pr, F⟩ := posterior_moments A N0 cv
  have e : ∫ x, (x - m) ∂BigPostGen.post (total loss) = ∫ x, x ∂posterior (total loss) - m := by
    have := integral_sub (F.integrable one_le_two) (integrable_const m)
    rwa [integral_const, probReal_univ, one_smul] at this
  rw [e] at h
  rw [le_div_iff₀' s0]
  refine h.trans ?_
  rw [div_le_iff₀ s0, mul_comm]
  rwa [div_le_iff₀ e0] at big

/-- **Theorem 8** (`thm:many`). The numbers `M`, `λ`, `ς`, `r` and `C₀` come first, then the numbers `β₀`, `β₁`, `c` and `C`, then `ε`, the
power and `N₀`, and the data set comes last. So these numbers and `N₀` are the same for all data sets with the same constants. Outside of
one event of the warm-up the automatic step is between `β₀ / N` and `β₁ / N`, and the conclusion holds for every step from `β₀ / N` up to
the automatic step. -/
theorem many_data [Nontrivial E] (J : Type w) [Fintype J] (hB : 2 ≤ Fintype.card J) {M lam ς r C₀ γ : ℝ} (hγ : 0 < γ) :
    ∃ β₀ β₁ c C : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ power : ℕ, 1 ≤ power → ∃ N₀ : ℕ,
      ∀ {ι : Type u} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι], N₀ ≤ Fintype.card ι →
      -- the data and the posterior
      ∀ (loss : ι → E → ℝ) (m : E), Regular loss m M lam ς r → ∀ Hinv : E →L[ℝ] E, hessian (total loss) m * Hinv = 1 →
      -- the start, and the distribution `p` of an observation in a batch
      ∀ q₀, ‖q₀ - m‖ ≤ C₀ / √(Fintype.card ι) → ∀ (p : Measure ι) [IsProbabilityMeasure p], (∀ i, p.real {i} = 1 / Fintype.card ι) →
      -- the probability that the conclusion fails
      ∀ R : ℕ, (warmUpLaw J p R E).real {ω | ¬ (
        let h' := automaticStep (hessian (total loss) q₀) (fun i => dataScore loss i q₀) γ ω
        β₀ / Fintype.card ι ≤ h' ∧ h' ≤ β₁ / Fintype.card ι ∧ ∀ h, β₀ / Fintype.card ι ≤ h → h ≤ h' →
          NearPosterior J p loss m q₀ Hinv γ ε (C * log (1 / ε) * Fintype.card ι) ((Fintype.card ι : ℝ) ^ power) h)} ≤ exp (-(c * R)) := by
  classical
  obtain ⟨β₀, β₁, C, c, β0, C0, c0, W⟩ := BigLongWarm.warm.{u} (E := E) (J := J) (κ := M) (l := lam) (ς := ς) (r := r) (γ₀ := γ) (γ₁ := γ)
    (C₀ := C₀) (Λ := M * (1 + r)) hB hγ
  refine ⟨β₀, β₁, c, C, β0, c0, C0, fun ε e0 e1 power hp => ?_⟩
  obtain ⟨n₁, W⟩ := W ε e0 e1 (power - 1)
  obtain ⟨n₂, V⟩ := BigPost.cov_of_win.{u} (E := E) (J := J) M lam ς r 1.146 e0
  obtain ⟨n₃, G⟩ := start_facts.{u} (E := E) M lam ς r C₀
  obtain ⟨n₄, P⟩ := mean_near.{u} (E := E) M lam r e0
  refine ⟨max (max n₁ n₂) (max n₃ n₄), fun {ι} _ _ _ hN loss m A Hinv inverse q₀ hq p _ hu R => ?_⟩
  have N1 : n₁ ≤ Fintype.card ι := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have N2 : n₂ ≤ Fintype.card ι := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have N3 : n₃ ≤ Fintype.card ι := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have N4 : n₄ ≤ Fintype.card ι := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨N0, hq', sym, pos, up⟩ := G N3 A q₀ hq
  have N0' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast N0
  have ne : Nonempty ι := Fintype.card_pos_iff.mp N0
  have D := A.data N0
  have hp' : ∀ b, (batchLaw J p).real {b} = CutSharp.pp (BatchVar.pr (BigDefs.unif ι)) b := fun b => by
    rw [batch_prob, uniform_weights hu]
  have K := W N1 D q₀ hq' (batchLaw J p) hp' γ le_rfl le_rfl (hessian (total loss) q₀) sym pos up R
  refine le_trans (measureReal_mono fun ω hω => ?_) K
  refine fun ⟨lo, hi, good⟩ => hω ?_
  rw [automaticStep_data hB]
  have pw : ((Fintype.card ι : ℝ) ^ power) = (Fintype.card ι : ℝ) ^ (power - 1) * Fintype.card ι := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  refine ⟨(div_le_iff₀' N0').mpr lo, (le_div_iff₀' N0').mpr hi, fun h h1 h2 => ?_⟩
  have w := good h ((div_le_iff₀' N0').mp h1) h2
  exact nearPosterior_of_win A N0 inverse rfl pw w
    (fun cv => V N2 D (total_gradient A) cv (by norm_num) (by norm_num) (by norm_num) w) (P N4 A)

/-! ### The assumptions can hold -/

section Example

/-- The data of the example: every vector `± b_j` of an orthonormal basis occurs `n` times. -/
noncomputable def signs (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ)
    (i : Fin n × (Fin (Module.finrank ℝ E) × Bool)) : E := (if i.2.2 then (1 : ℝ) else -1) • stdOrthonormalBasis ℝ E i.2.1

omit [MeasurableSpace E] [BorelSpace E] in
theorem sum_signs (n : ℕ) : ∑ i, signs E n i = 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun j _ => ?_
  rw [Fintype.sum_bool]; simp [signs]

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_signs (n : ℕ) (i) : ‖signs E n i‖ = 1 := by
  rw [signs, norm_smul, (stdOrthonormalBasis ℝ E).orthonormal.1, mul_one]; split_ifs <;> simp

omit [MeasurableSpace E] [BorelSpace E] in
theorem gradient_square (a x : E) : gradient (fun x => ‖x - a‖ ^ 2 / 2) x = x - a := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  have := (((hasFDerivAt_id x).sub_const a).norm_sq).mul_const (2 : ℝ)⁻¹
  refine (this.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y => by simp [div_eq_mul_inv])
  ext y
  simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Condition (29) holds for all these data sets with the same constants.** The loss of an observation is half of its squared distance to
the parameter, so the posterior is normal. -/
theorem regular_signs [Nontrivial E] (n : ℕ) :
    Regular (fun i x => ‖x - signs E n i‖ ^ 2 / 2) 0 1 1 (1 / Module.finrank ℝ E) 1 := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card (Fin n × (Fin (Module.finrank ℝ E) × Bool)) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have sm : ∀ i, ContDiff ℝ 1 fun x => ‖x - signs E n i‖ ^ 2 / 2 := fun i => ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const 2
  have g : ∀ x, gradient (total fun i x => ‖x - signs E n i‖ ^ 2 / 2) x = N • x := fun x => by
    rw [gradient_total sm]
    simp only [gradient_square, sum_sub_distrib, sum_signs, sub_zero, sum_const, card_univ]
    rw [hN, Nat.cast_smul_eq_nsmul]
  have gf : gradient (total fun i x => ‖x - signs E n i‖ ^ 2 / 2) = fun x => N • x := funext g
  have hs : ∀ x, hessian (total fun i x => ‖x - signs E n i‖ ^ 2 / 2) x = N • (1 : E →L[ℝ] E) := fun x => by
    rw [hessian, gf]; exact ((hasFDerivAt_id x).const_smul N).fderiv
  refine ⟨le_rfl, one_pos, by positivity, one_pos, sm, fun x _ => ?_, .of_forall fun x => ?_, fun i => ?_, fun i x x' _ _ => ?_, fun x _ => ?_,
    ?_, ?_, ?_⟩
  · rw [gf]; exact ((hasFDerivAt_id x).const_smul N).differentiableAt
  · have e : ∀ x, total (fun i x => ‖x - signs E n i‖ ^ 2 / 2) x = N * (‖x‖ ^ 2 / 2) + N / 2 := fun x => by
      have : ∀ i, ‖x - signs E n i‖ ^ 2 / 2 = (‖x‖ ^ 2 / 2 + 1 / 2) - ⟪x, signs E n i⟫ := fun i => by
        rw [norm_sub_sq_real, norm_signs]; ring
      rw [total, sum_congr rfl fun i _ => this i, sum_sub_distrib, ← inner_sum, sum_signs, inner_zero_right, sum_const, card_univ,
        nsmul_eq_mul, ← hN]
      ring
    change total _ 0 ≤ total _ x
    rw [e, e]; simp; positivity
  · rw [gradient_square, zero_sub, norm_neg, norm_signs]
  · rw [gradient_square, gradient_square, sub_sub_sub_cancel_right, one_mul]
  · rw [hs, hs, sub_self, norm_zero]; positivity
  · rw [hs, ← hN, mul_one]
  · rw [hs, ← hN, mul_one]
  · refine le_of_form (fun x y => ?_) (fun x y => ?_) fun x => ?_
    · change ⟪(_ : ℝ) • x, y⟫ = ⟪x, (_ : ℝ) • y⟫; rw [real_inner_smul_left, real_inner_smul_right]
    · rw [_root_.sum_apply, _root_.sum_apply, sum_inner, inner_sum]
      exact sum_congr rfl fun i _ => by
        rw [outer_apply, outer_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm x, mul_comm]
    · change ⟪x, (_ : ℝ) • x⟫ ≤ _
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, _root_.sum_apply, inner_sum]
      have t : ∀ i, ⟪x, outer (gradient (fun x => ‖x - signs E n i‖ ^ 2 / 2) 0) x⟫ = ⟪stdOrthonormalBasis ℝ E i.2.1, x⟫ ^ 2 := fun i => by
        rw [outer_apply, gradient_square, zero_sub, real_inner_smul_right, real_inner_comm, signs]
        split_ifs <;> simp [sq, real_inner_comm x]
      rw [sum_congr rfl fun i _ => t i, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool]
      have b := (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right x
      simp only [Real.norm_eq_abs, sq_abs] at b
      rw [← mul_sum, b]
      push_cast
      field_simp
      exact le_rfl

end Example

end RTS.Paper.Thermostat
