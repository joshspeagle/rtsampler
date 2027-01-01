import RTS.Paper.Thermostat.NormalPosterior
import RTS.Cost.Subsampling.BoundAttainedOneDirection
import RTS.Cost.Subsampling.BoundForBatchMethods

/-!
# Minimax information lower bound (`thm:price`, Theorem 9)

The paper (the unknown mean `x_⋆` is `m` in Lean, and below):

> **Theorem 9 (Minimax information lower bound).** Let `π = N(x_⋆, H⁻¹)` with unknown mean `x_⋆ ∈ ℝ^D`. Consider any sequential algorithm
> that at each oracle query chooses a query point and any batch size `b ≥ 1`, receives `s(x) + η` with `η ~ N(0, Σ₁/b)`, adapts future
> choices using past replies and auxiliary randomness, and stops after finitely many queries. If the algorithm estimates `w · x_⋆` with
> MSE at most `wᵀ H⁻¹ w / k` for every `x_⋆ ∈ ℝ^D` using at most `n` expected single-observation queries for every `x_⋆`, then
> `n ≥ k c(w)`.

The cost is `c(w) = wᵀ H⁻¹ Σ₁ H⁻¹ w / wᵀ H⁻¹ w`, equation (31).

**Where to look.** `BatchMethods.Method` says what a method is, and `Method.answers`, `Method.batches`, `Method.data` and `Method.result`
describe what happens when it runs. In this file `answer` is the answer to a query, `drawCost` is `c(w)`, and `price` is the theorem.
`answer_error` says that the error of an answer has the distribution `N(0, Σ₁/b)`, and `price_sharp` gives methods for which the bound is an
equality.

**Notation.** The matrix `Hinv` is `H⁻¹`. The additional randomness of the method is a random element of a set `W` with any distribution
`μ`. The error of a single estimate is `R ξ`, where `ξ` is a standard normal vector and `R` is a matrix with `R Rᵀ = Σ₁`, so its
distribution is `N(0, Σ₁)`. The vector for the estimate `j` in the answer to the query `i` is `ξ i j`, and all these vectors are
independent. The answer to a query is the mean of its `b` estimates, so it is the score plus an error from `N(0, Σ₁/b)`. `∫⁻` is the
expectation in the form that has the value `∞` if the expectation is infinite.

**Differences from the paper.**
* A query may also have `b = 0`. Its answer is then the zero vector and costs nothing.
* The queries, the decision to stop and the estimate are measurable functions of what the method knows.
* The mean lies in a known set `C`, and the bounds for the method are assumed for the means in `C` only. The set has to contain a line in
  the direction `H⁻¹ Σ₁ H⁻¹ w`. The paper has `C = ℝ^D`.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.Paper.Thermostat

open BatchMethods (Method)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The cost of a draw** (31), `c(w) = wᵀ H⁻¹ Σ₁ H⁻¹ w / wᵀ H⁻¹ w`, with `Hinv = H⁻¹` and `Sig = Σ₁`. -/
noncomputable def drawCost (Hinv Sig : E →L[ℝ] E) (w : E) : ℝ := ⟪Hinv w, Sig (Hinv w)⟫ / ⟪w, Hinv w⟫

/-- The answer to the query `(x, b)`: the mean of `b` estimates of the score `-H (x - m)` with the errors `R (ξ j)`. -/
noncomputable def answer (H R : E →L[ℝ] E) (m : E) (q : E × ℕ) (ξ : ℕ → E) : E :=
  (q.2 : ℝ)⁻¹ • ∑ j ∈ range q.2, (-H (q.1 - m) + R (ξ j))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {W : Type*} [MeasurableSpace W]

/-- The distribution of all random numbers: the additional randomness has the distribution `μ`, and the vectors `ξ i j` are independent
standard normal vectors. -/
noncomputable def methodLaw (μ : Measure W) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Measure (W × (ℕ → ℕ → E)) :=
  μ.prod (Measure.infinitePi fun _ => Measure.infinitePi fun _ => stdGaussian E)

/-! ### The error of an answer -/

/-- **The error of an answer.** The answer to a query with `b ≥ 1` is the score at the point plus an error from `N(0, Σ₁/b)`: the error is
normal, it has the mean zero, and its covariance matrix is `Σ₁/b` with `Σ₁ = R Rᵀ`. -/
theorem answer_error (H R : E →L[ℝ] E) (m x : E) {b : ℕ} (hb : 1 ≤ b) :
    let P := Measure.infinitePi fun _ : ℕ => stdGaussian E
    let error := fun ξ : ℕ → E => answer H R m (x, b) ξ - -H (x - m)
    IsGaussian (P.map error) ∧ ∫ ξ, error ξ ∂P = 0 ∧ covMatrix P error = (b : ℝ)⁻¹ • (R * ContinuousLinearMap.adjoint R) := by
  intro P error
  have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  -- the error is the mean of the errors of the `b` estimates
  have form : error = fun ξ => (b : ℝ)⁻¹ • ∑ j : Fin b, R (ξ j) := funext fun ξ => by
    change (b : ℝ)⁻¹ • ∑ j ∈ range b, (-H (x - m) + R (ξ j)) - -H (x - m) = _
    rw [sum_add_distrib, sum_const, card_range, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ b0, add_sub_cancel_left, sum_range]
  -- these errors are independent and normal
  have law : ∀ j : ℕ, P.map (fun ξ => ξ j) = stdGaussian E := fun j => Measure.infinitePi_map_eval _ j
  have ind : iIndepFun (fun (j : Fin b) (ξ : ℕ → E) => R (ξ j)) P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => stdGaussian E) (X := fun _ => R) fun _ => R.continuous.measurable).precomp Fin.val_injective
  have one : ∀ j : Fin b, HasGaussianLaw (fun ξ : ℕ → E => R (ξ j)) P := fun j => by
    have i : IsGaussian (P.map fun ξ : ℕ → E => ξ j) := by rw [law]; infer_instance
    have c : HasGaussianLaw (fun ξ : ℕ → E => ξ (j : ℕ)) P := IsGaussian.hasGaussianLaw (measurable_pi_apply (j : ℕ)).aemeasurable
    exact c.map R
  have g : HasGaussianLaw error P := by
    rw [form]; exact (iIndepFun.hasGaussianLaw_fun_sum one ind).map ((b : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E)
  have pP : IsProbabilityMeasure P := g.isProbabilityMeasure
  -- the mean and the variance of one of them along a vector `a`
  have at1 : ∀ (a : E) (j : Fin b), (fun ξ : ℕ → E => ⟪a, R (ξ j)⟫) =
      (fun y : E => innerSL ℝ (ContinuousLinearMap.adjoint R a) y) ∘ fun ξ : ℕ → E => ξ j := fun a j =>
    funext fun ξ => (ContinuousLinearMap.adjoint_inner_left R (ξ j) a).symm
  have mean1 : ∀ (a : E) (j : Fin b), ∫ ξ, ⟪a, R (ξ j)⟫ ∂P = 0 := fun a j => by
    have i := integral_map (μ := P) (φ := fun ξ : ℕ → E => ξ j) (f := fun y : E => innerSL ℝ (ContinuousLinearMap.adjoint R a) y)
      (measurable_pi_apply _).aemeasurable (innerSL ℝ (ContinuousLinearMap.adjoint R a)).continuous.aestronglyMeasurable
    rw [law, integral_strongDual_stdGaussian] at i
    rw [at1]; exact i.symm
  have var1 : ∀ (a : E) (j : Fin b), Var[fun ξ : ℕ → E => ⟪a, R (ξ j)⟫; P] = ‖ContinuousLinearMap.adjoint R a‖ ^ 2 := fun a j => by
    have v := variance_dual_stdGaussian (innerSL ℝ (ContinuousLinearMap.adjoint R a))
    rw [innerSL_apply_norm] at v
    rw [at1, ← variance_map (innerSL ℝ (ContinuousLinearMap.adjoint R a)).continuous.measurable.aemeasurable
      (measurable_pi_apply _).aemeasurable, law]
    exact v
  have m2 : ∀ (a : E) (j : Fin b), MemLp (fun ξ : ℕ → E => ⟪a, R (ξ j)⟫) 2 P := fun a j => (one j).memLp_two.const_inner a
  have at2 : ∀ a : E, (fun ξ => ⟪a, error ξ⟫) = fun ξ => (b : ℝ)⁻¹ * (∑ j : Fin b, fun ξ : ℕ → E => ⟪a, R (ξ j)⟫) ξ := fun a => funext fun ξ => by
    rw [form, real_inner_smul_right, inner_sum, Finset.sum_apply]
  refine ⟨g.isGaussian_map, ?_, ext_of_form (covMatrix_sym g.memLp_two) (fun u v => ?_) fun a => ?_⟩
  · refine ext_inner_left ℝ fun a => ?_
    rw [← integral_inner g.integrable, inner_zero_right, at2, integral_const_mul]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ => (m2 a j).integrable one_le_two]
    simp only [mean1, sum_const_zero, mul_zero]
  · change ⟪(b : ℝ)⁻¹ • R (ContinuousLinearMap.adjoint R u), v⟫ = ⟪u, (b : ℝ)⁻¹ • R (ContinuousLinearMap.adjoint R v)⟫
    rw [real_inner_smul_left, real_inner_smul_right]
    congr 1
    exact (ContinuousLinearMap.adjoint_inner_right R _ _).symm.trans (ContinuousLinearMap.adjoint_inner_left R _ _)
  · change _ = ⟪(b : ℝ)⁻¹ • R (ContinuousLinearMap.adjoint R a), a⟫
    rw [real_inner_comm, covMatrix_form g.memLp_two, at2, variance_const_mul,
      IndepFun.variance_sum (fun j _ => m2 a j) fun i _ j _ ij => (ind.indepFun ij).comp (φ := fun y : E => ⟪a, y⟫) (ψ := fun y : E => ⟪a, y⟫)
        (by fun_prop) (by fun_prop)]
    simp only [var1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    field_simp

/-! ### The theorem -/

/-- **Theorem 9 (Minimax information lower bound).** Suppose that a method estimates `w · m` with a mean squared error of at most `wᵀ H⁻¹ w / k`
and uses on average at most `n` estimates of the score, for all means `m` on a line in the direction `H⁻¹ Σ₁ H⁻¹ w`. Then `n ≥ k c(w)`. -/
theorem price {H Hinv Sig R : E →L[ℝ] E}
    -- the posterior precision `H` is symmetric and positive definite, `Hinv = H⁻¹`, and `R Rᵀ = Σ₁`
    (symm : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (pos : ∀ x, x ≠ 0 → 0 < ⟪x, H x⟫) (inverse : H * Hinv = 1)
    (root : R * ContinuousLinearMap.adjoint R = Sig) {w : E} (hw : w ≠ 0)
    -- the mean `m` lies in a set `C` that contains a line in the direction `H⁻¹ Σ₁ H⁻¹ w`, such as the whole space
    {C : Set E} {x : E} (line : ∀ t : ℝ, x + t • Hinv (Sig (Hinv w)) ∈ C)
    -- a method with any additional randomness, which stops after finitely many queries
    (M : Method W E E) (μ : Measure W) [IsProbabilityMeasure μ] (stops : ∀ m ∈ C, ∀ᵐ ω ∂methodLaw μ E, M.Stops (answer H R m) ω)
    -- its mean squared error is at most `wᵀ H⁻¹ w / k`, and it uses on average at most `n` estimates of the score
    {k : ℝ} {n : ℝ≥0} (hk : 0 < k)
    (error : ∀ m ∈ C, ∫⁻ ω, ENNReal.ofReal ((M.result (answer H R m) ω - ⟪w, m⟫) ^ 2) ∂methodLaw μ E ≤ ENNReal.ofReal (⟪w, Hinv w⟫ / k))
    (use : ∀ m ∈ C, ∫⁻ ω, (M.data (answer H R m) ω : ℝ≥0∞) ∂methodLaw μ E ≤ n) :
    k * drawCost Hinv Sig w ≤ n := by
  have inv : ∀ x, H (Hinv x) = x := fun x => congrArg (fun T : E →L[ℝ] E => T x) inverse
  have symC : ∀ x y, ⟪Hinv x, y⟫ = ⟪x, Hinv y⟫ := CostLaw.symJ symm inv
  have u0 : 0 < ⟪w, Hinv w⟫ := CostLaw.posJ (fun x hx => by rw [real_inner_comm]; exact pos x hx) inv hw
  subst root
  -- the direction in which the errors hide `w · m` best, and the information `v` of one estimate about it
  obtain ⟨h1, h2⟩ := CostGaussian.worst_shift (S := R) inv symC w
  obtain ⟨Λ, info⟩ := CostGaussian.informed_batch H R h1
  have key := BatchBound.lower_bound info M μ line w (by positivity) stops use error
  have cost : drawCost Hinv (R * ContinuousLinearMap.adjoint R) w = ‖ContinuousLinearMap.adjoint R (Hinv w)‖ ^ 2 / ⟪w, Hinv w⟫ := by
    rw [drawCost, ← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left]; rfl
  rw [h2] at key
  rw [cost]
  obtain ⟨v, hv⟩ : ∃ v, v = ‖ContinuousLinearMap.adjoint R (Hinv w)‖ ^ 2 := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; positivity
  rw [← hv] at key ⊢
  rcases v0.eq_or_lt with h | h
  · rw [← h, zero_div, mul_zero]; exact n.2
  · have a : v ≤ ⟪w, Hinv w⟫ / k * n := le_of_mul_le_mul_left (by linarith) h
    rw [← mul_div_assoc, div_le_iff₀ u0]
    calc k * v ≤ k * (⟪w, Hinv w⟫ / k * n) := by gcongr
      _ = _ := by field_simp

/-- **The bound is attained.** For every number `b ≥ 1` there is a method that makes one query with `b` estimates and has the mean squared
error `wᵀ H⁻¹ w c(w) / b` for every mean `m`. If `c(w) > 0`, this error is `wᵀ H⁻¹ w / k` with `k = b / c(w)`, and with `n = b` the bound
`k c(w) ≤ n` of `price` is an equality. -/
theorem price_sharp {H Hinv Sig R : E →L[ℝ] E} (symm : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (pos : ∀ x, x ≠ 0 → 0 < ⟪x, H x⟫) (inverse : H * Hinv = 1)
    (root : R * ContinuousLinearMap.adjoint R = Sig) {w : E} (hw : w ≠ 0) {b : ℕ} (hb : 1 ≤ b) :
    ∃ M : Method Unit E E, ∀ m, (∀ᵐ ω ∂methodLaw (Measure.dirac ()) E, M.Stops (answer H R m) ω) ∧
      ∫⁻ ω, (M.data (answer H R m) ω : ℝ≥0∞) ∂methodLaw (Measure.dirac ()) E = b ∧
      ∫⁻ ω, ENNReal.ofReal ((M.result (answer H R m) ω - ⟪w, m⟫) ^ 2) ∂methodLaw (Measure.dirac ()) E =
        ENNReal.ofReal (⟪w, Hinv w⟫ * drawCost Hinv Sig w / b) := by
  have inv : ∀ x, H (Hinv x) = x := fun x => congrArg (fun T : E →L[ℝ] E => T x) inverse
  have u0 : 0 < ⟪w, Hinv w⟫ := CostLaw.posJ (fun x hx => by rw [real_inner_comm]; exact pos x hx) inv hw
  have mf : Measurable fun a : E => ⟪Hinv w, a⟫ := by fun_prop
  refine ⟨BatchMethods.once Unit 0 b mf, fun m => ?_⟩
  have run := fun ω => BatchMethods.once_run (W := Unit) (0 : E) b mf (answer H R m) ω
  have pr : IsProbabilityMeasure (methodLaw (Measure.dirac ()) E) := by unfold methodLaw; infer_instance
  refine ⟨.of_forall fun ω => (run ω).1, ?_, ?_⟩
  · simp only [(run _).2.1, lintegral_const, measure_univ, mul_one]
  · simp only [(run _).2.2]
    obtain ⟨h1, h2⟩ := (CostSharp.attained (S := R) inv symm w hb).2.2.2.2 m
    have e := ofReal_integral_eq_lintegral_ofReal h1.integrable_sq (.of_forall fun _ => sq_nonneg _)
    rw [h2] at e
    refine e.symm.trans (congrArg ENNReal.ofReal ?_)
    rw [drawCost, mul_div_cancel₀ _ u0.ne', ← root, real_inner_comm]; rfl

end RTS.Paper.Thermostat
