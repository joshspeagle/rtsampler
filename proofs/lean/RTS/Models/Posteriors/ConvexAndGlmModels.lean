import RTS.Models.Posteriors.LayeredPosteriors

/-!
# Convex potentials and generalized linear models are models (paper: `prop:models`)

The field is `F x = x`.
* `convex`: smooth convex potentials that grow at least quadratically, if their derivatives grow more slowly than every exponential of the
  potential. The reason is `L x - L 0 ≤ DL(x) x`.
* `glm`: generalized linear models with independent normal priors, for all losses of the class `Loss`. The losses need not be convex.
* `poisson_regression`: counts with the log link. The derivatives of its score grow exponentially. `convex_poisson` derives it from `convex`,
  which shows that the assumptions of `convex` hold in this example.
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff Nat

namespace RTS.MdlNetConvex

open MdlDefs MdlNetBase MdlNetBlock MdlNetLoss MdlNetPrior

/-- **Convex potentials are models** with the field `F x = x`. -/
theorem convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : E → ℝ} (hs : ContDiff ℝ ∞ L)
    (hc : ConvexOn ℝ Set.univ L) (one : ∀ x, 1 ≤ L x) {ρ C : ℝ} (ρ0 : 0 < ρ) (low : ∀ x, ρ * ‖x‖ ^ 2 ≤ L x + C)
    (slow : ∀ (i : ℕ) (θ : ℝ), 0 < θ → ∃ A : ℝ, ∀ x, ‖iteratedFDeriv ℝ i L x‖ ≤ A * exp (θ * L x)) : Model L fun x => x := by
  have sm : Sm L L := Sm.of_iter (fun x => zero_le_one.trans (one x)) hs fun i θ hθ => by
    obtain ⟨A, hA⟩ := slow i θ hθ
    refine ⟨|A|, abs_nonneg _, fun x => ?_⟩
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (hA x).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (exp_pos _).le)
  refine model_of sm one ρ0 (C := C + L 0) (fun x => ?_) ⟨1, fun x y => by simp⟩ (fun x => (real_inner_self_eq_norm_sq x).ge)
    (fun K => ⟨1 + |K|, fun x hx => ?_⟩) fun x => ?_
  · linarith [low x, one 0]
  · rw [real_inner_self_eq_norm_sq] at hx
    nlinarith [norm_nonneg x, le_abs_self K, abs_nonneg K, sq_nonneg (‖x‖ - 1)]
  · have h1 := convex_first hc (hs.differentiable (by simp)) x 0
    rw [zero_sub, map_neg] at h1
    rw [real_inner_self_eq_norm_sq]
    linarith [low x]

variable {J S : Type*} [Fintype J] [Fintype S]

/-- **Generalized linear models are models.** The data point `s` has the covariates `X s` and the loss `ℓ s` of the linear predictor. The
coefficients have the priors `β j ~ N(m j, v j)`. The loss of every single data point is slow relative to the potential. -/
theorem glm (X : S → J → ℝ) {ℓ : S → ℝ → ℝ} (hℓ : ∀ s, Loss (ℓ s)) (m : J → ℝ) {v : J → ℝ} (v0 : ∀ j, 0 < v j) {c : ℝ} (c1 : 1 ≤ c) :
    Model (fun β : EuclideanSpace ℝ J => c + ∑ s, ℓ s (∑ j, X s j * β j) + ∑ j, (β j - m j) ^ 2 / (2 * v j)) (fun β => β) ∧
      ∀ s, Sm (fun β : EuclideanSpace ℝ J => c + ∑ s, ℓ s (∑ j, X s j * β j) + ∑ j, (β j - m j) ^ 2 / (2 * v j))
        fun β => ℓ s (∑ j, X s j * β j) := by
  obtain ⟨⟨ε, ε0, h⟩, h2⟩ := MdlNetData.model (l := 0) (lay := fun _ : J => 0) (η := fun s β => ∑ j, X s j * β j) (fun _ => le_rfl) hℓ
    (fun s => Function.HasTemperateGrowth.sum fun j _ => (Function.HasTemperateGrowth.const (X s j)).fun_mul (temp_coord j))
    (fun s x => by
      refine (HasDerivAt.fun_sum fun j _ => (coord_line x (blk (fun _ : J => 0) 0 x) j).const_mul (X s j)).congr_deriv ?_
      simp)
    (fun k hk => absurd hk (Nat.not_lt_zero k)) m v0 c1
  have e : fld (blk fun _ : J => 0) 0 ε = fun β => β := by funext β; ext j; simp [fld]
  have h3 := h ε ε0 le_rfl
  rw [e] at h3
  exact ⟨h3, h2⟩

/-- **Poisson regression** with the log link and normal priors. The data point `s` has the count `n s` with the mean `exp (∑ j, X s j β j)`. -/
theorem poisson_regression (X : S → J → ℝ) (n : S → ℕ) (m : J → ℝ) {v : J → ℝ} (v0 : ∀ j, 0 < v j) :
    Model (fun β : EuclideanSpace ℝ J => 1 + ∑ s, (exp (∑ j, X s j * β j) - n s * ∑ j, X s j * β j + log (n s)!) +
      ∑ j, (β j - m j) ^ 2 / (2 * v j)) fun β => β :=
  (glm X (fun s => poisson (n s)) m v0 le_rfl).1

section example_convex

theorem convex_sum {E I : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset I) {f : I → E → ℝ}
    (h : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) : ConvexOn ℝ Set.univ fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem convex_sq (m : ℝ) {v : ℝ} (v0 : 0 < v) : ConvexOn ℝ Set.univ fun t : ℝ => (t - m) ^ 2 / (2 * v) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab => by
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_eq_mul]
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]) (by positivity)⟩

/-- The potential of a generalized linear model is convex if the losses are. -/
theorem glm_convex (X : S → J → ℝ) {ℓ : S → ℝ → ℝ} (hc : ∀ s, ConvexOn ℝ Set.univ (ℓ s)) (m : J → ℝ) {v : J → ℝ} (v0 : ∀ j, 0 < v j)
    (c : ℝ) : ConvexOn ℝ Set.univ fun β : EuclideanSpace ℝ J => c + ∑ s, ℓ s (∑ j, X s j * β j) + ∑ j, (β j - m j) ^ 2 / (2 * v j) := by
  refine ((convexOn_const c convex_univ).add (convex_sum univ fun s _ => ?_)).add (convex_sum univ fun j _ => ?_)
  · have h := (hc s).comp_linearMap (∑ j, X s j • (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ)).toLinearMap
    refine (congrArg (ConvexOn ℝ Set.univ) ?_).mp h
    funext β
    simp [Finset.sum_apply]
  · exact (convex_sq (m j) (v0 j)).comp_linearMap (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ).toLinearMap

/-- Poisson regression satisfies the assumptions of `convex`. -/
theorem convex_poisson (X : S → J → ℝ) (n : S → ℕ) (m : J → ℝ) {v : J → ℝ} (v0 : ∀ j, 0 < v j) :
    Model (fun β : EuclideanSpace ℝ J => 1 + ∑ s, (exp (∑ j, X s j * β j) - n s * ∑ j, X s j * β j + log (n s)!) +
      ∑ j, (β j - m j) ^ 2 / (2 * v j)) fun β => β := by
  have h := poisson_regression X n m v0
  obtain ⟨ρ, C, ρ0, -, low, -⟩ := nprior_desc m v0
  refine convex (C := C) h.smooth (glm_convex X (fun s => poisson_convex (n s)) m v0 1) h.one ρ0 (fun β => (low β).trans ?_) h.slow
  have h1 : 0 ≤ ∑ s, (exp (∑ j, X s j * β j) - n s * ∑ j, X s j * β j + log (n s)!) := sum_nonneg fun s _ => (poisson (n s)).nonneg _
  have h2 : nprior m v β = ∑ j, (β j - m j) ^ 2 / (2 * v j) := rfl
  linarith

end example_convex

end RTS.MdlNetConvex
