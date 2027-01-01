import RTS.Models.ModelAlgorithm.ExponentialGrowthPosteriors
import RTS.Models.Posteriors.NeuralNetworks
import RTS.Models.Posteriors.HierarchicalNonCentered
import RTS.Models.Posteriors.HierarchicalCentered

/-!
# Growth of predictors and losses (paper: `thm:models`)

* `coord`, `pred_growth`: a parameter and the predictor of a hierarchical model belong to the class `MdlRunGrow.Ge`.
* `Poly`: losses that grow at most polynomially. `likelihoods` shows that the normal, the logistic, the softmax and the Student
  likelihood are of this kind.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff Nat

namespace RTS.MdlRunEx

open MdlDefs MdlNetBase MdlNetAct MdlNetLoss MdlNetPrior MdlHierField CutSharp BatchVar MdlRunMain MdlRunRadius MdlRunGrow

universe v

/-- A parameter as a function of the vector of all parameters. -/
theorem coord {D : Type*} [Fintype D] (j : D) : Ge fun x : EuclideanSpace ℝ D => x j := Ge.of_temp (temp_coord j)

/-- The exponential of a multiple of a parameter. -/
theorem exp_coord {D : Type*} [Fintype D] (k : ℝ) (j : D) : Ge fun x : EuclideanSpace ℝ D => exp (k * x j) :=
  Ge.exp (k • (EuclideanSpace.proj j : EuclideanSpace ℝ D →L[ℝ] ℝ))

/-- The predictor of a hierarchical model. -/
theorem pred_growth {A R G S : Type*} [Fintype A] [Fintype R] [Fintype G] (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) (s : S) :
    Ge (MdlHier.pred X Z grp s) := by
  have h1 : Ge fun x : Par A R G => ∑ a, X s a * mu x a :=
    Ge.sum univ fun a _ => (Ge.const (X s a)).mul (coord (D := A ⊕ R ⊕ G) (Sum.inl a))
  have h2 : Ge fun x : Par A R G => ∑ r, Z s r * (exp (ta x (grp r)) * ze x r) := Ge.sum univ fun r _ => by
    have e := exp_coord (D := A ⊕ R ⊕ G) 1 (Sum.inr (Sum.inr (grp r)))
    simp only [one_mul] at e
    exact (Ge.const (Z s r)).mul (e.mul (coord (D := A ⊕ R ⊕ G) (Sum.inr (Sum.inl r))))
  exact h1.add h2

section losses

variable {H : Type*} [NormedAddCommGroup H]

/-- The function grows at most polynomially. -/
def Poly (ℓ : H → ℝ) : Prop := ∃ (C : ℝ) (k : ℕ), ∀ t, ℓ t ≤ C * (1 + ‖t‖) ^ k

/-- If a loss grows at most polynomially, then all its derivatives do. -/
theorem Poly.temp [NormedSpace ℝ H] {ℓ : H → ℝ} (q : Poly ℓ) (h : Loss ℓ) : ℓ.HasTemperateGrowth := by
  obtain ⟨C, k, hC⟩ := q
  refine ⟨h.smooth, fun i => ?_⟩
  obtain ⟨A, m, A0, hA⟩ := h.growth.nonneg h.nonneg i
  refine ⟨(k + 1) * m, A * (1 + |C|) ^ m, fun t => (hA t).trans ?_⟩
  have b : 1 ≤ 1 + ‖t‖ := by linarith [norm_nonneg t]
  have l0 := h.nonneg t
  rw [mul_assoc, pow_mul, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) A0
  have c1 : 1 + ‖t‖ ≤ (1 + ‖t‖) ^ (k + 1) := le_self_pow₀ b (by omega)
  have c2 : ℓ t ≤ |C| * (1 + ‖t‖) ^ (k + 1) :=
    (hC t).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ b (Nat.le_succ k)) (by positivity) (abs_nonneg C))
  linarith

/-- The distance from `y` is at most a multiple of `1 + |t|`. -/
theorem sub_sq_le (t y : ℝ) : (t - y) ^ 2 ≤ (1 + |y|) ^ 2 * (1 + ‖t‖) ^ 2 := by
  rw [← mul_pow, ← sq_abs (t - y), norm_eq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
  nlinarith [abs_nonneg t, abs_nonneg y, mul_nonneg (abs_nonneg y) (abs_nonneg t)]

/-- **Likelihoods that grow at most polynomially**: the normal, the logistic, the softmax and the Student likelihood. They are losses
by `MdlNetLoss.normal`, `MdlNetLoss.logistic`, `MdlNetMore.softmax` and `MdlNetMore.student`. -/
theorem likelihoods {ι : Type*} [Fintype ι] : (∀ y s : ℝ, Poly fun t : ℝ => (t - y) ^ 2 / (2 * s ^ 2)) ∧
    (∀ y : ℝ, Poly fun t : ℝ => log (1 + exp (-(y * t)))) ∧ (∀ y : ι, Poly fun f : ι → ℝ => log (∑ j, exp (f j)) - f y) ∧
    ∀ y a b : ℝ, 0 ≤ a → 0 ≤ b → Poly fun t : ℝ => a * log (1 + b * (t - y) ^ 2) := by
  refine ⟨fun y s => ⟨(1 + |y|) ^ 2 / (2 * s ^ 2), 2, fun t => ?_⟩, fun y => ⟨1 + |y|, 1, fun t => ?_⟩, fun y => ?_,
    fun y a b a0 b0 => ⟨a * (b * (1 + |y|) ^ 2), 2, fun t => ?_⟩⟩
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (sub_sq_le t y) (by positivity)
  · have e : 1 + exp (-(y * t)) ≤ exp (1 + |y * t|) := by
      have h1 : exp (-(y * t)) ≤ exp |y * t| := exp_le_exp.mpr ((le_abs_self _).trans (abs_neg _).le)
      have h2 : 1 ≤ exp |y * t| := one_le_exp (abs_nonneg _)
      have h3 := add_one_le_exp (1 : ℝ)
      rw [exp_add]
      nlinarith
    refine ((log_le_iff_le_exp (by positivity)).mpr e).trans ?_
    rw [abs_mul, norm_eq_abs, pow_one]
    nlinarith [abs_nonneg t, abs_nonneg y]
  · obtain ⟨k, C, h⟩ := ((MdlNetMore.temp_lse ⟨y, mem_univ y⟩).fun_sub (MdlNetMore.temp_proj y)).2 0
    refine ⟨C, k, fun f => (le_abs_self _).trans ?_⟩
    have := h f
    rwa [norm_iteratedFDeriv_zero, norm_eq_abs] at this
  · have q : 0 ≤ b * (t - y) ^ 2 := by positivity
    have h1 : log (1 + b * (t - y) ^ 2) ≤ b * (t - y) ^ 2 := by
      linarith [log_le_sub_one_of_pos (by linarith : 0 < 1 + b * (t - y) ^ 2)]
    calc _ ≤ a * (b * ((1 + |y|) ^ 2 * (1 + ‖t‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (sub_sq_le t y) b0)) a0
      _ = _ := by ring

end losses

end RTS.MdlRunEx
