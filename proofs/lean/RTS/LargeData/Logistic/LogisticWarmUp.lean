import RTS.LargeData.Logistic.ConvexLossStatements
import RTS.LargeData.Window.LargeDataWarmUp

/-!
# The step from the warm-up for a convex loss and for logistic regression (paper: `thm:large-data`(iii), `prop:ld-logistic`)

`BigWarm.main` shows that the step `ĥ` of the warm-up works for large data sets. Here the loss is convex, so the second moments are also compared with the covariance of the
posterior. For logistic regression the matrix of the power iteration is the Hessian of the loss at the start `q₀`.

* `Works`: a step `ĥ` works.
* `convex_warm`: the theorem for every convex loss.
* `hess_deriv`: the matrix `N • hess a τ q` is the derivative of the gradient of the logistic loss at `q`.
* `hess_facts`: this matrix is symmetric and positive definite, and its eigenvalues are at most `N (A² + A)`.
* `warm`: logistic regression. `iid_warm`: logistic regression with independent data.
-/

open MeasureTheory Measure Real Finset Set ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLogit

open BigDefs BigPostGen BigPost
open BigWin (Win)
open BatchVar (pr)
open CutSharp (pp)

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The Hessian of the logistic loss** at any point `q` is `N • hess a τ q`: it is the derivative of the gradient. -/
theorem hess_deriv {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → E} {y : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (τ : ℝ) (q : E) :
    HasFDerivAt (fun x => ∑ i, grad a y τ i x) ((Fintype.card ι : ℝ) • hess a τ q) q := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : (fun x => ∑ i, grad a y τ i x) = fun x => ∑ i, (-(sigmoid (-(y i * ⟪a i, x⟫)) * y i)) • a i + τ • x := by
    funext x; rw [grad_glm]; exact BigLogitGlm.sum_grad a (fun i t => -(sigmoid (-(y i * t)) * y i)) τ x
  have h1 : ∀ i, HasFDerivAt (fun x => (-(sigmoid (-(y i * ⟪a i, x⟫)) * y i)) • a i)
      (((sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫)) • innerSL ℝ (a i)).smulRight (a i)) q := fun i =>
    ((d2 (hy i) ⟪a i, q⟫).comp_hasFDerivAt q (innerSL ℝ (a i)).hasFDerivAt).smul_const (a i)
  rw [e]
  refine ((HasFDerivAt.fun_sum fun i _ => h1 i).add ((hasFDerivAt_id q).const_smul τ)).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  rw [_root_.smul_apply, hess_apply, smul_smul, mul_inv_cancel₀ N0, one_smul]
  simp

/-- **The Hessian of the logistic loss is a matrix for the power iteration**: it is symmetric and positive definite, and its eigenvalues are at most `N (A² + A)`. -/
theorem hess_facts {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → E} {y : ι → ℝ} {τ : ℝ} {m : E} {A lam : ℝ} (D : Design a y τ m A lam) (q : E) :
    (∀ x z, ⟪((Fintype.card ι : ℝ) • hess a τ q) x, z⟫ = ⟪x, ((Fintype.card ι : ℝ) • hess a τ q) z⟫) ∧
      (∀ x, x ≠ 0 → 0 < ⟪((Fintype.card ι : ℝ) • hess a τ q) x, x⟫) ∧
      ∀ x, ⟪((Fintype.card ι : ℝ) • hess a τ q) x, x⟫ ≤ Fintype.card ι * (A ^ 2 + A) * ‖x‖ ^ 2 := by
  have N1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have A0 : 0 ≤ A := zero_le_one.trans D.A1
  have e : ∀ x, ((Fintype.card ι : ℝ) • hess a τ q) x = ∑ i, (sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫) * ⟪a i, x⟫) • a i + τ • x := fun x => by
    rw [_root_.smul_apply, hess_apply, smul_smul, mul_inv_cancel₀ N0, one_smul]
  have c0 : ∀ i, 0 < sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫) := fun i => mul_pos (sigmoid_pos _) (by linarith [sigmoid_lt_one ⟪a i, q⟫])
  have e2 : ∀ x, ⟪((Fintype.card ι : ℝ) • hess a τ q) x, x⟫ = ∑ i, sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫) * ⟪a i, x⟫ ^ 2 + τ * ‖x‖ ^ 2 := fun x => by
    rw [e, inner_add_left, sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq]
    congr 1
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring
  refine ⟨fun x z => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [e, e, inner_add_left, inner_add_right, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    congr 1
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x (a i)]; ring
  · rw [e2]
    have x0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 : 0 < ∑ i, ⟪a i, x⟫ ^ 2 := lt_of_lt_of_le (mul_pos (by linarith) (mul_pos D.lam0 (by positivity))) (D.design x)
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : ι => (0 : ℝ)) (g := fun i => ⟪a i, x⟫ ^ 2) (by simpa using h1)
    have h2 : 0 < ∑ i, sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫) * ⟪a i, x⟫ ^ 2 :=
      sum_pos' (fun j _ => mul_nonneg (c0 j).le (sq_nonneg _)) ⟨i, mem_univ _, mul_pos (c0 i) hi⟩
    have h3 := mul_nonneg D.τ0 (sq_nonneg ‖x‖)
    linarith
  · rw [e2]
    have h1 : ∀ i, sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫) * ⟪a i, x⟫ ^ 2 ≤ A ^ 2 * ‖x‖ ^ 2 := fun i => by
      have h2 : ⟪a i, x⟫ ^ 2 ≤ (A * ‖x‖) ^ 2 := by
        have h3 : |⟪a i, x⟫| ≤ A * ‖x‖ := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (D.feat i) (norm_nonneg _))
        exact sq_le_sq' (neg_le_of_abs_le h3) (le_of_abs_le h3)
      have h4 : sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫) ≤ 1 := (le_abs_self _).trans (d2_facts 0 _).1
      calc _ ≤ 1 * ⟪a i, x⟫ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
        _ ≤ _ := by rw [one_mul, ← mul_pow]; exact h2
    have h2 := sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [sum_const, card_univ, nsmul_eq_mul] at h2
    have h3 : τ * ‖x‖ ^ 2 ≤ Fintype.card ι * A * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (D.τA.trans (le_mul_of_one_le_left A0 N1)) (sq_nonneg _)
    calc _ ≤ Fintype.card ι * (A ^ 2 * ‖x‖ ^ 2) + Fintype.card ι * A * ‖x‖ ^ 2 := add_le_add h2 h3
      _ = _ := by ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **The step `s` works** for the loss `L` with the gradients `g` and `N` data. It is at least `β₀ / N`. For every step `h` between `β₀ / N` and `s` the run of the algorithm that
starts at `q₀` with a standard normal velocity is close to a stationary law after `T₀ N` to `T N` steps. The mean of this law is the mode. Its second moments are between 0.841 and
1.146 times `(N H)⁻¹`, and up to `ε` between the same factors times the covariance of the posterior. -/
def Works {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)] (L : E → ℝ) (g : ι → E → E) (m : E) (H : E →L[ℝ] E) (q₀ : E) (ν : Measure ((J → ι) × (J → ι)))
    [IsProbabilityMeasure ν] (γ β₀ ε T₀ T s : ℝ) : Prop :=
  β₀ ≤ Fintype.card ι * s ∧ ∀ h, β₀ ≤ Fintype.card ι * h → h ≤ s →
    Win g m H q₀ ν h γ ((dirac q₀).prod (stdGaussian E)) 0.841 1.146 ε T₀ T ∧ Cov (post L) g m H q₀ ν h γ (0.841 - ε) (1.146 + ε)

variable [Nontrivial E]

/-- **The warm-up for large data sets with a convex loss.** The warm-up draws `R` batches at `q₀` and takes ten steps of power iteration with the matrix `H₀`. Its step works
except with probability `exp (-c R)`. -/
theorem convex_warm (hJ : 2 ≤ Fintype.card J) {κ l ς r γ₀ γ₁ C₀ Λ : ℝ} (γ0 : 0 < γ₀) : ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧
    ∀ T : ℝ, ∃ N₀ : ℕ, ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι →
    ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ {L : E → ℝ}, (∀ x, HasGradientAt L (∑ i, g i x) x) → ConvexOn ℝ univ L →
    ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = pp (pr (unif ι)) b) →
    ∀ γ, γ₀ ≤ γ → γ ≤ γ₁ → ∀ H₀ : E →L[ℝ] E, (∀ x y, ⟪H₀ x, y⟫ = ⟪x, H₀ y⟫) → (∀ x, x ≠ 0 → 0 < ⟪H₀ x, x⟫) →
    (∀ x, ⟪H₀ x, x⟫ ≤ Fintype.card ι * Λ * ‖x‖ ^ 2) → ∀ R : ℕ,
      (WarmUp.draws R ν E).real {ω | ¬Works L g m H q₀ ν γ β₀ ε T₀ T (WarmUp.step (fun i => err g i q₀) H₀ γ ω)} ≤ exp (-(c * R)) := by
  obtain ⟨β₀, c, β0, c0, h1⟩ := BigWarm.main.{u} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (γ₁ := γ₁) (C₀ := C₀) (Λ := Λ) hJ γ0
  refine ⟨β₀, c, β0, c0, fun ε ε0 => ?_⟩
  obtain ⟨T₀, T0, h2⟩ := h1 ε ε0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₁, h3⟩ := h2 T
  obtain ⟨N₂, h4⟩ := cov_of_win.{u} (E := E) (J := J) κ l ς r 2 ε0
  refine ⟨max (max N₁ N₂) 1, fun {ι} _ _ _ hN {g m H} D {L} hL cv q₀ hq ν _ hν γ g1 g2 H₀ s0 p0 b0 R => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨n1, n2⟩, n3⟩ := hN
  have ne : Nonempty ι := Fintype.card_pos_iff.1 n3
  refine (measureReal_mono fun ω hω => ?_).trans (h3 n1 D q₀ hq ν hν γ g1 g2 H₀ s0 p0 b0 R)
  exact fun ⟨w1, w2⟩ => hω ⟨w1, fun h h5 h6 => ⟨w2 h h5 h6, h4 n2 D hL cv (by norm_num) (by norm_num) (by norm_num) (w2 h h5 h6)⟩⟩

/-- **Logistic regression with the step from the warm-up.** The matrix of the power iteration is the Hessian of the loss at the start `q₀`, see `hess_deriv`. For all data sets with at least `N₀`
data that satisfy `Design` with the same constants, the step of the warm-up works except with probability `exp (-c R)`. -/
theorem warm (hJ : 2 ≤ Fintype.card J) {A lam γ₀ γ₁ C₀ : ℝ} (γ0 : 0 < γ₀) : ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧
    ∀ T : ℝ, ∃ N₀ : ℕ, ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι →
    ∀ {a : ι → E} {y : ι → ℝ} {τ : ℝ} {m : E}, Design a y τ m A lam →
    ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = pp (pr (unif ι)) b) →
    ∀ γ, γ₀ ≤ γ → γ ≤ γ₁ → ∀ R : ℕ,
      (WarmUp.draws R ν E).real {ω | ¬Works (nll a y τ) (grad a y τ) m (hess a τ m) q₀ ν γ β₀ ε T₀ T
        (WarmUp.step (fun i => err (grad a y τ) i q₀) ((Fintype.card ι : ℝ) • hess a τ q₀) γ ω)} ≤ exp (-(c * R)) := by
  obtain ⟨β₀, c, β0, c0, h1⟩ := convex_warm.{u} (E := E) hJ (κ := 2 * A ^ 4) (l := low A lam) (ς := low A lam / 4) (r := 1) (γ₁ := γ₁) (C₀ := C₀) (Λ := A ^ 2 + A) γ0
  refine ⟨β₀, c, β0, c0, fun ε ε0 => ?_⟩
  obtain ⟨T₀, T0, h2⟩ := h1 ε ε0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₁, h3⟩ := h2 T
  refine ⟨max N₁ (max ⌈4 * A ^ 4 / low A lam⌉₊ 1), fun {ι} _ _ _ hN {a y τ m} D q₀ hq ν _ hν γ g1 g2 R => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n3⟩ := hN
  have ne : Nonempty ι := Fintype.card_pos_iff.1 n3
  obtain ⟨s0, p0, b0⟩ := hess_facts D q₀
  exact h3 n1 (data D ((Nat.le_ceil _).trans (by exact_mod_cast n2))) (nll_grad a y τ) (nll_convex D.label D.τ0) q₀ hq ν hν γ g1 g2 _ s0 p0 b0 R

/-- **Logistic regression with independent data and the step from the warm-up.** The assumptions on the law of the data are those of `iid_main`. Almost surely for all large `N`
the posterior of the first `N` data has a mode `m`, and from every start `q₀` within `C₀ / √N` of the mode the step of the warm-up works except with probability `exp (-c R)`. -/
theorem iid_warm {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {X : ℕ → Ω → E × ℝ} {ρ : Measure (E × ℝ)} [IsProbabilityMeasure ρ] {A : ℝ}
    (P : BigLogitIid.Pop ρ A) (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X Q) (law : ∀ i, Q.map (X i) = ρ) (hJ : 2 ≤ Fintype.card J) {τ₁ γ₀ γ₁ C₀ : ℝ} (γ0 : 0 < γ₀) :
    ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∀ᵐ ω ∂Q, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ τ, 0 ≤ τ → τ ≤ τ₁ →
      ∃ m, (∀ θ, nll (fts X ω N) (lbs X ω N) τ m ≤ nll (fts X ω N) (lbs X ω N) τ θ) ∧
        ∀ q₀, √N * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → Fin N) × (J → Fin N))) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = pp (pr (unif (Fin N))) b) →
        ∀ γ, γ₀ ≤ γ → γ ≤ γ₁ → ∀ R : ℕ,
          (WarmUp.draws R ν E).real {ω' | ¬Works (nll (fts X ω N) (lbs X ω N) τ) (grad (fts X ω N) (lbs X ω N) τ) m (hess (fts X ω N) τ m) q₀ ν γ β₀ ε T₀ T
            (WarmUp.step (fun i => err (grad (fts X ω N) (lbs X ω N) τ) i q₀) ((N : ℝ) • hess (fts X ω N) τ q₀) γ ω')} ≤ exp (-(c * R)) := by
  obtain ⟨A', lam, -, hd⟩ := BigLogitIid.design P mX ind law τ₁
  obtain ⟨β₀, c, β0, c0, h1⟩ := warm.{0} (E := E) hJ (A := A') (lam := lam) (γ₁ := γ₁) (C₀ := C₀) γ0
  refine ⟨β₀, c, β0, c0, fun ε ε0 => ?_⟩
  obtain ⟨T₀, T0, h2⟩ := h1 ε ε0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₁, h3⟩ := h2 T
  filter_upwards [hd] with ω hω
  obtain ⟨N₂, h4⟩ := hω
  refine ⟨max N₁ N₂, fun N hN τ τ0 hτ => ?_⟩
  obtain ⟨m, D⟩ := h4 N ((le_max_right _ _).trans hN) τ τ0 hτ
  have h5 := h3 (ι := Fin N) (by rw [Fintype.card_fin]; exact (le_max_left _ _).trans hN) D
  simp only [Fintype.card_fin] at h5
  exact ⟨m, D.mode, h5⟩

end RTS.BigLogit
