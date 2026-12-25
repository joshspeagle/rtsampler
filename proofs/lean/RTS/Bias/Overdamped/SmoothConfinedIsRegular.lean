import RTS.Bias.Overdamped.SmoothConfinedExamples
import RTS.Bias.Overdamped.OverdampedStepExponent

/-!
# Review of `prop:langevin-poisson` and `thm:clean-general`(iv): the printed hypotheses and the printed classes

* `smo_iff`: a smooth confined target `Smo` is a regular target whose potential is smooth and has bounded derivatives of every order from two on.
* `quad_diss`: the constants `λ/2` and `G²/(2λ)` of the text after `def:tame`.
* `logistic_prior`, `logistic_regular`, `logistic_prior_solved`: logistic regression with a Gaussian prior of any mean, with offsets and with labels.
* `part_one`, `logistic_clean`, `mixture_clean`: `thm:clean-general`(i) with the error `O(S²)` for every `f` of `thm:clean-general`(iv), and two instances of all its
  hypotheses.
* `eta_le`: the bound `|η_j| ≤ C h^{1/2} |w|` in the proof of `prop:langevin-poisson`.
* `euler_sq`: the squared bound before `eq:lp-drift`.
-/

open MeasureTheory Measure Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff

namespace RTS.RevIClass

open Sampler BiasKernel BiasTame BiasGauss GapClass OverTarget OverClean OverExamples GapGrow GapExp GapFirst GapSecond GapBias GapClean ShadowWord
open ShadowThm (scr Hess)
open OverDrift (V V_sq)
open OverChain (eta)

section plain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first bound of a regular target for a quadratic form plus a function whose gradient `v` is bounded by `G`. -/
theorem quad_diss {A : E →L[ℝ] E} {lm G : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {v : E → E} (hv : ∀ x, ‖v x‖ ≤ G) (x : E) :
    lm / 2 * ‖x‖ ^ 2 - G ^ 2 / (2 * lm) ≤ ⟪x, A x + v x⟫ := by
  rw [inner_add_right]
  have a := hA x
  have b := (abs_le.mp (abs_real_inner_le_norm x (v x))).1
  have c : ‖x‖ * ‖v x‖ ≤ ‖x‖ * G := mul_le_mul_of_nonneg_left (hv x) (norm_nonneg x)
  have d : ‖x‖ * G ≤ lm / 2 * ‖x‖ ^ 2 + G ^ 2 / (2 * lm) := by
    have e : lm / 2 * ‖x‖ ^ 2 + G ^ 2 / (2 * lm) - ‖x‖ * G = (lm * ‖x‖ - G) ^ 2 / (2 * lm) := by field_simp; ring
    have : 0 ≤ (lm * ‖x‖ - G) ^ 2 / (2 * lm) := by positivity
    linarith
  linarith

/-- The shift of the noise is of the size `h^{1/2} |w|`. -/
theorem eta_le {s : E → E} {M h : ℝ} (M0 : 0 ≤ M) (hs : ∀ x y, ‖s y - s x‖ ≤ M * ‖y - x‖) (h0 : 0 < h) {a : ℕ → ℝ} {j : ℕ} (ha : |a j| ≤ 1)
    (hd : |a (j + 1) - a j| ≤ h) (x w : E) : ‖eta s h a j x w‖ ≤ (√2)⁻¹ * (1 + M) * √h * ‖w‖ := by
  have w0 := norm_nonneg w
  have sq : (√(2 * h))⁻¹ * h = (√2)⁻¹ * √h := by
    rw [sqrt_mul (by positivity), mul_inv, mul_assoc]
    congr 1
    rw [inv_mul_eq_div, div_eq_iff (sqrt_pos.mpr h0).ne', mul_self_sqrt h0.le]
  have b1 : ‖(a (j + 1) - a j) • w‖ ≤ h * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]; gcongr
  have b2 : ‖s (x + a j • w) - s x‖ ≤ M * ‖w‖ := by
    refine (hs _ _).trans (mul_le_mul_of_nonneg_left ?_ M0)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left w0 ha
  have b3 : ‖h • (s (x + a j • w) - s x)‖ ≤ h * (M * ‖w‖) := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]; gcongr
  unfold OverChain.eta
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc _ ≤ (√(2 * h))⁻¹ * (h * ‖w‖ + h * (M * ‖w‖)) := by gcongr; exact (norm_sub_le _ _).trans (add_le_add b1 b3)
    _ = ((√(2 * h))⁻¹ * h) * ((1 + M) * ‖w‖) := by ring
    _ = _ := by rw [sq]; ring

/-- The squared bound for the deterministic part of a step. -/
theorem euler_sq {s : E → E} {c M m b h : ℝ} (hg : ∀ x, ‖s x‖ ≤ c + M * ‖x‖) (hd : ∀ x, ⟪x, s x⟫ ≤ b - m * ‖x‖ ^ 2)
    (h0 : 0 < h) (h1 : h ≤ 1) (h2 : h * (2 * M ^ 2) ≤ m) (x : E) :
    V (x + h • s x) ^ 2 ≤ (1 - m * h) * V x ^ 2 + (m + 2 * b + 2 * c ^ 2) * h := by
  have a1 : ‖s x‖ ^ 2 ≤ 2 * c ^ 2 + 2 * M ^ 2 * ‖x‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hg x) 2
    nlinarith [sq_nonneg (c - M * ‖x‖)]
  have a2 : h ^ 2 * ‖s x‖ ^ 2 ≤ h * (2 * c ^ 2) + h * m * ‖x‖ ^ 2 := by
    calc h ^ 2 * ‖s x‖ ^ 2 ≤ h ^ 2 * (2 * c ^ 2 + 2 * M ^ 2 * ‖x‖ ^ 2) := by gcongr
      _ = h * (h * (2 * c ^ 2)) + h * (h * (2 * M ^ 2)) * ‖x‖ ^ 2 := by ring
      _ ≤ h * (1 * (2 * c ^ 2)) + h * m * ‖x‖ ^ 2 := by gcongr
      _ = _ := by ring
  rw [V_sq, V_sq, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos h0, mul_pow]
  have := mul_le_mul_of_nonneg_left (hd x) h0.le
  nlinarith

end plain

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The printed hypotheses.** `Smo L m b` holds if and only if `e^{-L}` is a regular target with the constants `m`, `b`, `L` is smooth, and every derivative of `L`
of order at least two is bounded. -/
theorem smo_iff {L : E → ℝ} {m b : ℝ} : Smo L m b ↔
    (∃ M Γ γ : ℝ, Tame L m b M Γ γ) ∧ ContDiff ℝ ∞ L ∧ ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k L x‖ ≤ C := by
  constructor
  · intro h
    obtain ⟨M, Γ, t⟩ := h.tame
    exact ⟨⟨M, Γ, 0, t⟩, h.smooth, h.bound⟩
  · rintro ⟨⟨M, Γ, γ, t⟩, c, H⟩
    exact ⟨c, t.m0, t.b0, t.diss, H, t.mass⟩

/-- **Logistic regression with a Gaussian prior of mean `x₀` and precision matrix `A`**, predictors `a i`, offsets `c i` and labels `y i`. The log-likelihood of one
observation is `y t - log (1 + e^t)` at `t = a·x + c`. -/
theorem logistic_prior {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (x₀ : E)
    {ι : Type*} [Fintype ι] (a : ι → E) (c y : ι → ℝ) :
    ∃ C m b : ℝ, Smo (fun x => ⟪x - x₀, A (x - x₀)⟫ / 2 + ∑ i, (log (1 + exp (⟪a i, x⟫ + c i)) - y i * (⟪a i, x⟫ + c i)) + C) m b := by
  have p1 : PB fun x : E => ⟪-(A x₀), x⟫ + ⟪x₀, A x₀⟫ / 2 := PB.affine _ _
  have p2 : ∀ i, PB fun x : E => log (1 + exp (⟪a i, x⟫ + c i)) + (⟪(-(y i)) • a i, x⟫ + -(y i * c i)) := fun i =>
    (PB.affine (a i) (c i)).softplus.add (PB.affine _ _)
  obtain ⟨C, m, b, h⟩ := quad_pb sA l0 hA (p1.add (PB.sum Finset.univ p2))
  refine ⟨C, m, b, ?_⟩
  convert h using 1
  funext x
  have e1 : ⟪x - x₀, A (x - x₀)⟫ = ⟪x, A x⟫ - 2 * ⟪A x₀, x⟫ + ⟪x₀, A x₀⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← sA x₀ x, real_inner_comm (A x₀) x]; ring
  have e2 : ∀ i, log (1 + exp (⟪a i, x⟫ + c i)) - y i * (⟪a i, x⟫ + c i) =
      log (1 + exp (⟪a i, x⟫ + c i)) + (⟪(-(y i)) • a i, x⟫ + -(y i * c i)) := fun i => by
    rw [real_inner_smul_left]; ring
  rw [e1, inner_neg_left, Finset.sum_congr rfl fun i _ => e2 i]
  ring

/-- This density is a regular target, with `γ = 0`. -/
theorem logistic_regular {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (x₀ : E)
    {ι : Type*} [Fintype ι] (a : ι → E) (c y : ι → ℝ) :
    ∃ C m b M Γ : ℝ, Tame (fun x => ⟪x - x₀, A (x - x₀)⟫ / 2 + ∑ i, (log (1 + exp (⟪a i, x⟫ + c i)) - y i * (⟪a i, x⟫ + c i)) + C) m b M Γ 0 := by
  obtain ⟨C, m, b, h⟩ := logistic_prior sA l0 hA x₀ a c y
  obtain ⟨M, Γ, t⟩ := h.tame
  exact ⟨C, m, b, M, Γ, t⟩

/-- Both equations of `thm:clean-general` have solutions for it. -/
theorem logistic_prior_solved (hD : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm)
    (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (x₀ : E) {ι : Type*} [Fintype ι] (a : ι → E) (c y : ι → ℝ) :
    ∃ C : ℝ, Solved fun x => ⟪x - x₀, A (x - x₀)⟫ / 2 + ∑ i, (log (1 + exp (⟪a i, x⟫ + c i)) - y i * (⟪a i, x⟫ + c i)) + C := by
  obtain ⟨C, m, b, h⟩ := logistic_prior sA l0 hA x₀ a c y
  exact ⟨C, solved h hD⟩

/-- **`thm:clean-general`(i) for every `f` of `thm:clean-general`(iv)**, with the error `O(S²)`. -/
theorem part_one {L : E → ℝ} {m b : ℝ} {l : List Sub} (h : Smo L m b) (hD : 2 ≤ Module.finrank ℝ E) (hl : Scheme L l) : ∃ S₀ : ℝ, 0 < S₀ ∧ S₀ ≤ 1 ∧
    ∀ f : E → ℝ, (∀ n, Gx n f) → ∃ ψ : E → ℝ, (∀ n, Gx n ψ) ∧ (∀ x, gen L ψ x = f x - ∫ y, f y ∂pos L) ∧
      ∃ (β : ℝ → ℝ) (C : ℝ), ∀ S, 0 < S → S ≤ S₀ → HasBias L l S f (β S) ∧ |β S - d0 L l ψ| ≤ C * S ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨S₀, a, a₀, S00, S01, H, -, -, -, -, k, K⟩ := clean_smooth h hD hl
  refine ⟨S₀, S00, S01, fun f hf => ?_⟩
  obtain ⟨ψ, gψ, e, q, -⟩ := K f hf
  obtain ⟨C, hC⟩ := k f (eg_of (hf 0))
  exact ⟨ψ, gψ, e, fun S => ∫ x, a S x * f x ∂pos L, C, fun S S0 S1 => ⟨(H S S0 S1).2.2 f (eg_of (hf 0)), by rw [← q]; exact hC S S0 S1⟩⟩

/-- **An instance of all hypotheses**: DKD on logistic regression with any Gaussian prior. -/
theorem logistic_clean (hD : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    (x₀ : E) {ι : Type*} [Fintype ι] (a : ι → E) (c y : ι → ℝ) :
    ∃ L : E → ℝ, (∃ C : ℝ, L = fun x => ⟪x - x₀, A (x - x₀)⟫ / 2 + ∑ i, (log (1 + exp (⟪a i, x⟫ + c i)) - y i * (⟪a i, x⟫ + c i)) + C) ∧
      ∃ S₀ : ℝ, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ f : E → ℝ, (∀ n, Gx n f) → ∃ ψ : E → ℝ, (∀ n, Gx n ψ) ∧ (∀ x, gen L ψ x = f x - ∫ y, f y ∂pos L) ∧
        ∃ (β : ℝ → ℝ) (C : ℝ), ∀ S, 0 < S → S ≤ S₀ → HasBias L (DKD 1) S f (β S) ∧ |β S - d0 L (DKD 1) ψ| ≤ C * S ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, m, b, h⟩ := logistic_prior sA l0 hA x₀ a c y
  obtain ⟨M, Γ, t⟩ := h.tame
  exact ⟨_, ⟨C, rfl⟩, part_one h hD (scheme_DKD t hD)⟩

/-- **A second instance**: KDK on a finite mixture of Gaussians with a common covariance matrix. -/
theorem mixture_clean (hD : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (μ : ι → E) :
    ∃ L : E → ℝ, (∃ C : ℝ, L = fun x => -log (∑ i, w i * exp (-(⟪x - μ i, A (x - μ i)⟫ / 2))) + C) ∧
      ∃ S₀ : ℝ, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ f : E → ℝ, (∀ n, Gx n f) → ∃ ψ : E → ℝ, (∀ n, Gx n ψ) ∧ (∀ x, gen L ψ x = f x - ∫ y, f y ∂pos L) ∧
        ∃ (β : ℝ → ℝ) (C : ℝ), ∀ S, 0 < S → S ≤ S₀ → HasBias L (KDK 1) S f (β S) ∧ |β S - d0 L (KDK 1) ψ| ≤ C * S ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, m, b, h⟩ := mixture sA l0 hA hw μ
  obtain ⟨M, Γ, t⟩ := h.tame
  exact ⟨_, ⟨C, rfl⟩, part_one h hD (scheme_KDK t hD)⟩

end RTS.RevIClass
