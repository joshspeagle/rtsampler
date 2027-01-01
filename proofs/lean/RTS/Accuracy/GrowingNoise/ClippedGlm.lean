import RTS.Accuracy.GrowingNoise.ClippedScores

/-!
# Generalized linear models with clipped scores (paper: `thm:minibatch`)

The posterior has a smooth prior potential `Up` and one term `ψ i ⟪a i, x⟫` for every data point. The score computed from the
data point `i` is `sp - (1 / w i) ψ i' a i`, where `w i` is the probability of a draw. The algorithm clips the data part of it
at the length `ℓ h`. This module has the definitions and the properties of the clipped mean score that do not depend on the
clip.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.GrowGlm

open CutSharp GrowClip GrowData GrowMain StepExpansion ChainBounds MinibatchTheorem MinibatchInstances GrowExpand

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]

/-- A generalized linear model: the terms `ψ i ⟪a i, x⟫` have bounded derivatives from the second on and point inward up to a
linear term, as convex functions do. The prior is smooth with an inward score. Data point `i` is drawn with probability `w i`.
-/
structure Glm (a : ι → E) (ψ : ι → ℝ → ℝ) (w c : ι → ℝ) (M : ι → ℕ → ℝ) (Up : E → ℝ) (sp : E → E) (Sp : ℕ → ℝ) (α ζ : ℝ) :
    Prop where
  w0 : ∀ i, 0 < w i
  w1 : ∑ i, w i = 1
  sψ : ∀ i, ContDiff ℝ ∞ (ψ i)
  dψ : ∀ i, Force (deriv (ψ i)) (M i)
  c0 : ∀ i, 0 ≤ c i
  iψ : ∀ i t, -c i * |t| ≤ t * deriv (ψ i) t
  sU : ContDiff ℝ ∞ Up
  gU : ∀ x v, fderiv ℝ Up x v = -⟪sp x, v⟫
  fp : Force sp Sp
  α0 : 0 < α
  inw : ∀ x, ⟪x, sp x⟫ ≤ -α * ‖x‖ ^ 2 + ζ

/-- The data part of the score from the data point `i`, up to the sign. -/
noncomputable def dat (a : ι → E) (ψ : ι → ℝ → ℝ) (w : ι → ℝ) (i : ι) (y : E) : E := (1 / w i * deriv (ψ i) ⟪a i, y⟫) • a i

/-- The score of the target. -/
noncomputable def tar (a : ι → E) (ψ : ι → ℝ → ℝ) (sp : E → E) (y : E) : E := sp y - ∑ i, deriv (ψ i) ⟪a i, y⟫ • a i

/-- The clipped coefficient of the data point `i`. -/
noncomputable def qq (a : ι → E) (ψ : ι → ℝ → ℝ) (w : ι → ℝ) (ℓ : ℝ) (i : ι) (t : ℝ) : ℝ :=
    cl (w i * (ℓ / ‖a i‖)) (deriv (ψ i) t)

/-- The mean of the clipped scores. -/
noncomputable def sl (a : ι → E) (ψ : ι → ℝ → ℝ) (w : ι → ℝ) (sp : E → E) (ℓ : ℝ) (y : E) : E := sp y - ∑ i, qq a ψ w ℓ i ⟪a i,
    y⟫ • a i

variable {a : ι → E} {ψ : ι → ℝ → ℝ} {w c : ι → ℝ} {M : ι → ℕ → ℝ} {Up : E → ℝ} {sp : E → E} {Sp : ℕ → ℝ} {α ζ ℓ k : ℝ}

namespace Glm

variable (G : Glm a ψ w c M Up sp Sp α ζ)
include G

theorem lev (l0 : 0 ≤ ℓ) (i : ι) : 0 ≤ w i * (ℓ / ‖a i‖) := by have := G.w0 i; positivity

theorem q_inw (l0 : 0 ≤ ℓ) (i : ι) (t : ℝ) : -c i * |t| ≤ t * qq a ψ w ℓ i t := cl_inward (G.lev l0 i) (G.c0 i) (G.iψ i t)

/-- The clip acts on the coefficient. -/
theorem clv_dat (l0 : 0 ≤ ℓ) (i : ι) (y : E) : clv ℓ (dat a ψ w i y) = (1 / w i * qq a ψ w ℓ i ⟪a i, y⟫) • a i := by
  have := G.w0 i
  have e : ℓ / ‖a i‖ = 1 / w i * (w i * (ℓ / ‖a i‖)) := by field_simp
  rw [dat, clv_smul l0, qq, ← cl_scale (by positivity), ← e]

theorem mean_clv (l0 : 0 ≤ ℓ) (y : E) : ∑ i, w i • clv ℓ (dat a ψ w i y) = ∑ i, qq a ψ w ℓ i ⟪a i, y⟫ • a i := by
  refine sum_congr rfl fun i _ => ?_
  have := (G.w0 i).ne'
  rw [G.clv_dat l0, smul_smul]; congr 1; field_simp

theorem ip_abs (i : ι) (y : E) : |⟪a i, y⟫| ≤ ‖a i‖ * ‖y‖ := abs_real_inner_le_norm _ _

/-- The clipped scores point inward with constants that do not depend on the clip. -/
theorem sl_inw (l0 : 0 ≤ ℓ) (y : E) : ⟪y, sl a ψ w sp ℓ y⟫ ≤ -(α / 2) * ‖y‖ ^ 2 + (ζ + (∑ i, c i * ‖a i‖) ^ 2 / (2 * α)) := by
  have h1 := G.inw y
  have α0 := G.α0
  have h2 : ∀ i, -(c i * ‖a i‖ * ‖y‖) ≤ qq a ψ w ℓ i ⟪a i, y⟫ * ⟪a i, y⟫ := fun i => by
    have h := G.q_inw l0 i ⟪a i, y⟫
    have : c i * |⟪a i, y⟫| ≤ c i * (‖a i‖ * ‖y‖) := mul_le_mul_of_nonneg_left (G.ip_abs i y) (G.c0 i)
    linarith
  have h3 := sum_le_sum fun i (_ : i ∈ univ) => h2 i
  rw [sum_neg_distrib, ← sum_mul] at h3
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ i, c i * ‖a i‖ := ⟨_, rfl⟩
  have e : ⟪y, sl a ψ w sp ℓ y⟫ = ⟪y, sp y⟫ - ∑ i, qq a ψ w ℓ i ⟪a i, y⟫ * ⟪a i, y⟫ := by
    rw [sl, inner_sub_right, inner_sum]
    simp only [real_inner_smul_right, real_inner_comm y]
  rw [← hK] at h3 ⊢
  have s : K * ‖y‖ ≤ α / 2 * ‖y‖ ^ 2 + K ^ 2 / (2 * α) := by
    have : α / 2 * ‖y‖ ^ 2 + K ^ 2 / (2 * α) - K * ‖y‖ = (α * ‖y‖ - K) ^ 2 / (2 * α) := by field_simp; ring
    have : 0 ≤ (α * ‖y‖ - K) ^ 2 / (2 * α) := by positivity
    linarith
  rw [e]; linarith

end Glm

end RTS.GrowGlm
