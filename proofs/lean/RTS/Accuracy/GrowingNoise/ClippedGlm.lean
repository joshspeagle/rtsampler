import RTS.Accuracy.GrowingNoise.ClippedScores

/-!
# Generalized linear models with clipped scores (paper: `thm:minibatch`)

The posterior has a smooth prior potential `Up` and one term `ψ i ⟪a i, x⟫` for every data point. The score computed from the
data point `i` is `sp - (1 / w i) ψ i' a i`, where `w i` is the probability of a draw. The algorithm clips the data part of it
at the length `ℓ h`. This module has the definitions and the properties of the clipped mean score that do not depend on the
clip. The bias theorem is `GrowGlmBias.glm_clip`.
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

/-- The potential of the mean of the clipped scores. -/
noncomputable def ul (a : ι → E) (ψ : ι → ℝ → ℝ) (w : ι → ℝ) (Up : E → ℝ) (k ℓ : ℝ) (y : E) : ℝ :=
  Up y + k + ∑ i, prim (qq a ψ w ℓ i) ⟪a i, y⟫

variable {a : ι → E} {ψ : ι → ℝ → ℝ} {w c : ι → ℝ} {M : ι → ℕ → ℝ} {Up : E → ℝ} {sp : E → E} {Sp : ℕ → ℝ} {α ζ ℓ k : ℝ}

namespace Glm

variable (G : Glm a ψ w c M Up sp Sp α ζ)
include G

theorem M0 (i : ι) : 0 ≤ M i 1 := (norm_nonneg _).trans ((G.dψ i).bound 1 le_rfl 0)
theorem S0 : 0 ≤ Sp 1 := (norm_nonneg _).trans (G.fp.bound 1 le_rfl 0)
theorem lev (l0 : 0 ≤ ℓ) (i : ι) : 0 ≤ w i * (ℓ / ‖a i‖) := by have := G.w0 i; positivity

theorem p_lip (i : ι) (t t' : ℝ) : |deriv (ψ i) t - deriv (ψ i) t'| ≤ M i 1 * |t - t'| :=
  lip_of (G.dψ i).smooth ((G.dψ i).bound 1 le_rfl) t t'

theorem q_lip (i : ι) (t t' : ℝ) : |qq a ψ w ℓ i t - qq a ψ w ℓ i t'| ≤ M i 1 * |t - t'| :=
    (cl_lip _ _ _).trans (G.p_lip i t t')

theorem q_cont (i : ι) : Continuous (qq a ψ w ℓ i) := (cl_cont _).comp (G.dψ i).smooth.continuous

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

/-- The Lipschitz constant of the clipped mean score. -/
theorem sum_lip (y y' : E) : ‖∑ i, qq a ψ w ℓ i ⟪a i, y⟫ • a i - ∑ i, qq a ψ w ℓ i ⟪a i, y'⟫ • a i‖ ≤
    (∑ i, M i 1 * ‖a i‖ ^ 2) * ‖y - y'‖ := by
  rw [← sum_sub_distrib, sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have h := (G.q_lip (ℓ := ℓ) i ⟪a i, y⟫ ⟪a i, y'⟫)
  rw [← inner_sub_right] at h
  have m := G.M0 i
  calc _ ≤ M i 1 * (‖a i‖ * ‖y - y'‖) * ‖a i‖ := by
        gcongr; exact h.trans (mul_le_mul_of_nonneg_left (G.ip_abs i _) m)
    _ = _ := by ring

theorem sl_lip [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (y y' : E) :
    ‖sl a ψ w sp ℓ y - sl a ψ w sp ℓ y'‖ ≤ (Sp 1 + ∑ i, M i 1 * ‖a i‖ ^ 2) * ‖y - y'‖ := by
  have h1 := lip_of G.fp.smooth (G.fp.bound 1 le_rfl) y y'
  have h2 := G.sum_lip (ℓ := ℓ) y y'
  have e : sl a ψ w sp ℓ y - sl a ψ w sp ℓ y' = (sp y - sp y') -
      (∑ i, qq a ψ w ℓ i ⟪a i, y⟫ • a i - ∑ i, qq a ψ w ℓ i ⟪a i, y'⟫ • a i) := by
    unfold sl; abel
  rw [e, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

theorem ul_step [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (y d : E) :
    ul a ψ w Up k ℓ (y + d) ≤ ul a ψ w Up k ℓ y - ⟪sl a ψ w sp ℓ y, d⟫ + (Sp 1 + ∑ i, M i 1 * ‖a i‖ ^ 2) * ‖d‖ ^ 2 := by
  have h1 := descent G.sU G.gU G.S0 (lip_of G.fp.smooth (G.fp.bound 1 le_rfl)) y d
  have h2 : ∀ i, prim (qq a ψ w ℓ i) ⟪a i, y + d⟫ ≤ prim (qq a ψ w ℓ i) ⟪a i, y⟫ + qq a ψ w ℓ i ⟪a i, y⟫ * ⟪a i, d⟫ + M i 1 *
      ‖a i‖ ^ 2 * ‖d‖ ^ 2 :=
    fun i => by
      have h := (abs_le.mp (prim_step (G.q_cont (ℓ := ℓ) i) (G.q_lip i) ⟪a i, y⟫ ⟪a i, d⟫)).2
      have b : ⟪a i, d⟫ ^ 2 ≤ (‖a i‖ * ‖d‖) ^ 2 := by rw [← sq_abs]; gcongr; exact G.ip_abs i d
      have := mul_le_mul_of_nonneg_left b (G.M0 i)
      rw [inner_add_right]
      calc _ ≤ prim (qq a ψ w ℓ i) ⟪a i, y⟫ + qq a ψ w ℓ i ⟪a i, y⟫ * ⟪a i, d⟫ + M i 1 * (‖a i‖ * ‖d‖) ^ 2 := by linarith
        _ = _ := by ring
  have h3 := sum_le_sum fun i (_ : i ∈ univ) => h2 i
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul] at h3
  have e : ⟪sl a ψ w sp ℓ y, d⟫ = ⟪d, sp y⟫ - ∑ i, qq a ψ w ℓ i ⟪a i, y⟫ * ⟪a i, d⟫ := by
    rw [sl, inner_sub_left, sum_inner, real_inner_comm]
    simp only [real_inner_smul_left]
  unfold ul
  rw [e, add_mul]
  linarith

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

theorem ul_lo (l0 : 0 ≤ ℓ) {k₀ : ℝ} (hk : ∀ y, 3 / 8 * α * ‖y‖ ^ 2 ≤ Up y + k₀) (y : E) :
    α / 4 * ‖y‖ ^ 2 ≤ ul a ψ w Up (k₀ + 2 * (∑ i, c i * ‖a i‖) ^ 2 / α) ℓ y := by
  have α0 := G.α0
  have h2 : ∀ i, -(c i * ‖a i‖ * ‖y‖) ≤ prim (qq a ψ w ℓ i) ⟪a i, y⟫ := fun i => by
    have h := prim_lower (G.q_cont (ℓ := ℓ) i) (G.q_inw l0 i) ⟪a i, y⟫
    have : c i * |⟪a i, y⟫| ≤ c i * (‖a i‖ * ‖y‖) := mul_le_mul_of_nonneg_left (G.ip_abs i y) (G.c0 i)
    linarith
  have h3 := sum_le_sum fun i (_ : i ∈ univ) => h2 i
  rw [sum_neg_distrib, ← sum_mul] at h3
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ i, c i * ‖a i‖ := ⟨_, rfl⟩
  unfold ul
  rw [← hK] at h3 ⊢
  have s : K * ‖y‖ ≤ α / 8 * ‖y‖ ^ 2 + 2 * K ^ 2 / α := by
    have : α / 8 * ‖y‖ ^ 2 + 2 * K ^ 2 / α - K * ‖y‖ = (α * ‖y‖ - 4 * K) ^ 2 / (8 * α) := by field_simp; ring
    have : 0 ≤ (α * ‖y‖ - 4 * K) ^ 2 / (8 * α) := by positivity
    linarith
  linarith [hk y]

theorem sl_zero (l0 : 0 ≤ ℓ) : ‖sl a ψ w sp ℓ 0‖ ≤ ‖sp 0‖ + ∑ i, |deriv (ψ i) 0| * ‖a i‖ := by
  refine (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le_of_le _ fun i _ => ?_))
  rw [norm_smul, inner_zero_right]
  gcongr
  exact cl_abs (G.lev l0 i) _

theorem ul_up [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (l0 : 0 ≤ ℓ) (y : E) : ul a ψ w Up k ℓ y ≤
    (|Up 0 + k| + (‖sp 0‖ + ∑ i, |deriv (ψ i) 0| * ‖a i‖) + (Sp 1 + ∑ i, M i 1 * ‖a i‖ ^ 2)) * (1 + ‖y‖ ^ 2) := by
  have h := G.ul_step (k := k) (ℓ := ℓ) 0 y
  have z := G.sl_zero l0
  have S0 := G.S0
  obtain ⟨K, hK⟩ : ∃ K, K = ‖sp 0‖ + ∑ i, |deriv (ψ i) 0| * ‖a i‖ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Sp 1 + ∑ i, M i 1 * ‖a i‖ ^ 2 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have L0 : 0 ≤ L := by rw [hL]; exact add_nonneg S0 (sum_nonneg fun i _ => mul_nonneg (G.M0 i) (sq_nonneg _))
  rw [← hK] at z ⊢
  rw [← hL] at h ⊢
  have u0 : ul a ψ w Up k ℓ 0 = Up 0 + k := by unfold ul; simp [prim_zero]
  rw [zero_add, u0] at h
  have b : -⟪sl a ψ w sp ℓ 0, y⟫ ≤ K * ‖y‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right z (norm_nonneg _)))
  have n : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
  have d : K * ‖y‖ ≤ K * (1 + ‖y‖ ^ 2) := by gcongr
  have e := le_abs_self (Up 0 + k)
  have f : |Up 0 + k| * 1 ≤ |Up 0 + k| * (1 + ‖y‖ ^ 2) := by gcongr; nlinarith [sq_nonneg ‖y‖]
  nlinarith

end Glm

end RTS.GrowGlm
