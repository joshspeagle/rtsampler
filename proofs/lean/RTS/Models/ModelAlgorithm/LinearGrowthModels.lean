import RTS.Models.ModelAlgorithm.ExponentialGrowthPosteriors

/-!
# Scores of linear growth (paper: `thm:models`)

The targets of `thm:growth` have scores with bounded derivatives that point inward far out. `model` shows that they are models with the
field `F x = x`, after a constant has been added to the potential.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlRunLin

open MdlDefs ChainBounds GrowMain MdlNetBase MdlRunBatch MdlRunMain MdlRunRadius MdlRunGrow CutSharp BatchVar GrowGlm
open GrowRegression (nlp one glm sco_eq pot_eq draws_eq)
open GrowGlmBias (pot_smooth pot_grad tar_force sco_force tar_inw sco_mean)

universe v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s f : E → E} {S₀ M : ℕ → ℝ} {α ζ : ℝ}

/-- A field with bounded derivatives is slow relative to every function relative to which the distance from the origin is slow. -/
theorem force_sm {V : E → ℝ} (hV : ∀ x, 0 ≤ V x) (n : Sl V fun x : E => ‖x‖) (h : Force f M) : Sm V f :=
  Sm.of_iter hV h.smooth fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · refine ((Sl.const hV (‖f 0‖ + M 1)).mul ((Sl.const hV 1).add n)).mono fun x => ?_
      rw [norm_iteratedFDeriv_zero, abs_norm]
      exact (force_grow h x).trans (le_abs_self _)
    · refine (Sl.const hV (M i)).mono fun x => ?_
      rw [abs_norm]
      exact (h.bound i i0 x).trans (le_abs_self _)

/-- **The targets of `thm:growth` are models** with the field `F x = x`, after a constant has been added to the potential. All
derivatives of the score `s` are bounded, and `⟪x, s x⟫ ≤ -α |x|² + ζ`. -/
theorem model (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S₀) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → Model (fun x => U x + c) (fun x => x) ∧ ∀ x, 3 / 8 * α * ‖x‖ ^ 2 ≤ U x + c := by
  obtain ⟨c₁, CU, -, h1⟩ := pot hU gr hs α0 inw
  refine ⟨c₁ + 1, fun c hc => ?_⟩
  have low : ∀ x, 3 / 8 * α * ‖x‖ ^ 2 ≤ U x + c := fun x => by linarith [(h1 x).1]
  have o : ∀ x, 1 ≤ U x + c := fun x => by
    have h2 := (h1 x).1
    have : 0 ≤ 3 / 8 * α * ‖x‖ ^ 2 := by positivity
    linarith
  have hV : ∀ x, 0 ≤ U x + c := fun x => zero_le_one.trans (o x)
  have n : Sl (fun x => U x + c) fun x : E => ‖x‖ :=
    Sl.of_sq hV (c := 3 / 8 * α) (C := 0) (by positivity) fun x => by linarith [low x]
  have sd : Sm (fun x => U x + c) (fderiv ℝ fun x => U x + c) := by
    have e : (fderiv ℝ fun x => U x + c) = fun x => (-(innerSL ℝ) : E →L[ℝ] E →L[ℝ] ℝ) (s x) := by
      funext x; ext u
      rw [fderiv_add_const, gr]; rfl
    rw [e]
    exact Sm.clm hV _ (force_sm hV n hs)
  have sm : Sm (fun x => U x + c) fun x => U x + c := Sm.of_iter hV (hU.add contDiff_const) fun i => by
    rcases i with _ | i
    · refine (Sl.self hV).mono fun x => ?_
      rw [norm_iteratedFDeriv_zero, abs_norm, norm_eq_abs]
    · refine (sd.iter i).mono fun x => ?_
      rw [norm_iteratedFDeriv_fderiv]
  refine ⟨model_of sm o (c := 3 / 8 * α) (C := |ζ|) (by positivity) (fun x => by linarith [low x, abs_nonneg ζ]) ⟨1, fun x y => by simp⟩
    (fun x => (real_inner_self_eq_norm_sq x).ge) (fun K => ⟨1 + |K|, fun x hx => ?_⟩) fun x => ?_, low⟩
  · rw [real_inner_self_eq_norm_sq] at hx
    nlinarith [norm_nonneg x, le_abs_self K, abs_nonneg K, sq_nonneg (‖x‖ - 1)]
  · rw [fderiv_add_const, gr, real_inner_self_eq_norm_sq, real_inner_comm]
    have h2 := inw x
    have h3 := le_abs_self ζ
    have h4 := mul_nonneg α0.le (sq_nonneg ‖x‖)
    linarith

end RTS.MdlRunLin
