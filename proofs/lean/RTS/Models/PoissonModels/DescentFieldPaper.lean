import RTS.Models.PoissonModels.ModelDefs

/-!
# The definition of a descent field (paper: `eq:descent-field`)

The paper says that a smooth potential `L ≥ 1` has a descent field if `L` and `|x|` are slow relative to `L`, and if there are a Lipschitz field `F` and one
number `α > 0` with `α |F|² ≤ L` and `min (F ⬝ ∇L) (x ⬝ F) - α |F|² → ∞`. `MdlDefs.Model` has separate constants for these conditions. `model_iff` shows that
the two definitions are equivalent.
-/

open Real Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlNetPaper

open MdlDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The definition of the paper** is equivalent to `MdlDefs.Model`. -/
theorem model_iff {L : E → ℝ} {F : E → E} : Model L F ↔ ContDiff ℝ ∞ L ∧ (∀ x, 1 ≤ L x) ∧
    (∀ (i : ℕ) (θ : ℝ), 0 < θ → ∃ A : ℝ, ∀ x, ‖iteratedFDeriv ℝ i L x‖ ≤ A * exp (θ * L x)) ∧
    (∀ θ : ℝ, 0 < θ → ∃ A : ℝ, ∀ x, ‖x‖ ≤ A * exp (θ * L x)) ∧ (∃ ℓ : ℝ, ∀ x y, ‖F x - F y‖ ≤ ℓ * ‖x - y‖) ∧
    ∃ α : ℝ, 0 < α ∧ (∀ x, α * ‖F x‖ ^ 2 ≤ L x) ∧
      Tendsto (fun x => min (fderiv ℝ L x (F x)) ⟪x, F x⟫ - α * ‖F x‖ ^ 2) (cocompact E) atTop := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := h.size
    obtain ⟨α, α0, hα⟩ := h.inw
    obtain ⟨β, β0, hβ⟩ := h.out
    have c0 : 0 < 1 / (1 + |C|) := by positivity
    refine ⟨h.smooth, h.one, h.slow, h.pos, h.lip, min (min α β) (1 / (1 + |C|)), lt_min (lt_min α0 β0) c0, fun x => ?_, ?_⟩
    · have L0 : 0 ≤ L x := zero_le_one.trans (h.one x)
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      exact (hC x).trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) L0)
    · refine tendsto_atTop.2 fun b => ?_
      filter_upwards [tendsto_atTop.1 hα b, tendsto_atTop.1 hβ b] with x h1 h2
      have m1 : min (min α β) (1 / (1 + |C|)) * ‖F x‖ ^ 2 ≤ α * ‖F x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (sq_nonneg _)
      have m2 : min (min α β) (1 / (1 + |C|)) * ‖F x‖ ^ 2 ≤ β * ‖F x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (sq_nonneg _)
      rw [le_sub_iff_add_le]
      exact le_min (by linarith) (by linarith)
  · rintro ⟨h1, h2, h3, h4, h5, α, α0, h6, h7⟩
    refine ⟨h1, h2, h3, h4, h5, ⟨1 / α, fun x => ?_⟩, ⟨α, α0, tendsto_atTop_mono (fun x => ?_) h7⟩,
      ⟨α, α0, tendsto_atTop_mono (fun x => ?_) h7⟩⟩
    · rw [one_div, inv_mul_eq_div, le_div_iff₀ α0, mul_comm]; exact h6 x
    · exact sub_le_sub_right (min_le_left _ _) _
    · exact sub_le_sub_right (min_le_right _ _) _

end RTS.MdlNetPaper
