import Mathlib
/-!
# Maps of the plane close to the identity (part of `res:finiteD`(i))

A map that differs from the identity by a contraction with constant `1/2` covers a ball of half the radius, and the part of a set
`S` in that ball has at most four times the area of its preimage (`area`). Only the inequality for differences is used, no
derivative.
-/
open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace RTS.FinDArea

variable {r : ℝ} {φ : ℝ × ℝ → ℝ × ℝ}

theorem surj (h : ∀ z, ‖z‖ ≤ r → ∀ z', ‖z'‖ ≤ r → ‖φ z - φ z' - (z - z')‖ ≤ 1 / 2 * ‖z - z'‖)
    {w : ℝ × ℝ} (hw : ‖w - φ 0‖ ≤ r / 2) : ∃ z, ‖z‖ ≤ r ∧ φ z = w := by
  have r0 : 0 ≤ r := by linarith [(norm_nonneg _).trans hw]
  have n0 : ‖(0 : ℝ × ℝ)‖ ≤ r := by simpa using r0
  have maps : MapsTo (fun z => z - φ z + w) (closedBall 0 r) (closedBall 0 r) := fun z hz => by
    have hz' : ‖z‖ ≤ r := by simpa using hz
    have e : z - φ z + w = -(φ z - φ 0 - (z - 0)) + (w - φ 0) := by abel
    have h1 := h z hz' 0 n0
    rw [sub_zero] at h1
    simp only [mem_closedBall, dist_zero_right]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, sub_zero]; linarith
  have contr : ContractingWith (1 / 2 : ℝ≥0) (maps.restrict _ _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    have h1 := h z (mem_closedBall_zero_iff.mp z.2) z' (mem_closedBall_zero_iff.mp z'.2)
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simp only [MapsTo.val_restrict_apply]
    have e : (z : ℝ × ℝ) - φ z + w - (z' - φ z' + w) = -(φ z - φ z' - (z - z')) := by abel
    rw [e, norm_neg]
    simpa using h1
  obtain ⟨z, hz, fz, -⟩ := contr.exists_fixedPoint' isClosed_closedBall.isComplete maps (x := 0) (by simpa using r0)
      (edist_ne_top _ _)
  refine ⟨z, by simpa using hz, ?_⟩
  have : z - φ z + w = z := fz
  have h2 : w - φ z = 0 := by
    have : z - φ z + w - z = 0 := by rw [this, sub_self]
    rw [← this]; abel
  exact (sub_eq_zero.mp h2).symm

/-- **Area bound.** -/
theorem area (h : ∀ z, ‖z‖ ≤ r → ∀ z', ‖z'‖ ≤ r → ‖φ z - φ z' - (z - z')‖ ≤ 1 / 2 * ‖z - z'‖) (S : Set (ℝ × ℝ)) :
    volume (S ∩ closedBall (φ 0) (r / 2)) ≤ 4 * volume {z | ‖z‖ ≤ r ∧ φ z ∈ S} := by
  have sub : S ∩ closedBall (φ 0) (r / 2) ⊆ φ '' {z | ‖z‖ ≤ r ∧ φ z ∈ S} := fun w hw => by
    obtain ⟨z, hz, e⟩ := surj h (w := w) (by simpa [dist_eq_norm] using hw.2)
    exact ⟨z, ⟨hz, by rw [e]; exact hw.1⟩, e⟩
  have lip : LipschitzOnWith 2 φ {z | ‖z‖ ≤ r ∧ φ z ∈ S} := LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => by
    have h1 := h z hz.1 z' hz'.1
    have h2 : ‖φ z - φ z'‖ ≤ ‖φ z - φ z' - (z - z')‖ + ‖z - z'‖ := by
      have := norm_add_le (φ z - φ z' - (z - z')) (z - z')
      rwa [sub_add_cancel] at this
    rw [dist_eq_norm, dist_eq_norm]
    have := norm_nonneg (z - z')
    simp only [NNReal.coe_ofNat]
    linarith
  have key := lip.hausdorffMeasure_image_le (d := 2) (by norm_num)
  rw [hausdorffMeasure_prod_real] at key
  refine (measure_mono sub).trans (key.trans (le_of_eq ?_))
  congr 1
  norm_num

end RTS.FinDArea
