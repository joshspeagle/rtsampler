import RTS.Langevin.GeneralTargets.ProductCoordinates

/-!
# The hypotheses of `thm:langevin-general`(ii) on the product target
(paper: `thm:langevin-general`)

Part (ii) of the theorem assumes that the potential `L(x) = ∑ l(x_i)` on `ℝ^k` satisfies the conditions at the beginning of the theorem. The modules on product
targets assume these conditions for the function `l` of one variable. `GelCoord.prodTar` goes from `l` to `L`. This module goes from `L` to `l`.

* `tar_coord`: if `L(x) = ∑ l(x_i)` has a continuously differentiable score `s` with the Lipschitz constant `M` and `e^{-L}` is integrable, then `l` has these
  properties on the line with the score `-l'` and the same constant, and `s` applies `-l'` to every coordinate.
* `tar_iff`: the two sets of conditions are equivalent.
-/

open MeasureTheory Measure Real
open scoped RealInnerProductSpace

namespace RTS.RvAProd

open GelScore GelCoord

variable {k : ℕ} {l : ℝ → ℝ} {s : Rn k → Rn k} {M : ℝ}

/-- `e^{-l}` is integrable if `e^{-∑ l(x_i)}` is. -/
theorem int_coord (hk : 1 ≤ k) (h : Integrable fun x : Rn k => exp (-sumU l x)) : Integrable fun x => exp (-l x) := by
  have H := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).symm
  have z : ∫ x : Rn k, exp (-sumU l x) = (∫ x, exp (-l x)) ^ k := by
    rw [← H.integral_comp' (f := MeasurableEquiv.toLp 2 (Fin k → ℝ)) (fun x : Rn k => exp (-sumU l x))]
    have := integral_fintype_prod_volume_eq_pow (ι := Fin k) (fun x : ℝ => exp (-l x))
    rw [Fintype.card_fin] at this
    rw [← this]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [sumU, ← exp_sum, Finset.sum_neg_distrib]; rfl
  by_contra hn
  have p := integral_exp_pos h
  rw [z, integral_undef hn, zero_pow (by omega)] at p
  exact lt_irrefl _ p

/-- **From the product target to one coordinate.** -/
theorem tar_coord (hk : 1 ≤ k) (T : Tar (sumU l : Rn k → ℝ) s M) : Tar l (fun t => -deriv l t) M ∧ s = lift fun t => -deriv l t := by
  let i₀ : Fin k := ⟨0, hk⟩
  let e : Rn k := EuclideanSpace.single i₀ 1
  have c : ∀ t : ℝ, sumU l (t • e) = l t + ∑ i ∈ Finset.univ.erase i₀, l 0 := fun t => by
    rw [sumU, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    congr 1
    · simp [e]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp [e, Finset.ne_of_mem_erase hi]
  have d : ∀ t, HasDerivAt l (-(s (t • e) i₀)) t := fun t => by
    have a : HasDerivAt (fun t : ℝ => t • e) e t := by simpa using (hasDerivAt_id t).smul_const e
    have g := (T.grad (t • e)).hasFDerivAt.comp_hasDerivAt t a
    have v : (InnerProductSpace.toDual ℝ (Rn k)) (-(s (t • e))) e = -(s (t • e) i₀) := by
      rw [InnerProductSpace.toDual_apply_apply]; simp [e, EuclideanSpace.inner_single_right]
    rw [v] at g
    refine (g.sub_const (∑ i ∈ Finset.univ.erase i₀, l 0)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [Function.comp, c]; ring
  have q : ∀ t, -deriv l t = s (t • e) i₀ := fun t => by rw [(d t).deriv, neg_neg]
  have T₁ : Tar l (fun t => -deriv l t) M :=
    { grad := fun t => by rw [q]; exact (d t).hasGradientAt'
      C1 := by
        simp only [q]
        exact (contDiff_euclidean.mp T.C1 i₀).comp (contDiff_id.smul contDiff_const)
      M0 := T.M0
      lip := fun x y => by
        rw [q, q]
        have a := (PiLp.norm_apply_le (s (x • e) - s (y • e)) i₀).trans (T.lip (x • e) (y • e))
        rw [← sub_smul, norm_smul] at a
        simpa [e] using a
      int := int_coord hk T.int }
  exact ⟨T₁, funext fun x => neg_injective ((T.grad x).unique ((prodTar (k := k) T₁).grad x))⟩

/-- **The conditions on the product target and on one coordinate are equivalent**, with the same constant. -/
theorem tar_iff (hk : 1 ≤ k) : (∃ s : Rn k → Rn k, Tar (sumU l : Rn k → ℝ) s M) ↔ Tar l (fun t => -deriv l t) M :=
  ⟨fun ⟨_, T⟩ => (tar_coord hk T).1, fun T => ⟨_, prodTar T⟩⟩

end RTS.RvAProd
