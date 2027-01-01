import RTS.Directional.StepRule.CurvatureAnySign

/-!
# The velocity under the step rule (paper: `thm:step-rule`, the thermometer of `alg:directional`)

The comparison function that bounds the second moments of the position also bounds those of the velocity (`split_all`). `WarmBounds.band` and
`AnyError.HalfLaw.band` give the bounds as functions of the conditions, and `ThermoStepRule.step_rule` gives the numbers: under the step rule
the second moment of `v · b` converges from every start to a number between `0.841` and `1.363` for every unit vector `b`.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.DampCov RTS.DampLimit RTS.NoiseLimit RTS.HalvesRule
open scoped RealInnerProductSpace

namespace RTS.RevAHeat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section general

variable {B : Type*} [Fintype B] {p : B → ℝ} {C₁ C₂ : B → E →L[ℝ] E} {C H : E →L[ℝ] E} {n : B → E} {m : E} {ω ζ q h c s : ℝ}

/-- `CutSharp.split_limit` for all linear functions of the state `(x, v)`. The comparison function is `⟪a, H⁻¹ a⟫ + ⟪b, V b⟫` with
`1 ≤ V ≤ (1 - q/4)⁻¹`. -/
theorem split_all (S : Pair p C₁ C₂ C ω) (ω8 : ω ≤ 8) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (h0 : 0 < h) (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) (c0 : 0 ≤ c) (hn : ∑ b, p b • n b = 0) (ζ0 : 0 ≤ ζ)
    (var : ∀ e, U p C₁ C₂ C e ≤ ζ * ⟪C e, e⟫) (q0 : 0 < q) (q4 : q < 4)
    (Qq : ∀ x, (1 + ζ / 4) * ⟪C x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) {a t L : ℝ}
    (hi : ∀ e, ⟪C e, e⟫ ≤ ∑ b, p b * (h * ⟪e, n b⟫) ^ 2) (lo : ∀ e, ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 ≤ t * ⟪C e, e⟫ + L * ‖e‖ ^ 2)
    (a1 : 1 ≤ a) (t0 : 0 < t) (L0 : 0 ≤ L) (ha : t ≤ a * (1 - ζ / 4 * Gu ω q))
    (hL : L * (1 + c) ≤ 4 * (1 - q / 4) ^ 2 * (1 - c) * (a - 1)) :
    ∃ J V : E →L[ℝ] E, (∀ x, H (J x) = x) ∧ (∀ x, ‖x‖ ^ 2 ≤ ⟪x, V x⟫ ∧ (1 - q / 4) * ⟪x, V x⟫ ≤ ‖x‖ ^ 2) ∧ ∃ Γ : E × E → ℝ,
      (∀ z, min (1 - q / 4) (1 + ζ / 4 * Gl ω)⁻¹ * Gs J V z ≤ Γ z ∧ Γ z ≤ a * Gs J V z) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C' γ, 0 ≤ C' ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z,
        |∫ w, lin m z w ^ 2 ∂law p (Ks C₁ C₂) H n m h c s X k - Γ z| ≤ C' * γ ^ k * Gs J V z := by
  have C0 := S.A_nonneg
  have r : 0 < 1 - q / 4 := by linarith
  have pos : 0 < 1 - ζ / 4 * Gu ω q := by
    by_contra k
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a) (not_lt.mp k)
    linarith
  have gl : 0 ≤ Gl ω := by unfold Gl; nlinarith [S.ω0]
  have dl : 0 < 1 + ζ / 4 * Gl ω := by positivity
  obtain ⟨J, V, T⟩ := mk (p := p) (Zb := fun b => Xm (C₁ b) (C₂ b)) (Z := XM p C₁ C₂) (H := H) (h := h) (c := c) (s := s) (q := q)
    S.p0 S.p1 sH posH h0 cs1 (fun e => (XM_apply e).symm) S.sym (fun e => by rw [form S]; linarith [C0 e, S.U_nonneg e]) q0
    (fun x => by rw [form S]; linarith [var x, Qq x]) q4
  have bal := balance S ω8 q4 q0 ζ0 var
  obtain ⟨Γ, h1, h2⟩ := lost_moments (m := m) (n := n) (K := Ks C₁ C₂) (a := a) (a' := min (1 - q / 4) (1 + ζ / 4 * Gl ω)⁻¹) (L := L)
    T s0 c0 hn (fun e => le_trans (mul_nonneg pos.le (C0 e)) (bal e).1) a1 L0 (fun e => by
      have k1 := mul_le_mul_of_nonneg_left (bal e).1 (by linarith : 0 ≤ a)
      have k2 := mul_le_mul_of_nonneg_right ha (C0 e)
      have k3 := lo e
      linarith) hL (le_min r.le (inv_pos.mpr dl).le) (min_le_left _ _) fun e => by
      have k0 : 0 ≤ min (1 - q / 4) (1 + ζ / 4 * Gl ω)⁻¹ := le_min r.le (inv_pos.mpr dl).le
      have k1 := mul_le_mul_of_nonneg_left (bal e).2 k0
      have k2 := mul_le_mul_of_nonneg_right (min_le_right (1 - q / 4) (1 + ζ / 4 * Gl ω)⁻¹) (mul_nonneg dl.le (C0 e))
      have k3 : (1 + ζ / 4 * Gl ω)⁻¹ * ((1 + ζ / 4 * Gl ω) * ⟪C e, e⟫) = ⟪C e, e⟫ := by rw [← mul_assoc, inv_mul_cancel₀ dl.ne', one_mul]
      rw [k3] at k2
      exact k1.trans (k2.trans (hi e))
  exact ⟨J, V, T.HJ, fun x => ⟨T.V_ge x, T.V_le x⟩, Γ, h1, h2⟩

end general

end RTS.RevAHeat
