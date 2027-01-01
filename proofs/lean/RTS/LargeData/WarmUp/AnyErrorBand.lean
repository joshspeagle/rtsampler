import RTS.LargeData.WarmUp.AnyErrorLaw
import RTS.LargeData.WarmUp.WarmUpRuleBounds

/-!
# The step rule for errors with any law (paper: `thm:rule`, `thm:automatic`)

`HalfLaw.band` is the step rule for halves of a batch whose errors have any law with finite second moments. The conditions are those of
`WarmBounds.band`. They are inequalities between means of functions of one half, so they hold for the halves with finitely many values of
`HalfLaw.finite`. The first and second moments of the two chains agree, and the bounds carry over.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open RTS.CutSharp RTS.NoiseLimit RTS.DampCov RTS.WarmBounds RTS.NfxForm
open scoped RealInnerProductSpace

namespace RTS.AnyError

namespace HalfLaw
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → E →L[ℝ] E} {v : Ω → E} {H : E →L[ℝ] E} {m : E} {h γ q t L a : ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The mixed second moments of the positions from the second moments of the linear functions. -/
theorem mixed {X : Measure (E × E)} (hX : Fin2 m X) (x y : E) : ∫ w, ⟪x, w.1 - m⟫ * ⟪y, w.1 - m⟫ ∂X =
    1 / 4 * (∫ w, lin m (x + y, 0) w ^ 2 ∂X - ∫ w, lin m (x - y, 0) w ^ 2 ∂X) := by
  rw [← integral_sub (hX.2 _).integrable_sq (hX.2 _).integrable_sq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [lin, inner_zero_left, add_zero, inner_add_left, inner_sub_left]; ring

/-- **The step rule for errors with any law.** The conditions are those of `WarmBounds.band` with means in place of sums. From every start
with finite second moments the second moments converge geometrically into the band, and the squares of the means of the linear functions of
`(x - m, v)` decay geometrically.
There is exactly one stationary law, and its second moments are finite. -/
theorem band (T : HalfLaw P R v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (q0 : 0 < q) (q4 : q < 4) (Qq : ∀ x, 19 / 16 * ∫ a, ⟪cutm (3 / 2) (R a) x, x⟫ ∂P + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) (t0 : 0 < t)
        (L0 : 0 ≤ L)
    (loss : ∀ e, ∫ a, ⟪R a e, e⟫ ∂P ≤ t * ∫ a, ⟪cutm (3 / 2) (R a) e, e⟫ ∂P + L * ‖e‖ ^ 2)
    (ha : t ≤ a * (1 - 3 / 16 * Gu (3 / 2) q)) (hL : L ≤ 4 * (1 - q / 4) ^ 2 * (a - 1) * tanh (γ * h / 2)) :
    Keeps m H (fun X k => (gen P R v H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)))^[k] X) (min (1 - q / 4) 0.94) a (a / (1 - q / 4)) ∧
    (∀ X : Measure (E × E), Fin2 m X → ∀ z, ∃ G ρ, 0 < ρ ∧ ρ < 1 ∧
      ∀ k, (∫ w, lin m z w ∂(gen P R v H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)))^[k] X) ^ 2 ≤ G * ρ ^ k) ∧
    ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ MemLp id 2 μs ∧ gen P R v H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) μs = μs ∧
      ∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → gen P R v H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) μ' = μ' → μ' = μs := by
  have := T.prob
  -- finitely many halves with the same means
  obtain ⟨n, μ, b, F, hM, hQ⟩ := T.finite aff_fg (fun f => T.integrable_aff) le_rfl
  have hR : ∀ e, ∑ i, μ i * ⟪R (b i) e, e⟫ = ∫ a, ⟪R a e, e⟫ ∂P := fun e => by
    have := hM _ (mem_aff (X := R) (entry e e) 0); simp only [add_zero, entry_self] at this; exact this
  have hC : ∀ e, ⟪Cm μ (fun i => R (b i)) (3 / 2) e, e⟫ = ∫ a, ⟪cutm (3 / 2) (R a) e, e⟫ ∂P := fun e => by
    have := hQ _ (aff_le_mul.1 (mem_aff (X := fun a => cutm (3 / 2) (R a)) (entry e e) 0))
    simp only [add_zero, entry_self] at this
    rw [Cm_apply, sum_inner]
    exact (sum_congr rfl fun i _ => real_inner_smul_left _ _ _).trans this
  have Qf : ∀ x, 19 / 16 * ⟪Cm μ (fun i => R (b i)) (3 / 2) x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2 := fun x => by rw [hC]; exact Qq x
  have pos : 0 ≤ 1 - 3 / 16 * Gu (3 / 2) q := by
    by_contra k
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith [one_le_up h0 hγ q4 L0 hL] : 0 ≤ a) (not_le.mp k).le
    linarith
  obtain ⟨A, J, V, S, hχ⟩ := half_step F sH posH h0 hγ q0 q4 Qf pos
  have s0 := (AlgoTwo.refresh hγ h0).2
  have mom := fun (X : Measure (E × E)) (hX : Fin2 m X) k => T.moments sH F hQ S hX k
  have f2 : ∀ X : Measure (E × E), Fin2 m X → ∀ k, Fin2 m (chain2 μ (fun i => R (b i)) (fun i => v (b i)) (3 / 2) H m h (exp (-γ * h))
      √(1 - exp (-2 * γ * h)) X k) := fun X hX k => fin2_law S.p0 S.p1 hX k
  obtain ⟨⟨I, S', hI, sS', bd, conv⟩, Θ, bΘ, cΘ⟩ := WarmBounds.band (m := m) F sH posH h0 hγ q0 q4 Qf t0 L0
      (fun e => by rw [hR, hC]; exact loss e) ha hL
  refine ⟨⟨⟨I, S', hI, sS', bd, fun X hX => ?_⟩, Θ, bΘ, fun X hX => ?_⟩, fun X hX z => ?_, T.stationary sH hQ S s0 hχ⟩
  · obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := conv X hX
    refine ⟨C, ρ, C0, ρ0, ρ1, fun j x y => ?_⟩
    have := k j x y
    rw [mixed (f2 X hX j)] at this
    rw [mixed (mom X hX j).1, ((mom X hX j).2 _).2, ((mom X hX j).2 _).2]
    exact this
  · obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := cΘ X hX
    refine ⟨C, ρ, C0, ρ0, ρ1, fun j y => ?_⟩
    have := ((mom X hX j).2 (0, y)).2
    simp only [lin, inner_zero_left, zero_add] at this
    rw [this]; exact k j y
  · obtain ⟨G, ρ, -, ρ0, ρ1, k⟩ := means_sq S s0 hχ F.noise_mean hX
    exact ⟨G * Gs J V z, ρ, ρ0, ρ1, fun j => by rw [((mom X hX j).2 z).1]; exact (k j z).trans_eq (by ring)⟩

end HalfLaw
end RTS.AnyError
