import Mathlib

/-!
# From one-step estimates to stationary laws

* `uniform_halving`: orbits that all reach an invariant neighbourhood of an exponentially stable
  fixed point halve their distance to it in one common number of steps on a compact set.
* `mean_error`: the fixed-point equation for the mean.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace RTS.StationaryRate

theorem uniform_halving {E : Type*} [PseudoMetricSpace E] {F : E → E} {c : E} {K U : Set E}
    (hK : IsCompact K) (hF : Continuous F) (hU : IsOpen U) (hc : c ∈ U) (hinv : Set.MapsTo F U U)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hloc : ∀ z ∈ U, ∀ k, dist (F^[k] z) c ≤ C * ρ ^ k * dist z c)
    (hreach : ∀ z ∈ K, ∃ k, F^[k] z ∈ U) :
    ∃ n, ∀ z ∈ K, dist (F^[n] z) c ≤ 2⁻¹ * dist z c := by
  have mono : Monotone fun k => (F^[k]) ⁻¹' U := by
    refine monotone_nat_of_le_succ fun k z hz => ?_
    simp only [Set.mem_preimage, Function.iterate_succ_apply'] at hz ⊢
    exact hinv hz
  obtain ⟨N, hN⟩ := hK.elim_directed_cover (fun k => (F^[k]) ⁻¹' U)
    (fun k => hU.preimage (hF.iterate k))
    (fun z hz => Set.mem_iUnion.mpr (hreach z hz)) mono.directed_le
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp hU c hc
  obtain ⟨M, hM⟩ := (hK.image (hF.iterate N)).isBounded.subset_closedBall c
  have hM' : ∀ z ∈ K, dist (F^[N] z) c ≤ max M 0 := fun z hz =>
    (Metric.mem_closedBall.mp (hM ⟨z, hz, rfl⟩)).trans (le_max_left _ _)
  have M0 : 0 ≤ max M 0 := le_max_right _ _
  generalize max M 0 = M' at hM' M0
  have A0 : 0 < C * (M' + 1) + 1 := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (lt_min one_half_pos (half_pos r0)) A0) hρ
  rw [lt_div_iff₀ A0] at hk
  have k0 : 0 ≤ ρ ^ k := by positivity
  have h1 : C * ρ ^ k ≤ 1 / 2 := by
    nlinarith [min_le_left (1 / 2 : ℝ) (r / 2), mul_nonneg k0 (mul_nonneg hC M0)]
  have h2 : C * ρ ^ k * M' ≤ r / 2 := by
    nlinarith [min_le_right (1 / 2 : ℝ) (r / 2), mul_nonneg k0 hC]
  refine ⟨k + N, fun z hz => ?_⟩
  rcases lt_or_ge (dist z c) r with h | h
  · calc dist (F^[k + N] z) c ≤ C * ρ ^ (k + N) * dist z c := hloc z (hr h) _
      _ ≤ C * ρ ^ k * dist z c := by
        gcongr C * ?_ * _
        exact pow_le_pow_of_le_one hρ0 hρ.le (Nat.le_add_right k N)
      _ ≤ 2⁻¹ * dist z c := by
        gcongr; linarith
  · rw [Function.iterate_add_apply]
    calc dist (F^[k] (F^[N] z)) c ≤ C * ρ ^ k * dist (F^[N] z) c := hloc _ (hN hz) _
      _ ≤ C * ρ ^ k * M' := by gcongr; exact hM' z hz
      _ ≤ 2⁻¹ * dist z c := by linarith

/-- The mean `m` of the stationary error solves `m = A m + r`, and `B` inverts `1 - A`. -/
theorem mean_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A B : E →L[ℝ] E)
    (hB : ∀ x, B (x - A x) = x) {m r : E} (h : m = A m + r) : ‖m‖ ≤ ‖B‖ * ‖r‖ := by
  have : m - A m = r := by rw [sub_eq_iff_eq_add']; exact h
  calc ‖m‖ = ‖B r‖ := by rw [← this, hB]
    _ ≤ _ := B.le_opNorm r

end RTS.StationaryRate
