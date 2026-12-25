import Mathlib

/-!
# From one-step estimates to stationary laws

* `stationary_rate`: the argument of the rate in `thm:concentration`(iv). A stationary chain whose
  `n`-step map is close to a map that halves the distance to `c` on a set `K` is close to `c`.
* `uniform_halving`: orbits that all reach an invariant neighbourhood of an exponentially stable
  fixed point halve their distance to it in one common number of steps on a compact set.
* `noise_over_steps`: errors of single steps add up to a constant times the one-step error.
* `mean_error`: the fixed-point equation for the mean.
* `corrected_expansion`, `third_order`, `stationary_bias`: the argument of `thm:minibatch`, with the
  solutions of the three Poisson equations and the expansion of one step as hypotheses.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace RTS.StationaryRate

section rate
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]

theorem stationary_rate {p : ℝ≥0∞} (hp : 1 ≤ p) {X Y : Ω → E} {F : E → E} {c : E} {A : Set Ω}
    (hA : MeasurableSet A) (hY : AEStronglyMeasurable Y μ)
    (hF : AEStronglyMeasurable (fun ω => F (X ω)) μ)
    (hlaw : eLpNorm (fun ω => Y ω - c) p μ = eLpNorm (fun ω => X ω - c) p μ)
    (hfin : eLpNorm (fun ω => X ω - c) p μ ≠ ∞)
    (hcon : ∀ ω ∈ A, ‖F (X ω) - c‖ ≤ 2⁻¹ * ‖X ω - c‖) {ε τ : ℝ≥0∞}
    (hε : eLpNorm (A.indicator fun ω => Y ω - F (X ω)) p μ ≤ ε)
    (hτ : eLpNorm (Aᶜ.indicator fun ω => Y ω - c) p μ ≤ τ) :
    eLpNorm (fun ω => X ω - c) p μ ≤ 2 * (ε + τ) := by
  set a := eLpNorm (fun ω => X ω - c) p μ with ha
  have m1 : AEStronglyMeasurable (A.indicator fun ω => Y ω - F (X ω)) μ := (hY.sub hF).indicator hA
  have m2 : AEStronglyMeasurable (Aᶜ.indicator fun ω => Y ω - c) μ :=
    (hY.sub aestronglyMeasurable_const).indicator hA.compl
  have m3 : AEStronglyMeasurable (A.indicator fun ω => F (X ω) - c) μ :=
    (hF.sub aestronglyMeasurable_const).indicator hA
  have split : (fun ω => Y ω - c) = (A.indicator fun ω => Y ω - F (X ω)) +
      (Aᶜ.indicator fun ω => Y ω - c) + (A.indicator fun ω => F (X ω) - c) := by
    funext ω
    by_cases h : ω ∈ A <;> simp [h]
  have h3 : eLpNorm (A.indicator fun ω => F (X ω) - c) p μ ≤ 2⁻¹ * a := by
    have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := μ) (c := 2⁻¹)
      (f := A.indicator fun ω => F (X ω) - c) (g := fun ω => X ω - c) m3
      (Filter.Eventually.of_forall fun ω => by
        by_cases h : ω ∈ A
        · simpa [h] using hcon ω h
        · simp [h]) p
    refine this.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp [ha]
  have key : a ≤ ε + τ + 2⁻¹ * a := by
    calc a = eLpNorm (fun ω => Y ω - c) p μ := hlaw.symm
      _ ≤ _ := by
        rw [split]
        exact (eLpNorm_add_le hp).trans
          (add_le_add ((eLpNorm_add_le hp).trans (add_le_add hε hτ)) h3)
  have half : 2⁻¹ * a + 2⁻¹ * a = a := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hne : 2⁻¹ * a ≠ ∞ := ENNReal.mul_ne_top (by simp) hfin
  have h4 : 2⁻¹ * a ≤ ε + τ := by
    rw [← ENNReal.add_le_add_iff_right hne, half]; exact key
  calc a = 2 * (2⁻¹ * a) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ _ := by gcongr

end rate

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

/-- `e k` is the error after `k` steps, `ℓ` a Lipschitz constant of the limit map. -/
theorem noise_over_steps {e : ℕ → ℝ} {ℓ ε : ℝ} (hℓ : 0 ≤ ℓ) (h0 : e 0 = 0)
    (hs : ∀ k, e (k + 1) ≤ ℓ * e k + ε) (n : ℕ) : e n ≤ (∑ k ∈ range n, ℓ ^ k) * ε := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    calc e (n + 1) ≤ ℓ * ((∑ k ∈ range n, ℓ ^ k) * ε) + ε :=
          (hs n).trans (by gcongr)
      _ = _ := by rw [sum_range_succ', ← sum_congr rfl fun k _ => (pow_succ' ℓ k).symm,
                    ← mul_sum]; ring

/-- The mean `m` of the stationary error solves `m = A m + r`, and `B` inverts `1 - A`. -/
theorem mean_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A B : E →L[ℝ] E)
    (hB : ∀ x, B (x - A x) = x) {m r : E} (h : m = A m + r) : ‖m‖ ≤ ‖B‖ * ‖r‖ := by
  have : m - A m = r := by rw [sub_eq_iff_eq_add']; exact h
  calc ‖m‖ = ‖B r‖ := by rw [← this, hB]
    _ ≤ _ := B.le_opNorm r

section bias
variable {S : Type*} [AddCommGroup S] [Module ℝ S]

/-- The corrected test function removes the terms of order `1` and `h`. `M` is `L²/2 + N`, `u` is the
constant function one and `t` is the stationary mean of `T φ`. -/
theorem corrected_expansion (Q L M T : S →ₗ[ℝ] S) (Rm : S → S) {h : ℝ}
    (hQ : ∀ φ, Q φ = φ + h • L φ + h ^ 2 • M φ + h ^ 3 • T φ + h ^ 4 • Rm φ)
    {φ φ₁ φ₂ g u : S} {t : ℝ} (h0 : L φ = g) (h1 : L φ₁ = -M φ)
    (h2 : L φ₂ = -T φ - M φ₁ + t • u) :
    Q (φ + h • φ₁ + h ^ 2 • φ₂) - (φ + h • φ₁ + h ^ 2 • φ₂) =
      h • (g + (h ^ 2 * t) • u +
        h ^ 3 • (T φ₁ + M φ₂ + Rm φ + h • (T φ₂ + Rm φ₁) + h ^ 2 • Rm φ₂)) := by
  have e : Q (φ + h • φ₁ + h ^ 2 • φ₂) = Q φ + h • Q φ₁ + h ^ 2 • Q φ₂ := by simp
  rw [e, hQ φ, hQ φ₁, hQ φ₂, h0, h1, h2]
  module

/-- The noise enters the third-order term only through `T₁`. -/
theorem third_order (ρ : S →ₗ[ℝ] ℝ) (L N T₀ T₁ T : S →ₗ[ℝ] S) (hL : ∀ φ, ρ (L φ) = 0)
    (hN : ∀ φ, ρ (N φ) = 0)
    (hT : ∀ φ, T φ = T₀ φ + (2⁻¹ : ℝ) • (L (N φ) + N (L φ)) + T₁ φ) (φ : S) :
    ρ (T φ) = ρ (T₀ φ) + ρ (T₁ φ) := by
  simp [hT, hL, hN]

end bias

/-- If `f - πf + h² t + h³ R` has mean zero under the stationary law, the bias is `-h² t + O(h³)`. -/
theorem stationary_bias {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f R V : Ω → ℝ} {πf t h C Mo : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ C) (hf : Integrable f μ)
    (hR : Integrable R μ) (hV : Integrable V μ) (hRV : ∀ ω, |R ω| ≤ C * V ω)
    (hMo : ∫ ω, V ω ∂μ ≤ Mo)
    (hst : ∫ ω, (f ω - πf + h ^ 2 * t + h ^ 3 * R ω) ∂μ = 0) :
    |∫ ω, f ω ∂μ - πf - h ^ 2 * (-t)| ≤ C * Mo * h ^ 3 := by
  have e : ∫ ω, (f ω - πf + h ^ 2 * t + h ^ 3 * R ω) ∂μ =
      ∫ ω, f ω ∂μ - πf + h ^ 2 * t + h ^ 3 * ∫ ω, R ω ∂μ := by
    have i1 : Integrable (fun ω => f ω - πf) μ := hf.sub (integrable_const _)
    have i2 : Integrable (fun ω => f ω - πf + h ^ 2 * t) μ := i1.add (integrable_const _)
    have i3 : Integrable (fun ω => h ^ 3 * R ω) μ := hR.const_mul _
    rw [integral_add i2 i3, integral_add i1 (integrable_const _),
      integral_sub hf (integrable_const _),
      show ∫ ω, h ^ 3 * R ω ∂μ = h ^ 3 * ∫ ω, R ω ∂μ from integral_const_mul _ _]
    simp
  have b : |∫ ω, R ω ∂μ| ≤ C * Mo :=
    calc |∫ ω, R ω ∂μ| ≤ ∫ ω, |R ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, C * V ω ∂μ := integral_mono hR.abs (hV.const_mul C) hRV
      _ = C * ∫ ω, V ω ∂μ := integral_const_mul _ _
      _ ≤ _ := by gcongr
  have k : ∫ ω, f ω ∂μ - πf - h ^ 2 * (-t) = -(h ^ 3 * ∫ ω, R ω ∂μ) := by linarith [e ▸ hst]
  rw [k, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 3)]
  calc h ^ 3 * |∫ ω, R ω ∂μ| ≤ h ^ 3 * (C * Mo) := by gcongr
    _ = _ := by ring

end RTS.StationaryRate
