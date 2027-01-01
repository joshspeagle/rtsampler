import RTS.LargeData.WarmUp.LargestSafeStep

/-!
# The covariance matrices converge geometrically

This file belongs to part (i) of `thm:s-automatic` in the first online appendix of the paper on mini-batches.

`Safe.keeps` is about the second moments of the positions around the mode `m`. Here we show that the squares of the means of `x - m` decay geometrically (`means_decay`). The
covariance matrices therefore converge geometrically to the same matrix (`Safe.covariance`).
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open RTS.CutSharp RTS.AlgoTwo RTS.NoiseLimit RTS.NfxForm RTS.DampCov RTS.DampLimit RTS.WarmRule RTS.WarmBounds
open scoped RealInnerProductSpace

namespace RTS.SafeStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {A R : Ω → E →L[ℝ] E} {v : Ω → E} {H : E →L[ℝ] E} {m : E} {h γ z g : ℝ}

/-- **The squares of the means decay geometrically**, from every start with finite second moments. The matrix `I` is the inverse of `H`. The number `z` bounds the mean of the capped
estimate, and `g` bounds `h² H`. -/
theorem means_decay (T : Half μ R v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (z0 : 0 ≤ z) (g0 : 0 < g) (q3 : 19 / 16 * z + g ≤ 3) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
    (hz : ∀ e, ⟪Cm μ R (3 / 2) e, e⟫ ≤ z * ‖e‖ ^ 2) (pos : 0 ≤ 1 - 3 / 16 * Gu (3 / 2) (19 / 16 * z + g))
    {I : E →L[ℝ] E} (hI : ∀ x, H (I x) = x) {X : Measure (E × E)} (hX : Fin2 m X) :
    ∃ G ρ, 0 ≤ G ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (k : ℕ) (u : E),
      (∫ w, ⟪u, w.1 - m⟫ ∂chain2 μ R v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k) ^ 2 ≤ G * ρ ^ k * ⟪u, I u⟫ := by
  obtain ⟨A, J, V, D, hχ⟩ := half_step T sH posH h0 hγ (q := 19 / 16 * z + g) (by positivity) (by linarith)
    (fun x => by linarith [hz x, hH x]) pos
  obtain ⟨G, ρ, G0, ρ0, ρ1, dec⟩ := means_sq D (refresh hγ h0).2 hχ T.noise_mean hX
  -- the inverse of `H` is unique
  have JI : ∀ u, J u = I u := fun u => by
    by_contra ne
    have := posH (J u - I u) (sub_ne_zero.mpr ne)
    rw [map_sub, D.HJ, hI, sub_self, inner_zero_left] at this
    exact lt_irrefl _ this
  refine ⟨G, ρ, G0, ρ0, ρ1, fun k u => ?_⟩
  simpa [NoiseLimit.lin, Gs, JI, chain2] using dec k (u, 0)

/-- **The covariance matrices of the positions converge geometrically** to one symmetric matrix `S` between `a H⁻¹` and `b H⁻¹`, for a family of distributions `F X k`, the one after `k`
steps from the start `X`. The matrix `I` is the inverse of `H`. -/
def CovKeeps (m : E) (H : E →L[ℝ] E) (F : Measure (E × E) → ℕ → Measure (E × E)) (a b : ℝ) : Prop :=
  ∃ I S : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ (∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) ∧ (∀ u, a * ⟪u, I u⟫ ≤ ⟪u, S u⟫ ∧ ⟪u, S u⟫ ≤ b * ⟪u, I u⟫) ∧
    ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (k : ℕ) (x y : E),
      |cov[fun w => ⟪x, w.1⟫, fun w => ⟪y, w.1⟫; F X k] - ⟪x, S y⟫| ≤ C * ρ ^ k * (⟪x, I x⟫ + ⟪y, I y⟫)

/-- **`thm:s-automatic`(i) for the covariance matrices.** Let the step `h` satisfy the condition `Safe` and `h² H ≤ 1/2`. From every start with finite second moments the covariance
matrices of the positions converge geometrically to one matrix between `0.716` and `1.267` times `H⁻¹`. -/
theorem Safe.covariance (S : Safe μ A γ h) (T : ∀ h, Half μ (fun a => h ^ 2 • A a) v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (h0 : 0 < h) (cur : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 1 / 2 * ‖x‖ ^ 2) :
    CovKeeps m H (chain2 μ (fun a => h ^ 2 • A a) v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h))) 0.716 1.267 := by
  obtain ⟨⟨I, C, hI, sC, bd, conv⟩, -⟩ := S.keeps (m := m) T sH posH hγ h0 cur
  refine ⟨I, C, hI, sC, bd, fun X hX => ?_⟩
  obtain ⟨K, ρ, K0, ρ0, ρ1, k1⟩ := conv X hX
  obtain ⟨G, σ, G0, σ0, σ1, k2⟩ := means_decay (m := m) (z := 4 / 3 * 0.4) (g := 1 / 2) (T h) sH posH h0 hγ (by norm_num) (by norm_num) (by norm_num) cur
    (S.heat_form T) (by unfold Gu; norm_num) hI hX
  have P := (T h).pair (ω := 3 / 2) (by norm_num)
  have f2 : ∀ k, Fin2 m (chain2 μ (fun a => h ^ 2 • A a) v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k) := fun k => fin2_law P.p0 P.p1 hX k
  have m0 : 0 < max ρ σ := lt_max_of_lt_left ρ0
  refine ⟨K + G, max ρ σ, by positivity, m0, max_lt ρ1 σ1, fun k x y => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = chain2 μ (fun a => h ^ 2 • A a) v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k := ⟨_, rfl⟩
  have k1 := k1 k x y
  have kx := k2 k x
  have ky := k2 k y
  have f2 := f2 k
  rw [← hY] at k1 kx ky f2 ⊢
  have pY := f2.1
  have L : ∀ u : E, MemLp (fun w : E × E => ⟪u, w.1 - m⟫) 2 Y := fun u => by
    have := f2.2 (u, 0)
    refine this.congr_norm (by fun_prop) (.of_forall fun w => by simp [NoiseLimit.lin])
  -- the covariance in terms of the moments around the mode
  have e : cov[fun w : E × E => ⟪x, w.1⟫, fun w => ⟪y, w.1⟫; Y] =
      ∫ w, ⟪x, w.1 - m⟫ * ⟪y, w.1 - m⟫ ∂Y - (∫ w, ⟪x, w.1 - m⟫ ∂Y) * ∫ w, ⟪y, w.1 - m⟫ ∂Y := by
    have s : ∀ u : E, (fun w : E × E => ⟪u, w.1⟫) = fun w => ⟪u, w.1 - m⟫ + ⟪u, m⟫ := fun u => funext fun w => by
      rw [← inner_add_right, sub_add_cancel]
    rw [s x, s y, covariance_add_const_left ((L x).integrable (by norm_num)), covariance_add_const_right ((L y).integrable (by norm_num)),
      covariance_eq_sub (L x) (L y)]
    rfl
  have Ix := inv_form posH hI x
  have Iy := inv_form posH hI y
  have pr : ρ ^ k ≤ max ρ σ ^ k := pow_le_pow_left₀ ρ0.le (le_max_left _ _) k
  have ps : σ ^ k ≤ max ρ σ ^ k := pow_le_pow_left₀ σ0.le (le_max_right _ _) k
  have mm : |(∫ w, ⟪x, w.1 - m⟫ ∂Y) * ∫ w, ⟪y, w.1 - m⟫ ∂Y| ≤ G * σ ^ k * (⟪x, I x⟫ + ⟪y, I y⟫) := by
    have h1 := sq_nonneg (|∫ w, ⟪x, w.1 - m⟫ ∂Y| - |∫ w, ⟪y, w.1 - m⟫ ∂Y|)
    rw [abs_mul]
    nlinarith [sq_abs (∫ w, ⟪x, w.1 - m⟫ ∂Y), sq_abs (∫ w, ⟪y, w.1 - m⟫ ∂Y), sq_nonneg (∫ w, ⟪x, w.1 - m⟫ ∂Y), sq_nonneg (∫ w, ⟪y, w.1 - m⟫ ∂Y)]
  rw [e, show ∀ a b c : ℝ, a - b - c = (a - c) - b by intros; ring]
  calc _ ≤ K * ρ ^ k * (⟪x, I x⟫ + ⟪y, I y⟫) + G * σ ^ k * (⟪x, I x⟫ + ⟪y, I y⟫) := (abs_sub _ _).trans (add_le_add k1 mm)
    _ ≤ K * max ρ σ ^ k * (⟪x, I x⟫ + ⟪y, I y⟫) + G * max ρ σ ^ k * (⟪x, I x⟫ + ⟪y, I y⟫) := by gcongr
    _ = _ := by ring

end RTS.SafeStep
