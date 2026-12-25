import RTS.LargeData.Window.PosteriorNearNormal

/-!
# The covariance of the posterior for large data sets, in relative terms (paper: `thm:large-data`(iv))

`BigPost.posterior` compares the covariance of the posterior with `(N H)⁻¹` up to `ε / N`. Here the error is relative, so the covariance of the posterior is between `1 - ε`
and `1 + ε` times `(N H)⁻¹`. A law whose covariance is between `a'` and `a` times `(N H)⁻¹` then has a covariance between `a' - ε` and `a + ε` times that of the posterior.

* `inv_low`: `|u|² ≤ κ (u · H⁻¹ u)`.
* `relative`: the covariance of the posterior.
* `transfer`: from the covariance `(N H)⁻¹` to the covariance of the posterior.
-/

open MeasureTheory Measure Real Set ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.BigPost

open BigPostGen BigDefs

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inverse of a symmetric positive matrix with the norm at most `κ` is at least `1 / κ`. -/
theorem inv_low {H I : E →L[ℝ] E} {κ : ℝ} (κ0 : 0 < κ) (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (pos : ∀ x, 0 ≤ ⟪H x, x⟫) (top : ∀ x, ‖H x‖ ≤ κ * ‖x‖)
    (hI : ∀ x, H (I x) = x) (u : E) : ‖u‖ ^ 2 ≤ κ * ⟪u, I u⟫ := by
  have h1 := pos (I u - κ⁻¹ • u)
  have h2 : ⟪H u, u⟫ ≤ κ * ‖u‖ ^ 2 := by
    calc ⟪H u, u⟫ ≤ ‖H u‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ κ * ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right (top u) (norm_nonneg _)
      _ = _ := by ring
  have h3 : ⟪H u, I u⟫ = ‖u‖ ^ 2 := by rw [sym, hI, real_inner_self_eq_norm_sq]
  simp only [map_sub, map_smul, hI, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h3, real_inner_self_eq_norm_sq] at h1
  have h4 : κ⁻¹ * (κ⁻¹ * ⟪H u, u⟫) ≤ κ⁻¹ * ‖u‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc κ⁻¹ * ⟪H u, u⟫ ≤ κ⁻¹ * (κ * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ‖u‖ ^ 2 := by field_simp
  have h5 : κ⁻¹ * ‖u‖ ^ 2 ≤ ⟪u, I u⟫ := by linarith
  calc ‖u‖ ^ 2 = κ * (κ⁻¹ * ‖u‖ ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 κ0.le

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The covariance of the posterior** of a convex loss is between `1 - ε` and `1 + ε` times `(N H)⁻¹`, for all data sets with at least `N₀` data and the same constants. -/
theorem relative (κ l ς r : ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∃ N₀ : ℕ, ∀ {ι : Type u} [Fintype ι] [Nonempty ι], N₀ ≤ Fintype.card ι →
    ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ {L : E → ℝ}, (∀ x, HasGradientAt L (∑ i, g i x) x) → ConvexOn ℝ univ L →
    ∀ I : E →L[ℝ] E, (∀ x, H (I x) = x) → ∀ u,
      (1 - ε) * ⟪u, I u⟫ ≤ Fintype.card ι * Var[fun x => ⟪u, x⟫; post L] ∧ Fintype.card ι * Var[fun x => ⟪u, x⟫; post L] ≤ (1 + ε) * ⟪u, I u⟫ := by
  by_cases κ1 : 1 ≤ κ
  swap
  · exact ⟨0, fun _ g m H D => absurd D.κ1 κ1⟩
  have κ0 : 0 < κ := zero_lt_one.trans_le κ1
  obtain ⟨N₀, h⟩ := posterior.{u} (E := E) κ l ς r (div_pos ε0 κ0)
  refine ⟨N₀, fun {ι} _ _ hN {g m H} D {L} hL cv I hI u => ?_⟩
  obtain ⟨-, -, -, h1, -⟩ := h hN D hL cv
  have h2 := abs_le.1 (h1 I hI u).2
  have h3 := inv_low κ0 D.symm (fun x => (mul_nonneg D.l0.le (sq_nonneg _)).trans (D.low x)) D.top hI u
  have h4 : ε / κ * ‖u‖ ^ 2 ≤ ε * ⟪u, I u⟫ := by
    calc ε / κ * ‖u‖ ^ 2 ≤ ε / κ * (κ * ⟪u, I u⟫) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by field_simp
  constructor <;> linarith [h2.1, h2.2]

/-- From the covariance `(N H)⁻¹` to the covariance of the posterior: if `v` is `N` times a variance of the posterior and `w` the same variance under `N(m, (N H)⁻¹)`, and `s` is
between `a'` and `a` times `w`, then `s` is between `a' - ε` and `a + ε` times `v`. -/
theorem transfer {a' a ε η v w s B : ℝ} (ε0 : 0 < ε) (a0 : 0 ≤ a') (aa : a' ≤ a) (aB : a ≤ B) (hη : η = ε / (B + ε)) (w0 : 0 ≤ w)
    (v1 : (1 - η) * w ≤ v) (v2 : v ≤ (1 + η) * w) (s1 : a' * w ≤ s) (s2 : s ≤ a * w) : (a' - ε) * v ≤ s ∧ s ≤ (a + ε) * v := by
  have B0 : 0 < B + ε := by linarith
  have η0 : 0 < η := by rw [hη]; positivity
  have e : η * (B + ε) = ε := by rw [hη]; field_simp
  have η1 : η ≤ 1 := by rw [hη, div_le_one B0]; linarith
  have v0 : 0 ≤ v := (mul_nonneg (by linarith) w0).trans v1
  constructor
  · rcases le_total a' ε with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) v0).trans ((mul_nonneg a0 w0).trans s1)
    · refine le_trans ?_ s1
      calc (a' - ε) * v ≤ (a' - ε) * ((1 + η) * w) := mul_le_mul_of_nonneg_left v2 (by linarith)
        _ = (a' - ε + (a' - ε) * η) * w := by ring
        _ ≤ a' * w := mul_le_mul_of_nonneg_right (by nlinarith) w0
  · refine s2.trans ?_
    calc a * w ≤ (a + ε) * (1 - η) * w := mul_le_mul_of_nonneg_right (by nlinarith) w0
      _ = (a + ε) * ((1 - η) * w) := by ring
      _ ≤ (a + ε) * v := mul_le_mul_of_nonneg_left v1 (by linarith)

end RTS.BigPost
