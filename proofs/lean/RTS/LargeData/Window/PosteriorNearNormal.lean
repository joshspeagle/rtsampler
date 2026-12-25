import RTS.LargeData.ReferencePath.LargeDataDefs
import RTS.LargeData.Window.PosteriorLargeData
import RTS.Optimality.LowerBound.BoundGaussianLinear

/-!
# The posterior for large data sets is close to a normal law (paper: `thm:large-data`(iv))

For `N` data with a convex loss `L` and the assumptions `BigDefs.Data` the posterior, with density proportional to `exp (-L)`, is within `C / √N` of the normal law
`N(m, (N H)⁻¹)` in total variation and in its second moments. The constant `C` depends on the constants in `Data` and on the space only, so the theorem is
uniform over the data sets.

* `gauss_mean`, `gauss_second`: the mean and the second moments of `N(m, H⁻¹)`.
* `rate`: the comparison with the rate `C / √N`, for every number of data.
* `posterior`: the same for a given accuracy `ε` and `N ≥ N₀`.
-/

open MeasureTheory Measure Real Filter Topology Set ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.BigPost

open BigPostLaw BigPostPot BigPostGen BigDefs

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The mean of the normal law. -/
theorem gauss_mean (H : E →L[ℝ] E) (m u : E) : ∫ x, ⟪u, x - m⟫ ∂gauss H m = 0 := by
  rw [gauss, mean_tilted (fun x => ⟪H (x - m), x - m⟫ / 2) _ 0]
  have h := integral_sub_left_eq_self (fun x => ⟪u, x - m⟫ * exp (-(⟪H (x - m), x - m⟫ / 2 - 0))) volume ((2 : ℝ) • m)
  have e : ∀ x : E, (2 : ℝ) • m - x - m = -(x - m) := fun x => by module
  simp only [e, inner_neg_right, map_neg, inner_neg_left, neg_neg, neg_mul, integral_neg] at h
  rw [show ∫ x, ⟪u, x - m⟫ * exp (-(⟪H (x - m), x - m⟫ / 2 - 0)) = 0 by linarith, zero_div]

/-- The second moments of the normal law `N(m, H⁻¹)`. -/
theorem gauss_second {H : E →L[ℝ] E} (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) {l : ℝ} (l0 : 0 < l) (low : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (m : E) {b u : E}
    (hb : H b = u) : ∫ x, ⟪u, x - m⟫ ^ 2 ∂gauss H m = ⟪u, b⟫ := by
  have T := InfoGauss.target (p := m) sym l0 low
  have := T.prob
  have hu := InfoGauss.pos_linear u
  have iu : Integrable (fun x => ⟪u, x⟫) (gauss H m) := (T.mem hu).integrable one_le_two
  have e : ∫ x, ⟪u, x⟫ ∂gauss H m = ⟪u, m⟫ := by
    have h := gauss_mean H m u
    simp only [inner_sub_right] at h
    have : IsProbabilityMeasure (gauss H m) := T.prob
    rw [integral_sub iu (integrable_const _), integral_const, probReal_univ, one_smul] at h
    linarith
  have c := InfoGauss.cov_linear (p := m) sym l0 low b hu
  simp only [InfoGauss.linear_deriv, integral_const, probReal_univ, one_smul, hb] at c
  rw [← c, covariance]
  change _ = ∫ x, (⟪u, x⟫ - ∫ x, ⟪u, x⟫ ∂gauss H m) * (⟪u, x⟫ - ∫ x, ⟪u, x⟫ ∂gauss H m) ∂gauss H m
  rw [e]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [inner_sub_right]; ring)

section data

variable {ι : Type u} [Fintype ι] [Nonempty ι] {g : ι → E → E} {m : E} {H : E →L[ℝ] E} {κ l ς r : ℝ} {L : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The loss of the data set satisfies the assumptions of `BigPostPot`, in a ball that may be smaller than the one of the data set. -/
theorem pot (D : Data g m H κ l ς r) (hL : ∀ x, HasGradientAt L (∑ i, g i x) x) (cv : ConvexOn ℝ univ L) :
    Pot L m H (Fintype.card ι) κ l (min r (l / (4 * κ))) (l * min r (l / (4 * κ)) / 4) := by
  have κ0 : 0 < κ := zero_lt_one.trans_le D.κ1
  refine Pot.of_convex hL cv (by exact_mod_cast Fintype.card_pos) κ0.le D.l0 (lt_min D.r0 (by have := D.l0; positivity)) ?_ D.low (fun x => ?_)
    fun x hx => D.lin x (hx.trans (min_le_left _ _))
  · calc κ * min r (l / (4 * κ)) ≤ κ * (l / (4 * κ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) κ0.le
      _ = l / 4 := by field_simp
  · calc ⟪H x, x⟫ ≤ ‖H x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ κ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (D.top x) (norm_nonneg _)
      _ = κ * ‖x‖ ^ 2 := by ring

end data

/-- **The posterior of a convex loss, with a rate.** `N` is the number of data. The posterior is a probability law with second moments. The means of all functions
`|f| ≤ 1 + N |x - m|²` under the posterior and under `N(m, (N H)⁻¹)` differ by at most `C / √N`. In particular this is a bound for the total variation distance, for
the difference of the second moments and of the covariances in units of `1 / N`, and for the distance of the posterior mean from the mode in units of `1 / √N`. The
constant `C` does not depend on `ς`, because the squares of the single gradients do not enter. -/
theorem rate (κ l r : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {ς : ℝ} {ι : Type u} [Fintype ι] [Nonempty ι] {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r →
    ∀ {L : E → ℝ}, (∀ x, HasGradientAt L (∑ i, g i x) x) → ConvexOn ℝ univ L →
      IsProbabilityMeasure (post L) ∧ MemLp (fun x => x - m) 2 (post L) ∧
      (∀ f : E → ℝ, AEStronglyMeasurable f volume → (∀ x, |f x| ≤ 1 + Fintype.card ι * ‖x - m‖ ^ 2) →
        |∫ x, f x ∂post L - ∫ x, f x ∂gauss ((Fintype.card ι : ℝ) • H) m| ≤ C / √(Fintype.card ι)) ∧
      (∀ S, MeasurableSet S → |(post L).real S - (gauss ((Fintype.card ι : ℝ) • H) m).real S| ≤ C / √(Fintype.card ι)) ∧
      (∀ I : E →L[ℝ] E, (∀ x, H (I x) = x) → ∀ u,
        |Fintype.card ι * ∫ x, ⟪u, x - m⟫ ^ 2 ∂post L - ⟪u, I u⟫| ≤ C / √(Fintype.card ι) * ‖u‖ ^ 2 ∧
        |Fintype.card ι * Var[fun x => ⟪u, x⟫; post L] - ⟪u, I u⟫| ≤ C / √(Fintype.card ι) * ‖u‖ ^ 2) ∧
      √(Fintype.card ι) * ‖∫ x, (x - m) ∂post L‖ ≤ C / √(Fintype.card ι) := by
  obtain ⟨C, C0, hC⟩ := general (E := E) κ l (min r (l / (4 * κ))) (l * min r (l / (4 * κ)) / 4)
  refine ⟨C + C ^ 2, by positivity, fun {ς ι} _ _ {g m H} D {L} hL cv => ?_⟩
  have P := pot D hL cv
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  rw [← hN] at P ⊢
  have s1 := P.s1
  have s0 : 0 < √N := zero_lt_one.trans_le s1
  have N0 : 0 < N := zero_lt_one.trans_le P.N1
  have cL := P.cont
  have iL : Integrable fun x => exp (-L x) := by
    have h := (weighted P).1.mono' (g := fun x => (1 + N * ‖x - m‖ ^ 2) * exp (-(L x - L m))) (f := fun x => exp (-(L x - L m))) (by fun_prop)
      (ae_of_all _ fun x => by
        rw [norm_eq_abs, abs_of_pos (exp_pos _)]; exact le_mul_of_one_le_left (exp_pos _).le (le_add_of_nonneg_right (by positivity)))
    refine (h.const_mul (exp (-L m))).congr (ae_of_all _ fun x => ?_)
    simp only; rw [← exp_add]; congr 1; ring
  have pr : IsProbabilityMeasure (post L) := isProbabilityMeasure_tilted iL
  have i2 : Integrable (fun x => ‖x - m‖ ^ 2) (post L) := by
    refine (integrable_tilted_iff iL _).2 ?_
    refine ((weighted P).1.const_mul (exp (-L m) / N)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    have e : exp (-(L x - L m)) = exp (L m) * exp (-L x) := by rw [← exp_add]; congr 1; ring
    have e2 : exp (-L m) * exp (L m) = 1 := by rw [← exp_add]; simp
    rw [smul_eq_mul, norm_eq_abs, abs_of_nonneg (by positivity), e]
    calc exp (-L x) * ‖x - m‖ ^ 2 = 1 / N * (N * ‖x - m‖ ^ 2) * exp (-L x) := by field_simp
      _ ≤ 1 / N * (1 + N * ‖x - m‖ ^ 2) * exp (-L x) := by gcongr; linarith
      _ = exp (-L m) / N * ((1 + N * ‖x - m‖ ^ 2) * (exp (L m) * exp (-L x))) := by linear_combination (-(1 / N * (1 + N * ‖x - m‖ ^ 2) * exp (-L x))) * e2
  have m2 : MemLp (fun x => x - m) 2 (post L) := (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 i2
  have low' : ∀ x, N * l * ‖x‖ ^ 2 ≤ ⟪(N • H) x, x⟫ := fun x => by
    rw [_root_.smul_apply, real_inner_smul_left, mul_assoc]; exact mul_le_mul_of_nonneg_left (D.low x) N0.le
  have sym' : ∀ x y, ⟪(N • H) x, y⟫ = ⟪x, (N • H) y⟫ := fun x y => by
    rw [_root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right, D.symm]
  have T := InfoGauss.target (p := m) sym' (mul_pos N0 D.l0) low'
  have key : ∀ f : E → ℝ, AEStronglyMeasurable f volume → (∀ x, |f x| ≤ 1 + N * ‖x - m‖ ^ 2) →
      |∫ x, f x ∂post L - ∫ x, f x ∂gauss (N • H) m| ≤ C / √N := fun f mf hf => hC P f mf hf
  have C1 : C / √N ≤ (C + C ^ 2) / √N := by gcongr; nlinarith
  -- linear functions
  have lin : ∀ u : E, |√N * ∫ x, ⟪u, x - m⟫ ∂post L| ≤ C / √N * ‖u‖ := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have u0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    have h := key (fun x => √N / ‖u‖ * ⟪u, x - m⟫) (by fun_prop) fun x => by
      have h1 : |⟪u, x - m⟫| ≤ ‖u‖ * ‖x - m‖ := abs_real_inner_le_norm _ _
      have h2 : |√N / ‖u‖ * ⟪u, x - m⟫| ≤ √N * ‖x - m‖ := by
        rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ u0]
        calc √N * |⟪u, x - m⟫| ≤ √N * (‖u‖ * ‖x - m‖) := by gcongr
          _ = _ := by ring
      nlinarith [P.sN, sq_nonneg (√N * ‖x - m‖ - 1), mul_nonneg s0.le (norm_nonneg (x - m))]
    rw [integral_const_mul, integral_const_mul, gauss_mean, mul_zero, sub_zero, abs_mul, abs_of_pos (by positivity : 0 < √N / ‖u‖)] at h
    rw [abs_mul, abs_of_pos s0]
    calc √N * |∫ x, ⟪u, x - m⟫ ∂post L| = √N / ‖u‖ * |∫ x, ⟪u, x - m⟫ ∂post L| * ‖u‖ := by field_simp
      _ ≤ C / √N * ‖u‖ := by gcongr
  -- squares
  have sqr : ∀ I : E →L[ℝ] E, (∀ x, H (I x) = x) → ∀ u, |N * ∫ x, ⟪u, x - m⟫ ^ 2 ∂post L - ⟪u, I u⟫| ≤ C / √N * ‖u‖ ^ 2 := fun I hI u => by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have u0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    have h := key (fun x => N / ‖u‖ ^ 2 * ⟪u, x - m⟫ ^ 2) (by fun_prop) fun x => by
      have h1 : ⟪u, x - m⟫ ^ 2 ≤ (‖u‖ * ‖x - m‖) ^ 2 := sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
      rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h1 N0.le, sq_nonneg ‖u‖]
    have hb : (N • H) (N⁻¹ • I u) = u := by
      rw [_root_.smul_apply, map_smul, hI, smul_smul, mul_inv_cancel₀ N0.ne', one_smul]
    rw [integral_const_mul, integral_const_mul, gauss_second sym' (mul_pos N0 D.l0) low' m hb, real_inner_smul_right] at h
    have e : N * ∫ x, ⟪u, x - m⟫ ^ 2 ∂post L - ⟪u, I u⟫ =
        (N / ‖u‖ ^ 2 * ∫ x, ⟪u, x - m⟫ ^ 2 ∂post L - N / ‖u‖ ^ 2 * (N⁻¹ * ⟪u, I u⟫)) * ‖u‖ ^ 2 := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < ‖u‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  refine ⟨pr, m2, fun f mf hf => (key f mf hf).trans C1, fun S hS => ?_, fun I hI u => ⟨(sqr I hI u).trans (by gcongr), ?_⟩, ?_⟩
  · have h := key (S.indicator 1) ((stronglyMeasurable_one.indicator hS).aestronglyMeasurable) fun x => by
      have h1 : |S.indicator (1 : E → ℝ) x| ≤ 1 := by
        by_cases hx : x ∈ S <;> simp [hx]
      exact h1.trans (le_add_of_nonneg_right (by positivity))
    rw [integral_indicator_one hS, integral_indicator_one hS] at h
    exact h.trans C1
  · have iu : MemLp (fun x => ⟪u, x - m⟫) 2 (post L) := m2.const_inner u
    have e1 : Var[fun x => ⟪u, x⟫; post L] = Var[fun x => ⟪u, x - m⟫; post L] := by
      have e : (fun x : E => ⟪u, x - m⟫) = fun x => ⟪u, x⟫ - ⟪u, m⟫ := funext fun x => inner_sub_right _ _ _
      rw [e, variance_sub_const (by fun_prop)]
    have e2 : Var[fun x => ⟪u, x - m⟫; post L] = ∫ x, ⟪u, x - m⟫ ^ 2 ∂post L - (∫ x, ⟪u, x - m⟫ ∂post L) ^ 2 := by
      rw [variance_eq_sub iu]; rfl
    have h1 := sqr I hI u
    have h2 : N * (∫ x, ⟪u, x - m⟫ ∂post L) ^ 2 ≤ C ^ 2 / √N * ‖u‖ ^ 2 := by
      have h3 : (√N * ∫ x, ⟪u, x - m⟫ ∂post L) ^ 2 ≤ (C / √N * ‖u‖) ^ 2 := sq_le_sq' (neg_le_of_abs_le (lin u)) (le_of_abs_le (lin u))
      have h4 : (C / √N * ‖u‖) ^ 2 ≤ C ^ 2 / √N * ‖u‖ ^ 2 := by
        rw [mul_pow, div_pow]
        gcongr
        exact le_self_pow₀ s1 (by norm_num)
      calc N * (∫ x, ⟪u, x - m⟫ ∂post L) ^ 2 = (√N * ∫ x, ⟪u, x - m⟫ ∂post L) ^ 2 := by rw [mul_pow, sq_sqrt N0.le]
        _ ≤ _ := h3.trans h4
    have h5 : 0 ≤ N * (∫ x, ⟪u, x - m⟫ ∂post L) ^ 2 := by positivity
    rw [e1, e2, mul_sub, abs_le]
    have h6 := abs_le.1 h1
    have h7 : (C + C ^ 2) / √N * ‖u‖ ^ 2 = C / √N * ‖u‖ ^ 2 + C ^ 2 / √N * ‖u‖ ^ 2 := by ring
    have h8 : 0 ≤ C ^ 2 / √N * ‖u‖ ^ 2 := by positivity
    constructor <;> linarith [h6.1, h6.2]
  · obtain ⟨v, hv⟩ : ∃ v, v = ∫ x, (x - m) ∂post L := ⟨_, rfl⟩
    have h := lin v
    rw [integral_inner (m2.integrable one_le_two), ← hv, real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)] at h
    rw [← hv]
    refine le_trans ?_ C1
    rcases eq_or_ne v 0 with h0 | h0
    · rw [h0, norm_zero, mul_zero]; positivity
    · have v0 : 0 < ‖v‖ := norm_pos_iff.2 h0
      have : (√N * ‖v‖) * ‖v‖ ≤ C / √N * ‖v‖ := by calc _ = √N * ‖v‖ ^ 2 := by ring
                                                      _ ≤ _ := h
      exact le_of_mul_le_mul_right this v0

/-- **The posterior of a convex loss.** For every accuracy `ε` and all data sets with at least `N₀` data that satisfy `Data` with the same constants, the posterior is
within `ε` of `N(m, (N H)⁻¹)` in total variation, its second moments around the mode and its covariance are within `ε` of `(N H)⁻¹` in units of `1 / N`, and the
distance of its mean from the mode is at most `ε / √N`. -/
theorem posterior (κ l ς r : ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∃ N₀ : ℕ, ∀ {ι : Type u} [Fintype ι] [Nonempty ι], N₀ ≤ Fintype.card ι →
    ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ {L : E → ℝ}, (∀ x, HasGradientAt L (∑ i, g i x) x) → ConvexOn ℝ univ L →
      IsProbabilityMeasure (post L) ∧ MemLp (fun x => x - m) 2 (post L) ∧
      (∀ S, MeasurableSet S → |(post L).real S - (gauss ((Fintype.card ι : ℝ) • H) m).real S| ≤ ε) ∧
      (∀ I : E →L[ℝ] E, (∀ x, H (I x) = x) → ∀ u, |Fintype.card ι * ∫ x, ⟪u, x - m⟫ ^ 2 ∂post L - ⟪u, I u⟫| ≤ ε * ‖u‖ ^ 2 ∧
        |Fintype.card ι * Var[fun x => ⟪u, x⟫; post L] - ⟪u, I u⟫| ≤ ε * ‖u‖ ^ 2) ∧
      √(Fintype.card ι) * ‖∫ x, (x - m) ∂post L‖ ≤ ε := by
  obtain ⟨C, C0, hC⟩ := rate.{u} (E := E) κ l r
  refine ⟨⌈(C / ε) ^ 2⌉₊, fun {ι} _ _ hN {g m H} D {L} hL cv => ?_⟩
  obtain ⟨pr, m2, -, h1, h2, h3⟩ := hC D hL cv
  have s0 : 0 < √(Fintype.card ι : ℝ) := sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  have hs : C / √(Fintype.card ι) ≤ ε := by
    rw [div_le_iff₀ s0, mul_comm, ← div_le_iff₀ ε0]
    exact le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hN))
  exact ⟨pr, m2, fun S hS => (h1 S hS).trans hs, fun I hI u => ⟨((h2 I hI u).1).trans (by gcongr), ((h2 I hI u).2).trans (by gcongr)⟩, h3.trans hs⟩

end RTS.BigPost
