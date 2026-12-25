import RTS.LargeData.Window.ReferenceNoiseRate
import RTS.Dynamics.PolarGaussian.GaussianDirectionMoments
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# The warm-up at a point near the mode: the size of the estimates and the start (paper: `thm:large-data`)

The warm-up computes the estimates of the covariance of the noise from batches at the start `q₀`. For `N` data their largest eigenvalues are at most `M N²`, and the mean of the largest eigenvalue
is at least `σ N²`, with constants `M` and `σ` that come before the data set. So the largest step of the rule for many data is of the order `1 / N`.

* `top_big`, `both_big`: the upper bounds for one half and for the mean of the two halves.
* `both_mean`: the lower bound of the mean.
* `start_mom`: the start at `q₀` with a standard normal velocity has bounded fourth moments in the units of the posterior.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigWarmData

open BigDefs BigDataBall BigDataGap BigWinNoise CutSharp BatchVar AlgoTwo HalvesRule
open ChainStep (mid)

section size

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {g : ι → E → E} {m q₀ : E} {H : E →L[ℝ] E} {κ l ς r ρ : ℝ}

/-- The largest eigenvalue of the estimate from one half. -/
theorem top_big (hN : 2 ≤ Fintype.card J) (D : Data g m H κ l ς r) (hq : ‖q₀ - m‖ ≤ r) (β : J → ι) :
    top (fun i => err g i q₀) β ≤ 2 * (κ * (1 + r)) ^ 2 * (Fintype.card ι : ℝ) ^ 2 := by
  have a := top_le (h := 1) (B := 2 * Fintype.card ι * (κ * (1 + r))) (ξ := fun i => err g i q₀) hN (fun i => by rw [abs_one, one_mul]; exact err_le D i hq) β
  rw [one_pow, one_mul] at a
  refine a.trans (le_of_eq (by ring))

/-- The largest eigenvalue of the mean of the estimates from the two halves. -/
theorem both_big (hN : 2 ≤ Fintype.card J) (D : Data g m H κ l ς r) (hq : ‖q₀ - m‖ ≤ r) (b : (J → ι) × (J → ι)) :
    both (fun i => err g i q₀) b ≤ 2 * (κ * (1 + r)) ^ 2 * (Fintype.card ι : ℝ) ^ 2 := by
  have hn : ∀ i, |(1 : ℝ)| * ‖err g i q₀‖ ≤ 2 * Fintype.card ι * (κ * (1 + r)) := fun i => by rw [abs_one, one_mul]; exact err_le D i hq
  refine CostRule.lmax_le_of (fun x y => ?_) (by positivity) fun x => ?_
  · change ⟪(1 / 2 : ℝ) • (Rb (fun i => err g i q₀) 1 b.1 x + Rb (fun i => err g i q₀) 1 b.2 x), y⟫ =
      ⟪x, (1 / 2 : ℝ) • (Rb (fun i => err g i q₀) 1 b.1 y + Rb (fun i => err g i q₀) 1 b.2 y)⟫
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, Rb_sym, Rb_sym]
  · rw [pool_form]
    have a1 := half_le hN hn b.1 x
    have a2 := half_le hN hn b.2 x
    have e : (2 * Fintype.card ι * (κ * (1 + r))) ^ 2 / 2 * ‖x‖ ^ 2 = 2 * (κ * (1 + r)) ^ 2 * (Fintype.card ι : ℝ) ^ 2 * ‖x‖ ^ 2 := by ring
    rw [e] at a1 a2
    linarith

/-- **The mean of the largest eigenvalue** is of the order `N²`. -/
theorem both_mean [Nontrivial E] (hN : 2 ≤ Fintype.card J) (D : Data g m H κ l ς r) (card0 : 0 < Fintype.card ι) (ρr : ρ ≤ r) (ρς : 16 * (κ * ρ) ^ 2 ≤ ς)
    (hq : ‖q₀ - m‖ ≤ ρ) : ς / (8 * Fintype.card J) * (Fintype.card ι : ℝ) ^ 2 ≤
      ∑ b : (J → ι) × (J → ι), pp (pr (unif ι)) b * both (fun i => err g i q₀) b := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have w0 := unif_nonneg (ι := ι)
  have w1 := unif_sum (ι := ι) card0
  have hξ := err_mean card0 g q₀
  have a := (half_batch (J := J) (h := 1) w0 w1 hξ hN).rule_mean le_rfl e
  rw [half_cov w0 w1 hξ hN, real_inner_smul_left, Cv_form, he, one_pow, mul_one] at a
  refine le_trans ?_ a
  have b := err_low D card0 ρr ρς hq e
  rw [he, one_pow, mul_one] at b
  have J0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast (show 0 < Fintype.card J by omega)
  calc ς / (8 * Fintype.card J) * (Fintype.card ι : ℝ) ^ 2 = 1 / (2 * Fintype.card J) * ((Fintype.card ι : ℝ) ^ 2 * (ς / 4)) := by field_simp; ring
    _ ≤ _ := by gcongr

end size

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The start of the run after the warm-up.** The position is `q₀` and the velocity is standard normal. -/
theorem start_mom {N h β₁ C₀ : ℝ} (N1 : 1 ≤ N) (h0 : 0 ≤ h) (h2 : N * h ≤ β₁) {q₀ m : E} (hq : √N * ‖q₀ - m‖ ≤ C₀) :
    ∫⁻ z, ENNReal.ofReal ((√N * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂((dirac q₀).prod (stdGaussian E)) ≤
      ENNReal.ofReal (8 * C₀ ^ 4 + (β₁ ^ 4 / 2 + 1) * (Module.finrank ℝ E * (Module.finrank ℝ E + 2))) := by
  have N0 : 0 ≤ N := by linarith
  have i4 := ChiMoments.integrable_norm (E := E) 4
  have pt : ∀ v : E, (√N * ‖mid h (q₀, v) - m‖) ^ 4 + ‖v‖ ^ 4 ≤ 8 * C₀ ^ 4 + (β₁ ^ 4 / 2 + 1) * ‖v‖ ^ 4 := fun v => by
    have a : √N * ‖mid h (q₀, v) - m‖ ≤ C₀ + β₁ / 2 * ‖v‖ := by
      have e : mid h (q₀, v) - m = (q₀ - m) + (h / 2) • v := by unfold mid; abel
      have s : √N * h ≤ β₁ := le_trans (mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨N0, by nlinarith⟩) h0) h2
      have n : ‖(h / 2) • v‖ = h / 2 * ‖v‖ := by rw [norm_smul, norm_eq_abs, abs_of_nonneg (by positivity)]
      calc √N * ‖mid h (q₀, v) - m‖ ≤ √N * (‖q₀ - m‖ + h / 2 * ‖v‖) := by rw [e, ← n]; gcongr; exact norm_add_le _ _
        _ = √N * ‖q₀ - m‖ + √N * h / 2 * ‖v‖ := by ring
        _ ≤ _ := by gcongr
    have b : (C₀ + β₁ / 2 * ‖v‖) ^ 4 ≤ 8 * (C₀ ^ 4 + (β₁ / 2 * ‖v‖) ^ 4) := by
      nlinarith [sq_nonneg (C₀ - β₁ / 2 * ‖v‖), sq_nonneg (C₀ + β₁ / 2 * ‖v‖), sq_nonneg (C₀ ^ 2 - (β₁ / 2 * ‖v‖) ^ 2), mul_nonneg (sq_nonneg (C₀ - β₁ / 2 * ‖v‖)) (sq_nonneg (C₀ + β₁ / 2 * ‖v‖)),
        mul_nonneg (sq_nonneg (C₀ - β₁ / 2 * ‖v‖)) (sq_nonneg (C₀ - β₁ / 2 * ‖v‖)), mul_nonneg (sq_nonneg (C₀ - β₁ / 2 * ‖v‖)) (add_nonneg (sq_nonneg C₀) (sq_nonneg (β₁ / 2 * ‖v‖)))]
    have c : (√N * ‖mid h (q₀, v) - m‖) ^ 4 ≤ (C₀ + β₁ / 2 * ‖v‖) ^ 4 := pow_le_pow_left₀ (by positivity) a 4
    have d : 8 * (C₀ ^ 4 + (β₁ / 2 * ‖v‖) ^ 4) = 8 * C₀ ^ 4 + β₁ ^ 4 / 2 * ‖v‖ ^ 4 := by ring
    linarith
  rw [dirac_prod, lintegral_map (by unfold mid; fun_prop) (by fun_prop)]
  have i : Integrable (fun v : E => 8 * C₀ ^ 4 + (β₁ ^ 4 / 2 + 1) * ‖v‖ ^ 4) (stdGaussian E) := (integrable_const _).add (i4.const_mul _)
  calc _ ≤ ∫⁻ v : E, ENNReal.ofReal (8 * C₀ ^ 4 + (β₁ ^ 4 / 2 + 1) * ‖v‖ ^ 4) ∂stdGaussian E := lintegral_mono fun v => ENNReal.ofReal_le_ofReal (pt v)
    _ = ENNReal.ofReal (∫ v : E, (8 * C₀ ^ 4 + (β₁ ^ 4 / 2 + 1) * ‖v‖ ^ 4) ∂stdGaussian E) :=
        (ofReal_integral_eq_lintegral_ofReal i (.of_forall fun v => by positivity)).symm
    _ = _ := by rw [integral_add (integrable_const _) (i4.const_mul _), integral_const, integral_const_mul, probReal_univ, one_smul, SphereMoments.norm_moments.2]

end RTS.BigWarmData
