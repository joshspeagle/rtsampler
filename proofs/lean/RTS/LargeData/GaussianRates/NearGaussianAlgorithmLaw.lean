import RTS.LargeData.GaussianRates.NearGaussianExplicit
import RTS.LargeData.GaussianRates.NearGaussianExistence

/-!
# The algorithm near a Gaussian target has a stationary law (paper: `prop:near-gauss`, `alg:directional`)

`exists_alg` applies `GsrDrift.exists_law` to the algorithm. The potential satisfies `U(y) ≤ -s(y)·(y - m)`, which holds when it is convex, and the score is
within the factor `ε < 1` of the linear one. No step rule and no smallness of the change of the errors is needed. `GsrRule.near_gauss` bounds the second
moments of the law.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrExist

open BatchVar CutSharp DampCov NoiseLimit RandomStep RateBatch RateAlgo RateEnergy RateCut GsrWork GsrDrift GsrRule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : E → ℝ} {s : E → E} {H : E →L[ℝ] E} {m : E} {M h c : ℝ}

/-- A score that is close to a linear one gives a lower bound of the potential. -/
theorem pot_low (P : Pot U s H m M h c) {l ε : ℝ} (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (ε1 : ε < 1)
    (score : ∀ y, ‖s y + H (y - m)‖ ≤ ε * ‖H (y - m)‖) (y : E) : ((1 - ε) * l) ^ 2 / (2 * M) * ‖y - m‖ ^ 2 ≤ U y := by
  have a : l * ‖y - m‖ ≤ ‖H (y - m)‖ := by
    rcases eq_or_ne (y - m) 0 with e | e
    · simp [e]
    · have p := norm_pos_iff.mpr e
      have := (hl (y - m)).trans (real_inner_le_norm _ _)
      refine le_of_mul_le_mul_right ?_ p
      linarith
  have b : ‖H (y - m)‖ ≤ ‖s y + H (y - m)‖ + ‖s y‖ := by
    have := norm_sub_le (s y + H (y - m)) (s y)
    rwa [add_sub_cancel_left] at this
  have d : (1 - ε) * l * ‖y - m‖ ≤ ‖s y‖ := by
    have k := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ε1.le)
    linarith [score y]
  have e0 : 0 ≤ (1 - ε) * l * ‖y - m‖ := by have := sub_nonneg.mpr ε1.le; positivity
  have f := (pow_le_pow_left₀ e0 d 2).trans (P.score_sq y)
  have M0 := P.M0
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E}
variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- **The algorithm has a stationary law with finite second moments.** The errors of the scores are bounded and may depend on the position. -/
theorem exists_alg (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ y, ∑ i, w i • ξ i y = 0) (hN : 2 ≤ Fintype.card J) {l γ ε n₀ : ℝ}
    (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ) (hc : c = exp (-γ * h)) (c2 : 1 / 2 ≤ c) (P : Pot U s H m M h c)
    (cs : Continuous s) (cξ : ∀ i, Continuous (ξ i)) (hn : ∀ i y, ‖ξ i y‖ ≤ n₀) (ε1 : ε < 1) (score : ∀ y, ‖s y + H (y - m)‖ ≤ ε * ‖H (y - m)‖)
    (cv : ∀ y, U y ≤ -⟪s y, y - m⟫) : ∃ μ : Measure (E × E), Fin2 m μ ∧ Pa ν s ξ h γ ∘ₘ μ = μ := by
  have c1 : c < 1 := by rw [hc, exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
  have hσ : √(1 - exp (-2 * γ * h)) ^ 2 = 1 - c ^ 2 := by
    have e : exp (-2 * γ * h) = c ^ 2 := by rw [hc, sq, ← exp_add]; congr 1; ring
    rw [e]; exact Real.sq_sqrt (by nlinarith)
  have T := halves (J := J) w0 w1 m0 hN
  have q0 : 0 < ((1 - ε) * l) ^ 2 / (2 * M) := by
    have := sub_pos.mpr ε1
    have := P.M0
    positivity
  obtain ⟨μ, f2, inv⟩ := exists_law (ν := ν) (σ := √(1 - exp (-2 * γ * h))) (n := nb ξ) (K := Kb ξ h) (n₁ := h * n₀) P c2 c1 hσ h0 cs
    (fun b => ((av_cont cξ b.1).add (av_cont cξ b.2)).const_smul (1 / 2 : ℝ)) (fun b => Kx_cont T (by norm_num) (fun a => Rb_cont cξ a) h b)
    (fun b y v => by
      have a := (firm_alg w0 w1 m0 hN h b y v).trans (real_inner_le_norm _ _)
      rcases eq_or_ne ‖Kb ξ h b y v‖ 0 with e | e
      · rw [e]; exact norm_nonneg v
      · have p := lt_of_le_of_ne (norm_nonneg _) (Ne.symm e)
        refine le_of_mul_le_mul_left ?_ p
        linarith)
    (fun b y => by rw [norm_smul, norm_eq_abs, abs_of_pos h0]; gcongr; exact nb_le hN hn b y) q0 (pot_low P l0 hl ε1 score) cv
  refine ⟨μ, f2, ?_⟩
  rw [Pa, step_eq hN]
  rw [hc] at inv
  exact inv

end RTS.GsrExist
