import RTS.Directional.StepRule.TwoHalvesDamping

/-!
# The step rule of the algorithm in measured quantities (paper: `thm:step-rule`, `alg:directional`)

The algorithm computes two numbers at every step: the largest eigenvalue of the mean of its two half estimates (`s b`), and the largest
eigenvalue of each half estimate (`t β`). If `s` averages at most `0.4`, and the excess of `t` over the cut `3/2` averages at most
`0.41 tanh (γ h / 2)`, then every posterior variance on a Gaussian target is between `0.841` and `1.146` times its true value. No moment of
the scores enters.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.DampCov RTS.DampLimit RTS.NoiseLimit
open scoped RealInnerProductSpace

namespace RTS.AlgoRule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ : ℝ}

/-- `(1 - e^(-γ h)) / (1 + e^(-γ h)) = tanh (γ h / 2)`. -/
theorem tanh_eq (a : ℝ) : (1 - exp (-a)) / (1 + exp (-a)) = tanh (a / 2) := by
  have e : exp (-a) = exp (-(a / 2)) * exp (-(a / 2)) := by rw [← exp_add]; ring_nf
  have p : exp (a / 2) * exp (-(a / 2)) = 1 := by rw [← exp_add]; simp
  have q := exp_pos (a / 2)
  have r := exp_pos (-(a / 2))
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, e, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-(exp (-(a / 2))) : ℝ) * p

/-- **The step rule.** -/
theorem rule (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) {s : (J → ι) × (J → ι) → ℝ} {t : (J → ι) → ℝ}
    (hs : ∀ b x, ⟪pool (fun β : J → ι => Rb ξ h β) b x, x⟫ ≤ s b * ‖x‖ ^ 2) (ht : ∀ β x, ⟪Rb ξ h β x, x⟫ ≤ t β * ‖x‖ ^ 2)
    (r1 : ∑ b, pp (pr w) b * s b ≤ 0.4) (r2 : ∑ β : J → ι, pr w β * max (t β - 3 / 2) 0 ≤ 0.41 * tanh (γ * h / 2)) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.841 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤ 1.146 * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law2 J w ξ (3 / 2) H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ := by
  have hz : ∀ e, ⟪(h ^ 2 / (2 * Fintype.card J) : ℝ) • Cv w ξ e, e⟫ ≤ 0.4 * ‖e‖ ^ 2 := fun e => by
    have T := half_batch (h := h) w0 w1 hξ hN
    have a : ∑ b, pp (pr w) b * ⟪pool (fun β : J → ι => Rb ξ h β) b e, e⟫ = ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ := by
      have k : ∀ b : (J → ι) × (J → ι), pp (pr w) b * ⟪pool (fun β : J → ι => Rb ξ h β) b e, e⟫ =
          1 / 2 * (pr w b.2 * (pr w b.1 * ⟪Rb ξ h b.1 e, e⟫)) + 1 / 2 * (pr w b.1 * (pr w b.2 * ⟪Rb ξ h b.2 e, e⟫)) :=
        fun b => by rw [pool_form, pp]; ring
      simp only [k, sum_add_distrib, ← mul_sum, Fintype.sum_prod_type]
      rw [sum_comm]
      simp only [← mul_sum, ← sum_mul, T.p1, one_mul]; ring
    rw [← half_cov w0 w1 hξ hN, ← a]
    calc _ ≤ ∑ b, pp (pr w) b * (s b * ‖e‖ ^ 2) :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hs b e) (mul_nonneg (pr_nonneg w0 b.1) (pr_nonneg w0 b.2))
      _ = (∑ b, pp (pr w) b * s b) * ‖e‖ ^ 2 := by rw [sum_mul]; exact sum_congr rfl fun b _ => by ring
      _ ≤ _ := by gcongr
  obtain ⟨I, hI, Γ, h1, h2⟩ := algo2_limit (m := m) w0 w1 hξ hN sH posH h0 hγ hH hz (l := fun β => max (t β - 3 / 2) 0)
    (fun β => le_max_right _ _) fun β x => (ht β x).trans (by
      have := le_max_left (t β - 3 / 2) 0
      gcongr; linarith)
  refine ⟨I, hI, Γ, fun y => ⟨(h1 y).1, (h1 y).2.trans (mul_le_mul_of_nonneg_right (max_le le_rfl ?_) (inv_form posH hI y))⟩, h2⟩
  have c1 : exp (-γ * h) < 1 := by rw [exp_lt_one_iff]; nlinarith
  have c0 := exp_pos (-γ * h)
  have e : tanh (γ * h / 2) = (1 - exp (-γ * h)) / (1 + exp (-γ * h)) := by rw [← tanh_eq, neg_mul]
  rw [e] at r2
  generalize exp (-γ * h) = c at c0 c1 r2 ⊢
  have d : 0 < 1 - c := by linarith
  calc 1 + 0.354 * (∑ β : J → ι, pr w β * max (t β - 3 / 2) 0) * ((1 + c) / (1 - c))
      ≤ 1 + 0.354 * (0.41 * ((1 - c) / (1 + c))) * ((1 + c) / (1 - c)) := by gcongr
    _ = 1 + 0.354 * 0.41 := by field_simp
    _ ≤ 1.146 := by norm_num

end RTS.AlgoRule
