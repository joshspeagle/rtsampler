import RTS.Langevin.CoordinateTimes.FixedLagCovariances

/-!
# The one-step comparison with the limit map, uniformly in the refresh (paper: `thm:observable-times`(i))

`close_unif` is `NoisyStep.planar_close` with one constant for all refresh levels `T'` in `[0, T + 1/2]`. It allows to compare a chain with
the limit map at its own refresh level `ν² D`, so that the drift at the scale of the fluctuations needs no rate for `ν² D → T`.
-/

open Real
open scoped RealInnerProductSpace

namespace RTS.ObsUnif

open Sampler LyapunovStep PlanarStep NoisyStep StepNoise

/-- `PlanarStep.refr_lip` with one constant for all levels. -/
theorem refr_unif (M T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ T', 0 ≤ T' → T' ≤ T + 1 → ∀ Q Q' q a b τ : ℝ, |Q| ≤ M → |Q'| ≤ M →
    |q| ≤ M → |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → 0 ≤ τ → τ ≤ T + 1 →
      |refr Q q a b τ - Q' / √(1 + T')| ≤ C * (|Q - Q'| + |a| + |b| + |τ - T'|) := by
  let K : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := Set.Icc (-M) M ×ˢ Set.Icc (-M) M ×ˢ
    Set.Icc (-(1 / 2)) (1 / 2) ×ˢ Set.Icc (-(1 / 2)) (1 / 2) ×ˢ Set.Icc 0 (T + 1)
  have hc : ContDiffOn ℝ 1 (fun v : ℝ × ℝ × ℝ × ℝ × ℝ =>
      refr v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) K := by
    rintro v ⟨-, -, ha, -, hτ⟩
    have : 0 < 1 + v.2.2.1 := by linarith [ha.1]
    have : 0 < (1 + v.2.2.1) ^ 2 + v.2.2.2.1 ^ 2 + v.2.2.2.2 := by
      have := hτ.1; positivity
    refine ContDiffAt.contDiffWithinAt ?_
    refine ContDiffAt.div (by fun_prop) ?_ (sqrt_pos.mpr this).ne'
    exact ContDiffAt.sqrt (by fun_prop) this.ne'
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)))
  have hV : Convex ℝ K := (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod
    ((convex_Icc _ _).prod (convex_Icc _ _))))
  obtain ⟨C, hC⟩ := hc.exists_lipschitzOnWith one_ne_zero hV hK
  refine ⟨C, C.2, fun T' hT' hT1 Q Q' q a b τ hQ hQ' hq ha hb hτ0 hτ => ?_⟩
  rw [abs_le] at hQ hQ' hq ha hb
  have := hC.dist_le_mul (Q, q, a, b, τ) ⟨hQ, hq, ha, hb, ⟨hτ0, hτ⟩⟩
    (Q', q, 0, 0, T') ⟨hQ', hq, by norm_num, by norm_num, ⟨hT', hT1⟩⟩
  rw [dist_eq] at this
  have e : refr Q' q 0 0 T' = Q' / √(1 + T') := by simp [refr]
  simp only [e] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ C.2)
  simp only [Prod.dist_eq, dist_self, dist_eq, sub_zero]
  have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg (τ - T'); have := abs_nonneg (Q - Q')
  refine max_le (by linarith) (max_le (by positivity) (max_le (by linarith) (max_le (by linarith)
    (by linarith))))

set_option maxHeartbeats 1000000 in
/-- **One constant for all refresh levels near `T`.** -/
theorem close_unif {h σ T M : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ T', 0 ≤ T' → T' ≤ T + 1 / 2 → Close h σ T' M C := by
  obtain ⟨C1, p1, L1⟩ := eD_lip h0 hσ (M + h)
  obtain ⟨B, B0, hB⟩ := eD_bdd h0 hσ (M + h)
  obtain ⟨C2, p2, L2⟩ := refr_unif (M + B + 2 * h) T
  obtain ⟨G, hG⟩ : ∃ G, G = (M + h) ^ 2 + (M + h) ^ 2 + h * B + h ^ 2 + (M + h) + (B + h) :=
    ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  refine ⟨h * C1 + C2 * (C1 + 1) + 2 * G, by positivity, fun T' hT hT1 => ?_⟩
  intro R Q a b τ κ a' b' τ' e q₁ R₁ Q₁ hQ hR hτ' he her hR1 hQ1 hQR hqR
  have Qa := abs_le.mp (abs_le_of_sq_le_sq (hQ.trans hR) hM)
  have hr : rr h R Q ≤ (M + h / 2) ^ 2 := by
    rw [rr]; nlinarith [mul_le_mul_of_nonneg_left Qa.2 h0.le]
  have hea := abs_le_of_sq_le_sq (her.trans hr) (by positivity)
  have ea := abs_le.mp hea
  have hR1' : R₁ ≤ (M + h) ^ 2 := by
    rw [hR1]; nlinarith [mul_le_mul_of_nonneg_left ea.2 h0.le]
  have Q1a := abs_le_of_sq_le_sq (hQR.trans hR1') (by positivity)
  have q1a := abs_le_of_sq_le_sq (hqR.trans hR1') (by positivity)
  have hm : 0 ≤ R - Q ^ 2 := by linarith
  have pa : |pp h Q| ≤ M + h := by rw [pp, abs_le]; constructor <;> linarith [Qa.1, Qa.2]
  have qa : |√(R - Q ^ 2)| ≤ M + h := by
    rw [abs_of_nonneg (sqrt_nonneg _), sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg Q, mul_nonneg hM h0.le]
  have hE := eD_limit h0 hσ hm
  obtain ⟨e₀, he0⟩ : ∃ e₀, e₀ = ee h (σ ^ 2 * h ^ 2) R Q := ⟨_, rfl⟩
  have e0B : |e₀| ≤ B := by rw [he0, ← hE]; exact hB _ _ pa qa
  have f1 : (Fl h σ T' (R, Q)).1 = rr h R Q + h * e₀ + h ^ 2 / 4 := by simp only [Fl, F1, he0]
  have f2 : (Fl h σ T' (R, Q)).2 = (e₀ + h / 2) / √(1 + T') := by simp only [Fl, F2, he0]; ring
  rw [f1, f2]
  obtain ⟨S, hS⟩ : ∃ S, S = |a| + |b| + |τ - 1| + |κ - 1| + |a'| + |b'| + |τ' - T'| := ⟨_, rfl⟩
  rw [← hS]
  have n1 := abs_nonneg a; have n2 := abs_nonneg b; have n3 := abs_nonneg (τ - 1)
  have n4 := abs_nonneg (κ - 1); have n5 := abs_nonneg a'; have n6 := abs_nonneg b'
  have n7 := abs_nonneg (τ' - T')
  rcases le_or_gt S (1 / 2) with hs | hs
  · have l1 : |e - e₀| ≤ C1 * S := by
      rw [he, he0, ← hE]
      exact (L1 _ _ a b τ κ pa qa (by linarith) (by linarith) (by linarith) (by linarith)).trans
        (by gcongr; linarith)
    have τ1 : τ' ≤ T + 1 := by linarith [le_abs_self (τ' - T')]
    have l2 := L2 T' hT (by linarith) (e + h / 2) (e₀ + h / 2) q₁ a' b' τ'
      ((abs_add_le _ _).trans (by rw [abs_of_pos (half_pos h0)]; linarith))
      ((abs_add_le _ _).trans (by rw [abs_of_pos (half_pos h0)]; linarith))
      (by linarith) (by linarith) (by linarith) hτ' τ1
    rw [← hQ1, show e + h / 2 - (e₀ + h / 2) = e - e₀ by ring] at l2
    have l3 : |R₁ - (rr h R Q + h * e₀ + h ^ 2 / 4)| = h * |e - e₀| := by
      rw [hR1, show rr h R Q + h * e + h ^ 2 / 4 - (rr h R Q + h * e₀ + h ^ 2 / 4) =
        h * (e - e₀) by ring, abs_mul, abs_of_pos h0]
    have l4 : C2 * (|e - e₀| + |a'| + |b'| + |τ' - T'|) ≤ C2 * ((C1 + 1) * S) := by
      gcongr; linarith
    have l5 := mul_le_mul_of_nonneg_left l1 h0.le
    have : 0 ≤ 2 * G * S := by rw [hS]; positivity
    rw [l3]; linarith
  · have R1n : 0 ≤ R₁ := (sq_nonneg _).trans hQR
    have rn : 0 ≤ rr h R Q := (sq_nonneg _).trans her
    have e0' := abs_le.mp e0B
    have s1 : 1 ≤ √(1 + T') := one_le_sqrt.mpr (by linarith)
    have c1 : |R₁ - (rr h R Q + h * e₀ + h ^ 2 / 4)| ≤
        (M + h) ^ 2 + (M + h) ^ 2 + h * B + h ^ 2 := by
      have := mul_le_mul_of_nonneg_left e0'.1 h0.le
      have := mul_le_mul_of_nonneg_left e0'.2 h0.le
      have : (M + h / 2) ^ 2 ≤ (M + h) ^ 2 := by gcongr; linarith
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg h]
    have c2 : |Q₁ - (e₀ + h / 2) / √(1 + T')| ≤ (M + h) + (B + h) := by
      refine (abs_sub _ _).trans (add_le_add Q1a ?_)
      rw [abs_div, abs_of_pos (by linarith : 0 < √(1 + T')), div_le_iff₀ (by linarith)]
      have : |e₀ + h / 2| ≤ B + h :=
        (abs_add_le _ _).trans (by rw [abs_of_pos (half_pos h0)]; linarith)
      nlinarith
    have : G ≤ 2 * G * S := by nlinarith
    have : 0 ≤ (h * C1 + C2 * (C1 + 1)) * S := by rw [hS]; positivity
    linarith

/-- The limit maps of two refresh levels differ by a multiple of the velocity component. -/
theorem Fl_dist {h σ T T' : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T') (z : ℝ × ℝ) :
    dist (Fl h σ T' z) (Fl h σ T z) ≤ |T' - T| * |(Fl h σ T z).2| := by
  obtain ⟨q, hq⟩ : ∃ q, q = ee h (σ ^ 2 * h ^ 2) z.1 z.2 + h / 2 := ⟨_, rfl⟩
  have f2 : ∀ T, (Fl h σ T z).2 = q / √(1 + T) := fun T => by simp only [Fl, F2, hq]; ring
  have s1 : 1 ≤ √(1 + T) := one_le_sqrt.mpr (by linarith)
  have s2 : 1 ≤ √(1 + T') := one_le_sqrt.mpr (by linarith)
  have q1 : √(1 + T) ^ 2 = 1 + T := sq_sqrt (by linarith)
  have q2 : √(1 + T') ^ 2 = 1 + T' := sq_sqrt (by linarith)
  have e : (Fl h σ T' z).2 - (Fl h σ T z).2 = (T - T') / (√(1 + T') * (√(1 + T) + √(1 + T'))) * (Fl h σ T z).2 := by
    rw [f2, f2]
    have a : T - T' = (√(1 + T) - √(1 + T')) * (√(1 + T) + √(1 + T')) := by linear_combination q2 - q1
    rw [a]
    have b1 : √(1 + T) ≠ 0 := by positivity
    have b2 : √(1 + T') ≠ 0 := by positivity
    have b3 : √(1 + T) + √(1 + T') ≠ 0 := by positivity
    field_simp
  rw [Prod.dist_eq]
  refine max_le (le_of_eq_of_le (dist_self _) (by positivity)) ?_
  rw [Real.dist_eq, e, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_div, abs_sub_comm]
  refine div_le_self (abs_nonneg _) ?_
  rw [abs_of_pos (by positivity)]
  nlinarith

end RTS.ObsUnif
