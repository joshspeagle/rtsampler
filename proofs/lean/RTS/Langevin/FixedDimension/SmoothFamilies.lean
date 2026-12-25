import RTS.Bias.AveragedStep.TaylorChains
/-!
# Uniform estimates for smooth functions of a step size, a state and a noise (part of `res:finiteD`(i))

`F (h, p, η)` with `F (0, p, 0) = 0` and a vanishing `η`-derivative at `(0, p, 0)` is of size `h + |η|²`, with matching Lipschitz
bounds in the state and in the noise (`small`, `small_lip`). `lin` is the linear approximation at a third point.
-/
open Real

namespace RTS.FinDSmooth
open AvgTaylor

section ball
variable {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A `C¹` map is bounded and Lipschitz on balls. -/
theorem c1_ball {G : Z → V} (hG : ContDiff ℝ 1 G) (R : ℝ) : ∃ B, 0 ≤ B ∧ (∀ z, ‖z‖ ≤ R → ‖G z‖ ≤ B) ∧
    ∀ z z', ‖z‖ ≤ R → ‖z'‖ ≤ R → ‖G z - G z'‖ ≤ B * ‖z - z'‖ := by
  obtain ⟨B1, h1⟩ := (isCompact_closedBall (0 : Z) R).exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨B2, h2⟩ := (isCompact_closedBall (0 : Z) R).exists_bound_of_continuousOn (hG.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max |B1| |B2|, (abs_nonneg _).trans (le_max_left _ _), fun z hz => ?_, fun z z' hz hz' => ?_⟩
  · exact (h1 z (by simpa using hz)).trans ((le_abs_self _).trans (le_max_left _ _))
  · refine (convex_closedBall (0 : Z) R).norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := fderiv ℝ G)
      (fun y _ => ((hG.differentiable one_ne_zero) y).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => (h2 y hy).trans ((le_abs_self _).trans (le_max_right _ _))) (by simpa using hz') (by simpa using hz)

variable {F : Z → ℝ}

theorem der_eq (F : Z → ℝ) (z d : Z) : der F 1 z d = fderiv ℝ F z d := by
  rw [der, iteratedFDeriv_one_apply]

/-- **Linear approximation of differences at a third point.** -/
theorem lin (hF : ContDiff ℝ 2 F) (R : ℝ) : ∃ B, 0 ≤ B ∧ (∀ z, ‖z‖ ≤ R → ‖fderiv ℝ F z‖ ≤ B) ∧
    (∀ z z', ‖z‖ ≤ R → ‖z'‖ ≤ R → ‖fderiv ℝ F z - fderiv ℝ F z'‖ ≤ B * ‖z - z'‖) ∧
    ∀ z z' z₀, ‖z‖ ≤ R → ‖z'‖ ≤ R → ‖z₀‖ ≤ R →
      |F z - F z' - fderiv ℝ F z₀ (z - z')| ≤ B * (‖z - z₀‖ + ‖z' - z₀‖) * ‖z - z'‖ := by
  obtain ⟨B, B0, h1, h2⟩ := c1_ball (hF.fderiv_right (m := 1) (by norm_num)) R
  refine ⟨B, B0, h1, h2, fun z z' z₀ hz hz' hz₀ => ?_⟩
  have := ((convex_closedBall (0 : Z) R).inter (convex_closedBall z₀ (‖z - z₀‖ + ‖z' -
      z₀‖))).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := F) (f' := fderiv ℝ F) (φ := fderiv ℝ F z₀) (C := B * (‖z - z₀‖ + ‖z' - z₀‖)) (x := z') (y := z)
    (fun y _ => ((hF.differentiable (by norm_num)) y).hasFDerivAt.hasFDerivWithinAt)
    (fun y hy => by
      have a1 : ‖y‖ ≤ R := by simpa using hy.1
      have a2 : ‖y - z₀‖ ≤ ‖z - z₀‖ + ‖z' - z₀‖ := by simpa [dist_eq_norm] using hy.2
      exact (h2 y z₀ a1 hz₀).trans (by gcongr))
    ⟨by simpa using hz', by rw [Metric.mem_closedBall, dist_eq_norm]; linarith [norm_nonneg (z - z₀)]⟩
    ⟨by simpa using hz, by rw [Metric.mem_closedBall, dist_eq_norm]; linarith [norm_nonneg (z' - z₀)]⟩
  exact this

end ball

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {F : ℝ × P × E → ℝ}

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem nz (h : ℝ) (p : P) (η : E) : ‖((h, p, η) : ℝ × P × E)‖ = max |h| (max ‖p‖ ‖η‖) := by
  rw [Prod.norm_def, Prod.norm_def, norm_eq_abs]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem in_ball {ρ h : ℝ} {p : P} {η : E} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hp : ‖p‖ ≤ ρ) (he : ‖η‖ ≤ 1) : ‖((h, p, η) : ℝ × P × E)‖ ≤
    ρ + 1 := by
  have := norm_nonneg p
  rw [nz, abs_of_nonneg h0]
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
theorem split_d (L : ℝ × P × E →L[ℝ] ℝ) (h : ℝ) (η : E) (h1 : ∀ η : E, L (0, 0, η) = 0) : L (h, 0, η) = h * L (1, 0, 0) := by
  have : ((h, 0, η) : ℝ × P × E) = h • (1, 0, 0) + (0, 0, η) := by ext <;> simp
  rw [this, map_add, map_smul, h1, add_zero, smul_eq_mul]

/-- **Size and Lipschitz bounds.** -/
theorem small_lip (hF : ContDiff ℝ 3 F) {K : Set P} {ρ : ℝ} (hK : ∀ p ∈ K, ‖p‖ ≤ ρ) (F0 : ∀ p ∈ K, F (0, p, 0) = 0)
    (F1 : ∀ p ∈ K, ∀ η : E, fderiv ℝ F (0, p, 0) (0, 0, η) = 0) : ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ 1 → ∀ p ∈ K, ∀ η : E, ‖η‖ ≤ 1 →
      |F (h, p, η)| ≤ C * (h + ‖η‖ ^ 2) ∧ ∀ p' ∈ K, ∀ η' : E, ‖η'‖ ≤ 1 →
        |F (h, p, η) - F (h, p', η')| ≤ C * ((h + ‖η‖ ^ 2) * ‖p - p'‖ + (h + ‖η‖ + ‖η'‖) * ‖η - η'‖) := by
  obtain ⟨B, B0, b1, b2, b3⟩ := lin (hF.of_le (by norm_num)) (ρ + 1)
  obtain ⟨A, A0, a1⟩ := der2_lip hF (ρ + 1)
  refine ⟨2 * (B + A), by positivity, fun h h0 h1 p hp η he => ⟨?_, fun p' hp' η' he' => ?_⟩⟩
  · have e := b3 (h, p, η) (0, p, 0) (0, p, 0) (in_ball h0 h1 (hK p hp) he) (in_ball le_rfl zero_le_one (hK p hp) (by simp))
      (in_ball le_rfl zero_le_one (hK p hp) (by simp))
    have e1 : ((h, p, η) : ℝ × P × E) - (0, p, 0) = (h, 0, η) := by ext <;> simp
    rw [e1, sub_self, norm_zero, add_zero, F0 p hp, sub_zero, split_d _ h η (F1 p hp), nz, norm_zero,
        max_eq_right (norm_nonneg η),
      abs_of_nonneg h0] at e
    have e2 : |fderiv ℝ F (0, p, 0) (1, 0, 0)| ≤ B := by
      refine ((fderiv ℝ F (0, p, 0)).le_opNorm _).trans ?_
      rw [nz]; simpa using b1 (0, p, 0) (in_ball le_rfl zero_le_one (hK p hp) (by simp))
    have e3 : max h ‖η‖ * max h ‖η‖ ≤ h + ‖η‖ ^ 2 := by
      rcases le_total h ‖η‖ with hc | hc
      · rw [max_eq_right hc]; nlinarith
      · rw [max_eq_left hc]; nlinarith [norm_nonneg η]
    have e4 : |h * fderiv ℝ F (0, p, 0) (1, 0, 0)| ≤ h * B := by rw [abs_mul, abs_of_nonneg h0]; gcongr
    have e5 : B * max h ‖η‖ * max h ‖η‖ ≤ B * (h + ‖η‖ ^ 2) := by rw [mul_assoc]; gcongr
    have := abs_le.mp (e.trans e5)
    have := abs_le.mp e4
    have k1 : 0 ≤ B * ‖η‖ ^ 2 := by positivity
    have k2 : 0 ≤ A * (h + ‖η‖ ^ 2) := by positivity
    have k3 : 0 ≤ h * B := by positivity
    rw [abs_le]; constructor <;> nlinarith
  · -- first the state, then the noise
    have s1 : |F (h, p, η) - F (h, p', η)| ≤ (B + A) * ((h + ‖η‖ ^ 2) * ‖p - p'‖) := by
      set d : ℝ × P × E := (h, 0, η) with hd
      have nd : ‖d‖ = max h ‖η‖ := by rw [hd, nz, norm_zero, max_eq_right (norm_nonneg η), abs_of_nonneg h0]
      have nd2 : ‖d‖ ^ 2 ≤ h + ‖η‖ ^ 2 := by
        rw [nd]
        rcases le_total h ‖η‖ with hc | hc
        · rw [max_eq_right hc]; linarith
        · rw [max_eq_left hc]; nlinarith [norm_nonneg η]
      have np : ‖((0, p, 0) : ℝ × P × E) - (0, p', 0)‖ = ‖p - p'‖ := by
        rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self, sub_self, nz]; simp
      have sg : ∀ t : ℝ, |t| ≤ 1 → ∀ q ∈ K, ‖((0, q, 0) : ℝ × P × E) + t • d‖ ≤ ρ + 1 := fun t ht q hq => by
        have e : ((0, q, 0) : ℝ × P × E) + t • d = (t * h, q, t • η) := by ext <;> simp [hd]
        have q0 := norm_nonneg q
        have := hK q hq
        rw [e, nz, abs_mul, norm_smul, norm_eq_abs, abs_of_nonneg h0]
        refine max_le ?_ (max_le (by linarith) ?_)
        · nlinarith [abs_nonneg t]
        · nlinarith [abs_nonneg t, norm_nonneg η]
      have key := chain (V := ℝ) (T := 1) (M := A * ‖p - p'‖ * ‖d‖ ^ 2) 2
        (f := fun i t => der F i ((0, p, 0) + t • d) d - der F i ((0, p', 0) + t • d) d)
        (fun i hi t _ => (hasDerivAt_der (k := 3) hF (by omega) (0, p, 0) d t).sub (hasDerivAt_der (k := 3) hF (by omega) (0, p',
            0) d t))
        (fun t ht => by
          have := a1 ((0, p, 0) + t • d) ((0, p', 0) + t • d) d (sg t ht p hp) (sg t ht p' hp')
          rw [add_sub_add_right_eq_sub, np] at this
          rw [norm_eq_abs]; exact this) (t := 1) (by simp)
      have e0 : ∀ q : P, ((0, q, 0) : ℝ × P × E) + (1 : ℝ) • d = (h, q, η) := fun q => by ext <;> simp [hd]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, der_zero, zero_smul, add_zero, e0, F0 p hp, F0 p' hp',
          der_eq] at key
      norm_num at key
      have e1 : fderiv ℝ F (0, p, 0) d - fderiv ℝ F (0, p', 0) d =
          h * ((fderiv ℝ F (0, p, 0) - fderiv ℝ F (0, p', 0)) (1, 0, 0)) := by
        rw [hd, split_d _ h η (F1 p hp), split_d _ h η (F1 p' hp')]; simp [mul_sub]
      have e2 : |(fderiv ℝ F (0, p, 0) - fderiv ℝ F (0, p', 0)) (1, 0, 0)| ≤ B * ‖p - p'‖ := by
        refine ((fderiv ℝ F (0, p, 0) - fderiv ℝ F (0, p', 0)).le_opNorm _).trans ?_
        have := b2 (0, p, 0) (0, p', 0) (in_ball le_rfl zero_le_one (hK p hp) (by simp))
            (in_ball le_rfl zero_le_one (hK p' hp') (by simp))
        rw [np] at this
        rw [nz]; simpa using this
      rw [e1] at key
      have e3 : |h * (fderiv ℝ F (0, p, 0) - fderiv ℝ F (0, p', 0)) (1, 0, 0)| ≤ h * (B * ‖p - p'‖) := by
        rw [abs_mul, abs_of_nonneg h0]; gcongr
      have e4 : A * ‖p - p'‖ * ‖d‖ ^ 2 ≤ A * ‖p - p'‖ * (h + ‖η‖ ^ 2) := by gcongr
      have k1 : 0 ≤ B * ‖η‖ ^ 2 * ‖p - p'‖ := by positivity
      have := abs_le.mp (key.trans e4)
      have := abs_le.mp e3
      rw [abs_le]; constructor <;> nlinarith
    have s2 : |F (h, p', η) - F (h, p', η')| ≤ 2 * B * ((h + ‖η‖ + ‖η'‖) * ‖η - η'‖) := by
      have e := b3 (h, p', η) (h, p', η') (0, p', 0) (in_ball h0 h1 (hK p' hp') he) (in_ball h0 h1 (hK p' hp') he')
        (in_ball le_rfl zero_le_one (hK p' hp') (by simp))
      have e1 : ((h, p', η) : ℝ × P × E) - (h, p', η') = (0, 0, η - η') := by ext <;> simp
      have e2 : ∀ x : E, ((h, p', x) : ℝ × P × E) - (0, p', 0) = (h, 0, x) := fun x => by ext <;> simp
      rw [e1, e2, e2, F1 p' hp', sub_zero, nz, nz, nz, norm_zero, max_eq_right (norm_nonneg _), max_eq_right (norm_nonneg _),
        max_eq_right (norm_nonneg _), abs_zero, max_eq_right (norm_nonneg _), abs_of_nonneg h0] at e
      refine e.trans ?_
      have m1 : max h ‖η‖ ≤ h + ‖η‖ := max_le (by linarith [norm_nonneg η]) (by linarith)
      have m2 : max h ‖η'‖ ≤ h + ‖η'‖ := max_le (by linarith [norm_nonneg η']) (by linarith)
      have m3 : max h ‖η‖ + max h ‖η'‖ ≤ 2 * (h + ‖η‖ + ‖η'‖) := by linarith [norm_nonneg η, norm_nonneg η']
      calc _ ≤ B * (2 * (h + ‖η‖ + ‖η'‖)) * ‖η - η'‖ := by gcongr
        _ = _ := by ring
    have k1 : 0 ≤ (B + A) * ((h + ‖η‖ ^ 2) * ‖p - p'‖) := by positivity
    have k2 : 0 ≤ 2 * A * ((h + ‖η‖ + ‖η'‖) * ‖η - η'‖) := by positivity
    calc _ ≤ |F (h, p, η) - F (h, p', η)| + |F (h, p', η) - F (h, p', η')| := abs_sub_le _ _ _
      _ ≤ _ := by nlinarith

end RTS.FinDSmooth
