import RTS.Accuracy.Contraction.VisitedCurvature

/-!
# Two examples for the curvature at visited states (paper: `prop:visited`)

* `quartic_leaves`: the target `L(x) = |x|²/2 + |x|⁴/4` has no bound on its curvature, and the step rule needs the curvature inside a ball only.
  `quartic_good` gives the pairs of midpoints that the bound of the energy needs.
* `apart`: the convex potential with the score `s3` has a curvature between `0` and `3`. With `h = 1`, exact gradients and no refresh
  there are starts, as close as we like, whose distance is multiplied by `2 + √3` in every two steps, although `h² M = 3 < 4`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateQuartic

open AlgoTwo BatchVar RateEnergy RateAlgo RateVisited CoordPath
open ChainStep (mid)

section quartic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The potential `|x|²/2 + |x|⁴/4`. -/
noncomputable def U4 (x : E) : ℝ := ‖x‖ ^ 2 / 2 + (‖x‖ ^ 2) ^ 2 / 4

/-- Its score. -/
noncomputable def s4 (x : E) : E := -((1 + ‖x‖ ^ 2) • x)

theorem s4_cont : Continuous (s4 (E := E)) := by unfold s4; fun_prop

theorem U4_grad [CompleteSpace E] (x : E) : HasGradientAt U4 (-(s4 x)) x := by
  have a := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have b : HasFDerivAt (U4 (E := E)) ((1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x) + (1 / 4 : ℝ) • ((2 * ‖x‖ ^ 2) • ((2 : ℕ) • innerSL ℝ x))) x := by
    have h1 := (a.const_mul (1 / 2 : ℝ)).add ((a.pow 2).const_mul (1 / 4 : ℝ))
    refine (h1.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_fderiv ?_
    · simp only [U4, Pi.add_apply, Pi.pow_apply]; ring
    · ext v; simp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine b.congr_fderiv ?_
  ext v
  change (1 / 2 : ℝ) * ((2 : ℕ) • ⟪x, v⟫) + (1 / 4 : ℝ) * ((2 * ‖x‖ ^ 2) * ((2 : ℕ) • ⟪x, v⟫)) = ⟪-(-((1 + ‖x‖ ^ 2) • x)), v⟫
  rw [neg_neg, real_inner_smul_left, nsmul_eq_mul]
  push_cast; ring

theorem inner_s4 (y : E) : -⟪y - 0, s4 y⟫ = (1 + ‖y‖ ^ 2) * ‖y‖ ^ 2 := by
  rw [sub_zero, s4, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, neg_neg]

theorem norm_s4 (y : E) : ‖s4 y‖ ^ 2 = (1 + ‖y‖ ^ 2) ^ 2 * ‖y‖ ^ 2 := by
  rw [s4, norm_neg, norm_smul, mul_pow, norm_eq_abs, sq_abs]

theorem s4_lo (y : E) : 1 * ‖y - 0‖ ^ 2 ≤ -⟪y - 0, s4 y⟫ := by
  rw [inner_s4, sub_zero]; nlinarith [sq_nonneg ‖y‖]

theorem s4_hi {r : ℝ} {y : E} (hy : ‖y‖ ≤ r) : ‖s4 y‖ ^ 2 ≤ (1 + r ^ 2) * -⟪y - 0, s4 y⟫ := by
  rw [inner_s4, norm_s4]
  have : ‖y‖ ^ 2 ≤ r ^ 2 := by gcongr
  have t : 0 ≤ (1 + ‖y‖ ^ 2) * ‖y‖ ^ 2 := by positivity
  calc _ = (1 + ‖y‖ ^ 2) * ((1 + ‖y‖ ^ 2) * ‖y‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- Pairs of midpoints inside the ball of radius `r` satisfy the conditions of the energy bound with `M = 2 + 3 r²`. -/
theorem quartic_good {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E} {B N₂ r : ℝ} {p : E × E} (h1 : ‖p.1‖ ≤ r) (h2 : ‖p.2‖ ≤ r)
    (hn : (∑ i, w i * ‖ξ i p.1‖ ^ 2) / B ≤ N₂) : p ∈ Good U4 s4 w ξ B (2 + 3 * r ^ 2) N₂ := by
  obtain ⟨y, y'⟩ := p
  have a1 : ‖y‖ ^ 2 ≤ r ^ 2 := by gcongr
  refine ⟨?_, ?_, hn⟩
  · change U4 y' ≤ U4 y - ⟪s4 y, y' - y⟫ + (2 + 3 * r ^ 2) / 2 * ‖y' - y‖ ^ 2
    obtain ⟨u, hu⟩ : ∃ u, u = y' - y := ⟨_, rfl⟩
    have e : y' = y + u := by rw [hu]; abel
    have t1 : ‖y'‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, u⟫ + ‖u‖ ^ 2 := by rw [e, norm_add_sq_real]
    have t2 : 2 * ⟪y, u⟫ + ‖u‖ ^ 2 = ⟪u, y' + y⟫ := by
      rw [e, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm]; ring
    have t3 : |2 * ⟪y, u⟫ + ‖u‖ ^ 2| ≤ ‖u‖ * (2 * r) := by
      rw [t2]
      refine (abs_real_inner_le_norm _ _).trans ?_
      gcongr
      exact (norm_add_le _ _).trans (by linarith)
    have t4 : (2 * ⟪y, u⟫ + ‖u‖ ^ 2) ^ 2 ≤ 4 * r ^ 2 * ‖u‖ ^ 2 := by
      rw [← sq_abs]
      calc _ ≤ (‖u‖ * (2 * r)) ^ 2 := by gcongr
        _ = _ := by ring
    have t5 : ⟪s4 y, u⟫ = -((1 + ‖y‖ ^ 2) * ⟪y, u⟫) := by rw [s4, inner_neg_left, real_inner_smul_left]
    rw [← hu, t5]
    unfold U4
    rw [t1]
    have t6 : ‖y‖ ^ 2 * ‖u‖ ^ 2 ≤ r ^ 2 * ‖u‖ ^ 2 := by gcongr
    have := sq_nonneg ‖u‖
    nlinarith
  · change ‖s4 y‖ ^ 2 ≤ 2 * (2 + 3 * r ^ 2) * U4 y
    rw [norm_s4]
    unfold U4
    obtain ⟨t, ht⟩ : ∃ t, t = ‖y‖ ^ 2 := ⟨_, rfl⟩
    have t0 : 0 ≤ t := by rw [ht]; positivity
    rw [← ht] at a1 ⊢
    have : (1 + t) ^ 2 ≤ (2 + 3 * r ^ 2) * (1 + t / 2) := by nlinarith
    calc _ ≤ (2 + 3 * r ^ 2) * (1 + t / 2) * t := by gcongr
      _ = _ := by ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {h γ : ℝ} {ζ : ι → E}
  [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- **A target without a bound on the curvature.** The step is chosen from the curvature inside the ball of radius `r`, and the chain leaves
the ball within `n` steps with a small probability only, if `r` is large. -/
theorem quartic_leaves (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (mz : ∑ i, w i • ζ i = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ) {r : ℝ} (r0 : 0 < r)
    (geo : 25 * (h ^ 2 * (1 + r ^ 2)) ≤ (1 - exp (-γ * h)) ^ 2) {S2 z V : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2)
    (hz : z = min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) (S0 : 0 ≤ S2) (hV : V = (∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J))
    (x v : E) (n : ℕ) :
    (seqL (ν.prod (stdGaussian E))).real {ω | ∃ k < n, r < ‖mids (J := J) s4 (fun i _ => ζ i) h γ (x, v) ω k‖} ≤
      (start h γ z 0 x v + n * (h ^ 2 * (11 * Module.finrank ℝ E + 72 * h ^ 2 * V / (1 - exp (-γ * h))))) /
        (3 / 4 * (1 - exp (-γ * h)) * r ^ 2) := by
  have k := leaves (x₀ := (0 : E)) s4_cont one_pos (show (1 : ℝ) ≤ 1 + r ^ 2 by nlinarith [sq_nonneg r]) w0 w1 mz hN hν h0 γ0 geo hS hz S0 hV
    (A := {y | ‖y‖ ≤ r}) (isClosed_le continuous_norm continuous_const).measurableSet (fun y _ => s4_lo y) (fun y hy => s4_hi hy) r0
    (fun y hy => by rw [sub_zero]; exact (not_le.mp hy).le) x v n
  have e : {ω : ℕ → ((J → ι) × (J → ι)) × E | ∃ k < n, mids (J := J) s4 (fun i _ => ζ i) h γ (x, v) ω k ∉ {y : E | ‖y‖ ≤ r}} =
      {ω | ∃ k < n, r < ‖mids (J := J) s4 (fun i _ => ζ i) h γ (x, v) ω k‖} := by
    ext ω; simp only [Set.mem_setOf_eq, not_le]
  rwa [e] at k

end quartic

section apart

/-- The score of the convex potential `(3/2) max(|y| - 1, 0)²`. -/
noncomputable def s3 (y : ℝ) : ℝ := -(3 * (max (y - 1) 0 + min (y + 1) 0))

theorem s3_mid {y : ℝ} (h : |y| ≤ 1) : s3 y = 0 := by
  obtain ⟨a, b⟩ := abs_le.mp h
  rw [s3, max_eq_right (by linarith), min_eq_right (by linarith)]; norm_num

theorem s3_right {y : ℝ} (h : 1 ≤ y) : s3 y = -(3 * (y - 1)) := by
  rw [s3, max_eq_left (by linarith), min_eq_right (by linarith), add_zero]

theorem s3_neg (y : ℝ) : s3 (-y) = -s3 y := by
  have a : max (-y - 1) 0 = -min (y + 1) 0 := by rw [← max_neg_neg]; congr 1 <;> ring
  have b : min (-y + 1) 0 = -max (y - 1) 0 := by rw [← min_neg_neg]; congr 1 <;> ring
  rw [s3, s3, a, b]; ring

/-- The curvature of the potential lies between `0` and `3`. -/
theorem s3_slope {x y : ℝ} (h : x ≤ y) : 0 ≤ s3 x - s3 y ∧ s3 x - s3 y ≤ 3 * (y - x) := by
  unfold s3
  rcases le_total (x - 1) 0 with a | a <;> rcases le_total (y - 1) 0 with b | b <;> rcases le_total (x + 1) 0 with c | c <;>
    rcases le_total (y + 1) 0 with d | d <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, a, b, c, d] <;> constructor <;> linarith

theorem s3_cont : Continuous s3 := by unfold s3; fun_prop

/-- `s3` is the score of a potential. -/
theorem s3_pot : ∃ U : ℝ → ℝ, ∀ y, HasDerivAt U (-s3 y) y :=
  ⟨fun y => ∫ t in (0 : ℝ)..y, -s3 t, fun y => (s3_cont.neg.integral_hasStrictDerivAt 0 y).hasDerivAt⟩

/-- One step with exact gradients, `h = 1` and no refresh. -/
noncomputable def F3 (z : ℝ × ℝ) : ℝ × ℝ :=
  Fs s3 (fun (_ : Unit) _ => (0 : ℝ)) (fun _ _ => ContinuousLinearMap.id ℝ ℝ) 1 1 0 (z, ((), 0))

theorem F3_eq (z : ℝ × ℝ) : F3 z = (z.1 + z.2 / 2 + (z.2 + s3 (z.1 + z.2 / 2)) / 2, z.2 + s3 (z.1 + z.2 / 2)) := by
  have e : z.1 + 1 / 2 * z.2 = z.1 + z.2 / 2 := by ring
  unfold F3 Fs KineticRefresh.mv RatePair.vk mid
  simp only [smul_eq_mul, ContinuousLinearMap.id_apply, add_zero, one_mul, zero_mul, e]
  refine Prod.ext ?_ rfl
  simp only []; ring

theorem F3_neg (z : ℝ × ℝ) : F3 (-z) = -F3 z := by
  have e : (-z).1 + (-z).2 / 2 = -(z.1 + z.2 / 2) := by simp only [Prod.fst_neg, Prod.snd_neg]; ring
  rw [F3_eq, F3_eq, e, s3_neg]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> ring

/-- A line of starts through a point of a periodic path. -/
noncomputable def Gl (t : ℝ) : ℝ × ℝ := (-(3 / 2) + t, 3 + (6 + 4 * √3) * t)

theorem two_steps {t : ℝ} (ht : |t| ≤ 1 / 11) : F3 (F3 (Gl t)) = -Gl ((2 + √3) * t) := by
  have q0 : 0 ≤ √3 := sqrt_nonneg 3
  have q2 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have q1 : √3 ≤ 174 / 100 := by rw [sqrt_le_left (by norm_num)]; norm_num
  obtain ⟨a, b⟩ := abs_le.mp ht
  have e1 : (Gl t).1 + (Gl t).2 / 2 = (4 + 2 * √3) * t := by simp only [Gl]; ring
  have h1 : |(4 + 2 * √3) * t| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (4 + 2 * (174 / 100)) * (1 / 11 : ℝ) := by gcongr
      _ ≤ 1 := by norm_num
  have z1 : F3 (Gl t) = ((4 + 2 * √3) * t + (3 + (6 + 4 * √3) * t) / 2, 3 + (6 + 4 * √3) * t) := by
    rw [F3_eq, e1, s3_mid h1, add_zero]; rfl
  have e2 : (4 + 2 * √3) * t + (3 + (6 + 4 * √3) * t) / 2 + (3 + (6 + 4 * √3) * t) / 2 = 3 + (10 + 6 * √3) * t := by ring
  have h2 : 1 ≤ 3 + (10 + 6 * √3) * t := by
    have : -(2 : ℝ) ≤ (10 + 6 * √3) * t := by
      have : (10 + 6 * √3) * -t ≤ (10 + 6 * (174 / 100)) * (1 / 11) := by
        have : (10 + 6 * √3) * -t ≤ (10 + 6 * √3) * (1 / 11) := by gcongr; linarith
        refine this.trans ?_; gcongr
      nlinarith
    linarith
  rw [z1, F3_eq]
  simp only [e2]
  rw [s3_right h2]
  refine Prod.ext ?_ ?_
  · simp only [Gl, Prod.fst_neg]; ring
  · simp only [Gl, Prod.snd_neg]
    linear_combination (4 * t) * q2

theorem F3_iter_neg (k : ℕ) (z : ℝ × ℝ) : F3^[k] (-z) = -F3^[k] z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, F3_neg, ih, Function.iterate_succ_apply]

theorem even_steps (k : ℕ) {t : ℝ} (ht : (2 + √3) ^ k * |t| ≤ 1 / 11) : F3^[2 * k] (Gl t) = (-1 : ℝ) ^ k • Gl ((2 + √3) ^ k * t) := by
  have q0 : 0 ≤ √3 := sqrt_nonneg 3
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have p1 : 1 ≤ (2 + √3) ^ (k + 1) := one_le_pow₀ (by linarith)
    have t0 : |t| ≤ 1 / 11 := by have := abs_nonneg t; nlinarith
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [e, Function.iterate_succ_apply, Function.iterate_succ_apply, two_steps t0, F3_iter_neg, ih, pow_succ, pow_succ, mul_neg_one, neg_smul,
      mul_assoc]
    rw [abs_mul, abs_of_nonneg (by positivity), ← mul_assoc, ← pow_succ]; exact ht

theorem Gl_dist (c a b : ℝ) (hc : |c| = 1) : ‖c • Gl a - c • Gl b‖ = (6 + 4 * √3) * |a - b| := by
  have q0 : 0 ≤ √3 := sqrt_nonneg 3
  rw [← smul_sub, norm_smul, norm_eq_abs, hc, one_mul, Prod.norm_def]
  have e1 : (Gl a - Gl b).1 = a - b := by simp only [Gl, Prod.fst_sub]; ring
  have e2 : (Gl a - Gl b).2 = (6 + 4 * √3) * (a - b) := by simp only [Gl, Prod.snd_sub]; ring
  rw [e1, e2, norm_eq_abs, norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ 6 + 4 * √3 by positivity)]
  refine max_eq_right ?_
  have := abs_nonneg (a - b)
  nlinarith

/-- **`h² M < 4` is not enough on targets that are not Gaussian.** For every number `n` there are two starts, as close as we like, whose
distance after `2 k` steps is `(2 + √3)^k` times the distance at the start, for all `k ≤ n`. -/
theorem apart (n : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ z z' : ℝ × ℝ, z ≠ z' ∧ ‖z - z'‖ ≤ ε ∧ ∀ k ≤ n, ‖F3^[2 * k] z - F3^[2 * k] z'‖ = (2 + √3) ^ k * ‖z - z'‖ := by
  have q0 : 0 ≤ √3 := sqrt_nonneg 3
  have p0 : 0 < (2 + √3) ^ n := by positivity
  obtain ⟨t, ht⟩ : ∃ t, t = min (1 / 11 / (2 + √3) ^ n) (ε / (6 + 4 * √3)) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact lt_min (by positivity) (by positivity)
  have t1 : (2 + √3) ^ n * t ≤ 1 / 11 := by
    have : t ≤ 1 / 11 / (2 + √3) ^ n := by rw [ht]; exact min_le_left _ _
    rwa [le_div_iff₀ p0, mul_comm] at this
  have t2 : (6 + 4 * √3) * t ≤ ε := by
    have : t ≤ ε / (6 + 4 * √3) := by rw [ht]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have d0 : ‖Gl t - Gl 0‖ = (6 + 4 * √3) * t := by
    have := Gl_dist 1 t 0 abs_one
    rwa [one_smul, one_smul, sub_zero, abs_of_pos t0] at this
  refine ⟨Gl t, Gl 0, fun h => ?_, by rw [d0]; exact t2, fun k hk => ?_⟩
  · rw [h, sub_self, norm_zero] at d0
    have : 0 < (6 + 4 * √3) * t := by positivity
    linarith
  · have k1 : (2 + √3) ^ k ≤ (2 + √3) ^ n := pow_le_pow_right₀ (by linarith) hk
    have a1 : (2 + √3) ^ k * |t| ≤ 1 / 11 := by rw [abs_of_pos t0]; exact (mul_le_mul_of_nonneg_right k1 t0.le).trans t1
    have a2 : (2 + √3) ^ k * |(0 : ℝ)| ≤ 1 / 11 := by simp
    rw [even_steps k a1, even_steps k a2, Gl_dist _ _ _ (by simp), d0, mul_zero, sub_zero, abs_mul, abs_of_pos t0, abs_of_nonneg (by positivity)]
    ring

end apart

end RTS.RateQuartic
