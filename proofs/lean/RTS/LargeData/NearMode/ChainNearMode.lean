import RTS.LargeData.GaussianRates.ConditionsNearMode
import RTS.LargeData.GaussianRates.NearGaussianAlgorithmLaw
import RTS.LargeData.NearMode.ChangedCurvature
import RTS.LargeData.NearMode.ChangedErrors

/-!
# The algorithm when the conditions hold only near the mode

This file belongs to the second online appendix of the paper on the thermostat, to the part after the
proposition on targets that are close to a normal target (`prop:f-near`).

`chain_near_mode` is the main theorem. The conditions on the target hold in the ball of radius `2 * R` around the mode and those on the
errors in the closed ball of radius `R`. With `2 * ϑ` in place of `ϑ` and `max M Λ + 11 * ϑ * Λ` in place of `M` the numerical conditions
of `GsrRule.near_gauss` hold. Then there is a law with the second moments of that theorem, such that the
algorithm with the original scores, started from this law, has after `k` steps a law whose total variation distance to the start is at most
`k` times the second moment of the midpoint divided by `R ^ 2`.

The law is stationary for the algorithm with the changed scores of `ChangedCurvature.lean` and the changed errors of `ChangedErrors.lean`. Its existence
needs that the changed function falls along the rays from the mode. This follows from the condition on `η` (`small_change`), so it is not an extra assumption.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS.NearMode

open ChainStep (mid)
open AlgoTwo BatchVar CutSharp DampCov NoiseLimit HalvesRule RandomStep RateCut RateBatch RateAlgo RateEnergy GsrForm GsrStep GsrDef GsrBatch GsrAlg GsrWork GsrFour

section numbers

/-- **The condition on `η` bounds the relative error of the scores.** The first summand of `η` contains `h * ε * √Λ`, and `r * a` is at most `0.7 * h ^ 2 * l`. -/
theorem small_change {h ε Λ l c α a Q r P η d : ℝ} (h0 : 0 < h) (ε0 : 0 ≤ ε) (Λ0 : 0 ≤ Λ) (l0 : 0 < l) (c0 : 0 ≤ c) (c1 : c < 1)
    (a0 : 0 < a) (aα : a ≤ α) (d1 : 1 ≤ d) (hQ : Q = (1 - c) * (1 - c + α) / (h ^ 2 * l)) (hr : r = 0.35 * (1 - c ^ 2) / (1 + Q))
    (hP : 2.1 * h * ε * (√Λ * √d) ≤ P) (hη : P / (2 * √(r * a)) ≤ η) (small : 1.7 * η ≤ 1 / 4) : 72 * (ε ^ 2 * Λ) ≤ l := by
  have α0 : 0 < α := a0.trans_le aα
  have c' : 0 < 1 - c := sub_pos.2 c1
  have c2 : 0 < 1 - c ^ 2 := by nlinarith
  have hl : 0 < h ^ 2 * l := by positivity
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have r0 : 0 < r := by rw [hr]; positivity
  have e1 : r * (1 + Q) = 0.35 * (1 - c ^ 2) := by rw [hr]; field_simp
  have e2 : h ^ 2 * l * Q = (1 - c) * (1 - c + α) := by rw [hQ]; field_simp
  have ra : r * a ≤ 0.7 * (h ^ 2 * l) := by
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 1 + Q)
    have x1 : r * a * (1 + Q) = 0.35 * (1 - c ^ 2) * a := by rw [← e1]; ring
    have x2 : 0.35 * (1 - c ^ 2) * a ≤ 0.35 * (1 - c ^ 2) * α := mul_le_mul_of_nonneg_left aα (by positivity)
    have x3 : (1 - c ^ 2) * α ≤ 2 * ((1 - c) * α) := by nlinarith [mul_nonneg c'.le α0.le]
    have x4 : 0 ≤ (1 - c) * (1 - c) := by positivity
    have x5 : 0.7 * (h ^ 2 * l) * (1 + Q) = 0.7 * (h ^ 2 * l) + 0.7 * ((1 - c) * (1 - c) + (1 - c) * α) := by
      rw [mul_add, mul_one, mul_assoc 0.7 _ Q, e2]; ring
    linarith
  have s0 : 0 < √(r * a) := Real.sqrt_pos.2 (by positivity)
  have p1 : P ≤ 1 / 3.4 * √(r * a) := by
    have := hη.trans (by linarith : η ≤ 1 / 6.8)
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have p2 : 2.1 * h * ε * √Λ ≤ 1 / 3.4 * √(r * a) := by
    refine le_trans ?_ (hP.trans p1)
    have := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.2 d1) (Real.sqrt_nonneg Λ)
    rw [mul_one] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have p3 := pow_le_pow_left₀ (by positivity) p2 2
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt Λ0, Real.sq_sqrt (by positivity)] at p3
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < h ^ 2)
  linarith

/-- The error term along a ray is at most one half of the quadratic form. Here `A = ‖H x‖`, `B = ‖x‖` and `q = ⟪H x, x⟫`. -/
theorem radial_ok {A B q ϑ Λ l : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (ϑ0 : 0 ≤ ϑ) (q0 : 0 ≤ q) (h1 : A ^ 2 ≤ Λ * q) (h2 : l * B ^ 2 ≤ q)
    (small : 81 * (ϑ ^ 2 * Λ) ≤ 4 * l) : 9 / 4 * (ϑ * (A * B)) ≤ 1 / 2 * q := by
  have k : (9 / 2 * (ϑ * (A * B))) ^ 2 ≤ q ^ 2 := by
    calc _ = 81 / 4 * (ϑ ^ 2 * B ^ 2) * A ^ 2 := by ring
      _ ≤ 81 / 4 * (ϑ ^ 2 * B ^ 2) * (Λ * q) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 4 * (81 * (ϑ ^ 2 * Λ)) * (B ^ 2 * q) := by ring
      _ ≤ 1 / 4 * (4 * l) * (B ^ 2 * q) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = l * B ^ 2 * q := by ring
      _ ≤ q * q := mul_le_mul_of_nonneg_right h2 q0
      _ = q ^ 2 := by ring
  have := (pow_le_pow_iff_left₀ (by positivity) q0 two_ne_zero).1 k
  linarith

end numbers

section algorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E} {s : E → E} {H : E →L[ℝ] E} {m : E}

/-- The mean damping at the mode is at most `19 / 32` times the largest eigenvalue of the noise of the batch, cut at `3 / 2`. -/
theorem damp_le {S2 h : ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ y, ∑ i, w i • ξ i y = 0) (hN : 2 ≤ Fintype.card J)
    (hS : ∀ e, ⟪Cv w (fun i => ξ i m) e, e⟫ ≤ S2 * ‖e‖ ^ 2) (e : E) :
    ⟪e - Ag J w (fun i => ξ i m) h e, e⟫ ≤ 19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2) * ‖e‖ ^ 2 := by
  have k := damp_top (J := J) (h := h) w0 w1 (m0 m) hN hS e
  have e1 : e - Ag J w (fun i => ξ i m) h e = (1 / 2 : ℝ) • XM (pp (pr w)) (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb (fun i => ξ i m) h b.1))
      (fun b => cutm (3 / 2) (Rb (fun i => ξ i m) h b.2)) e := by
    unfold Ag; exact sub_sub_cancel e _
  rw [e1, real_inner_smul_left]
  linarith

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- **The algorithm with conditions that hold only near the mode.** The function `U` and the scores `s` satisfy the conditions `CloseOn` in the ball of radius
`2 * R` around the mode `m` with the constants `M` and `ϑ`. The errors `ξ` satisfy `ErrorsOn` in the closed ball of radius `R`. All constants are those of
`GsrRule.near_gauss` with `2 * ϑ` in place of `ϑ` and `max M Λ + 11 * ϑ * Λ` in place of `M`. Then there is a law `μ` with the following properties.

* It is stationary for the algorithm with changed scores `s' + ξ'`, which are equal to `s + ξ` in the ball of radius `R`.
* Its second moments satisfy the bounds of `GsrRule.near_gauss`. Here `I` is the inverse of `H`.
* The algorithm with the original scores, started from `μ`, has after `k` steps a law whose total variation distance to `μ` is at most
  `1.08 * k * (1 + 2.3 * η) * A₀ * tr (H⁻¹) / R ^ 2`. The trace is written with an orthonormal basis. -/
theorem chain_near_mode (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ y, ∑ i, w i • ξ i y = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) {l Λ h γ c : ℝ} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫)
    (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (h0 : 0 < h) (hγ : 0 < γ) (hH : h ^ 2 * Λ ≤ 0.16) (hc : c = exp (-γ * h)) (c2 : 1 / 2 ≤ c)
    -- the target and the errors near the mode
    (cs : Continuous s) (cξ : ∀ i, Continuous (ξ i)) {U : E → ℝ} {R M ϑ n₀ ℓ ρ : ℝ} (R0 : 0 < R) (ϑ0 : 0 ≤ ϑ) (ℓ0 : 0 ≤ ℓ) (ρ0 : 0 ≤ ρ)
    (C : CloseOn (ball m (2 * R)) U s H m M ϑ) (X : ErrorsOn (closedBall m R) w ξ m n₀ ℓ ρ) (hM : (max M Λ + 11 * ϑ * Λ) * h ^ 2 ≤ 1 - c)
    -- the errors at the mode
    {S2 z a a' A₀ : ℝ} (hS : ∀ e, ⟪Cv w (fun i => ξ i m) e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) (hz : z = h ^ 2 * S2 / (2 * Fintype.card J))
    (a0 : 0 < a) (hA : ∀ e, a * ‖e‖ ^ 2 ≤ ⟪e - Ag J w (fun i => ξ i m) h e, e⟫)
    (ha : a' = 0.514 ∧ A₀ = max 1.485 (1 + 0.944 * (exc J w (fun i => ξ i m) h / tanh (γ * h / 2))) ∨
      a' = 0.841 ∧ A₀ = 1.146 ∧ Rule J w (fun i => ξ i m) γ h)
    -- the constants
    {d δ L θ Q r F P η Z Υ M₄ : ℝ} (hd : d = Module.finrank ℝ E) (hδ : δ = 11 / 16 * h ^ 2 * (n₀ * ρ / (Fintype.card J - 1)))
    (hL : L = 11 / 16 * h ^ 2 * (n₀ * ℓ / (Fintype.card J - 1))) (hθ : θ = h * ρ / √(2 * Fintype.card J))
    (hQ : Q = (1 - c) * (1 - c + 19 / 32 * min z (3 / 2)) / (h ^ 2 * l)) (hr : r = 0.35 * (1 - c ^ 2) / (1 + Q))
    (hZ : Z = (h * n₀) ^ 2 / (2 * Fintype.card J)) (hΥ : Υ = 49 * Z + 11.4 * (1 - c ^ 2) * d)
    (hM₄ : M₄ = √(29 / (1 - c ^ 2 + a) * (2.1 * d * Υ + 1.5 * (h * n₀) ^ 2 * Z + Υ ^ 2 / 45)))
    (hF : F = 2.5 * δ * √d + 1.9 * h * (2 * ϑ) * (√Λ * √d) + 1.8 * θ)
    (hP : P = 2.1 * h * (2 * ϑ) * (√Λ * √d) + 2 / a * (1.5 * δ ^ 2 * √d + 5.5 * h * δ * (√Λ * √d) + 1.7 * h * L * M₄))
    (hη : η = P / (2 * √(r * a)) + F * (2 + 4 * √z + F) / a) (small : 1.7 * η ≤ 1 / 4) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ (s' : E → E) (ξ' : ι → E → E) (μ : Measure (E × E)),
      (∀ y, ‖y - m‖ ≤ R → s' y = s y ∧ ∀ i, ξ' i y = ξ i y) ∧ Fin2 m μ ∧ Pa ν s' ξ' h γ ∘ₘ μ = μ ∧
      (∀ u : E, (a' - 2.3 * A₀ * η) * ⟪u, I u⟫ ≤ ∫ o, ⟪u, o.1 - m⟫ ^ 2 ∂μ ∧ ∫ o, ⟪u, o.1 - m⟫ ^ 2 ∂μ ≤ (A₀ + 2.3 * A₀ * η) * ⟪u, I u⟫) ∧
      ∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (k : ℕ) {S : Set (E × E)}, MeasurableSet S →
        |((Pa ν s ξ h γ ^ k : Kernel (E × E) (E × E)) ∘ₘ μ).real S - μ.real S| ≤
          k * (1.08 * (A₀ + 2.3 * A₀ * η) * (∑ i, ⟪b i, I (b i)⟫) / R ^ 2) := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n1 : (0 : ℝ) < Fintype.card J - 1 := by linarith
  have c1 : c < 1 := by rw [hc, exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
  have d1 : 1 ≤ d := by rw [hd]; exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  have p₀ : 0 < ‖e₀‖ ^ 2 := pow_pos (norm_pos_iff.2 he₀) 2
  have lΛ : l ≤ Λ := le_of_mul_le_mul_right ((hl e₀).trans (hΛ e₀)) p₀
  have Λ0 : 0 < Λ := l0.trans_le lΛ
  have H0 : ∀ x, 0 ≤ ⟪H x, x⟫ := fun x => (by positivity : 0 ≤ l * ‖x‖ ^ 2).trans (hl x)
  have mm : ‖m - m‖ ≤ R := by rw [sub_self, norm_zero]; exact R0.le
  have n0 : 0 ≤ n₀ := by
    obtain ⟨i⟩ : Nonempty ι := by
      by_contra e
      rw [not_nonempty_iff] at e
      simp at w1
    exact (norm_nonneg _).trans (X.size i m (mem_closedBall_iff_norm.2 mm))
  -- the condition on `η` makes the error of the scores small
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have θ0 : 0 ≤ θ := by rw [hθ]; positivity
  have M₄0 : 0 ≤ M₄ := by rw [hM₄]; exact Real.sqrt_nonneg _
  have F0 : 0 ≤ F := by rw [hF]; positivity
  have P1 : 2.1 * h * (2 * ϑ) * (√Λ * √d) ≤ P := by rw [hP]; exact le_add_of_nonneg_right (by positivity)
  have P0 : 0 ≤ P := le_trans (by positivity) P1
  have η1 : P / (2 * √(r * a)) ≤ η := by rw [hη]; exact le_add_of_nonneg_right (by positivity)
  have aα : a ≤ 19 / 32 * min z (3 / 2) := by
    rw [hz]
    exact le_of_mul_le_mul_right ((hA e₀).trans (damp_le w0 w1 m0 hN hS e₀)) p₀
  have sc := small_change h0 (by positivity : 0 ≤ 2 * ϑ) Λ0.le l0 (by linarith) c1 a0 aα d1 hQ hr P1 η1 small
  have ε1 : 2 * ϑ < 1 := by
    by_contra e
    have x : 1 ≤ (2 * ϑ) ^ 2 := one_le_pow₀ (not_lt.1 e)
    nlinarith [mul_le_mul_of_nonneg_right x Λ0.le]
  -- the changed scores and errors
  obtain ⟨U', s', eq, cs', dU, K, rad⟩ := exists_changed sH H0 hΛ Λ0 R0 ϑ0 cs.continuousOn C
  have Y := X.changed R0
  have nm : near m R m = m := near_eq R0 mm
  have cξ' : ∀ i, Continuous fun y => ξ i (near m R y) := fun i => (cξ i).comp (continuous_near R0)
  have m0' : ∀ y, ∑ i, w i • ξ i (near m R y) = 0 := fun y => m0 (near m R y)
  have cU' : Continuous U' := continuous_iff_continuousAt.2 fun y => (dU y).continuousAt
  have M0 : 0 < max M Λ + 11 * ϑ * Λ := add_pos_of_pos_of_nonneg (Λ0.trans_le (le_max_right _ _)) (by positivity)
  have sm : Smooth U' s' (max M Λ + 11 * ϑ * Λ) := fun y w => K.curv y (Set.mem_univ _) w (Set.mem_univ _)
  have cv : ∀ y, U' y ≤ -⟪s' y, y - m⟫ := by
    intro y
    have x := radial_ok (norm_nonneg (H (y - m))) (norm_nonneg (y - m)) ϑ0 (H0 (y - m)) (DampCov.cs sH H0 hΛ Λ0 (y - m)) (hl (y - m)) (by linarith)
    linarith [rad y]
  obtain ⟨μ, f2, inv⟩ := GsrExist.exists_alg (ν := ν) (J := J) (ξ := fun i y => ξ i (near m R y)) w0 w1 m0' hN l0 hl h0 hγ hc c2
    ⟨cU', sm, fun y => K.low y (Set.mem_univ _), fun y => K.high y (Set.mem_univ _), M0, hM⟩ cs' cξ' (fun i y => Y.size i y (Set.mem_univ _)) ε1
    (fun y => K.score y (Set.mem_univ _)) cv
  have pμ := f2.1
  obtain ⟨I, hI, g⟩ := GsrRule.near_gauss (ξ := fun i y => ξ i (near m R y)) w0 w1 m0' hN hν sH l0 hl hΛ h0 hγ hH hc c2 cU' sm
    (fun y => K.low y (Set.mem_univ _)) (fun y => K.high y (Set.mem_univ _)) M0 hM cs' cξ' n0 (fun i y => Y.size i y (Set.mem_univ _)) ℓ0
    (fun x y => Y.lip x (Set.mem_univ _) y (Set.mem_univ _)) ρ0 (fun y => Y.mode y (Set.mem_univ _)) (by positivity : 0 ≤ 2 * ϑ) ε1.le
    (fun y => K.score y (Set.mem_univ _)) (S2 := S2) (z := z) (a := a) (a' := a') (A₀ := A₀) (by rw [nm]; exact hS) S0 hz a0 (by rw [nm]; exact hA)
    (by rw [nm]; exact ha) f2 inv hd hδ hL hθ hQ hr hZ hΥ hM₄ hF hP hη small
  refine ⟨I, hI, s', fun i y => ξ i (near m R y), μ, fun y hy => ⟨(eq y hy).2, fun i => by show ξ i (near m R y) = ξ i y; rw [near_eq R0 hy]⟩, f2, inv,
    fun u => ⟨(g u).1, (g u).2.1⟩, fun b k S mS => ?_⟩
  exact GsrLocal.local_law w0 w1 hN m0 m0' cs cs' cξ cξ' R0 (fun y hy => (eq y hy.le).2.symm) (fun i y hy => by show ξ i y = ξ i (near m R y); rw [near_eq R0 hy.le]) f2 inv
    (fun u => (g u).2.2) b k mS

end algorithm

end RTS.NearMode
