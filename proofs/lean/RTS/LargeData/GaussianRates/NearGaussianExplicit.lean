import RTS.LargeData.GaussianRates.NearGaussianCore
import RTS.LargeData.GaussianRates.VelocityFourthMoment

/-!
# The step rule near a Gaussian target, with every constant explicit (paper: `prop:near-gauss`, `alg:directional`)

`near_gauss` is the main theorem. It combines `GsrAlg.core` with the bound of the fourth moment of the velocity in `GsrFour`, for a score `s = -∇U` with
`0 ≤ U(y) ≤ (y - m)ᵀ H (y - m)` and curvature at most `M`. `GsrAlg.core` is the version without a potential, in which the fourth moment is given.
`GsrExist` shows that a stationary law with finite second moments exists, and `GsrWit` is an example.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrRule

open ChainStep (mid)
open AlgoTwo BatchVar CutSharp DampCov NoiseLimit HalvesRule RandomStep RateCut RateBatch RateAlgo RateEnergy GsrForm GsrStep GsrDef GsrBatch GsrAlg GsrWork GsrFour

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E} {s : E → E} {H : E →L[ℝ] E} {m : E}

/-- Every batch damps, at every position. -/
theorem firm_alg (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ y, ∑ i, w i • ξ i y = 0) (hN : 2 ≤ Fintype.card J) (h : ℝ)
    (b : (J → ι) × (J → ι)) (y v : E) : ‖Kb ξ h b y v‖ ^ 2 ≤ ⟪Kb ξ h b y v, v⟫ :=
  firm_one ((half_scale (halves w0 w1 m0 hN y) h).pair (ω := 3 / 2) (by norm_num)) (by norm_num) b v

/-- The mean loss of the damping at the position `y` is at least the one at the mode minus the change. -/
theorem loss_at {B : Type*} [Fintype B] {p : B → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) {n : B → E → E} {K : B → E → E →L[ℝ] E}
    {A : E →L[ℝ] E} {h δ L ε θ a : ℝ} (N : Near p H s n K m h δ L ε θ) (mA : ∀ e, ∑ b, p b • K b m e = A e)
    (hA : ∀ e, a * ‖e‖ ^ 2 ≤ ⟪e - A e, e⟫) (y v : E) : (a - δ) * ‖v‖ ^ 2 ≤ ∑ b, p b * ⟪v - K b y v, v⟫ := by
  have k : ∑ b, p b * ⟪v - K b y v, v⟫ = ⟪v - A v, v⟫ - ⟪Rb p K m y v, v⟫ := by
    rw [Rb_apply, ← mA, sum_inner, inner_sub_left, sum_inner]
    have e : ∀ b, p b * ⟪v - K b y v, v⟫ = p b * ⟪v, v⟫ - ⟪p b • K b m v, v⟫ - ⟪p b • (K b y v - K b m v), v⟫ := fun b => by
      rw [real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_left]; ring
    simp only [e]
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, p1, one_mul]
  have r := (real_inner_le_norm (Rb p K m y v) v).trans (mul_le_mul_of_nonneg_right (Rb_le N p0 p1 y v) (norm_nonneg v))
  rw [k]
  linarith [hA v]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- **The step rule near a Gaussian target.** The scores of the data are `s + ξ i` with `s = -∇U`, the target of the comparison is `N(m, H⁻¹)`, and `μ` is a
stationary law of the algorithm with finite second moments. The conditions on the errors at the mode `m` are those of the Gaussian case, and `a` is a lower
bound of the eigenvalues of the mean damping `1 - K` at the mode. The changes enter through `ε` (the score), `ρ` and `ℓ` (the errors, relative to the mode and
between two positions) and `n₀` (the size of the errors). The last part bounds the midpoints, where the scores are evaluated. -/
theorem near_gauss (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ y, ∑ i, w i • ξ i y = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) {l Λ h γ c : ℝ} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫)
    (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (h0 : 0 < h) (hγ : 0 < γ) (hH : h ^ 2 * Λ ≤ 0.16) (hc : c = exp (-γ * h)) (c2 : 1 / 2 ≤ c)
    -- the potential
    {U : E → ℝ} {M : ℝ} (cU : Continuous U) (sm : Smooth U s M) (U0 : ∀ y, 0 ≤ U y) (U1 : ∀ y, U y ≤ ⟪H (y - m), y - m⟫) (M0 : 0 < M) (hM : M * h ^ 2 ≤ 1 - c)
    -- the change of the score and of the errors
    {n₀ ℓ ρ ε : ℝ} (cs : Continuous s) (cξ : ∀ i, Continuous (ξ i)) (n0 : 0 ≤ n₀) (hn : ∀ i y, ‖ξ i y‖ ≤ n₀) (ℓ0 : 0 ≤ ℓ)
    (hℓ : ∀ x y, ∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2 ≤ ℓ ^ 2 * ‖x - y‖ ^ 2) (ρ0 : 0 ≤ ρ) (hρ : ∀ y, ∑ i, w i * ‖ξ i y - ξ i m‖ ^ 2 ≤ ρ ^ 2)
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) (score : ∀ y, ‖s y + H (y - m)‖ ≤ ε * ‖H (y - m)‖)
    -- the errors at the mode
    {S2 z a a' A₀ : ℝ} (hS : ∀ e, ⟪Cv w (fun i => ξ i m) e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) (hz : z = h ^ 2 * S2 / (2 * Fintype.card J))
    (a0 : 0 < a) (hA : ∀ e, a * ‖e‖ ^ 2 ≤ ⟪e - Ag J w (fun i => ξ i m) h e, e⟫)
    (ha : a' = 0.514 ∧ A₀ = max 1.485 (1 + 0.944 * (exc J w (fun i => ξ i m) h / tanh (γ * h / 2))) ∨
      a' = 0.841 ∧ A₀ = 1.146 ∧ Rule J w (fun i => ξ i m) γ h)
    -- the stationary law
    {μ : Measure (E × E)} [IsProbabilityMeasure μ] (f2 : Fin2 m μ) (inv : Pa ν s ξ h γ ∘ₘ μ = μ)
    -- the constants
    {d δ L θ Q r F P η Z Υ M₄ : ℝ} (hd : d = Module.finrank ℝ E) (hδ : δ = 11 / 16 * h ^ 2 * (n₀ * ρ / (Fintype.card J - 1)))
    (hL : L = 11 / 16 * h ^ 2 * (n₀ * ℓ / (Fintype.card J - 1))) (hθ : θ = h * ρ / √(2 * Fintype.card J))
    (hQ : Q = (1 - c) * (1 - c + 19 / 32 * min z (3 / 2)) / (h ^ 2 * l)) (hr : r = 0.35 * (1 - c ^ 2) / (1 + Q))
    (hZ : Z = (h * n₀) ^ 2 / (2 * Fintype.card J)) (hΥ : Υ = 49 * Z + 11.4 * (1 - c ^ 2) * d)
    (hM₄ : M₄ = √(29 / (1 - c ^ 2 + a) * (2.1 * d * Υ + 1.5 * (h * n₀) ^ 2 * Z + Υ ^ 2 / 45)))
    (hF : F = 2.5 * δ * √d + 1.9 * h * ε * (√Λ * √d) + 1.8 * θ)
    (hP : P = 2.1 * h * ε * (√Λ * √d) + 2 / a * (1.5 * δ ^ 2 * √d + 5.5 * h * δ * (√Λ * √d) + 1.7 * h * L * M₄))
    (hη : η = P / (2 * √(r * a)) + F * (2 + 4 * √z + F) / a) (small : 1.7 * η ≤ 1 / 4) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ u : E, (a' - 2.3 * A₀ * η) * ⟪u, I u⟫ ≤ ∫ o, ⟪u, o.1 - m⟫ ^ 2 ∂μ ∧
      ∫ o, ⟪u, o.1 - m⟫ ^ 2 ∂μ ≤ (A₀ + 2.3 * A₀ * η) * ⟪u, I u⟫ ∧ ∫ o, ⟪u, mid h o - m⟫ ^ 2 ∂μ ≤ 1.08 * (A₀ + 2.3 * A₀ * η) * ⟪u, I u⟫ := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have c1 : c < 1 := by rw [hc, exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
  have q0 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hσ : √(1 - exp (-2 * γ * h)) ^ 2 = 1 - c ^ 2 := by
    have e : exp (-2 * γ * h) = c ^ 2 := by rw [hc, sq, ← exp_add]; congr 1; ring
    rw [e]; exact Real.sq_sqrt q0
  have d1 : 1 ≤ d := by rw [hd]; exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have Υ0 : 0 ≤ Υ := by rw [hΥ]; positivity
  have X0 : 0 ≤ 29 / (1 - c ^ 2 + a) * (2.1 * d * Υ + 1.5 * (h * n₀) ^ 2 * Z + Υ ^ 2 / 45) := by positivity
  have M₄0 : 0 ≤ M₄ := by rw [hM₄]; positivity
  have M₄2 : M₄ ^ 2 = 29 / (1 - c ^ 2 + a) * (2.1 * d * Υ + 1.5 * (h * n₀) ^ 2 * Z + Υ ^ 2 / 45) := by rw [hM₄]; exact Real.sq_sqrt X0
  have n1 : (0 : ℝ) < Fintype.card J - 1 := by linarith
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have θ0 : 0 ≤ θ := by rw [hθ]; positivity
  have F0 : 0 ≤ F := by rw [hF]; positivity
  have P0 : 0 ≤ P := by rw [hP]; positivity
  -- the change of the damping is small compared with the damping
  have δa : δ ≤ 0.4 * a := by
    have x1 : 0 ≤ P / (2 * √(r * a)) := by positivity
    have x2 : F * (2 + 4 * √z + F) / a ≤ 0.15 := by rw [hη] at small; linarith
    rw [div_le_iff₀ a0] at x2
    have x3 : F * 2 ≤ F * (2 + 4 * √z + F) := by
      refine mul_le_mul_of_nonneg_left ?_ F0
      have := Real.sqrt_nonneg z; linarith
    have x4 : 2.5 * δ ≤ F := by
      have y1 : 1 ≤ √d := Real.one_le_sqrt.mpr d1
      have y2 : 2.5 * δ * 1 ≤ 2.5 * δ * √d := by gcongr
      have y3 : 0 ≤ 1.9 * h * ε * (√Λ * √d) := by positivity
      rw [hF]; linarith
    linarith
  have pot : Pot U s H m M h c := ⟨cU, sm, U0, U1, M0, hM⟩
  have N := near_alg (J := J) (h := h) w0 w1 m0 hN cs cξ h0.le n0 hn ℓ0 hℓ ρ0 hρ ε0 score
  rw [← hδ, ← hL, ← hθ] at N
  have pn : ∀ b : (J → ι) × (J → ι), 0 ≤ pp (pr w) b := fun b => mul_nonneg (pr_nonneg w0 _) (pr_nonneg w0 _)
  have ps : ∑ b : (J → ι) × (J → ι), pp (pr w) b = 1 := ((halves (J := J) w0 w1 m0 hN m).pair (ω := 3 / 2) (by norm_num)).p1
  have inv' : rk (ν.prod (stdGaussian E)) (Fs s (nb ξ) (Kb ξ h) h c √(1 - exp (-2 * γ * h))) ∘ₘ μ = μ := by
    have := inv
    rw [Pa, step_eq hN] at this
    rw [hc]; exact this
  refine core w0 w1 m0 hN hν sH l0 hl hΛ h0 hγ hH hc c2 cs cξ n0 hn ℓ0 hℓ ρ0 hρ ε0 ε1 score hS S0 hz a0 hA ha f2 inv M₄0
    (fun I V q q3 D t t1 hk => ?_) hd hδ hL hθ hQ hr hF hP hη small
  have W := en_mean D q3 pot c2 f2 hk
  have f4 := four (a := a) (Z := Z) (n₁ := h * n₀) (Υ := Υ) pot c2 c1 hσ cs N.cn N.cK hν pn ps N.mean (firm_alg w0 w1 m0 hN h) (fun y => by
      have k : ∀ b : (J → ι) × (J → ι), pp (pr w) b * ‖h • nb ξ b y‖ ^ 2 = h ^ 2 * (pp (pr w) b * ‖nb ξ b y‖ ^ 2) := fun b => by
        rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
      simp only [k]
      rw [← mul_sum, nb_sq w0 w1 m0 hN, hZ, mul_pow, mul_div_assoc]
      have : ∑ i, w i * ‖ξ i y‖ ^ 2 ≤ n₀ ^ 2 := by
        calc _ ≤ ∑ i, w i * n₀ ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hn i y) 2) (w0 i)
          _ = _ := by rw [← sum_mul, w1, one_mul]
      gcongr) (fun b y => by
      rw [norm_smul, norm_eq_abs, abs_of_pos h0]; gcongr; exact nb_le hN hn b y) (fun y v => by
      refine le_trans ?_ (loss_at pn ps N D.st.mean hA y v)
      gcongr; linarith) a0.le (by rw [← hd]; exact d1) (by rw [hσ, ← hd]; exact hΥ) f2 inv' W
  refine f4.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_pow t M₄ 2, M₄2, hσ, ← hd]
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ t1
  have y0 : 0 ≤ 1.5 * (h * n₀) ^ 2 * Z + Υ ^ 2 / 45 := by positivity
  have y1 := mul_le_mul_of_nonneg_right t2 y0
  calc _ ≤ 29 / (1 - c ^ 2 + a) * (t ^ 2 * (2.1 * d * Υ + 1.5 * (h * n₀) ^ 2 * Z + Υ ^ 2 / 45)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = _ := by ring

end RTS.GsrRule
