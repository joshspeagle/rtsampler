import RTS.LargeData.GaussianRates.BatchCloseToMode

/-!
# The mean damping removes a fixed share of the velocity (paper: `thm:large-data`, `alg:directional`)

The algorithm estimates the covariance of the kick noise from two halves of the batch and cuts the eigenvalues at `3/2`. If the scores are bounded, the
estimates are bounded, and the cut keeps a fixed share of them (`cut_low`). Their mean is the covariance of the kick noise. So the mean damping `A` satisfies
`α |v|² ≤ v·(v - A v)` with an explicit `α > 0`, if the covariance has a lower bound (`gap`). Every single batch damps firmly (`firm`).
-/

open Finset Real
open scoped RealInnerProductSpace

namespace RTS.BigDataGap

open AlgoTwo CutRule BatchVar CutSharp RateCut RateBatch RateAlgo

section cut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The mean of the damping matrices from two estimates. -/
theorem mean_Ks {B : Type*} [Fintype B] {p : B → ℝ} {C₁ C₂ : B → E →L[ℝ] E} (p1 : ∑ b, p b = 1) (v : E) :
    v - ∑ b, p b • Ks C₁ C₂ b v = (1 / 2 : ℝ) • XM p C₁ C₂ v := by
  have k : ∀ b, p b • Ks C₁ C₂ b v = p b • v - (1 / 2 : ℝ) • (p b • Xm (C₁ b) (C₂ b) v) := fun b => by
    change p b • (v - (1 / 2 : ℝ) • Xm (C₁ b) (C₂ b) v) = _; module
  simp only [k]
  rw [sum_sub_distrib, ← sum_smul, p1, one_smul, ← smul_sum, XM_apply]; abel

variable [FiniteDimensional ℝ E]

/-- The cut at `ω` keeps at least the share `min 1 (ω / Z)` of a matrix between `0` and `Z`. -/
theorem cut_low {R : E →L[ℝ] E} {ω Z : ℝ} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (nR : ∀ x, 0 ≤ ⟪R x, x⟫) (ω0 : 0 < ω) (Z0 : 0 < Z)
    (hZ : ∀ x, ⟪R x, x⟫ ≤ Z * ‖x‖ ^ 2) (e : E) : min 1 (ω / Z) * ⟪R e, e⟫ ≤ ⟪cutm ω R e, e⟫ := by
  have t0 : 0 ≤ min 1 (ω / Z) := by positivity
  have k : ∀ i, min 1 (ω / Z) * ev R i ≤ min (ev R i) ω := fun i => by
    have a := ev_nonneg sR nR i
    have b := hZ (eb R i)
    rw [← ev_form sR, (eb R).orthonormal.1 i, one_pow, mul_one] at b
    refine le_min ?_ ?_
    · calc _ ≤ 1 * ev R i := by gcongr; exact min_le_left _ _
        _ = _ := one_mul _
    · calc _ ≤ ω / Z * Z := by gcongr; exact min_le_right _ _
        _ = ω := by field_simp
  conv_lhs => rw [← spec sR e]
  rw [cutm, diag_form, diag_form, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (k i) (sq_nonneg _)

end cut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type*} [Fintype J] {ι : Type*} [Fintype ι]

/-- The estimate of one half is bounded if the scores are bounded. -/
theorem half_le {ξ : ι → E} {h B : ℝ} (hN : 2 ≤ Fintype.card J) (hn : ∀ i, |h| * ‖ξ i‖ ≤ B) (β : J → ι) (x : E) :
    ⟪Rb ξ h β x, x⟫ ≤ B ^ 2 / 2 * ‖x‖ ^ 2 := by
  classical
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Fintype.card J := ⟨_, rfl⟩
  rw [← hq] at N2
  have q1 : 1 ≤ q - 1 := by linarith
  have a : ∑ j, ⟪ξ (β j) - av ξ β, x⟫ ^ 2 ≤ (∑ j, ‖ξ (β j)‖ ^ 2) * ‖x‖ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (dev_le (by omega) ξ β) (sq_nonneg _))
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_pow, ← sq_abs]
    gcongr; exact abs_real_inner_le_norm _ _
  have b : h ^ 2 * ∑ j, ‖ξ (β j)‖ ^ 2 ≤ q * B ^ 2 := by
    rw [mul_sum, hq, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun j _ => ?_
    rw [← sq_abs h, ← mul_pow]
    gcongr; exact hn (β j)
  have e : ⟪Rb ξ h β x, x⟫ = 1 / 2 * ⟪Zh ξ h β x, x⟫ := by
    change ⟪(1 / 2 : ℝ) • Zh ξ h β x, x⟫ = _
    rw [real_inner_smul_left]
  rw [e, Zh_form, ← hq]
  have c : h ^ 2 / (q * (q - 1)) * ∑ j, ⟪ξ (β j) - av ξ β, x⟫ ^ 2 ≤ B ^ 2 * ‖x‖ ^ 2 :=
    calc _ ≤ h ^ 2 / (q * (q - 1)) * ((∑ j, ‖ξ (β j)‖ ^ 2) * ‖x‖ ^ 2) := by gcongr
      _ = (h ^ 2 * ∑ j, ‖ξ (β j)‖ ^ 2) * ‖x‖ ^ 2 / (q * (q - 1)) := by ring
      _ ≤ q * B ^ 2 * ‖x‖ ^ 2 / (q * 1) := by gcongr
      _ = _ := by field_simp
  linarith

variable [FiniteDimensional ℝ E] [DecidableEq J] {w : ι → ℝ} {ξ : ι → E → E} {y : E}

section

variable (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ξ i y = 0) (hN : 2 ≤ Fintype.card J)
include w0 w1 m0 hN

/-- **Every batch damps firmly.** -/
theorem firm (h : ℝ) (b : (J → ι) × (J → ι)) (v : E) : ‖Kb ξ h b y v‖ ^ 2 ≤ ⟪Kb ξ h b y v, v⟫ := by
  exact firm_one ((half_scale (half_batch (J := J) (h := 1) w0 w1 m0 hN) h).pair (ω := 3 / 2) (by norm_num)) (by norm_num) b v

/-- **The mean damping removes a fixed share of the velocity.** `B` bounds the kicks from single data, and `s` is a lower bound of their covariance. -/
theorem gap {h B s : ℝ} (B0 : 0 < B) (hn : ∀ i, |h| * ‖ξ i y‖ ≤ B) (low : ∀ v, s * ‖v‖ ^ 2 ≤ h ^ 2 * ∑ i, w i * ⟪ξ i y, v⟫ ^ 2) (v : E) :
    min 1 (3 / B ^ 2) * (s / (4 * Fintype.card J)) * ‖v‖ ^ 2 ≤ ⟪v - ∑ b : (J → ι) × (J → ι), pp (pr w) b • Kb ξ h b y v, v⟫ := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have T := half_scale (half_batch (J := J) (h := 1) w0 w1 m0 hN) h
  have P := T.pair (ω := 3 / 2) (by norm_num)
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have sc : ∀ β : J → ι, h ^ 2 • Rb (fun i => ξ i y) 1 β = Rb (fun i => ξ i y) h β := fun β => CutSharp.Rb_scale _ h β
  have e1 : v - ∑ b : (J → ι) × (J → ι), pp (pr w) b • Kb ξ h b y v = (1 / 2 : ℝ) •
      XM (pp (pr w)) (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (h ^ 2 • Rb (fun i => ξ i y) 1 b.1))
        (fun b => cutm (3 / 2) (h ^ 2 • Rb (fun i => ξ i y) 1 b.2)) v := mean_Ks P.p1 v
  have t0 : 0 ≤ min 1 (3 / B ^ 2) := by positivity
  have a : min 1 (3 / B ^ 2) * ∑ β : J → ι, pr w β * ⟪Rb (fun i => ξ i y) h β v, v⟫ ≤
      ⟪Cm (pr w) (fun β : J → ι => h ^ 2 • Rb (fun i => ξ i y) 1 β) (3 / 2) v, v⟫ := by
    rw [Cm_apply, sum_inner, mul_sum]
    refine sum_le_sum fun β _ => ?_
    rw [real_inner_smul_left, ← mul_assoc, mul_comm _ (pr w β), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (T.p0 β)
    have k := cut_low (ω := 3 / 2) (Z := B ^ 2 / 2) (T.sym β) (T.nn β) (by norm_num) (by positivity)
      (fun x => by rw [sc]; exact half_le hN hn β x) v
    have z : (3 : ℝ) / 2 / (B ^ 2 / 2) = 3 / B ^ 2 := by field_simp
    rw [z, sc] at k
    rw [sc]; exact k
  rw [half_cov w0 w1 m0 hN, real_inner_smul_left, Cv_form] at a
  rw [e1, real_inner_smul_left, form P]
  have u := P.U_nonneg v
  have l : s / (4 * Fintype.card J) * ‖v‖ ^ 2 ≤ 1 / 2 * (h ^ 2 / (2 * Fintype.card J) * ∑ i, w i * ⟪ξ i y, v⟫ ^ 2) := by
    calc _ = s * ‖v‖ ^ 2 / (4 * Fintype.card J) := by ring
      _ ≤ (h ^ 2 * ∑ i, w i * ⟪ξ i y, v⟫ ^ 2) / (4 * Fintype.card J) := div_le_div_of_nonneg_right (low v) (by positivity)
      _ = _ := by ring
  calc _ = min 1 (3 / B ^ 2) * (s / (4 * Fintype.card J) * ‖v‖ ^ 2) := by ring
    _ ≤ min 1 (3 / B ^ 2) * (1 / 2 * (h ^ 2 / (2 * Fintype.card J) * ∑ i, w i * ⟪ξ i y, v⟫ ^ 2)) := by gcongr
    _ = 1 / 2 * (min 1 (3 / B ^ 2) * (h ^ 2 / (2 * Fintype.card J) * ∑ i, w i * ⟪ξ i y, v⟫ ^ 2)) := by ring
    _ ≤ _ := by linarith

end

end RTS.BigDataGap
