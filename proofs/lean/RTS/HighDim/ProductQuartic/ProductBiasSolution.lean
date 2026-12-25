import RTS.HighDim.ProductQuartic.CoordinateIntegrationByParts

/-!
# The one-coordinate equation has a solution (paper: `res:product-quartic`(ii))

If `L₁` decreases on `(-∞, 0]` and increases on `[0, ∞)` and every `exp(-ε L₁)` is integrable, then `ψ'' - L₁' ψ' = L₁ - E L₁`
has a solution
whose derivative `ψ'(x) = e^{L₁(x)} ∫_{-∞}^x (L₁ - E L₁) e^{-L₁}` grows at most like `e^{ε L₁}` for every `ε > 0` (`sol_exists`).
Both `x²/2` and `x²/2 + x⁴/4` satisfy the assumptions.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

namespace RTS.MeanSol

open MeanStart MeanResponse MeanShadow MeanIbp MeanAmplitude
open PairLaw (mu En)
open MeanFree (Po)

variable {L l l1 : ℝ → ℝ}

theorem mono (P : Po L l l1) (U : ∀ x, 0 ≤ x * l x) : MonotoneOn L (Ici 0) ∧ AntitoneOn L (Iic 0) := by
  constructor
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) P.cL.continuousOn (fun x _ =>
      (P.d0 x).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(P.d0 x).deriv]
    exact nonneg_of_mul_nonneg_right (U x) hx
  · refine antitoneOn_of_deriv_nonpos (convex_Iic 0) P.cL.continuousOn (fun x _ =>
      (P.d0 x).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [interior_Iic] at hx
    rw [(P.d0 x).deriv]
    have : x < 0 := hx
    nlinarith [U x]

theorem zero_mean (P : Po L l l1) : Integrable (fun y => (L y - ∫ x, L x ∂pr L) * exp (-L y)) ∧
    ∫ y, (L y - ∫ x, L x ∂pr L) * exp (-L y) = 0 := by
  have pr' := prob_pr P
  have I := pr_int P (f := fun x => L x - ∫ x, L x ∂pr L) ((Fam.pot P).sub (Fam.const P _))
  have z : ∫ y, (L y - ∫ x, L x ∂pr L) ∂pr L = 0 := by
    rw [integral_sub (pr_int P (Fam.pot P)) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  generalize ∫ x, L x ∂pr L = m at *
  have a := (integrable_tilted_iff (int_L P) _).mp I
  simp only [smul_eq_mul] at a
  refine ⟨a.congr (.of_forall fun y => mul_comm _ _), ?_⟩
  rw [integral_tilted] at z
  have e : ∀ x, (exp (-L x) / ∫ x, exp (-L x)) • (L x - m) = (∫ x, exp (-L x))⁻¹ * ((L x - m) * exp (-L x)) := fun x => by
    rw [smul_eq_mul]; ring
  simp only [e] at z
  rw [integral_const_mul] at z
  have Z : 0 < ∫ x, exp (-L x) := integral_exp_pos (int_L P)
  exact (mul_eq_zero.mp z).resolve_left (inv_pos.mpr Z).ne'

/-- The tail bound for `0 < ε ≤ 1`. -/
theorem tail (P : Po L l l1) (I : ∀ ε > 0, Integrable fun x => exp (-(ε * L x))) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ (s : Set ℝ) (x : ℝ), MeasurableSet s → (∀ y ∈ s, L x ≤ L y) →
      |∫ y in s, (L y - ∫ x, L x ∂pr L) * exp (-L y)| ≤ C * exp (-((1 - ε) * L x)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, L x ∂pr L := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨b, hb⟩ := P.low
  have J := I (ε / 2) (by positivity)
  obtain ⟨K, hK⟩ : ∃ K, K = (|b| + |m| + 2 / ε) * exp (ε / 2 * |b|) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have g : ∀ y, |L y - m| ≤ K * exp (ε / 2 * L y) := fun y => by
    have h := hb y
    have e1 : 1 ≤ exp (ε / 2 * (L y + |b|)) := one_le_exp (by have := neg_abs_le b; have : 0 ≤ L y + |b| := by linarith
                                                              positivity)
    have e2 : L y + |b| ≤ 2 / ε * exp (ε / 2 * (L y + |b|)) := by
      have := add_one_le_exp (ε / 2 * (L y + |b|))
      rw [div_mul_eq_mul_div, le_div_iff₀ h0]; linarith
    have e3 : |L y - m| ≤ (L y + |b|) + (|b| + |m|) := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le b, neg_abs_le m, le_abs_self m, abs_nonneg b, abs_nonneg m]
    have s : exp (ε / 2 * |b|) * exp (ε / 2 * L y) = exp (ε / 2 * (L y + |b|)) := by rw [← exp_add]; congr 1; ring
    rw [hK, mul_assoc, s]
    have : |b| + |m| ≤ (|b| + |m|) * exp (ε / 2 * (L y + |b|)) := le_mul_of_one_le_right (by positivity) e1
    linarith
  refine ⟨K * ∫ y, exp (-(ε / 2 * L y)), mul_nonneg K0 (integral_nonneg fun _ => (exp_pos _).le), fun s x ms hs => ?_⟩
  have J2 := J.const_mul (K * exp (-((1 - ε) * L x)))
  have b1 : ‖∫ y in s, (L y - m) * exp (-L y)‖ ≤ ∫ y in s, K * exp (-((1 - ε) * L x)) * exp (-(ε / 2 * L y)) := by
    refine norm_integral_le_of_norm_le J2.integrableOn ((ae_restrict_iff' ms).mpr (.of_forall fun y hy => ?_))
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _)]
    calc |L y - m| * exp (-L y) ≤ K * exp (ε / 2 * L y) * exp (-L y) := by gcongr; exact g y
      _ = K * (exp (-((1 - ε) * L y)) * exp (-(ε / 2 * L y))) := by
        rw [mul_assoc, ← exp_add, ← exp_add]; congr 2; ring
      _ ≤ K * (exp (-((1 - ε) * L x)) * exp (-(ε / 2 * L y))) := by
        have : (1 - ε) * L x ≤ (1 - ε) * L y := mul_le_mul_of_nonneg_left (hs y hy) (by linarith)
        gcongr
      _ = _ := by ring
  refine b1.trans ((setIntegral_le_integral J2 (.of_forall fun y => by positivity)).trans (le_of_eq ?_))
  rw [integral_const_mul]; ring

theorem sol_exists (P : Po L l l1) (U : ∀ x, 0 ≤ x * l x) (I : ∀ ε > 0, Integrable fun x => exp (-(ε * L x))) :
    ∃ ψ p q, Sol L l ψ p q := by
  obtain ⟨F0, F1⟩ := zero_mean P
  obtain ⟨M1, M2⟩ := mono P U
  have T := fun ε h0 h1 => tail P I (ε := ε) h0 h1
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, L x ∂pr L := ⟨_, rfl⟩
  rw [← hm] at F0 F1
  simp only [← hm] at T
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun y => (L y - m) * exp (-L y) := ⟨_, rfl⟩
  have cf : Continuous f := by rw [hf]; exact (P.cL.sub continuous_const).mul P.cL.neg.rexp
  have If : Integrable f := by rw [hf]; exact F0
  have Zf : ∫ y, f y = 0 := by rw [hf]; exact F1
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, p = fun x => exp (L x) * ((∫ y in Iic (0 : ℝ), f y) + ∫ y in (0 : ℝ)..x, f y) := ⟨_, rfl⟩
  have pe : ∀ x, p x = exp (L x) * ∫ y in Iic x, f y := fun x => by
    rw [hp]; beta_reduce
    rw [← intervalIntegral.integral_Iic_sub_Iic If.integrableOn If.integrableOn]; ring
  have pe2 : ∀ x, p x = -(exp (L x) * ∫ y in Ioi x, f y) := fun x => by
    have := intervalIntegral.integral_Iic_add_Ioi (b := x) If.integrableOn If.integrableOn
    rw [Zf] at this
    rw [pe, show ∫ y in Iic x, f y = -∫ y in Ioi x, f y by linarith]; ring
  have dp : ∀ x, HasDerivAt p (l x * p x + (L x - m)) x := fun x => by
    have d := ((P.d0 x).exp).fun_mul ((cf.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (∫ y in Iic (0 : ℝ), f y))
    rw [hp]
    refine d.congr_deriv ?_
    have : f x = (L x - m) * exp (-L x) := by rw [hf]
    have s : exp (L x) * exp (-L x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [this]; linear_combination (L x - m) * s
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun x => (dp x).continuousAt
  refine ⟨fun x => ∫ y in (0 : ℝ)..x, p y, p, fun x => l x * p x + (L x - m), fun x =>
    (cp.integral_hasStrictDerivAt 0 x).hasDerivAt, dp,
    fun x => by rw [← hm]; ring, fun ε hε => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min ε 1 := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; exact lt_min hε one_pos
  obtain ⟨C, C0, hC⟩ := T δ δ0 (by rw [hδ]; exact min_le_right _ _)
  obtain ⟨b, hb⟩ := P.low
  have δε : δ ≤ ε := by rw [hδ]; exact min_le_left _ _
  refine ⟨C * exp (-((ε - δ) * b)), fun x => ?_⟩
  have key : |p x| ≤ exp (L x) * (C * exp (-((1 - δ) * L x))) := by
    rcases le_total 0 x with h | h
    · rw [pe2, abs_neg, abs_mul, abs_of_pos (exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have := hC (Ioi x) x measurableSet_Ioi fun y hy => M1 h (h.trans (le_of_lt hy)) (le_of_lt hy)
      rw [hf]; exact this
    · rw [pe, abs_mul, abs_of_pos (exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have := hC (Iic x) x measurableSet_Iic fun y hy => M2 (le_trans hy h) h hy
      rw [hf]; exact this
  refine key.trans ?_
  have e : exp (L x) * (C * exp (-((1 - δ) * L x))) = C * exp (δ * L x) := by
    rw [mul_left_comm, ← exp_add]; congr 2; ring
  rw [e, mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) C0
  nlinarith [mul_le_mul_of_nonneg_left (hb x) (sub_nonneg.mpr δε)]

/-- The Gaussian weight bounds both examples. -/
theorem int_exp {L : ℝ → ℝ} (cL : Continuous L) (h : ∀ x, x ^ 2 / 2 ≤ L x) {ε : ℝ} (hε : 0 < ε) : Integrable fun x =>
    exp (-(ε * L x)) := by
  refine (integrable_exp_neg_mul_sq (b := ε / 2) (by positivity)).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_eq_abs, abs_of_pos (exp_pos _)]
  refine exp_le_exp.mpr ?_
  nlinarith [mul_le_mul_of_nonneg_left (h x) hε.le]

/-- **The product quartic satisfies the assumption of `MeanCoef.coef_limit`.** -/
theorem quartic_sol : ∃ ψ p q, Sol L4 l4 ψ p q :=
  sol_exists po4 (fun x => by simp only [l4]; nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)])
    fun _ hε => int_exp po4.cL (fun x => by simp only [L4]; nlinarith [sq_nonneg (x ^ 2)]) hε

/-- So does the Gaussian, where `ψ₁ = -x²/4`. -/
theorem gauss_sol : Sol (fun x : ℝ => x ^ 2 / 2) (fun x => x) (fun x => -(x ^ 2 / 4)) (fun x => -(x / 2)) (fun _ => -(1 / 2))
    where
  d1 x := by
    have := ((hasDerivAt_pow 2 x).div_const 4).fun_neg
    exact this.congr_deriv (by push_cast; ring)
  d2 x := ((hasDerivAt_id x).div_const 2).fun_neg
  eq x := by
    have : ∫ x : ℝ, x ^ 2 / 2 ∂pr (fun x : ℝ => x ^ 2 / 2) = 1 / 2 := by
      rw [MeanGauss.pr_gauss, integral_div, PairMeans.gauss_two.1]
    rw [this]; ring
  gr ε hε := by
    refine ⟨1 + 1 / ε, fun x => ?_⟩
    have h1 : 1 ≤ exp (ε * (x ^ 2 / 2)) := one_le_exp (by positivity)
    have h2 : x ^ 2 / 2 ≤ 1 / ε * exp (ε * (x ^ 2 / 2)) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hε]; linarith [add_one_le_exp (ε * (x ^ 2 / 2))]
    have h3 : |-(x / 2)| ≤ 1 + x ^ 2 / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
    linarith

end RTS.MeanSol
