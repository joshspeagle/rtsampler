import RTS.Models.ModelAlgorithm.ModelDataScores

/-!
# An explicit check (paper: `thm:models`)

The check of this module uses the state only: the algorithm goes back to a fixed state when `|x|² + |v|² > r h`. `check_radius` shows
that every radius function `r` with `r h / log (1 / h) → ∞` and `r h / log (1 / h) ^ 2 → 0` satisfies the condition
`MdlRunRegion.Check` if the scores of the data points and their first derivatives are at most `C e^{C |x|}`. `radius` is the example
`r h = K log (1 / h) ^ (3 / 2)`. `gauge_sq` says that `|x|²` is a gauge if `L(x) ≥ c |x|² - C`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunRadius

open MdlDefs GrowCut GrowBatch GrowData MdlRunLevel MdlRunRegion MdlRunBatch

/-! ### The radius -/

/-- The radius `K log (1 / h) ^ (3 / 2)` of the check. -/
noncomputable def radius (K h : ℝ) : ℝ := K * log (1 / h) ^ (3 / 2 : ℝ)

theorem radius_top {K : ℝ} (K0 : 0 < K) : Tendsto (fun h => radius K h / log (1 / h)) (𝓝[>] 0) atTop := by
  have t := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_atTop K0).comp log_top
  refine t.congr' ?_
  filter_upwards [log_top.eventually_gt_atTop 0] with h h0
  rw [Function.comp_apply, radius, mul_div_assoc]
  congr 1
  rw [eq_div_iff h0.ne']
  nth_rewrite 2 [← rpow_one (log (1 / h))]
  rw [← rpow_add h0]; norm_num

theorem radius_small (K : ℝ) : Tendsto (fun h => radius K h / log (1 / h) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have t := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K).comp log_top
  rw [mul_zero] at t
  refine t.congr' ?_
  filter_upwards [log_top.eventually_gt_atTop 0] with h h0
  rw [Function.comp_apply, radius, mul_div_assoc]
  congr 1
  rw [eq_div_iff (by positivity), ← rpow_natCast, ← rpow_add h0]; norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Type*} [Fintype J] {ι : Type*} [Fintype ι] {L : E → ℝ} {F : E → E} {w : ι → ℝ} {g : ι → E → E}

/-- `|x|²` is a gauge for potentials that grow at least quadratically. -/
theorem gauge_sq {c C : ℝ} (c0 : 0 < c) (one : ∀ x, 1 ≤ L x) (low : ∀ x, c * ‖x‖ ^ 2 - C ≤ L x) : Gauge L fun x => ‖x‖ ^ 2 := by
  refine ⟨contDiff_norm_sq ℝ, fun x => sq_nonneg _, (1 + |C|) / c, fun x => ?_⟩
  have a := one x
  have b := low x
  have d := le_abs_self C
  have e := mul_nonneg (abs_nonneg C) (by linarith : 0 ≤ L x)
  rw [div_mul_eq_mul_div, le_div_iff₀ c0]
  linarith

/-- **Everything that occurs in one step grows at most exponentially** if the scores and their first derivatives do. -/
theorem size_le [DecidableEq J] [FiniteDimensional ℝ E] (P : Split L F w g) (hN : 2 ≤ Fintype.card J) {C : ℝ} (C0 : 0 ≤ C)
    (b0 : ∀ i x, ‖g i x‖ ≤ C * exp (C * ‖x‖)) (b1 : ∀ i x, ‖fderiv ℝ (g i) x‖ ≤ C * exp (C * ‖x‖)) :
    ∃ D, 0 ≤ D ∧ ∀ x, size L (fun x => ‖x‖ ^ 2) F (ms w g) (nB (J := J) (er w g)) (SB (er w g)) (fun x => ∑ i, ‖er w g i x‖ ^ 2) x ≤
      D * exp (D * ‖x‖) := by
  obtain ⟨ℓ, hℓ⟩ := P.model.lip
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Fintype.card ((J → ι) × (J → ι)) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = Fintype.card ι := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have I0 : 0 ≤ I := by rw [hI]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = ‖F 0‖ + |ℓ| + 3 * C + 2 + B * (2 * C) + B * (2 * C ^ 2) + I * (4 * C ^ 2) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  refine ⟨T + (2 * C + 1), by positivity, fun x => ?_⟩
  have x0 := norm_nonneg x
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C * exp (C * ‖x‖) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have wsum : ∀ a : ι → ℝ, (∀ i, a i ≤ Q) → ∑ i, w i * a i ≤ Q := fun a ha => by
    calc _ ≤ ∑ i, w i * Q := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (P.w0 i)
      _ = Q := by rw [← sum_mul, P.w1, one_mul]
  have h5 : ‖ms w g x‖ ≤ Q := (norm_sum_le _ _).trans ((sum_le_sum fun i _ => le_of_eq (by
    rw [norm_smul, Real.norm_of_nonneg (P.w0 i)])).trans (wsum (fun i => ‖g i x‖) fun i => hQ ▸ b0 i x))
  have h1 : ‖F x‖ ≤ ‖F 0‖ + |ℓ| * ‖x‖ := by
    have := (hℓ x 0).trans (mul_le_mul_of_nonneg_right (le_abs_self ℓ) (norm_nonneg _))
    rw [sub_zero] at this
    linarith [norm_sub_norm_le (F x) (F 0)]
  have h2 : ‖fderiv ℝ L x‖ ≤ Q := (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (ms w g x)) fun u => by
    rw [P.mean, norm_neg]; exact norm_inner_le_norm _ _).trans h5
  have h3 : ‖fderiv ℝ (fun x : E => ‖x‖ ^ 2) x‖ ≤ 2 * ‖x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
    have := norm_inner_le_norm (𝕜 := ℝ) x u
    calc _ = 2 * ‖⟪x, u⟫‖ := by simp [two_mul, two_smul, ← two_mul, abs_mul]
      _ ≤ 2 * (‖x‖ * ‖u‖) := by gcongr
      _ = _ := by ring
  have dm : HasFDerivAt (ms w g) (∑ i, w i • fderiv ℝ (g i) x) x := by
    have := HasFDerivAt.fun_sum (u := univ) fun i (_ : i ∈ univ) =>
      (((P.smooth i).differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt.const_smul (w i)
    exact this
  have h4 : ‖fderiv ℝ (fderiv ℝ L) x‖ ≤ Q := by
    have e : fderiv ℝ L = fun y => innerSL ℝ (-(ms w g y)) := by
      funext y; ext u
      rw [P.mean, ← inner_neg_left]; rfl
    have d : HasFDerivAt (fun y => (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (-(ms w g y)))
        ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp (-(∑ i, w i • fderiv ℝ (g i) x))) x :=
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp x dm.neg
    rw [e, d.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg _)).trans ?_
    rw [one_mul, norm_neg]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => le_of_eq (by
      rw [norm_smul, Real.norm_of_nonneg (P.w0 i)])).trans (wsum (fun i => ‖fderiv ℝ (g i) x‖) fun i => hQ ▸ b1 i x))
  have h6 : ∀ i, ‖er w g i x‖ ≤ 2 * Q := fun i => by
    have a : ‖g i x‖ ≤ Q := hQ ▸ b0 i x
    exact (norm_sub_le _ _).trans (by linarith)
  have h7 : ∑ b : (J → ι) × (J → ι), ‖nB (er w g) b x‖ ≤ B * (2 * Q) := by
    refine (sum_le_card_nsmul univ _ (2 * Q) fun b _ => nv_le hN h6 b).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, card_univ, hB]
  have R : ∀ a : J → ι, ‖CutSharp.Rb (fun i => er w g i x) 1 a‖ ≤ 2 * Q ^ 2 := fun a => by
    refine nn_norm (by positivity) Rb_sy (Rb_nn hN) fun v => (Rb_top hN h6 v).trans (le_of_eq ?_)
    ring
  have h8 : ∑ b : (J → ι) × (J → ι), ‖SB (er w g) b x‖ ≤ B * (2 * Q ^ 2) := by
    refine (sum_le_card_nsmul univ _ (2 * Q ^ 2) fun b _ => ?_).trans (le_of_eq ?_)
    · rw [SB, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_add_le (CutSharp.Rb (fun i => er w g i x) 1 b.1) (CutSharp.Rb (fun i => er w g i x) 1 b.2), R b.1, R b.2]
    · rw [nsmul_eq_mul, card_univ, hB]
  have h9 : ∑ i, ‖er w g i x‖ ^ 2 ≤ I * (4 * Q ^ 2) := by
    refine (sum_le_card_nsmul univ _ (4 * Q ^ 2) fun i _ => ?_).trans (le_of_eq ?_)
    · calc _ ≤ (2 * Q) ^ 2 := by gcongr; exact h6 i
        _ = _ := by ring
    · rw [nsmul_eq_mul, card_univ, hI]
  -- all terms in one exponential
  obtain ⟨X, hX⟩ : ∃ X, X = exp ((2 * C + 1) * ‖x‖) := ⟨_, rfl⟩
  have X1 : 1 ≤ X := by rw [hX]; exact one_le_exp (by positivity)
  have k1 : ‖x‖ ≤ X := by
    have : exp ‖x‖ ≤ X := by rw [hX]; exact exp_le_exp.mpr (by nlinarith)
    linarith [add_one_le_exp ‖x‖]
  have k2 : Q ≤ C * X := by rw [hQ, hX]; gcongr; linarith
  have k3 : Q ^ 2 ≤ C ^ 2 * X := by
    rw [hQ, hX, mul_pow, ← exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg C)
    push_cast; linarith
  have s1 : size L (fun x => ‖x‖ ^ 2) F (ms w g) (nB (J := J) (er w g)) (SB (er w g)) (fun x => ∑ i, ‖er w g i x‖ ^ 2) x ≤
      T * X := by
    have u1 : ‖F 0‖ ≤ ‖F 0‖ * X := le_mul_of_one_le_right (norm_nonneg _) X1
    have u2 : |ℓ| * ‖x‖ ≤ |ℓ| * X := by gcongr
    have u3 : B * (2 * Q) ≤ B * (2 * (C * X)) := by gcongr
    have u4 : B * (2 * Q ^ 2) ≤ B * (2 * (C ^ 2 * X)) := by gcongr
    have u5 : I * (4 * Q ^ 2) ≤ I * (4 * (C ^ 2 * X)) := by gcongr
    have : T * X = ‖F 0‖ * X + |ℓ| * X + 3 * (C * X) + 2 * X + B * (2 * (C * X)) + B * (2 * (C ^ 2 * X)) +
      I * (4 * (C ^ 2 * X)) := by rw [hT]; ring
    unfold size
    beta_reduce
    linarith
  refine s1.trans ?_
  calc T * X ≤ (T + (2 * C + 1)) * X := by gcongr; linarith
    _ ≤ _ := by
      rw [hX]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) x0)) (by positivity)

variable {β : Type*} [Fintype β] {s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {A : E → ℝ}

/-- **Radii between `log (1 / h)` and `log (1 / h) ^ 2`** satisfy the condition on the level of the check. -/
theorem check_radius {D : ℝ} (D0 : 0 ≤ D) (hD : ∀ x, size L (fun x => ‖x‖ ^ 2) F s n S A x ≤ D * exp (D * ‖x‖)) {r : ℝ → ℝ}
    (top : Tendsto (fun h => r h / log (1 / h)) (𝓝[>] 0) atTop)
    (small : Tendsto (fun h => r h / log (1 / h) ^ 2) (𝓝[>] 0) (𝓝 0)) : Check L (fun x => ‖x‖ ^ 2) F s n S A r := by
  refine ⟨top, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / (32 * (D + 1)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : δ * (D + 1) = 1 / 32 := by rw [hδ]; field_simp
  filter_upwards [small.eventually_lt_const (by positivity : 0 < δ ^ 2 / 2), log_top.eventually_ge_atTop (3 / δ),
    log_top.eventually_ge_atTop (32 * D), small_one] with h a1 a2 a3 a4 z hz
  obtain ⟨t, ht⟩ : ∃ t, t = log (1 / h) := ⟨_, rfl⟩
  rw [← ht] at a1 a2 a3
  have d3 : 3 ≤ δ * t := by rwa [div_le_iff₀ δ0, mul_comm] at a2
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) a2
  rw [div_lt_iff₀ (by positivity)] at a1
  have b1 : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ (δ * t) ^ 2 := by
    have : 6 ≤ (δ * t) ^ 2 := by nlinarith
    unfold Nm at hz
    linarith [mul_pow δ t 2]
  have b2 : ‖z.1‖ ≤ δ * t := abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖z.2‖]) (by positivity) |>.2
  have b3 : ‖z.2‖ ≤ δ * t := abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖z.1‖]) (by positivity) |>.2
  have e1 : h ^ (-(1 / 16 : ℝ)) = exp (t / 32) * exp (t / 32) := by
    have : log (1 / h) = -log h := by rw [one_div, log_inv]
    rw [rpow_def_of_pos a4.1, ht, this, ← exp_add]; congr 1; ring
  have b4 : D * ‖z.1‖ ≤ t / 32 := by
    calc D * ‖z.1‖ ≤ D * (δ * t) := by gcongr
      _ ≤ (D + 1) * (δ * t) := by gcongr; linarith
      _ = δ * (D + 1) * t := by ring
      _ = _ := by rw [δ1]; ring
  have b5 : δ * t ≤ t / 32 := by
    calc δ * t ≤ δ * (D + 1) * t := by gcongr; exact le_mul_of_one_le_right δ0.le (by linarith)
      _ = _ := by rw [δ1]; ring
  have b6 := add_one_le_exp (t / 32)
  rw [e1]
  calc ‖z.2‖ + size L (fun x => ‖x‖ ^ 2) F s n S A z.1 ≤ t / 32 + D * exp (t / 32) := by
        gcongr
        · exact b3.trans b5
        · exact (hD _).trans (by gcongr)
    _ ≤ exp (t / 32) * exp (t / 32) := by nlinarith [exp_pos (t / 32), one_le_exp (by positivity : 0 ≤ t / 32)]

end RTS.MdlRunRadius
