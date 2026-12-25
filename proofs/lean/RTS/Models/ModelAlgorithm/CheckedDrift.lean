import RTS.Models.ModelAlgorithm.CheckedRegionDrift

/-!
# The drift of the second chain, on the region and on the whole space (paper: `thm:models`)

`stp` checks that one step from a state of the region satisfies the bounds of `MdlRunWeight.Stp`. `region_drift` averages the energy
balance over the batch and the refresh. `drift` is the drift inequality of the second chain.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunFall

open MdlDefs StepExpansion RandomStep KineticRefresh RefreshExpansion StepSplitting SplitStep ChainStep
  StationaryLaw MdlRunVel MdlRunLevel MdlRunReset MdlRunRegion MdlRunChain MdlRunWeight MdlRunDrift
open GrowKernel (Msr)

/-- The coefficients of the refresh. -/
theorem coef {γ h : ℝ} (g : 0 < γ) (h0 : 0 < h) : 1 - γ * h ≤ ca γ h ∧ ca γ h ^ 2 = 1 - cs γ h ^ 2 ∧ cs γ h ^ 2 ≤ 2 * γ * h ∧
    2 * γ * h - 2 * γ ^ 2 * h ^ 2 ≤ cs γ h ^ 2 := by
  have e := cs_sq g h0.le
  have s : cs γ h ^ 2 = 1 - exp (-(2 * γ * h)) := by
    rw [cs, sq_sqrt (by linarith [exp_le_one_iff.mpr (by nlinarith [mul_pos g h0] : -2 * γ * h ≤ 0)])]
    congr 2; ring
  have x0 : 0 ≤ 2 * γ * h := by positivity
  refine ⟨?_, by linarith, ?_, ?_⟩
  · have := add_one_le_exp (-γ * h)
    unfold ca; linarith
  · have := add_one_le_exp (-(2 * γ * h))
    rw [s]; linarith
  · have q := quadratic_le_exp_of_nonneg x0
    have : exp (-(2 * γ * h)) ≤ 1 - 2 * γ * h + (2 * γ * h) ^ 2 / 2 := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      have p : 0 ≤ 1 - 2 * γ * h + (2 * γ * h) ^ 2 / 2 := by nlinarith [sq_nonneg (2 * γ * h - 1)]
      calc (1 : ℝ) ≤ (1 - 2 * γ * h + (2 * γ * h) ^ 2 / 2) * (1 + 2 * γ * h + (2 * γ * h) ^ 2 / 2) := by
            nlinarith [sq_nonneg ((2 * γ * h) ^ 2)]
        _ ≤ _ := by gcongr
    rw [s]; linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {β : Type*} [Fintype β] [MeasurableSpace β]
  {L M : E → ℝ} {F s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {ν : Measure β} {Kh : ℝ → β → E → E →L[ℝ] E}
  {A : E → ℝ} {κ : ℝ} {γ ℓ C α a h l H ε : ℝ}

/-- One step from a state of the region satisfies the bounds of the energy balance. -/
theorem stp (D : Data L M F s n S ν Kh A κ) (W : Wgt L F γ ℓ C α a) (g : 0 < γ) (e1 : ε ≤ 1 / 100)
    (R : Good L M F s n S Kh A h l H ε) {z : E × E} (hz : Nm M z ≤ l) (b : β) :
    ∃ w e, nv s n Kh h b z = z.2 + w ∧ Stp h H γ ℓ (ca γ h) (cs γ h ^ 2) z.2 w (s z.1) (s (mid h z)) (n b (mid h z)) e (F z.1)
      (F (GG s n Kh h b z).1) (L z.1) (L (mid h z)) (L (GG s n Kh h b z).1) := by
  have h0 := R.h0
  have H1 := R.H1
  have H0 : 0 ≤ H := zero_le_one.trans H1
  have p2 := (R.pow (k := 2) (by norm_num)).trans e1
  have h1 := R.h1
  have cL := D.model.smooth
  have cM := D.sM
  have x0 : M z.1 ≤ l := le_trans (le_add_of_nonneg_right (sq_nonneg _)) hz
  have bv := R.bv z (by linarith)
  -- the point of the kick
  have m1 : H * ‖(h / 2) • z.2‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc H * (h / 2 * ‖z.2‖) ≤ H * (h / 2 * H) := by gcongr
      _ = h * H ^ 2 / 2 := by ring
      _ < 1 := by linarith
  have y1 : M (mid h z) ≤ l + 1 := by
    have := (R.pos cL cM (by linarith) m1 1 ⟨zero_le_one, le_rfl⟩).1
    rw [one_smul] at this
    exact this.trans (by linarith)
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  have ey : y = z.1 + (h / 2) • z.2 := hy
  rw [← hy] at y1
  obtain ⟨e, he⟩ : ∃ e, e = Kh h b y z.2 - z.2 := ⟨_, rfl⟩
  have be : ‖e‖ ≤ h ^ 2 * H ^ 3 := by
    have q1 := (ContinuousLinearMap.le_opNorm (Kh h b y - ((1 : E →L[ℝ] E) - (h ^ 2 / 2) • S b y)) z.2)
    have q2 : ‖Kh h b y - ((1 : E →L[ℝ] E) - (h ^ 2 / 2) • S b y)‖ ≤ h ^ 4 * H ^ 2 := by
      refine (R.bK b y (by linarith)).trans ?_
      have := D.A0 y
      gcongr
      exact R.bA y (by linarith)
    have q3 : ‖(h ^ 2 / 2) • S b y z.2‖ ≤ h ^ 2 / 2 * (H * H) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact R.bS b y (by linarith))
    have q4 : e = (Kh h b y - ((1 : E →L[ℝ] E) - (h ^ 2 / 2) • S b y)) z.2 - (h ^ 2 / 2) • S b y z.2 := by
      rw [he, _root_.sub_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply]
      module
    have q5 : ‖(Kh h b y - ((1 : E →L[ℝ] E) - (h ^ 2 / 2) • S b y)) z.2‖ ≤ h ^ 4 * H ^ 2 * H := q1.trans (by gcongr)
    have hh : h ≤ 1 / 100 := by nlinarith [one_le_pow₀ H1 (n := 2)]
    have q6 : h ^ 4 * H ^ 2 * H ≤ h ^ 2 * H ^ 3 / 2 := by
      have : h ^ 2 ≤ 1 / 2 := by nlinarith
      calc _ = h ^ 2 * H ^ 3 * h ^ 2 := by ring
        _ ≤ h ^ 2 * H ^ 3 * (1 / 2) := by gcongr
        _ = _ := by ring
    have q7 : h ^ 2 / 2 * (H * H) ≤ h ^ 2 * H ^ 3 / 2 := by
      have : H * H ≤ H ^ 3 := by nlinarith [mul_nonneg H0 H0]
      nlinarith [sq_nonneg h]
    rw [q4]
    linarith [norm_sub_le ((Kh h b y - ((1 : E →L[ℝ] E) - (h ^ 2 / 2) • S b y)) z.2) ((h ^ 2 / 2) • S b y z.2)]
  obtain ⟨w, hw⟩ : ∃ w, w = h • (s y + n b y) + e := ⟨_, rfl⟩
  have env : nv s n Kh h b z = z.2 + w := by
    simp only [nv, ← hy]; rw [hw, he]; module
  have bw : ‖w‖ ≤ H := by
    have q1 : ‖h • (s y + n b y)‖ ≤ h * (H + H) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0.le]
      gcongr
      exact (norm_add_le _ _).trans (add_le_add (R.bs y (by linarith)) (R.bn b y (by linarith)))
    have q2 : h ^ 2 * H ^ 3 ≤ h * H := by
      calc _ = h * H * (h * H ^ 2) := by ring
        _ ≤ h * H * 1 := by gcongr; linarith
        _ = _ := mul_one _
    have q3 : h * H ≤ h * H ^ 2 := by gcongr; exact le_self_pow₀ H1 (by norm_num)
    rw [hw]
    linarith [norm_add_le (h • (s y + n b y)) e]
  have m2 : H * ‖(h / 2) • (z.2 + w)‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc H * (h / 2 * ‖z.2 + w‖) ≤ H * (h / 2 * (H + H)) := by gcongr; exact (norm_add_le _ _).trans (add_le_add bv bw)
      _ = h * H ^ 2 := by ring
      _ < 1 := by linarith
  have ex' : (GG s n Kh h b z).1 = y + (h / 2) • (z.2 + w) := by simp only [GG]; rw [env, ← hy]
  have t1 := (R.taylor cL cM D.grad (x := y) (by linarith) m2).2
  have t2 := (R.taylor cL cM D.grad (x := y) (w := -((h / 2) • z.2)) (by linarith) (by rwa [norm_neg])).2
  have t3 := (R.taylor cL cM D.grad (x := z.1) (by linarith) m1).1
  have ex : y + -((h / 2) • z.2) = z.1 := by rw [ey]; module
  rw [ex, inner_neg_right, norm_neg] at t2
  rw [← ey] at t3
  obtain ⟨c1, c2, c3, c4⟩ := coef g h0
  refine ⟨w, e, env, ?_⟩
  rw [ex', ← hy]
  exact ⟨h0, H1, p2, bv, R.bF _ (by linarith), R.bs y (by linarith), R.bn b y (by linarith), be, hw, (le_abs_self _).trans t1,
    by linarith [neg_abs_le (L z.1 - L y + -⟪s y, (h / 2) • z.2⟫)], t3, by
      refine (W.lip _ _).trans (le_of_eq ?_)
      congr 2
      rw [ey]; module, g, W.l0, (ca_mem g h0.le).1, (ca_mem g h0.le).2, c1, c2, sq_nonneg _, c3, c4⟩

/-- How small `h H ^ 8` has to be for the drift. -/
noncomputable def Big (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (γ ℓ α a : ℝ) : ℝ :=
  (γ / 2 + a * (1 + α) + 2 * γ * Module.finrank ℝ E + 2 + Cst γ ℓ a) ^ 2 +
    (γ / 2 + a * (1 + α) + 2 * γ * Module.finrank ℝ E + 2 + Cst γ ℓ a) + Cst γ ℓ a + 1

variable [MeasurableSingletonClass β] [IsProbabilityMeasure ν]

/-- **The drift of one step from a state of the region.** -/
theorem region_drift (D : Data L M F s n S ν Kh A κ) (W : Wgt L F γ ℓ C α a) (g : 0 < γ) (e1 : ε ≤ 1 / 100)
    (e2 : ε * Big E γ ℓ α a ≤ 1) (R : Good L M F s n S Kh A h l H ε) {θ : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 32) {z : E × E}
    (hz : Nm M z ≤ l) :
    ∑ b, (∫⁻ ξ, ENNReal.ofReal (exp (θ * Vh L F a (mv (GG s n Kh h b z) (ca γ h) (cs γ h) ξ))) ∂stdGaussian E) * ν {b} ≤
      ENNReal.ofReal (exp (θ * Vh L F a z) * (1 - θ * h * (Qz L F γ α a z - 1))) := by
  have h0 := R.h0
  have H1 := R.H1
  have H0 : 0 ≤ H := zero_le_one.trans H1
  have H2 : 1 ≤ H ^ 2 := one_le_pow₀ H1
  have x0 : M z.1 ≤ l := le_trans (le_add_of_nonneg_right (sq_nonneg _)) hz
  have a0 := W.a0
  have l0 := W.l0
  have α0 := W.α0
  have d0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  have C10 : 0 ≤ Cst γ ℓ a := by unfold Cst; positivity
  obtain ⟨W', hW'⟩ : ∃ W' : β → ℝ, W' = fun b => L (GG s n Kh h b z).1 + ca γ h ^ 2 * ‖(GG s n Kh h b z).2‖ ^ 2 / 2 +
      a * ca γ h * ⟪F (GG s n Kh h b z).1, (GG s n Kh h b z).2⟫ + Module.finrank ℝ E * cs γ h ^ 2 +
      θ * cs γ h ^ 2 * ‖ca γ h • (GG s n Kh h b z).2 + a • F (GG s n Kh h b z).1‖ ^ 2 := ⟨_, rfl⟩
  have bal : ∀ b, W' b ≤ Vh L F a z - h * Qz L F γ α a z + h * ⟪z.2 + a • F z.1, n b (mid h z)⟫ + Cst γ ℓ a * (h ^ 2 * H ^ 4) := by
    intro b
    obtain ⟨w, e, env, X⟩ := stp D W g e1 R hz b
    have := X.balance (d := Module.finrank ℝ E) a0.le W.al W.aα θ0.le θ1 d0
    rw [hW']
    have e2 : (GG s n Kh h b z).2 = z.2 + w := env
    beta_reduce
    rw [e2, Qz, D.grad, Vh]
    exact this
  have bv := R.bv z (by linarith)
  have bF := R.bF z.1 (by linarith)
  have key := avg (p := fun b => ν.real {b}) (W := W') (m := fun b => ⟪z.2 + a • F z.1, n b (mid h z)⟫) (V := Vh L F a z)
    (Q := Qz L F γ α a z) (CQ := γ / 2 + a * (1 + α) + 2 * γ * Module.finrank ℝ E) (C₁ := Cst γ ℓ a) (H := H) (θ := θ)
    (fun b => measureReal_nonneg)
    (by have := integral_fintype (μ := ν) (f := fun _ : β => (1 : ℝ)) (by simp); simpa using this.symm)
    (by
      have := congrArg (fun u => ⟪z.2 + a • F z.1, u⟫) (D.alg.mean (mid h z))
      simpa only [inner_sum, real_inner_smul_right, inner_zero_right] using this)
    bal h0 H1 ?_ (fun b => ?_) θ0 (by linarith) C10 ?_
  · -- from the averages of real numbers to the kernel
    calc _ ≤ ∑ b, ENNReal.ofReal (ν.real {b} * exp (θ * W' b)) := by
          refine sum_le_sum fun b _ => ?_
          have := refresh_exp L F a (GG s n Kh h b z) (c := ca γ h) θ0.le (by linarith) (cs_mem γ h).1 (cs_mem γ h).2
          rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
          rw [hW']
          gcongr
      _ = ENNReal.ofReal (∑ b, ν.real {b} * exp (θ * W' b)) := (ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal key
  · -- the rate on the region
    have q1 : |fderiv ℝ L z.1 (F z.1)| ≤ H * H := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (R.dL _ (by linarith)) bF (norm_nonneg _) H0)
    have q2 : ‖F z.1‖ ^ 2 ≤ H ^ 2 := by gcongr
    have q3 : ‖z.2‖ ^ 2 ≤ H ^ 2 := by gcongr
    have q4 := abs_le.mp q1
    have q5 : 2 * γ * Module.finrank ℝ E ≤ 2 * γ * Module.finrank ℝ E * H ^ 2 := le_mul_of_one_le_right (by positivity) H2
    have q6 : a * |fderiv ℝ L z.1 (F z.1) - α * ‖F z.1‖ ^ 2| ≤ a * ((1 + α) * H ^ 2) := by
      gcongr
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ α * ‖F z.1‖ ^ 2)]
      nlinarith
    have q7 : γ / 2 * ‖z.2‖ ^ 2 ≤ γ / 2 * H ^ 2 := by gcongr
    have q8 : 0 ≤ γ / 2 * ‖z.2‖ ^ 2 := by positivity
    have q9 : 0 ≤ 2 * γ * Module.finrank ℝ E := by positivity
    have q10 : |a * (fderiv ℝ L z.1 (F z.1) - α * ‖F z.1‖ ^ 2)| ≤ a * ((1 + α) * H ^ 2) := by rwa [abs_mul, abs_of_pos a0]
    obtain ⟨r1, r2⟩ := abs_le.mp q10
    have r3 : 0 ≤ γ / 2 * H ^ 2 := by positivity
    rw [Qz, abs_le]
    constructor <;> linarith
  · -- the noise on the region
    have y1 : M (mid h z) ≤ l + 1 := by
      have p2 := (R.pow (k := 2) (by norm_num)).trans e1
      obtain ⟨this, -⟩ := R.pos D.model.smooth D.sM (x := z.1) (w := (h / 2) • z.2) (by linarith) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc H * (h / 2 * ‖z.2‖) ≤ H * (h / 2 * H) := by gcongr
          _ = h * H ^ 2 / 2 := by ring
          _ < 1 := by linarith) 1 ⟨zero_le_one, le_rfl⟩
      rw [one_smul] at this
      exact this.trans (by linarith)
    refine (abs_real_inner_le_norm _ _).trans ?_
    have : ‖z.2 + a • F z.1‖ ≤ 2 * H := by
      have : ‖a • F z.1‖ ≤ 1 * H := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos a0]; exact mul_le_mul W.a1 bF (norm_nonneg _) zero_le_one
      linarith [norm_add_le z.2 (a • F z.1)]
    calc _ ≤ 2 * H * H := mul_le_mul this (R.bn b _ (by linarith)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have p4 := R.pow (k := 4) (by norm_num)
    have : 0 ≤ Big E γ ℓ α a := by unfold Big; positivity
    exact (mul_le_mul_of_nonneg_right p4 this).trans e2

/-- **The drift of the second chain**, with constants that do not depend on the step, for all exponents up to `1 / 32`. -/
theorem drift (D : Data L M F s n S ν Kh A κ) (W : Wgt L F γ ℓ C α a) (g : 0 < γ) (e1 : ε ≤ 1 / 100)
    (e2 : ε * Big E γ ℓ α a ≤ 1) {l : ℝ → ℝ} {z₀ : E × E} {h₀ : ℝ} (X : Lev L M F s n S Kh A l z₀ ε h₀) {θ : ℝ} (θ0 : 0 < θ)
    (θ1 : θ ≤ 1 / 32) : ∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ z,
      ∫⁻ y, ENNReal.ofReal (exp (θ * Vh L F a y)) ∂Pr s n ν Kh D.sM.continuous l z₀ γ h z ≤
        ENNReal.ofReal ((1 - θ * h) * exp (θ * Vh L F a z) + K * h) := by
  have cL := D.model.smooth.continuous
  have cV := W.cont cL
  obtain ⟨q, V₀, q0, hq⟩ := W.rate g D.model.smooth
  refine ⟨θ * (2 + q) * exp (θ * V₀), by positivity, fun h h0 h1 z => ?_⟩
  have hh := h1.trans X.h1
  have θh : θ * h ≤ 1 := by nlinarith
  rw [lint_Pr D.msr D.sM.continuous γ h (f := fun y => ENNReal.ofReal (exp (θ * Vh L F a y))) (by fun_prop)]
  have one : ∀ y, Nm M y ≤ l h →
      ∑ b, (∫⁻ ξ, ENNReal.ofReal (exp (θ * Vh L F a (mv (GG s n Kh h b y) (ca γ h) (cs γ h) ξ))) ∂stdGaussian E) * ν {b} ≤
        ENNReal.ofReal ((1 - θ * h) * exp (θ * Vh L F a y) + θ * (2 + q) * exp (θ * V₀) * h) := by
    intro y hy
    refine (region_drift D W g e1 e2 (X.good h h0 h1) θ0 θ1 hy).trans (ENNReal.ofReal_le_ofReal ?_)
    have E0 := exp_pos (θ * Vh L F a y)
    rcases hq y with k | ⟨k1, k2⟩
    · have : exp (θ * Vh L F a y) * (1 - θ * h * (Qz L F γ α a y - 1)) ≤ exp (θ * Vh L F a y) * (1 - θ * h * 1) := by
        gcongr; linarith
      have : 0 ≤ θ * (2 + q) * exp (θ * V₀) * h := by positivity
      linarith
    · have a1 : exp (θ * Vh L F a y) ≤ exp (θ * V₀) := by gcongr
      have a2 : exp (θ * Vh L F a y) * (1 - θ * h * (Qz L F γ α a y - 1)) ≤
          exp (θ * Vh L F a y) * (1 - θ * h * (-q - 1)) := by gcongr
      have a3 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ θ * h * (2 + q))
      linarith
  refine (one _ (restart_le (X.start h h0 h1) z)).trans (ENNReal.ofReal_le_ofReal ?_)
  have : Vh L F a (restart (Nm M) (l h) z₀ z) ≤ Vh L F a z := by
    rcases le_or_gt (Nm M z) (l h) with k | k
    · rw [restart_in k]
    · rw [restart_out k]
      have := (W.two D.model.one z₀).2
      have := (W.two D.model.one z).1
      linarith [X.big h h0 h1 z k]
  gcongr

end RTS.MdlRunFall
