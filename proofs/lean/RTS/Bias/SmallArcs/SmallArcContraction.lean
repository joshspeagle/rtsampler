import RTS.Bias.SmallArcs.SmallArcRaysFar

/-!
# The refreshed Gaussian flow contracts a weighted Lipschitz seminorm (paper: `res:clean-series`, resolvent bound)

For `w(r) = exp (λ √(1 + r²))` with `λ = 1/(4D)` and `W(r) = ∫₀^r w`, radial functions `f` with `|f x - f y| ≤ L |W|x|
- W|y||` are mapped by the refreshed flow of arc `S` to functions with the constant `(1 - λ S²) L`, for every `S ≤ S₀`
(`avg_cls`). The proof couples two starts on one half-line with the same direction `u`.
-/

open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace RTS.CleanSeriesLip

open Sampler FlowMap RadialChain CleanSeriesPath CleanSeriesLocal CleanSeriesRadial

/-! ### The weight -/

noncomputable def wt (lam r : ℝ) : ℝ := exp (lam * √(1 + r ^ 2))

noncomputable def Wt (lam r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, wt lam s

variable {lam : ℝ}

theorem wt_cont : Continuous (wt lam) := by unfold wt; fun_prop

theorem wt_pos (r : ℝ) : 0 < wt lam r := exp_pos _

theorem Wt_deriv (r : ℝ) : HasDerivAt (Wt lam) (wt lam r) r :=
  intervalIntegral.integral_hasDerivAt_right (wt_cont.intervalIntegrable _ _) (wt_cont.stronglyMeasurableAtFilter _ _)
    wt_cont.continuousAt

theorem Wt_cont : Continuous (Wt lam) := continuous_iff_continuousAt.mpr fun r => (Wt_deriv r).continuousAt

theorem root_lip (a b : ℝ) : √(1 + b ^ 2) - √(1 + a ^ 2) ≤ |b - a| := by
  have h1 : √(1 + b ^ 2) ≤ √(1 + a ^ 2) + |b - a| := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : |a| ≤ √(1 + a ^ 2) := Real.abs_le_sqrt (by linarith)
    have h3 := Real.sq_sqrt (show 0 ≤ 1 + a ^ 2 by positivity)
    have h4 : a * (b - a) ≤ |a| * |b - a| := by rw [← abs_mul]; exact le_abs_self _
    have h5 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (b - a))
    nlinarith [sq_abs (b - a)]
  linarith

theorem wt_lip (l0 : 0 ≤ lam) (a b : ℝ) : wt lam b ≤ wt lam a * exp (lam * |b - a|) := by
  unfold wt
  rw [← exp_add, ← mul_add]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [root_lip a b]) l0)

theorem wt_mono (l0 : 0 ≤ lam) {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : wt lam a ≤ wt lam b := by
  unfold wt
  gcongr

theorem Wt_step (l0 : 0 ≤ lam) {a h : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ h) : h * wt lam a ≤ Wt lam (a + h) - Wt lam a := by
  have := le_of_deriv_nonneg (S := h) (f := fun t => Wt lam (a + t) - t * wt lam a) (f' := fun t => wt lam (a + t) - wt lam a)
    (fun t _ => by
      have h1 : HasDerivAt (fun t => Wt lam (a + t)) (wt lam (a + t)) t := (Wt_deriv (lam := lam) (a + t)).comp_const_add a t
      simpa using h1.fun_sub ((hasDerivAt_id t).mul_const (wt lam a)))
    (fun t ht => sub_nonneg.mpr (wt_mono l0 ha (by linarith [ht.1]))) h ⟨h0, le_rfl⟩
  simp only [add_zero, zero_mul, sub_zero] at this
  linarith

theorem Wt_diff (l0 : 0 ≤ lam) (a b : ℝ) : |Wt lam b - Wt lam a| ≤ |b - a| * (wt lam a * exp (lam * |b - a|)) := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Wt lam) (C := wt lam a * exp (lam * |b - a|)) (s := uIcc a b)
    (fun s _ => (Wt_deriv s).hasDerivWithinAt) (fun s hs => by
      rw [Real.norm_of_nonneg (wt_pos s).le]
      refine (wt_lip l0 a s).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (wt_pos a).le)
      exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hs) l0) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_comm] at this
  exact this

/-- From a bound on short steps to a bound on every step. -/
theorem telescope {F W : ℝ → ℝ} {A C : ℝ}
    (h : ∀ r h, 0 ≤ r → 0 ≤ h → h ≤ 1 → |F (r + h) - F r| ≤ A * exp (C * h) * (W (r + h) - W r))
        {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |F b - F a| ≤ A * (W b - W a) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = b - a := ⟨_, rfl⟩
  have ℓ0 : 0 ≤ ℓ := by linarith
  have main : ∀ᶠ n : ℕ in atTop, |F b - F a| ≤ A * exp (C * (ℓ / n)) * (W b - W a) := by
    filter_upwards [eventually_ge_atTop (⌈ℓ⌉₊ + 1)] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_pos _).trans_le hn
    have hn' : ℓ ≤ n := (Nat.le_ceil ℓ).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
    have s0 : 0 ≤ ℓ / n := by positivity
    have s1 : ℓ / n ≤ 1 := by rw [div_le_one n0]; exact hn'
    have e : ∀ G : ℝ → ℝ, G b - G a = ∑ i ∈ Finset.range n, (G (a + i * (ℓ / n) + ℓ / n) - G (a + i * (ℓ / n))) := fun G => by
      have := Finset.sum_range_sub (fun i : ℕ => G (a + i * (ℓ / n))) n
      have e1 : a + n * (ℓ / n) = b := by rw [mul_div_cancel₀ _ n0.ne', hℓ]; ring
      simp only [e1, Nat.cast_zero, zero_mul, add_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      congr 2; ring
    rw [e F, e W, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact h _ _ (by positivity) s0 s1
  have lim : Tendsto (fun n : ℕ => A * exp (C * (ℓ / n)) * (W b - W a)) atTop (𝓝 (A * exp (C * 0) * (W b - W a))) := by
    have h1 : Tendsto (fun n : ℕ => ℓ / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat ℓ
    exact (((continuous_exp.tendsto _).comp (h1.const_mul C)).const_mul A).mul_const _
  have := ge_of_tendsto lim main
  simpa using this

/-! ### The seminorm and the contraction -/

section contraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial functions with the constant `L` for the weighted distance. -/
def Cls (lam L : ℝ) (f : E → ℝ) : Prop := 0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * |Wt lam ‖x‖ - Wt lam ‖y‖|

omit [InnerProductSpace ℝ E] in
theorem Cls.cont {L : ℝ} {f : E → ℝ} (h : Cls lam L f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hc : Continuous fun y : E => L * |Wt lam ‖y‖ - Wt lam ‖x‖| := by have := Wt_cont (lam := lam); fun_prop
  have h0 := hc.tendsto x
  simp only [sub_self, abs_zero, mul_zero] at h0
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun y => by rw [Real.dist_eq]; exact h.2 y x) h0)

omit [InnerProductSpace ℝ E] in
theorem Cls.radial {L : ℝ} {f : E → ℝ} (h : Cls lam L f) {x y : E} (e : ‖x‖ = ‖y‖) : f x = f y := by
  have := h.2 x y
  rw [e, sub_self, abs_zero, mul_zero] at this
  linarith [abs_nonpos_iff.mp this]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The refreshed flow of arc `S` on functions of the position. -/
noncomputable def avg (c S : ℝ) (f : E → ℝ) (x : E) : ℝ := ∫ u : Dir E, f (pt c S x u) ∂unif E

theorem avg_radial [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) (c S : ℝ) {L : ℝ} {f : E → ℝ} (h : Cls lam L f) {x y : E}
    (e : ‖x‖ = ‖y‖) : avg c S f x = avg c S f y := by
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one' ℝ)
  have mΨ : Measurable (flow (pull c) S : Phase E → Phase E) := measurable_flow_right (pull_lip c) S
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun R => f (√R • v) := ⟨_, rfl⟩
  have cg : Continuous g := by have := h.cont; rw [hg]; fun_prop
  have hf : ∀ y, f y = g (‖y‖ ^ 2) := fun y => by
    rw [hg]; refine h.radial ?_
    rw [Real.sqrt_sq (norm_nonneg _), norm_smul, hv, mul_one, norm_norm]
  have key : ∀ x : E, avg c S f x = ∫ R, g R ∂radK (Module.finrank ℝ E) (flowR c S) (‖x‖ ^ 2) := fun x => by
    rw [← ends_radius hD mΨ (measurable_flowR c S) (fun z => red_flow c S z) x,
        integral_map (by fun_prop) cg.aestronglyMeasurable]
    have m1 : Measurable fun u : Dir E => (flow (pull c) S (x, u)).1 := measurable_fst.comp (mΨ.comp measurable_prodMk_left)
    rw [ends_apply mΨ, integral_map m1.aemeasurable (by have := cg; fun_prop)]
    exact integral_congr_ae (.of_forall fun u => hf _)
  rw [key x, key y, e]

/-- The arithmetic of the contraction near the origin. -/
theorem near_arith {lam C S I : ℝ} (l0 : 0 < lam) (l1 : lam ≤ 1 / 8) (C0 : 0 ≤ C) (S0 : 0 ≤ S) (S3 : S ≤ 1 / 128)
    (S2 : S ≤ lam / (5 * (C + 1))) (mX : I ≤ 1 + (lam + lam ^ 2) * exp (lam * S) * S ^ 2 / 2) :
    (1 + C * S ^ 3) * I - 2 * lam * S ^ 2 * exp (-(lam * S)) ≤ 1 - lam * S ^ 2 := by
  have ls0 : 0 ≤ lam * S := mul_nonneg l0.le S0
  have ls1 : lam * S ≤ 1 / 128 := by nlinarith
  have e1 : exp (lam * S) ≤ 1.01 := by
    have := Real.exp_bound_div_one_sub_of_interval ls0 (by linarith)
    refine this.trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have e2 : 0.99 ≤ exp (-(lam * S)) := by linarith [Real.add_one_le_exp (-(lam * S))]
  have p2 : 0 ≤ S ^ 2 := sq_nonneg S
  have k1 : (lam + lam ^ 2) * exp (lam * S) / 2 ≤ 0.57 * lam := by
    have h3 : (1 + lam) * exp (lam * S) ≤ (1 + 1 / 8) * 1.01 := by gcongr
    have h4 := mul_le_mul_of_nonneg_left h3 l0.le
    linarith
  have mX' : I ≤ 1 + 0.57 * (lam * S ^ 2) := by
    refine mX.trans ?_
    have := mul_le_mul_of_nonneg_right k1 p2
    linarith
  have cS : C * S ≤ lam / 5 := by
    rw [le_div_iff₀ (by positivity)] at S2
    linarith
  have cS3 : C * S ^ 3 ≤ lam * S ^ 2 / 5 := by
    calc C * S ^ 3 = C * S * S ^ 2 := by ring
      _ ≤ lam / 5 * S ^ 2 := mul_le_mul_of_nonneg_right cS p2
      _ = _ := by ring
  have cS0 : 0 ≤ C * S ^ 3 := by positivity
  have sm : S ^ 2 ≤ 1 := pow_le_one₀ S0 (by linarith)
  have b0 : 0 ≤ lam * S ^ 2 := by positivity
  have b1 : 0.57 * (lam * S ^ 2) ≤ 1 := by
    have := mul_le_mul l1 sm p2 (by norm_num)
    linarith
  have h3 : (1 + C * S ^ 3) * I ≤ (1 + C * S ^ 3) * (1 + 0.57 * (lam * S ^ 2)) :=
    mul_le_mul_of_nonneg_left mX' (by linarith)
  have h4 : C * S ^ 3 * (0.57 * (lam * S ^ 2)) ≤ C * S ^ 3 * 1 := mul_le_mul_of_nonneg_left b1 cS0
  have h5 : 2 * lam * S ^ 2 * 0.99 ≤ 2 * lam * S ^ 2 * exp (-(lam * S)) := mul_le_mul_of_nonneg_left e2 (by positivity)
  linarith

set_option maxHeartbeats 400000 in
/-- **A short step.** The mean weighted distance of the ends of two rays with the same direction, for every start radius. -/
theorem step_bound {c : ℝ} (hc : c * ((Module.finrank ℝ E : ℝ) - 1) = 1) (hD : 2 ≤ Module.finrank ℝ E) :
    ∃ S₀ C : ℝ, 0 < S₀ ∧ S₀ ≤ 1 / (64 * Module.finrank ℝ E) ∧ 0 ≤ C ∧ ∀ S ∈ Icc 0 S₀, ∀ e : E, ‖e‖ = 1 → ∀ r h : ℝ,
      0 ≤ r → 0 ≤ h → h ≤ 1 →
      ∫ u : Dir E, |Wt (1 / (4 * Module.finrank ℝ E)) ‖pt c S ((r + h) • e) u‖ -
          Wt (1 / (4 * Module.finrank ℝ E)) ‖pt c S (r • e) u‖| ∂unif E ≤
        (1 - 1 / (4 * Module.finrank ℝ E) * S ^ 2) * exp (C * h) * (h * wt (1 / (4 * Module.finrank ℝ E)) r) := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨D, hDr⟩ : ∃ D : ℝ, D = ((Module.finrank ℝ E : ℕ) : ℝ) := ⟨_, rfl⟩
  have D2 : (2 : ℝ) ≤ D := by rw [hDr]; exact_mod_cast hD
  have cp : c = 1 / (D - 1) := by rw [eq_div_iff (by linarith), hDr]; exact hc
  have c0 : 0 < c := by rw [cp]; exact div_pos one_pos (by linarith)
  have c1 : c ≤ 1 := by rw [cp, div_le_one (by linarith)]; linarith
  rw [← hDr]
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 1 / (4 * D) := ⟨_, rfl⟩
  have l0 : 0 < lam := by rw [hlam]; positivity
  have l1 : lam ≤ 1 / 8 := by rw [hlam]; gcongr; linarith
  rw [← hlam]
  obtain ⟨C, C0, hC⟩ := contract_near (E := E) c0.le c1 (M := 32 * D + 1) (by linarith)
  refine ⟨min (1 / (64 * D)) (lam / (5 * (C + 1))), 1 + C, lt_min (by positivity) (by positivity), min_le_left _ _, by linarith,
    fun S hS e he r h r0 h0 h1 => ?_⟩
  obtain ⟨S0, hS'⟩ := hS
  have S1 : S ≤ 1 / (64 * D) := hS'.trans (min_le_left _ _)
  have S2 : S ≤ lam / (5 * (C + 1)) := hS'.trans (min_le_right _ _)
  have S3 : S ≤ 1 / 128 := S1.trans (by gcongr; linarith)
  -- the weight of the first end point
  have nx : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg r0]
  obtain ⟨X, hX⟩ : ∃ X : Dir E → ℝ, X = fun u => exp (lam * (sE (pt c S (r • e) u) - sE (r • e))) := ⟨_, rfl⟩
  have wX : ∀ u, wt lam ‖pt c S (r • e) u‖ = wt lam r * X u := fun u => by
    have h2 : sE (r • e) = √(1 + r ^ 2) := by rw [sE, nx]
    have h3 : wt lam ‖pt c S (r • e) u‖ = exp (lam * sE (pt c S (r • e) u)) := rfl
    rw [hX, h3]
    simp only
    rw [h2, wt, ← exp_add]; congr 1; ring
  have X0 : ∀ u, 0 < X u := fun u => by rw [hX]; exact exp_pos _
  have Xl : ∀ u, exp (-(lam * S)) ≤ X u := fun u => by
    rw [hX]
    refine exp_le_exp.mpr ?_
    have h2 := root_lip ‖pt c S (r • e) u‖ ‖r • e‖
    have h3 := abs_norm_sub_norm_le (r • e) (pt c S (r • e) u)
    have h4 := disp_flow (pull_lip c) S (r • e, u)
    rw [abs_of_nonneg S0] at h4
    have h5 : ‖r • e - pt c S (r • e) u‖ ≤ S := by rw [norm_sub_rev]; exact h4
    have h6 : -S ≤ sE (pt c S (r • e) u) - sE (r • e) := by simp only [sE]; linarith
    linarith [mul_le_mul_of_nonneg_left h6 l0.le]
  have cX : Continuous X := by
    rw [hX]
    have := (sE_cont (E := E)).comp (pt_cont c S (r • e))
    simp only [Function.comp_def] at this
    fun_prop
  have iX : Integrable X (unif E) := SphereMoments.integrable_dir cX
  have cT : Continuous fun u : Dir E => |Wt lam ‖pt c S ((r + h) • e) u‖ - Wt lam ‖pt c S (r • e) u‖| := by
    have h2 := (Wt_cont (lam := lam)).comp (pt_cont c S (r • e)).norm
    have h3 := (Wt_cont (lam := lam)).comp (pt_cont c S ((r + h) • e)).norm
    simp only [Function.comp_def] at h2 h3
    fun_prop
  have iT := SphereMoments.integrable_dir cT
  have wp : 0 < wt lam r := wt_pos r
  -- one pair of rays
  have pair : ∀ (u : Dir E) (Y : ℝ), |‖pt c S ((r + h) • e) u‖ - ‖pt c S (r • e) u‖| ≤ h * Y → Y ≤ 1 + C →
      |Wt lam ‖pt c S ((r + h) • e) u‖ - Wt lam ‖pt c S (r • e) u‖| ≤ exp ((1 + C) * h) * (h * wt lam r) * (X u * Y) :=
    fun u Y hY Y1 => by
      have a0 := abs_nonneg (‖pt c S ((r + h) • e) u‖ - ‖pt c S (r • e) u‖)
      have a1 : lam * |‖pt c S ((r + h) • e) u‖ - ‖pt c S (r • e) u‖| ≤ (1 + C) * h := by
        have : h * Y ≤ h * (1 + C) := mul_le_mul_of_nonneg_left Y1 h0
        nlinarith
      refine (Wt_diff l0.le _ _).trans ?_
      rw [wX]
      calc _ ≤ (h * Y) * (wt lam r * X u * exp ((1 + C) * h)) :=
            mul_le_mul hY (mul_le_mul_of_nonneg_left (exp_le_exp.mpr a1) (mul_pos wp (X0 u)).le)
              (mul_pos (mul_pos wp (X0 u)) (exp_pos _)).le (a0.trans hY)
        _ = _ := by ring
  have pre : 0 ≤ exp ((1 + C) * h) * (h * wt lam r) := by positivity
  have ls0 : 0 ≤ lam * S := mul_nonneg l0.le S0
  have ls1 : lam * S ≤ 1 / 128 := by nlinarith
  -- it suffices to bound the mean of `X Y`
  suffices H : ∃ Y : Dir E → ℝ, Continuous Y ∧
      (∀ᵐ (u : Dir E) ∂unif E, |‖pt c S ((r + h) • e) u‖ - ‖pt c S (r • e) u‖| ≤ h * Y u) ∧
      (∀ u, Y u ≤ 1 + C) ∧ ∫ u, X u * Y u ∂unif E ≤ 1 - lam * S ^ 2 by
    obtain ⟨Y, cY, h2, h3, h4⟩ := H
    have iXY : Integrable (fun u => X u * Y u) (unif E) := SphereMoments.integrable_dir (cX.mul cY)
    refine (integral_mono_ae iT (iXY.const_mul _) (h2.mono fun u hu => pair u (Y u) hu (h3 u))).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h4 pre).trans (le_of_eq (by ring))
  rcases le_total r (32 * D) with hr | hr
  · -- near the origin
    refine ⟨fun u => 1 - c / 2 * S ^ 2 * (1 - ⟪(u : E), e⟫ ^ 2) + C * S ^ 3, by fun_prop, .of_forall fun u => ?_,
        fun u => ?_, ?_⟩
    · exact (abs_norm_sub_norm_le _ _).trans (hC S ⟨S0, by linarith⟩ e he r h r0 h0 (by linarith) u)
    · have w1 : ⟪(u : E), e⟫ ^ 2 ≤ 1 := by
        have := abs_real_inner_le_norm (u : E) e
        rw [norm_dir, he, mul_one] at this
        exact (sq_le_one_iff_abs_le_one _).mpr this
      have h2 : 0 ≤ c / 2 * S ^ 2 * (1 - ⟪(u : E), e⟫ ^ 2) := mul_nonneg (by positivity) (by linarith)
      have h3 : C * S ^ 3 ≤ C * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ S0 (by linarith)) C0
      linarith
    · have i2 : Integrable (fun u : Dir E => ⟪(u : E), e⟫ ^ 2) (unif E) := SphereMoments.integrable_dir (by fun_prop)
      have i3 : Integrable (fun u : Dir E => c / 2 * S ^ 2 * exp (-(lam * S)) * (1 - ⟪(u : E), e⟫ ^ 2)) (unif E) :=
        ((integrable_const _).sub i2).const_mul _
      have h2 : ∫ u, X u * (1 - c / 2 * S ^ 2 * (1 - ⟪(u : E), e⟫ ^ 2) + C * S ^ 3) ∂unif E ≤
          ∫ u, ((1 + C * S ^ 3) * X u - c / 2 * S ^ 2 * exp (-(lam * S)) * (1 - ⟪(u : E), e⟫ ^ 2)) ∂unif E := by
        refine integral_mono (SphereMoments.integrable_dir (cX.mul (by fun_prop))) ((iX.const_mul _).sub i3) fun u => ?_
        have w1 : ⟪(u : E), e⟫ ^ 2 ≤ 1 := by
          have := abs_real_inner_le_norm (u : E) e
          rw [norm_dir, he, mul_one] at this
          exact (sq_le_one_iff_abs_le_one _).mpr this
        have h3 : 0 ≤ c / 2 * S ^ 2 * (1 - ⟪(u : E), e⟫ ^ 2) := mul_nonneg (by positivity) (by linarith)
        have := mul_le_mul_of_nonneg_left (Xl u) h3
        simp only
        linarith
      refine h2.trans ?_
      rw [integral_sub (iX.const_mul _) i3, integral_const_mul, integral_const_mul, integral_sub (integrable_const _) i2,
        SphereMoments.second, he, ← hDr]
      simp only [integral_const, probReal_univ, one_smul, one_pow]
      have mX : ∫ u, X u ∂unif E ≤ 1 + (lam + lam ^ 2) * exp (lam * S) * S ^ 2 / 2 := by
        have := weight_mean c0 l0.le S0 (by linarith) (r • e)
        rw [← hDr] at this
        rw [hX]
        refine this.trans (sub_le_self _ ?_)
        have s0 : 0 ≤ sE (r • e) := Real.sqrt_nonneg _
        have : 0 ≤ 1 - 1 / D := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
        positivity
      have cD : c / 2 * S ^ 2 * exp (-(lam * S)) * (1 - 1 / D) = 2 * lam * S ^ 2 * exp (-(lam * S)) := by
        have : c * (1 - 1 / D) = 4 * lam := by
          rw [cp, hlam]; field_simp [show D - 1 ≠ 0 by linarith]
        calc _ = c * (1 - 1 / D) / 2 * S ^ 2 * exp (-(lam * S)) := by ring
          _ = _ := by rw [this]; ring
      rw [cD]
      exact near_arith l0 l1 C0 S0 S3 S2 mX
  · -- far from the origin
    refine ⟨fun _ => 1, continuous_const, ?_, fun _ => by linarith, ?_⟩
    · filter_upwards [RadialLaw.ae_cosine hD he] with u hu
      rw [mul_one]
      refine radius_lip c0.le c1 S0 (by linarith) he (by linarith) h0 ?_
      exact (sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr hu)
    · simp only [mul_one, hX]
      exact weight_far hc hD l0.le (by linarith) S0 (by rw [← hDr]; exact S1) (by rw [nx, ← hDr]; exact hr)

/-- **The refreshed Gaussian flow contracts the weighted Lipschitz seminorm** by `1 - S²/(4D)` for every arc `S ≤ S₀`. -/
theorem avg_cls {c : ℝ} (hc : c * ((Module.finrank ℝ E : ℝ) - 1) = 1) (hD : 2 ≤ Module.finrank ℝ E) :
    ∃ S₀ : ℝ, 0 < S₀ ∧ S₀ ≤ 1 / (64 * Module.finrank ℝ E) ∧ ∀ S ∈ Icc 0 S₀, ∀ (L : ℝ) (f : E → ℝ),
      Cls (1 / (4 * Module.finrank ℝ E)) L f →
        Cls (1 / (4 * Module.finrank ℝ E)) ((1 - 1 / (4 * Module.finrank ℝ E) * S ^ 2) * L) (avg c S f) := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨S₀, C, p0, p1, C0, H⟩ := step_bound hc hD
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 1 / (4 * Module.finrank ℝ E) := ⟨_, rfl⟩
  have l0 : 0 < lam := by rw [hlam]; positivity
  have l1 : lam ≤ 1 / 8 := by rw [hlam]; gcongr; linarith
  rw [← hlam] at H ⊢
  refine ⟨S₀, p0, p1, fun S hS L f hf => ?_⟩
  have S1 : S ≤ 1 := hS.2.trans (p1.trans (by rw [div_le_one (by positivity)]; linarith))
  have g0 : 0 ≤ 1 - lam * S ^ 2 := by nlinarith [pow_le_one₀ hS.1 S1 (n := 2), sq_nonneg S]
  refine ⟨mul_nonneg g0 hf.1, ?_⟩
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one' ℝ)
  have key : ∀ r h : ℝ, 0 ≤ r → 0 ≤ h → h ≤ 1 → |avg c S f ((r + h) • e) - avg c S f (r • e)| ≤
      (1 - lam * S ^ 2) * L * exp (C * h) * (Wt lam (r + h) - Wt lam r) := fun r h r0 h0 h1 => by
    have cf : ∀ x : E, Continuous fun u : Dir E => f (pt c S x u) := fun x => hf.cont.comp (pt_cont c S x)
    have cT : Continuous fun u : Dir E => |Wt lam ‖pt c S ((r + h) • e) u‖ - Wt lam ‖pt c S (r • e) u‖| := by
      have h2 := (Wt_cont (lam := lam)).comp (pt_cont c S (r • e)).norm
      have h3 := (Wt_cont (lam := lam)).comp (pt_cont c S ((r + h) • e)).norm
      simp only [Function.comp_def] at h2 h3
      fun_prop
    have h2 := H S hS e he r h r0 h0 h1
    rw [avg, avg, ← integral_sub (SphereMoments.integrable_dir (cf _)) (SphereMoments.integrable_dir (cf _))]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono (SphereMoments.integrable_dir ((cf _).sub (cf _)).abs)
      ((SphereMoments.integrable_dir cT).const_mul L) fun u => hf.2 _ _).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h2 hf.1).trans ?_
    have h3 := mul_le_mul_of_nonneg_left (Wt_step l0.le r0 h0) (mul_nonneg (mul_nonneg g0 hf.1) (exp_pos (C * h)).le)
    linarith
  have ord : ∀ x y : E, ‖x‖ ≤ ‖y‖ → |avg c S f y - avg c S f x| ≤
      (1 - lam * S ^ 2) * L * (Wt lam ‖y‖ - Wt lam ‖x‖) := fun x y hxy => by
    have h2 := telescope (F := fun r => avg c S f (r • e)) (W := Wt lam) key (norm_nonneg x) hxy
    have h3 : ∀ x : E, avg c S f (‖x‖ • e) = avg c S f x := fun x =>
      avg_radial hD c S hf (by rw [norm_smul, he, mul_one, norm_norm])
    simp only [h3] at h2
    exact h2
  have nn : ∀ x y : E, ‖x‖ ≤ ‖y‖ → 0 ≤ Wt lam ‖y‖ - Wt lam ‖x‖ := fun x y hxy => by
    have h2 := Wt_step l0.le (norm_nonneg x) (h := ‖y‖ - ‖x‖) (by linarith)
    rw [add_sub_cancel] at h2
    exact (mul_nonneg (by linarith) (wt_pos _).le).trans h2
  intro x y
  rcases le_total ‖x‖ ‖y‖ with h | h
  · rw [abs_sub_comm, abs_sub_comm (Wt lam ‖x‖), abs_of_nonneg (nn x y h)]
    exact ord x y h
  · rw [abs_of_nonneg (nn y x h)]
    exact ord y x h

end contraction

end RTS.CleanSeriesLip
