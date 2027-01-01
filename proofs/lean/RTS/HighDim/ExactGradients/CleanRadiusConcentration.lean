import RTS.HighDim.ExactGradients.CleanRadiusChain
import RTS.Concentration.LimitMap.CleanLimitMap

/-!
# Radius concentration for the refreshed chain with exact gradients (paper: `hyp:L`)

For `0 < ϑ₀ ≤ ϑ₁ < π/√2` there is a step `h₀` such that every stationary law of the refreshed DKD chain on `N(0, I_D)` with
`h ≤ h₀` and `ϑ₀ ≤ K h ≤ ϑ₁` satisfies `E | |x|²/D - R_c(h) |^p ≤ C_p D^{-p/2}`, with `R_c = δ / sinh δ` and constants that do
not depend on `h`, `K` and `D` (`concentration`).
-/

open MeasureTheory Measure Real ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusExact

open Sampler RadialChain RadiusStep RadiusMap RadiusAttract RadiusRate RadiusCos RadiusSeries RadiusChain AdaptedDistance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scaled squared radius. -/
noncomputable def rad (s : ℝ) (x : E) : ℝ := ‖x‖ ^ 2 / s

theorem rad_nonneg {s : ℝ} (hs : 0 < s) (x : E) : 0 ≤ rad s x := by unfold rad; positivity

/-- The unit vector along `x` (zero at the origin). -/
noncomputable def ax (x : E) : E := ‖x‖⁻¹ • x

theorem ax_norm_le (x : E) : ‖ax x‖ ≤ 1 := by
  rw [ax, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

theorem inner_scaled {s : ℝ} (hs : 0 < s) (x : E) (u : Dir E) : ⟪x, (u : E)⟫ / √s = √(rad s x) * ⟪(u : E), ax x⟫ := by
  rw [rad, sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg x), ax, real_inner_smul_right, real_inner_comm x]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have := norm_ne_zero_iff.mpr hx
    field_simp

/-- The scaled squared radius after one trajectory. -/
theorem rad_ray {s h : ℝ} (es : s = (Module.finrank ℝ E : ℝ) - 1) (hs : 0 < s) (h0 : 0 < h) (K : ℕ) (x : E) (u : Dir E) :
    rad s (ray E (√s * h) K (x, u)).1 = ((FF h 0)^[K] (rad s x, √(rad s x) * ⟪(u : E), ax x⟫)).1 := by
  have := congrArg Prod.fst (red_ray es hs h0 K (x, u))
  simp only [red] at this
  rw [rad, this, inner_scaled hs, mul_div_cancel_left₀ _ hs.ne', rad]

theorem start_mem {R w : ℝ} (hR : 0 ≤ R) (hw : |w| ≤ 1) : (√R * w) ^ 2 ≤ R := by
  rw [mul_pow, sq_sqrt hR, ← sq_abs w]
  nlinarith [abs_nonneg w, mul_le_mul hw hw (abs_nonneg w) zero_le_one]

theorem cos_le (x : E) (u : Dir E) : |⟪(u : E), ax x⟫| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_dir, one_mul]; exact ax_norm_le x

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem rad_measurable (s : ℝ) : Measurable (rad s : E → ℝ) := by unfold rad; fun_prop

theorem lint_ends {Ψ : Phase E → Phase E} (hΨ : Measurable Ψ) {f : E → ℝ≥0∞} (hf : Measurable f) (x : E) :
    ∫⁻ y, f y ∂ends Ψ x = ∫⁻ u, f (Ψ (x, u)).1 ∂unif E := by
  have m : Measurable fun u : Dir E => (Ψ (x, u)).1 := measurable_fst.comp (hΨ.comp measurable_prodMk_left)
  rw [ends_apply hΨ, lintegral_map hf m]

section one

variable {M₀ M₁ τ Λ h c s d : ℝ} {N K : ℕ}

/-- **One trajectory follows the refreshed limit map** up to the cosine of the refreshed direction. -/
theorem close_step [Nontrivial E] (A : Att M₀ M₁ τ Λ N h 0 K c) (Λ0 : 0 ≤ Λ) (M0 : 0 ≤ M₁)
    (es : s = (Module.finrank ℝ E : ℝ) - 1)
    (hs : 0 < s) (h0 : 0 < h) (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E) (p : ℕ) {x : E} (hx : rad s x ≤ M₁) :
    ∫⁻ y, ENNReal.ofReal (|rad s y - G h 0 K (rad s x)| ^ p) ∂ends (ray E (√s * h) K) x ≤
      ENNReal.ofReal ((Λ * √M₁) ^ p * √(mN p) * (1 / d) ^ p) := by
  have R0 := rad_nonneg hs x
  rw [lint_ends (ray_measurable _ _) (by have := rad_measurable (E := E) s; fun_prop)]
  have pt : ∀ u : Dir E, |rad s (ray E (√s * h) K (x, u)).1 - G h 0 K (rad s x)| ≤ Λ * √M₁ * |⟪(u : E), ax x⟫| := fun u => by
    rw [rad_ray es hs h0, G]
    have a := A.lip (rad s x, √(rad s x) * ⟪(u : E), ax x⟫) (rad s x, 0) ⟨start_mem R0 (cos_le x u), hx⟩
      ⟨by simpa using R0, hx⟩
    have b := (norm_fst_le ((FF h 0)^[K] (rad s x, √(rad s x) * ⟪(u : E), ax x⟫) - (FF h 0)^[K] (rad s x, 0))).trans a
    rw [Prod.fst_sub, Real.norm_eq_abs] at b
    refine b.trans ?_
    rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sqrt_nonneg _), mul_assoc]
    have : √(rad s x) ≤ √M₁ := sqrt_le_sqrt hx
    gcongr
  calc _ ≤ ∫⁻ u : Dir E, ENNReal.ofReal ((Λ * √M₁) ^ p) * ENNReal.ofReal (|⟪(u : E), ax x⟫| ^ p) ∂unif E := by
        refine lintegral_mono fun u => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (pt u) p)
    _ = ENNReal.ofReal ((Λ * √M₁) ^ p) * ∫⁻ u : Dir E, ENNReal.ofReal (|⟪(u : E), ax x⟫| ^ p) ∂unif E :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal ((Λ * √M₁) ^ p) * ENNReal.ofReal (√(mN p) * (‖ax x‖ * (1 / d)) ^ p) := by gcongr; exact cos_abs _ p hd hD
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc]
        have : ‖ax x‖ * (1 / d) ≤ 1 / d := mul_le_of_le_one_left (by positivity) (ax_norm_le x)
        gcongr

/-- **The drift of `exp (t |x|/√(D-1))`** with `t` proportional to the dimension. -/
theorem drift_step [Nontrivial E] (A : Att M₀ M₁ τ Λ N h 0 K c) (hM₀ : 1 ≤ M₀) (es : s = (Module.finrank ℝ E : ℝ) - 1)
    (hs : 0 < s)
    (h0 : 0 < h) {ϑ t : ℝ} (hϑ : K * h ≤ ϑ) (t0 : 0 ≤ t) (t1 : exp (-(t * τ)) ≤ 1 / 4)
    (t2 : 4 * exp (t * ϑ - Module.finrank ℝ E / 16) ≤ 1 / 4) (x : E) :
    ∫⁻ y, ENNReal.ofReal (exp (t * √(rad s y))) ∂ends (ray E (√s * h) K) x ≤
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (exp (t * √(rad s x))) + ENNReal.ofReal (exp (t * (√M₀ + ϑ))) := by
  have R0 := rad_nonneg hs x
  have m : Measurable fun y : E => ENNReal.ofReal (exp (t * √(rad s y))) := by
    have := rad_measurable (E := E) s; fun_prop
  rw [lint_ends (ray_measurable _ _) m]
  have up : ∀ u : Dir E, √(rad s (ray E (√s * h) K (x, u)).1) ≤ √(rad s x) + ϑ := fun u => by
    rw [rad_ray es hs h0]
    have := (iter_mem h0 le_rfl (z := (rad s x, √(rad s x) * ⟪(u : E), ax x⟫)) (start_mem R0 (cos_le x u)) K).2.1
    simp only at this
    linarith
  rcases le_or_gt M₀ (rad s x) with hx | hx
  · refine le_trans ?_ le_self_add
    have xne : x ≠ 0 := by rintro rfl; simp [rad] at hx; linarith
    have e1 : ‖ax x‖ = 1 := by rw [ax, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr xne)]
    have mB : MeasurableSet {u : Dir E | 1 / 2 < ⟪(u : E), ax x⟫} := by
      have : Measurable fun u : Dir E => ⟪(u : E), ax x⟫ := by fun_prop
      exact measurableSet_lt measurable_const this
    calc _ ≤ ∫⁻ u : Dir E, (ENNReal.ofReal (exp (-(t * τ)) * exp (t * √(rad s x))) +
          {u : Dir E | 1 / 2 < ⟪(u : E), ax x⟫}.indicator (fun _ => ENNReal.ofReal (exp (t * ϑ) * exp (t * √(rad s x)))) u)
            ∂unif E := by
          refine lintegral_mono fun u => ?_
          rcases le_or_gt ⟪(u : E), ax x⟫ (1 / 2) with hu | hu
          · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
            rw [← exp_add, rad_ray es hs h0]
            have := A.far (rad s x, √(rad s x) * ⟪(u : E), ax x⟫) (start_mem R0 (cos_le x u)) hx (by
              simp only; have := sqrt_nonneg (rad s x); nlinarith)
            simp only at this
            exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left this t0])
          · refine le_add_left ?_
            rw [indicator_of_mem (by exact hu), ← exp_add]
            exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (up u) t0]))
      _ = ENNReal.ofReal (exp (-(t * τ)) * exp (t * √(rad s x))) +
          ENNReal.ofReal (exp (t * ϑ) * exp (t * √(rad s x))) * unif E {u : Dir E | 1 / 2 < ⟪(u : E), ax x⟫} := by
          rw [lintegral_add_left measurable_const, lintegral_indicator_const mB]; simp
      _ ≤ ENNReal.ofReal (exp (-(t * τ)) * exp (t * √(rad s x))) +
          ENNReal.ofReal (exp (t * ϑ) * exp (t * √(rad s x))) * ENNReal.ofReal (4 * exp (-(Module.finrank ℝ E / 16 : ℝ))) := by
          gcongr
          have sub : {u : Dir E | 1 / 2 < ⟪(u : E), ax x⟫} ⊆ {u | 1 / 2 ≤ |⟪(u : E), ax x⟫|} := fun u hu => by
            rw [mem_ofPred_eq] at hu ⊢
            exact hu.le.trans (le_abs_self _)
          refine (measure_mono sub).trans ((cos_tail e1 (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_))
          rw [show (Module.finrank ℝ E : ℝ) * (1 / 2) ^ 2 / 4 = Module.finrank ℝ E / 16 by ring]
          have : √(2 : ℝ) ≤ 4 := by rw [sqrt_le_left (by norm_num)]; norm_num
          gcongr
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [sub_eq_add_neg, exp_add] at t2
          have : 0 < exp (t * √(rad s x)) := exp_pos _
          nlinarith [mul_le_mul_of_nonneg_right t1 this.le, mul_le_mul_of_nonneg_right t2 this.le]
  · refine le_add_left ?_
    calc _ ≤ ∫⁻ _ : Dir E, ENNReal.ofReal (exp (t * (√M₀ + ϑ))) ∂unif E := by
          refine lintegral_mono fun u => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
          have : √(rad s x) ≤ √M₀ := sqrt_le_sqrt hx.le
          exact mul_le_mul_of_nonneg_left (by linarith [up u]) t0
      _ = _ := by simp

end one

/-! ### The fixed radius as a function of the step -/

theorem EE_lip {t t' R : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 16) (t0' : 0 < t') (t1' : t' ≤ 1 / 16) (hR : |R - 1| ≤ 1 / 4) :
    |EE t 0 R - EE t' 0 R| ≤ 12 * |t - t'| := by
  rw [abs_le] at hR
  have x0 : 0 < xR t 0 R := by unfold xR; nlinarith [mul_pos t0 t0]
  have x0' : 0 < xR t' 0 R := by unfold xR; nlinarith [mul_pos t0' t0']
  have x1 : xR t 0 R ≤ 1 / 8 := by unfold xR; nlinarith
  have x1' : xR t' 0 R ≤ 1 / 8 := by unfold xR; nlinarith
  have dx : |xR t 0 R - xR t' 0 R| ≤ 3 / 2 * |t - t'| := by
    have : xR t 0 R - xR t' 0 R = (t - t') * (R + (t + t') / 4) := by unfold xR; ring
    rw [this, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith
  have l1 := LocalContraction.lip_a1 x0 (by linarith) x0' (by linarith)
  have l2 := LocalContraction.lip_cosh x0 (by linarith) x0' (by linarith)
  have b := (LyapunovStep.series_bounds x0 (by linarith)).2.1
  rw [one_mul, abs_of_pos x0] at b
  unfold EE
  simp only [zero_div, zero_mul, add_zero]
  generalize LyapunovStep.a1 (xR t 0 R) = A at *
  generalize LyapunovStep.a1 (xR t' 0 R) = A' at *
  generalize cosh √(xR t 0 R) = C at *
  generalize cosh √(xR t' 0 R) = C' at *
  have e : R * A + t / 2 * A - C - (R * A' + t' / 2 * A' - C') = (R + t' / 2) * (A - A') + (t - t') / 2 * A - (C - C') := by ring
  rw [e]
  have f1 : |(R + t' / 2) * (A - A')| ≤ 3 / 2 * (2 * (3 / 2 * |t - t'|)) := by
    rw [abs_mul]
    refine mul_le_mul ?_ (l1.trans (by linarith)) (abs_nonneg _) (by norm_num)
    rw [abs_le]; constructor <;> linarith
  have f2 : |(t - t') / 2 * A| ≤ |t - t'| := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : |A| ≤ 2 := by rw [abs_le] at b ⊢; constructor <;> linarith [b.1, b.2]
    nlinarith [abs_nonneg (t - t')]
  have f3 : |C - C'| ≤ 2 * (3 / 2 * |t - t'|) := l2.trans (by linarith)
  calc _ ≤ |(R + t' / 2) * (A - A')| + |(t - t') / 2 * A| + |C - C'| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith [abs_nonneg (t - t')]

theorem fix_EE {h R : ℝ} (h0 : 0 < h) (hR : |R - 1| ≤ 1 / 4) (hF : FF h 0 (R, 0) = (R, 0)) : EE (h ^ 2) 0 R = 0 := by
  have b := (abs_le.mp hR).1
  have m : (0 : ℝ) < R - 0 ^ 2 := by norm_num; linarith
  refine (fixed_iff h0 (LyapunovStep.ZZ_pos h0 le_rfl m).ne').mp ?_
  rw [FF_eq h0 le_rfl (by simp; linarith)] at hF
  have := congrArg Prod.fst hF
  simpa using this

/-- Fixed radii at two steps. -/
theorem fix_lip {h h' R R' : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 4) (h0' : 0 < h') (h1' : h' ≤ 1 / 4) (hR : |R - 1| ≤ 1 / 4)
    (hR' : |R' - 1| ≤ 1 / 4) (hF : FF h 0 (R, 0) = (R, 0)) (hF' : FF h' 0 (R', 0) = (R', 0)) :
    |R - R'| ≤ 24 * |h ^ 2 - h' ^ 2| := by
  have t1 : h ^ 2 ≤ 1 / 16 := by nlinarith
  have t1' : h' ^ 2 ≤ 1 / 16 := by nlinarith
  have a := EE_slope (s := 0) (pow_pos h0 2) le_rfl (by linarith) hR hR'
  have b := EE_lip (pow_pos h0 2) t1 (pow_pos h0' 2) t1' hR'
  rw [fix_EE h0 hR hF] at a
  rw [fix_EE h0' hR' hF', sub_zero] at b
  have : |R - R'| ≤ |EE (h ^ 2) 0 R'| + 1 / 2 * |R - R'| := by
    calc |R - R'| = |(-(0 - EE (h ^ 2) 0 R' - (R - R'))) + (-EE (h ^ 2) 0 R')| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_neg, abs_neg]; linarith)
  linarith

/-- The limit map in the rapidity form of `LimitOrbit`. -/
theorem FF_orbit {h : ℝ} (h0 : 0 < h) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) : FF h 0 z = LimitOrbit.F h z := by
  have := dkd_scale one_pos h0 hz
  simp only [sqrt_one, one_mul, div_one, Prod.mk.eta] at this
  rw [← this]
  simp only [DKD, runR, subR, LimitOrbit.F, LimitOrbit.ee, LimitOrbit.rr, LimitOrbit.pp]
  have e : z.1 + 2 * (h / 2) * z.2 + (h / 2) ^ 2 = z.1 + h * z.2 + h ^ 2 / 4 := by ring
  rw [e]
  refine Prod.ext ?_ ?_ <;> simp only [mul_one] <;> ring

/-- `R_c = δ / sinh δ` is the fixed radius, and it is near one for `h ≤ 1/4`. -/
theorem Rc_fix {h δ : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 4) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) :
    |δ / sinh δ - 1| ≤ 1 / 4 ∧ FF h 0 (δ / sinh δ, 0) = (δ / sinh δ, 0) := by
  have S0 : 0 < sinh δ := sinh_pos_iff.mpr d0
  have R0 : 0 < δ / sinh δ := div_pos d0 S0
  refine ⟨?_, by rw [FF_orbit h0 (by simpa using R0.le)]; exact LimitOrbit.fixed h0 d0 hd⟩
  -- `δ ≤ 1/2`
  have d1 : δ ≤ 1 / 2 := by
    by_contra hc
    push Not at hc
    have m := LimitOrbit.mono (show (1 / 2 : ℝ) ∈ Ici (0 : ℝ) by norm_num) (show δ ∈ Ici (0 : ℝ) from d0.le) hc
    simp only at m
    rw [hd] at m
    have q : (1 / 8 : ℝ) ≤ tanh (1 / 2 / 2) := by
      rw [show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num, tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos _)]
      have s1 : (1 / 4 : ℝ) ≤ sinh (1 / 4) := self_le_sinh_iff.mpr (by norm_num)
      have c1 : cosh (1 / 4 : ℝ) ≤ 2 := by
        have e1 := cosh_eq (1 / 4 : ℝ)
        have e2 : exp (1 / 4 : ℝ) ≤ 2 := by
          have := exp_one_lt_d9
          calc exp (1 / 4 : ℝ) ≤ exp (1 / 2) := exp_le_exp.mpr (by norm_num)
            _ ≤ 2 := by
              have : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
              nlinarith [exp_pos (1 / 2 : ℝ)]
        have e3 : exp (-(1 / 4) : ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
        rw [e1]; linarith
      linarith
    nlinarith
  have up : δ / sinh δ ≤ 1 := (div_le_one S0).mpr (self_le_sinh_iff.mpr d0.le)
  have lo : 3 / 4 ≤ δ / sinh δ := by
    rw [le_div_iff₀ S0]
    have hx : |δ| ≤ 1 := by rw [abs_of_pos d0]; linarith
    have hy : |-δ| ≤ 1 := by rwa [abs_neg]
    have p1 := exp_bound hx (n := 3) (by norm_num)
    have p2 := exp_bound hy (n := 3) (by norm_num)
    rw [abs_neg, abs_of_pos d0] at p2
    rw [abs_of_pos d0] at p1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at p1 p2
    norm_num [Nat.factorial] at p1 p2
    rw [abs_le] at p1 p2
    rw [sinh_eq]
    have : δ ^ 3 ≤ δ / 4 := by nlinarith [mul_pos d0 d0]
    linarith [p1.2, p2.1]
  rw [abs_le]; constructor <;> linarith

end RTS.RadiusExact
