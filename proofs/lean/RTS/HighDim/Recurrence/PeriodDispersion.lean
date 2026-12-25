import RTS.HighDim.Recurrence.RadialWavePeriod
import RTS.HighDim.Recurrence.FirstRecurrenceDeficit

/-!
# The dispersion of the period in high dimension (paper: `res:recurrence`)

For the targets `e^{-D γ(|x|²/D) - c}` the sum `2π² Σ_n n² f_n CV_n²` of `LargeRecurrence.disp2` at the arc `S = √D 2π/w` is at
most `C D^{-2}` (`spread`). Near the circular orbit the period is close to `√D 2π/w` (`LargeSwing.period_near`). An orbit that
is not close to the circular one stays away from it, and there `T² q² ≤ 128 ∫₀¹ |x|⁴ ds` (`LargeWave.Wave.bound`).
-/

open MeasureTheory Measure Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace Topology ENNReal

namespace RTS.LargeSpread

open Sampler FlowMap FlowRadial FlowFrequency LargeOrbit LargePeriod LargeWave LargeShell LargeCenter LargeReturn LargeRecurrence
  LargeRadialLocal LargeFirst LargeSwing

variable {γ γ' : ℝ → ℝ} {ρ₀ : ℝ}

/-- The derivatives of the coefficients for `γ'` three times continuously differentiable at `ρ₀`. -/
theorem loc' (h : Shell γ γ' ρ₀) (hc : ContDiffAt ℝ 3 γ' ρ₀) : ∃ C₄ r₄, Loc' (fun y => 2 * γ' (ρ₀ + y) * (ρ₀ + y))
    (fun y => 2 * γ' (ρ₀ + y)) (fun y => 2 * deriv γ' (ρ₀ + y) * (ρ₀ + y) + 2 * γ' (ρ₀ + y)) (fun y => 2 * deriv γ' (ρ₀ + y))
    (ww γ' ρ₀) C₄ r₄ := by
  obtain ⟨w0, w2⟩ := ww_pos h
  have h1 : ContDiffAt ℝ 1 (deriv γ') ρ₀ := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ γ') ρ₀ := hc.fderiv_right (by norm_num)
    exact h1.clm_apply contDiffAt_const
  have hF : ContDiffAt ℝ 1 (fun ρ => 2 * deriv γ' ρ * ρ + 2 * γ' ρ) ρ₀ :=
    ((contDiffAt_const.mul h1).mul contDiffAt_id).add (contDiffAt_const.mul (hc.of_le (by norm_num)))
  have hG : ContDiffAt ℝ 1 (fun ρ => 2 * deriv γ' ρ) ρ₀ := contDiffAt_const.mul h1
  obtain ⟨K, s, hs, hK⟩ := hF.exists_lipschitzOnWith
  obtain ⟨K', s', hs', hK'⟩ := hG.exists_lipschitzOnWith
  have dd : ∀ᶠ y in 𝓝 ρ₀, DifferentiableAt ℝ γ' y := (hc.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  obtain ⟨e, e0, he⟩ := Metric.eventually_nhds_iff.mp (dd.and (Filter.Eventually.and hs hs'))
  have ball : ∀ y, |y| ≤ min (e / 2) 1 → dist (ρ₀ + y) ρ₀ < e := fun y hy => by
    rw [Real.dist_eq, add_sub_cancel_left]; linarith [hy.trans (min_le_left _ _)]
  have sh : ∀ y : ℝ, HasDerivAt (fun y => ρ₀ + y) 1 y := fun y => (hasDerivAt_id' y).const_add ρ₀
  have K0 : (0 : ℝ) ≤ K := K.2
  have K0' : (0 : ℝ) ≤ K' := K'.2
  refine ⟨K + K' + |2 * deriv γ' ρ₀|, min (e / 2) 1, by positivity, by positivity, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_,
    fun y hy => ?_⟩
  · have a := (he (ball y hy)).1.hasDerivAt.comp y (sh y)
    exact ((a.const_mul 2).mul (sh y)).congr_deriv (by simp only [Function.comp_apply]; ring)
  · have a := (he (ball y hy)).1.hasDerivAt.comp y (sh y)
    exact (a.const_mul 2).congr_deriv (by ring)
  · have := hK.dist_le_mul _ (he (ball y hy)).2.1 ρ₀ (mem_of_mem_nhds hs)
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at this
    have e1 : ww γ' ρ₀ ^ 2 / 2 = 2 * deriv γ' ρ₀ * ρ₀ + 2 * γ' ρ₀ := by rw [w2]; ring
    rw [e1]
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (2 * deriv γ' ρ₀)]) (abs_nonneg _))
  · have := hK'.dist_le_mul _ (he (ball y hy)).2.2 ρ₀ (mem_of_mem_nhds hs')
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at this
    have h2 := abs_add_le (2 * deriv γ' (ρ₀ + y) - 2 * deriv γ' ρ₀) (2 * deriv γ' ρ₀)
    rw [sub_add_cancel] at h2
    have h3 : (K' : ℝ) * |y| ≤ K' * 1 := mul_le_mul_of_nonneg_left (hy.trans (min_le_right _ _)) K0'
    linarith

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem amp_eq (z : Phase E) : amp ρ₀ z = |yy ρ₀ z| + |qs z| + 1 / √(Module.finrank ℝ E - 1) := by
  rw [amp, qs, yy, abs_div, abs_of_nonneg (sqrt_nonneg (Module.finrank ℝ E : ℝ))]; rfl

/-- The period in orbital units. -/
noncomputable def Ts (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (γ' : ℝ → ℝ)
    (z : Phase E) : ℝ :=
  TR (gD' γ' (Module.finrank ℝ E)) z / √(Module.finrank ℝ E)

/-- The start is an equilibrium of the radial motion. -/
def Eq0 (γ' : ℝ → ℝ) (z : Phase E) : Prop :=
  ⟪z.1, (z.2 : E)⟫ = 0 ∧ acq (cod E : ℝ)⁻¹ (gD' γ' (Module.finrank ℝ E)) z = 0

theorem waves (h : Shell γ γ' ρ₀) (hD : 2 ≤ Module.finrank ℝ E) {z : Phase E} (hz : 0 < ‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2)
    (hn : ¬Eq0 γ' z) :
    Wave (fun t => rr (fE E (gD' γ' (Module.finrank ℝ E)) t z)) (fun t => ⟪(fE E (gD' γ' (Module.finrank ℝ E)) t z).1,
      ((fE E (gD' γ' (Module.finrank ℝ E)) t z).2 : E)⟫) (fun t => acq (cod E : ℝ)⁻¹ (gD' γ' (Module.finrank ℝ E))
        (fE E (gD' γ' (Module.finrank ℝ E)) t z)) (TR (gD' γ' (Module.finrank ℝ E)) z) ∧
    Wave (fun θ => yy ρ₀ (ft E γ' θ z) + ρ₀) (fun θ => qs (ft E γ' θ z))
      (fun θ => acq (cod E : ℝ)⁻¹ (gD' γ' (Module.finrank ℝ E))
      (ft E γ' θ z)) (Ts E γ' z) := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have s0 : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
  have W := wave (h.deriv D0 0) (h.lipD _) (h.monoD D0) (mul_nonneg D0.le h.pos.le) (h.pos' D0) (c_pos hD) hz hn
  refine ⟨W, ?_⟩
  have W2 := scale W s0
  have e : (fun θ => yy ρ₀ (ft E γ' θ z) + ρ₀) = fun θ => ‖(fl (cod E : ℝ)⁻¹ (gD' γ' (Module.finrank ℝ E))
      (√(Module.finrank ℝ E) * θ) z).1‖ ^ 2 / √(Module.finrank ℝ E : ℝ) ^ 2 := by
    funext θ; rw [yy, sub_add_cancel, sq_sqrt D0.le]; rfl
  rw [e]; exact W2

/-- `x` stays not parallel to `u`. -/
theorem pos_along (h : Shell γ γ' ρ₀) (hD : 2 ≤ Module.finrank ℝ E) {z : Phase E} (hz : 0 < ‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2)
    (t : ℝ) :
    0 < ‖(fE E (gD' γ' (Module.finrank ℝ E)) t z).1‖ ^ 2 - ⟪(fE E (gD' γ' (Module.finrank ℝ E)) t z).1,
      ((fE E (gD' γ' (Module.finrank ℝ E)) t z).2 : E)⟫ ^ 2 := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  rw [fE, fl_inv (h.deriv D0 0) (h.lipD _)]; positivity

/-- An orbit through an equilibrium is an equilibrium. -/
theorem eq0_along (h : Shell γ γ' ρ₀) (hD : 2 ≤ Module.finrank ℝ E) {z : Phase E} {t : ℝ}
    (ht : Eq0 γ' (fE E (gD' γ' (Module.finrank ℝ E)) t z)) : Eq0 γ' z := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have k := still (h.deriv D0 0) (h.lipD _) ht.1 ht.2 (-t)
  rw [fE, ← fl_add (h.lipD _), add_neg_cancel, fl_zero (h.lipD _)] at k
  have k1 := congrArg Prod.fst k
  have k2 := congrArg Prod.snd k
  simp only [Rq] at k1 k2
  obtain ⟨a, b⟩ := ht
  refine ⟨k2.trans a, ?_⟩
  rw [acq] at b ⊢
  rw [k1, k2]; exact b

end

/-- **The estimate along one orbit.** -/
theorem point (h : Shell γ γ' ρ₀) (hc : ContDiffAt ℝ 3 γ' ρ₀) : ∃ K > 0, ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E], 2 ≤ Module.finrank ℝ E → ∀ z : Phase E, 0 < ‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2 →
      ENNReal.ofReal ((2 * π / ww γ' ρ₀ - Ts E γ' z) ^ 2 * qs z ^ 2) ≤ ENNReal.ofReal (K * (amp ρ₀ z ^ 6 + amp ρ₀ z ^ 8)) +
        ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (K * (amp ρ₀ (fE E (gD' γ' (Module.finrank ℝ E))
          (s * TR (gD' γ' (Module.finrank ℝ E)) z) z) ^ 6 + amp ρ₀ (fE E (gD' γ' (Module.finrank ℝ E))
          (s * TR (gD' γ' (Module.finrank ℝ E)) z) z) ^ 8)) := by
  obtain ⟨b₂, C₃, r₀, H⟩ := loc h hc
  obtain ⟨C₄, r₄, H'⟩ := loc' h hc
  obtain ⟨w0, -⟩ := ww_pos h
  have p := h.pos
  obtain ⟨C, C1, a₁, a0, near⟩ := period_near H H'
  obtain ⟨w, hw⟩ : ∃ w, w = ww γ' ρ₀ := ⟨_, rfl⟩
  rw [← hw] at w0 near ⊢
  have πp := pi_pos
  have C0 : 0 < C := by linarith
  obtain ⟨a', ha'⟩ : ∃ a', a' = a₁ / (2 * C + 1) := ⟨_, rfl⟩
  have a'0 : 0 < a' := by rw [ha']; positivity
  have a'1 : a' ≤ a₁ := by rw [ha', div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (1 + ρ₀ ^ 2) / a' ^ 6 := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  refine ⟨C ^ 2 + 2 * (2 * π / w) ^ 2 / a₁ ^ 4 + 256 * M, by positivity, fun E _ _ _ hD z hz => ?_⟩
  have hD' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have D1 : (0 : ℝ) < Module.finrank ℝ E - 1 := by linarith
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have s0 : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
  have s2 : √(Module.finrank ℝ E : ℝ) ^ 2 = Module.finrank ℝ E := sq_sqrt D0.le
  have k1 : 0 ≤ C ^ 2 := by positivity
  have k2 : 0 ≤ 2 * (2 * π / w) ^ 2 / a₁ ^ 4 := by positivity
  by_cases q0 : ⟪z.1, (z.2 : E)⟫ = 0
  · rw [qs, q0]; simp
  have hn : ¬Eq0 γ' z := fun e => q0 e.1
  -- the bounds of a start of small size
  have small : ∀ z : Phase E, 0 < ‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2 → ¬Eq0 γ' z → amp ρ₀ z ≤ a₁ →
      (∀ θ, |yy ρ₀ (ft E γ' θ z)| ≤ C * amp ρ₀ z ∧ |qs (ft E γ' θ z)| ≤ C * amp ρ₀ z) ∧
        |2 * π / w - Ts E γ' z| * |qs z| ≤ C * amp ρ₀ z ^ 3 := fun z hz hn hA => by
    have n0 : 0 < 1 / √(Module.finrank ℝ E - 1 : ℝ) := by positivity
    have e := amp_eq (ρ₀ := ρ₀) z
    have A0 : 0 < amp ρ₀ z := by rw [e]; positivity
    have ν0 : 1 / ((Module.finrank ℝ E : ℝ) - 1) ≤ amp ρ₀ z ^ 2 := by
      have h1 : 1 / √(Module.finrank ℝ E - 1 : ℝ) ≤ amp ρ₀ z := by rw [e]; linarith [abs_nonneg (yy ρ₀ z), abs_nonneg (qs z)]
      have h2 := pow_le_pow_left₀ n0.le h1 2
      rwa [div_pow, one_pow, sq_sqrt D1.le] at h2
    have := near (1 / (Module.finrank ℝ E - 1)) (amp ρ₀ z) ρ₀ (Ts E γ' z) _ _ _ (by positivity) A0 hA ν0 (sol h hD z)
      (waves h hD hz hn).2 (by
        simp only [ft_zero h]
        intro ⟨x, y⟩
        exact hn ⟨(div_eq_zero_iff.mp x).resolve_right s0.ne', y⟩) (by rw [ft_zero h, e]; linarith [abs_nonneg (qs z)])
      (by rw [ft_zero h, e]; linarith [abs_nonneg (yy ρ₀ z)])
    rw [ft_zero h] at this
    exact ⟨this.1, this.2.2⟩
  have A0 := amp_nonneg ρ₀ z
  obtain ⟨A, hA⟩ : ∃ A, A = amp ρ₀ z := ⟨_, rfl⟩
  have qA : qs z ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have : 0 ≤ 1 / √(Module.finrank ℝ E - 1 : ℝ) := by positivity
    rw [hA, amp_eq]; linarith [abs_nonneg (yy ρ₀ z)]
  rcases le_or_gt (amp ρ₀ z) a₁ with hs | hs
  · -- near the circular orbit
    refine le_add_of_le_of_nonneg (ENNReal.ofReal_le_ofReal ?_) zero_le
    have := pow_le_pow_left₀ (by positivity) (small z hz hn hs).2 2
    rw [mul_pow, sq_abs, sq_abs, ← hA] at this
    rw [← hA] at A0 ⊢
    calc _ ≤ (C * A ^ 3) ^ 2 := this
      _ = C ^ 2 * A ^ 6 := by ring
      _ ≤ (C ^ 2 + 2 * (2 * π / w) ^ 2 / a₁ ^ 4 + 256 * M) * (A ^ 6 + A ^ 8) :=
        mul_le_mul (by linarith) (by linarith [pow_nonneg A0 8]) (by positivity) (by positivity)
  · -- the orbit stays away from the circular one
    have away : ∀ t, a' < amp ρ₀ (fE E (gD' γ' (Module.finrank ℝ E)) t z) := fun t => by
      by_contra hc
      push Not at hc
      have b := (small _ (pos_along h hD hz t) (fun e => hn (eq0_along h hD e)) (hc.trans a'1)).1 (-t / √(Module.finrank ℝ E))
      have e : ft E γ' (-t / √(Module.finrank ℝ E)) (fE E (gD' γ' (Module.finrank ℝ E)) t z) = z := by
        rw [ft, show √(Module.finrank ℝ E : ℝ) * (-t / √(Module.finrank ℝ E)) = -t by field_simp, fE, ← fl_add (h.lipD _),
            add_neg_cancel,
          fl_zero (h.lipD _)]
      rw [e] at b
      have n1 : 1 / √(Module.finrank ℝ E - 1 : ℝ) ≤ amp ρ₀ (fE E (gD' γ' (Module.finrank ℝ E)) t z) := by
        rw [amp_eq]; linarith [abs_nonneg (yy ρ₀ (fE E (gD' γ' (Module.finrank ℝ E)) t z)),
          abs_nonneg (qs (fE E (gD' γ' (Module.finrank ℝ E)) t z))]
      have : amp ρ₀ z ≤ (2 * C + 1) * a' := by
        rw [amp_eq]
        have := mul_le_mul_of_nonneg_left hc C0.le
        linarith [b.1, b.2]
      rw [ha', mul_div_cancel₀ _ (by positivity)] at this
      linarith
    obtain ⟨W, -⟩ := waves h hD hz hn
    obtain ⟨T, hT⟩ : ∃ T, T = TR (gD' γ' (Module.finrank ℝ E)) z := ⟨_, rfl⟩
    have Wb := W.bound
    rw [← hT] at Wb ⊢
    have cR : Continuous fun s : ℝ => rr (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z) ^ 2 :=
      ((continuous_iff_continuousAt.mpr fun t => (W.dR t).continuousAt).comp (continuous_id.mul continuous_const)).pow 2
    have ez : fE E (gD' γ' (Module.finrank ℝ E)) 0 z = z := fl_zero (h.lipD _) z
    rw [ez] at Wb
    have t1 : Ts E γ' z ^ 2 * qs z ^ 2 ≤ 128 * ∫ s in (0 : ℝ)..1, (rr (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z) /
        Module.finrank ℝ E) ^ 2 := by
      have e : ∀ s : ℝ, (rr (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z) / (Module.finrank ℝ E : ℝ)) ^ 2 =
          rr (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z) ^ 2 / (Module.finrank ℝ E : ℝ) ^ 2 := fun s => div_pow _ _ _
      simp only [e]
      rw [intervalIntegral.integral_div, Ts, ← hT, qs, div_pow, div_pow, s2, div_mul_div_comm, ← sq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right Wb (by positivity)
    have t2 : (2 * π / w - Ts E γ' z) ^ 2 * qs z ^ 2 ≤ 2 * (2 * π / w) ^ 2 * A ^ 2 + 256 * ∫ s in (0 : ℝ)..1,
        (rr (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z) / Module.finrank ℝ E) ^ 2 := by
      have h1 : (2 * π / w - Ts E γ' z) ^ 2 ≤ 2 * (2 * π / w) ^ 2 + 2 * Ts E γ' z ^ 2 := by
        nlinarith [sq_nonneg (2 * π / w + Ts E γ' z)]
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (qs z))
      have h3 := mul_le_mul_of_nonneg_left qA (by positivity : 0 ≤ 2 * (2 * π / w) ^ 2)
      linarith
    rw [← hA] at hs A0 ⊢
    refine (ENNReal.ofReal_le_ofReal t2).trans ?_
    have cR2 : Continuous fun s : ℝ => (rr (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z) / (Module.finrank ℝ E : ℝ)) ^ 2 := by
      simp only [div_pow]; exact cR.div_const _
    have i0 : 0 ≤ ∫ s in (0 : ℝ)..1, (rr (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z) / (Module.finrank ℝ E : ℝ)) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_
    · have h1 : 1 ≤ A ^ 4 / a₁ ^ 4 := by rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ a0.le hs.le 4
      calc 2 * (2 * π / w) ^ 2 * A ^ 2 = 2 * (2 * π / w) ^ 2 * A ^ 2 * 1 := (mul_one _).symm
        _ ≤ 2 * (2 * π / w) ^ 2 * A ^ 2 * (A ^ 4 / a₁ ^ 4) := by gcongr
        _ = 2 * (2 * π / w) ^ 2 / a₁ ^ 4 * A ^ 6 := by ring
        _ ≤ _ := mul_le_mul (by linarith) (by linarith [pow_nonneg A0 8]) (by positivity) (by positivity)
    · have c2 : Continuous fun s : ℝ =>
        256 * (rr (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z) / (Module.finrank ℝ E : ℝ)) ^ 2 :=
        continuous_const.mul cR2
      rw [← intervalIntegral.integral_const_mul, ← lint_unit c2 fun s => mul_nonneg (by norm_num) (sq_nonneg _)]
      refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
      obtain ⟨B, hB⟩ : ∃ B, B = amp ρ₀ (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z) := ⟨_, rfl⟩
      have aB := away (s * T)
      rw [← hB] at aB ⊢
      have B0 : 0 < B := a'0.trans aB
      have r1 : rr (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z) / (Module.finrank ℝ E : ℝ) ≤ B + ρ₀ := by
        have e : rr (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z) / (Module.finrank ℝ E : ℝ) =
            yy ρ₀ (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z) + ρ₀ := by rw [yy, sub_add_cancel]; rfl
        have : 0 ≤ 1 / √(Module.finrank ℝ E - 1 : ℝ) := by positivity
        rw [e, hB, amp_eq]
        linarith [le_abs_self (yy ρ₀ (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z)),
          abs_nonneg (qs (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z))]
      have r0 : 0 ≤ rr (fE E (gD' γ' (Module.finrank ℝ E)) (s * T) z) / (Module.finrank ℝ E : ℝ) :=
        div_nonneg (sq_nonneg _) D0.le
      have r2 := pow_le_pow_left₀ r0 r1 2
      have h1 : 1 ≤ B ^ 6 / a' ^ 6 := by rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ a'0.le aB.le 6
      have h2 : (B + ρ₀) ^ 2 ≤ 2 * (1 + ρ₀ ^ 2) * (1 + B ^ 2) := by
        nlinarith [sq_nonneg (B - ρ₀), mul_nonneg (sq_nonneg B) (sq_nonneg ρ₀)]
      have h3 : (B + ρ₀) ^ 2 ≤ M * (B ^ 6 + B ^ 8) := by
        calc (B + ρ₀) ^ 2 ≤ 2 * (1 + ρ₀ ^ 2) * (1 + B ^ 2) * 1 := by rw [mul_one]; exact h2
          _ ≤ 2 * (1 + ρ₀ ^ 2) * (1 + B ^ 2) * (B ^ 6 / a' ^ 6) := by gcongr
          _ = _ := by rw [hM]; ring
      calc _ ≤ 256 * (M * (B ^ 6 + B ^ 8)) := by gcongr; exact r2.trans h3
        _ = 256 * M * (B ^ 6 + B ^ 8) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **`res:recurrence`, the dispersion of the period in high dimension.** For `γ` convex on `[0, ∞)` with a locally Lipschitz
derivative, `2 ρ₀ γ'(ρ₀) = 1`, `γ'` three times continuously differentiable at `ρ₀`, and `w² = 4 (γ'(ρ₀) + ρ₀ γ''(ρ₀))`, there
are `C` and `D₀` such that for every `D ≥ D₀` and the target `e^{-D γ(|x|²/D) - c}` the sum `2π² Σ_n n² f_n CV_n²` at the arc
`S = √D 2π/w` is at most `C D^{-2}`. Here `f_n CV_n² = E [v_n (S/T - 1)²]/Var R`. -/
theorem spread (h : Shell γ γ' ρ₀) (hc : ContDiffAt ℝ 3 γ' ρ₀) : ∃ C > 0, ∃ D₀ : ℕ, ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], 2 ≤ Module.finrank ℝ E →
      D₀ ≤ Module.finrank ℝ E → ∀ c, IsProbabilityMeasure (rD E γ c) →
        disp2 E (gD γ (Module.finrank ℝ E) c) (gD' γ' (Module.finrank ℝ E)) (√(Module.finrank ℝ E) * (2 * π / ww γ' ρ₀)) ≤
          ENNReal.ofReal (C / (Module.finrank ℝ E : ℝ) ^ 2) := by
  obtain ⟨K, K0, pt⟩ := point h hc
  obtain ⟨C, C0, v, v0, D₀, sh⟩ := shell h
  refine ⟨8 * K * C / v, by positivity, D₀, fun E _ _ _ _ _ hD hDD c hP => ?_⟩
  have hD' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have s0 : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
  have s2 : √(Module.finrank ℝ E : ℝ) ^ 2 = Module.finrank ℝ E := sq_sqrt D0.le
  obtain ⟨mo, lo⟩ := sh E hD hDD c hP
  have hV := var_ge h hD v0 lo
  have F := flowD h hD (c := c)
  obtain ⟨-, mT, iT, -, -, all⟩ := recurrence (E := E) (h.deriv D0 c) (h.lipD _) hD (h.monoD D0) (mul_nonneg D0.le h.pos.le)
    (h.pos' D0)
  rw [(all _).2.2.2]
  obtain ⟨θs, hθs⟩ : ∃ θs, θs = 2 * π / ww γ' ρ₀ := ⟨_, rfl⟩
  rw [← hθs]
  simp only [← hθs] at pt
  -- the integrand in orbital units
  have e : ∀ z : Phase E, ENNReal.ofReal (2 * (√(Module.finrank ℝ E) * θs - TR (gD' γ' (Module.finrank ℝ E)) z) ^ 2 *
      ⟪z.1, (z.2 : E)⟫ ^ 2) = ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) ^ 2) *
        ENNReal.ofReal ((θs - Ts E γ' z) ^ 2 * qs z ^ 2) := fun z => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e1 : TR (gD' γ' (Module.finrank ℝ E)) z = √(Module.finrank ℝ E) * Ts E γ' z := by rw [Ts]; field_simp
    have e2 : ⟪z.1, (z.2 : E)⟫ = √(Module.finrank ℝ E) * qs z := by rw [qs]; field_simp
    rw [e1, e2, ← mul_sub, mul_pow, mul_pow, s2]; ring
  simp only [e]
  have mTs : Measurable (Ts E γ' : Phase E → ℝ) := mT.div_const _
  have mqs : Measurable (qs : Phase E → ℝ) := by unfold qs; fun_prop
  have m1 : Measurable fun z : Phase E => ENNReal.ofReal ((θs - Ts E γ' z) ^ 2 * qs z ^ 2) :=
    (((measurable_const.sub mTs).pow_const 2).mul (mqs.pow_const 2)).ennreal_ofReal
  have m6 : ∀ p : ℕ, Measurable fun z : Phase E => ENNReal.ofReal (amp ρ₀ z ^ p) := fun p =>
    ((measurable_amp ρ₀).pow_const p).ennreal_ofReal
  have mG : Measurable fun z : Phase E => ENNReal.ofReal (K * (amp ρ₀ z ^ 6 + amp ρ₀ z ^ 8)) :=
    ((((measurable_amp ρ₀).pow_const 6).add ((measurable_amp ρ₀).pow_const 8)).const_mul K).ennreal_ofReal
  rw [lintegral_const_mul _ m1]
  have G : ∫⁻ z : Phase E, ENNReal.ofReal (K * (amp ρ₀ z ^ 6 + amp ρ₀ z ^ 8)) ∂rD E γ c ≤
      ENNReal.ofReal (2 * K * C / (Module.finrank ℝ E : ℝ) ^ 3) := by
    have e1 : ∀ z : Phase E, ENNReal.ofReal (K * (amp ρ₀ z ^ 6 + amp ρ₀ z ^ 8)) =
        ENNReal.ofReal K * (ENNReal.ofReal (amp ρ₀ z ^ 6) + ENNReal.ofReal (amp ρ₀ z ^ 8)) := fun z => by
      have := amp_nonneg ρ₀ z
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul K0.le]
    simp only [e1]
    have m2 : Measurable fun z : Phase E => ENNReal.ofReal (amp ρ₀ z ^ 6) + ENNReal.ofReal (amp ρ₀ z ^ 8) := (m6 6).add (m6 8)
    rw [lintegral_const_mul _ m2, lintegral_add_left (m6 6)]
    have b1 := mo 6 (by norm_num)
    have b2 := mo 8 le_rfl
    have p3 : √(Module.finrank ℝ E : ℝ) ^ 6 = (Module.finrank ℝ E : ℝ) ^ 3 := by rw [show 6 = 2 * 3 from rfl, pow_mul, s2]
    have p4 : √(Module.finrank ℝ E : ℝ) ^ 8 = (Module.finrank ℝ E : ℝ) ^ 4 := by rw [show 8 = 2 * 4 from rfl, pow_mul, s2]
    rw [p3] at b1
    rw [p4] at b2
    have b3 : C / (Module.finrank ℝ E : ℝ) ^ 4 ≤ C / (Module.finrank ℝ E : ℝ) ^ 3 :=
      div_le_div_of_nonneg_left C0.le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    refine (mul_le_mul_right (add_le_add b1 (b2.trans (ENNReal.ofReal_le_ofReal b3))) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul K0.le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have I : ∫⁻ z : Phase E, ENNReal.ofReal ((θs - Ts E γ' z) ^ 2 * qs z ^ 2) ∂rD E γ c ≤
      ENNReal.ofReal (4 * K * C / (Module.finrank ℝ E : ℝ) ^ 3) := by
    have a1 : ∀ᵐ z ∂rD E γ c, 0 < ‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2 := ae_pos hD
    refine (lintegral_mono_ae (a1.mono fun z hz => pt E hD z hz)).trans ?_
    rw [lintegral_add_left mG, ← orbit_mean F mT iT mG]
    refine (add_le_add G G).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have Vp : 0 < v * Module.finrank ℝ E := by positivity
  calc _ ≤ ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) ^ 2) * ENNReal.ofReal (4 * K * C / (Module.finrank ℝ E : ℝ) ^ 3) /
        ENNReal.ofReal (v * Module.finrank ℝ E) :=
        ENNReal.div_le_div (mul_le_mul_right I _) (ENNReal.ofReal_le_ofReal hV)
    _ = ENNReal.ofReal (8 * K * C / v / (Module.finrank ℝ E : ℝ) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos Vp]
        congr 1; field_simp; ring

/-- **`res:recurrence`, the deficit at the first recurrence.** In the setting of `spread` let `θ` be a maximiser of `C_R(√D ·)`
over the window `[π/w, 3π/w]`, so that `S_rec = √D θ`. For `D ≥ D₀`,

`1 - C_R(S_rec) ≤ 2π² Σ_n n² f_n CV_n² ≤ C D^{-2}`, with the sum taken at the arc `√D 2π/w`. -/
theorem deficit (h : Shell γ γ' ρ₀) (hc : ContDiffAt ℝ 3 γ' ρ₀) : ∃ C > 0, ∃ D₀ : ℕ, ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], 2 ≤ Module.finrank ℝ E →
      D₀ ≤ Module.finrank ℝ E → ∀ c, IsProbabilityMeasure (rD E γ c) → ∀ θ ∈ Icc (π / ww γ' ρ₀) (3 * π / ww γ' ρ₀),
        IsMaxOn (CR E γ γ' c) (Icc (π / ww γ' ρ₀) (3 * π / ww γ' ρ₀)) θ →
          ENNReal.ofReal (1 - CR E γ γ' c θ) ≤ disp2 E (gD γ (Module.finrank ℝ E) c) (gD' γ' (Module.finrank ℝ E))
            (√(Module.finrank ℝ E) * (2 * π / ww γ' ρ₀)) ∧
          disp2 E (gD γ (Module.finrank ℝ E) c) (gD' γ' (Module.finrank ℝ E)) (√(Module.finrank ℝ E) * (2 * π / ww γ' ρ₀)) ≤
            ENNReal.ofReal (C / (Module.finrank ℝ E : ℝ) ^ 2) := by
  obtain ⟨C, C0, D₀, R⟩ := spread h hc
  obtain ⟨w0, -⟩ := ww_pos h
  have πp := pi_pos
  refine ⟨C, C0, D₀, fun E _ _ _ _ _ hD hDD c hP θ _ hm => ⟨?_, R E hD hDD c hP⟩⟩
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨-, -, -, -, -, all⟩ := recurrence (E := E) (h.deriv D0 c) (h.lipD _) hD (h.monoD D0) (mul_nonneg D0.le h.pos.le)
    (h.pos' D0)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (all _).2.1
  have top : CR E γ γ' c (2 * π / ww γ' ρ₀) ≤ CR E γ γ' c θ := hm ⟨by gcongr; linarith, by gcongr; linarith⟩
  rw [CR] at top
  linarith

end RTS.LargeSpread
