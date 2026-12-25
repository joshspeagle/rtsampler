import RTS.Dynamics.Flow.FlowFrequency

/-!
# Recurrence of an observable with periodic orbits (paper: `res:recurrence`)

`φ` is a measurable flow that preserves a probability measure `ρ`, and `f(φ_t z)` is periodic in `t` with a measurable
period `T(z)` that is constant along orbits. `move` shows that `z ↦ φ_{τ(z)}(z)` preserves `ρ` for an invariant `τ`.
Parseval's identity on each orbit gives the exact formula for the deficit of the autocorrelation of `f` (`increment_sum`) and
its expansion in the dispersion of the period, with a remainder (`increment_bounds`).
-/

open MeasureTheory Measure Real Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace RTS.LargeOrbit

open RTS.FlowFrequency

/-! ### Fourier coefficients on `[0, 1]` -/

section fourier

/-- `c_n(u) = ∫₀¹ e^{-2πins} u(s) ds`. -/
noncomputable def cf (u : ℝ → ℝ) (n : ℤ) : ℂ := ∫ s in (0 : ℝ)..1, Complex.exp (-(2 * π * n * s : ℝ) * Complex.I) * (u s : ℂ)

theorem cf_eq (u : ℝ → ℝ) (n : ℤ) : cf u n = AddCircle.fourierCoeffOn (zero_lt_one' ℝ) (fun s => (u s : ℂ)) n := by
  rw [AddCircle.fourierCoeffOn_eq_integral, cf]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [fourier_coe_apply]
  congr 2
  push_cast
  field_simp
  ring

variable {u u' : ℝ → ℝ}

theorem parseval (cu : Continuous u) : HasSum (fun n : ℤ => ‖cf u n‖ ^ 2) (∫ s in (0 : ℝ)..1, u s ^ 2) := by
  have c : Continuous fun s => (u s : ℂ) := Complex.continuous_ofReal.comp cu
  have m : MemLp (fun s => (u s : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn c.continuousOn
    refine MemLp.of_bound c.aestronglyMeasurable C ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => hC s (Ioc_subset_Icc_self hs))
  have h := AddCircle.hasSum_sq_fourierCoeffOn (zero_lt_one' ℝ) m
  simp only [sub_zero, inv_one, one_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  simpa only [cf_eq] using h

theorem cf_neg (u : ℝ → ℝ) (n : ℤ) : ‖cf u (-n)‖ = ‖cf u n‖ := by
  have : cf u (-n) = (starRingEnd ℂ) (cf u n) := by
    simp only [cf, intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
    congr 2
    push_cast; ring
  rw [this, Complex.norm_conj]

theorem cont_exp (n : ℤ) : Continuous fun s : ℝ => Complex.exp (-(2 * π * n * s : ℝ) * Complex.I) := by fun_prop

theorem cf_sub {w : ℝ → ℝ} (cu : Continuous u) (cw : Continuous w) (n : ℤ) : cf (fun s => u s - w s) n = cf u n - cf w n := by
  have c1 : Continuous fun s => (u s : ℂ) := Complex.continuous_ofReal.comp cu
  have c2 : Continuous fun s => (w s : ℂ) := Complex.continuous_ofReal.comp cw
  have m1 : Continuous fun s : ℝ => Complex.exp (-(2 * π * n * s : ℝ) * Complex.I) * (u s : ℂ) := (cont_exp n).mul c1
  have m2 : Continuous fun s : ℝ => Complex.exp (-(2 * π * n * s : ℝ) * Complex.I) * (w s : ℂ) := (cont_exp n).mul c2
  have h := intervalIntegral.integral_sub (m1.intervalIntegrable (μ := volume) 0 1) (m2.intervalIntegrable 0 1)
  rw [cf, cf, cf, ← h]
  refine intervalIntegral.integral_congr fun s _ => ?_
  push_cast; ring

/-- A shift multiplies `c_n` by a phase. -/
theorem cf_shift (pu : Function.Periodic u 1) (a : ℝ) (n : ℤ) :
    cf (fun s => u (s + a)) n = Complex.exp ((2 * π * n * a : ℝ) * Complex.I) * cf u n := by
  let F : ℝ → ℂ := fun s => Complex.exp (-(2 * π * n * s : ℝ) * Complex.I) * (u s : ℂ)
  have pF : Function.Periodic F 1 := fun s => by
    simp only [F, pu s]
    congr 1
    have : -((2 * π * n * (s + 1) : ℝ) : ℂ) * Complex.I =
        -((2 * π * n * s : ℝ) : ℂ) * Complex.I + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have e : cf (fun s => u (s + a)) n = ∫ s in (0 : ℝ)..1, Complex.exp ((2 * π * n * a : ℝ) * Complex.I) * F (s + a) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [F]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right (fun s => F s) a]
  congr 1
  have := pF.intervalIntegral_add_eq a 0
  rw [zero_add] at this
  rw [zero_add, add_comm (1 : ℝ) a, this]
  rfl

/-- The derivative multiplies `c_n` by `2πin`. -/
theorem cf_deriv (du : ∀ s, HasDerivAt u (u' s) s) (cu' : Continuous u') (pu : Function.Periodic u 1) (n : ℤ) :
    ‖cf u' n‖ ^ 2 = (2 * π * n) ^ 2 * ‖cf u n‖ ^ 2 := by
  have h01 : u 1 = u 0 := by simpa using pu 0
  let e : ℝ → ℂ := fun s => Complex.exp (-(2 * π * n * s : ℝ) * Complex.I)
  let e' : ℝ → ℂ := fun s => Complex.exp (-(2 * π * n * s : ℝ) * Complex.I) * (-(2 * π * n) * Complex.I)
  have de : ∀ s, HasDerivAt e (e' s) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => -((2 * π * n * s : ℝ) : ℂ) * Complex.I) (-(2 * π * n) * Complex.I) s := by
      have := (((hasDerivAt_id' s).const_mul (2 * π * (n : ℝ))).ofReal_comp.neg).mul_const Complex.I
      refine this.congr_deriv ?_
      push_cast; ring
    exact h1.cexp
  have ce' : Continuous e' := (cont_exp n).mul continuous_const
  have cU' : Continuous fun s => (u' s : ℂ) := Complex.continuous_ofReal.comp cu'
  have ip := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (u := e) (v := fun s => (u s : ℂ)) (u' := e')
    (v' := fun s => (u' s : ℂ)) (fun s _ => de s) (fun s _ => (du s).ofReal_comp) (ce'.intervalIntegrable _ _)
    (cU'.intervalIntegrable _ _)
  have e1 : e 1 = 1 := by
    have : -((2 * π * n * (1 : ℝ) : ℝ) : ℂ) * Complex.I = ((-n : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
    simp only [e, this, Complex.exp_int_mul_two_pi_mul_I]
  have e0 : e 0 = 1 := by simp [e]
  rw [e1, e0, h01, sub_self, zero_sub] at ip
  have : cf u' n = ((2 * π * n) * Complex.I) * cf u n := by
    change (∫ s in (0 : ℝ)..1, e s * (u' s : ℂ)) = _
    rw [ip, cf, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [e']; ring
  rw [this, norm_mul, mul_pow, norm_mul, Complex.norm_I, mul_one]
  congr 1
  have : (2 * π * n : ℂ) = ((2 * π * n : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The variance `2 |c_n|²` in the `n`-th harmonic. -/
noncomputable def hv (u : ℝ → ℝ) (n : ℕ) : ℝ := 2 * ‖cf u n‖ ^ 2

theorem hv_nonneg (u : ℝ → ℝ) (n : ℕ) : 0 ≤ hv u n := by unfold hv; positivity

theorem even_sum {F : ℤ → ℝ} {A : ℝ} (h : HasSum F A) (h0 : F 0 = 0) (he : ∀ n, F (-n) = F n) :
    HasSum (fun n : ℕ => 2 * F ((n : ℤ) + 1)) A := by
  have h1 := h.nat_add_neg
  rw [h0, add_zero] at h1
  have h2 : HasSum (fun n : ℕ => 2 * F n) A := h1.congr_fun fun n => by rw [he]; ring
  have h3 := (hasSum_nat_add_iff' 1).mpr h2
  simpa [h0] using h3

/-- The mean square of an increment, in harmonics. -/
theorem shift_sum (cu : Continuous u) (pu : Function.Periodic u 1) (a : ℝ) :
    HasSum (fun n : ℕ => 2 * (hv u (n + 1) * (1 - cos (2 * π * (n + 1) * a)))) (∫ s in (0 : ℝ)..1, (u (s + a) - u s) ^ 2) := by
  have ca : Continuous fun s => u (s + a) := cu.comp (by fun_prop)
  have h := parseval (ca.sub cu)
  have key : ∀ n : ℤ, ‖cf (fun s => u (s + a) - u s) n‖ ^ 2 = 2 * (1 - cos (2 * π * n * a)) * ‖cf u n‖ ^ 2 := fun n => by
    rw [cf_sub ca cu, cf_shift pu]
    have : Complex.exp ((2 * π * n * a : ℝ) * Complex.I) * cf u n - cf u n =
        (Complex.exp (Complex.I * (2 * π * n * a : ℝ)) - 1) * cf u n := by rw [mul_comm Complex.I]; ring
    rw [this, norm_mul, mul_pow, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs]
    congr 1
    have := cos_sq' (2 * π * n * a / 2)
    have h2 := cos_two_mul (2 * π * n * a / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h2
    linear_combination 2 * h2 + 4 * this
  have h' := even_sum (F := fun n : ℤ => ‖cf (fun s => u (s + a) - u s) n‖ ^ 2) h (by rw [key]; simp) fun n => by
    simp only [cf_neg]
  refine h'.congr_fun fun n => ?_
  simp only [key, hv]; push_cast; ring

/-- The mean square of the derivative, in harmonics. -/
theorem deriv_sum (du : ∀ s, HasDerivAt u (u' s) s) (cu' : Continuous u') (pu : Function.Periodic u 1) :
    HasSum (fun n : ℕ => (2 * π * (n + 1)) ^ 2 * hv u (n + 1)) (∫ s in (0 : ℝ)..1, u' s ^ 2) := by
  have h' := even_sum (F := fun n : ℤ => ‖cf u' n‖ ^ 2) (parseval cu') (by rw [cf_deriv du cu' pu]; simp) fun n => by
    simp only [cf_neg]
  refine h'.congr_fun fun n => ?_
  simp only [cf_deriv du cu' pu, hv]; push_cast; ring

/-- The mean square of the second derivative, in harmonics. -/
theorem deriv2_sum {u'' : ℝ → ℝ} (du : ∀ s, HasDerivAt u (u' s) s) (du' : ∀ s, HasDerivAt u' (u'' s) s)
    (cu'' : Continuous u'') (pu : Function.Periodic u 1) :
    HasSum (fun n : ℕ => (2 * π * (n + 1)) ^ 4 * hv u (n + 1)) (∫ s in (0 : ℝ)..1, u'' s ^ 2) := by
  have cu' : Continuous u' := continuous_iff_continuousAt.mpr fun s => (du' s).continuousAt
  have pu' : Function.Periodic u' 1 := fun s => by
    have h1 : HasDerivAt (fun s => u (s + 1)) (u' (s + 1)) s := (du (s + 1)).comp_add_const s 1
    have h2 : (fun s => u (s + 1)) = u := funext pu
    rw [h2] at h1
    exact h1.unique (du s)
  have h' := deriv_sum du' cu'' pu'
  refine h'.congr_fun fun n => ?_
  have := cf_deriv du cu' pu ((n + 1 : ℕ) : ℤ)
  simp only [hv, this]; push_cast; ring

/-- The mean square of an increment by `1 + e` against the mean square of the derivative. -/
theorem shift_bounds {u'' : ℝ → ℝ} (du : ∀ s, HasDerivAt u (u' s) s) (du' : ∀ s, HasDerivAt u' (u'' s) s)
    (cu'' : Continuous u'') (pu : Function.Periodic u 1) (a : ℝ) :
    ∫ s in (0 : ℝ)..1, (u (s + a) - u s) ^ 2 ≤ (a - 1) ^ 2 * ∫ s in (0 : ℝ)..1, u' s ^ 2 ∧
      (a - 1) ^ 2 * (∫ s in (0 : ℝ)..1, u' s ^ 2) ≤
        (∫ s in (0 : ℝ)..1, (u (s + a) - u s) ^ 2) + (a - 1) ^ 4 / 12 * ∫ s in (0 : ℝ)..1, u'' s ^ 2 := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun s => (du s).continuousAt
  have cu' : Continuous u' := continuous_iff_continuousAt.mpr fun s => (du' s).continuousAt
  have h0 := shift_sum cu pu a
  have h1 := (deriv_sum du cu' pu).mul_left ((a - 1) ^ 2)
  have h2 := (deriv2_sum du du' cu'' pu).mul_left ((a - 1) ^ 4 / 12)
  have hc : ∀ n : ℕ, cos (2 * π * (n + 1) * a) = cos (2 * π * (n + 1) * (a - 1)) := fun n => by
    have : 2 * π * ((n : ℝ) + 1) * a = 2 * π * (n + 1) * (a - 1) + ((n + 1 : ℕ) : ℝ) * (2 * π) := by push_cast; ring
    rw [this, cos_add_nat_mul_two_pi]
  constructor
  · refine hasSum_le (fun n => ?_) h0 h1
    rw [hc]
    have := one_sub_sq_div_two_le_cos (x := 2 * π * ((n : ℝ) + 1) * (a - 1))
    have hv0 := hv_nonneg u (n + 1)
    nlinarith [mul_le_mul_of_nonneg_left this hv0]
  · refine hasSum_le (fun n => ?_) h1 (h0.add h2)
    rw [hc]
    have := Real.cos_le_one_sub_sq_div_two_add_pow_four (2 * π * ((n : ℝ) + 1) * (a - 1))
    have hv0 := hv_nonneg u (n + 1)
    nlinarith [mul_le_mul_of_nonneg_left this hv0]

end fourier

/-! ### The orbit average -/

section orbit

variable {Z : Type*} [MeasurableSpace Z] {φ : ℝ → Z → Z} {ρ : Measure Z}

/-- For a measurable `τ` that is constant along orbits, `z ↦ φ_{τ(z)}(z)` preserves `ρ`. -/
theorem move [SFinite ρ] (h : Flow φ ρ) {τ : Z → ℝ} (mτ : Measurable τ) (iτ : ∀ t z, τ (φ t z) = τ z) :
    MeasurePreserving (fun z => φ (τ z) z) ρ ρ := by
  have mm : Measurable fun z => φ (τ z) z := h.meas.comp (mτ.prodMk measurable_id)
  refine ⟨mm, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF mm]
  have e1 : ∀ t, ∫⁻ z, F (φ (τ z) z) ∂ρ = ∫⁻ z, F (φ (t + τ z) z) ∂ρ := fun t => by
    have := (h.mp t).lintegral_comp (hF.comp mm)
    simp only [Function.comp_apply, iτ, ← h.add] at this
    exact this.symm
  let G : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator 1
  have mG : Measurable G := measurable_one.indicator measurableSet_Ioc
  have iG : ∀ a : ℝ, ∫⁻ t, G (t - a) = 1 := fun a => by
    rw [lintegral_sub_right_eq_self G a, lintegral_indicator_one measurableSet_Ioc]; simp
  have m1 : Measurable fun p : ℝ × Z => G (p.1 - τ p.2) :=
    mG.comp (measurable_fst.sub (mτ.comp measurable_snd))
  have m2 : Measurable fun p : ℝ × Z => F (φ (p.1 + τ p.2) p.2) :=
    hF.comp (h.meas.comp ((measurable_fst.add (mτ.comp measurable_snd)).prodMk measurable_snd))
  have m3 : Measurable fun p : ℝ × Z => F (φ p.1 p.2) := hF.comp h.meas
  have mG1 : Measurable fun p : ℝ × Z => G p.1 := mG.comp measurable_fst
  calc ∫⁻ z, F (φ (τ z) z) ∂ρ = ∫⁻ t : ℝ, G t * ∫⁻ z, F (φ (t + τ z) z) ∂ρ := by
        simp only [← e1]
        rw [lintegral_mul_const _ mG]
        have := iG 0
        simp only [sub_zero] at this
        rw [this, one_mul]
    _ = ∫⁻ t : ℝ, ∫⁻ z, G t * F (φ (t + τ z) z) ∂ρ := by
        refine lintegral_congr fun t => ?_
        have mt : Measurable fun z => F (φ (t + τ z) z) := m2.comp measurable_prodMk_left
        rw [lintegral_const_mul _ mt]
    _ = ∫⁻ z, (∫⁻ t : ℝ, G t * F (φ (t + τ z) z)) ∂ρ := lintegral_lintegral_swap (mG1.mul m2).aemeasurable
    _ = ∫⁻ z, (∫⁻ t : ℝ, G (t - τ z) * F (φ t z)) ∂ρ := by
        refine lintegral_congr fun z => ?_
        have := lintegral_sub_right_eq_self (μ := volume) (fun t : ℝ => G t * F (φ (t + τ z) z)) (τ z)
        rw [← this]
        exact lintegral_congr fun t => by simp only [sub_add_cancel]
    _ = ∫⁻ t : ℝ, ∫⁻ z, G (t - τ z) * F (φ t z) ∂ρ := (lintegral_lintegral_swap (m1.mul m3).aemeasurable).symm
    _ = ∫⁻ t : ℝ, ∫⁻ z, G (t - τ z) * F z ∂ρ := by
        refine lintegral_congr fun t => ?_
        have mt : Measurable fun z => G (t - τ z) * F z := (mG.comp (measurable_const.sub mτ)).mul hF
        have := (h.mp t).lintegral_comp mt
        simp only [iτ] at this
        exact this
    _ = ∫⁻ z, (∫⁻ t : ℝ, G (t - τ z) * F z) ∂ρ := lintegral_lintegral_swap (m1.mul (hF.comp measurable_snd)).aemeasurable
    _ = ∫⁻ z, F z ∂ρ := by
        refine lintegral_congr fun z => ?_
        have mt : Measurable fun t => G (t - τ z) := mG.comp (measurable_id.sub_const _)
        rw [lintegral_mul_const _ mt, iG, one_mul]

/-- The mean of `F` is the mean of its averages over the periods of the orbits. -/
theorem orbit_mean [SFinite ρ] (h : Flow φ ρ) {T : Z → ℝ} (mT : Measurable T) (iT : ∀ t z, T (φ t z) = T z) {F : Z → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ z, F z ∂ρ = ∫⁻ z, (∫⁻ s in Ioc (0 : ℝ) 1, F (φ (s * T z) z)) ∂ρ := by
  have m : Measurable fun p : Z × ℝ => F (φ (p.2 * T p.1) p.1) :=
    hF.comp (h.meas.comp ((measurable_snd.mul (mT.comp measurable_fst)).prodMk measurable_fst))
  rw [lintegral_lintegral_swap m.aemeasurable]
  have e : ∀ s : ℝ, ∫⁻ z, F (φ (s * T z) z) ∂ρ = ∫⁻ z, F z ∂ρ := fun s =>
    (move h (mT.const_mul s) fun t z => by simp only [iT]).lintegral_comp hF
  simp [e]

/-- The motion of `f` along the orbit of `z`, in units of the period. -/
def orb (φ : ℝ → Z → Z) (f T : Z → ℝ) (z : Z) (s : ℝ) : ℝ := f (φ (s * T z) z)

/-- The variance in the `n`-th harmonic of the motion of `f` along the orbit of `z`. -/
noncomputable def vn (φ : ℝ → Z → Z) (f T : Z → ℝ) (n : ℕ) (z : Z) : ℝ := hv (orb φ f T z) n

theorem vn_nonneg (f T : Z → ℝ) (n : ℕ) (z : Z) : 0 ≤ vn φ f T n z := hv_nonneg _ _

/-- The hypotheses on the observable `f`: it is twice differentiable along orbits with derivatives `f'` and `f''`, and
periodic along almost every orbit with the measurable invariant period `T`. -/
structure Per (φ : ℝ → Z → Z) (ρ : Measure Z) (f f' f'' T : Z → ℝ) : Prop where
  mf : Measurable f
  mf' : Measurable f'
  mf'' : Measurable f''
  mT : Measurable T
  pos : ∀ z, 0 < T z
  inv : ∀ t z, T (φ t z) = T z
  d1 : ∀ z t, HasDerivAt (fun t => f (φ t z)) (f' (φ t z)) t
  d2 : ∀ z t, HasDerivAt (fun t => f' (φ t z)) (f'' (φ t z)) t
  c2 : ∀ z, Continuous fun t => f'' (φ t z)
  per : ∀ᵐ z ∂ρ, ∀ t, f (φ (t + T z) z) = f (φ t z)

section per

variable [IsProbabilityMeasure ρ] {f f' f'' T : Z → ℝ} (h : Flow φ ρ) (P : Per φ ρ f f' f'' T)
include h P

theorem measurable_orb {g : Z → ℝ} (mg : Measurable g) : Measurable fun p : Z × ℝ => orb φ g T p.1 p.2 :=
  mg.comp (h.meas.comp ((measurable_snd.mul (P.mT.comp measurable_fst)).prodMk measurable_fst))

theorem measurable_vn (n : ℕ) : Measurable (vn φ f T n) := by
  have m := measurable_orb h P P.mf
  have m2 : Measurable fun p : Z × ℝ => Complex.exp (-(2 * π * (n : ℤ) * p.2 : ℝ) * Complex.I) * (orb φ f T p.1 p.2 : ℂ) := by
    fun_prop
  have m3 : Measurable fun z => ∫ s in Ioc (0 : ℝ) 1, Complex.exp (-(2 * π * (n : ℤ) * s : ℝ) * Complex.I) *
      (orb φ f T z s : ℂ) :=
    (m2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  have e : vn φ f T n = fun z => 2 * ‖∫ s in Ioc (0 : ℝ) 1, Complex.exp (-(2 * π * (n : ℤ) * s : ℝ) * Complex.I) *
      (orb φ f T z s : ℂ)‖ ^ 2 := by
    funext z; rw [vn, hv, cf, intervalIntegral.integral_of_le zero_le_one]
  rw [e]; fun_prop

omit h [IsProbabilityMeasure ρ] in
theorem orb_deriv (z : Z) (s : ℝ) : HasDerivAt (orb φ f T z) (T z * orb φ f' T z s) s ∧
    HasDerivAt (fun s => T z * orb φ f' T z s) (T z ^ 2 * orb φ f'' T z s) s := by
  have a : HasDerivAt (fun s : ℝ => s * T z) (T z) s := by simpa using (hasDerivAt_id' s).mul_const (T z)
  constructor
  · have := (P.d1 z (s * T z)).comp s a
    exact this.congr_deriv (by rw [orb]; ring)
  · have := ((P.d2 z (s * T z)).comp s a).const_mul (T z)
    exact this.congr_deriv (by rw [orb]; ring)

omit h [IsProbabilityMeasure ρ] in
theorem orb_cont (z : Z) : Continuous (orb φ f T z) ∧ Continuous (fun s => T z * orb φ f' T z s) ∧
    Continuous fun s => T z ^ 2 * orb φ f'' T z s :=
  ⟨continuous_iff_continuousAt.mpr fun s => (orb_deriv P z s).1.continuousAt,
    continuous_iff_continuousAt.mpr fun s => (orb_deriv P z s).2.continuousAt,
    continuous_const.mul ((P.c2 z).comp (by fun_prop : Continuous fun s : ℝ => s * T z))⟩

omit h [IsProbabilityMeasure ρ] in
theorem orb_per : ∀ᵐ z ∂ρ, Function.Periodic (orb φ f T z) 1 := by
  filter_upwards [P.per] with z hz s
  rw [orb, orb, add_mul, one_mul, hz]

omit h P [IsProbabilityMeasure ρ] in
theorem lint_unit {g : ℝ → ℝ} (cg : Continuous g) (g0 : ∀ s, 0 ≤ g s) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (g s) = ENNReal.ofReal (∫ s in (0 : ℝ)..1, g s) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal
    ((cg.integrableOn_Icc).mono_set Ioc_subset_Icc_self) (Eventually.of_forall g0)]

/-- The mean square of the increment over the arc `S`, as a mean over orbits. -/
theorem increment (S : ℝ) : ∫⁻ z, ENNReal.ofReal ((f (φ S z) - f z) ^ 2) ∂ρ =
    ∫⁻ z, ENNReal.ofReal (∫ s in (0 : ℝ)..1, (orb φ f T z (s + S / T z) - orb φ f T z s) ^ 2) ∂ρ := by
  have mF : Measurable fun z => ENNReal.ofReal ((f (φ S z) - f z) ^ 2) := by
    have mS : Measurable fun z => f (φ S z) := P.mf.comp (h.mp S).measurable
    exact ((mS.sub P.mf).pow_const 2).ennreal_ofReal
  rw [orbit_mean h P.mT P.inv mF]
  refine lintegral_congr fun z => ?_
  have c := (orb_cont P z).1
  rw [← lint_unit (by fun_prop) fun s => sq_nonneg _]
  refine lintegral_congr fun s => ?_
  simp only [orb]
  rw [← h.add, add_mul, div_mul_cancel₀ _ (P.pos z).ne']

/-- The mean of `(S - T)² f'²`, as a mean over orbits. -/
theorem slope (S : ℝ) : ∫⁻ z, ENNReal.ofReal ((S - T z) ^ 2 * f' z ^ 2) ∂ρ =
    ∫⁻ z, ENNReal.ofReal ((S / T z - 1) ^ 2 * ∫ s in (0 : ℝ)..1, (T z * orb φ f' T z s) ^ 2) ∂ρ := by
  have mF : Measurable fun z => ENNReal.ofReal ((S - T z) ^ 2 * f' z ^ 2) := by
    have := P.mf'; have := P.mT; fun_prop
  rw [orbit_mean h P.mT P.inv mF]
  refine lintegral_congr fun z => ?_
  have c := (orb_cont P z).2.1
  rw [← intervalIntegral.integral_const_mul, ← lint_unit (by fun_prop) fun s => by positivity]
  refine lintegral_congr fun s => ?_
  have := (P.pos z).ne'
  simp only [orb, P.inv]
  congr 1; field_simp

/-- The mean of `(S - T)⁴ f''²/12`, as a mean over orbits. -/
theorem curve (S : ℝ) : ∫⁻ z, ENNReal.ofReal ((S - T z) ^ 4 / 12 * f'' z ^ 2) ∂ρ =
    ∫⁻ z, ENNReal.ofReal ((S / T z - 1) ^ 4 / 12 * ∫ s in (0 : ℝ)..1, (T z ^ 2 * orb φ f'' T z s) ^ 2) ∂ρ := by
  have mF : Measurable fun z => ENNReal.ofReal ((S - T z) ^ 4 / 12 * f'' z ^ 2) := by
    have := P.mf''; have := P.mT; fun_prop
  rw [orbit_mean h P.mT P.inv mF]
  refine lintegral_congr fun z => ?_
  have c := (orb_cont P z).2.2
  rw [← intervalIntegral.integral_const_mul, ← lint_unit (by fun_prop) fun s => by positivity]
  refine lintegral_congr fun s => ?_
  have := (P.pos z).ne'
  simp only [orb, P.inv]
  congr 1; field_simp

/-- The mean square increment against the dispersion of the period: `E (f_S - f)² ≤ E (S - T)² f'² ≤ E (f_S - f)² +
E (S - T)⁴ f''²/12`. -/
theorem increment_bounds (S : ℝ) :
    ∫⁻ z, ENNReal.ofReal ((f (φ S z) - f z) ^ 2) ∂ρ ≤ ∫⁻ z, ENNReal.ofReal ((S - T z) ^ 2 * f' z ^ 2) ∂ρ ∧
      ∫⁻ z, ENNReal.ofReal ((S - T z) ^ 2 * f' z ^ 2) ∂ρ ≤ ∫⁻ z, ENNReal.ofReal ((f (φ S z) - f z) ^ 2) ∂ρ +
        ∫⁻ z, ENNReal.ofReal ((S - T z) ^ 4 / 12 * f'' z ^ 2) ∂ρ := by
  have key := (orb_per P).mono fun z hz =>
    shift_bounds (fun s => (orb_deriv P z s).1) (fun s => (orb_deriv P z s).2) (orb_cont P z).2.2 hz (S / T z)
  rw [increment h P S, slope h P S, curve h P S]
  constructor
  · refine lintegral_mono_ae ?_
    filter_upwards [key] with z hz
    exact ENNReal.ofReal_le_ofReal hz.1
  · have m : Measurable fun z => ENNReal.ofReal (∫ s in (0 : ℝ)..1, (orb φ f T z (s + S / T z) - orb φ f T z s) ^ 2) := by
      have m0 := measurable_orb h P P.mf
      have mT := P.mT
      have m1 : Measurable fun p : Z × ℝ => orb φ f T p.1 (p.2 + S / T p.1) :=
        m0.comp (measurable_fst.prodMk (measurable_snd.add ((measurable_const.div mT).comp measurable_fst)))
      have m2 : Measurable fun p : Z × ℝ => (orb φ f T p.1 (p.2 + S / T p.1) - orb φ f T p.1 p.2) ^ 2 := (m1.sub m0).pow_const 2
      have := (m2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
      simp only [intervalIntegral.integral_of_le zero_le_one]
      exact this.ennreal_ofReal
    rw [← lintegral_add_left m]
    refine lintegral_mono_ae ?_
    filter_upwards [key] with z hz
    rw [← ENNReal.ofReal_add]
    · exact ENNReal.ofReal_le_ofReal hz.2
    · exact intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _
    · exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _)

/-- The dispersion of the period in harmonics: `E (S - T)² f'² = Σ_n (2πn)² E v_n (S/T - 1)²`. -/
theorem slope_sum (S : ℝ) : ∫⁻ z, ENNReal.ofReal ((S - T z) ^ 2 * f' z ^ 2) ∂ρ =
    ∑' n : ℕ, ∫⁻ z, ENNReal.ofReal ((2 * π * (n + 1)) ^ 2 * (vn φ f T (n + 1) z * (S / T z - 1) ^ 2)) ∂ρ := by
  rw [slope h P S, ← lintegral_tsum fun n => by
    have := measurable_vn h P (n + 1); have := P.mT; fun_prop]
  refine lintegral_congr_ae ?_
  filter_upwards [orb_per P] with z hz
  have hs := (deriv_sum (fun s => (orb_deriv P z s).1) (orb_cont P z).2.1 hz).mul_left ((S / T z - 1) ^ 2)
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by have := hv_nonneg (orb φ f T z) (n + 1); positivity) hs.summable]
  exact tsum_congr fun n => by rw [vn]; congr 1; ring

/-- `E (S - T)⁴ f''²/12 = Σ_n (2πn)⁴/12 E v_n (S/T - 1)⁴`. -/
theorem curve_sum (S : ℝ) : ∫⁻ z, ENNReal.ofReal ((S - T z) ^ 4 / 12 * f'' z ^ 2) ∂ρ =
    ∑' n : ℕ, ∫⁻ z, ENNReal.ofReal ((2 * π * (n + 1)) ^ 4 / 12 * (vn φ f T (n + 1) z * (S / T z - 1) ^ 4)) ∂ρ := by
  rw [curve h P S, ← lintegral_tsum fun n => by
    have := measurable_vn h P (n + 1); have := P.mT; fun_prop]
  refine lintegral_congr_ae ?_
  filter_upwards [orb_per P] with z hz
  have hs := (deriv2_sum (fun s => (orb_deriv P z s).1) (fun s => (orb_deriv P z s).2) (orb_cont P z).2.2 hz).mul_left
    ((S / T z - 1) ^ 4 / 12)
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by have := hv_nonneg (orb φ f T z) (n + 1); positivity) hs.summable]
  exact tsum_congr fun n => by rw [vn]; congr 1; ring

/-- The exact formula: `E (f_S - f)² = Σ_n 2 E v_n (1 - cos (2πn S/T))` for `f ∈ L²`. -/
theorem increment_sum (hf : MemLp f 2 ρ) (S : ℝ) :
    HasSum (fun n : ℕ => ∫ z, 2 * (vn φ f T (n + 1) z * (1 - cos (2 * π * (n + 1) * (S / T z)))) ∂ρ)
      (∫ z, (f (φ S z) - f z) ^ 2 ∂ρ) := by
  have mfS : Measurable fun z => f (φ S z) := P.mf.comp (h.mp S).measurable
  have i0 : Integrable (fun z => (f (φ S z) - f z) ^ 2) ρ := ((hf.comp_measurePreserving (h.mp S)).sub hf).integrable_sq
  let G : Z → ℝ := fun z => ∫ s in (0 : ℝ)..1, (orb φ f T z (s + S / T z) - orb φ f T z s) ^ 2
  have mG : Measurable G := by
    have m0 := measurable_orb h P P.mf
    have mT := P.mT
    have m1 : Measurable fun p : Z × ℝ => orb φ f T p.1 (p.2 + S / T p.1) :=
      m0.comp (measurable_fst.prodMk (measurable_snd.add ((measurable_const.div mT).comp measurable_fst)))
    have m2 : Measurable fun p : Z × ℝ => (orb φ f T p.1 (p.2 + S / T p.1) - orb φ f T p.1 p.2) ^ 2 := (m1.sub m0).pow_const 2
    have := (m2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
    simp only [G, intervalIntegral.integral_of_le zero_le_one]
    exact this
  have G0 : ∀ z, 0 ≤ G z := fun z => intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _
  have eq := increment h P S
  have iG : Integrable G ρ := by
    refine ⟨mG.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall G0), ← eq]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)).mp i0.2
  have e2 : ∫ z, (f (φ S z) - f z) ^ 2 ∂ρ = ∫ z, G z ∂ρ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _) i0.1,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall G0) mG.aestronglyMeasurable, eq]
  have key : ∀ᵐ z ∂ρ, HasSum (fun n : ℕ => 2 * (vn φ f T (n + 1) z * (1 - cos (2 * π * (n + 1) * (S / T z))))) (G z) := by
    filter_upwards [orb_per P] with z hz
    exact shift_sum (orb_cont P z).1 hz (S / T z)
  rw [e2]
  have n0 : ∀ (n : ℕ) z, 0 ≤ 2 * (vn φ f T (n + 1) z * (1 - cos (2 * π * (n + 1) * (S / T z)))) := fun n z =>
    mul_nonneg zero_le_two (mul_nonneg (vn_nonneg _ _ _ _) (sub_nonneg.mpr (cos_le_one _)))
  refine hasSum_integral_of_dominated_convergence
    (fun (n : ℕ) z => 2 * (vn φ f T (n + 1) z * (1 - cos (2 * π * (n + 1) * (S / T z))))) (fun n => ?_)
    (fun n => Eventually.of_forall fun z => (Real.norm_of_nonneg (n0 n z)).le) (key.mono fun z hz => hz.summable)
    (iG.congr (key.mono fun z hz => hz.tsum_eq.symm)) key
  have := measurable_vn h P (n + 1); have := P.mT
  exact Measurable.aestronglyMeasurable (by fun_prop)

end per

end orbit

end RTS.LargeOrbit
