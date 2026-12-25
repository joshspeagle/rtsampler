import RTS.Directional.OtherKicks.ErrorBatch

/-!
# Kicks whose damping also acts on the noise (paper on the thermostat: `sec:relation`, online appendix: `sec:s-skewed`)

mCCAdL multiplies the velocity after the kick by `exp (-Ẑ/2)`, and NOGIN multiplies half of the kick by `f(Ẑ)` with
`f(z) = (1 - t - z/4) / (1 + t + z/4)` and `t = tanh (γ h / 2)`. Both matrices are `a_h I - Ẑ/2` up to terms of higher order
(`HalfDamping`), and they contain the errors `ε` of the batch whose mean is the noise of the kick. For skewed errors the product with the
noise has a mean of the order `h³`. The third moments of the errors are finite, and nothing else is assumed about their law.

* `exp_noise`: `E[exp (-Ẑ/2) h n] = -(h³ / (2 B²)) k + o(h³)`.
* `nogin_noise`: `E[f(Ẑ) (h/2) n] = -(h³ / (4 B²)) k + o(h³)`.
* `HalfDamping.average`: the mean of the damping matrix tends to `I`.
-/

open MeasureTheory Measure Finset Filter Topology Asymptotics
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.OtherKicks

/-! ### Two inequalities for the exponential function -/

theorem exp_neg_le {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have a := Real.quadratic_le_exp_of_nonneg hu
  have p : 0 < Real.exp u := Real.exp_pos u
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ p]
  have b : 0 ≤ 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
  nlinarith [mul_le_mul_of_nonneg_left a b, sq_nonneg (u ^ 2)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J : Type*} [Fintype J]

/-- **Matrices `F h ε` that are `a h - Ẑ/2` up to terms of higher order.** They are functions of the batch, and `Ẑ` is the single estimate from
the same batch. -/
structure HalfDamping (F : ℝ → (J → E) → E →L[ℝ] E) (a q : ℝ → ℝ) : Prop where
  cont : ∀ h, 0 < h → Continuous (F h)
  first : ∀ h, 0 < h → ∀ ε x, ‖F h ε x - a h • x‖ ≤ 1 / 2 * ‖Zhat h ε x‖
  second : ∀ h, 0 < h → ∀ ε x, ‖F h ε x - a h • x + (1 / 2 : ℝ) • Zhat h ε x‖ ≤ q h * ‖Zhat h ε x‖ + 1 / 4 * ‖Zhat h ε (Zhat h ε x)‖
  one : Tendsto a (𝓝[>] 0) (𝓝 1)
  zero : Tendsto q (𝓝[>] 0) (𝓝 0)

theorem Zhat_continuous (h : ℝ) : Continuous fun ε : J → E => Zhat h ε := by
  refine continuous_clm_apply.mpr fun x => ?_
  simp only [Zhat_apply, mean]
  fun_prop

theorem exp_cont : Continuous (NormedSpace.exp : (E →L[ℝ] E) → E →L[ℝ] E) := by
  letI : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  exact NormedSpace.exp_continuous

/-- **The matrix `exp (-Ẑ/2)` of mCCAdL.** -/
theorem exp_damping : HalfDamping (fun h (ε : J → E) => NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε)) (fun _ => 1) (fun _ => 0) where
  cont h _ := exp_cont.comp ((Zhat_continuous h).const_smul (-(1 / 2) : ℝ))
  first h _ ε x := by
    have Z := Zhat_psd h ε
    have F := isFn_exp (Zhat h ε) (-(1 / 2))
    have a := norm_le Z (F := NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) - 1) (G := (1 / 2 : ℝ) • Zhat h ε)
      (f := fun l => Real.exp (-(1 / 2) * l) - 1) (g := fun l => 1 / 2 * l)
      (fun l x l0 hx => by change NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) x - x = _; rw [F l x l0 hx]; module)
      (fun l x _ hx => by change (1 / 2 : ℝ) • Zhat h ε x = _; rw [hx, smul_smul]) (fun l l0 => by
        have u : -(1 / 2) * l = -(l / 2) := by ring
        have e := Real.add_one_le_exp (-(l / 2))
        have o : Real.exp (-(l / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        rw [u, abs_of_nonpos (by linarith), abs_of_nonneg (by positivity)]; linarith) x
    rw [one_smul]
    refine a.trans_eq ?_
    change ‖(1 / 2 : ℝ) • Zhat h ε x‖ = _
    rw [norm_smul]; norm_num
  second h _ ε x := by
    have Z := Zhat_psd h ε
    have F := isFn_exp (Zhat h ε) (-(1 / 2))
    have a := norm_le Z (F := NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) - 1 + (1 / 2 : ℝ) • Zhat h ε)
      (G := (1 / 4 : ℝ) • (Zhat h ε * Zhat h ε)) (f := fun l => Real.exp (-(1 / 2) * l) - 1 + 1 / 2 * l) (g := fun l => 1 / 4 * (l * l))
      (fun l x l0 hx => by
        change NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) x - x + (1 / 2 : ℝ) • Zhat h ε x = _; rw [F l x l0 hx, hx]; module)
      (fun l x _ hx => by change (1 / 4 : ℝ) • Zhat h ε (Zhat h ε x) = _; rw [hx, map_smul, hx]; module) (fun l l0 => by
        have u : -(1 / 2) * l = -(l / 2) := by ring
        have e := Real.add_one_le_exp (-(l / 2))
        have o := exp_neg_le (by linarith : 0 ≤ l / 2)
        rw [u, abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg l]) x
    rw [one_smul, zero_mul, zero_add]
    refine a.trans_eq ?_
    change ‖(1 / 4 : ℝ) • Zhat h ε (Zhat h ε x)‖ = _
    rw [norm_smul]; norm_num
  one := tendsto_const_nhds
  zero := tendsto_const_nhds

/-- The number `t = tanh (γ h / 2)` of NOGIN. -/
theorem tanh_range {γ h : ℝ} (hγ : 0 ≤ γ) (h0 : 0 < h) : 0 ≤ Real.tanh (γ * h / 2) ∧ Real.tanh (γ * h / 2) ≤ 1 :=
  ⟨by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le,
    (Real.tanh_lt_one _).le⟩

theorem tanh_limit (γ : ℝ) : Tendsto (fun h : ℝ => Real.tanh (γ * h / 2)) (𝓝[>] 0) (𝓝 0) := by
  have c : Continuous fun h : ℝ => Real.tanh (γ * h / 2) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (by fun_prop)).div (Real.continuous_cosh.comp (by fun_prop)) fun h => (Real.cosh_pos _).ne'
  have := c.tendsto 0
  simp only [mul_zero, zero_div, Real.tanh_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **The matrix `f(Ẑ)` of NOGIN.** -/
theorem nogin_damping {γ : ℝ} (hγ : 0 ≤ γ) : HalfDamping (fun h (ε : J → E) => balanced (Real.tanh (γ * h / 2)) (Zhat h ε))
    (fun h => (1 - Real.tanh (γ * h / 2)) / (1 + Real.tanh (γ * h / 2))) (fun h => 3 / 2 * Real.tanh (γ * h / 2)) where
  cont h h0 := continuous_balanced (Zhat_continuous h) (Zhat_psd h) (tanh_range hγ h0).1
  first h h0 ε x := by
    obtain ⟨t0, t1⟩ := tanh_range hγ h0
    generalize Real.tanh (γ * h / 2) = t at *
    have Z := Zhat_psd h ε
    have F := isFn_balanced Z t0
    have a := norm_le Z (F := balanced t (Zhat h ε) - ((1 - t) / (1 + t)) • 1) (G := (1 / 2 : ℝ) • Zhat h ε)
      (f := fun l => (1 - t - l / 4) / (1 + t + l / 4) - (1 - t) / (1 + t)) (g := fun l => 1 / 2 * l)
      (fun l x l0 hx => by change balanced t _ x - ((1 - t) / (1 + t)) • x = _; rw [F l x l0 hx]; module)
      (fun l x _ hx => by change (1 / 2 : ℝ) • Zhat h ε x = _; rw [hx, smul_smul]) (fun l l0 => by
        have p : 0 < 1 + t := by linarith
        have p' : 0 < 1 + t + l / 4 := by linarith
        have e : (1 - t - l / 4) / (1 + t + l / 4) - (1 - t) / (1 + t) = -(l / 2 / ((1 + t) * (1 + t + l / 4))) := by
          field_simp; ring
        rw [e, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg l0 t0, mul_nonneg l0 l0, mul_nonneg (mul_nonneg l0 t0) l0, mul_nonneg (mul_nonneg l0 t0) t0]) x
    refine a.trans_eq ?_
    change ‖(1 / 2 : ℝ) • Zhat h ε x‖ = _
    rw [norm_smul]; norm_num
  second h h0 ε x := by
    obtain ⟨t0, t1⟩ := tanh_range hγ h0
    generalize Real.tanh (γ * h / 2) = t at *
    have Z := Zhat_psd h ε
    have F := isFn_balanced Z t0
    have a := norm_le Z (F := balanced t (Zhat h ε) - ((1 - t) / (1 + t)) • 1 + (1 / 2 : ℝ) • Zhat h ε)
      (G := (3 / 2 * t) • Zhat h ε + (1 / 4 : ℝ) • (Zhat h ε * Zhat h ε))
      (f := fun l => (1 - t - l / 4) / (1 + t + l / 4) - (1 - t) / (1 + t) + 1 / 2 * l) (g := fun l => 3 / 2 * t * l + 1 / 4 * (l * l))
      (fun l x l0 hx => by
        change balanced t _ x - ((1 - t) / (1 + t)) • x + (1 / 2 : ℝ) • Zhat h ε x = _; rw [F l x l0 hx, hx]; module)
      (fun l x _ hx => by
        change (3 / 2 * t) • Zhat h ε x + (1 / 4 : ℝ) • Zhat h ε (Zhat h ε x) = _; rw [hx, map_smul, hx]; module) (fun l l0 => by
        have p : 0 < 1 + t := by linarith
        have p' : 0 < 1 + t + l / 4 := by linarith
        have e : (1 - t - l / 4) / (1 + t + l / 4) - (1 - t) / (1 + t) + 1 / 2 * l =
            l / 2 * (((1 + t) * (1 + t + l / 4) - 1) / ((1 + t) * (1 + t + l / 4))) := by field_simp; ring
        have n : 0 ≤ (1 + t) * (1 + t + l / 4) - 1 := by nlinarith [mul_nonneg t0 l0]
        have d : 1 ≤ (1 + t) * (1 + t + l / 4) := by linarith
        rw [e, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        calc l / 2 * (((1 + t) * (1 + t + l / 4) - 1) / ((1 + t) * (1 + t + l / 4))) ≤ l / 2 * ((1 + t) * (1 + t + l / 4) - 1) := by
              gcongr; exact div_le_self n d
          _ ≤ l / 2 * (3 * t + l / 2) := by
              gcongr
              nlinarith [mul_nonneg t0 (sub_nonneg.mpr t1), mul_nonneg l0 (sub_nonneg.mpr t1)]
          _ = _ := by ring) x
    refine a.trans ((norm_add_le _ _).trans_eq ?_)
    change ‖(3 / 2 * t) • Zhat h ε x‖ + ‖(1 / 4 : ℝ) • Zhat h ε (Zhat h ε x)‖ = _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]; norm_num
  one := by
    have := (tendsto_const_nhds (x := (1 : ℝ)).sub (tanh_limit γ)).div (tendsto_const_nhds (x := (1 : ℝ)).add (tanh_limit γ)) (by norm_num)
    rw [sub_zero, add_zero, div_one] at this
    exact this
  zero := by simpa using (tanh_limit γ).const_mul (3 / 2)

/-! ### The means for small steps -/

section means

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} {F : ℝ → (J → E) → E →L[ℝ] E} {a q : ℝ → ℝ}

theorem HalfDamping.integrable (H : HalfDamping F a q) (hν : ErrorLaw ν) (hB : 2 ≤ Fintype.card J) {h : ℝ} (h0 : 0 < h) :
    Integrable (fun ε => F h ε (mean ε) - a h • mean ε) (batch J ν) := by
  have c : Continuous fun ε => F h ε (mean ε) - a h • mean ε :=
    ((H.cont h h0).clm_apply mean_continuous).sub (mean_continuous.const_smul _)
  exact ((Zhat_mean hν hB h).1.norm.const_mul (1 / 2)).mono' c.aestronglyMeasurable (.of_forall fun ε => H.first h h0 ε _)

/-- **The mean of the damped noise.** -/
theorem HalfDamping.noise (H : HalfDamping F a q) (hν : ErrorLaw ν) (hB : 2 ≤ Fintype.card J) :
    Tendsto (fun h => (h ^ 2)⁻¹ • ∫ ε, F h ε (mean ε) ∂batch J ν) (𝓝[>] 0) (𝓝 (-((1 / (2 * Fintype.card J ^ 2) : ℝ) • skew ν))) := by
  have := hν.prob
  obtain ⟨iS, vS⟩ := Zhat_mean (J := J) hν hB 1
  obtain ⟨iM, vM⟩ := mean_integral (J := J) hν
  -- the limit for one batch
  have one : ∀ ε : J → E, Tendsto (fun h => (h ^ 2)⁻¹ • (F h ε (mean ε) - a h • mean ε)) (𝓝[>] 0)
      (𝓝 (-((1 / 2 : ℝ) • Zhat 1 ε (mean ε)))) := fun ε => by
    obtain ⟨S, hS⟩ : ∃ S, S = Zhat 1 ε := ⟨_, rfl⟩
    have b : Tendsto (fun h : ℝ => q h * ‖S (mean ε)‖ + 1 / 4 * (h ^ 2 * ‖S (S (mean ε))‖)) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous fun h : ℝ => 1 / 4 * (h ^ 2 * ‖S (S (mean ε))‖) := by fun_prop
      have l := c.tendsto 0
      simpa using (H.zero.mul_const ‖S (mean ε)‖).add (l.mono_left nhdsWithin_le_nhds)
    rw [← hS]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ b)
    filter_upwards [self_mem_nhdsWithin] with h h0
    have h0 : 0 < h := h0
    have s := H.second h h0 ε (mean ε)
    have Zx : ∀ x, Zhat h ε x = h ^ 2 • S x := fun x => by rw [Zhat_scale, hS]; rfl
    have e : (h ^ 2)⁻¹ • (F h ε (mean ε) - a h • mean ε) - -((1 / 2 : ℝ) • S (mean ε)) =
        (h ^ 2)⁻¹ • (F h ε (mean ε) - a h • mean ε + (1 / 2 : ℝ) • Zhat h ε (mean ε)) := by
      rw [Zx, smul_add, smul_smul, smul_smul, sub_neg_eq_add]; congr 2; field_simp
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    refine s.trans_eq ?_
    rw [Zx, Zx, map_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg h)]; ring
  -- dominated convergence
  have dom : Tendsto (fun h => ∫ ε, (h ^ 2)⁻¹ • (F h ε (mean ε) - a h • mean ε) ∂batch J ν) (𝓝[>] 0)
      (𝓝 (∫ ε : J → E, -((1 / 2 : ℝ) • Zhat 1 ε (mean ε)) ∂batch J ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ε => 1 / 2 * ‖Zhat 1 ε (mean ε)‖) ?_ ?_ (iS.norm.const_mul _)
      (.of_forall one)
    · filter_upwards [self_mem_nhdsWithin] with h h0
      exact ((H.integrable hν hB h0).smul _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h h0
      have h0 : 0 < h := h0
      refine .of_forall fun ε => ?_
      have f := H.first h h0 ε (mean ε)
      rw [Zhat_scale, smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)] at f
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      linarith
  rw [integral_neg, integral_smul, vS, smul_smul] at dom
  have c : (1 / 2 : ℝ) * (1 ^ 2 / Fintype.card J ^ 2) = 1 / (2 * Fintype.card J ^ 2) := by field_simp
  rw [c] at dom
  refine dom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h h0
  rw [integral_smul]
  congr 1
  have e : ∀ ε : J → E, F h ε (mean ε) = (F h ε (mean ε) - a h • mean ε) + a h • mean ε := fun ε => by module
  conv_rhs => rw [integral_congr_ae (.of_forall e)]
  have iM' : Integrable (fun ε : J → E => a h • mean ε) (batch J ν) := iM.smul _
  rw [integral_add (H.integrable hν hB h0) iM', integral_smul, vM, smul_zero, add_zero]

theorem Zhat_norm_integrable (hν : ErrorLaw ν) (h : ℝ) : Integrable (fun ε : J → E => ‖Zhat h ε‖) (batch J ν) := by
  have := hν.prob
  have sq : Integrable (fun e : E => ‖e‖ ^ 2) ν := by
    refine ((integrable_const (1 : ℝ)).add hν.third).mono' (by fun_prop) (.of_forall fun e => ?_)
    have := norm_nonneg e
    change ‖‖e‖ ^ 2‖ ≤ 1 + ‖e‖ ^ 3
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖e‖ - 1), mul_nonneg this (sq_nonneg (‖e‖ - 1))]
  have t : ∀ i : J, Integrable (fun ε : J → E => ‖ε i‖ ^ 2) (batch J ν) := fun i => batch_integrable (f := fun e : E => ‖e‖ ^ 2) sq i
  have T : Integrable (fun ε : J → E => ∑ i, ‖ε i‖ ^ 2) (batch J ν) := integrable_finsetSum _ fun i _ => t i
  have N0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  -- the length of one difference
  have d : ∀ (ε : J → E) j, ‖ε j - mean ε‖ ^ 2 ≤ 2 * (1 + Fintype.card J) * ∑ i, ‖ε i‖ ^ 2 := fun ε j => by
    have s1 : ‖ε j‖ ^ 2 ≤ ∑ i, ‖ε i‖ ^ 2 := single_le_sum (f := fun i => ‖ε i‖ ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)
    have p : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
    have p1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
    have s2 : ‖mean ε‖ ^ 2 ≤ Fintype.card J * ∑ i, ‖ε i‖ ^ 2 := by
      have a : ‖mean ε‖ ≤ ∑ i, ‖ε i‖ := by
        rw [mean, norm_smul, norm_inv, Real.norm_of_nonneg N0]
        calc _ ≤ 1 * ∑ i, ‖ε i‖ := by gcongr; exacts [inv_le_one_of_one_le₀ p1, norm_sum_le _ _]
          _ = _ := one_mul _
      have b := sq_sum_le_card_mul_sum_sq (s := (univ : Finset J)) (f := fun i => ‖ε i‖)
      rw [card_univ] at b
      exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans b
    have u := norm_sub_le (ε j) (mean ε)
    have v := pow_le_pow_left₀ (norm_nonneg _) u 2
    nlinarith [sq_nonneg (‖ε j‖ - ‖mean ε‖)]
  refine (T.const_mul (|h ^ 2 / (Fintype.card J * (Fintype.card J - 1))| * (Fintype.card J * (2 * (1 + Fintype.card J))))).mono'
    (Zhat_continuous h).norm.aestronglyMeasurable (.of_forall fun ε => ?_)
  rw [norm_norm, Zhat, norm_smul, Real.norm_eq_abs, mul_assoc]
  gcongr
  calc _ ≤ ∑ j, ‖(innerSL ℝ (ε j - mean ε)).smulRight (ε j - mean ε)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : J, 2 * (1 + Fintype.card J) * ∑ i, ‖ε i‖ ^ 2 := sum_le_sum fun j _ => by
        rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, ← pow_two]; exact d ε j
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

theorem HalfDamping.matrix_integrable (H : HalfDamping F a q) (hν : ErrorLaw ν) {h : ℝ} (h0 : 0 < h) : Integrable (F h) (batch J ν) := by
  have := hν.prob
  refine (((Zhat_norm_integrable hν h).const_mul (1 / 2)).add (integrable_const |a h|)).mono' (H.cont h h0).aestronglyMeasurable
    (.of_forall fun ε => ?_)
  change ‖F h ε‖ ≤ 1 / 2 * ‖Zhat h ε‖ + |a h|
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have f := H.first h h0 ε x
  have z := (Zhat h ε).le_opNorm x
  have t : F h ε x = (F h ε x - a h • x) + a h • x := by module
  calc ‖F h ε x‖ ≤ ‖F h ε x - a h • x‖ + ‖a h • x‖ := (congrArg norm t).le.trans (norm_add_le _ _)
    _ ≤ 1 / 2 * (‖Zhat h ε‖ * ‖x‖) + |a h| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]; linarith
    _ = (1 / 2 * ‖Zhat h ε‖ + |a h|) * ‖x‖ := by ring

/-- **The mean of the damping matrix tends to `I`.** -/
theorem HalfDamping.average (H : HalfDamping F a q) (hν : ErrorLaw ν) : Tendsto (fun h => ∫ ε, F h ε ∂batch J ν) (𝓝[>] 0) (𝓝 1) := by
  have := hν.prob
  have i := Zhat_norm_integrable (J := J) hν 1
  have b : Tendsto (fun h : ℝ => 1 / 2 * (h ^ 2 * ∫ ε : J → E, ‖Zhat 1 ε‖ ∂batch J ν) + |a h - 1|) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun h : ℝ => 1 / 2 * (h ^ 2 * ∫ ε : J → E, ‖Zhat 1 ε‖ ∂batch J ν) := by fun_prop
    have l := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have k := (H.one.sub_const 1).abs
    simpa using l.add k
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ b)
  filter_upwards [self_mem_nhdsWithin] with h h0
  have h0 : 0 < h := h0
  have iF := H.matrix_integrable hν h0
  have e : ∫ ε, F h ε ∂batch J ν - 1 = ∫ ε, (F h ε - 1) ∂batch J ν := by rw [integral_sub iF (integrable_const _)]; simp
  rw [e]
  have w : ∫ ε : J → E, (1 / 2 * (h ^ 2 * ‖Zhat 1 ε‖) + |a h - 1|) ∂batch J ν =
      1 / 2 * (h ^ 2 * ∫ ε : J → E, ‖Zhat 1 ε‖ ∂batch J ν) + |a h - 1| := by
    rw [integral_add ((i.const_mul _).const_mul _) (integrable_const _), integral_const_mul, integral_const_mul]; simp
  rw [← w]
  refine norm_integral_le_of_norm_le (((i.const_mul _).const_mul _).add (integrable_const _)) (.of_forall fun ε => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have f := H.first h h0 ε x
  have z := (Zhat 1 ε).le_opNorm x
  rw [Zhat_scale, smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)] at f
  have t : (F h ε - 1) x = (F h ε x - a h • x) + (a h - 1) • x := by change F h ε x - x = _; module
  rw [t]
  calc _ ≤ ‖F h ε x - a h • x‖ + ‖(a h - 1) • x‖ := norm_add_le _ _
    _ ≤ 1 / 2 * (h ^ 2 * (‖Zhat 1 ε‖ * ‖x‖)) + |a h - 1| * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have := mul_le_mul_of_nonneg_left z (sq_nonneg h)
        linarith
    _ = _ := by ring

/-! ### The statements of the paper -/

/-- A limit as a statement about the remainder. -/
theorem isLittleO_of_tendsto {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter ℝ} {f g : ℝ → V} {w : V} (k : ℕ)
    (hg : Tendsto g l (𝓝 w)) (e : ∀ᶠ h in l, f h = h ^ k • (g h - w)) : f =o[l] fun h : ℝ => h ^ k := by
  have z : (fun h => g h - w) =o[l] fun _ => (1 : ℝ) := (isLittleO_one_iff ℝ).mpr (by simpa using hg.sub_const w)
  have m := (isBigO_refl (fun h : ℝ => h ^ k) l).smul_isLittleO z
  simp only [smul_eq_mul, mul_one] at m
  exact m.congr' (e.mono fun _ h => h.symm) (.of_forall fun _ => rfl)

/-- **mCCAdL.** The factor `exp (-Ẑ/2)` also multiplies the noise `h n` of the kick, and the mean of the product is
`-(h³ / (2 B²)) k + o(h³)` with `k = E[ε |ε|²]`, for all errors with mean zero and finite third moments. -/
theorem exp_noise (hν : ErrorLaw ν) (hB : 2 ≤ Fintype.card J) :
    (fun h : ℝ => ∫ ε : J → E, NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) (h • mean ε) ∂batch J ν +
      (h ^ 3 / (2 * Fintype.card J ^ 2)) • skew ν) =o[𝓝[>] 0] fun h => h ^ 3 := by
  refine isLittleO_of_tendsto 3 (exp_damping.noise hν hB) ?_
  filter_upwards [self_mem_nhdsWithin] with h h0
  have h0 : 0 < h := h0
  simp only [map_smul]
  rw [integral_smul, sub_neg_eq_add, smul_add, smul_smul, smul_smul]
  congr 2 <;> field_simp

/-- **NOGIN.** The factor `f(Ẑ)` multiplies one half of the noise, and the mean of the product is `-(h³ / (4 B²)) k + o(h³)`. -/
theorem nogin_noise (hν : ErrorLaw ν) (hB : 2 ≤ Fintype.card J) {γ : ℝ} (hγ : 0 ≤ γ) :
    (fun h : ℝ => ∫ ε : J → E, balanced (Real.tanh (γ * h / 2)) (Zhat h ε) ((h / 2) • mean ε) ∂batch J ν +
      (h ^ 3 / (4 * Fintype.card J ^ 2)) • skew ν) =o[𝓝[>] 0] fun h => h ^ 3 := by
  have T := ((nogin_damping hγ).noise hν hB).const_smul (1 / 2 : ℝ)
  refine isLittleO_of_tendsto 3 T ?_
  filter_upwards [self_mem_nhdsWithin] with h h0
  have h0 : 0 < h := h0
  simp only [map_smul]
  rw [integral_smul, smul_neg, sub_neg_eq_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2 <;> field_simp <;> norm_num

end means

end RTS.OtherKicks
