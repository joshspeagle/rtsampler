import RTS.Models.PoissonModels.ModelDefs

/-!
# Moments along the path, for a family of kinetic chains (paper: `lem:poisson`)

First module for the derivatives of the semigroup of a family (`MdlDrv`). All constants depend on the family `Con` and on
the space only.

* `moment`: `E exp (θ V(z_m)) ≤ exp (θ V(z)) + K / κ` for every number `m` of steps.
* `pow_step`, `pow_martingale`: even moments of `∑ ⟪ζ_j, ξ_j⟫` when `ξ_j` depends on the noise before step `j` and has size
  `√h`. After unit time they are bounded by the moments of `ξ_j / √h`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.MdlDrvMoment

open ShiftedNoise KineticChain MdlDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {s : E → E} {γ : ℝ} {V : E × E → ℝ} {c : Con}

/-- **Moments along the path.** The exponential moment of the energy of a member stays bounded for all times. The bound depends on
the family only, the smallest number `n₀` of steps per unit time may depend on the member. -/
theorem moment (hc : c.Ok) (hM : Mem c γ s V) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ c.θ₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (z : E × E) (m : ℕ),
      ∫⁻ o, ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o))) ∂PN E ≤
        ENNReal.ofReal (exp (θ * V z) + c.K θ / c.κ θ) := by
  obtain ⟨n₀, hn₀⟩ := hM.drift θ h0 h1
  obtain ⟨κ0, κ1⟩ := hc.κ0 θ h0 h1
  have K0 := hc.K0 θ h0 h1
  obtain ⟨S', hS'⟩ := hM.force
  have cs := hS'.smooth.continuous
  have mV := hM.cont.measurable
  refine ⟨max n₀ 1, fun n hn z m => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have n0 : (0 : ℝ) < n := by linarith
  have q0 : 0 ≤ 1 - c.κ θ / n := by
    have : c.κ θ / n ≤ 1 := by rw [div_le_one n0]; linarith
    linarith
  have Kn : 0 ≤ c.K θ / n := by positivity
  have Kk : 0 ≤ c.K θ / c.κ θ := by positivity
  induction m with
  | zero =>
    simp only [pth, lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right Kk)
  | succ m ih =>
    have ms := (continuous_stp (γ := γ) (h := 1 / n) cs).measurable
    have l := lintegral_next (measurable_pth (γ := γ) (h := 1 / n) cs z m)
      (f := fun p => ENNReal.ofReal (exp (θ * V (stp s γ (1 / n) p.1 p.2))))
      ((mV.comp ms).const_mul θ).exp.ennreal_ofReal
    calc _ = _ := l
      _ ≤ ∫⁻ o, (ENNReal.ofReal (1 - c.κ θ / n) * ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o))) +
          ENNReal.ofReal (c.K θ / n)) ∂PN E := by
          refine lintegral_mono fun o => (hn₀ n ((le_max_left _ _).trans hn) _).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add (mul_nonneg q0 (exp_pos _).le) Kn]
      _ = ENNReal.ofReal (1 - c.κ θ / n) * ∫⁻ o, ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o))) ∂PN E +
          ENNReal.ofReal (c.K θ / n) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; simp
      _ ≤ ENNReal.ofReal (1 - c.κ θ / n) * ENNReal.ofReal (exp (θ * V z) + c.K θ / c.κ θ) +
          ENNReal.ofReal (c.K θ / n) := by gcongr
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add (mul_nonneg q0 (by positivity)) Kn]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : c.κ θ / n * (c.K θ / c.κ θ) = c.K θ / n := by field_simp
          have p : 0 ≤ c.κ θ / n * exp (θ * V z) := by positivity
          linear_combination p - e

/-- `moment` with one factor. -/
theorem moment_mul (hc : c.Ok) (hM : Mem c γ s V) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ c.θ₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (z : E × E) (m : ℕ),
      ∫⁻ o, ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o))) ∂PN E ≤
        ENNReal.ofReal ((1 + c.K θ / c.κ θ) * exp (θ * V z)) := by
  obtain ⟨n₀, hn₀⟩ := moment hc hM h0 h1
  refine ⟨n₀, fun n hn z m => (hn₀ n hn z m).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have Kk : 0 ≤ c.K θ / c.κ θ := div_nonneg (hc.K0 θ h0 h1) (hc.κ0 θ h0 h1).1.le
  have := mul_le_mul_of_nonneg_left (one_le_exp (mul_nonneg h0.le (hM.nonneg z))) Kk
  linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Taylor's formula of first order for powers. -/
theorem pow_taylor (a b : ℝ) (r : ℕ) : |(a + b) ^ (r + 2) - a ^ (r + 2) - (r + 2) * a ^ (r + 1) * b| ≤
    (r + 2) ^ 2 * b ^ 2 * (|a| + |b|) ^ r := by
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  induction r with
  | zero =>
    have e : (a + b) ^ (0 + 2) - a ^ (0 + 2) - (((0 : ℕ) : ℝ) + 2) * a ^ (0 + 1) * b = b ^ 2 := by push_cast; ring
    rw [e, abs_of_nonneg (sq_nonneg b)]
    push_cast; nlinarith [sq_nonneg b]
  | succ r ih =>
    have e : (a + b) ^ (r + 1 + 2) - a ^ (r + 1 + 2) - (((r + 1 : ℕ) : ℝ) + 2) * a ^ (r + 1 + 1) * b =
        (a + b) * ((a + b) ^ (r + 2) - a ^ (r + 2) - (r + 2) * a ^ (r + 1) * b) + (r + 2) * a ^ (r + 1) * b ^ 2 := by
      push_cast; ring
    have h2 : |a| ^ (r + 1) ≤ (|a| + |b|) ^ (r + 1) := pow_le_pow_left₀ a0 (by linarith) _
    have h3 : |(r + 2) * a ^ (r + 1) * b ^ 2| = (r + 2) * |a| ^ (r + 1) * b ^ 2 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r + 2), abs_of_nonneg (sq_nonneg b)]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, h3]
    calc _ ≤ (|a| + |b|) * ((r + 2) ^ 2 * b ^ 2 * (|a| + |b|) ^ r) + (r + 2) * (|a| + |b|) ^ (r + 1) * b ^ 2 := by
          gcongr
          exact abs_add_le a b
      _ = ((r + 2) ^ 2 + (r + 2)) * (b ^ 2 * (|a| + |b|) ^ (r + 1)) := by ring
      _ ≤ (((r + 1 : ℕ) : ℝ) + 2) ^ 2 * (b ^ 2 * (|a| + |b|) ^ (r + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          push_cast; nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      _ = _ := by ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- In the sum over both signs the linear terms cancel, and the rest is of order `h`. -/
theorem pow_pair (p : ℕ) {h a b t : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (t0 : 0 ≤ t) (hb : |b| ≤ √h * t) :
    (a + b) ^ (2 * p + 2) + (a - b) ^ (2 * p + 2) ≤ 2 * (a ^ (2 * p + 2) +
      (2 * p + 2) ^ 2 * 2 ^ (2 * p + 2) * h * (a ^ (2 * p + 2) + t ^ (2 * p + 2))) := by
  have k1 := (abs_le.mp (pow_taylor a b (2 * p))).2
  have k2 := (abs_le.mp (pow_taylor a (-b) (2 * p))).2
  rw [abs_neg, neg_sq, ← sub_eq_add_neg] at k2
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  have b1 : |b| ≤ t := hb.trans (mul_le_of_le_one_left t0 (Real.sqrt_le_one.mpr h1))
  have b2 : b ^ 2 ≤ h * t ^ 2 := by
    have := pow_le_pow_left₀ b0 hb 2
    rwa [sq_abs, mul_pow, sq_sqrt h0] at this
  have ev : Even (2 * p + 2) := ⟨p + 1, by ring⟩
  have r : b ^ 2 * (|a| + |b|) ^ (2 * p) ≤ 2 ^ (2 * p + 2) * h * (a ^ (2 * p + 2) + t ^ (2 * p + 2)) := by
    calc _ ≤ h * t ^ 2 * (|a| + t) ^ (2 * p) := by gcongr
      _ ≤ h * (|a| + t) ^ 2 * (|a| + t) ^ (2 * p) := by gcongr; linarith
      _ = h * (|a| + t) ^ (2 * p + 2) := by ring
      _ ≤ h * (2 ^ (2 * p + 2) * (|a| ^ (2 * p + 2) + t ^ (2 * p + 2))) := by
          refine mul_le_mul_of_nonneg_left ((add_pow_le a0 t0 _).trans ?_) h0
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [ev.pow_abs]; ring
  have r' := mul_le_mul_of_nonneg_left r (by positivity : (0 : ℝ) ≤ (2 * p + 2) ^ 2)
  push_cast at k1 k2
  linarith

variable (E) in
/-- One Gaussian increment of size `√h` changes an even moment by a factor `1 + O(h)`. -/
theorem pow_step (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (h a y : ℝ) (ξ : E), 0 ≤ h → h ≤ 1 → 0 ≤ y → ‖ξ‖ ≤ √h * y →
    ∫⁻ ζ, ENNReal.ofReal ((a + ⟪ζ, ξ⟫) ^ (2 * p + 2)) ∂stdGaussian E ≤
      ENNReal.ofReal ((1 + C * h) * a ^ (2 * p + 2) + C * h * y ^ (2 * p + 2)) := by
  have ev : Even (2 * p + 2) := ⟨p + 1, by ring⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * p + 2 := ⟨_, rfl⟩
  obtain ⟨B, B0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧
      ∫⁻ ζ : E, ENNReal.ofReal (‖ζ‖ ^ q) ∂stdGaussian E ≤ ENNReal.ofReal B := by
    obtain ⟨B, B0, hB⟩ := ChainSmooth.lintegral_exp_norm (E := E) 1
    refine ⟨q.factorial * B, by positivity, ?_⟩
    calc _ ≤ ∫⁻ ζ : E, ENNReal.ofReal q.factorial * ENNReal.ofReal (exp (1 * ‖ζ‖)) ∂stdGaussian E := by
          refine lintegral_mono fun ζ => ?_
          rw [← ENNReal.ofReal_mul (by positivity), one_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          have := Real.pow_div_factorial_le_exp ‖ζ‖ (norm_nonneg ζ) q
          rwa [div_le_iff₀' (by positivity)] at this
      _ = ENNReal.ofReal q.factorial * ∫⁻ ζ : E, ENNReal.ofReal (exp (1 * ‖ζ‖)) ∂stdGaussian E :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal q.factorial * ENNReal.ofReal B := by gcongr
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (2 * p + 2) ^ 2 * 2 ^ (2 * p + 2) := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  refine ⟨L * (1 + B), by positivity, ?_⟩
  intro h a y ξ h0 h1 y0 hξ
  have sym : ∫⁻ ζ, ENNReal.ofReal ((a - ⟪ζ, ξ⟫) ^ (2 * p + 2)) ∂stdGaussian E =
      ∫⁻ ζ, ENNReal.ofReal ((a + ⟪ζ, ξ⟫) ^ (2 * p + 2)) ∂stdGaussian E := by
    have mn : (stdGaussian E).map (fun ζ => -ζ) = stdGaussian E := stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E))
    conv_rhs => rw [← mn]
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    simp only [inner_neg_left, ← sub_eq_add_neg]
  have A0 : 0 ≤ a ^ (2 * p + 2) := ev.pow_nonneg a
  have Y0 : 0 ≤ y ^ (2 * p + 2) := by positivity
  have key : 2 * ∫⁻ ζ, ENNReal.ofReal ((a + ⟪ζ, ξ⟫) ^ (2 * p + 2)) ∂stdGaussian E ≤
      2 * ENNReal.ofReal ((1 + L * (1 + B) * h) * a ^ (2 * p + 2) + L * (1 + B) * h * y ^ (2 * p + 2)) := by
    calc _ = ∫⁻ ζ, (ENNReal.ofReal ((a + ⟪ζ, ξ⟫) ^ (2 * p + 2)) + ENNReal.ofReal ((a - ⟪ζ, ξ⟫) ^ (2 * p + 2)))
          ∂stdGaussian E := by rw [lintegral_add_left (by fun_prop), sym, two_mul]
      _ ≤ ∫⁻ ζ, (ENNReal.ofReal (2 * (1 + L * h) * a ^ (2 * p + 2)) +
          ENNReal.ofReal (2 * L * h * y ^ (2 * p + 2)) * ENNReal.ofReal (‖ζ‖ ^ q)) ∂stdGaussian E := by
          refine lintegral_mono fun ζ => ?_
          rw [← ENNReal.ofReal_add (ev.pow_nonneg _) (ev.pow_nonneg _), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ((pow_pair p h0 h1 (t := y * ‖ζ‖) (by positivity) ?_).trans (le_of_eq ?_))
          · calc _ ≤ ‖ζ‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖ζ‖ * (√h * y) := by gcongr
              _ = _ := by ring
          · rw [mul_pow, hL, hq]; ring
      _ = ENNReal.ofReal (2 * (1 + L * h) * a ^ (2 * p + 2)) +
          ENNReal.ofReal (2 * L * h * y ^ (2 * p + 2)) * ∫⁻ ζ : E, ENNReal.ofReal (‖ζ‖ ^ q) ∂stdGaussian E := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; simp
      _ ≤ ENNReal.ofReal (2 * (1 + L * h) * a ^ (2 * p + 2)) +
          ENNReal.ofReal (2 * L * h * y ^ (2 * p + 2)) * ENNReal.ofReal B := by gcongr
      _ ≤ _ := by
          have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
          rw [two, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have x1 : 0 ≤ L * B * h * a ^ (2 * p + 2) := by positivity
          have x2 : 0 ≤ L * h * y ^ (2 * p + 2) := by positivity
          linarith
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp key

variable (E) in
/-- **Even moments of a martingale sum.** The coefficient `ξ j` depends on the noise before step `j` and is at most `√h y j`. For at
most `1/h` steps the moment of the sum is bounded by the largest moment of the `y j`. -/
theorem pow_martingale (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (h Y : ℝ) (m : ℕ) (ξ : ℕ → (ℕ → E) → E) (y : ℕ → (ℕ → E) → ℝ),
    0 ≤ h → h ≤ 1 → m * h ≤ 1 → 0 ≤ Y → (∀ j, Measurable[past E j] (ξ j)) →
    (∀ j < m, ∀ o, 0 ≤ y j o ∧ ‖ξ j o‖ ≤ √h * y j o) →
    (∀ j < m, ∫⁻ o, ENNReal.ofReal (y j o ^ (2 * p + 2)) ∂PN E ≤ ENNReal.ofReal Y) →
    ∫⁻ o, ENNReal.ofReal ((∑ j ∈ range m, ⟪o j, ξ j o⟫) ^ (2 * p + 2)) ∂PN E ≤ ENNReal.ofReal (C * Y) := by
  have ev : Even (2 * p + 2) := ⟨p + 1, by ring⟩
  obtain ⟨C, C0, hC⟩ := pow_step E p
  refine ⟨exp C, (exp_pos _).le, ?_⟩
  intro h Y m ξ y h0 h1 hm Y0 mξ hb hy
  have Ch : 0 ≤ C * h := by positivity
  have main : ∀ l ≤ m, ∫⁻ o, ENNReal.ofReal ((∑ j ∈ range l, ⟪o j, ξ j o⟫) ^ (2 * p + 2)) ∂PN E ≤
      ENNReal.ofReal (((1 + C * h) ^ l - 1) * Y) := by
    intro l hl
    induction l with
    | zero => simp
    | succ l ih =>
      have ih := ih (by omega)
      have hl' : l < m := by omega
      have mS : Measurable[past E l] fun o : ℕ → E => ∑ j ∈ range l, ⟪o j, ξ j o⟫ := by
        refine Finset.measurable_fun_sum _ fun j hj => ?_
        have hj := Finset.mem_range.mp hj
        exact (measurable_noise hj).inner ((mξ j).mono (past_mono hj.le) le_rfl)
      have mS' := mS.mono (past_le l) le_rfl
      have key := lintegral_next (mS.prodMk (mξ l)) (f := fun x : (ℝ × E) × E =>
        ENNReal.ofReal ((x.1.1 + ⟪x.2, x.1.2⟫) ^ (2 * p + 2))) (by fun_prop)
      have pw : 0 ≤ (1 + C * h) ^ l - 1 := by linarith [one_le_pow₀ (by linarith : 1 ≤ 1 + C * h) (n := l)]
      calc _ = ∫⁻ o, ENNReal.ofReal ((∑ j ∈ range l, ⟪o j, ξ j o⟫ + ⟪o l, ξ l o⟫) ^ (2 * p + 2)) ∂PN E := by
            simp only [sum_range_succ]
        _ = _ := key
        _ ≤ ∫⁻ o, (ENNReal.ofReal (1 + C * h) * ENNReal.ofReal ((∑ j ∈ range l, ⟪o j, ξ j o⟫) ^ (2 * p + 2)) +
            ENNReal.ofReal (C * h) * ENNReal.ofReal (y l o ^ (2 * p + 2))) ∂PN E := by
            refine lintegral_mono fun o =>
              (hC h (∑ j ∈ range l, ⟪o j, ξ j o⟫) (y l o) (ξ l o) h0 h1 (hb l hl' o).1 (hb l hl' o).2).trans (le_of_eq ?_)
            have := (hb l hl' o).1
            have := ev.pow_nonneg (∑ j ∈ range l, ⟪o j, ξ j o⟫)
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul Ch,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ = ENNReal.ofReal (1 + C * h) * ∫⁻ o, ENNReal.ofReal ((∑ j ∈ range l, ⟪o j, ξ j o⟫) ^ (2 * p + 2)) ∂PN E +
            ENNReal.ofReal (C * h) * ∫⁻ o, ENNReal.ofReal (y l o ^ (2 * p + 2)) ∂PN E := by
            rw [lintegral_add_left ((mS'.pow_const _).ennreal_ofReal.const_mul _),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (1 + C * h) * ENNReal.ofReal (((1 + C * h) ^ l - 1) * Y) +
            ENNReal.ofReal (C * h) * ENNReal.ofReal Y := by
            gcongr
            exact hy l hl'
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul Ch,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
  refine (main m le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
  have : (1 + C * h) ^ m ≤ exp C := by
    calc _ ≤ exp (C * h) ^ m := by gcongr; linarith [add_one_le_exp (C * h)]
      _ = exp (m * (C * h)) := (exp_natCast_mul _ _).symm
      _ ≤ exp C := exp_le_exp.mpr (by nlinarith)
  nlinarith

end RTS.MdlDrvMoment
