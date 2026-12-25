import RTS.Langevin.FixedDimension.ModerateFieldMean
import RTS.Langevin.FixedDimension.SmallStepFamilyBias
import RTS.Concentration.UniformStep.RadialLyapunov
/-!
# The drift of the chain far from the origin (part of `res:finiteD`(i))

`ell` is the norm of the midpoint plus a multiple of the squared distance of the direction to the inward direction. Far out it
decreases by `h / 4` in the mean per step (`one_step`). Over a time `T` the norm decreases by one in the mean, which gives a
geometric drift of `e^{lam |x|}` with constants that do not depend on `h` (`over_time`).
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDDrift
open Sampler AvgKick FinDKick FinDBase FinDFar FinDNear BiasHarris

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Lyapunov function. -/
noncomputable def ell (C h : ℝ) (s : E × Dir E) : ℝ :=
  ‖md h s‖ + C * (1 + ⟪md h s, (s.2 : E)⟫ / ‖md h s‖) ^ 2

theorem cos_bound (Y : E) (u : Dir E) : |⟪Y, (u : E)⟫ / ‖Y‖| ≤ 1 := by
  rw [abs_div, abs_norm]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  have := abs_real_inner_le_norm Y (u : E)
  rwa [norm_dir, mul_one] at this

theorem ell_bounds {C h : ℝ} (C0 : 0 ≤ C) (h0 : 0 ≤ h) (s : E × Dir E) : ‖s.1‖ - h ≤ ell C h s ∧
    ell C h s ≤ ‖s.1‖ + h + 4 * C := by
  have h1 : |‖md h s‖ - ‖s.1‖| ≤ h / 2 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [md, add_sub_cancel_left, norm_smul, norm_dir, norm_eq_abs, abs_of_nonneg (by linarith), mul_one]
  obtain ⟨h2, h3⟩ := abs_le.mp h1
  obtain ⟨h4, h5⟩ := abs_le.mp (cos_bound (md h s) s.2)
  have h6 : (1 + ⟪md h s, (s.2 : E)⟫ / ‖md h s‖) ^ 2 ≤ 4 := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 C0
  have h8 : 0 ≤ C * (1 + ⟪md h s, (s.2 : E)⟫ / ‖md h s‖) ^ 2 := by positivity
  unfold ell
  constructor <;> linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_ell (C h : ℝ) : Measurable (ell C h : E × Dir E → ℝ) := by
  have h1 : Measurable fun s : E × Dir E => md h s := (continuous_md h).measurable
  have h2 : Measurable fun s : E × Dir E => (s.2 : E) := measurable_subtype_coe.comp measurable_snd
  unfold ell
  exact h1.norm.add (((measurable_const.add ((h1.inner h2).div h1.norm)).pow_const 2).const_mul C)

/-- **One step far from the origin.** -/
theorem one_step (hE : 2 ≤ Module.finrank ℝ E) {g κ : ℝ} (g0 : 0 < g) (κ0 : 0 < κ) : ∃ C ρ h₀, 1 ≤ C ∧ 4 ≤ ρ ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
    ∀ h, 0 < h → h ≤ h₀ → ∀ s : E × Dir E, ρ ≤ ‖md h s‖ →
      ∫⁻ ζ, ENNReal.ofReal (ell C h (stp h √(g * h) (κ * h) s ζ)) ∂stdGaussian E + ENNReal.ofReal (h / 4) ≤
          ENNReal.ofReal (ell C h s) := by
  obtain ⟨C, G, h₁, C1, G0, h10, H⟩ := kick_drift hE g0
  refine ⟨C, max 4 (max (G / κ) (4 * (1 + 10 * C))), min h₁ 1, C1, le_max_left _ _, by positivity, min_le_right _ _,
    fun h h0 hh s hs => ?_⟩
  have hh1 := hh.trans (min_le_left _ _)
  have h1 : h ≤ 1 := hh.trans (min_le_right _ _)
  set Y := md h s with hY
  have Y4 : 4 ≤ ‖Y‖ := (le_max_left _ _).trans hs
  have YG : G / κ ≤ ‖Y‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have YC : 4 * (1 + 10 * C) ≤ ‖Y‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have Y0 : 0 < ‖Y‖ := by linarith
  have ny : ‖‖Y‖⁻¹ • Y‖ = 1 := (polar (norm_pos_iff.mp Y0)).1
  obtain ⟨e, he⟩ : ∃ e : Dir E, (e : E) = ‖Y‖⁻¹ • Y := ⟨⟨_, by simpa using ny⟩, rfl⟩
  have eY : ‖Y‖ • (e : E) = Y := by rw [he, smul_smul, mul_inv_cancel₀ Y0.ne', one_smul]
  set L := κ * h * ‖Y‖ with hL
  have LG : h * G ≤ L := by
    rw [div_le_iff₀ κ0] at YG
    calc h * G ≤ h * (‖Y‖ * κ) := by gcongr
      _ = _ := by rw [hL]; ring
  have key := H h h0 hh1 L LG e s.2
  have hf : ∀ ζ : E, nd h √(g * h) (κ * h) s ζ = KK (fd L √(g * h) e ζ) s.2 := fun ζ => by
    have h2 : (κ * h) • Y = L • (e : E) := by rw [hL, mul_smul (κ * h), eY]
    rw [nd, fd, ← hY, h2]
  have C0 : 0 ≤ C := by linarith
  set dl := h / ‖Y‖ with hdl
  have dl0 : 0 < dl := by positivity
  have dl1 : dl ≤ 1 / 4 := by rw [hdl, div_le_iff₀ Y0]; linarith
  have dl2 : (1 + 10 * C) * dl ≤ h / 4 := by
    rw [hdl, ← mul_div_assoc, div_le_iff₀ Y0]; nlinarith
  -- a pointwise bound
  set U : E → ℝ := fun ζ => ‖Y‖ - h + h / 4 + (h * dn (e : E) (KK (fd L √(g * h) e ζ) s.2 : E) +
    C * dn (e : E) (KK (fd L √(g * h) e ζ) s.2 : E) ^ 2) with hU
  have pt : ∀ ζ, ell C h (stp h √(g * h) (κ * h) s ζ) ≤ U ζ := fun ζ => by
    set u' := nd h √(g * h) (κ * h) s ζ with hu'
    have e1 : md h (stp h √(g * h) (κ * h) s ζ) = Y + (h / 2) • (u' : E) + (h / 2) • (u' : E) := rfl
    have e2 : (stp h √(g * h) (κ * h) s ζ).2 = u' := rfl
    obtain ⟨g1, g2⟩ := DstarRadial.geom (e₁ := u') (e₂ := u') Y4 h0 h1
    rw [← he] at g1 g2
    have g3 := (abs_le.mp g2).2
    have c1 := cos_bound (Y + (h / 2) • (u' : E) + (h / 2) • (u' : E)) u'
    have c2 := (abs_le.mp c1).1
    simp only [hU]
    rw [← hf ζ, ← hu', ell, e1, e2]
    set c := ⟪Y + (h / 2) • (u' : E) + (h / 2) • (u' : E), (u' : E)⟫ / ‖Y + (h / 2) • (u' : E) + (h / 2) • (u' : E)‖ with hc
    have d0 := dn_nonneg (norm_dir e) (norm_dir u')
    have d2 := dn_le (norm_dir e) (norm_dir u')
    have hdn : dn (e : E) (u' : E) = 1 + ⟪(e : E), (u' : E)⟫ := rfl
    have g4 : 1 + c ≤ dn (e : E) (u' : E) + 2 * dl := by
      have : 2 * h / ‖Y‖ = 2 * dl := by rw [hdl]; ring
      rw [this] at g3; linarith
    have g5 : (1 + c) ^ 2 ≤ dn (e : E) (u' : E) ^ 2 + 10 * dl := by nlinarith
    have g6 := mul_le_mul_of_nonneg_left g5 C0
    have g7 : ‖Y + (h / 2) • (u' : E) + (h / 2) • (u' : E)‖ ≤ ‖Y‖ + h * (dn (e : E) (u' : E) - 1) + dl := by
      refine g1.trans (le_of_eq ?_)
      rw [hdn, hdl]; ring
    linarith
  have i1 := (int_dn L √(g * h) e s.2).const_mul h
  have i2 := (int_dn2 L √(g * h) e s.2).const_mul C
  have iU : Integrable U (stdGaussian E) := (integrable_const (‖Y‖ - h + h / 4)).add (i1.add i2)
  have U0 : ∀ ζ, 0 ≤ U ζ := fun ζ => by
    have d0 := dn_nonneg (norm_dir e) (norm_dir (KK (fd L √(g * h) e ζ) s.2))
    have : 0 ≤ ‖Y‖ - h := by linarith
    simp only [hU]; positivity
  have mU : ∫ ζ, U ζ ∂stdGaussian E ≤ ell C h s - h / 4 := by
    have : ∫ ζ, U ζ ∂stdGaussian E = ‖Y‖ - h + h / 4 + (h * ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) s.2 : E) ∂stdGaussian E +
        C * ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) s.2 : E) ^ 2 ∂stdGaussian E) := by
      simp only [hU]
      have i3 := i1.add i2
      simp only [Pi.add_def] at i3
      rw [integral_add (integrable_const _) i3, integral_add i1 i2, integral_const_mul, integral_const_mul]
      simp
    rw [this, ell, ← hY]
    have e3 : ⟪Y, (s.2 : E)⟫ / ‖Y‖ = ⟪(e : E), (s.2 : E)⟫ := by rw [he, inner_smul_left]; simp; ring
    rw [e3]
    have : dn (e : E) (s.2 : E) = 1 + ⟪(e : E), (s.2 : E)⟫ := rfl
    rw [← this]
    linarith
  calc _ ≤ ∫⁻ ζ, ENNReal.ofReal (U ζ) ∂stdGaussian E + ENNReal.ofReal (h / 4) :=
        add_le_add (lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (pt ζ)) le_rfl
    _ = ENNReal.ofReal (∫ ζ, U ζ ∂stdGaussian E + h / 4) := by
        rw [ENNReal.ofReal_add (integral_nonneg U0) (by positivity), ofReal_integral_eq_lintegral_ofReal iU (.of_forall U0)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- The position moves at most `h` per step. -/
theorem close_pow {h : ℝ} (h0 : 0 ≤ h) (τ b : ℝ) (r : ℕ) (s : E × Dir E) :
    ∀ᵐ y ∂(PK E h τ b ^ r) s, |‖y.1‖ - ‖s.1‖| ≤ r * h := by
  have ms : ∀ (a c : ℝ), MeasurableSet {y : E × Dir E | ¬|‖y.1‖ - a| ≤ c} := fun a c =>
    (measurableSet_le ((measurable_fst.norm.sub_const a).abs) measurable_const).compl
  induction r generalizing s with
  | zero =>
    have : (PK E h τ b ^ 0) s = dirac s := Kernel.id_apply s
    rw [this, ae_iff, dirac_apply' _ (ms _ _)]; simp
  | succ r ih =>
    rw [BiasHarris.pow_apply, ae_iff, Measure.bind_apply (ms _ _) (Kernel.aemeasurable _)]
    refine (lintegral_eq_zero_iff ((Kernel.measurable_coe _ (ms _ _)))).mpr ?_
    have mk : MeasurableSet {y : E × Dir E | (PK E h τ b ^ r) y {a | ¬|‖a.1‖ - ‖s.1‖| ≤ ((r + 1 : ℕ) : ℝ) * h} ≠ 0} :=
      ((Kernel.measurable_coe _ (ms _ _)) (measurableSet_singleton 0)).compl
    change ∀ᵐ y ∂PK E h τ b s, (PK E h τ b ^ r) y {a | ¬|‖a.1‖ - ‖s.1‖| ≤ ((r + 1 : ℕ) : ℝ) * h} = 0
    have hk : PK E h τ b s = (stdGaussian E).map fun ζ => stp h τ b s ζ := BiasKernel.ker_apply (measurable_stp h τ b) s
    have m1 : Measurable fun ζ : E => stp h τ b s ζ := (measurable_stp h τ b).comp measurable_prodMk_left
    rw [hk, ae_iff, Measure.map_apply m1 mk]
    refine measure_mono_null (fun ζ hζ => hζ ?_) measure_empty
    refine measure_mono_null (fun a ha => ?_) (ae_iff.mp (ih (stp h τ b s ζ)))
    refine fun hc => ha ?_
    have h1 := norm_stp h0 τ b s ζ
    have := abs_sub_le ‖a.1‖ ‖(stp h τ b s ζ).1‖ ‖s.1‖
    push_cast; linarith

/-- The mean of `ell` after `r` steps. -/
theorem ell_pow {C ρ h τ b : ℝ} (h0 : 0 < h) (H : ∀ s : E × Dir E, ρ ≤ ‖md h s‖ →
      ∫⁻ ζ, ENNReal.ofReal (ell C h (stp h τ b s ζ)) ∂stdGaussian E + ENNReal.ofReal (h / 4) ≤ ENNReal.ofReal (ell C h s))
    (r : ℕ) (s : E × Dir E) (hs : ρ + h + r * h ≤ ‖s.1‖) :
    ∫⁻ y, ENNReal.ofReal (ell C h y) ∂(PK E h τ b ^ r) s + ENNReal.ofReal (r * (h / 4)) ≤ ENNReal.ofReal (ell C h s) := by
  have mo : Measurable fun y : E × Dir E => ENNReal.ofReal (ell C h y) := ENNReal.measurable_ofReal.comp (measurable_ell C h)
  induction r generalizing s with
  | zero =>
    have : (PK E h τ b ^ 0) s = dirac s := Kernel.id_apply s
    rw [this, lintegral_dirac' _ mo]; simp
  | succ r ih =>
    rw [BiasHarris.pow_apply, Measure.lintegral_bind (Kernel.aemeasurable _) mo.aemeasurable]
    have mg : Measurable fun y : E × Dir E => ∫⁻ x, ENNReal.ofReal (ell C h x) ∂(PK E h τ b ^ r) y := mo.lintegral_kernel
    rw [lint_PK h τ b mg]
    have e1 : ((r + 1 : ℕ) : ℝ) * (h / 4) = r * (h / 4) + h / 4 := by push_cast; ring
    rw [e1, ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc]
    push_cast at hs
    have h2 : ρ ≤ ‖md h s‖ := by
      have : ‖s.1‖ ≤ ‖md h s‖ + h / 2 := by
        have := norm_sub_le (md h s) ((h / 2) • (s.2 : E))
        rw [md, add_sub_cancel_right, norm_smul, norm_dir, norm_eq_abs, abs_of_pos (by positivity), mul_one] at this
        exact this
      have : 0 ≤ (r : ℝ) * h := by positivity
      linarith
    refine le_trans (add_le_add ?_ le_rfl) (H s h2)
    have e2 : ENNReal.ofReal (r * (h / 4)) = ∫⁻ _, ENNReal.ofReal (r * (h / 4)) ∂stdGaussian E := by simp
    have m1 : Measurable fun ζ : E => ∫⁻ x, ENNReal.ofReal (ell C h x) ∂(PK E h τ b ^ r) (stp h τ b s ζ) :=
      mg.comp ((measurable_stp h τ b).comp measurable_prodMk_left)
    rw [e2, ← lintegral_add_left m1]
    refine lintegral_mono fun ζ => ih _ ?_
    have := (abs_le.mp (norm_stp h0.le τ b s ζ)).1
    linarith

/-- The weight. -/
noncomputable def W (lam : ℝ) (s : E × Dir E) : ℝ := exp (lam * ‖s.1‖)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_W (lam : ℝ) : Measurable (W lam : E × Dir E → ℝ) :=
  measurable_exp.comp (measurable_fst.norm.const_mul lam)

/-- **The drift over a time `T`**, with constants that do not depend on `h`. -/
theorem over_time (hE : 2 ≤ Module.finrank ℝ E) {g κ : ℝ} (g0 : 0 < g) (κ0 : 0 < κ) : ∃ T lam h₀ q K S : ℝ, 0 < T ∧ 0 < lam ∧
    0 < h₀ ∧
    h₀ ≤ 1 ∧ 0 ≤ q ∧ q < 1 ∧ 0 < K ∧ 1 ≤ S ∧ ∀ h, 0 < h → h ≤ h₀ → (∀ s : E × Dir E,
      ∫⁻ y, ENNReal.ofReal (W lam y) ∂(PK E h √(g * h) (κ * h) ^ ⌈T / h⌉₊) s ≤ ENNReal.ofReal (q * W lam s + K)) ∧
    ∀ r ≤ ⌈T / h⌉₊, ∀ s : E × Dir E,
      ∫⁻ y, ENNReal.ofReal (W lam y) ∂(PK E h √(g * h) (κ * h) ^ r) s ≤ ENNReal.ofReal (S * W lam s) := by
  obtain ⟨C, ρ, h₀, C1, ρ4, h00, h01, H⟩ := one_step hE g0 κ0
  set T := 4 * (4 * C + 3) with hT
  have T0 : 0 < T := by positivity
  set lam := 1 / (2 * (T + 1) ^ 2) with hlam
  have l0 : 0 < lam := by positivity
  have l1 : lam * (T + 1) ≤ 1 / 2 := by
    rw [hlam, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have l2 : lam ^ 2 * (T + 1) ^ 2 = lam / 2 := by rw [hlam]; field_simp
  have l3 : lam ≤ 1 := by nlinarith
  refine ⟨T, lam, h₀, 1 - lam / 2, exp (lam * (ρ + 2 * T + 4)), exp (lam * (T + 1)), T0, l0, h00, h01, by linarith, by linarith,
    exp_pos _, one_le_exp (by positivity), fun h h0 hh => ?_⟩
  have h1 : h ≤ 1 := hh.trans h01
  have grow : ∀ r ≤ ⌈T / h⌉₊, (r : ℝ) * h ≤ T + 1 := fun r hr => by
    have a1 : (r : ℝ) ≤ T / h + 1 := (Nat.cast_le.mpr hr).trans (Nat.ceil_lt_add_one (by positivity)).le
    calc (r : ℝ) * h ≤ (T / h + 1) * h := by gcongr
      _ = T + h := by field_simp
      _ ≤ _ := by linarith
  have up : ∀ r ≤ ⌈T / h⌉₊, ∀ s : E × Dir E, ∫⁻ y, ENNReal.ofReal (W lam y) ∂(PK E h √(g * h) (κ * h) ^ r) s ≤
      ENNReal.ofReal (exp (lam * (‖s.1‖ + (T + 1)))) := fun r hr s => by
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (exp (lam * (‖s.1‖ + (T + 1)))) ∂(PK E h √(g * h) (κ * h) ^ r) s := by
          refine lintegral_mono_ae ?_
          filter_upwards [close_pow h0.le √(g * h) (κ * h) r s] with y hy
          refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ l0.le))
          have := (abs_le.mp hy).2
          linarith [grow r hr]
      _ = _ := by simp
  refine ⟨fun s => ?_, fun r hr s => (up r hr s).trans (le_of_eq ?_)⟩
  swap
  · rw [W, ← exp_add]; congr 2; ring
  set N := ⌈T / h⌉₊ with hN
  have N1 : T ≤ N * h := by
    have := Nat.le_ceil (T / h)
    rwa [div_le_iff₀ h0] at this
  have N2 := grow N le_rfl
  set R := ‖s.1‖ with hR
  have R0 : 0 ≤ R := norm_nonneg _
  rcases le_total R (ρ + T + 2) with h' | h'
  · refine (up N le_rfl s).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : exp (lam * (R + (T + 1))) ≤ exp (lam * (ρ + 2 * T + 4)) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) l0.le)
    have h4 : 0 ≤ (1 - lam / 2) * W lam s := mul_nonneg (by linarith) (exp_pos _).le
    linarith
  have e := ell_pow (ρ := ρ) h0 (H h h0 hh) N s (by linarith)
  have C0 : 0 ≤ C := by linarith
  have mo : Measurable fun y : E × Dir E => ENNReal.ofReal (ell C h y) := ENNReal.measurable_ofReal.comp (measurable_ell C h)
  have b1 := (ell_bounds C0 h0.le s).2
  rw [← hR] at b1
  set X := exp (lam * R) with hX
  have X0 : 0 < X := exp_pos _
  -- a pointwise bound for the weight
  have pt : ∀ᵐ y ∂(PK E h √(g * h) (κ * h) ^ N) s, ENNReal.ofReal (W lam y) + ENNReal.ofReal (X * lam * R) ≤
      ENNReal.ofReal (X * lam) * ENNReal.ofReal (ell C h y) + ENNReal.ofReal (X * (1 + lam * h + lam / 2)) := by
    filter_upwards [close_pow h0.le √(g * h) (κ * h) N s] with y hy
    have hy' : |‖y.1‖ - R| ≤ T + 1 := hy.trans N2
    have b2 := (ell_bounds C0 h0.le y).1
    have W0 : 0 ≤ W lam y := (exp_pos _).le
    by_cases hl : 0 ≤ ell C h y
    · rw [← ENNReal.ofReal_add W0 (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set x := lam * (‖y.1‖ - R) with hx
      have x1 : |x| ≤ 1 / 2 := by
        rw [hx, abs_mul, abs_of_pos l0]
        exact (mul_le_mul_of_nonneg_left hy' l0.le).trans l1
      have x2 : x ^ 2 ≤ lam / 2 := by
        rw [← l2, hx, mul_pow, ← sq_abs (‖y.1‖ - R)]
        gcongr
      have x3 := (abs_le.mp (abs_exp_sub_one_sub_id_le (x1.trans (by norm_num)))).2
      have e1 : W lam y = X * exp x := by rw [W, hX, ← exp_add]; congr 1; rw [hx]; ring
      have e2 : exp x ≤ 1 + lam * (ell C h y + h - R) + lam / 2 := by
        have : x ≤ lam * (ell C h y + h - R) := by rw [hx]; gcongr; linarith
        linarith
      have := mul_le_mul_of_nonneg_left e2 X0.le
      rw [e1]; linarith
    · exact absurd (by unfold ell; positivity) hl
  have i := lintegral_mono_ae pt
  have m1 : Measurable fun y : E × Dir E => ENNReal.ofReal (W lam y) := ENNReal.measurable_ofReal.comp (measurable_W lam)
  rw [lintegral_add_left m1, lintegral_add_left (mo.const_mul _), lintegral_const_mul _ mo] at i
  simp only [lintegral_const, measure_univ, mul_one] at i
  have e' : ∫⁻ y, ENNReal.ofReal (ell C h y) ∂(PK E h √(g * h) (κ * h) ^ N) s ≤ ENNReal.ofReal (R + h + 4 * C - T / 4) := by
    have : ENNReal.ofReal (T / 4) ≤ ENNReal.ofReal (N * (h / 4)) := ENNReal.ofReal_le_ofReal (by linarith)
    have h3 := (add_le_add le_rfl this).trans (e.trans (ENNReal.ofReal_le_ofReal b1))
    rw [ENNReal.ofReal_sub _ (by positivity)]
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top h3
  have i2 := i.trans (add_le_add (mul_le_mul_right e' _) le_rfl)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg (by positivity) (by linarith)) (by positivity)] at i2
  have i3 := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top i2
  rw [← ENNReal.ofReal_sub _ (by positivity)] at i3
  refine i3.trans (ENNReal.ofReal_le_ofReal ?_)
  have e3 : W lam s = X := rfl
  rw [e3]
  have e4 : X * lam * (R + h + 4 * C - T / 4) + X * (1 + lam * h + lam / 2) - X * lam * R =
      X * (1 + lam * (2 * h + 4 * C + 1 / 2 - T / 4)) := by ring
  rw [e4]
  have e5 : 2 * h + 4 * C + 1 / 2 - T / 4 ≤ -(1 / 2) := by rw [hT]; linarith
  have e6 := mul_le_mul_of_nonneg_left e5 l0.le
  have e7 := mul_le_mul_of_nonneg_left e6 X0.le
  have := exp_pos (lam * (ρ + 2 * T + 4))
  linarith

end RTS.FinDDrift
