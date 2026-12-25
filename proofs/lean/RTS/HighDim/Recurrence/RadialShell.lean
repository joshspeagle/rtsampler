import RTS.HighDim.Recurrence.RadialAgainstGaussian
import RTS.HighDim.EnergyVariance.RadialAutocorrelation
import RTS.HighDim.Recurrence.RadialMotionPeriodic

/-!
# The shell of a radial target in high dimension (paper: `res:recurrence`)

`L(x) = D γ(|x|²/D) + c` on a space of dimension `D`, with `γ` convex on `[0, ∞)` and `2 ρ₀ γ'(ρ₀) = 1`. The radius `|x|²/D` is
within `O(D^{-1/2})` of `ρ₀`. `amp` is the size of the deviation of `(|x|²/D, x·u/√D)` from the circular orbit `(ρ₀, 0)`.
`shell` bounds its moments of order `p ≤ 8` by `C D^{-p/2}` and the second moment of `|x|²/D` about any point from below by
`v/D`.
-/

open MeasureTheory Measure Real Set
open scoped ENNReal RealInnerProductSpace

namespace RTS.LargeShell

open Sampler GaussianStart LargeTilt LargePeriod LargeCorr

/-- The profile of the target. -/
structure Shell (γ γ' : ℝ → ℝ) (ρ₀ : ℝ) : Prop where
  d : ∀ r, HasDerivAt γ (γ' r) r
  lip : LocallyLipschitz γ'
  mono : MonotoneOn γ' (Ici 0)
  pos : 0 < ρ₀
  crit : 2 * ρ₀ * γ' ρ₀ = 1

/-- `L = gD(|x|²)` and the derivative of `gD`. -/
noncomputable def gD (γ : ℝ → ℝ) (D c r : ℝ) : ℝ := D * γ (r / D) + c
noncomputable def gD' (γ' : ℝ → ℝ) (D r : ℝ) : ℝ := γ' (r / D)

variable {γ γ' : ℝ → ℝ} {ρ₀ : ℝ}

theorem Shell.deriv (h : Shell γ γ' ρ₀) {D : ℝ} (hD : 0 < D) (c r : ℝ) : HasDerivAt (gD γ D c) (gD' γ' D r) r := by
  have h1 : HasDerivAt (fun r : ℝ => r / D) (1 / D) r := (hasDerivAt_id' r).div_const D
  have := (((h.d (r / D)).comp r h1).const_mul D).add_const c
  refine this.congr_deriv ?_
  rw [gD']; field_simp

theorem Shell.lipD (h : Shell γ γ' ρ₀) (D : ℝ) : LocallyLipschitz (gD' γ' D) := by
  have : LocallyLipschitz fun r : ℝ => r / D := (ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_id.div_const D))
  exact h.lip.comp this

theorem Shell.monoD (h : Shell γ γ' ρ₀) {D : ℝ} (hD : 0 < D) : MonotoneOn (gD' γ' D) (Ici 0) := fun a ha b hb hab =>
  h.mono (mem_Ici.mpr (div_nonneg ha hD.le)) (mem_Ici.mpr (div_nonneg hb hD.le)) (by gcongr)

theorem Shell.crit' (h : Shell γ γ' ρ₀) : γ' ρ₀ = 1 / (2 * ρ₀) := by
  have := h.pos; have := h.crit; field_simp; linarith

theorem Shell.pos' (h : Shell γ γ' ρ₀) {D : ℝ} (hD : 0 < D) : 0 < gD' γ' D (D * ρ₀) := by
  have := h.pos
  rw [gD', mul_div_cancel_left₀ _ hD.ne', h.crit']; positivity

/-- The constant of the tangent. -/
noncomputable def kap (γ : ℝ → ℝ) (ρ₀ D c : ℝ) : ℝ := D * (γ ρ₀ - 1 / 2) + c

theorem Shell.tangent (h : Shell γ γ' ρ₀) {D : ℝ} (hD : 0 < D) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    kap γ ρ₀ D c + r / (2 * √ρ₀ ^ 2) ≤ gD γ D c r := by
  have p := h.pos
  have t := tangent_le h.d h.mono p.le (div_nonneg hr hD.le)
  have t2 := mul_le_mul_of_nonneg_left t hD.le
  rw [h.crit'] at t2
  rw [sq_sqrt p.le, kap, gD]
  have e : D * (γ ρ₀ + 1 / (2 * ρ₀) * (r / D - ρ₀)) = D * (γ ρ₀ - 1 / 2) + r / (2 * ρ₀) := by field_simp; ring
  linarith

/-- The profile is below its tangent plus a square near `ρ₀`. -/
theorem Shell.quad (h : Shell γ γ' ρ₀) : ∃ K ≥ 0, ∃ r₀ > 0, ∀ ρ, |ρ - ρ₀| ≤ r₀ →
    γ ρ ≤ γ ρ₀ + γ' ρ₀ * (ρ - ρ₀) + K * (ρ - ρ₀) ^ 2 := by
  obtain ⟨K, s, hs, hK⟩ := h.lip ρ₀
  obtain ⟨e, e0, he⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨K, K.2, e / 2, by positivity, fun ρ hρ => ?_⟩
  have m0 : ρ₀ ∈ s := he (Metric.mem_ball_self e0)
  have key := (convex_uIcc ρ₀ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => γ t - γ' ρ₀ * t)
    (f' := fun t => γ' t - γ' ρ₀) (C := K * |ρ - ρ₀|) (fun t _ => by
      have := (h.d t).sub ((hasDerivAt_id' t).const_mul (γ' ρ₀))
      rw [mul_one] at this; exact this.hasDerivWithinAt) (fun t ht => by
      have t1 : |t - ρ₀| ≤ |ρ - ρ₀| := by
        rcases le_total ρ₀ ρ with l | l
        · rw [uIcc_of_le l] at ht
          rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]; linarith [ht.2]
        · rw [uIcc_of_ge l] at ht
          rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]; linarith [ht.1]
      have ts : t ∈ s := he (by rw [Metric.mem_ball, Real.dist_eq]; linarith)
      have := hK.dist_le_mul t ts ρ₀ m0
      rw [Real.dist_eq, Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      exact this.trans (mul_le_mul_of_nonneg_left t1 K.2)) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at key
  have := (abs_le.mp key).2
  linarith

/-! ### The Gaussian side -/

section gauss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The weight that dominates all deviations. -/
noncomputable def wt (z : Phase E) : ℝ := 1 + qq z ^ 2 + |mu z|

theorem one_le_wt (z : Phase E) : 1 ≤ wt z := by unfold wt; linarith [sq_nonneg (qq z), abs_nonneg (mu z)]

theorem measurable_wt : Measurable (wt : Phase E → ℝ) := by
  have h1 : Measurable (mu : Phase E → ℝ) := measurable_mu
  have h2 : Measurable (qq : Phase E → ℝ) := LargeCorr.measurable_qq
  unfold wt; fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem wt_pow (z : Phase E) : wt z ^ 8 ≤ 6561 * (1 + qq z ^ 16 + mu z ^ 8) := by
  have q0 : 0 ≤ qq z ^ 2 := sq_nonneg _
  have m0 := abs_nonneg (mu z)
  have e1 : (qq z ^ 2) ^ 8 = qq z ^ 16 := by ring
  have e2 : |mu z| ^ 8 = mu z ^ 8 := by rw [show 8 = 2 * 4 by norm_num, pow_mul, pow_mul, sq_abs]
  obtain ⟨M, hM, h1, h2, h3⟩ : ∃ M, M ^ 8 ≤ 1 + (qq z ^ 2) ^ 8 + |mu z| ^ 8 ∧ 1 ≤ M ∧ qq z ^ 2 ≤ M ∧ |mu z| ≤ M := by
    have p1 : 0 ≤ (qq z ^ 2) ^ 8 := by positivity
    have p2 : 0 ≤ |mu z| ^ 8 := by positivity
    refine ⟨max 1 (max (qq z ^ 2) |mu z|), ?_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
    rcases max_choice 1 (max (qq z ^ 2) |mu z|) with h | h <;> rw [h]
    · rw [one_pow]; linarith
    · rcases max_choice (qq z ^ 2) |mu z| with h | h <;> rw [h] <;> linarith
  have : wt z ≤ 3 * M := by unfold wt; linarith
  calc wt z ^ 8 ≤ (3 * M) ^ 8 := pow_le_pow_left₀ (by unfold wt; positivity) this 8
    _ = 6561 * M ^ 8 := by ring
    _ ≤ _ := by rw [← e1, ← e2]; linarith

/-- The uniform bound of `E wt⁸`. -/
def C8 : ℝ := 6561 * (1 + 2027025 + 500000)

theorem wt_moment (hD : 2 ≤ Module.finrank ℝ E) : ∫⁻ z, ENNReal.ofReal (wt z ^ 8) ∂rho (L0 : E → ℝ) ≤ ENNReal.ofReal C8 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have i1 : Integrable (fun z : Phase E => qq z ^ 16) (rho L0) := by simpa [zero_eq] using mono_int hD 0 0 16 0
  have i2 : Integrable (fun z : Phase E => mu z ^ 8) (rho L0) := by simpa [zero_eq] using mono_int hD 8 0 0 0
  have i3 : Integrable (fun z : Phase E => 1 + qq z ^ 16) (rho L0) := (integrable_const 1).add i1
  have i : Integrable (fun z : Phase E => 6561 * (1 + qq z ^ 16 + mu z ^ 8)) (rho L0) := (i3.add i2).const_mul _
  have b16 : mB E 16 = 2027025 := by
    have h := mB_succ hD
    have b0 := (moments_zero hD).2.1
    have b2 : mB E 2 = 1 := (moments_zero hD).2.2
    have b4 : mB E 4 = 3 := by rw [h 3]; norm_num [b2]
    have b6 : mB E 6 = 15 := by rw [h 5]; norm_num [b4]
    have b8 : mB E 8 = 105 := by rw [h 7]; norm_num [b6]
    have b10 : mB E 10 = 945 := by rw [h 9]; norm_num [b8]
    have b12 : mB E 12 = 10395 := by rw [h 11]; norm_num [b10]
    have b14 : mB E 14 = 135135 := by rw [h 13]; norm_num [b12]
    rw [h 15]; norm_num [b14]
  have a8 : mA E 8 ≤ 500000 := by
    obtain ⟨-, -, -, -, -, -, -, a⟩ := (LargeVarW.hier hD).mA_values
    have e0 := (eps_pos hD).le
    have e2 := eps_le hD
    have p2 : eps E ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ e0 e2 2
    have p4 : eps E ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ e0 e2 4
    have p6 : eps E ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ e0 e2 6
    rw [a]; linarith
  calc ∫⁻ z, ENNReal.ofReal (wt z ^ 8) ∂rho (L0 : E → ℝ)
      ≤ ∫⁻ z, ENNReal.ofReal (6561 * (1 + qq z ^ 16 + mu z ^ 8)) ∂rho (L0 : E → ℝ) :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (wt_pow z)
    _ = ENNReal.ofReal (∫ z, 6561 * (1 + qq z ^ 16 + mu z ^ 8) ∂rho (L0 : E → ℝ)) :=
        (ofReal_integral_eq_lintegral_ofReal i (.of_forall fun z => by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_add i3 i2, integral_add (integrable_const 1) i1, integral_const, probReal_univ,
            one_smul]
        change 6561 * (1 + mB E 16 + mA E 8) ≤ C8
        rw [b16, C8]; linarith

/-- `X = (|y|² - D)/√D`. -/
noncomputable def XX (z : Phase E) : ℝ := (‖z.1‖ ^ 2 - Module.finrank ℝ E) / √(Module.finrank ℝ E)

theorem measurable_XX : Measurable (XX : Phase E → ℝ) := by unfold XX; fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem XX_le (hD : 2 ≤ Module.finrank ℝ E) (z : Phase E) : |XX z| ≤ 2 * wt z := by
  have hD' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  obtain ⟨D, hDD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have nD : nu E = D - 1 := by unfold nu cod; rw [Nat.cast_sub (by omega), hDD]; simp
  rw [← hDD] at hD'
  have sD : 1 ≤ √D := one_le_sqrt.mpr (by linarith)
  have e : ‖z.1‖ ^ 2 - D = √(2 * nu E) * mu z + qq z ^ 2 - 1 := by
    have h1 := mm_eq hD z
    rw [sqrt_nu hD]
    have h2 : mm z = ‖z.1‖ ^ 2 - qq z ^ 2 := rfl
    linear_combination (norm := (rw [nD]; ring)) (h2.symm.trans h1)
  have s2 : √(2 * nu E) ≤ 2 * √D := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by linarith), nD]; linarith
  rw [XX, ← hDD, e, abs_div, abs_of_pos (by linarith : 0 < √D), div_le_iff₀ (by linarith)]
  have h3 : |√(2 * nu E) * mu z + qq z ^ 2 - 1| ≤ √(2 * nu E) * |mu z| + qq z ^ 2 + 1 := by
    refine (abs_sub _ _).trans ?_
    refine add_le_add ((abs_add_le _ _).trans ?_) (by simp)
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_nonneg (sq_nonneg (qq z))]
  refine h3.trans ?_
  have h4 := mul_le_mul_of_nonneg_right s2 (abs_nonneg (mu z))
  have h5 : 1 + qq z ^ 2 ≤ (1 + qq z ^ 2) * (2 * √D) := le_mul_of_one_le_right (by positivity) (by linarith)
  rw [wt]; linarith

/-- `E X = 0` and `E X² = 2`. -/
theorem XX_moments (hD : 2 ≤ Module.finrank ℝ E) : Integrable (XX : Phase E → ℝ) (rho L0) ∧ ∫ z, XX z ∂rho (L0 : E → ℝ) = 0 ∧
    Integrable (fun z : Phase E => XX z ^ 2) (rho L0) ∧ ∫ z, XX z ^ 2 ∂rho (L0 : E → ℝ) = 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨D, hDD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hDD]; exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨m2, m4⟩ := SphereMoments.norm_moments (E := E)
  rw [← hDD] at m2 m4
  have i2 : Integrable (fun z : Phase E => ‖z.1‖ ^ 2) (rho L0) := by rw [rho_L0]; exact (ChiMoments.integrable_norm 2).comp_fst _
  have i4 : Integrable (fun z : Phase E => ‖z.1‖ ^ 4) (rho L0) := by rw [rho_L0]; exact (ChiMoments.integrable_norm 4).comp_fst _
  have e2 : ∫ z : Phase E, ‖z.1‖ ^ 2 ∂rho (L0 : E → ℝ) = D := by
    rw [rho_L0, integral_fun_fst (fun x : E => ‖x‖ ^ 2), probReal_univ, one_smul, m2]
  have e4 : ∫ z : Phase E, ‖z.1‖ ^ 4 ∂rho (L0 : E → ℝ) = D * (D + 2) := by
    rw [rho_L0, integral_fun_fst (fun x : E => ‖x‖ ^ 4), probReal_univ, one_smul, m4]
  have s1 : ∀ z : Phase E, XX z = (‖z.1‖ ^ 2 - D) / √D := fun z => by rw [XX, hDD]
  have s2 : ∀ z : Phase E, XX z ^ 2 = 1 / D * ‖z.1‖ ^ 4 - 2 * ‖z.1‖ ^ 2 + D := fun z => by
    rw [s1, div_pow, sq_sqrt D0.le]; field_simp; ring
  have j1 : Integrable (fun z : Phase E => ‖z.1‖ ^ 2 - D) (rho L0) := i2.sub (integrable_const D)
  have j2 : Integrable (fun z : Phase E => 1 / D * ‖z.1‖ ^ 4 - 2 * ‖z.1‖ ^ 2) (rho L0) := (i4.const_mul _).sub (i2.const_mul 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (j1.div_const √D).congr (.of_forall fun z => (s1 z).symm)
  · simp only [s1]
    rw [integral_div, integral_sub i2 (integrable_const D), e2, integral_const, probReal_univ, one_smul, sub_self, zero_div]
  · exact (j2.add (integrable_const D)).congr (.of_forall fun z => (s2 z).symm)
  · simp only [s2]
    rw [integral_add j2 (integrable_const D), integral_sub (i4.const_mul _) (i2.const_mul 2), integral_const_mul,
        integral_const_mul,
      e2, e4, integral_const, probReal_univ, one_smul]
    field_simp; ring

/-- The square of the cut-off. -/
def kk : ℝ := 32 * C8 + 4

/-- On `{X² ≤ kk}` the second moment of `X` about any point is at least `1`, and this set has probability at least `1/2`. -/
theorem core (hD : 2 ≤ Module.finrank ℝ E) (b : ℝ) :
    1 ≤ ∫⁻ z in {z : Phase E | XX z ^ 2 ≤ kk}, ENNReal.ofReal ((XX z - b) ^ 2) ∂rho (L0 : E → ℝ) ∧
      ENNReal.ofReal (1 / 2) ≤ rho (L0 : E → ℝ) {z : Phase E | XX z ^ 2 ≤ kk} := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨i1, e1, i2, e2⟩ := XX_moments (E := E) hD
  have c8 : 0 < C8 := by unfold C8; norm_num
  have k4 : 4 ≤ kk := by unfold kk; linarith
  have k0 : 0 < kk := by linarith
  have mA : MeasurableSet {z : Phase E | XX z ^ 2 ≤ kk} := measurableSet_le (measurable_XX.pow_const 2) measurable_const
  -- the fourth moment
  have i4 : Integrable (fun z : Phase E => XX z ^ 4) (rho L0) ∧ ∫ z, XX z ^ 4 ∂rho (L0 : E → ℝ) ≤ 16 * C8 := by
    have p : ∀ z : Phase E, ENNReal.ofReal (XX z ^ 4) ≤ ENNReal.ofReal 16 * ENNReal.ofReal (wt z ^ 8) := fun z => by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have w1 := one_le_wt z
      calc XX z ^ 4 = |XX z| ^ 4 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
        _ ≤ (2 * wt z) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (XX_le hD z) 4
        _ = 16 * wt z ^ 4 := by ring
        _ ≤ 16 * wt z ^ 8 := by gcongr <;> norm_num [w1]
    have l : ∫⁻ z, ENNReal.ofReal (XX z ^ 4) ∂rho (L0 : E → ℝ) ≤ ENNReal.ofReal (16 * C8) := by
      refine (lintegral_mono p).trans ?_
      rw [lintegral_const_mul _ (measurable_wt.pow_const 8).ennreal_ofReal, ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul_right (wt_moment hD) _
    have i : Integrable (fun z : Phase E => XX z ^ 4) (rho L0) :=
      ⟨(measurable_XX.pow_const 4).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z => by positivity)]; exact l.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨i, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun z => by positivity)] at l
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp l
  constructor
  · have i5 : Integrable (fun z : Phase E => (XX z - b) ^ 2) (rho L0) := by
      have : Integrable (fun z : Phase E => XX z ^ 2 - 2 * b * XX z + b ^ 2) (rho L0) :=
        (i2.sub (i1.const_mul (2 * b))).add (integrable_const _)
      exact this.congr (.of_forall fun z => by ring)
    have i6 : Integrable (fun z : Phase E => (2 * XX z ^ 4 + 2 * b ^ 2 * XX z ^ 2) / kk) (rho L0) :=
      ((i4.1.const_mul 2).add (i2.const_mul (2 * b ^ 2))).div_const kk
    have e5 : ∫ z, (XX z - b) ^ 2 ∂rho (L0 : E → ℝ) = 2 + b ^ 2 := by
      have s : ∀ z : Phase E, (XX z - b) ^ 2 = (XX z ^ 2 - 2 * b * XX z) + b ^ 2 := fun z => by ring
      simp only [s]
      have j : Integrable (fun z : Phase E => XX z ^ 2 - 2 * b * XX z) (rho L0) := i2.sub (i1.const_mul (2 * b))
      rw [integral_add j (integrable_const _), integral_sub i2 (i1.const_mul (2 * b)), integral_const_mul, e1, e2,
          integral_const,
        probReal_univ, one_smul]; ring
    have e6 : ∫ z, (2 * XX z ^ 4 + 2 * b ^ 2 * XX z ^ 2) / kk ∂rho (L0 : E → ℝ) ≤ 1 + b ^ 2 := by
      rw [integral_div, integral_add (i4.1.const_mul 2) (i2.const_mul (2 * b ^ 2)), integral_const_mul, integral_const_mul, e2,
        div_le_iff₀ k0]
      have := i4.2
      have h2 : b ^ 2 * 4 ≤ b ^ 2 * kk := mul_le_mul_of_nonneg_left k4 (sq_nonneg b)
      have h3 : kk = 32 * C8 + 4 := rfl
      linarith
    have i7 := i5.sub i6
    have h1 : (1 : ℝ) ≤ ∫ z, ((XX z - b) ^ 2 - (2 * XX z ^ 4 + 2 * b ^ 2 * XX z ^ 2) / kk) ∂rho (L0 : E → ℝ) := by
      rw [integral_sub i5 i6, e5]; linarith
    have h2 : ∫ z, ((XX z - b) ^ 2 - (2 * XX z ^ 4 + 2 * b ^ 2 * XX z ^ 2) / kk) ∂rho (L0 : E → ℝ) ≤
        ∫ z in {z : Phase E | XX z ^ 2 ≤ kk}, (XX z - b) ^ 2 ∂rho (L0 : E → ℝ) := by
      rw [← integral_indicator mA]
      refine integral_mono i7 (i5.indicator mA) fun z => ?_
      by_cases hz : XX z ^ 2 ≤ kk
      · rw [indicator_of_mem (show z ∈ {z : Phase E | XX z ^ 2 ≤ kk} from hz)]
        have : 0 ≤ (2 * XX z ^ 4 + 2 * b ^ 2 * XX z ^ 2) / kk := by positivity
        linarith
      · rw [indicator_of_notMem (show z ∉ {z : Phase E | XX z ^ 2 ≤ kk} from hz), sub_nonpos, le_div_iff₀ k0]
        have s1 : (XX z - b) ^ 2 ≤ 2 * XX z ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (XX z + b)]
        have s2 := mul_le_mul s1 (not_le.mp hz).le k0.le (by positivity)
        linarith [show (2 * XX z ^ 2 + 2 * b ^ 2) * XX z ^ 2 = 2 * XX z ^ 4 + 2 * b ^ 2 * XX z ^ 2 by ring]
    rw [← ofReal_integral_eq_lintegral_ofReal i5.integrableOn (.of_forall fun z => sq_nonneg _), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (h1.trans h2)
  · have h := mul_meas_ge_le_integral_of_nonneg (μ := rho (L0 : E → ℝ)) (.of_forall fun z : Phase E => sq_nonneg (XX z)) i2 kk
    rw [e2] at h
    have c : (rho (L0 : E → ℝ)).real {z : Phase E | XX z ^ 2 ≤ kk}ᶜ ≤ 1 / 2 := by
      have s : (rho (L0 : E → ℝ)).real {z : Phase E | XX z ^ 2 ≤ kk}ᶜ ≤ (rho (L0 : E → ℝ)).real {z : Phase E | kk ≤ XX z ^ 2} :=
        measureReal_mono fun z hz => (not_le.mp (show ¬XX z ^ 2 ≤ kk from hz)).le
      nlinarith [measureReal_nonneg (μ := rho (L0 : E → ℝ)) (s := {z : Phase E | kk ≤ XX z ^ 2})]
    rw [probReal_compl_eq_one_sub mA] at c
    rw [← ENNReal.ofReal_toReal (measure_ne_top (rho (L0 : E → ℝ)) {z : Phase E | XX z ^ 2 ≤ kk})]
    exact ENNReal.ofReal_le_ofReal (by change 1 / 2 ≤ (rho (L0 : E → ℝ)).real _; linarith)

/-! ### The target against the Gaussian -/

variable (E) in
/-- The law of `(x, u)` for the target `e^{-Dγ(|x|²/D) - c}`. -/
noncomputable abbrev rD (γ : ℝ → ℝ) (c : ℝ) : Measure (Phase E) := rho fun x : E => gD γ (Module.finrank ℝ E) c (‖x‖ ^ 2)

/-- The size of the deviation from the circular orbit. -/
noncomputable def amp (ρ₀ : ℝ) (z : Phase E) : ℝ :=
  |‖z.1‖ ^ 2 / Module.finrank ℝ E - ρ₀| + |qq z| / √(Module.finrank ℝ E) + 1 / √(Module.finrank ℝ E - 1)

theorem measurable_amp (ρ₀ : ℝ) : Measurable (amp ρ₀ : Phase E → ℝ) := by
  have h2 : Measurable (qq : Phase E → ℝ) := LargeCorr.measurable_qq
  unfold amp; fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem amp_nonneg (ρ₀ : ℝ) (z : Phase E) : 0 ≤ amp ρ₀ z := by unfold amp; positivity

theorem amp_sc (hD : 2 ≤ Module.finrank ℝ E) (hρ : 0 < ρ₀) (z : Phase E) :
    amp ρ₀ (sc √ρ₀ z) ≤ (2 * ρ₀ + √ρ₀ + 2) * wt z / √(Module.finrank ℝ E) := by
  have hD' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have hX := XX_le hD z
  rw [XX] at hX
  obtain ⟨D, hDD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  rw [amp]
  rw [← hDD] at hD' hX ⊢
  have D0 : 0 < D := by linarith
  have sD : 0 < √D := sqrt_pos.mpr D0
  have w1 := one_le_wt z
  have e1 : ‖(sc √ρ₀ z).1‖ ^ 2 / D - ρ₀ = ρ₀ * ((‖z.1‖ ^ 2 - D) / √D) / √D := by
    have : √D * √D = D := mul_self_sqrt D0.le
    rw [sc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt hρ.le, mul_div_assoc', div_div, this]; field_simp
  have e2 : qq (sc √ρ₀ z) = √ρ₀ * qq z := by simp only [qq, sc, inner_smul_left]; rfl
  have b1 : |ρ₀ * ((‖z.1‖ ^ 2 - D) / √D) / √D| ≤ ρ₀ * (2 * wt z) / √D := by
    rw [abs_div, abs_mul, abs_of_pos hρ, abs_of_pos sD]; gcongr
  have b2 : |√ρ₀ * qq z| / √D ≤ √ρ₀ * wt z / √D := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    have : |qq z| ≤ wt z := by
      have := abs_nonneg (mu z)
      rw [wt]; nlinarith [sq_nonneg (|qq z| - 1), sq_abs (qq z), abs_nonneg (qq z)]
    gcongr
  have b3 : 1 / √(D - 1) ≤ 2 * wt z / √D := by
    have h1 : √D ≤ 2 * √(D - 1) := by
      refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, sq_sqrt (by linarith)]; linarith
    have h2 : 0 < √(D - 1) := sqrt_pos.mpr (by linarith)
    rw [div_le_div_iff₀ h2 sD, one_mul]
    refine h1.trans ?_
    have : 2 * √(D - 1) * 1 ≤ 2 * √(D - 1) * wt z := mul_le_mul_of_nonneg_left w1 (by positivity)
    linarith
  rw [e1, e2]
  refine (add_le_add (add_le_add b1 b2) b3).trans (le_of_eq ?_)
  ring

/-- **The shell.** There are constants such that in every dimension `D ≥ D₀` the moments of the deviation are at most
`C D^{-p/2}` for `p ≤ 8`, and the second moment of `|x|²/D` about any point is at least `v/D`. -/
theorem shell (h : Shell γ γ' ρ₀) : ∃ C > 0, ∃ v > 0, ∃ D₀ : ℕ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], 2 ≤ Module.finrank ℝ E → D₀ ≤ Module.finrank ℝ E →
      ∀ c, IsProbabilityMeasure (rD E γ c) →
        (∀ p ≤ 8, ∫⁻ z, ENNReal.ofReal (amp ρ₀ z ^ p) ∂rD E γ c ≤ ENNReal.ofReal (C / √(Module.finrank ℝ E) ^ p)) ∧
        ∀ a, ENNReal.ofReal (v / Module.finrank ℝ E) ≤
          ∫⁻ z, ENNReal.ofReal ((‖z.1‖ ^ 2 / Module.finrank ℝ E - a) ^ 2) ∂rD E γ c := by
  have p0 := h.pos
  obtain ⟨K, K0, r₀, r0, quad⟩ := h.quad
  have c8 : 0 < C8 := by unfold C8; norm_num
  have k0 : 0 < kk := by unfold kk; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = K * ρ₀ ^ 2 * kk := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * ρ₀ + √ρ₀ + 2 := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by rw [hB]; linarith [sqrt_nonneg ρ₀]
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge ((ρ₀ / r₀) ^ 2 * kk)
  refine ⟨2 * exp δ * B ^ 8 * C8, by positivity, exp (-δ) * ρ₀ ^ 2, by positivity, D₀, fun E _ _ _ _ _ hD hDD c hP => ?_⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hD' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have hDD' : (D₀ : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hDD
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have cg : Continuous (gD γ (Module.finrank ℝ E) c) := continuous_iff_continuousAt.mpr fun t => (h.deriv D0 c t).continuousAt
  have σ0 : 0 < √ρ₀ := sqrt_pos.mpr p0
  have mA : MeasurableSet {z : Phase E | XX z ^ 2 ≤ kk} := measurableSet_le (measurable_XX.pow_const 2) measurable_const
  have up := fun (F : Phase E → ℝ≥0∞) (hF : Measurable F) =>
    upper (E := E) (κ := kap γ ρ₀ (Module.finrank ℝ E) c) σ0 cg.measurable (fun r hr => h.tangent D0 c hr) hF
  -- the target is close to its tangent on the core
  have near : ∀ z ∈ {z : Phase E | XX z ^ 2 ≤ kk}, gD γ (Module.finrank ℝ E) c (√ρ₀ ^ 2 * ‖z.1‖ ^ 2) ≤
      kap γ ρ₀ (Module.finrank ℝ E) c + ‖z.1‖ ^ 2 / 2 + δ := fun z hz => by
    have hz' : XX z ^ 2 ≤ kk := hz
    rw [XX] at hz'
    obtain ⟨D, hD1⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
    rw [← hD1] at hz' D0 hDD' ⊢
    have hz2 : (‖z.1‖ ^ 2 - D) ^ 2 ≤ kk * D := by
      rw [div_pow, sq_sqrt D0.le, div_le_iff₀ D0] at hz'; exact hz'
    have e1 : √ρ₀ ^ 2 * ‖z.1‖ ^ 2 / D - ρ₀ = ρ₀ * (‖z.1‖ ^ 2 - D) / D := by rw [sq_sqrt p0.le]; field_simp
    have small : |√ρ₀ ^ 2 * ‖z.1‖ ^ 2 / D - ρ₀| ≤ r₀ := by
      refine abs_le_of_sq_le_sq ?_ r0.le
      have h3 : (ρ₀ / r₀) ^ 2 * kk ≤ D := hD₀.trans hDD'
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
      rw [e1, div_pow, mul_pow, div_le_iff₀ (by positivity)]
      calc ρ₀ ^ 2 * (‖z.1‖ ^ 2 - D) ^ 2 ≤ ρ₀ ^ 2 * (kk * D) := by gcongr
        _ = (ρ₀ ^ 2 * kk) * D := by ring
        _ ≤ (D * r₀ ^ 2) * D := by gcongr
        _ = r₀ ^ 2 * D ^ 2 := by ring
    have q := mul_le_mul_of_nonneg_left (quad _ small) D0.le
    rw [gD, kap]
    have e2 : D * (γ ρ₀ + γ' ρ₀ * (√ρ₀ ^ 2 * ‖z.1‖ ^ 2 / D - ρ₀) + K * (√ρ₀ ^ 2 * ‖z.1‖ ^ 2 / D - ρ₀) ^ 2) =
        D * (γ ρ₀ - 1 / 2) + ‖z.1‖ ^ 2 / 2 + K * ρ₀ ^ 2 * ((‖z.1‖ ^ 2 - D) ^ 2 / D) := by
      rw [e1, h.crit']; field_simp; ring
    have e3 : K * ρ₀ ^ 2 * ((‖z.1‖ ^ 2 - D) ^ 2 / D) ≤ δ := by
      rw [hδ]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ D0]; exact hz2
    linarith
  have lo := fun (F : Phase E → ℝ≥0∞) (hF : Measurable F) =>
    lower (E := E) (κ := kap γ ρ₀ (Module.finrank ℝ E) c) (δ := δ) σ0 cg.measurable mA near hF
  obtain ⟨M, hM⟩ : ∃ M, M = Mass E √ρ₀ (kap γ ρ₀ (Module.finrank ℝ E) c) := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; exact mass_pos σ0 _
  rw [← hM] at up lo
  -- the mass is between `1` and `2 e^δ`
  have M1 : 1 ≤ M := by
    have := up (fun _ => 1) measurable_const
    simp only [lintegral_const, measure_univ, mul_one] at this
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff M0.le] at this
  have M2 : M ≤ 2 * exp δ := by
    have l1 := lo (fun _ => 1) measurable_const
    simp only [lintegral_const, measure_univ, mul_one, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul] at l1
    have l2 := (mul_le_mul_right (core hD 0).2 (ENNReal.ofReal (M * exp (-δ)))).trans l1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at l2
    have e : exp (-δ) * exp δ = 1 := by rw [← exp_add]; simp
    calc M = 2 * (M * exp (-δ) * (1 / 2)) * exp δ := by linear_combination (-M) * e
      _ ≤ 2 * 1 * exp δ := by gcongr
      _ = _ := by ring
  refine ⟨fun p hp => ?_, fun a => ?_⟩
  · have sD : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
    refine (up _ ((measurable_amp ρ₀).pow_const p).ennreal_ofReal).trans ?_
    have pt : ∀ z : Phase E, ENNReal.ofReal (amp ρ₀ (sc √ρ₀ z) ^ p) ≤
        ENNReal.ofReal (B ^ 8 / √(Module.finrank ℝ E) ^ p) * ENNReal.ofReal (wt z ^ 8) := fun z => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have w1 := one_le_wt z
      have h1 : amp ρ₀ (sc √ρ₀ z) ^ p ≤ (B * wt z / √(Module.finrank ℝ E)) ^ p :=
        pow_le_pow_left₀ (amp_nonneg _ _) (by rw [hB]; exact amp_sc hD p0 z) p
      have h2 : (B * wt z) ^ p ≤ (B * wt z) ^ 8 := pow_le_pow_right₀ (by nlinarith) hp
      rw [div_pow] at h1
      refine h1.trans ?_
      rw [div_mul_eq_mul_div, ← mul_pow]; gcongr
    calc ENNReal.ofReal M * ∫⁻ z, ENNReal.ofReal (amp ρ₀ (sc √ρ₀ z) ^ p) ∂rho (L0 : E → ℝ)
        ≤ ENNReal.ofReal M * (ENNReal.ofReal (B ^ 8 / √(Module.finrank ℝ E) ^ p) * ENNReal.ofReal C8) := by
          refine mul_le_mul_right ((lintegral_mono pt).trans ?_) _
          rw [lintegral_const_mul _ (measurable_wt.pow_const 8).ennreal_ofReal]
          exact mul_le_mul_right (wt_moment hD) _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul M0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ B ^ 8 / √(Module.finrank ℝ E : ℝ) ^ p * C8 := by positivity
          calc _ ≤ 2 * exp δ * (B ^ 8 / √(Module.finrank ℝ E : ℝ) ^ p * C8) := by gcongr
            _ = _ := by ring
  · have mF : Measurable fun z : Phase E => ENNReal.ofReal ((‖z.1‖ ^ 2 / Module.finrank ℝ E - a) ^ 2) := by fun_prop
    refine le_trans ?_ (lo _ mF)
    have sD : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
    have e : ∀ z : Phase E, (‖(sc √ρ₀ z).1‖ ^ 2 / Module.finrank ℝ E - a) ^ 2 =
        ρ₀ ^ 2 / Module.finrank ℝ E * (XX z - (a - ρ₀) * √(Module.finrank ℝ E) / ρ₀) ^ 2 := fun z => by
      have s2 : √(Module.finrank ℝ E : ℝ) ^ 2 = Module.finrank ℝ E := sq_sqrt D0.le
      have e1 : ‖(sc √ρ₀ z).1‖ ^ 2 / Module.finrank ℝ E - a =
          ρ₀ / √(Module.finrank ℝ E) * (XX z - (a - ρ₀) * √(Module.finrank ℝ E) / ρ₀) := by
        rw [sc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt p0.le, XX]
        obtain ⟨r, hr⟩ : ∃ r, r = √(Module.finrank ℝ E : ℝ) := ⟨_, rfl⟩
        rw [← hr] at s2 sD ⊢
        rw [← s2]; field_simp; ring
      rw [e1, mul_pow, div_pow, s2]
    simp only [e]
    have e3 : ∀ z : Phase E, ENNReal.ofReal (ρ₀ ^ 2 / Module.finrank ℝ E * (XX z - (a - ρ₀) * √(Module.finrank ℝ E) / ρ₀) ^ 2) =
        ENNReal.ofReal (ρ₀ ^ 2 / Module.finrank ℝ E) * ENNReal.ofReal ((XX z - (a - ρ₀) * √(Module.finrank ℝ E) / ρ₀) ^ 2) :=
            fun z =>
      ENNReal.ofReal_mul (by positivity)
    simp only [e3]
    rw [lintegral_const_mul _ ((measurable_XX.sub_const _).pow_const 2).ennreal_ofReal, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (exp (-δ) * ρ₀ ^ 2 / Module.finrank ℝ E)
        ≤ ENNReal.ofReal (M * exp (-δ) * (ρ₀ ^ 2 / Module.finrank ℝ E)) * 1 := by
          rw [mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ exp (-δ) * (ρ₀ ^ 2 / (Module.finrank ℝ E : ℝ)) := by positivity
          calc _ = 1 * (exp (-δ) * (ρ₀ ^ 2 / (Module.finrank ℝ E : ℝ))) := by ring
            _ ≤ M * (exp (-δ) * (ρ₀ ^ 2 / (Module.finrank ℝ E : ℝ))) := mul_le_mul_of_nonneg_right M1 this
            _ = _ := by ring
      _ ≤ _ := mul_le_mul_right (core hD _).1 _

end gauss

end RTS.LargeShell
