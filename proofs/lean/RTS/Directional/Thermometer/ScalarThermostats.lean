import RTS.Directional.Thermometer.QuadraticTests

/-!
# Directional temperatures of the Nosé-Hoover thermostat (paper: Section 6.1, the sentence on SGHMC and SGNHT)

SGNHT uses one scalar friction `ξ`, which the kinetic energy drives. On the target `N(0, I)`, with the position `x`, the momentum `p` and the thermostat mass
`Q`, its equations are `dx = p dt`, `dp = (-x - ξ p) dt + ∑ √(2 B_i) b_i dW_i` and `dξ = (|p|²/D - 1)/Q dt`. The noise along the basis vector `b_i` is
`B_i = γ_r + γ_n C_i`, where `γ_n C_i` comes from the score noise of the variance `σ² C_i`, the shares `C_i` have the mean one and `γ_r` is added noise. The
paper's temperatures are `T_i = (γ_r + γ_n C_i)/(γ_r + γ_n)`.

* `temperatures`: under every stationary law with third moments the mean friction is exactly `γ_r + γ_n`, and
  `E p_i² = T_i - Cov(ξ, p_i²)/(γ_r + γ_n)` and `E x_i² = E p_i² - Cov(ξ, x_i p_i)`.
* `distance`: so `E p_i²` and `E x_i²` differ from `T_i` by at most the standard deviation of `ξ` times a bound that depends on fourth moments.

The conditions of `temperatures` can hold. For equal shares a stationary law with third moments is known explicitly (`EqualShares.stationary`,
`EqualShares.moments`).

The friction of SGNHT fluctuates at a finite `D`. Its temperatures are therefore those of the constant friction (`TextDirScalar.directional`) up to the
covariances with `ξ`, and `distance` bounds these by the standard deviation of `ξ`. The size of this standard deviation is not proved here.
-/

open MeasureTheory Measure ProbabilityTheory Filter Topology Real
open scoped RealInnerProductSpace ContDiff

namespace RTS.ScalarThermostats

open QuadraticTests

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The drift of SGNHT on `N(0, I)` at the state `(x, p, ξ)`: `x' = p`, `p' = -x - ξ p` and `ξ' = (|p|²/D - 1)/Q`. -/
noncomputable def drift (Q : ℝ) (z : E × E × ℝ) : E × E × ℝ :=
  (z.2.1, -z.1 - z.2.2 • z.2.1, (‖z.2.1‖ ^ 2 / Module.finrank ℝ E - 1) / Q)

/-- The direction of the momentum along `e`. -/
def push (e : E) : E × E × ℝ := (0, e, 0)

theorem drift_bound (Q : ℝ) (z : E × E × ℝ) : ‖drift Q z‖ ≤ (1 + |Q|⁻¹) * (1 + ‖z‖) ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r, r = ‖z‖ := ⟨_, rfl⟩
  have r0 : 0 ≤ r := hr ▸ norm_nonneg z
  have h1 : ‖z.1‖ ≤ r := hr ▸ norm_fst_le z
  have h2 : ‖z.2.1‖ ≤ r := hr ▸ (norm_fst_le z.2).trans (norm_snd_le z)
  have h3 : ‖z.2.2‖ ≤ r := hr ▸ (norm_snd_le z.2).trans (norm_snd_le z)
  have q0 : 0 ≤ |Q|⁻¹ := by positivity
  have base : (1 + r) ^ 2 ≤ (1 + |Q|⁻¹) * (1 + r) ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith)
  rw [← hr]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (h2.trans (by nlinarith)).trans base
  · refine le_trans ?_ base
    calc ‖-z.1 - z.2.2 • z.2.1‖ ≤ ‖z.1‖ + ‖z.2.2‖ * ‖z.2.1‖ := by
          refine (norm_sub_le _ _).trans (le_of_eq ?_); rw [norm_neg, norm_smul]
      _ ≤ r + r * r := by gcongr
      _ ≤ _ := by nlinarith
  · have a : ‖z.2.1‖ ^ 2 / Module.finrank ℝ E ≤ r ^ 2 := by
      rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h | h
      · rw [h, Nat.cast_zero, div_zero]; positivity
      · have : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast h
        exact (div_le_self (by positivity) this).trans (by gcongr)
    have a0 : 0 ≤ ‖z.2.1‖ ^ 2 / Module.finrank ℝ E := by positivity
    change |(‖z.2.1‖ ^ 2 / Module.finrank ℝ E - 1) / Q| ≤ _
    rw [abs_div, div_eq_mul_inv, mul_comm]
    have : |‖z.2.1‖ ^ 2 / Module.finrank ℝ E - 1| ≤ (1 + r) ^ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    exact (mul_le_mul_of_nonneg_left this q0).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem continuous_drift (Q : ℝ) : Continuous (drift Q : E × E × ℝ → E × E × ℝ) := by unfold drift; fun_prop

/-- The position, the momentum and the friction as linear functions of the state. -/
noncomputable def lx (e : E) : E × E × ℝ →L[ℝ] ℝ := (innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ E (E × ℝ))
noncomputable def lp (e : E) : E × E × ℝ →L[ℝ] ℝ :=
  (innerSL ℝ e).comp ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ)))
noncomputable def lf : E × E × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))

theorem lx_apply (e : E) (z : E × E × ℝ) : lx e z = ⟪e, z.1⟫ := rfl
theorem lp_apply (e : E) (z : E × E × ℝ) : lp e z = ⟪e, z.2.1⟫ := rfl
theorem lf_apply (z : E × E × ℝ) : lf z = z.2.2 := rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integral_sub₃ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g k : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hk : Integrable k P) : ∫ w, (f w - g w - k w) ∂P = ∫ w, f w ∂P - ∫ w, g w ∂P - ∫ w, k w ∂P := by
  rw [← integral_sub hf hg]; exact integral_sub (hf.sub hg) hk

theorem cov_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (iX : Integrable X P) (iY : Integrable Y P)
    (iXY : Integrable (fun w => X w * Y w) P) : cov[X, Y; P] = ∫ w, X w * Y w ∂P - (∫ w, X w ∂P) * ∫ w, Y w ∂P := by
  have e : ∀ w, (X w - ∫ x, X x ∂P) * (Y w - ∫ x, Y x ∂P) =
      X w * Y w - (∫ x, X x ∂P) * Y w - (∫ x, Y x ∂P) * X w + (∫ x, X x ∂P) * ∫ x, Y x ∂P := fun w => by ring
  have i1 := iY.const_mul (∫ x, X x ∂P)
  have i2 := iX.const_mul (∫ x, Y x ∂P)
  simp only [covariance, e]
  refine (integral_add ((iXY.sub i1).sub i2) (integrable_const _)).trans ((congrArg (· + _) (integral_sub₃ iXY i1 i2)).trans ?_)
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]; ring

/-- **The temperatures of SGNHT up to a covariance.** -/
theorem temperatures {Q γr γn : ℝ} (hQ : Q ≠ 0) (hγ : 0 < γr + γn) (hD : 0 < Module.finrank ℝ E) (b : OrthonormalBasis ι ℝ E) {C : ι → ℝ}
    (hC : ∑ i, C i = Module.finrank ℝ E) {μ : Measure (E × E × ℝ)} [IsProbabilityMeasure μ]
    (hs : Stationary (drift Q) (fun i => push (b i)) (fun i => γr + γn * C i) μ) (h3 : Integrable (fun z => ‖z‖ ^ 3) μ) :
    ∫ z, z.2.2 ∂μ = γr + γn ∧ ∀ i,
      ∫ z, ⟪b i, z.2.1⟫ ^ 2 ∂μ = (γr + γn * C i) / (γr + γn) - cov[fun z => z.2.2, fun z => ⟪b i, z.2.1⟫ ^ 2; μ] / (γr + γn) ∧
      ∫ z, ⟪b i, z.1⟫ ^ 2 ∂μ = ∫ z, ⟪b i, z.2.1⟫ ^ 2 ∂μ - cov[fun z => z.2.2, fun z => ⟪b i, z.1⟫ * ⟪b i, z.2.1⟫; μ] := by
  have q := quadratic (continuous_drift Q) (drift_bound Q) hs h3
  have D0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  -- products of two linear functions are integrable, with one more linear factor as well
  have i3 : ∀ f : E × E × ℝ → ℝ, Continuous f → (∃ K, ∀ z, |f z| ≤ K * (1 + ‖z‖ ^ 3)) → Integrable f μ := fun f kf ⟨K, hK⟩ =>
    (((integrable_const (1 : ℝ)).add h3).const_mul K).mono' kf.aestronglyMeasurable (.of_forall hK)
  have n1 : ∀ z : E × E × ℝ, ‖z.1‖ ≤ ‖z‖ := fun z => norm_fst_le z
  have n2 : ∀ z : E × E × ℝ, ‖z.2.1‖ ≤ ‖z‖ := fun z => (norm_fst_le z.2).trans (norm_snd_le z)
  have n3 : ∀ z : E × E × ℝ, |z.2.2| ≤ ‖z‖ := fun z => (norm_snd_le z.2).trans (norm_snd_le z)
  have bi : ∀ i (x : E), |⟪b i, x⟫| ≤ ‖x‖ := fun i x => by simpa using abs_real_inner_le_norm (b i) x
  have pw : ∀ r : ℝ, 0 ≤ r → r ≤ 1 + r ^ 3 ∧ r ^ 2 ≤ 1 + r ^ 3 := fun r r0 => by
    constructor <;> nlinarith [mul_nonneg r0 (sq_nonneg (r - 1)), sq_nonneg (r - 1), sq_nonneg r, pow_nonneg r0 3]
  have iF : Integrable (fun z : E × E × ℝ => z.2.2) μ := i3 _ (by fun_prop) ⟨1, fun z => by
    have := (pw ‖z‖ (norm_nonneg z)).1; rw [one_mul]; exact (n3 z).trans this⟩
  have i2 : ∀ f g : E × E × ℝ → ℝ, Continuous f → Continuous g → (∀ z, |f z| ≤ ‖z‖) → (∀ z, |g z| ≤ ‖z‖) →
      Integrable (fun z => f z * g z) μ ∧ Integrable (fun z => z.2.2 * (f z * g z)) μ := fun f g kf kg hf hg => by
    have h : ∀ z, |f z * g z| ≤ ‖z‖ ^ 2 := fun z => by
      rw [abs_mul, sq]; exact mul_le_mul (hf z) (hg z) (abs_nonneg _) (norm_nonneg _)
    refine ⟨i3 _ (by fun_prop) ⟨1, fun z => ?_⟩, i3 _ (by fun_prop) ⟨1, fun z => ?_⟩⟩
    · rw [one_mul]; exact (h z).trans (pw ‖z‖ (norm_nonneg z)).2
    · rw [abs_mul, one_mul]
      calc _ ≤ ‖z‖ * ‖z‖ ^ 2 := mul_le_mul (n3 z) (h z) (abs_nonneg _) (norm_nonneg _)
        _ ≤ _ := by rw [← pow_succ']; exact (le_add_of_nonneg_left zero_le_one)
  have ia := fun i => i2 (fun z => ⟪b i, z.1⟫) (fun z => ⟪b i, z.1⟫) (by fun_prop) (by fun_prop) (fun z => (bi i _).trans (n1 z))
    fun z => (bi i _).trans (n1 z)
  have iap := fun i => i2 (fun z => ⟪b i, z.1⟫) (fun z => ⟪b i, z.2.1⟫) (by fun_prop) (by fun_prop) (fun z => (bi i _).trans (n1 z))
    fun z => (bi i _).trans (n2 z)
  have ip := fun i => i2 (fun z => ⟪b i, z.2.1⟫) (fun z => ⟪b i, z.2.1⟫) (by fun_prop) (by fun_prop) (fun z => (bi i _).trans (n2 z))
    fun z => (bi i _).trans (n2 z)
  have iE := i2 (fun z => ‖z.2.1‖) (fun z => ‖z.2.1‖) (by fun_prop) (by fun_prop) (fun z => by simpa using n2 z) fun z => by simpa using n2 z
  -- the mean of the product of position and momentum
  have h1 : ∀ i, ∫ z, ⟪b i, z.1⟫ * ⟪b i, z.2.1⟫ ∂μ = 0 := fun i => by
    have h := q (lx (b i)) (lx (b i))
    have e : ∀ z : E × E × ℝ, lx (b i) z * lx (b i) (drift Q z) + lx (b i) (drift Q z) * lx (b i) z +
        ∑ j, (γr + γn * C j) * (2 * (lx (b i) (push (b j)) * lx (b i) (push (b j)))) = 2 * (⟪b i, z.1⟫ * ⟪b i, z.2.1⟫) := fun z => by
      simp only [lx_apply, drift, push, inner_zero_right, mul_zero, Finset.sum_const_zero]; ring
    simp only [e] at h
    rw [integral_const_mul] at h
    linarith
  have h2 : ∀ i, ∫ z, ⟪b i, z.1⟫ * ⟪b i, z.1⟫ ∂μ = ∫ z, ⟪b i, z.2.1⟫ * ⟪b i, z.2.1⟫ ∂μ - ∫ z, z.2.2 * (⟪b i, z.1⟫ * ⟪b i, z.2.1⟫) ∂μ := fun i => by
    have h := q (lx (b i)) (lp (b i))
    have e : ∀ z : E × E × ℝ, lx (b i) z * lp (b i) (drift Q z) + lx (b i) (drift Q z) * lp (b i) z +
        ∑ j, (γr + γn * C j) * (2 * (lx (b i) (push (b j)) * lp (b i) (push (b j)))) =
          ⟪b i, z.2.1⟫ * ⟪b i, z.2.1⟫ - z.2.2 * (⟪b i, z.1⟫ * ⟪b i, z.2.1⟫) - ⟪b i, z.1⟫ * ⟪b i, z.1⟫ := fun z => by
      simp only [lx_apply, lp_apply, drift, push, inner_zero_right, zero_mul, mul_zero, Finset.sum_const_zero, inner_sub_right, inner_neg_right,
        real_inner_smul_right]
      ring
    simp only [e] at h
    rw [integral_sub₃ (ip i).1 (iap i).2 (ia i).1] at h
    linarith
  -- the mean of the friction times the kinetic energy of one coordinate
  have h3' : ∀ i, ∫ z, z.2.2 * (⟪b i, z.2.1⟫ * ⟪b i, z.2.1⟫) ∂μ = γr + γn * C i := fun i => by
    have h := q (lp (b i)) (lp (b i))
    have e : ∀ z : E × E × ℝ, lp (b i) z * lp (b i) (drift Q z) + lp (b i) (drift Q z) * lp (b i) z +
        ∑ j, (γr + γn * C j) * (2 * (lp (b i) (push (b j)) * lp (b i) (push (b j)))) =
          2 * (γr + γn * C i) - 2 * (⟪b i, z.1⟫ * ⟪b i, z.2.1⟫) - 2 * (z.2.2 * (⟪b i, z.2.1⟫ * ⟪b i, z.2.1⟫)) := fun z => by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [lp_apply, push, b.inner_eq_zero hj.symm]) (fun h => absurd (Finset.mem_univ i) h)]
      simp only [lp_apply, drift, push, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]
      ring
    simp only [e] at h
    rw [integral_sub₃ (integrable_const _) ((iap i).1.const_mul 2) ((ip i).2.const_mul 2)] at h
    simp only [integral_const_mul, h1 i, integral_const, probReal_univ, one_smul] at h
    linarith
  have h4 : ∫ z, z.2.2 * (‖z.2.1‖ * ‖z.2.1‖) ∂μ = Module.finrank ℝ E * ∫ z, z.2.2 ∂μ := by
    have h := q lf lf
    have e : ∀ z : E × E × ℝ, lf z * lf (drift Q z) + lf (drift Q z) * lf z + ∑ j, (γr + γn * C j) * (2 * (lf (push (b j)) * lf (push (b j)))) =
        2 / Q / Module.finrank ℝ E * (z.2.2 * (‖z.2.1‖ * ‖z.2.1‖) - Module.finrank ℝ E * z.2.2) := fun z => by
      simp only [lf_apply, drift, push, mul_zero, Finset.sum_const_zero]; field_simp; ring
    simp only [e] at h
    rw [integral_const_mul, integral_sub iE.2 (iF.const_mul _), integral_const_mul] at h
    have := (mul_eq_zero.1 h).resolve_left (by positivity)
    linarith
  have h5 : ∫ z, z.2.2 ∂μ = γr + γn := by
    have s1 : ∀ z : E × E × ℝ, z.2.2 * (‖z.2.1‖ * ‖z.2.1‖) = ∑ i, z.2.2 * (⟪b i, z.2.1⟫ * ⟪b i, z.2.1⟫) := fun z => by
      have h := b.sum_sq_norm_inner_right z.2.1
      simp only [norm_eq_abs, sq_abs] at h
      rw [← Finset.mul_sum, ← sq, ← h]; simp only [sq]
    simp only [s1] at h4
    rw [integral_finsetSum _ fun i _ => (ip i).2] at h4
    simp only [h3'] at h4
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hC, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Module.finrank_eq_card_basis b.toBasis] at h4
    exact mul_left_cancel₀ D0 (by linarith)
  refine ⟨h5, fun i => ⟨?_, ?_⟩⟩
  · simp only [sq]
    rw [cov_eq iF (ip i).1 (ip i).2, h3', h5]; field_simp; ring
  · simp only [sq]
    rw [cov_eq iF (iap i).1 (iap i).2, h1, h2, mul_zero, sub_zero]

theorem abs_cov_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |cov[X, Y; P]| ≤ √Var[X; P] * √Var[Y; P] := by
  have d := discrim_le_zero (a := Var[X; P]) (b := 2 * cov[X, Y; P]) (c := Var[Y; P]) fun t => by
    have h := variance_nonneg (fun w => t * X w + Y w) P
    rw [variance_fun_add (hX.const_mul t) hY, variance_const_mul, covariance_const_mul_left] at h
    linarith
  rw [discrim] at d
  rw [← sqrt_mul (variance_nonneg _ _)]
  exact abs_le_sqrt (by nlinarith)

/-- **The distance to the printed temperature.** The mean of `p_i²` differs from `T_i` by at most the product of the standard deviations of `ξ` and `p_i²`,
divided by `γ_r + γ_n`. For the mean of `x_i²` the product of the standard deviations of `ξ` and `x_i p_i` is added. -/
theorem distance {Q γr γn : ℝ} (hQ : Q ≠ 0) (hγ : 0 < γr + γn) (hD : 0 < Module.finrank ℝ E) (b : OrthonormalBasis ι ℝ E) {C : ι → ℝ}
    (hC : ∑ i, C i = Module.finrank ℝ E) {μ : Measure (E × E × ℝ)} [IsProbabilityMeasure μ]
    (hs : Stationary (drift Q) (fun i => push (b i)) (fun i => γr + γn * C i) μ) (h3 : Integrable (fun z => ‖z‖ ^ 3) μ) (i : ι)
    (hp : MemLp (fun z : E × E × ℝ => ⟪b i, z.2.1⟫ ^ 2) 2 μ) (hxp : MemLp (fun z : E × E × ℝ => ⟪b i, z.1⟫ * ⟪b i, z.2.1⟫) 2 μ) :
    |∫ z, ⟪b i, z.2.1⟫ ^ 2 ∂μ - (γr + γn * C i) / (γr + γn)| ≤
        √Var[fun z => z.2.2; μ] * (√Var[fun z => ⟪b i, z.2.1⟫ ^ 2; μ] / (γr + γn)) ∧
      |∫ z, ⟪b i, z.1⟫ ^ 2 ∂μ - (γr + γn * C i) / (γr + γn)| ≤
        √Var[fun z => z.2.2; μ] * (√Var[fun z => ⟪b i, z.2.1⟫ ^ 2; μ] / (γr + γn) + √Var[fun z => ⟪b i, z.1⟫ * ⟪b i, z.2.1⟫; μ]) := by
  have hξ : MemLp (fun z : E × E × ℝ => z.2.2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 (((integrable_const (1 : ℝ)).add h3).mono' (by fun_prop) (.of_forall fun z => ?_))
    have h : |z.2.2| ≤ ‖z‖ := (norm_snd_le z.2).trans (norm_snd_le z)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [norm_pow, norm_eq_abs]
    change _ ≤ 1 + ‖z‖ ^ 3
    nlinarith [mul_nonneg (norm_nonneg z) (sq_nonneg (‖z‖ - 1)), sq_nonneg (‖z‖ - 1), norm_nonneg z]
  obtain ⟨t1, t2⟩ := (temperatures hQ hγ hD b hC hs h3).2 i
  have c1 := div_le_div_of_nonneg_right (abs_cov_le hξ hp) hγ.le
  rw [mul_div_assoc] at c1
  have c2 := abs_cov_le hξ hxp
  constructor
  · rw [t1, sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos hγ]; exact c1
  · rw [t2, t1, sub_right_comm, sub_sub_cancel_left, mul_add]
    refine (abs_sub _ _).trans (add_le_add ?_ c2)
    rw [abs_neg, abs_div, abs_of_pos hγ]; exact c1

end RTS.ScalarThermostats
