import RTS.Optimality.LowerBound.BoundOnePerturbation

/-!
# The information bound for posterior averages on every target (paper: `thm:info`)

The target `π ∝ exp (-L)` has a continuously differentiable potential, and `f` is integrable under `π`. For a smooth function `ψ` with compact
support let `π_ε ∝ exp (-L - ε ψ)`. A method (`InfoOracle.Method`) chooses points and batch sizes from its start and the earlier answers. The
answer to `(x, b)` is the mean of `b` scores of `π_ε` at `x` with Gaussian errors of covariance `Σ₁(x) = A(x) A(x)ᵀ` (`InfoDirection.oracle`). The
method estimates `E_{π_ε} f` from its start and all answers.

* `V A L f` is the value of the bound, the supremum of `Cov_π (f, ψ)² / E_π (∇ψ · Σ₁⁻¹ ∇ψ)`. `InfoValue.Target.V_value`, `InfoValue.Target.V_iso` and
  `InfoGauss.V_gauss` compute it.
* `information_bound`: for methods whose points follow the target on average, at every parameter near zero, the worst mean squared error near `π`
  is at least `v / ((1 + κ) n)` for every `v < V A L f`. `information_bound_rank` is the same bound for errors whose covariance can be singular.
* `information_bound_free`: for every method whose mean number of data is at most `n` at every parameter near zero, and for `Σ₁ = σ₁² I`, it is at
  least `σ₁² v / n` for every `v < Cov_π (f, ψ)²` with `|∇ψ| ≤ 1`.
* `fixed` is the bound at a fixed number of data.

The module `InfoTypical` replaces the conditions on means at every parameter near zero by a condition at the target `π` itself. The statements of
the main text are derived from that version in `InfoLimit`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoMain

open InfoOracle InfoTilt InfoDirection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section iso
variable {σ₁ : ℝ}

/-- A nonzero multiple of the identity as a unit. -/
noncomputable def isoUnit (σ0 : 0 < σ₁) : (E →L[ℝ] E)ˣ where
  val := σ₁ • 1
  inv := σ₁⁻¹ • 1
  val_inv := by rw [smul_mul_smul_comm, mul_inv_cancel₀ σ0.ne', one_smul, one_mul]
  inv_val := by rw [smul_mul_smul_comm, inv_mul_cancel₀ σ0.ne', one_smul, one_mul]

omit [FiniteDimensional ℝ E] in
theorem isUnit_iso (σ0 : 0 < σ₁) : IsUnit (σ₁ • (1 : E →L[ℝ] E)) := ⟨isoUnit σ0, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem inverse_iso (σ0 : 0 < σ₁) : Ring.inverse (σ₁ • (1 : E →L[ℝ] E)) = σ₁⁻¹ • 1 := Ring.inverse_unit (isoUnit σ0)

theorem info_iso (σ0 : 0 < σ₁) (ψ : E → ℝ) (x : E) : info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ x = σ₁⁻¹ ^ 2 * ‖gradient ψ x‖ ^ 2 := by
  rw [info, inverse_iso σ0]
  change ‖σ₁⁻¹ • gradient ψ x‖ ^ 2 = _
  rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]

variable [MeasurableSpace E] [BorelSpace E]

/-- **The oracle for isotropic errors.** At the parameter `ε` the answer to a question `(x, b)` is the mean of `b` scores of the target
`π_ε ∝ exp (-L - ε ψ)` at `x`, where the scores of single data have independent Gaussian errors with covariance `σ₁² I`. -/
noncomputable def scores {L ψ : E → ℝ} (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ) (σ0 : 0 < σ₁) : Family E :=
  oracle cL cψ (A := fun _ => σ₁ • 1) continuous_const fun _ => isUnit_iso σ0

/-- The answers of the oracle, written out. -/
theorem scores_ans {L ψ : E → ℝ} (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ) (σ0 : 0 < σ₁) (ε : ℝ) (x : E) {b : ℝ≥0} (hb : b ≠ 0)
    (z : E) : (scores cL cψ σ0).ans ε (x, b) z = -gradient (fun x => L x + ε * ψ x) x + (σ₁ / √(b : ℝ)) • z := by
  refine (oracle_score cL cψ (A := fun _ => σ₁ • (1 : E →L[ℝ] E)) continuous_const (fun _ => isUnit_iso σ0) ε x hb z).trans ?_
  change _ + (√(b : ℝ))⁻¹ • σ₁ • z = _
  rw [smul_smul, inv_mul_eq_div]

theorem spent_iso (M : Method E) (O : Family E) (σ0 : 0 < σ₁) (ψ : E → ℝ) (ε : ℝ) :
    M.spent O (info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ) ε = ENNReal.ofReal (σ₁⁻¹ ^ 2) * M.spent O (fun x => ‖gradient ψ x‖ ^ 2) ε := by
  rw [Method.spent, Method.spent, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [info_iso σ0, ENNReal.ofReal_mul (sq_nonneg _)]
  ring

end iso

variable [MeasurableSpace E] [BorelSpace E] {L ψ f : E → ℝ} {A : E → E →L[ℝ] E}

/-- **The value of the information bound**: the supremum of `Cov_π (f, ψ)² / E_π (∇ψ · Σ₁⁻¹ ∇ψ)` over the smooth functions `ψ` with compact support
and `E_π (∇ψ · Σ₁⁻¹ ∇ψ) > 0`, where `Σ₁ = A Aᵀ`. It can be infinite. -/
noncomputable def V (A : E → E →L[ℝ] E) (L f : E → ℝ) : ℝ≥0∞ :=
  ⨆ (ψ : E → ℝ) (_ : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ 0 < ∫ x, info A ψ x ∂volume.tilted fun x => -L x),
    ENNReal.ofReal (cov[f, ψ; volume.tilted fun x => -L x] ^ 2 / ∫ x, info A ψ x ∂volume.tilted fun x => -L x)

theorem V_of_isLUB {q : ℝ} (h : IsLUB {v | ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
    0 < ∫ x, info A ψ x ∂(volume.tilted fun x => -L x) ∧
    v = cov[f, ψ; volume.tilted fun x => -L x] ^ 2 / ∫ x, info A ψ x ∂volume.tilted fun x => -L x} q) : V A L f = ENNReal.ofReal q := by
  refine le_antisymm (iSup₂_le fun ψ hψ => ENNReal.ofReal_le_ofReal (h.1 ⟨ψ, hψ.1, hψ.2.1, hψ.2.2, rfl⟩)) (le_of_forall_lt fun c hc => ?_)
  have c1 : c ≠ ∞ := (hc.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨v, ⟨ψ, cψ, sψ, J0, rfl⟩, h2⟩ := (lt_isLUB_iff h).mp ((ENNReal.lt_ofReal_iff_toReal_lt c1).mp hc)
  exact ((ENNReal.lt_ofReal_iff_toReal_lt c1).mpr h2).trans_le
    (le_iSup₂ (f := fun (ψ : E → ℝ) (_ : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ 0 < ∫ x, info A ψ x ∂volume.tilted fun x => -L x) =>
      ENNReal.ofReal (cov[f, ψ; volume.tilted fun x => -L x] ^ 2 / ∫ x, info A ψ x ∂volume.tilted fun x => -L x)) ψ ⟨cψ, sψ, J0⟩)

/-- The information of one datum is a bounded function of the point, and integrable. -/
theorem int_info (cψ : ContDiff ℝ 1 ψ) (sψ : HasCompactSupport ψ) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) (μ : Measure E)
    [IsFiniteMeasure μ] : Integrable (info A ψ) μ := by
  have c : Continuous (info A ψ) := ((continuous_inverse cA iA).clm_apply (continuous_gradient cψ)).norm.pow 2
  refine c.integrable_of_hasCompactSupport (sψ.mono' fun x hx => support_fderiv_subset ℝ ?_)
  refine fun z => hx ?_
  rw [info, gradient, show fderiv ℝ ψ x = 0 from z]; simp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The mean of a nonnegative function under a tilted law is close to its mean under the law. -/
theorem mean_le {μ : Measure E} [IsProbabilityMeasure μ] {g ψ : E → ℝ} {C : ℝ} (ig : Integrable g μ) (g0 : ∀ x, 0 ≤ g x)
    (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) (ε : ℝ) : mean μ ψ g ε ≤ exp (2 * (|ε| * C)) * ∫ x, g x ∂μ := by
  have b : ∀ x, |ε * ψ x| ≤ |ε| * C := fun x => by rw [abs_mul]; gcongr; exact hC x
  have up : ∫ x, g x * exp (-(ε * ψ x)) ∂μ ≤ exp (|ε| * C) * ∫ x, g x ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (int_exp ig mψ hC ε) (ig.const_mul _) fun x => ?_
    beta_reduce
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((neg_le_abs _).trans (b x))) (g0 x)
  have low : exp (-(|ε| * C)) ≤ ∫ x, exp (-(ε * ψ x)) ∂μ := by
    have := integral_mono (μ := μ) (integrable_const (exp (-(|ε| * C)))) (int_one mψ hC ε) fun x =>
      exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans (b x)))
    simpa using this
  have i0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg g0
  rw [mean_eq, div_le_iff₀ ((exp_pos _).trans_le low)]
  calc _ ≤ exp (|ε| * C) * ∫ x, g x ∂μ := up
    _ = exp (2 * (|ε| * C)) * (∫ x, g x ∂μ) * exp (-(|ε| * C)) := by
        rw [mul_right_comm, ← exp_add]; congr 2; ring
    _ ≤ _ := by gcongr

/-- **The bound at a fixed number of data.** Let the mean squared error of a method, as an estimate of `E_{π_ε} f`, be at most `U`, and let
`E_ε ∑ b_k ∇ψ · Σ₁⁻¹ ∇ψ (x_k) ≤ I` for all `|ε| ≤ δ`. Then `(∫ Cov_{π_ε} (f, ψ) p(ε) dε)² ≤ U (I + π² / δ²)` with the density
`p(ε) = cos² (π ε / (2 δ)) / δ` on `[-δ, δ]`. -/
theorem fixed (cL : ContDiff ℝ 1 L) (iL : Integrable fun x => exp (-L x)) (cψ : ContDiff ℝ 1 ψ) (sψ : HasCompactSupport ψ)
    (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) (hf : Integrable f (volume.tilted fun x => -L x)) {δ : ℝ} (hδ : 0 < δ) (M : Method E)
    {U I : ℝ} (U0 : 0 ≤ U) (I0 : 0 ≤ I)
    (hU : ∀ ε, |ε| ≤ δ → M.mse (oracle cL cψ cA iA) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) ≤ ENNReal.ofReal U)
    (hI : ∀ ε, |ε| ≤ δ → M.spent (oracle cL cψ cA iA) (info A ψ) ε ≤ ENNReal.ofReal I) :
    (∫ ε in Set.Icc (-δ) δ, cov[f, ψ; volume.tilted fun x => -(L x + ε * ψ x)] * prior δ ε) ^ 2 ≤ U * (I + π ^ 2 / δ ^ 2) := by
  haveI : IsProbabilityMeasure (volume.tilted fun x => -L x) := isProbabilityMeasure_tilted iL
  obtain ⟨C, hC⟩ := sψ.exists_bound_of_continuous cψ.continuous
  have mψ := cψ.continuous.measurable
  have h := M.finite (oracle cL cψ cA iA) hδ (hasDerivAt_mean hf mψ hC) (continuous_slope hf mψ hC) U0 I0
    (fun ε hε => by simp only [mean, tilt_tilt iL]; exact hU ε hε) hI
  have e : ∫ ε in Set.Icc (-δ) δ, slope (volume.tilted fun x => -L x) ψ f ε * prior δ ε =
      -∫ ε in Set.Icc (-δ) δ, cov[f, ψ; volume.tilted fun x => -(L x + ε * ψ x)] * prior δ ε := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun ε => ?_)
    simp only [slope_eq hf mψ hC, tilt_tilt iL, neg_mul]
  rwa [e, neg_sq] at h

/-- **The bound for a family of noisy scores.** Let `m(ε)` be the mean of `f` under the law `μ` tilted by `exp (-ε ψ)`, and let `g(x) = |u(x)|²` be
the information of one datum at `x`. If the points of a method follow the tilted laws up to the factor `1 + κ`, then its worst mean squared
error for `|ε| ≤ c / √n` is at least `v / ((1 + κ) n)`, for every `v < Cov (f, ψ)² / E g` and every large `n`. -/
theorem bound_family.{w} (O : Family E) {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ} (hf : Integrable f μ) (mψ : Measurable ψ)
    (hC : ∀ x, |ψ x| ≤ C) (ig : Integrable (fun x => ‖O.u x‖ ^ 2) μ) (J0 : 0 < ∫ x, ‖O.u x‖ ^ 2 ∂μ) {v : ℝ}
    (hv : v < cov[f, ψ; μ] ^ 2 / ∫ x, ‖O.u x‖ ^ 2 ∂μ) :
    ∃ c > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ κ : ℝ, 0 ≤ κ → ∀ M : Method.{_, w} E,
      (∀ ε, |ε| ≤ c / √n → M.spent O (fun x => ‖O.u x‖ ^ 2) ε ≤
        ENNReal.ofReal ((1 + κ) * (n * mean μ ψ (fun x => ‖O.u x‖ ^ 2) ε))) →
      ∃ ε, |ε| ≤ c / √n ∧ ENNReal.ofReal (v / ((1 + κ) * n)) ≤ M.mse O ε (mean μ ψ f ε) := by
  obtain ⟨q, eq⟩ : ∃ q, q = cov[f, ψ; μ] ^ 2 / ∫ x, ‖O.u x‖ ^ 2 ∂μ := ⟨_, rfl⟩
  rw [← eq] at hv
  rcases (eq ▸ div_nonneg (sq_nonneg _) J0.le : 0 ≤ q).eq_or_lt with q0 | q0
  · refine ⟨1, one_pos, 1, one_pos, fun n hn κ hκ M _ => ⟨0, by rw [abs_zero]; positivity, ?_⟩⟩
    rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
    exact zero_le
  have h1 : v / q < 1 := (div_lt_one q0).mpr hv
  obtain ⟨r, h2, h3⟩ : ∃ r, max (v / q) 0 < r ∧ r < 1 := exists_between (max_lt h1 one_pos)
  have r0 : 0 < r := (le_max_right _ _).trans_lt h2
  obtain ⟨c, c0, n₀, n0, h⟩ := minimax O (hasDerivAt_mean hf mψ hC) (continuous_slope hf mψ hC) J0 h3
  rw [slope_zero hf mψ hC, neg_sq, ← eq] at h
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  -- the factor between the means of the information under `μ` and under the tilted laws
  obtain ⟨t, t0, ht⟩ : ∃ t > 0, v / q * exp (2 * (t * C)) < r := by
    have l : Tendsto (fun t : ℝ => v / q * exp (2 * (t * C))) (𝓝[>] 0) (𝓝 (v / q * exp (2 * (0 * C)))) :=
      ((by fun_prop : Continuous fun t : ℝ => v / q * exp (2 * (t * C))).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul, mul_zero, exp_zero, mul_one] at l
    obtain ⟨t, a, b⟩ := ((l.eventually (gt_mem_nhds ((le_max_left _ _).trans_lt h2))).and self_mem_nhdsWithin).exists
    exact ⟨t, b, a⟩
  refine ⟨c, c0, max n₀ ((c / t) ^ 2), lt_max_of_lt_left n0, fun n hn κ hκ M hM => ?_⟩
  have np : 0 < n := (lt_max_of_lt_left n0).trans_le hn
  have small : c / √n ≤ t := by
    rw [div_le_iff₀ (sqrt_pos.mpr np), ← div_le_iff₀' t0]
    exact le_sqrt_of_sq_le ((le_max_right _ _).trans hn)
  have E1 : 1 ≤ exp (2 * (t * C)) := one_le_exp (by positivity)
  obtain ⟨ε, e1, e2⟩ := h n ((le_max_left _ _).trans hn) ((1 + κ) * exp (2 * (t * C)) - 1) (by nlinarith) M fun ε hε => by
    refine (hM ε hε).trans (ENNReal.ofReal_le_ofReal ?_)
    have m := mean_le ig (fun x => sq_nonneg _) mψ hC ε
    have m2 : exp (2 * (|ε| * C)) ≤ exp (2 * (t * C)) := by
      have := hε.trans small
      gcongr
    calc _ ≤ (1 + κ) * (n * (exp (2 * (t * C)) * ∫ x, ‖O.u x‖ ^ 2 ∂μ)) := by
          gcongr
          exact m.trans (mul_le_mul_of_nonneg_right m2 J0.le)
      _ = _ := by ring
  refine ⟨ε, e1, le_trans (ENNReal.ofReal_le_ofReal ?_) e2⟩
  have k0 : 0 < 1 + κ := by linarith
  have Ep := exp_pos (2 * (t * C))
  have b : v * exp (2 * (t * C)) ≤ r * q := by
    have := mul_le_mul_of_nonneg_right ht.le q0.le
    calc _ = v / q * exp (2 * (t * C)) * q := by field_simp
      _ ≤ _ := this
  rw [show 1 + ((1 + κ) * exp (2 * (t * C)) - 1) = (1 + κ) * exp (2 * (t * C)) by ring,
    show r / ((1 + κ) * exp (2 * (t * C))) * q / n = r * q / ((1 + κ) * n * exp (2 * (t * C))) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc v * ((1 + κ) * n * exp (2 * (t * C))) = (1 + κ) * n * (v * exp (2 * (t * C))) := by ring
    _ ≤ (1 + κ) * n * (r * q) := by gcongr
    _ = _ := by ring

/-- **The information bound for posterior averages** (`thm:info`(ii)). Let `v` be below the value `V A L f`. There are a smooth function `ψ`
with compact support and numbers `c > 0` and `n₀ > 0` such that the following holds for every `n ≥ n₀`, every `κ ≥ 0` and every method. If
the points of the method follow the target, in the sense that `E_ε ∑ b_k g(x_k) ≤ (1 + κ) n E_{π_ε} g` with `g = ∇ψ · Σ₁⁻¹ ∇ψ` for `|ε| ≤ c / √n`, then
the mean squared error of the method as an estimate of `E_{π_ε} f` is at least `v / ((1 + κ) n)` for some `ε` with `|ε| ≤ c / √n`. -/
theorem information_bound.{w} (cL : ContDiff ℝ 1 L) (iL : Integrable fun x => exp (-L x)) (hf : Integrable f (volume.tilted fun x => -L x))
    (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) {v : ℝ} (hv : ENNReal.ofReal v < V A L f) :
    ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ ∃ cψ : ContDiff ℝ 1 ψ,
      ∃ c > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ κ : ℝ, 0 ≤ κ → ∀ M : Method.{_, w} E,
      (∀ ε, |ε| ≤ c / √n → M.spent (oracle cL cψ cA iA) (info A ψ) ε ≤
        ENNReal.ofReal ((1 + κ) * (n * ∫ x, info A ψ x ∂volume.tilted fun x => -(L x + ε * ψ x)))) →
      ∃ ε, |ε| ≤ c / √n ∧
        ENNReal.ofReal (v / ((1 + κ) * n)) ≤ M.mse (oracle cL cψ cA iA) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) := by
  haveI : IsProbabilityMeasure (volume.tilted fun x => -L x) := isProbabilityMeasure_tilted iL
  obtain ⟨ψ, h⟩ := lt_iSup_iff.mp hv
  obtain ⟨⟨cψ, sψ, J0⟩, hq⟩ := lt_iSup_iff.mp h
  have c1 : ContDiff ℝ 1 ψ := cψ.of_le (by simp)
  obtain ⟨C, hC⟩ := sψ.exists_bound_of_continuous c1.continuous
  have k := bound_family (oracle cL c1 cA iA) hf c1.continuous.measurable hC (int_info c1 sψ cA iA _) J0
    (ENNReal.ofReal_lt_ofReal_iff'.mp hq).1
  simp only [mean, tilt_tilt iL] at k
  exact ⟨ψ, cψ, sψ, c1, k⟩

/-- **The information bound for errors of any rank.** The covariance `Σ₁(x) = A(x) A(x)ᵀ` can be singular. The function `ψ` is bounded and
continuously differentiable, and its gradient lies in the range of the errors, `∇ψ(x) = A(x) u(x)` with `E_π |u|² < ∞`. The bound of
`information_bound` holds with `|u|²` in place of `∇ψ · Σ₁⁻¹ ∇ψ`. -/
theorem information_bound_rank.{w} {u : E → E} {C : ℝ} (cL : ContDiff ℝ 1 L) (iL : Integrable fun x => exp (-L x))
    (hf : Integrable f (volume.tilted fun x => -L x)) (cψ : ContDiff ℝ 1 ψ) (hC : ∀ x, |ψ x| ≤ C)
    (mA : Measurable fun p : E × E => A p.1 p.2) (mu : Measurable u) (Au : ∀ x, A x (u x) = gradient ψ x)
    (iu : Integrable (fun x => ‖u x‖ ^ 2) (volume.tilted fun x => -L x)) (J0 : 0 < ∫ x, ‖u x‖ ^ 2 ∂volume.tilted fun x => -L x) {v : ℝ}
    (hv : v < cov[f, ψ; volume.tilted fun x => -L x] ^ 2 / ∫ x, ‖u x‖ ^ 2 ∂volume.tilted fun x => -L x) :
    ∃ c > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ κ : ℝ, 0 ≤ κ → ∀ M : Method.{_, w} E,
      (∀ ε, |ε| ≤ c / √n → M.spent (oracleOf cL cψ mA mu Au) (fun x => ‖u x‖ ^ 2) ε ≤
        ENNReal.ofReal ((1 + κ) * (n * ∫ x, ‖u x‖ ^ 2 ∂volume.tilted fun x => -(L x + ε * ψ x)))) →
      ∃ ε, |ε| ≤ c / √n ∧ ENNReal.ofReal (v / ((1 + κ) * n)) ≤
        M.mse (oracleOf cL cψ mA mu Au) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) := by
  haveI : IsProbabilityMeasure (volume.tilted fun x => -L x) := isProbabilityMeasure_tilted iL
  have k := bound_family (oracleOf cL cψ mA mu Au) hf cψ.continuous.measurable hC iu J0 hv
  simp only [mean, tilt_tilt iL] at k
  exact k

/-- **The bound for every method** (`thm:info`(iii)). Let `Σ₁ = σ₁² I`, and let `ψ` be continuously differentiable with compact support and
`|∇ψ| ≤ 1`. For every `v < Cov_π (f, ψ)²` there are `c > 0` and `n₀ > 0` such that every method which uses at most `n ≥ n₀` datum-gradients in the
mean for `|ε| ≤ c / √n` has a mean squared error of at least `σ₁² v / n` for some `ε` with `|ε| ≤ c / √n`. -/
theorem information_bound_free.{w} {σ₁ : ℝ} (cL : ContDiff ℝ 1 L) (iL : Integrable fun x => exp (-L x)) (cψ : ContDiff ℝ 1 ψ)
    (sψ : HasCompactSupport ψ) (hψ : ∀ x, ‖gradient ψ x‖ ≤ 1) (hf : Integrable f (volume.tilted fun x => -L x)) (σ0 : 0 < σ₁) {v : ℝ}
    (hv : v < cov[f, ψ; volume.tilted fun x => -L x] ^ 2) :
    ∃ c > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ M : Method.{_, w} E,
      (∀ ε, |ε| ≤ c / √n → M.spent (scores cL cψ σ0) (fun _ => 1) ε ≤ ENNReal.ofReal n) →
      ∃ ε, |ε| ≤ c / √n ∧
        ENNReal.ofReal (σ₁ ^ 2 * v / n) ≤ M.mse (scores cL cψ σ0) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) := by
  obtain ⟨q, eq⟩ : ∃ q, q = cov[f, ψ; volume.tilted fun x => -L x] ^ 2 := ⟨_, rfl⟩
  have q0 : 0 ≤ q := eq ▸ sq_nonneg _
  rw [← eq] at hv
  obtain ⟨r, r1, r2⟩ : ∃ r < 1, v ≤ r * q := by
    rcases q0.eq_or_lt with z | z
    · exact ⟨0, one_pos, by rw [zero_mul]; linarith⟩
    · exact ⟨v / q, (div_lt_one z).mpr hv, (div_mul_cancel₀ v z.ne').ge⟩
  obtain ⟨c, c0, n₀, n0, h⟩ := direction_free cL iL cψ sψ (A := fun _ => σ₁ • (1 : E →L[ℝ] E)) continuous_const
    (fun _ => isUnit_iso σ0) hf (G := σ₁⁻¹ ^ 2) (by positivity) (fun x => by
      rw [info_iso σ0]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hψ x))) r1
  refine ⟨c, c0, n₀, n0, fun n hn M hM => ?_⟩
  obtain ⟨ε, e1, e2⟩ := h n hn M hM
  refine ⟨ε, e1, le_trans (ENNReal.ofReal_le_ofReal ?_) e2⟩
  have np : 0 < n := n0.trans_le hn
  rw [← eq]
  refine div_le_div_of_nonneg_right ?_ np.le
  calc _ ≤ σ₁ ^ 2 * (r * q) := mul_le_mul_of_nonneg_left r2 (sq_nonneg _)
    _ = _ := by field_simp

end RTS.InfoMain
