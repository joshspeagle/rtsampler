import RTS.Optimality.LowerBound.IndependentPointsAttain

/-!
# The bound for every method, and the best points on the line (paper: `thm:info`(iii) and the text after it)

`InfoMain.information_bound_free_typical` holds for every method and for functions `ψ` with compact support and `|∇ψ| ≤ 1`.

* `lipschitz_cut`: smooth functions `g` with `|∇g| ≤ 1` are limits of such functions `ψ`. The cut-off changes slowly, like `log |x|`.
* `free_value`: the bound for every method with a smooth function `g` with `|∇g| ≤ 1` in place of `ψ`.
* `line_cov`, `cov_le_slope`: on the line the supremum of `Cov_π (f, ψ)²` over these `ψ` is `(E_π |w'|)²`, where `w'' + s w' = f - E_π f`.
* `line`: on the line the bound for every method is `σ₁² (E_π |w'|)² / n`, where `w'' + s w' = f - E_π f`. By `InfoSharp.better` there is a method
  that attains it.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoFree

open InfoOracle InfoTilt InfoDirection InfoCutoff InfoValue InfoMain

section cut
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Slow cut-offs.** There are smooth functions `φ_n` with compact support, `|φ_n| ≤ 1`, `φ_n → 1` and `|x| |∇φ_n(x)| ≤ C / (n + 1)`. -/
theorem slow_cutoffs : ∃ (φ : ℕ → E → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧ (∀ n, HasCompactSupport (φ n)) ∧
    (∀ n x, |φ n x| ≤ 1) ∧ (∀ n x, ‖x‖ * ‖gradient (φ n) x‖ ≤ C / (n + 1)) ∧ ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 1) := by
  obtain ⟨p, C, C0, cp, sp, bp, dp, ep⟩ := cutoffs (E := ℝ)
  obtain ⟨N, hN, -⟩ := (ep 0).exists
  have cl : ContDiff ℝ (⊤ : ℕ∞) fun x : E => log (1 + ‖x‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun x => by positivity
  have n0 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  refine ⟨fun n x => p N (((n : ℝ) + 1)⁻¹ * log (1 + ‖x‖ ^ 2)), 2 * C, by positivity, fun n => (cp N).comp (contDiff_const.mul cl), fun n => ?_,
    fun n x => bp N _, fun n x => ?_, fun x => ?_⟩
  · obtain ⟨R, hR⟩ := (sp N).isBounded.subset_closedBall 0
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) √(exp ((n + 1) * R))) fun x hx => ?_
    by_contra h
    have h1 := hR (subset_tsupport _ h)
    rw [mem_closedBall_zero_iff, norm_eq_abs] at h1
    refine hx (mem_closedBall_zero_iff.mpr (le_sqrt_of_sq_le ?_))
    have h2 := (le_abs_self _).trans h1
    rw [inv_mul_le_iff₀ (n0 n)] at h2
    calc ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by linarith
      _ = exp (log (1 + ‖x‖ ^ 2)) := (exp_log (by positivity)).symm
      _ ≤ _ := exp_le_exp.mpr h2
  · have d1 : HasFDerivAt (fun x : E => ((n : ℝ) + 1)⁻¹ * log (1 + ‖x‖ ^ 2))
        (((n : ℝ) + 1)⁻¹ • ((1 + ‖x‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ x))) x := by
      have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
      have k := (h.log (by positivity)).const_mul ((n : ℝ) + 1)⁻¹
      refine k.congr_fderiv ?_
      ext y; simp
    have d2 := (((cp N).differentiable (by simp) (((n : ℝ) + 1)⁻¹ * log (1 + ‖x‖ ^ 2))).hasDerivAt).comp_hasFDerivAt x d1
    rw [norm_gradient]
    change ‖x‖ * ‖fderiv ℝ (p N ∘ fun x : E => ((n : ℝ) + 1)⁻¹ * log (1 + ‖x‖ ^ 2)) x‖ ≤ _
    rw [d2.fderiv, norm_smul, norm_smul, norm_smul, norm_smul, innerSL_apply_norm, norm_inv, norm_inv, norm_of_nonneg (n0 n).le,
      norm_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2), norm_two]
    have h1 : ‖deriv (p N) (((n : ℝ) + 1)⁻¹ * log (1 + ‖x‖ ^ 2))‖ ≤ C := by rw [norm_deriv_eq_norm_fderiv]; exact dp N _
    have h2 : (1 + ‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2 ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity)]; linarith
    calc _ = ‖deriv (p N) (((n : ℝ) + 1)⁻¹ * log (1 + ‖x‖ ^ 2))‖ * (2 * ((n : ℝ) + 1)⁻¹) * ((1 + ‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2) := by ring
      _ ≤ C * (2 * ((n : ℝ) + 1)⁻¹) * 1 := by gcongr
      _ = _ := by ring
  · have l : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * log (1 + ‖x‖ ^ 2)) atTop (𝓝 (0 * log (1 + ‖x‖ ^ 2))) :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const _
    rw [zero_mul] at l
    have := ((cp N).continuous.tendsto 0).comp l
    rwa [hN] at this

variable [MeasurableSpace E] [BorelSpace E]

/-- **Cutting off a function with slope at most one** without a larger slope. -/
theorem lipschitz_cut {μ : Measure E} {v : E → E} (iv : Integrable v μ) {g : E → ℝ} (cg : ContDiff ℝ (⊤ : ℕ∞) g)
    (lg : ∀ x, ‖gradient g x‖ ≤ 1) : ∃ ψ : ℕ → E → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧ (∀ n, HasCompactSupport (ψ n)) ∧
      (∀ n x, ‖gradient (ψ n) x‖ ≤ 1) ∧
      Tendsto (fun n => ∫ x, ⟪gradient (ψ n) x, v x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪gradient g x, v x⟫ ∂μ)) := by
  obtain ⟨φ, C, C0, cφ, sφ, bφ, dφ, eφ⟩ := slow_cutoffs (E := E)
  have q0 : ∀ n : ℕ, 0 < 1 + C / ((n : ℝ) + 1) := fun n => by positivity
  have cu : ∀ n, ContDiff ℝ (⊤ : ℕ∞) fun x => φ n x * (g x - g 0) := fun n => (cφ n).mul (cg.sub contDiff_const)
  have cψ : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) fun x => (1 + C / ((n : ℝ) + 1))⁻¹ * (φ n x * (g x - g 0)) := fun n => contDiff_const.mul (cu n)
  have gr : ∀ (n : ℕ) x, gradient (fun x => (1 + C / ((n : ℝ) + 1))⁻¹ * (φ n x * (g x - g 0))) x =
      (1 + C / ((n : ℝ) + 1))⁻¹ • (φ n x • gradient g x + (g x - g 0) • gradient (φ n) x) := fun n x => by
    have h1 := grad_mul ((cφ n).differentiable (by simp) x) ((cg.differentiable (by simp) x).sub_const (g 0))
    have h2 : gradient (fun x => g x - g 0) x = gradient g x := by rw [gradient, fderiv_sub_const]; rfl
    rw [← h2, ← h1, gradient, fderiv_const_mul ((cu n).differentiable (by simp) x), map_smulₛₗ]; rfl
  have slope : ∀ x, |g x - g 0| ≤ ‖x‖ := fun x => by
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (C := 1) (fun y _ => cg.differentiable (by simp) y)
      (fun y _ => by rw [← norm_gradient]; exact lg y) (Set.mem_univ 0) (Set.mem_univ x)
    simpa using h
  have small : ∀ (n : ℕ) x, ‖(g x - g 0) • gradient (φ n) x‖ ≤ C / (n + 1) := fun n x => by
    rw [norm_smul, norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (slope x) (norm_nonneg _)).trans (dφ n x)
  have one : ∀ (n : ℕ) x, ‖gradient (fun x => (1 + C / ((n : ℝ) + 1))⁻¹ * (φ n x * (g x - g 0))) x‖ ≤ 1 := fun n x => by
    rw [gr, norm_smul, norm_inv, norm_of_nonneg (q0 n).le, inv_mul_le_iff₀ (q0 n), mul_one]
    refine (norm_add_le _ _).trans (add_le_add ?_ (small n x))
    rw [norm_smul, norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bφ n x)).trans (lg x)
  refine ⟨_, cψ, fun n => (HasCompactSupport.mul_right (sφ n)).mul_left, one, ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun x => ‖v x‖)
    (fun n => (continuous_gradient ((cψ n).of_le (by simp))).aestronglyMeasurable.inner iv.aestronglyMeasurable) iv.norm
    (fun n => .of_forall fun x => (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (one n x))) (.of_forall fun x => ?_)
  have z : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have l : Tendsto (fun n : ℕ => (1 + C / ((n : ℝ) + 1))⁻¹ • (φ n x • gradient g x + (g x - g 0) • gradient (φ n) x)) atTop
      (𝓝 ((1 + 0 : ℝ)⁻¹ • ((1 : ℝ) • gradient g x + 0))) :=
    ((tendsto_const_nhds.add z).inv₀ (by norm_num)).smul (((eφ x).smul_const _).add (squeeze_zero_norm (fun n => small n x) z))
  rw [add_zero, add_zero, inv_one, one_smul, one_smul] at l
  simp only [gr]
  exact l.inner tendsto_const_nhds

end cut

section value
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L f w : E → ℝ} {s : E → E} {a σ₁ : ℝ}

/-- **Cutting off a function `g` of slope at most one** changes its covariance with `f` as little as we like, and the slope stays at most one. Here
`w` solves `Δw + s · ∇w = f - a`, and `Cov_π (f, g) = -E_π ⟨∇g, ∇w⟩`. -/
theorem exists_cut (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) {g : E → ℝ}
    (cg : ContDiff ℝ (⊤ : ℕ∞) g) (lg : ∀ x, ‖gradient g x‖ ≤ 1) {v : ℝ}
    (hv : v < (∫ x, ⟪gradient g x, gradient w x⟫ ∂volume.tilted fun x => -L x) ^ 2) :
    ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ (∀ x, ‖gradient ψ x‖ ≤ 1) ∧
      v < cov[f, ψ; volume.tilted fun x => -L x] ^ 2 := by
  obtain ⟨ψ, cψ, sψ, lψ, l⟩ := lipschitz_cut ((T.mem_gradient hw).integrable one_le_two) cg lg
  obtain ⟨N, hN⟩ := ((l.pow 2).eventually (lt_mem_nhds hv)).exists
  refine ⟨ψ N, cψ N, sψ N, lψ N, ?_⟩
  rw [T.cov_poisson (pos_compact (cψ N) (sψ N)) hw e, neg_sq]
  exact hN

/-- A function of slope at most one has `Cov_π (f, ψ)² ≤ (E_π |∇w|)²`. -/
theorem cov_le_slope (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) {ψ : E → ℝ}
    (cψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (sψ : HasCompactSupport ψ) (lψ : ∀ x, ‖gradient ψ x‖ ≤ 1) :
    cov[f, ψ; volume.tilted fun x => -L x] ^ 2 ≤ (∫ x, ‖gradient w x‖ ∂volume.tilted fun x => -L x) ^ 2 := by
  rw [T.cov_poisson (pos_compact cψ sψ) hw e, neg_sq, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [← norm_eq_abs]
  exact norm_integral_le_of_norm_le ((T.mem_gradient hw).integrable one_le_two).norm
    (.of_forall fun x => (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (lψ x)))

/-- **The bound for every method**, with a smooth function `g` of slope at most one. Let `w` solve `Δw + s · ∇w = f - a`. For every
`v < (E_π ⟨∇g, ∇w⟩)²` the mean squared error of every method that uses at most `n` data, except on an event of small probability at the target `π`,
is at least `σ₁² v / n` for some target near `π`. -/
theorem free_value.{u} (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) (σ0 : 0 < σ₁) {g : E → ℝ}
    (cg : ContDiff ℝ (⊤ : ℕ∞) g) (lg : ∀ x, ‖gradient g x‖ ≤ 1) {v : ℝ}
    (hv : v < (∫ x, ⟪gradient g x, gradient w x⟫ ∂volume.tilted fun x => -L x) ^ 2) :
    ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ (∀ x, ‖gradient ψ x‖ ≤ 1) ∧ ∃ cψ : ContDiff ℝ 1 ψ,
      ∃ c > 0, ∃ p > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ M : Method.{_, u} E,
      M.P {ω | ENNReal.ofReal n < M.used (scores (T.smooth.of_le (by simp)) cψ σ0) (fun _ => 1) 0 ω} ≤ ENNReal.ofReal p →
      ∃ ε, |ε| ≤ c / √n ∧ ENNReal.ofReal (σ₁ ^ 2 * v / n) ≤
        M.mse (scores (T.smooth.of_le (by simp)) cψ σ0) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) := by
  have := T.prob
  obtain ⟨ψ, cψ, sψ, lψ, h⟩ := exists_cut T hw e cg lg hv
  have c1 : ContDiff ℝ 1 ψ := cψ.of_le (by simp)
  exact ⟨ψ, cψ, sψ, lψ, c1, information_bound_free_typical (T.smooth.of_le (by simp)) T.integrable c1 sψ lψ
    ((T.data hw e).1.integrable one_le_two) σ0 h⟩

end value

/-- A smooth function on the line whose slope is close to the sign of `v`. -/
theorem sign_slope {v : ℝ → ℝ} (cv : ContDiff ℝ (⊤ : ℕ∞) v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, ‖gradient g x‖ ≤ 1) ∧ ∀ x, |v x| - δ ≤ ⟪gradient g x, v x⟫ := by
  have p : ∀ x, 0 < v x ^ 2 + δ ^ 2 := fun x => by positivity
  have cχ : ContDiff ℝ (⊤ : ℕ∞) fun x => v x / √(v x ^ 2 + δ ^ 2) :=
    cv.div (((cv.pow 2).add contDiff_const).sqrt fun x => (p x).ne') fun x => (sqrt_pos.mpr (p x)).ne'
  have d : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, v t / √(v t ^ 2 + δ ^ 2)) (v x / √(v x ^ 2 + δ ^ 2)) x := fun x =>
    (cχ.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have gr : ∀ x, gradient (fun x => ∫ t in (0 : ℝ)..x, v t / √(v t ^ 2 + δ ^ 2)) x = v x / √(v x ^ 2 + δ ^ 2) := fun x => by
    rw [gradient_eq_deriv', (d x).deriv]
  refine ⟨_, contDiff_infty_iff_deriv.mpr ⟨fun x => (d x).differentiableAt, ?_⟩, fun x => ?_, fun x => ?_⟩
  · rw [show deriv (fun x => ∫ t in (0 : ℝ)..x, v t / √(v t ^ 2 + δ ^ 2)) = _ from funext fun x => (d x).deriv]; exact cχ
  · rw [gr, norm_eq_abs, abs_div, abs_of_pos (sqrt_pos.mpr (p x)), div_le_one (sqrt_pos.mpr (p x))]
    exact abs_le_sqrt (by nlinarith)
  · rw [gr, real_inner_eq_re_inner, RCLike.inner_apply]
    simp only [conj_trivial, RCLike.re_to_real]
    rw [mul_div_assoc', le_div_iff₀ (sqrt_pos.mpr (p x))]
    have a0 := abs_nonneg (v x)
    have s1 : √(v x ^ 2 + δ ^ 2) ≤ |v x| + δ := by
      rw [sqrt_le_left (by positivity), ← sq_abs (v x)]; nlinarith
    have s0 := sqrt_nonneg (v x ^ 2 + δ ^ 2)
    rcases le_total (|v x|) δ with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) s0, mul_self_nonneg (v x)]
    · calc _ ≤ (|v x| - δ) * (|v x| + δ) := mul_le_mul_of_nonneg_left s1 (sub_nonneg.mpr h)
        _ = v x * v x - δ ^ 2 := by rw [← abs_mul_abs_self (v x)]; ring
        _ ≤ _ := by nlinarith

/-- **The largest covariance on the line.** Let `w` solve `w'' + s w' = f - a`. The number `(E_π |w'|)²` is the supremum of `Cov_π (f, ψ)²` over the
smooth functions `ψ` with compact support and `|ψ'| ≤ 1`. The other half is `cov_le_slope`. -/
theorem line_cov {L f w s : ℝ → ℝ} {a : ℝ} (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) {v : ℝ}
    (hv : v < (∫ x, ‖gradient w x‖ ∂volume.tilted fun x => -L x) ^ 2) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ (∀ x, ‖gradient ψ x‖ ≤ 1) ∧
      v < cov[f, ψ; volume.tilted fun x => -L x] ^ 2 := by
  have := T.prob
  have iw := (T.mem_gradient hw).integrable one_le_two
  have cv : ContDiff ℝ (⊤ : ℕ∞) (gradient w) := by
    rw [show gradient w = deriv w from funext fun x => gradient_eq_deriv']
    exact (contDiff_infty_iff_deriv.mp hw.smooth).2
  obtain ⟨D, hD⟩ : ∃ D, D = ∫ x, ‖gradient w x‖ ∂volume.tilted fun x => -L x := ⟨_, rfl⟩
  rw [← hD] at hv
  rcases (hD ▸ integral_nonneg fun x => norm_nonneg _ : 0 ≤ D).eq_or_lt with D0 | D0
  · obtain ⟨g, cg, lg, -⟩ := sign_slope cv one_pos
    refine exists_cut T hw e cg lg (lt_of_lt_of_le hv ?_)
    rw [← D0, sq, zero_mul]; exact sq_nonneg _
  have h1 : √(max v 0) < D := by
    rw [sqrt_lt' D0]
    exact max_lt hv (by positivity)
  obtain ⟨t, t1, t2⟩ := exists_between h1
  have t0 : 0 ≤ t := (sqrt_nonneg _).trans t1.le
  obtain ⟨g, cg, lg, hg⟩ := sign_slope cv (sub_pos.mpr t2)
  have ig : Integrable (fun x => ⟪gradient g x, gradient w x⟫) (volume.tilted fun x => -L x) :=
    iw.mono ((continuous_gradient (cg.of_le (by simp))).aestronglyMeasurable.inner iw.aestronglyMeasurable)
      (.of_forall fun x => (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (lg x)))
  have low : t ≤ ∫ x, ⟪gradient g x, gradient w x⟫ ∂volume.tilted fun x => -L x := by
    have h := integral_mono (iw.norm.sub (integrable_const (D - t))) ig fun x => hg x
    simp only [Pi.sub_apply] at h
    rw [integral_sub iw.norm (integrable_const _), ← hD] at h
    simpa using h
  refine exists_cut T hw e cg lg ?_
  calc v ≤ max v 0 := le_max_left _ _
    _ < t ^ 2 := (sqrt_lt_sqrt_iff_of_pos (by nlinarith [sqrt_nonneg (max v 0)])).mp (by rwa [sqrt_sq t0])
    _ ≤ _ := by gcongr

/-- **The best points on the line.** Let `π` be a target on the line, and let `w` solve `w'' + s w' = f - a`. For every `r < 1` the mean
squared error of every method that uses at most `n` data is at least `r σ₁² (E_π |w'|)² / n` for some target near `π`, if `n` is large. The
method may use more data on an event of small probability at the target `π`.
The points of the method are arbitrary. The method of `InfoSharp.better` has this error. -/
theorem line.{u} {L f w s : ℝ → ℝ} {a σ₁ : ℝ} (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) (σ0 : 0 < σ₁) {r : ℝ}
    (hr : r < 1) (D0 : 0 < ∫ x, ‖gradient w x‖ ∂volume.tilted fun x => -L x) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ (∀ x, ‖gradient ψ x‖ ≤ 1) ∧ ∃ cψ : ContDiff ℝ 1 ψ,
      ∃ c > 0, ∃ p > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ M : Method.{_, u} ℝ,
      M.P {ω | ENNReal.ofReal n < M.used (scores (T.smooth.of_le (by simp)) cψ σ0) (fun _ => 1) 0 ω} ≤ ENNReal.ofReal p →
      ∃ ε, |ε| ≤ c / √n ∧ ENNReal.ofReal (σ₁ ^ 2 * (r * (∫ x, ‖gradient w x‖ ∂volume.tilted fun x => -L x) ^ 2) / n) ≤
        M.mse (scores (T.smooth.of_le (by simp)) cψ σ0) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) := by
  have := T.prob
  obtain ⟨ψ, cψ, sψ, lψ, h⟩ := line_cov T hw e (mul_lt_of_lt_one_left (pow_pos D0 2) hr)
  have c1 : ContDiff ℝ 1 ψ := cψ.of_le (by simp)
  exact ⟨ψ, cψ, sψ, lψ, c1, information_bound_free_typical (T.smooth.of_le (by simp)) T.integrable c1 sψ lψ
    ((T.data hw e).1.integrable one_le_two) σ0 h⟩

end RTS.InfoFree
