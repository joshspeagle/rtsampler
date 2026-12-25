import RTS.Optimality.LowerBound.IndependentPoints
import RTS.Optimality.LowerBound.BoundValue
import RTS.Optimality.LowerBound.BoundTypicalInformation

/-!
# The information bound is attained, and other points can do better (paper: the text after `thm:info`)

The methods are those of `InfoDesign`: `N` independent points from a law `ν`, one datum at each point, and the estimate
`E_π f - (1 / N) ∑ ⟨F(x_k), y_k - s(x_k)⟩`. The function `w` solves `Δw + s · ∇w = f - E_π f`.

* `design_limit`: if `E_ν ⟨F, ∇ψ⟩ = E_π ⟨∇w, ∇ψ⟩`, then the mean squared error is at most `(σ₁² E_ν |F|² + η) / N` for all `|ε| ≤ c / √N` and all
  large `N`.
* `design_typical`: independent points with the law `ν` satisfy the condition of `InfoMain.information_bound_typical` for `ν` in place of `π`.
* `attained`: with `ν = π` and `F = ∇w` the points follow the target, so that the hypotheses of `InfoMain.information_bound` and of
  `InfoMain.information_bound_typical` hold, and the mean squared error is at most `(σ₁² E_π |∇w|² + η) / N`.
* `sharp`: both bounds for the same method. The hypotheses of the information bound can hold, and its value cannot be improved.
* `better`: with the density of the points proportional to `|∇w| π` the mean squared error is at most `(σ₁² (E_π |∇w|)² + η) / N`, and
  `(E_π |∇w|)² ≤ E_π |∇w|²` (`mean_sq_le`). This law of the points depends on `f`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoSharp

open InfoOracle InfoTilt InfoDirection InfoCutoff InfoValue InfoMain InfoDesign CostSequential

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The mean of a nonnegative function under a law is close to its mean under a tilted law. -/
theorem mean_ge {μ : Measure E} [IsProbabilityMeasure μ] {g ψ : E → ℝ} {C : ℝ} (ig : Integrable g μ) (g0 : ∀ x, 0 ≤ g x)
    (mψ : Measurable ψ) (hC : ∀ x, |ψ x| ≤ C) (ε : ℝ) : ∫ x, g x ∂μ ≤ exp (2 * (|ε| * C)) * mean μ ψ g ε := by
  have b : ∀ x, |ε * ψ x| ≤ |ε| * C := fun x => by rw [abs_mul]; gcongr; exact hC x
  have up : ∫ x, exp (-(ε * ψ x)) ∂μ ≤ exp (|ε| * C) := by
    have := integral_mono (μ := μ) (int_one mψ hC ε) (integrable_const (exp (|ε| * C))) fun x =>
      exp_le_exp.mpr ((neg_le_abs _).trans (b x))
    simpa using this
  have low : exp (-(|ε| * C)) * ∫ x, g x ∂μ ≤ ∫ x, g x * exp (-(ε * ψ x)) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (ig.const_mul _) (int_exp ig mψ hC ε) fun x => ?_
    beta_reduce
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans (b x)))) (g0 x)
  have p : 0 < ∫ x, exp (-(ε * ψ x)) ∂μ := norm_pos mψ hC ε
  have i0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg g0
  rw [mean_eq, mul_div_assoc', le_div_iff₀ p]
  calc (∫ x, g x ∂μ) * ∫ x, exp (-(ε * ψ x)) ∂μ ≤ (∫ x, g x ∂μ) * exp (|ε| * C) := by gcongr
    _ = exp (2 * (|ε| * C)) * (exp (-(|ε| * C)) * ∫ x, g x ∂μ) := by
        rw [← mul_assoc, ← exp_add, mul_comm]; congr 2; ring
    _ ≤ _ := by gcongr

/-- `(E g)² ≤ E g²`. -/
theorem mean_sq_le {μ : Measure E} [IsProbabilityMeasure μ] {g : E → ℝ} (g2 : MemLp g 2 μ) : (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  have c := HypoBoch.center g2
  have n : 0 ≤ ∫ x, (g x - ∫ y, g y ∂μ) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  linarith

variable {L ψ f w : E → ℝ} {s : E → E} {a σ₁ : ℝ}

/-- **The error of a method with independent points.** Let `w` solve `Δw + s · ∇w = f - a`, and let the law `ν` of the points and the weight `F`
satisfy `E_ν ⟨F, ∇ψ⟩ = E_π ⟨∇w, ∇ψ⟩`. For every `c > 0` and `η > 0` the mean squared error of the method is at most `(σ₁² E_ν |F|² + η) / N` for
all `|ε| ≤ c / √N`, if `N` is large. -/
theorem design_limit (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) (σ0 : 0 < σ₁) {ν : Measure E}
    [IsProbabilityMeasure ν] {F : E → E} (mF : Measurable F) (F2 : MemLp F 2 ν) (cψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (sψ : HasCompactSupport ψ)
    (c1 : ContDiff ℝ 1 ψ) (hF : ∫ x, ⟪F x, gradient ψ x⟫ ∂ν = ∫ x, ⟪gradient ψ x, gradient w x⟫ ∂volume.tilted fun x => -L x) {c η : ℝ}
    (hc : 0 < c) (hη : 0 < η) : ∃ N₀ > 0, ∀ N : ℕ, N₀ ≤ N → ∀ ε : ℝ, |ε| ≤ c / √(N : ℝ) →
      (design ν (scores (T.smooth.of_le (by simp)) c1 σ0) mF a N).mse (scores (T.smooth.of_le (by simp)) c1 σ0) ε
        (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) ≤ ENNReal.ofReal ((σ₁ ^ 2 * (∫ x, ‖F x‖ ^ 2 ∂ν) + η) / N) := by
  have := T.prob
  obtain ⟨C, hC⟩ := sψ.exists_bound_of_continuous c1.continuous
  have mψ := c1.continuous.measurable
  obtain ⟨f2, ha⟩ := T.data hw e
  have hf := f2.integrable one_le_two
  obtain ⟨d, hd⟩ : ∃ d, d = ∫ x, ⟪F x, gradient ψ x⟫ ∂ν := ⟨_, rfl⟩
  -- the derivative of the mean
  have D : HasDerivAt (fun ε => ∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) d 0 := by
    have h := hasDerivAt_mean hf mψ hC 0
    rw [slope_zero hf mψ hC, T.cov_poisson (pos_compact cψ sψ) hw e, neg_neg, ← hF, ← hd] at h
    exact h.congr_of_eventuallyEq (.of_forall fun ε => by simp only [mean, tilt_tilt T.integrable])
  have D0 : ∫ x, f x ∂(volume.tilted fun x => -(L x + 0 * ψ x)) = a := by simpa using ha
  obtain ⟨θ, θ0, hθ⟩ : ∃ θ > 0, θ ^ 2 * c ^ 2 = η / 2 := by
    refine ⟨√(η / 2) / c, by positivity, ?_⟩
    rw [div_pow, sq_sqrt (by positivity)]; field_simp
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.mp ((hasDerivAt_iff_isLittleO.mp D).def θ0)
  -- the variance of the slope
  obtain ⟨K, hK⟩ := (sψ.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (c1.continuous_fderiv one_ne_zero)
  have h2 : MemLp (fun x => ⟪F x, gradient ψ x⟫) 2 ν := by
    refine F2.of_le_mul (c := K) ((mF.inner (continuous_gradient c1).measurable).aestronglyMeasurable) (.of_forall fun x => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm, norm_gradient]
    gcongr
    exact hK x
  obtain ⟨R, hR⟩ : ∃ R, R = ∫ x, (⟪F x, gradient ψ x⟫ - d) ^ 2 ∂ν := ⟨_, rfl⟩
  have R0 : 0 ≤ R := hR ▸ integral_nonneg fun x => sq_nonneg _
  have G0 : 0 ≤ ∫ x, ‖F x‖ ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  refine ⟨⌈(c / δ) ^ 2⌉₊ + ⌈2 * (c ^ 2 * R) / η⌉₊ + 1, by positivity, fun N hN ε hε => ?_⟩
  have N1 : (c / δ) ^ 2 < N := by
    have h := Nat.le_ceil ((c / δ) ^ 2)
    have : ((⌈(c / δ) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : ⌈(c / δ) ^ 2⌉₊ + 1 ≤ N)
    push_cast at this; linarith
  have N2 : 2 * (c ^ 2 * R) / η ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * (c ^ 2 * R) / η⌉₊ ≤ N))
  have Np : 0 < N := by omega
  have N0 : (0 : ℝ) < N := by exact_mod_cast Np
  have ε2 : ε ^ 2 ≤ c ^ 2 / N := by
    rw [← sq_abs]
    calc _ ≤ (c / √(N : ℝ)) ^ 2 := by gcongr
      _ = _ := by rw [div_pow, sq_sqrt N0.le]
  have small : |ε| < δ := by
    refine hε.trans_lt ?_
    rw [div_lt_iff₀ (sqrt_pos.mpr N0), ← div_lt_iff₀' δ0]
    exact (lt_sqrt (by positivity)).mpr N1
  -- the bias of the linear estimate
  have bias : (a + ε * d - ∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) ^ 2 ≤ η / 2 / N := by
    have h := hδ (y := ε) (by simpa using small)
    rw [D0, sub_zero, smul_eq_mul, norm_eq_abs, norm_eq_abs] at h
    have k : (a + ε * d - ∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) ^ 2 ≤ (θ * |ε|) ^ 2 := by
      refine sq_le_sq' ?_ ?_
      · linarith [le_abs_self ((∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) - a - ε * d)]
      · linarith [neg_abs_le ((∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) - a - ε * d)]
    refine k.trans ?_
    rw [mul_pow, sq_abs, ← hθ, mul_div_assoc]
    gcongr
  have var : ε ^ 2 * R / N ≤ η / 2 / N := by
    gcongr
    calc _ ≤ c ^ 2 / N * R := by gcongr
      _ ≤ η / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ N0]
        rw [div_le_iff₀ hη] at N2
        linarith
  have m := design_mse (O := scores (T.smooth.of_le (by simp)) c1 σ0) (σ₁ := σ₁) (fun _ _ => rfl) mF F2 h2 a Np ε
    (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x))
  refine m.le.trans (ENNReal.ofReal_le_ofReal ?_)
  change (a + ε * (∫ x, ⟪F x, gradient ψ x⟫ ∂ν) - ∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) ^ 2 +
    (ε ^ 2 * (∫ x, (⟪F x, gradient ψ x⟫ - ∫ x, ⟪F x, gradient ψ x⟫ ∂ν) ^ 2 ∂ν) + σ₁ ^ 2 * ∫ x, ‖F x‖ ^ 2 ∂ν) / N ≤ _
  rw [← hd, ← hR, add_div, add_div]
  have : η / 2 / (N : ℝ) + η / 2 / N = η / N := by ring
  linarith

/-- The sum of `g` over the points of the method with independent points. -/
theorem design_used {ν : Measure E} [IsProbabilityMeasure ν] {O : Family E} {F : E → E} (mF : Measurable F) (m₀ : ℝ) (N : ℕ) {g : E → ℝ}
    (g0 : ∀ x, 0 ≤ g x) (ε : ℝ) (ω : (ℕ → E) × (ℕ → E)) :
    (design ν O mF m₀ N).used O g ε ω = ENNReal.ofReal (∑ k ∈ range N, g (ω.1 k)) := by
  have a : ∀ k, (design ν O mF m₀ N).ask O ε k ω = (ω.1 k, if k < N then 1 else 0) := fun _ => rfl
  change ∑' k, (((design ν O mF m₀ N).ask O ε k ω).2 : ℝ≥0∞) * ENNReal.ofReal (g ((design ν O mF m₀ N).ask O ε k ω).1) = _
  rw [tsum_eq_sum (s := range N) fun k hk => by rw [a, if_neg (by simpa using hk)]; simp, ENNReal.ofReal_sum_of_nonneg fun k _ => g0 _]
  refine sum_congr rfl fun k hk => ?_
  rw [a, if_pos (mem_range.mp hk)]; simp

/-- The variance of the average of `g` over `N` independent points. -/
theorem average_var {ν : Measure E} [IsProbabilityMeasure ν] {g : E → ℝ} (mg : Measurable g) (g2 : MemLp g 2 ν) {N : ℕ} (N0 : (0 : ℝ) < N) :
    ∫⁻ ω : (ℕ → E) × (ℕ → E), ENNReal.ofReal (((∑ k ∈ range N, g (ω.1 k)) / N - ∫ x, g x ∂ν) ^ 2) ∂(draws ν).prod (draws (stdGaussian E)) =
      ENNReal.ofReal ((∫ x, (g x - ∫ y, g y ∂ν) ^ 2 ∂ν) / N) := by
  obtain ⟨G, hG⟩ : ∃ G, G = ∫ x, g x ∂ν := ⟨_, rfl⟩
  rw [← hG]
  have e : ∀ ζ : ℕ → E, (∑ k ∈ range N, g (ζ k)) / N - G = 0 + ∑ k ∈ range N, (g (ζ k) - G) / N := fun ζ => by
    rw [← sum_div, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; field_simp; ring
  have m1 : Measurable fun ζ : ℕ → E => ∑ k ∈ range N, (g (ζ k) - G) / N := Finset.measurable_fun_sum _ fun k _ => by fun_prop
  have h2 : MemLp (fun x => (g x - G) / N) 2 ν := by
    simpa only [div_eq_mul_inv, Pi.sub_apply] using (g2.sub (memLp_const G)).mul_const ((N : ℝ)⁻¹)
  simp only [e]
  rw [lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [sum_sq (h := fun _ x => (g x - G) / N) (fun _ => by fun_prop) (fun _ => h2) (fun _ => by
    rw [integral_div, integral_sub (g2.integrable one_le_two) (integrable_const G), ← hG]; simp) 0 N]
  congr 1
  simp only [div_pow, integral_div, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- **Independent points satisfy the condition of the information bound.** Let `g ≥ 0` be square integrable under `ν` with positive mean. For
every large `N` the sum of `g` over `N` independent points with the law `ν` exceeds `(1 + κ) N E_ν g` with probability at most `p`. -/
theorem design_typical {ν : Measure E} [IsProbabilityMeasure ν] {O : Family E} {F : E → E} (mF : Measurable F) (m₀ : ℝ) {g : E → ℝ}
    (mg : Measurable g) (g0 : ∀ x, 0 ≤ g x) (g2 : MemLp g 2 ν) (G0 : 0 < ∫ x, g x ∂ν) {κ p : ℝ} (hκ : 0 < κ) (hp : 0 < p) :
    ∃ N₀ > 0, ∀ N : ℕ, N₀ ≤ N → (design ν O mF m₀ N).P {ω | ENNReal.ofReal ((1 + κ) * (N * ∫ x, g x ∂ν)) <
      (design ν O mF m₀ N).used O g 0 ω} ≤ ENNReal.ofReal p := by
  obtain ⟨W, hW⟩ : ∃ W, W = ∫ x, (g x - ∫ y, g y ∂ν) ^ 2 ∂ν := ⟨_, rfl⟩
  have a0 : 0 < p * (κ * ∫ x, g x ∂ν) ^ 2 := by positivity
  refine ⟨⌈W / (p * (κ * ∫ x, g x ∂ν) ^ 2)⌉₊ + 1, by positivity, fun N hN => ?_⟩
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have N1 : W / N ≤ p * (κ * ∫ x, g x ∂ν) ^ 2 := by
    rw [div_le_iff₀ N0, ← div_le_iff₀' a0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈W / (p * (κ * ∫ x, g x ∂ν) ^ 2)⌉₊ ≤ N))
  have b : ∀ ω : (ℕ → E) × (ℕ → E), ((design ν O mF m₀ N).used O g 0 ω / ENNReal.ofReal N - ENNReal.ofReal (∫ x, g x ∂ν)) ^ 2 ≤
      ENNReal.ofReal (((∑ k ∈ range N, g (ω.1 k)) / N - ∫ x, g x ∂ν) ^ 2) := fun ω => by
    rw [design_used mF m₀ N g0, ← ENNReal.ofReal_div_of_pos N0, ← ENNReal.ofReal_sub _ G0.le]
    rcases le_total 0 ((∑ k ∈ range N, g (ω.1 k)) / N - ∫ x, g x ∂ν) with h | h
    · rw [ENNReal.ofReal_pow h]
    · rw [ENNReal.ofReal_of_nonpos h]; simp
  have k : ∫⁻ ω : (ℕ → E) × (ℕ → E), ((design ν O mF m₀ N).used O g 0 ω / ENNReal.ofReal N - ENNReal.ofReal (∫ x, g x ∂ν)) ^ 2
      ∂(draws ν).prod (draws (stdGaussian E)) ≤ ENNReal.ofReal (p * (κ * ∫ x, g x ∂ν) ^ 2) := by
    refine (lintegral_mono b).trans ?_
    rw [average_var mg g2 N0, ← hW]
    exact ENNReal.ofReal_le_ofReal N1
  exact (design ν O mF m₀ N).used_markov O mg N0 G0 hκ k

/-- **The information bound is attained.** Let `ψ` be smooth with compact support, `c > 0` and `η > 0`. For every large `N` there is a method that
spends `N` data at independent points with the law `π` and has a mean squared error of at most `(σ₁² E_π |∇w|² + η) / N` for all `|ε| ≤ c / √N`. It
satisfies the conditions of `information_bound` and of `information_bound_typical` on the points with `κ = η`. -/
theorem attained (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) (σ0 : 0 < σ₁) (cψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (sψ : HasCompactSupport ψ) (c1 : ContDiff ℝ 1 ψ) {c η p : ℝ} (hc : 0 < c) (hη : 0 < η) (hp : 0 < p)
    (J0 : 0 < ∫ x, info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ x ∂volume.tilted fun x => -L x) :
    ∃ N₀ > 0, ∀ N : ℕ, N₀ ≤ N → ∃ M : Method.{u, u} E,
      M.P {ω | ENNReal.ofReal ((1 + η) * (N * ∫ x, info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ x ∂volume.tilted fun x => -L x)) <
        M.used (scores (T.smooth.of_le (by simp)) c1 σ0) (info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ) 0 ω} ≤ ENNReal.ofReal p ∧
      ∀ ε : ℝ, |ε| ≤ c / √(N : ℝ) →
      M.spent (scores (T.smooth.of_le (by simp)) c1 σ0) (fun _ => 1) ε = N ∧
      M.spent (scores (T.smooth.of_le (by simp)) c1 σ0) (info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ) ε ≤
        ENNReal.ofReal ((1 + η) * (N * ∫ x, info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ x ∂volume.tilted fun x => -(L x + ε * ψ x))) ∧
      M.mse (scores (T.smooth.of_le (by simp)) c1 σ0) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) ≤
        ENNReal.ofReal ((σ₁ ^ 2 * (∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -L x) + η) / N) := by
  have := T.prob
  have mw : Measurable (gradient w) := (continuous_gradient (hw.smooth.of_le (by simp))).measurable
  obtain ⟨C, hC⟩ := sψ.exists_bound_of_continuous c1.continuous
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨g, hg⟩ : ∃ g, g = info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ := ⟨_, rfl⟩
  have g0 : ∀ x, 0 ≤ g x := fun x => by rw [hg]; exact sq_nonneg _
  have ig : Integrable g (volume.tilted fun x => -L x) := hg ▸ int_info c1 sψ continuous_const (fun _ => isUnit_iso σ0) _
  have mg : Measurable g := by
    rw [show g = fun x => σ₁⁻¹ ^ 2 * ‖gradient ψ x‖ ^ 2 from funext fun x => by rw [hg, info_iso σ0]]
    exact (((continuous_gradient c1).norm.pow 2).const_mul _).measurable
  obtain ⟨N₀, n0, h⟩ := design_limit T hw e σ0 mw (T.mem_gradient hw) cψ sψ c1
    (integral_congr_ae (.of_forall fun x => real_inner_comm _ _)) hc hη
  have l0 : 0 < log (1 + η) := log_pos (by linarith)
  rw [← hg] at J0 ⊢
  have g2 : MemLp g 2 (volume.tilted fun x => -L x) := by
    obtain ⟨K, hK⟩ := (sψ.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (c1.continuous_fderiv one_ne_zero)
    refine MemLp.of_bound mg.aestronglyMeasurable (σ₁⁻¹ ^ 2 * K ^ 2) (.of_forall fun x => ?_)
    rw [norm_of_nonneg (g0 x), hg, info_iso σ0, norm_gradient]
    have := hK x
    gcongr
  obtain ⟨N₁, n1, h1⟩ := design_typical (O := scores (T.smooth.of_le (by simp)) c1 σ0) mw a mg g0 g2 J0 hη hp
  refine ⟨N₀ + N₁ + ⌈(2 * (c * C) / log (1 + η)) ^ 2⌉₊, by positivity, fun N hN =>
    ⟨design (volume.tilted fun x => -L x) (scores (T.smooth.of_le (by simp)) c1 σ0) mw a N, h1 N (by omega),
      fun ε hε => ⟨?_, ?_, h N (by omega) ε hε⟩⟩⟩
  · rw [design_spent mw a N measurable_const (fun _ => zero_le_one) (integrable_const _)]; simp
  · rw [design_spent mw a N mg g0 ig]
    refine ENNReal.ofReal_le_ofReal ?_
    have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have N1 : (2 * (c * C) / log (1 + η)) ^ 2 ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(2 * (c * C) / log (1 + η)) ^ 2⌉₊ ≤ N))
    have k : 2 * (|ε| * C) ≤ log (1 + η) := by
      have h1 := le_sqrt_of_sq_le N1
      rw [div_le_iff₀ l0] at h1
      calc 2 * (|ε| * C) ≤ 2 * (c / √(N : ℝ) * C) := by gcongr
        _ = 2 * (c * C) / √(N : ℝ) := by ring
        _ ≤ _ := by rw [div_le_iff₀ (sqrt_pos.mpr N0)]; linarith
    have m := mean_ge ig g0 c1.continuous.measurable hC ε
    simp only [mean, tilt_tilt T.integrable] at m
    have p : 0 ≤ ∫ x, g x ∂volume.tilted fun x => -(L x + ε * ψ x) := integral_nonneg g0
    have q : exp (2 * (|ε| * C)) ≤ 1 + η := (exp_le_exp.mpr k).trans_eq (exp_log (by linarith))
    calc _ ≤ (N : ℝ) * ((1 + η) * ∫ x, g x ∂volume.tilted fun x => -(L x + ε * ψ x)) := by
          gcongr
          exact m.trans (mul_le_mul_of_nonneg_right q p)
      _ = _ := by ring

/-- **The information bound is sharp, and its hypotheses can hold.** For a target of class (b) and errors with covariance `σ₁² I`, let `v` be
below the value `V = σ₁² E_π |∇w|²` of the bound, and let `η > 0`. There are a perturbation `ψ`, `c > 0`, `p > 0` and `N₀` such that for every `N ≥ N₀`
some method with `N` data satisfies the hypothesis of `information_bound_typical` with `κ = η`, has a mean squared error of at least
`v / ((1 + η) N)` for some `|ε| ≤ c / √N`, and of at most `(V + η) / N` for all of them. -/
theorem sharp (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) (σ0 : 0 < σ₁) {v η : ℝ} (hη : 0 < η)
    (hv : v < σ₁ ^ 2 * ∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -L x) (v0 : 0 ≤ v) :
    ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ ∃ cψ : ContDiff ℝ 1 ψ, ∃ c > 0, ∃ p > 0, ∃ N₀ > 0, ∀ N : ℕ, N₀ ≤ N →
      ∃ M : Method.{u, u} E,
      M.P {ω | ENNReal.ofReal ((1 + η) * (N * ∫ x, info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ x ∂volume.tilted fun x => -L x)) <
        M.used (scores (T.smooth.of_le (by simp)) cψ σ0) (info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ) 0 ω} ≤ ENNReal.ofReal p ∧
      (∀ ε : ℝ, |ε| ≤ c / √(N : ℝ) →
        M.mse (scores (T.smooth.of_le (by simp)) cψ σ0) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) ≤
          ENNReal.ofReal ((σ₁ ^ 2 * (∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -L x) + η) / N)) ∧
      ∃ ε : ℝ, |ε| ≤ c / √(N : ℝ) ∧ ENNReal.ofReal (v / ((1 + η) * N)) ≤
        M.mse (scores (T.smooth.of_le (by simp)) cψ σ0) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) := by
  have := T.prob
  obtain ⟨ψ, cψ, sψ, J0, c1, c, c0, p, p0, n₀, n0, low⟩ := information_bound_typical (T.smooth.of_le (by simp)) T.integrable
    ((T.data hw e).1.integrable one_le_two) (A := fun _ => σ₁ • (1 : E →L[ℝ] E)) continuous_const (fun _ => isUnit_iso σ0) (v := v) (by
      rw [T.V_iso hw e σ0]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg v0).mpr hv) hη.le
  obtain ⟨N₀, m0, up⟩ := attained T hw e σ0 cψ sψ c1 c0 hη p0 J0
  refine ⟨ψ, cψ, sψ, c1, c, c0, p, p0, N₀ + ⌈n₀⌉₊, by positivity, fun N hN => ?_⟩
  obtain ⟨M, h1, h2⟩ := up N (by omega)
  exact ⟨M, h1, fun ε hε => (h2 ε hε).2.2,
    low N ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈n₀⌉₊ ≤ N))) η hη.le le_rfl M h1⟩

/-- **Points that are chosen for `f` can do better.** Let `E_π |∇w| > 0`, and let the points have the density `|∇w| / E_π |∇w|` with respect to `π`.
There is a weight `F`, which does not depend on `ψ` and `N`, with which the mean squared error is at most `(σ₁² (E_π |∇w|)² + η) / N` for all
`|ε| ≤ c / √N` and all large `N`. -/
theorem better (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) (σ0 : 0 < σ₁)
    (D0 : 0 < ∫ x, ‖gradient w x‖ ∂volume.tilted fun x => -L x) :
    ∃ ν : Measure E, ν = ((volume.tilted fun x => -L x).withDensity fun x =>
      ENNReal.ofReal (‖gradient w x‖ / ∫ y, ‖gradient w y‖ ∂volume.tilted fun x => -L x)) ∧
      ∃ _ : IsProbabilityMeasure ν, ∃ F : E → E, ∃ mF : Measurable F, ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      HasCompactSupport ψ → ∀ c1 : ContDiff ℝ 1 ψ, ∀ c > 0, ∀ η > 0, ∃ N₀ > 0, ∀ N : ℕ, N₀ ≤ N → ∀ ε : ℝ, |ε| ≤ c / √(N : ℝ) →
      (design ν (scores (T.smooth.of_le (by simp)) c1 σ0) mF a N).mse (scores (T.smooth.of_le (by simp)) c1 σ0) ε
        (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) ≤
          ENNReal.ofReal ((σ₁ ^ 2 * (∫ x, ‖gradient w x‖ ∂volume.tilted fun x => -L x) ^ 2 + η) / N) := by
  have := T.prob
  have cw := continuous_gradient (hw.smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ _))
  have mw : Measurable (gradient w) := cw.measurable
  have iw : Integrable (fun x => ‖gradient w x‖) (volume.tilted fun x => -L x) := ((T.mem_gradient hw).integrable one_le_two).norm
  obtain ⟨D, hD⟩ : ∃ D, D = ∫ x, ‖gradient w x‖ ∂volume.tilted fun x => -L x := ⟨_, rfl⟩
  rw [← hD] at D0 ⊢
  have md : Measurable fun x => ENNReal.ofReal (‖gradient w x‖ / D) := (mw.norm.div_const D).ennreal_ofReal
  have cv : ∀ {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : E → G),
      ∫ x, g x ∂(volume.tilted fun x => -L x).withDensity (fun x => ENNReal.ofReal (‖gradient w x‖ / D)) =
        ∫ x, (‖gradient w x‖ / D) • g x ∂volume.tilted fun x => -L x := fun g => by
    rw [integral_withDensity_eq_integral_toReal_smul md (.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) D0.le)]
  have pν : IsProbabilityMeasure ((volume.tilted fun x => -L x).withDensity fun x => ENNReal.ofReal (‖gradient w x‖ / D)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ .univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (iw.div_const D) (.of_forall fun x => div_nonneg (norm_nonneg _) D0.le), integral_div, ← hD,
      div_self D0.ne', ENNReal.ofReal_one]
  have mF : Measurable fun x => (D * ‖gradient w x‖⁻¹) • gradient w x := (mw.norm.inv.const_mul D).smul mw
  have nF : ∀ x, ‖(D * ‖gradient w x‖⁻¹) • gradient w x‖ ≤ D := fun x => by
    rw [norm_smul, norm_mul, norm_inv, norm_norm, norm_of_nonneg D0.le, mul_assoc]
    exact mul_le_of_le_one_right D0.le inv_mul_le_one
  refine ⟨_, rfl, pν, fun x => (D * ‖gradient w x‖⁻¹) • gradient w x, mF, fun ψ cψ sψ c1 c hc η hη => ?_⟩
  have F2 := MemLp.of_bound (p := 2) (μ := (volume.tilted fun x => -L x).withDensity fun x => ENNReal.ofReal (‖gradient w x‖ / D))
    mF.aestronglyMeasurable D (.of_forall nF)
  obtain ⟨N₀, n0, h⟩ := design_limit T hw e σ0 mF F2 cψ sψ c1 (by
    rw [cv]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [real_inner_smul_left, smul_eq_mul]
    rcases eq_or_ne (gradient w x) 0 with z | z
    · simp [z]
    · have := norm_ne_zero_iff.mpr z
      rw [real_inner_comm]
      field_simp) hc hη
  refine ⟨N₀, n0, fun N hN ε hε => (h N hN ε hε).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have q : ∫ x, ‖(D * ‖gradient w x‖⁻¹) • gradient w x‖ ^ 2 ∂((volume.tilted fun x => -L x).withDensity fun x =>
      ENNReal.ofReal (‖gradient w x‖ / D)) = D ^ 2 := by
    rw [cv]
    have : ∀ x, (‖gradient w x‖ / D) • ‖(D * ‖gradient w x‖⁻¹) • gradient w x‖ ^ 2 = D * ‖gradient w x‖ := fun x => by
      rcases eq_or_ne (gradient w x) 0 with z | z
      · simp [z]
      · have := norm_ne_zero_iff.mpr z
        have := D0.ne'
        rw [norm_smul, norm_mul, norm_inv, norm_norm, norm_of_nonneg D0.le, smul_eq_mul]
        field_simp
    simp only [this]
    rw [integral_const_mul, ← hD, sq]
  rw [q]

end RTS.InfoSharp
