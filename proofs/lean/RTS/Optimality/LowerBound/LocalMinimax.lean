import RTS.Optimality.LowerBound.WholeRunBound

/-!
# The local minimax bound for one direction (paper: `thm:info`)

* `Method.finite`: the van Trees inequality with the prior density `cos² (π ε / (2 δ)) / δ` on `[-δ, δ]`, whose Fisher information is
  `π² / δ²`. If the mean squared error is at most `V` and the mean information at most `I` for `|ε| ≤ δ`, then
  `(∫ m' p)² ≤ V (I + π² / δ²)`.
* `minimax`: for `|ε| ≤ c / √n` and `n` large, the worst mean squared error of every method whose mean information is at most
  `(1 + κ) n G` is at least `r / (1 + κ) · m'(0)² / (G n)`, for every `r < 1`. The numbers `c` and `n₀` do not depend on the method.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoOracle

/-! ### The prior -/

/-- The prior density `cos² (π ε / (2 δ)) / δ` on `[-δ, δ]`. -/
noncomputable def prior (δ ε : ℝ) : ℝ := cos (π * ε / (2 * δ)) ^ 2 / δ

theorem prior_nonneg {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) : 0 ≤ prior δ ε := by unfold prior; positivity

theorem prior_continuous (δ : ℝ) : Continuous (prior δ) := by unfold prior; fun_prop

theorem root {δ : ℝ} (hδ : 0 < δ) :
    Root δ (fun ε => cos (π * ε / (2 * δ)) / √δ) fun ε => -(sin (π * ε / (2 * δ)) * (π / (2 * δ))) / √δ where
  d ε := by
    have h : HasDerivAt (fun ε : ℝ => π * ε / (2 * δ)) (π / (2 * δ)) ε := by
      have := ((hasDerivAt_id ε).const_mul π).div_const (2 * δ)
      simpa using this
    refine (h.cos.div_const _).congr_deriv ?_
    ring
  c := by fun_prop
  left := by
    beta_reduce
    rw [show π * -δ / (2 * δ) = -(π / 2) by field_simp, cos_neg, cos_pi_div_two, zero_div]
  right := by
    beta_reduce
    rw [show π * δ / (2 * δ) = π / 2 by field_simp, cos_pi_div_two, zero_div]

theorem root_sq {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) : (cos (π * ε / (2 * δ)) / √δ) ^ 2 = prior δ ε := by
  rw [div_pow, sq_sqrt hδ.le, prior]

theorem prior_one {δ : ℝ} (hδ : 0 < δ) : ∫ ε in Set.Icc (-δ) δ, prior δ ε = 1 := by
  have h : ∀ ε, HasDerivAt (fun ε => (ε + δ / π * sin (π * ε / δ)) / (2 * δ)) (prior δ ε) ε := fun ε => by
    have h1 : HasDerivAt (fun ε : ℝ => π * ε / δ) (π / δ) ε := by
      have := ((hasDerivAt_id ε).const_mul π).div_const δ
      simpa using this
    refine (((hasDerivAt_id ε).add (h1.sin.const_mul (δ / π))).div_const (2 * δ)).congr_deriv ?_
    rw [prior, cos_sq, show 2 * (π * ε / (2 * δ)) = π * ε / δ by field_simp]
    have := pi_pos.ne'
    field_simp
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -δ) (b := δ) (fun ε _ => h ε)
    ((prior_continuous δ).intervalIntegrable _ _)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), k,
    show π * δ / δ = π by field_simp, show π * -δ / δ = -π by field_simp, sin_neg, sin_pi]
  field_simp; ring

theorem root_info {δ : ℝ} (hδ : 0 < δ) :
    ∫ ε in Set.Icc (-δ) δ, (2 * (-(sin (π * ε / (2 * δ)) * (π / (2 * δ))) / √δ)) ^ 2 = π ^ 2 / δ ^ 2 := by
  have e : ∀ ε, (2 * (-(sin (π * ε / (2 * δ)) * (π / (2 * δ))) / √δ)) ^ 2 = π ^ 2 / δ ^ 2 * (1 / δ - prior δ ε) := fun ε => by
    rw [prior, cos_sq', mul_pow, div_pow, neg_sq, mul_pow, sq_sqrt hδ.le]
    field_simp; ring
  simp only [e]
  rw [integral_const_mul, integral_sub (integrable_const _) (prior_continuous δ).continuousOn.integrableOn_Icc, prior_one hδ]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter, volume_real_Icc, smul_eq_mul]
  rw [max_eq_left (by linarith)]
  field_simp; ring

/-- A mean with respect to the prior is close to a number if all values are. -/
theorem prior_close {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} (cf : Continuous f) {d η : ℝ} (h : ∀ ε, |ε| ≤ δ → |f ε - d| ≤ η) :
    |(∫ ε in Set.Icc (-δ) δ, f ε * prior δ ε) - d| ≤ η := by
  have cp := prior_continuous δ
  have i1 : IntegrableOn (fun ε => f ε * prior δ ε) (Set.Icc (-δ) δ) := (cf.mul cp).continuousOn.integrableOn_Icc
  have i2 : IntegrableOn (fun ε => d * prior δ ε) (Set.Icc (-δ) δ) := (continuous_const.mul cp).continuousOn.integrableOn_Icc
  have i3 : IntegrableOn (fun ε => η * prior δ ε) (Set.Icc (-δ) δ) := (continuous_const.mul cp).continuousOn.integrableOn_Icc
  have e : (∫ ε in Set.Icc (-δ) δ, f ε * prior δ ε) - d = ∫ ε in Set.Icc (-δ) δ, (f ε - d) * prior δ ε := by
    simp only [sub_mul]
    rw [integral_sub i1 i2, integral_const_mul, prior_one hδ, mul_one]
  rw [e, ← norm_eq_abs]
  calc _ ≤ ∫ ε in Set.Icc (-δ) δ, η * prior δ ε := by
        refine norm_integral_le_of_norm_le i3 ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun ε hε => ?_))
        rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (prior_nonneg hδ ε)]
        exact mul_le_mul_of_nonneg_right (h ε (abs_le.mpr hε)) (prior_nonneg hδ ε)
    _ = η := by rw [integral_const_mul, prior_one hδ, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Method
variable (M : Method E) (O : Family E)

omit [BorelSpace E] in
/-- If `g ≤ G`, then the mean of `∑ b_k g(x_k)` is at most `G` times the mean number of datum-gradients. -/
theorem spent_le {g : E → ℝ} {G : ℝ} (hg : ∀ x, g x ≤ G) {ε n : ℝ} (n0 : 0 ≤ n)
    (h : M.spent O (fun _ => 1) ε ≤ ENNReal.ofReal n) (mk : ∀ k, Measurable fun ω => M.ask O ε k ω) :
    M.spent O g ε ≤ ENNReal.ofReal (n * G) := by
  rw [ENNReal.ofReal_mul n0]
  refine le_trans ?_ (mul_le_mul' h le_rfl)
  rw [spent, spent, ← lintegral_mul_const _ (Measurable.tsum fun k => by have := mk k; fun_prop)]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [ENNReal.ofReal_one, mul_one]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hg _))

/-- **The bound at a fixed number of data.** Let `m` be the number to be estimated, as a function of the parameter. If the mean squared
error is at most `V` and the mean information of the answers is at most `I` for all `|ε| ≤ δ`, then
`(∫ m' p)² ≤ V (I + π² / δ²)`, where `p` is the prior density `cos² (π ε / (2 δ)) / δ`. -/
theorem finite {δ : ℝ} (hδ : 0 < δ) {m m' : ℝ → ℝ} (hm : ∀ ε, HasDerivAt m (m' ε) ε) (cm : Continuous m') {V I : ℝ} (V0 : 0 ≤ V)
    (I0 : 0 ≤ I) (hV : ∀ ε, |ε| ≤ δ → M.mse O ε (m ε) ≤ ENNReal.ofReal V)
    (hI : ∀ ε, |ε| ≤ δ → M.spent O (fun x => ‖O.u x‖ ^ 2) ε ≤ ENNReal.ofReal I) :
    (∫ ε in Set.Icc (-δ) δ, m' ε * prior δ ε) ^ 2 ≤ V * (I + π ^ 2 / δ ^ 2) := by
  have cp := prior_continuous δ
  have hr := root hδ
  have p1 : ∫⁻ ε in Set.Icc (-δ) δ, ENNReal.ofReal (prior δ ε) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal cp.continuousOn.integrableOn_Icc (.of_forall (prior_nonneg hδ)), prior_one hδ,
      ENNReal.ofReal_one]
  have p2 : ∫⁻ ε in Set.Icc (-δ) δ, ENNReal.ofReal ((2 * (-(sin (π * ε / (2 * δ)) * (π / (2 * δ))) / √δ)) ^ 2) =
      ENNReal.ofReal (π ^ 2 / δ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun ε => sq_nonneg _), root_info hδ]
    exact ((continuous_const.mul hr.c).pow 2).continuousOn.integrableOn_Icc
  have k2 : ∫⁻ ε in Set.Icc (-δ) δ, (ENNReal.ofReal ((2 * (-(sin (π * ε / (2 * δ)) * (π / (2 * δ))) / √δ)) ^ 2) +
      ENNReal.ofReal ((cos (π * ε / (2 * δ)) / √δ) ^ 2) * M.spent O (fun x => ‖O.u x‖ ^ 2) ε) ≤
      ENNReal.ofReal (I + π ^ 2 / δ ^ 2) := by
    calc _ ≤ ∫⁻ ε in Set.Icc (-δ) δ, (ENNReal.ofReal ((2 * (-(sin (π * ε / (2 * δ)) * (π / (2 * δ))) / √δ)) ^ 2) +
          ENNReal.ofReal (prior δ ε) * ENNReal.ofReal I) := by
          refine setLIntegral_mono' measurableSet_Icc fun ε hε => ?_
          rw [root_sq hδ]
          exact add_le_add le_rfl (mul_le_mul' le_rfl (hI ε (abs_le.mpr hε)))
      _ = _ := by
          rw [lintegral_add_left (by have := hr.c.measurable; fun_prop), p2,
            lintegral_mul_const _ cp.measurable.ennreal_ofReal, p1, one_mul, ← ENNReal.ofReal_add (by positivity) I0, add_comm]
  have h := M.bayes O hδ.le hr hm cm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top k2)
  have k1 : ∫⁻ ε in Set.Icc (-δ) δ, ENNReal.ofReal ((cos (π * ε / (2 * δ)) / √δ) ^ 2) * M.mse O ε (m ε) ≤ ENNReal.ofReal V := by
    calc _ ≤ ∫⁻ ε in Set.Icc (-δ) δ, ENNReal.ofReal (prior δ ε) * ENNReal.ofReal V := by
          refine setLIntegral_mono' measurableSet_Icc fun ε hε => ?_
          rw [root_sq hδ]
          exact mul_le_mul' le_rfl (hV ε (abs_le.mpr hε))
      _ = _ := by rw [lintegral_mul_const _ cp.measurable.ennreal_ofReal, p1, one_mul]
  simp only [root_sq hδ] at h k1
  have h2 := h.trans (mul_le_mul' k1 (by simpa only [root_sq hδ] using k2))
  rw [enorm_sq, ← ENNReal.ofReal_mul V0] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2

end Method

/-- **The local minimax bound for one direction.** Let `m` be the number to be estimated, as a function of the parameter `ε`, with a
continuous derivative `m'`, and let `r < 1`. There are `c` and `n₀` such that the following holds for every `n ≥ n₀`, every `κ ≥ 0` and
every method. If the mean information of the answers is at most `(1 + κ) n G` for `|ε| ≤ c / √n`, then the mean squared error is at
least `r / (1 + κ) · m'(0)² / G / n` for some `ε` with `|ε| ≤ c / √n`. -/
theorem minimax.{w} (O : Family E) {m m' : ℝ → ℝ} (hm : ∀ ε, HasDerivAt m (m' ε) ε) (cm : Continuous m') {G : ℝ} (hG : 0 < G) {r : ℝ}
    (hr : r < 1) : ∃ c > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ κ : ℝ, 0 ≤ κ → ∀ M : Method.{_, w} E,
      (∀ ε, |ε| ≤ c / √n → M.spent O (fun x => ‖O.u x‖ ^ 2) ε ≤ ENNReal.ofReal ((1 + κ) * (n * G))) →
      ∃ ε, |ε| ≤ c / √n ∧ ENNReal.ofReal (r / (1 + κ) * (m' 0 ^ 2 / G) / n) ≤ M.mse O ε (m ε) := by
  rcases le_or_gt r 0 with r0 | r0
  · refine ⟨1, one_pos, 1, one_pos, fun n hn κ hκ M _ => ⟨0, by rw [abs_zero]; positivity, ?_⟩⟩
    have n0 : 0 < n := by linarith
    rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · have : 0 ≤ m' 0 ^ 2 / G := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg r0 (by linarith)) this)
        n0.le
  rcases eq_or_ne (m' 0) 0 with d0 | d0
  · refine ⟨1, one_pos, 1, one_pos, fun n hn κ hκ M _ => ⟨0, by rw [abs_zero]; positivity, ?_⟩⟩
    rw [d0]; simp
  have D0 : 0 < |m' 0| := abs_pos.mpr d0
  -- the share `s²` with `r < s² < 1` and the constant `c`
  obtain ⟨s, hs1, hs2⟩ : ∃ s, √r < s ∧ s < 1 := exists_between (by rw [sqrt_lt' one_pos]; simpa using hr)
  have s0 : 0 < s := (sqrt_nonneg r).trans_lt hs1
  have rs : r < s ^ 2 := (sqrt_lt' s0).mp hs1
  obtain ⟨c, c0, hc⟩ : ∃ c > 0, r * (1 + π ^ 2 / (c ^ 2 * G)) < s ^ 2 := by
    have t : Tendsto (fun c : ℝ => r * (1 + π ^ 2 / (c ^ 2 * G))) atTop (𝓝 (r * (1 + 0))) := by
      refine (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)).const_mul r
      exact (tendsto_pow_atTop (two_ne_zero)).atTop_mul_const hG
    rw [add_zero, mul_one] at t
    obtain ⟨c, h1, h2⟩ := ((t.eventually (gt_mem_nhds rs)).and (eventually_gt_atTop 0)).exists
    exact ⟨c, h2, h1⟩
  -- the derivative is almost constant near zero
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ > 0, ∀ ε, |ε| < ρ → |m' ε - m' 0| < (1 - s) * |m' 0| := by
    have := Metric.continuousAt_iff.mp (cm.continuousAt (x := 0)) ((1 - s) * |m' 0|) (mul_pos (by linarith) D0)
    simpa [Real.dist_eq] using this
  refine ⟨c, c0, (c / ρ) ^ 2 + 1, by positivity, fun n hn κ hκ M hM => ?_⟩
  have n0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have sn : 0 < √n := sqrt_pos.mpr n0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = c / √n := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δρ : δ < ρ := by
    have : c / ρ < √n := by
      rw [lt_sqrt (by positivity)]; linarith
    rw [hδ, div_lt_iff₀ sn]
    rw [div_lt_iff₀ ρ0] at this; linarith
  rw [← hδ] at hM ⊢
  by_contra! con
  obtain ⟨V, hV⟩ : ∃ V, V = r / (1 + κ) * (m' 0 ^ 2 / G) / n := ⟨_, rfl⟩
  have k0 : 0 < 1 + κ := by linarith
  have V0 : 0 ≤ V := by rw [hV]; positivity
  have h := M.finite O δ0 hm cm V0 (I := (1 + κ) * (n * G)) (by positivity) (fun ε hε => by rw [hV]; exact (con ε hε).le) hM
  have a := prior_close δ0 cm (d := m' 0) (η := (1 - s) * |m' 0|) fun ε hε => (hρ ε (hε.trans_lt δρ)).le
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ ε in Set.Icc (-δ) δ, m' ε * prior δ ε := ⟨_, rfl⟩
  rw [← hA] at h a
  have low : s * |m' 0| ≤ |A| := by
    have := abs_sub_abs_le_abs_sub (m' 0) A
    rw [abs_sub_comm] at this; linarith
  have low2 : s ^ 2 * m' 0 ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs (m' 0), ← mul_pow, ← sq_abs A]; gcongr
  have up : V * ((1 + κ) * (n * G) + π ^ 2 / δ ^ 2) ≤ r * (1 + π ^ 2 / (c ^ 2 * G)) * m' 0 ^ 2 := by
    have e : V * ((1 + κ) * (n * G) + π ^ 2 / δ ^ 2) = r * (1 + π ^ 2 / (c ^ 2 * G) / (1 + κ)) * m' 0 ^ 2 := by
      rw [hV, hδ, div_pow, sq_sqrt n0.le]
      field_simp
    rw [e]
    have : π ^ 2 / (c ^ 2 * G) / (1 + κ) ≤ π ^ 2 / (c ^ 2 * G) := div_le_self (by positivity) (by linarith)
    gcongr
  have p : 0 < m' 0 ^ 2 := by positivity
  nlinarith

end RTS.InfoOracle
