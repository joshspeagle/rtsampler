import RTS.Optimality.LowerBound.InformationBudget
import RTS.Optimality.LowerBound.BoundEveryTarget

/-!
# The information bound with a condition at the target itself (paper: `thm:info`)

In `InfoMain.information_bound` the points of a method have to follow the target for every parameter near zero. Here the condition concerns
the run at the target `π` only, and it is a statement about probabilities. The sum `∑ b_k g(x_k)` over the run, with `g = ∇ψ · Σ₁⁻¹ ∇ψ`, exceeds
`(1 + κ) n E_π g` with probability at most `p`. For a chain this holds as soon as the average of the one function `g` converges to its mean.
The proof stops the method when its information exceeds the budget (`InfoStop`).

* `Method.used`: the sum `∑ b_k g(x_k)` in a run. `Method.spent` is its mean. `used_markov` is Chebyshev's inequality for it.
* `minimax_typical`: the local minimax bound for one direction.
* `bound_typical`: the same for the mean of `f` under the tilted laws.
* `information_bound_typical`: the bound `v / ((1 + κ) n)` for every `v` below the value `V A L f`. `information_bound_rank_typical` is the same bound
  for errors whose covariance can be singular.
* `information_bound_free_typical`: the bound for every method that uses at most `n` data, except on an event of small probability.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoOracle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Method

variable (M : Method E) (O : Family E)

/-- The sum `∑ b_k g(x_k)` over all questions `(x_k, b_k)` of a run at the parameter `ε`. For `g = 1` it is the number of data that the run
uses. -/
noncomputable def used (g : E → ℝ) (ε : ℝ) (ω : M.W × (ℕ → E)) : ℝ≥0∞ :=
  ∑' k, ((M.ask O ε k ω).2 : ℝ≥0∞) * ENNReal.ofReal (g (M.ask O ε k ω).1)

theorem spent_eq (g : E → ℝ) (ε : ℝ) : M.spent O g ε = ∫⁻ ω, M.used O g ε ω ∂M.P := rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The information of a run exceeds `I` if and only if the information of its first `N` questions does for some `N`. -/
theorem used_gt {I : ℝ} (I0 : 0 ≤ I) (ε : ℝ) (ω : M.W × (ℕ → E)) :
    ENNReal.ofReal I < M.used O (fun x => ‖O.u x‖ ^ 2) ε ω ↔ ∃ N, I < M.gained O ε N ω := by
  rw [used, ENNReal.tsum_eq_iSup_nat, lt_iSup_iff]
  refine exists_congr fun N => ?_
  have e : ∑ k ∈ range N, ((M.ask O ε k ω).2 : ℝ≥0∞) * ENNReal.ofReal (‖O.u (M.ask O ε k ω).1‖ ^ 2) =
      ENNReal.ofReal (M.gained O ε N ω) := by
    rw [gained, ENNReal.ofReal_sum_of_nonneg fun _ _ => O.gain_nonneg _]
    refine sum_congr rfl fun k _ => ?_
    rw [Family.gain, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rw [e]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg I0

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A larger function gives a larger sum. -/
theorem used_mono {g h : E → ℝ} {a : ℝ} (a0 : 0 ≤ a) (H : ∀ x, g x ≤ a * h x) (ε : ℝ) (ω : M.W × (ℕ → E)) :
    M.used O g ε ω ≤ ENNReal.ofReal a * M.used O h ε ω := by
  rw [used, used, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul a0]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (H _))

theorem measurable_used {g : E → ℝ} (mg : Measurable g) (ε : ℝ) : Measurable (M.used O g ε) := by
  have e : M.used O g ε = fun ω => ⨆ N, ∑ k ∈ range N, ((M.ask O ε k ω).2 : ℝ≥0∞) * ENNReal.ofReal (g (M.ask O ε k ω).1) :=
    funext fun ω => ENNReal.tsum_eq_iSup_nat
  rw [e]
  refine Measurable.iSup fun N => Finset.measurable_fun_sum _ fun k _ => ?_
  have h : Measurable fun ω => M.ask O ε k ω :=
    (M.measurable_ask O k).comp (f := fun ω : M.W × (ℕ → E) => (ε, ω)) (by fun_prop)
  exact (h.snd.coe_nnreal_ennreal).mul (mg.comp h.fst).ennreal_ofReal

/-- **Chebyshev's inequality for the condition on the points.** If the average `Q = ∑ b_k g(x_k) / n` is close to `G` in mean square, then
it exceeds `(1 + κ) G` with small probability. Only the positive part of `Q - G` matters. -/
theorem used_markov {g : E → ℝ} (mg : Measurable g) {n G κ : ℝ} (hn : 0 < n) (hG : 0 < G) (hκ : 0 < κ) {p : ℝ}
    (h : ∫⁻ ω, (M.used O g 0 ω / ENNReal.ofReal n - ENNReal.ofReal G) ^ 2 ∂M.P ≤ ENNReal.ofReal (p * (κ * G) ^ 2)) :
    M.P {ω | ENNReal.ofReal ((1 + κ) * (n * G)) < M.used O g 0 ω} ≤ ENNReal.ofReal p := by
  have a0 : 0 < (κ * G) ^ 2 := by positivity
  have mk := mul_meas_ge_le_lintegral₀ (μ := M.P)
    ((((M.measurable_used O mg 0).div_const (ENNReal.ofReal n)).sub_const (ENNReal.ofReal G)).pow_const 2).aemeasurable
    (ENNReal.ofReal ((κ * G) ^ 2))
  have sub : {ω | ENNReal.ofReal ((1 + κ) * (n * G)) < M.used O g 0 ω} ⊆
      {ω | ENNReal.ofReal ((κ * G) ^ 2) ≤ (M.used O g 0 ω / ENNReal.ofReal n - ENNReal.ofReal G) ^ 2} := fun ω hω => by
    rw [Set.mem_setOf_eq] at hω ⊢
    rw [ENNReal.ofReal_pow (by positivity)]
    refine pow_le_pow_left' ?_ 2
    refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
    rw [← ENNReal.ofReal_add (by positivity) hG.le, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hn).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity)]
    refine le_trans (le_of_eq ?_) hω.le
    congr 1; ring
  have k := (mul_le_mul' (le_refl (ENNReal.ofReal ((κ * G) ^ 2))) (measure_mono sub)).trans (mk.trans h)
  rw [mul_comm p, ENNReal.ofReal_mul a0.le] at k
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr a0).ne' ENNReal.ofReal_ne_top).mp k

end Method

/-- **The local minimax bound with a condition at the parameter zero.** Let `m` be the number to be estimated, as a function of the parameter
`ε`, with a continuous derivative `m'`, let `r < 1`, and let `K ≥ 0`. There are `c`, `p` and `n₀` such that the following holds for every `n ≥ n₀`,
every `κ` in `[0, K]` and every method. If the information of the run at the parameter zero exceeds `(1 + κ) n G` with probability at most `p`,
then the mean squared error is at least `r / (1 + κ) · m'(0)² / G / n` for some `ε` with `|ε| ≤ c / √n`. -/
theorem minimax_typical.{w} (O : Family E) {m m' : ℝ → ℝ} (hm : ∀ ε, HasDerivAt m (m' ε) ε) (cm : Continuous m') {G : ℝ} (hG : 0 < G) {r : ℝ}
    (hr : r < 1) {K : ℝ} (K0 : 0 ≤ K) : ∃ c > 0, ∃ p > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ κ : ℝ, 0 ≤ κ → κ ≤ K → ∀ M : Method.{_, w} E,
      M.P {ω | ENNReal.ofReal ((1 + κ) * (n * G)) < M.used O (fun x => ‖O.u x‖ ^ 2) 0 ω} ≤ ENNReal.ofReal p →
      ∃ ε, |ε| ≤ c / √n ∧ ENNReal.ofReal (r / (1 + κ) * (m' 0 ^ 2 / G) / n) ≤ M.mse O ε (m ε) := by
  rcases eq_or_ne (m' 0) 0 with z | z
  · refine ⟨1, one_pos, 1, one_pos, 1, one_pos, fun n hn κ hκ _ M _ => ⟨0, by rw [abs_zero]; positivity, ?_⟩⟩
    rw [z]; simp
  obtain ⟨a, ha⟩ : ∃ a, a = m' 0 ^ 2 / G := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  obtain ⟨r', h1, h2⟩ : ∃ r', r < r' ∧ r' < 1 := exists_between hr
  obtain ⟨c, c0, n₁, n1, h⟩ := minimax.{_, w} O hm cm hG h2
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-c) c) cm.continuousOn
  have lip : ∀ ε, |ε| ≤ c → |m 0 - m ε| ≤ D * |ε| := fun ε hε => by
    have := (convex_Icc (-c) c).norm_image_sub_le_of_norm_hasDerivWithin_le (f := m) (fun x _ => (hm x).hasDerivWithinAt) hD
      (abs_le.mp hε) (Set.mem_Icc.mpr ⟨by linarith, c0.le⟩ : (0 : ℝ) ∈ Set.Icc (-c) c)
    simpa [norm_eq_abs] using this
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (r' - r) / (1 + K) * a := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; have := sub_pos.mpr h1; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = τ / (1 + (D * c) ^ 2) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have qD : (D * c) ^ 2 * q ≤ τ := by
    rw [hq, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨c, c0, q ^ 2 * exp (-(c ^ 2 * ((1 + K) * G))), by positivity, max n₁ 1, by positivity, fun n hn κ hκ hK M hM => ?_⟩
  have n1' : 1 ≤ n := (le_max_right _ _).trans hn
  have np : 0 < n := by linarith
  have sn : 1 ≤ √n := one_le_sqrt.mpr n1'
  have I0 : 0 ≤ (1 + κ) * (n * G) := by positivity
  obtain ⟨ε, e1, e2⟩ := h n ((le_max_left _ _).trans hn) κ hκ (M.capped O ((1 + κ) * (n * G)) (m 0)) fun ε _ => Method.capped_spent I0
  refine ⟨ε, e1, ?_⟩
  have ec : |ε| ≤ c := e1.trans (div_le_self c0.le sn)
  have ε2 : ε ^ 2 ≤ c ^ 2 / n := by
    have := pow_le_pow_left₀ (abs_nonneg ε) e1 2
    rwa [sq_abs, div_pow, sq_sqrt np.le] at this
  simp only [M.used_gt O I0] at hM
  -- the probability of the bad event at the parameter `ε`
  have P1 : M.P {ω | ∃ N, (1 + κ) * (n * G) < M.gained O ε N ω} ≤ ENNReal.ofReal q := by
    have k := (Method.exceed (M := M) (O := O) (ε := ε) I0).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (show ε ^ 2 * ((1 + κ) * (n * G)) ≤ c ^ 2 * ((1 + K) * G) by
        calc _ ≤ c ^ 2 / n * ((1 + K) * (n * G)) := by gcongr
          _ = _ := by field_simp))) hM)
    have e : exp (c ^ 2 * ((1 + K) * G)) * (q ^ 2 * exp (-(c ^ 2 * ((1 + K) * G)))) = q ^ 2 := by
      rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, e, ENNReal.ofReal_pow q0.le] at k
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp k
  have E1 : (m 0 - m ε) ^ 2 ≤ (D * c) ^ 2 / n := by
    have D0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨by linarith, c0.le⟩)
    rw [← sq_abs]
    calc _ ≤ (D * |ε|) ^ 2 := by gcongr; exact lip ε ec
      _ = D ^ 2 * ε ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ D ^ 2 * (c ^ 2 / n) := by gcongr
      _ = _ := by ring
  have T1 : ENNReal.ofReal ((m 0 - m ε) ^ 2) * M.P {ω | ∃ N, (1 + κ) * (n * G) < M.gained O ε N ω} ≤ ENNReal.ofReal (τ / n) := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal E1) P1).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right qD np.le
  have T2 := (e2.trans (Method.capped_mse (M := M) (O := O) (ε := ε) (y := m 0) I0 (m ε))).trans (add_le_add_right T1 _)
  rw [← tsub_le_iff_right, ← ENNReal.ofReal_sub _ (by positivity)] at T2
  refine (ENNReal.ofReal_le_ofReal ?_).trans T2
  rw [← ha, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ np.le
  have k0 : 0 < 1 + κ := by linarith
  have : τ ≤ (r' - r) / (1 + κ) * a := by
    rw [hτ]
    have := sub_pos.mpr h1
    gcongr
  have e : r / (1 + κ) * a = r' / (1 + κ) * a - (r' - r) / (1 + κ) * a := by ring
  linarith

end RTS.InfoOracle

namespace RTS.InfoMain

open InfoOracle InfoTilt InfoDirection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L ψ f : E → ℝ} {A : E → E →L[ℝ] E}

/-- **The bound for the mean of `f` under the tilted laws, with a condition at the law `μ` itself.** The number `G` is arbitrary. For methods
whose points follow the target it is the mean of `|u|²`, and for all methods it is the maximum of `|u|²`. -/
theorem bound_typical.{w} (O : Family E) {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ} (hf : Integrable f μ) (mψ : Measurable ψ)
    (hC : ∀ x, |ψ x| ≤ C) {G : ℝ} (G0 : 0 < G) {v : ℝ} (hv : v < cov[f, ψ; μ] ^ 2 / G) {K : ℝ} (K0 : 0 ≤ K) :
    ∃ c > 0, ∃ p > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ κ : ℝ, 0 ≤ κ → κ ≤ K → ∀ M : Method.{_, w} E,
      M.P {ω | ENNReal.ofReal ((1 + κ) * (n * G)) < M.used O (fun x => ‖O.u x‖ ^ 2) 0 ω} ≤ ENNReal.ofReal p →
      ∃ ε, |ε| ≤ c / √n ∧ ENNReal.ofReal (v / ((1 + κ) * n)) ≤ M.mse O ε (mean μ ψ f ε) := by
  obtain ⟨q, eq⟩ : ∃ q, q = cov[f, ψ; μ] ^ 2 / G := ⟨_, rfl⟩
  rw [← eq] at hv
  rcases (eq ▸ div_nonneg (sq_nonneg _) G0.le : 0 ≤ q).eq_or_lt with q0 | q0
  · refine ⟨1, one_pos, 1, one_pos, 1, one_pos, fun n hn κ hκ _ M _ => ⟨0, by rw [abs_zero]; positivity, ?_⟩⟩
    rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
    exact zero_le
  obtain ⟨c, c0, p, p0, n₀, n0, h⟩ := minimax_typical.{_, w} O (hasDerivAt_mean hf mψ hC) (continuous_slope hf mψ hC) G0
    ((div_lt_one q0).mpr hv) K0
  refine ⟨c, c0, p, p0, n₀, n0, fun n hn κ hκ hK M hM => ?_⟩
  obtain ⟨ε, e1, e2⟩ := h n hn κ hκ hK M hM
  refine ⟨ε, e1, le_trans (le_of_eq ?_) e2⟩
  rw [slope_zero hf mψ hC, neg_sq, ← eq]
  have np : 0 < n := n0.trans_le hn
  have k0 : 0 < 1 + κ := by linarith
  congr 1
  field_simp

/-- **The information bound for posterior averages, with a condition at the target itself** (`thm:info`(ii), general form). Let `v` be below
the value `V A L f`, and let `K ≥ 0`. There are a smooth function `ψ` with compact support and numbers `c`, `p`, `n₀ > 0` such that the following
holds for every `n ≥ n₀`, every `κ` in `[0, K]` and every method. If `∑ b_k g(x_k) > (1 + κ) n E_π g` has probability at most `p` in the run at the
target `π`, where `g = ∇ψ · Σ₁⁻¹ ∇ψ`, then the mean squared error of the method as an estimate of `E_{π_ε} f` is at least `v / ((1 + κ) n)` for some
`ε` with `|ε| ≤ c / √n`. -/
theorem information_bound_typical.{w} (cL : ContDiff ℝ 1 L) (iL : Integrable fun x => exp (-L x))
    (hf : Integrable f (volume.tilted fun x => -L x)) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) {v : ℝ}
    (hv : ENNReal.ofReal v < V A L f) {K : ℝ} (K0 : 0 ≤ K) :
    ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ 0 < ∫ x, info A ψ x ∂(volume.tilted fun x => -L x) ∧
      ∃ cψ : ContDiff ℝ 1 ψ, ∃ c > 0, ∃ p > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ κ : ℝ, 0 ≤ κ → κ ≤ K → ∀ M : Method.{_, w} E,
      M.P {ω | ENNReal.ofReal ((1 + κ) * (n * ∫ x, info A ψ x ∂volume.tilted fun x => -L x)) <
        M.used (oracle cL cψ cA iA) (info A ψ) 0 ω} ≤ ENNReal.ofReal p →
      ∃ ε, |ε| ≤ c / √n ∧
        ENNReal.ofReal (v / ((1 + κ) * n)) ≤ M.mse (oracle cL cψ cA iA) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) := by
  haveI : IsProbabilityMeasure (volume.tilted fun x => -L x) := isProbabilityMeasure_tilted iL
  obtain ⟨ψ, h⟩ := lt_iSup_iff.mp hv
  obtain ⟨⟨cψ, sψ, J0⟩, hq⟩ := lt_iSup_iff.mp h
  have c1 : ContDiff ℝ 1 ψ := cψ.of_le (by simp)
  obtain ⟨C, hC⟩ := sψ.exists_bound_of_continuous c1.continuous
  have k := bound_typical.{_, w} (oracle cL c1 cA iA) hf c1.continuous.measurable hC J0 (ENNReal.ofReal_lt_ofReal_iff'.mp hq).1 K0
  simp only [mean, tilt_tilt iL] at k
  exact ⟨ψ, cψ, sψ, J0, c1, k⟩

/-- **The information bound for errors of any rank, with a condition at the target itself.** The covariance `Σ₁(x) = A(x) A(x)ᵀ` can be singular.
The function `ψ` is bounded and continuously differentiable, and its gradient lies in the range of the errors, `∇ψ(x) = A(x) u(x)`. The bound of
`information_bound_typical` holds with `|u|²` in place of `∇ψ · Σ₁⁻¹ ∇ψ`. -/
theorem information_bound_rank_typical.{w} {u : E → E} {C : ℝ} (cL : ContDiff ℝ 1 L) (iL : Integrable fun x => exp (-L x))
    (hf : Integrable f (volume.tilted fun x => -L x)) (cψ : ContDiff ℝ 1 ψ) (hC : ∀ x, |ψ x| ≤ C)
    (mA : Measurable fun p : E × E => A p.1 p.2) (mu : Measurable u) (Au : ∀ x, A x (u x) = gradient ψ x)
    (J0 : 0 < ∫ x, ‖u x‖ ^ 2 ∂volume.tilted fun x => -L x) {v : ℝ}
    (hv : v < cov[f, ψ; volume.tilted fun x => -L x] ^ 2 / ∫ x, ‖u x‖ ^ 2 ∂volume.tilted fun x => -L x) {K : ℝ} (K0 : 0 ≤ K) :
    ∃ c > 0, ∃ p > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ κ : ℝ, 0 ≤ κ → κ ≤ K → ∀ M : Method.{_, w} E,
      M.P {ω | ENNReal.ofReal ((1 + κ) * (n * ∫ x, ‖u x‖ ^ 2 ∂volume.tilted fun x => -L x)) <
        M.used (oracleOf cL cψ mA mu Au) (fun x => ‖u x‖ ^ 2) 0 ω} ≤ ENNReal.ofReal p →
      ∃ ε, |ε| ≤ c / √n ∧ ENNReal.ofReal (v / ((1 + κ) * n)) ≤
        M.mse (oracleOf cL cψ mA mu Au) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) := by
  haveI : IsProbabilityMeasure (volume.tilted fun x => -L x) := isProbabilityMeasure_tilted iL
  have k := bound_typical.{_, w} (oracleOf cL cψ mA mu Au) hf cψ.continuous.measurable hC J0 hv K0
  simp only [mean, tilt_tilt iL] at k
  exact k

/-- **The bound for every method that uses at most `n` data** (`thm:info`(iii), general form), except on an event of probability at most `p` in
the run at the target. The errors have the covariance `σ₁² I`, and `|∇ψ| ≤ 1`. -/
theorem information_bound_free_typical.{w} (cL : ContDiff ℝ 1 L) (iL : Integrable fun x => exp (-L x)) (cψ : ContDiff ℝ 1 ψ)
    (sψ : HasCompactSupport ψ) (hψ : ∀ x, ‖gradient ψ x‖ ≤ 1) (hf : Integrable f (volume.tilted fun x => -L x)) {σ₁ : ℝ} (σ0 : 0 < σ₁) {v : ℝ}
    (hv : v < cov[f, ψ; volume.tilted fun x => -L x] ^ 2) :
    ∃ c > 0, ∃ p > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ M : Method.{_, w} E,
      M.P {ω | ENNReal.ofReal n < M.used (scores cL cψ σ0) (fun _ => 1) 0 ω} ≤ ENNReal.ofReal p →
      ∃ ε, |ε| ≤ c / √n ∧ ENNReal.ofReal (σ₁ ^ 2 * v / n) ≤ M.mse (scores cL cψ σ0) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) := by
  haveI : IsProbabilityMeasure (volume.tilted fun x => -L x) := isProbabilityMeasure_tilted iL
  obtain ⟨C, hC⟩ := sψ.exists_bound_of_continuous cψ.continuous
  have G0 : 0 < σ₁⁻¹ ^ 2 := by positivity
  obtain ⟨c, c0, p, p0, n₀, n0, h⟩ := bound_typical.{_, w} (scores cL cψ σ0) hf cψ.continuous.measurable hC G0
    (v := σ₁ ^ 2 * v) (by rw [lt_div_iff₀ G0]; field_simp; exact hv) (K := 0) le_rfl
  simp only [mean, tilt_tilt iL] at h
  refine ⟨c, c0, p, p0, n₀, n0, fun n hn M hM => ?_⟩
  have sub : {ω | ENNReal.ofReal ((1 + 0) * (n * σ₁⁻¹ ^ 2)) < M.used (scores cL cψ σ0) (fun x => ‖(scores cL cψ σ0).u x‖ ^ 2) 0 ω} ⊆
      {ω | ENNReal.ofReal n < M.used (scores cL cψ σ0) (fun _ => 1) 0 ω} := fun ω hω => by
    rw [Set.mem_setOf_eq] at hω ⊢
    have k : M.used (scores cL cψ σ0) (fun x => ‖(scores cL cψ σ0).u x‖ ^ 2) 0 ω ≤
        ENNReal.ofReal (σ₁⁻¹ ^ 2) * M.used (scores cL cψ σ0) (fun _ => 1) 0 ω := by
      refine M.used_mono _ G0.le (fun x => ?_) 0 ω
      change info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ x ≤ _
      rw [info_iso σ0]
      have := pow_le_one₀ (norm_nonneg _) (hψ x) (n := 2)
      gcongr
    have k2 := hω.trans_le k
    rw [add_zero, one_mul, mul_comm n, ENNReal.ofReal_mul G0.le] at k2
    exact lt_of_mul_lt_mul_left' k2
  obtain ⟨ε, e1, e2⟩ := h n hn 0 le_rfl le_rfl M ((measure_mono sub).trans hM)
  refine ⟨ε, e1, le_trans (le_of_eq ?_) e2⟩
  rw [add_zero, one_mul]

end RTS.InfoMain
