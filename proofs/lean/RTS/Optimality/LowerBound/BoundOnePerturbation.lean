import RTS.Optimality.LowerBound.TiltedMeans

/-!
# The information bound for a posterior average along one perturbation of the target (paper: `thm:info`)

The target is `π ∝ exp (-L)`, and the perturbed targets are `π_ε ∝ exp (-L - ε ψ)`. `oracle` returns their scores with Gaussian errors
of covariance `A(x) A(x)ᵀ / b` for a batch of size `b` at `x`. The information of one datum at `x` is `info A ψ x = |A(x)⁻¹ ∇ψ(x)|²`.

* `direction`: a method whose points follow the target, in the sense that `E_ε ∑ b_k |A⁻¹∇ψ|²(x_k) ≤ (1 + κ) n E_π |A⁻¹∇ψ|²`, has a worst
  mean squared error of at least `r / (1 + κ) · Cov_π(f, ψ)² / E_π |A⁻¹∇ψ|² / n` over `|ε| ≤ c / √n`.
* `direction_free`: without a condition on the points, `sup |A⁻¹∇ψ|²` replaces `E_π |A⁻¹∇ψ|²`.
* `occupation`: the condition holds if the mean number of datum-gradients that the method spends in a set is at most `(1 + κ) n` times
  the probability of the set under the target.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoDirection

open InfoOracle InfoTilt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_gradient {ψ : E → ℝ} (h : ContDiff ℝ 1 ψ) : Continuous (gradient ψ) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (h.continuous_fderiv one_ne_zero)

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_inverse {A : E → E →L[ℝ] E} (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) :
    Continuous fun x => Ring.inverse (A x) := by
  haveI := FiniteDimensional.complete ℝ E
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h := NormedRing.inverse_continuousAt (iA x).unit
  rw [(iA x).unit_spec] at h
  exact ContinuousAt.comp (f := A) h cA.continuousAt

/-- **The oracle for errors of any rank.** For the perturbed target `π_ε ∝ exp (-L - ε ψ)`, the answer to a question `(x, b)` is the mean of `b`
scores at `x`. It is Gaussian with mean `-∇(L + ε ψ)(x)` and covariance `A(x) A(x)ᵀ / b`. The matrix `A(x)` can be singular, and `∇ψ(x) = A(x) u(x)`
lies in its range. -/
noncomputable def oracleOf {L ψ : E → ℝ} {A : E → E →L[ℝ] E} {u : E → E} (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ)
    (mA : Measurable fun p : E × E => A p.1 p.2) (mu : Measurable u) (Au : ∀ x, A x (u x) = gradient ψ x) : Family E where
  s x := -gradient L x
  v := gradient ψ
  A := A
  u := u
  ms := (continuous_gradient cL).neg.measurable
  mv := (continuous_gradient cψ).measurable
  mA := mA
  mu := mu
  Au := Au

/-- **The oracle for errors with an invertible covariance** `A(x) A(x)ᵀ`, where `A` is continuous. -/
noncomputable def oracle {L ψ : E → ℝ} {A : E → E →L[ℝ] E} (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ) (cA : Continuous A)
    (iA : ∀ x, IsUnit (A x)) : Family E :=
  oracleOf (A := A) (u := fun x => Ring.inverse (A x) (gradient ψ x)) cL cψ ((cA.comp continuous_fst).clm_apply continuous_snd).measurable
    ((continuous_inverse cA iA).clm_apply (continuous_gradient cψ)).measurable fun x => by
      change (A x * Ring.inverse (A x)) (gradient ψ x) = _
      rw [Ring.mul_inverse_cancel _ (iA x)]; rfl

/-- The answers have the scores of the perturbed targets as their means. -/
theorem oracleOf_score {L ψ : E → ℝ} {A : E → E →L[ℝ] E} {u : E → E} (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ)
    (mA : Measurable fun p : E × E => A p.1 p.2) (mu : Measurable u) (Au : ∀ x, A x (u x) = gradient ψ x) (ε : ℝ) (x : E) {b : ℝ≥0}
    (hb : b ≠ 0) (z : E) : (oracleOf cL cψ mA mu Au).ans ε (x, b) z = -gradient (fun x => L x + ε * ψ x) x + (√(b : ℝ))⁻¹ • A x z := by
  rw [score_tilt (cL.differentiable one_ne_zero) (cψ.differentiable one_ne_zero), Family.ans, if_neg hb]; rfl

theorem oracle_score {L ψ : E → ℝ} {A : E → E →L[ℝ] E} (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ) (cA : Continuous A)
    (iA : ∀ x, IsUnit (A x)) (ε : ℝ) (x : E) {b : ℝ≥0} (hb : b ≠ 0) (z : E) :
    (oracle cL cψ cA iA).ans ε (x, b) z = -gradient (fun x => L x + ε * ψ x) x + (√(b : ℝ))⁻¹ • A x z :=
  oracleOf_score cL cψ _ _ _ ε x hb z

/-- The information about `ε` in the score of one datum at `x`. With `Σ₁ = A Aᵀ` it is `∇ψ · Σ₁⁻¹ ∇ψ`. -/
noncomputable def info (A : E → E →L[ℝ] E) (ψ : E → ℝ) (x : E) : ℝ := ‖Ring.inverse (A x) (gradient ψ x)‖ ^ 2

section bounds
variable {L ψ f : E → ℝ} {A : E → E →L[ℝ] E}

/-- **The information bound for one perturbation.** The target is `π ∝ exp (-L)`, and `ψ` is a continuously differentiable function with
compact support. For every `r < 1` there are `c` and `n₀` such that the following holds for every `n ≥ n₀`, every `κ ≥ 0` and every
method. If `E_ε ∑ b_k |A⁻¹∇ψ|²(x_k) ≤ (1 + κ) n E_π |A⁻¹∇ψ|²` for `|ε| ≤ c / √n`, then the mean squared error of the method as an estimate of
`E_{π_ε} f` is at least `r / (1 + κ) · Cov_π(f, ψ)² / E_π |A⁻¹∇ψ|² / n` for some `ε` with `|ε| ≤ c / √n`. -/
theorem direction.{w} (cL : ContDiff ℝ 1 L) (iL : Integrable fun x => exp (-L x)) (cψ : ContDiff ℝ 1 ψ) (sψ : HasCompactSupport ψ)
    (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) (hf : Integrable f (volume.tilted fun x => -L x))
    (J0 : 0 < ∫ x, info A ψ x ∂volume.tilted fun x => -L x) {r : ℝ} (hr : r < 1) :
    ∃ c > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ κ : ℝ, 0 ≤ κ → ∀ M : Method.{_, w} E,
      (∀ ε, |ε| ≤ c / √n → M.spent (oracle cL cψ cA iA) (info A ψ) ε ≤
        ENNReal.ofReal ((1 + κ) * (n * ∫ x, info A ψ x ∂volume.tilted fun x => -L x))) →
      ∃ ε, |ε| ≤ c / √n ∧ ENNReal.ofReal (r / (1 + κ) * (cov[f, ψ; volume.tilted fun x => -L x] ^ 2 /
          ∫ x, info A ψ x ∂volume.tilted fun x => -L x) / n) ≤
        M.mse (oracle cL cψ cA iA) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) := by
  haveI : IsProbabilityMeasure (volume.tilted fun x => -L x) := isProbabilityMeasure_tilted iL
  obtain ⟨C, hC⟩ := sψ.exists_bound_of_continuous cψ.continuous
  have mψ := cψ.continuous.measurable
  have h := minimax (oracle cL cψ cA iA : Family E) (hasDerivAt_mean hf mψ hC) (continuous_slope hf mψ hC) J0 hr
  rw [slope_zero hf mψ hC, neg_sq] at h
  simp only [mean, tilt_tilt iL] at h
  exact h

/-- **The bound without a condition on the points.** If `|A⁻¹∇ψ|² ≤ G` everywhere, then every method that uses at most `n` datum-gradients
in the mean for `|ε| ≤ c / √n` has a mean squared error of at least `r Cov_π(f, ψ)² / G / n` for some `ε` with `|ε| ≤ c / √n`. -/
theorem direction_free.{w} (cL : ContDiff ℝ 1 L) (iL : Integrable fun x => exp (-L x)) (cψ : ContDiff ℝ 1 ψ) (sψ : HasCompactSupport ψ)
    (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) (hf : Integrable f (volume.tilted fun x => -L x)) {G : ℝ} (G0 : 0 < G)
    (hG : ∀ x, info A ψ x ≤ G) {r : ℝ} (hr : r < 1) :
    ∃ c > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ M : Method.{_, w} E,
      (∀ ε, |ε| ≤ c / √n → M.spent (oracle cL cψ cA iA) (fun _ => 1) ε ≤ ENNReal.ofReal n) →
      ∃ ε, |ε| ≤ c / √n ∧ ENNReal.ofReal (r * (cov[f, ψ; volume.tilted fun x => -L x] ^ 2 / G) / n) ≤
        M.mse (oracle cL cψ cA iA) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) := by
  haveI : IsProbabilityMeasure (volume.tilted fun x => -L x) := isProbabilityMeasure_tilted iL
  obtain ⟨C, hC⟩ := sψ.exists_bound_of_continuous cψ.continuous
  have mψ := cψ.continuous.measurable
  obtain ⟨c, c0, n₀, n0, h⟩ := minimax (oracle cL cψ cA iA : Family E) (hasDerivAt_mean hf mψ hC) (continuous_slope hf mψ hC) G0 hr
  rw [slope_zero hf mψ hC, neg_sq] at h
  simp only [mean, tilt_tilt iL] at h
  refine ⟨c, c0, n₀, n0, fun n hn M hM => ?_⟩
  have k := h n hn 0 le_rfl M fun ε hε => by
    rw [add_zero, one_mul]
    exact M.spent_le (oracle cL cψ cA iA) hG (n0.le.trans hn) (hM ε hε) fun k =>
      (M.measurable_ask (oracle cL cψ cA iA) k).comp (f := fun ω : M.W × (ℕ → E) => (ε, ω)) (by fun_prop)
  simpa using k

end bounds

/-! ### Methods whose points follow the target -/

/-- The mean number of datum-gradients that a method spends in a set. -/
noncomputable def occupation (M : Method E) (O : Family E) (ε : ℝ) : Measure E :=
  Measure.sum fun k => (M.P.withDensity fun ω => ((M.ask O ε k ω).2 : ℝ≥0∞)).map fun ω => (M.ask O ε k ω).1

theorem lintegral_occupation (M : Method E) (O : Family E) (ε : ℝ) {g : E → ℝ} (mg : Measurable g) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂occupation M O ε = M.spent O g ε := by
  have m : ∀ k, Measurable fun ω : M.W × (ℕ → E) => M.ask O ε k ω := fun k =>
    (M.measurable_ask O k).comp (f := fun ω : M.W × (ℕ → E) => (ε, ω)) (by fun_prop)
  rw [occupation, lintegral_sum_measure, Method.spent, lintegral_tsum fun k => by have := m k; fun_prop]
  refine tsum_congr fun k => ?_
  have := m k
  rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  rfl

/-- **Points that follow the target.** If the mean number of datum-gradients that the method spends in every set `B` is at most
`(1 + κ) n π(B)`, then `E ∑ b_k g(x_k) ≤ (1 + κ) n E_π g` for every integrable `g ≥ 0`. -/
theorem spent_occupation (M : Method E) (O : Family E) {ε a : ℝ} (a0 : 0 ≤ a) {μ : Measure E}
    (h : ∀ B, MeasurableSet B → occupation M O ε B ≤ ENNReal.ofReal a * μ B) {g : E → ℝ} (mg : Measurable g) (g0 : ∀ x, 0 ≤ g x)
    (ig : Integrable g μ) : M.spent O g ε ≤ ENNReal.ofReal (a * ∫ x, g x ∂μ) := by
  rw [← lintegral_occupation M O ε mg, ENNReal.ofReal_mul a0, ofReal_integral_eq_lintegral_ofReal ig (.of_forall g0)]
  have le : occupation M O ε ≤ ENNReal.ofReal a • μ := Measure.le_iff.mpr fun B hB => by
    rw [Measure.smul_apply, smul_eq_mul]; exact h B hB
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂(ENNReal.ofReal a • μ) := lintegral_mono' le le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

end RTS.InfoDirection
