import RTS.Optimality.LowerBound.BoundMatchesCost

/-!
# A lower bound that holds at every level of the noise (paper: `thm:optimal`(iii))

In the cost of Algorithm 2 the covariance `σ₁² Σ(x)` of the error of one score grows like `1 / h`. A batch of `b` scores with this covariance gives
the same answer as a batch of the size `b / σ₁²` with the covariance `Σ(x)` (`ans_scale`), and the questions of a method can be changed
accordingly (`Method.scale`). So the information bound holds with the same constants for all `σ₁`, if the number of data is measured in units of
`σ₁²` (`low_uniform`). For Algorithm 2 with `n = k B` data this number is `n / σ₁² = k h / (2 γn)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

namespace RTS.InfoOracle

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The method that asks at the same points and multiplies all batch sizes by `r`. -/
noncomputable def Method.scale (M : Method.{u, v} E) (r : ℝ≥0) : Method.{u, v} E where
  W := M.W
  start := M.start
  rule k p := ((M.rule k p).1, r * (M.rule k p).2)
  mr k := (M.mr k).fst.prodMk ((M.mr k).snd.const_mul r)
  est := M.est
  me := M.me

namespace Method
variable {M : Method.{u, v} E} {O O' : Family E} {r : ℝ≥0} {ε : ℝ}

theorem hist_scale (H : ∀ q z, O'.ans ε (q.1, r * q.2) z = O.ans ε q z) (n : ℕ) (o : M.W × (ℕ → E)) :
    (M.scale r).hist O' ε n o = M.hist O ε n o := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e1 : (M.scale r).hist O' ε (n + 1) o = Function.update ((M.scale r).hist O' ε n o) n
      (O'.ans ε ((M.scale r).rule n (o.1, (M.scale r).hist O' ε n o)) (o.2 n)) := rfl
    have e2 : M.hist O ε (n + 1) o = Function.update (M.hist O ε n o) n (O.ans ε (M.rule n (o.1, M.hist O ε n o)) (o.2 n)) := rfl
    rw [e1, e2, ih]
    exact congrArg _ (H _ _)

theorem ask_scale (H : ∀ q z, O'.ans ε (q.1, r * q.2) z = O.ans ε q z) (k : ℕ) (o : M.W × (ℕ → E)) :
    (M.scale r).ask O' ε k o = ((M.ask O ε k o).1, r * (M.ask O ε k o).2) := by
  have e : (M.scale r).ask O' ε k o = ((M.rule k (o.1, (M.scale r).hist O' ε k o)).1, r * (M.rule k (o.1, (M.scale r).hist O' ε k o)).2) := rfl
  rw [e, hist_scale H]; rfl

/-- The answers are the same. -/
theorem answers_scale (H : ∀ q z, O'.ans ε (q.1, r * q.2) z = O.ans ε q z) (o : M.W × (ℕ → E)) :
    (M.scale r).answers O' ε o = M.answers O ε o := by
  funext k
  change O'.ans ε ((M.scale r).ask O' ε k o) (o.2 k) = O.ans ε (M.ask O ε k o) (o.2 k)
  rw [ask_scale H]
  exact H _ _

/-- The mean squared error is the same. -/
theorem mse_scale (H : ∀ q z, O'.ans ε (q.1, r * q.2) z = O.ans ε q z) (y : ℝ) [BorelSpace E] [FiniteDimensional ℝ E] :
    (M.scale r).mse O' ε y = M.mse O ε y := by
  have e : (M.scale r).record O' ε = M.record O ε := funext fun o => Prod.ext rfl (answers_scale (M := M) (r := r) H o)
  change ∫⁻ o, ENNReal.ofReal ((M.est ((M.scale r).record O' ε o) - y) ^ 2) ∂M.P = _
  rw [e]; rfl

/-- The sums `∑ b_k g(x_k)` are multiplied by `r`. -/
theorem used_scale (H : ∀ q z, O'.ans ε (q.1, r * q.2) z = O.ans ε q z) (g : E → ℝ) (o : M.W × (ℕ → E)) :
    (M.scale r).used O' g ε o = r * M.used O g ε o := by
  change ∑' k, (((M.scale r).ask O' ε k o).2 : ℝ≥0∞) * ENNReal.ofReal (g ((M.scale r).ask O' ε k o).1) =
    r * ∑' k, ((M.ask O ε k o).2 : ℝ≥0∞) * ENNReal.ofReal (g (M.ask O ε k o).1)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [ask_scale H, ENNReal.coe_mul, mul_assoc]

end Method
end RTS.InfoOracle

namespace RTS.OptUnif

open OptField OptAll InfoOracle InfoDirection InfoValue
open OverDeriv (Cx)
open InfoMain (V information_bound_typical)

universe u w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {U f ψ : E → ℝ} {s : E → E} {S P A : E → E →L[ℝ] E} {g₀ Λ σ₁ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem unit_smul (σ0 : 0 < σ₁) (iA : ∀ x, IsUnit (A x)) (x : E) : IsUnit (σ₁ • A x) := by
  obtain ⟨a, ha⟩ := iA x
  exact ⟨Units.mk0 σ₁ σ0.ne' • a, by rw [← ha]; rfl⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- **A batch of `b` scores with the error `σ₁ A(x) ζ` gives the same answer as a batch of the size `b / σ₁²` with the error `A(x) ζ`.** -/
theorem ans_scale (cU : ContDiff ℝ 1 U) (cψ : ContDiff ℝ 1 ψ) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) (σ0 : 0 < σ₁) {r : ℝ≥0}
    (hr : (r : ℝ) = (σ₁ ^ 2)⁻¹) (ε : ℝ) (q : E × ℝ≥0) (z : E) :
    (oracle cU cψ cA iA).ans ε (q.1, r * q.2) z = (oracle cU cψ (cA.const_smul σ₁) (unit_smul σ0 iA)).ans ε q z := by
  have r0 : r ≠ 0 := fun h => by rw [h, NNReal.coe_zero] at hr; have : 0 < (σ₁ ^ 2)⁻¹ := by positivity
                                 linarith
  by_cases hb : q.2 = 0
  · simp only [Family.ans, hb, mul_zero, if_true]
  · simp only [Family.ans, hb, mul_eq_zero, r0, or_self, if_false]
    change _ + (√((r * q.2 : ℝ≥0) : ℝ))⁻¹ • A q.1 z = _ + (√(q.2 : ℝ))⁻¹ • (σ₁ • A q.1) z
    have e : (√((r * q.2 : ℝ≥0) : ℝ))⁻¹ = (√(q.2 : ℝ))⁻¹ * σ₁ := by
      rw [NNReal.coe_mul, hr, sqrt_mul (by positivity), sqrt_inv, sqrt_sq σ0.le, mul_inv, inv_inv, mul_comm]
    rw [e, smul_apply, mul_smul]
    rfl

/-- **The lower bound at every level of the noise.** Let `0 ≤ v < val U f Σ⁻¹`, and let `A(x) A(x)ᵀ = Σ(x)`. There are a smooth function `ψ` with compact
support and numbers `c`, `p`, `m₀ > 0` such that the following holds for all `σ₁ > 0`, `m ≥ m₀` and `κ` in `[0, K]` and for every method. The scores of single data
have normal errors with the covariance `σ₁² Σ(x)`. If the probability of `∑ b_k J(x_k) > (1 + κ) m σ₁² E_π J` is at most `p` in the run at the target, where
`J = ∇ψ · Σ⁻¹ ∇ψ`, then the mean squared error of the method as an estimate of `E_{π_ε} f` is at least `v / ((1 + κ) m)` for some `ε` with
`|ε| ≤ c / √m`. -/
theorem low_uniform (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) (cA : Continuous A) (iA : ∀ x, IsUnit (A x))
    (hA : ∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = S x a) {v : ℝ} (v0 : 0 ≤ v) (hv : v < val U f P) {K : ℝ} (K0 : 0 ≤ K) :
    ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ 0 < frm U P ψ ψ ∧ ∃ cψ : ContDiff ℝ 1 ψ, ∃ c > 0, ∃ p > 0, ∃ m₀ > 0,
      ∀ (σ₁ : ℝ) (σ0 : 0 < σ₁) (m : ℝ), m₀ ≤ m → ∀ κ : ℝ, 0 ≤ κ → κ ≤ K → ∀ M : Method.{u, w} E,
        M.P {o | ENNReal.ofReal ((1 + κ) * (m * σ₁ ^ 2 * frm U P ψ ψ)) <
          M.used (oracle (T.smooth.of_le (by simp)) cψ (cA.const_smul σ₁) (unit_smul σ0 iA)) (fun x => ⟪gradient ψ x, P x (gradient ψ x)⟫) 0 o} ≤
            ENNReal.ofReal p →
        ∃ ε, |ε| ≤ c / √m ∧ ENNReal.ofReal (v / ((1 + κ) * m)) ≤
          M.mse (oracle (T.smooth.of_le (by simp)) cψ (cA.const_smul σ₁) (unit_smul σ0 iA)) ε (∫ x, f x ∂volume.tilted fun x => -(U x + ε * ψ x)) := by
  have hA1 : ∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = (1 : ℝ) ^ 2 • S x a := fun x a => by rw [hA, one_pow, one_smul]
  have hv' : ENNReal.ofReal v < V A U f := by
    rw [V_eq T C hf iA one_pos hA1, one_pow, one_mul]
    exact (ENNReal.ofReal_lt_ofReal_iff (v0.trans_lt hv)).mpr hv
  have eJ : ∀ ψ : E → ℝ, info A ψ = fun x => ⟪gradient ψ x, P x (gradient ψ x)⟫ := fun ψ => funext fun x => by
    rw [info_eq C iA one_pos hA1, one_pow, inv_one, one_mul]
  have := T.prob
  obtain ⟨ψ, sψ, kψ, J0, cψ, c, c0, p, p0, m₀, hm₀, H⟩ := information_bound_typical.{u, w} (T.smooth.of_le (by simp)) T.integrable
    ((T.mem (HypoBoch.test_cx hf)).integrable one_le_two) cA iA hv' K0
  have eF : ∫ x, info A ψ x ∂(volume.tilted fun x => -U x) = frm U P ψ ψ := by rw [eJ]; rfl
  rw [eF] at J0 H
  rw [eJ] at H
  refine ⟨ψ, sψ, kψ, J0, cψ, c, c0, p, p0, m₀, hm₀, fun σ₁ σ0 m hm κ κ0 κK M hM => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ) = (σ₁ ^ 2)⁻¹ := ⟨⟨(σ₁ ^ 2)⁻¹, by positivity⟩, rfl⟩
  have an : ∀ ε q z, (oracle (T.smooth.of_le (by simp)) cψ cA iA).ans ε (q.1, r * q.2) z =
      (oracle (T.smooth.of_le (by simp)) cψ (cA.const_smul σ₁) (unit_smul σ0 iA)).ans ε q z := ans_scale _ _ _ _ σ0 hr
  have q0 : 0 < σ₁ ^ 2 := by positivity
  have sub : {o : M.W × (ℕ → E) | ENNReal.ofReal ((1 + κ) * (m * frm U P ψ ψ)) <
      (M.scale r).used (oracle (T.smooth.of_le (by simp)) cψ cA iA) (fun x => ⟪gradient ψ x, P x (gradient ψ x)⟫) 0 o} ⊆
      {o | ENNReal.ofReal ((1 + κ) * (m * σ₁ ^ 2 * frm U P ψ ψ)) <
        M.used (oracle (T.smooth.of_le (by simp)) cψ (cA.const_smul σ₁) (unit_smul σ0 iA)) (fun x => ⟪gradient ψ x, P x (gradient ψ x)⟫) 0 o} := by
    intro o ho
    rw [Set.mem_setOf_eq] at ho ⊢
    rw [Method.used_scale (an 0)] at ho
    have e1 : (r : ℝ≥0∞) = ENNReal.ofReal (σ₁ ^ 2)⁻¹ := by rw [← hr, ENNReal.ofReal_coe_nnreal]
    have e2 : ENNReal.ofReal (σ₁ ^ 2) * r = 1 := by
      rw [e1, ← ENNReal.ofReal_mul q0.le, mul_inv_cancel₀ q0.ne', ENNReal.ofReal_one]
    have k := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr q0).ne' ENNReal.ofReal_ne_top ho
    rw [← ENNReal.ofReal_mul q0.le, ← mul_assoc (ENNReal.ofReal (σ₁ ^ 2)) (r : ℝ≥0∞), e2, one_mul] at k
    rwa [show (1 + κ) * (m * σ₁ ^ 2 * frm U P ψ ψ) = σ₁ ^ 2 * ((1 + κ) * (m * frm U P ψ ψ)) by ring]
  obtain ⟨ε, e1, e2⟩ := H m hm κ κ0 κK (M.scale r) ((measure_mono (μ := M.P) sub).trans hM)
  exact ⟨ε, e1, by rwa [Method.mse_scale (an ε)] at e2⟩

end RTS.OptUnif
