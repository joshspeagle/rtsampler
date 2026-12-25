import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Basics.Gaussian.ReferenceSamplerLaws
import RTS.Dynamics.PolarGaussian.GaussianDirectionMoments

/-!
# First-order shift under tempering (paper: `ss:gauss`, `ss:behroozi`)

* `temper_deriv`: for a positive density `p` with `L = -log p` the mean of `f` under the law proportional to `p^{1/(1+η)}`
  has the derivative `Cov (f, L)` at `η = 0`.
* `gauss_cov`: on `N(0, I)` with `L = |x|²/2` the covariance of `|x|²/D` and `L` is `1`, and the variance of `L` is `D/2`.
* `gauss_shift`: the law `N(0, (1 + η) I)` shifts the mean of `L` by exactly `η D/2 = η Var L`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace RTS.TextNoiseTemper

section general

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {p f : X → ℝ}

theorem near {r η : ℝ} (r1 : r ≤ 1) (hη : η ∈ Metric.ball (0 : ℝ) (r / 4)) : |η| ≤ r / 4 ∧ 3 / 4 ≤ 1 + η := by
  rw [Metric.mem_ball, dist_zero_right, norm_eq_abs] at hη
  exact ⟨hη.le, by linarith [neg_abs_le η]⟩

/-- The exponent `1/(1+η)` differs from one by at most `r/2`. -/
theorem pow_bound {q r η : ℝ} (hq : 0 < q) (r1 : r ≤ 1) (hη : η ∈ Metric.ball (0 : ℝ) (r / 4)) :
    q ^ (1 / (1 + η)) ≤ exp (r / 2 * |log q|) * q := by
  obtain ⟨h1, h3⟩ := near r1 hη
  have h4 : 0 < 1 + η := by linarith
  have e : q ^ (1 / (1 + η)) = exp ((1 / (1 + η) - 1) * log q) * q := by
    rw [rpow_def_of_pos hq]
    nth_rewrite 3 [← exp_log hq]
    rw [← exp_add]; congr 1; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((le_abs_self _).trans ?_)) hq.le
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have e2 : 1 / (1 + η) - 1 = -η / (1 + η) := by field_simp; ring
  rw [e2, abs_div, abs_neg, abs_of_pos h4, div_le_iff₀ h4]
  nlinarith [abs_nonneg η]

theorem pow_deriv {q η : ℝ} (hq : 0 < q) (h : 1 + η ≠ 0) (c : ℝ) :
    HasDerivAt (fun η : ℝ => c * q ^ (1 / (1 + η))) (c * (q ^ (1 / (1 + η)) * log q * -(1 / (1 + η) ^ 2))) η := by
  have h1 : HasDerivAt (fun η : ℝ => 1 / (1 + η)) (-(1 / (1 + η) ^ 2)) η := by
    have h2 := ((hasDerivAt_id' η).const_add 1).fun_inv h
    simp only [one_div]
    exact h2.congr_deriv (by rw [neg_div, one_div])
  have h2 : HasDerivAt (fun η : ℝ => exp (log q * (1 / (1 + η))))
      (exp (log q * (1 / (1 + η))) * (log q * -(1 / (1 + η) ^ 2))) η :=
    (h1.const_mul (log q)).exp
  have e : ∀ x : ℝ, q ^ x = exp (log q * x) := fun x => rpow_def_of_pos hq x
  simp only [e]
  exact (h2.const_mul c).congr_deriv (by ring)

theorem deriv_bound {q r η : ℝ} (hq : 0 < q) (r0 : 0 < r) (r1 : r ≤ 1) (hη : η ∈ Metric.ball (0 : ℝ) (r / 4)) (c : ℝ) :
    ‖c * (q ^ (1 / (1 + η)) * log q * -(1 / (1 + η) ^ 2))‖ ≤ 8 / r * |c * exp (r * |log q|) * q| := by
  obtain ⟨h1, h3⟩ := near r1 hη
  have b1 := pow_bound hq r1 hη
  have l0 := abs_nonneg (log q)
  have b2 : |log q| ≤ 2 / r * exp (r / 2 * |log q|) := by
    have := add_one_le_exp (r / 2 * |log q|)
    rw [div_mul_eq_mul_div, le_div_iff₀ r0]; nlinarith
  have b3 : 1 / (1 + η) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have b4 : exp (r / 2 * |log q|) * exp (r / 2 * |log q|) = exp (r * |log q|) := by
    rw [← exp_add]; congr 1; ring
  have pw : 0 ≤ q ^ (1 / (1 + η)) := rpow_nonneg hq.le _
  have e : ‖c * (q ^ (1 / (1 + η)) * log q * -(1 / (1 + η) ^ 2))‖ = |c| * (q ^ (1 / (1 + η)) * |log q| * (1 / (1 + η) ^ 2)) := by
    rw [norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg pw,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (1 + η) ^ 2)]
  rw [e, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hq]
  calc |c| * (q ^ (1 / (1 + η)) * |log q| * (1 / (1 + η) ^ 2))
      ≤ |c| * (exp (r / 2 * |log q|) * q * (2 / r * exp (r / 2 * |log q|)) * 2) := by gcongr
    _ = 4 / r * (|c| * (exp (r / 2 * |log q|) * exp (r / 2 * |log q|)) * q) := by ring
    _ ≤ 8 / r * (|c| * exp (r * |log q|) * q) := by
      rw [b4]; gcongr; norm_num

/-- `∫ g p^{1/(1+η)}` has the derivative `∫ g (-log p) p` at `η = 0`. -/
theorem weight_deriv (hp : ∀ x, 0 < p x) (mp : Measurable p) {g : X → ℝ} (mg : Measurable g) {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1)
    (hg : Integrable (fun x => g x * exp (r * |log (p x)|) * p x) m) :
    HasDerivAt (fun η : ℝ => ∫ x, g x * p x ^ (1 / (1 + η)) ∂m) (∫ x, g x * -log (p x) * p x ∂m) 0 := by
  have ml : Measurable fun x => log (p x) := measurable_log.comp mp
  have m1 : ∀ η : ℝ, AEStronglyMeasurable (fun x => g x * p x ^ (1 / (1 + η))) m := fun η =>
    (mg.mul (mp.pow_const _)).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun x => g x * (p x ^ (1 / (1 + (0 : ℝ))) * log (p x) * -(1 / (1 + (0 : ℝ)) ^ 2))) m :=
    (mg.mul (((mp.pow_const _).mul ml).mul_const _)).aestronglyMeasurable
  have i0 : Integrable (fun x => g x * p x ^ (1 / (1 + (0 : ℝ)))) m := by
    refine hg.mono (m1 0) (.of_forall fun x => ?_)
    have h1 : 1 ≤ exp (r * |log (p x)|) := one_le_exp (by positivity)
    simp only [add_zero, div_one, rpow_one, norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    gcongr
    exact le_mul_of_one_le_right (abs_nonneg _) h1
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := m) (F := fun (η : ℝ) x => g x * p x ^ (1 / (1 + η)))
    (F' := fun (η : ℝ) x => g x * (p x ^ (1 / (1 + η)) * log (p x) * -(1 / (1 + η) ^ 2)))
    (bound := fun x => 8 / r * |g x * exp (r * |log (p x)|) * p x|)
    (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < r / 4)) (.of_forall m1) i0 m2
    (.of_forall fun x η hη => deriv_bound (hp x) r0 r1 hη (g x)) (hg.abs.const_mul _)
    (.of_forall fun x η hη => pow_deriv (hp x) (by linarith [(near r1 hη).2]) (g x))
  refine key.2.congr_deriv (integral_congr_ae (.of_forall fun x => ?_))
  simp; ring

/-- **First-order shift under tempering** (`ss:gauss`): with `L = -log p` and the mean `E_η f = ∫ f p^{1/(1+η)} / ∫
p^{1/(1+η)}` of the tempered law, the derivative of `E_η f` at `η = 0` is `Cov (f, L)` under the law with density `p`. -/
theorem temper_deriv (hp : ∀ x, 0 < p x) (mp : Measurable p) (h1 : ∫ x, p x ∂m = 1) (mf : Measurable f) {r : ℝ}
    (r0 : 0 < r) (r1 : r ≤ 1)
    (hr : Integrable (fun x => exp (r * |log (p x)|) * p x) m) (hf : Integrable (fun x => f x * exp (r * |log (p x)|) * p x) m) :
    HasDerivAt (fun η : ℝ => (∫ x, f x * p x ^ (1 / (1 + η)) ∂m) / ∫ x, p x ^ (1 / (1 + η)) ∂m)
      (∫ x, f x * -log (p x) * p x ∂m - (∫ x, f x * p x ∂m) * ∫ x, -log (p x) * p x ∂m) 0 := by
  have a := weight_deriv hp mp mf r0 r1 hf
  have b := weight_deriv hp mp (g := fun _ => (1 : ℝ)) measurable_const r0 r1 (by simpa using hr)
  simp only [one_mul] at b
  have z : ∫ x, p x ^ (1 / (1 + (0 : ℝ))) ∂m = 1 := by simpa using h1
  have q := a.div b (by rw [z]; norm_num)
  refine q.congr_deriv ?_
  rw [z]; simp

end general

/-! ### The standard Gaussian -/

section gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `Cov (|x|²/D, L) = 1` and `Var L = D/2` for `L = |x|²/2` on `N(0, I)` (`ss:gauss`, `ss:behroozi`). -/
theorem gauss_cov [Nontrivial E] :
    cov[fun x : E => (Module.finrank ℝ E : ℝ)⁻¹ * ‖x‖ ^ 2, fun x => 1 / 2 * ‖x‖ ^ 2; stdGaussian E] = 1 ∧
    Var[fun x : E => 1 / 2 * ‖x‖ ^ 2; stdGaussian E] = Module.finrank ℝ E / 2 := by
  have D0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have m4 : MemLp (fun x : E => ‖x‖ ^ 2) 2 (stdGaussian E) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa only [← pow_mul] using ChiMoments.integrable_norm (E := E) (2 * 2)
  obtain ⟨a, b⟩ := SphereMoments.norm_moments (E := E)
  have v : Var[fun x : E => ‖x‖ ^ 2; stdGaussian E] = 2 * Module.finrank ℝ E := by
    rw [variance_eq_sub m4, a]
    have : ∫ x : E, ((fun x : E => ‖x‖ ^ 2) ^ 2) x ∂stdGaussian E = ∫ x : E, ‖x‖ ^ 4 ∂stdGaussian E :=
      integral_congr_ae (.of_forall fun x => by simp only [Pi.pow_apply]; ring)
    rw [this, b]; ring
  constructor
  · rw [covariance_const_mul_left, covariance_const_mul_right, covariance_self (by fun_prop), v]; field_simp
  · rw [variance_const_mul, v]; ring

/-- The law `N(0, (1 + η) I)`, which is proportional to `π^{1/(1+η)}`, has the mean energy `D/2 + η D/2` (`ss:behroozi`). -/
theorem gauss_shift {η : ℝ} (h : -1 ≤ η) : ∫ x : E, 1 / 2 * ‖x‖ ^ 2 ∂Reference.gauss E √(1 + η) =
    (Module.finrank ℝ E : ℝ) / 2 + η * (Module.finrank ℝ E / 2) := by
  rw [Reference.gauss, integral_map (by fun_prop) (by fun_prop)]
  have e : ∀ x : E, 1 / 2 * ‖√(1 + η) • x‖ ^ 2 = (1 + η) / 2 * ‖x‖ ^ 2 := fun x => by
    rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, sq_sqrt (by linarith)]; ring
  simp only [e]
  rw [integral_const_mul, SphereMoments.norm_moments.1]; ring

end gaussian

end RTS.TextNoiseTemper
