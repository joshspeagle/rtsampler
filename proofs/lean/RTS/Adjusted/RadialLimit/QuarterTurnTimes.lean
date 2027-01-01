import RTS.Adjusted.RadialLimit.LimitOfTheTestedChain
import RTS.Paper.RayTracer.Times

/-!
# Autocorrelation times of the tested chain with quarter turns (paper: `sec:f-acceptance`, the cost with Metropolis adjustment)

`limitStep ℓ (π/2)` is a step of the limit chain `(r, y)` of `thm:f-tested` for quarter turns. The stationary distribution is `N(0, I₂)`,
and `y` is the limit of the coordinate `x₁`. The proposal is `r' = -κ + (r + κ) cos(π/√2) + |sin(π/√2)| ξ`, `y' = ξ'`, with
`κ = kap ℓ = √2 ℓ²/12`, and it is accepted with probability `min {1, e^{-κ (r - r')}}`. After a rejection the pair stays the same.
`rate ℓ r` is the acceptance rate `a(r)`, the mean of this probability over `ξ ~ N(0, 1)`.

* `quarter_proposal`: an accepted quarter turn replaces `y` by a fresh normal number.
* `accept_probability`: a step from `(r, y)` is accepted with probability `rate ℓ r`.
* `quarter_turn_times`: for every function `g` with a finite positive variance the autocorrelation of `g(x₁)` at the lag `n` is `E (1 - a(r))^n`
  with `r ~ N(0, 1)`. The sum of these numbers converges, `E 1/a(r)` is finite, and the autocorrelation time of `g(x₁)`, counted in trajectories, is
  `1 + 2 Σ_{n ≥ 1} E (1 - a(r))^n = E (2 - a(r))/a(r)`.
* `quarter_turn_x1`: the cases `x₁` and `x₁²`.

Proof. The test depends only on the radial numbers, so the accepted part of the mean of `g(y') u(r')` is zero if `g` has the mean zero. What
remains is the rejected part, `g(y) u(r) (1 - a(r))`. Hence `n` steps multiply `g(y)` by `(1 - a(r))^n`. The acceptance rate is at least a constant times
`e^{-2 κ |r|}`, so its reciprocal is integrable.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.QuarterTurnTimes

open RadialStep (kap)
open LargeLimitChain (R2 limK limK_reversible lintegral_std2)
open JointLimit (proposal)
open TestedLimit
open ReversibleChain
open Paper.RayTracer (autocorrelation autocorrelationTime path runLaw)

local notation "N" => gaussianReal 0 1
/-- The random numbers `((ξ, ξ'), U)` of a step. -/
local notation "𝒟" => (Measure.prod (Measure.prod N N) (volume : Measure unitInterval))

/-! ### The acceptance rate -/

/-- The radial number that a quarter turn proposes from `r` with the normal number `ξ`. -/
noncomputable def radius (ℓ r ξ : ℝ) : ℝ := -kap ℓ + (r + kap ℓ) * cos (√2 * (π / 2)) + |sin (√2 * (π / 2))| * ξ

/-- The probability that the proposal from `r` with the normal number `ξ` is accepted. -/
noncomputable def acc (ℓ r ξ : ℝ) : ℝ := min 1 (exp (-(kap ℓ * (r - radius ℓ r ξ))))

/-- **The acceptance rate** `a(r) = E min {1, e^{-κ (r - r')}}` of a quarter turn from `r`. -/
noncomputable def rate (ℓ r : ℝ) : ℝ := ∫ ξ, acc ℓ r ξ ∂N

variable {ℓ : ℝ}

theorem acc_mem (r ξ : ℝ) : 0 ≤ acc ℓ r ξ ∧ acc ℓ r ξ ≤ 1 := ⟨le_min zero_le_one (exp_pos _).le, min_le_left _ _⟩

theorem continuous_acc : Continuous fun p : ℝ × ℝ => acc ℓ p.1 p.2 := by unfold acc radius; fun_prop

theorem continuous_acc_right (r : ℝ) : Continuous (acc ℓ r) := by unfold acc radius; fun_prop

theorem integrable_acc (r : ℝ) : Integrable (acc ℓ r) N :=
  .of_bound (continuous_acc_right r).aestronglyMeasurable 1 (.of_forall fun ξ => by
    rw [norm_of_nonneg (acc_mem r ξ).1]; exact (acc_mem r ξ).2)

theorem measurable_rate : Measurable (rate ℓ) := continuous_acc.stronglyMeasurable.integral_prod_right'.measurable

theorem rate_le (r : ℝ) : rate ℓ r ≤ 1 := by
  have := integral_mono (integrable_acc (ℓ := ℓ) r) (integrable_const (1 : ℝ)) fun ξ => (acc_mem r ξ).2
  simpa [rate] using this

/-- The acceptance rate decreases at most exponentially in `|r|`. -/
theorem le_rate (ℓ : ℝ) : ∃ c, 0 < c ∧ ∀ r, c * exp (-(2 * kap ℓ * |r|)) ≤ rate ℓ r := by
  have k0 : 0 ≤ kap ℓ := by unfold kap; positivity
  have i : Integrable (fun ξ => exp (-(kap ℓ * |ξ|))) N := .of_bound (by fun_prop) 1 (.of_forall fun ξ => by
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]; positivity)
  refine ⟨exp (-(2 * kap ℓ ^ 2)) * ∫ ξ, exp (-(kap ℓ * |ξ|)) ∂N, mul_pos (exp_pos _) (integral_exp_pos i), fun r => ?_⟩
  rw [mul_right_comm, ← exp_add, ← integral_const_mul]
  refine integral_mono (i.const_mul _) (integrable_acc r) fun ξ => ?_
  simp only
  rw [← exp_add]
  have e : r - radius ℓ r ξ = (r + kap ℓ) * (1 - cos (√2 * (π / 2))) - |sin (√2 * (π / 2))| * ξ := by rw [radius]; ring
  have b1 : (r + kap ℓ) * (1 - cos (√2 * (π / 2))) ≤ (|r| + kap ℓ) * 2 :=
    mul_le_mul (by linarith [le_abs_self r]) (by linarith [neg_one_le_cos (√2 * (π / 2))]) (by linarith [cos_le_one (√2 * (π / 2))])
      (by positivity)
  have b2 : -(|sin (√2 * (π / 2))| * ξ) ≤ |ξ| :=
    (neg_le_abs _).trans (by rw [abs_mul, abs_abs]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
  have b : kap ℓ * (r - radius ℓ r ξ) ≤ kap ℓ * ((|r| + kap ℓ) * 2 + |ξ|) := mul_le_mul_of_nonneg_left (by rw [e]; linarith) k0
  refine le_min (exp_le_one_iff.mpr ?_) (exp_le_exp.mpr (by linarith))
  have : 0 ≤ kap ℓ * |r| := by positivity
  have : 0 ≤ kap ℓ * |ξ| := by positivity
  nlinarith [sq_nonneg (kap ℓ)]

theorem rate_pos (r : ℝ) : 0 < rate ℓ r := by
  obtain ⟨c, c0, h⟩ := le_rate ℓ
  exact (by positivity : 0 < c * exp (-(2 * kap ℓ * |r|))).trans_le (h r)

/-- The mean of `1/a(r)` is finite. -/
theorem integrable_inv : Integrable (fun r => (rate ℓ r)⁻¹) N := by
  obtain ⟨c, c0, h⟩ := le_rate ℓ
  have i := (integrable_exp_mul_abs (X := id) (t := 2 * kap ℓ) (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) _)
    (integrable_exp_mul_gaussianReal _)).const_mul c⁻¹
  refine i.mono' measurable_rate.inv.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [norm_of_nonneg (inv_pos.mpr (rate_pos r)).le]
  refine (inv_anti₀ (by positivity) (h r)).trans_eq ?_
  rw [mul_inv, exp_neg, inv_inv]; rfl

/-! ### One step -/

/-- **An accepted quarter turn replaces `y` by a fresh normal number.** -/
theorem quarter_proposal (ℓ : ℝ) (p : R2) (ξ : ℝ × ℝ) : proposal ℓ (π / 2) (p, ξ) = !₂[radius ℓ (p 0) ξ.1, ξ.2] := by
  have k : √2 / 12 * ℓ ^ 2 = kap ℓ := by rw [kap]; ring
  rw [proposal_formula, cos_pi_div_two, sin_pi_div_two, k, radius]; simp

theorem limitStep_eq (p : R2) (ω : (ℝ × ℝ) × unitInterval) :
    limitStep ℓ (π / 2) p ω = if (ω.2 : ℝ) ≤ acc ℓ (p 0) ω.1.1 then !₂[radius ℓ (p 0) ω.1.1, ω.1.2] else p := by
  rw [limitStep, quarter_proposal]; rfl

theorem coin {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (A B : ℝ) :
    ∫ U : unitInterval, (if (U : ℝ) ≤ a then A else B) = a * A + (1 - a) * B := by
  obtain ⟨q, hq⟩ : ∃ q : unitInterval, (q : ℝ) = a := ⟨⟨a, a0, a1⟩, rfl⟩
  have e : (fun U : unitInterval => if (U : ℝ) ≤ a then A else B) = fun U => (Set.Iic q).indicator (fun _ => A - B) U + B := by
    funext U
    simp only [Set.indicator_apply, Set.mem_Iic, ← hq, Subtype.coe_le_coe]
    split_ifs <;> ring
  rw [e, integral_add ((integrable_const _).indicator measurableSet_Iic) (integrable_const _), integral_indicator_const _ measurableSet_Iic,
    Measure.real, unitInterval.volume_Iic, hq, ENNReal.toReal_ofReal a0]
  simp; ring

/-- **The probability of acceptance** of a step from `(r, y)` is `rate ℓ r`. -/
theorem accept_probability (ℓ : ℝ) (p : R2) :
    (𝒟).real {ω | (ω.2 : ℝ) ≤ min 1 (exp (-(kap ℓ * (p 0 - proposal ℓ (π / 2) (p, ω.1) 0))))} = rate ℓ (p 0) := by
  have m : MeasurableSet {ω : (ℝ × ℝ) × unitInterval | (ω.2 : ℝ) ≤ acc ℓ (p 0) ω.1.1} :=
    measurableSet_le (by fun_prop) ((continuous_acc_right (p 0)).measurable.comp (by fun_prop))
  have s : {ω : (ℝ × ℝ) × unitInterval | (ω.2 : ℝ) ≤ min 1 (exp (-(kap ℓ * (p 0 - proposal ℓ (π / 2) (p, ω.1) 0))))} =
      {ω | (ω.2 : ℝ) ≤ acc ℓ (p 0) ω.1.1} := by simp only [quarter_proposal]; rfl
  have i : Integrable ({ω : (ℝ × ℝ) × unitInterval | (ω.2 : ℝ) ≤ acc ℓ (p 0) ω.1.1}.indicator (1 : (ℝ × ℝ) × unitInterval → ℝ)) 𝒟 :=
    (integrable_const (1 : ℝ)).indicator m
  rw [s, ← integral_indicator_one m, integral_prod _ i]
  have e : ∀ v : ℝ × ℝ, ∫ U : unitInterval, {ω : (ℝ × ℝ) × unitInterval | (ω.2 : ℝ) ≤ acc ℓ (p 0) ω.1.1}.indicator
      (1 : (ℝ × ℝ) × unitInterval → ℝ) (v, U) = acc ℓ (p 0) v.1 := fun v => by
    have := coin (acc_mem (ℓ := ℓ) (p 0) v.1).1 (acc_mem (p 0) v.1).2 1 0
    simpa [Set.indicator_apply] using this
  simp only [e]
  rw [integral_fun_fst (μ := N) (ν := N) (acc ℓ (p 0))]
  simp [rate]

/-- The mean of `g(y) u(r)` after a step, for a function `g` with the mean zero. Only the rejected part remains. -/
theorem step_mean {g u : ℝ → ℝ} (mg : Measurable g) (ig : Integrable g N) (g0 : ∫ y, g y ∂N = 0) (mu : Measurable u) (bu : ∀ r, |u r| ≤ 1)
    (p : R2) : ∫ ω, g (limitStep ℓ (π / 2) p ω 1) * u (limitStep ℓ (π / 2) p ω 0) ∂𝒟 = g (p 1) * (u (p 0) * (1 - rate ℓ (p 0))) := by
  have mF : Measurable fun ω => g (limitStep ℓ (π / 2) p ω 1) * u (limitStep ℓ (π / 2) p ω 0) := by
    have := measurable_limitStep_right ℓ (π / 2) p
    fun_prop
  have val : ∀ ω : (ℝ × ℝ) × unitInterval, g (limitStep ℓ (π / 2) p ω 1) * u (limitStep ℓ (π / 2) p ω 0) =
      if (ω.2 : ℝ) ≤ acc ℓ (p 0) ω.1.1 then g ω.1.2 * u (radius ℓ (p 0) ω.1.1) else g (p 1) * u (p 0) := fun ω => by
    rw [limitStep_eq]; split_ifs <;> simp
  have iF : Integrable (fun ω => g (limitStep ℓ (π / 2) p ω 1) * u (limitStep ℓ (π / 2) p ω 0)) 𝒟 := by
    have i1 : Integrable (fun ω : (ℝ × ℝ) × unitInterval => |g ω.1.2| + |g (p 1) * u (p 0)|) 𝒟 :=
      ((ig.abs.comp_snd N).comp_fst _).add (integrable_const _)
    refine i1.mono' mF.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [val, norm_eq_abs]
    split_ifs
    · rw [abs_mul]
      have := mul_le_of_le_one_right (abs_nonneg (g ω.1.2)) (bu (radius ℓ (p 0) ω.1.1))
      linarith [abs_nonneg (g (p 1) * u (p 0))]
    · linarith [abs_nonneg (g ω.1.2)]
  rw [integral_prod _ iF]
  have e : ∀ v : ℝ × ℝ, ∫ U : unitInterval, g (limitStep ℓ (π / 2) p (v, U) 1) * u (limitStep ℓ (π / 2) p (v, U) 0) =
      acc ℓ (p 0) v.1 * u (radius ℓ (p 0) v.1) * g v.2 + (1 - acc ℓ (p 0) v.1) * (g (p 1) * u (p 0)) := fun v => by
    simp only [val]
    rw [coin (acc_mem (p 0) v.1).1 (acc_mem (p 0) v.1).2]; ring
  simp only [e]
  have mr : Measurable (radius ℓ (p 0)) := by unfold radius; fun_prop
  have i2 : Integrable (fun ξ => acc ℓ (p 0) ξ * u (radius ℓ (p 0) ξ)) N :=
    (integrable_acc (p 0)).mul_bdd (mu.comp mr).aestronglyMeasurable (.of_forall fun ξ => bu _)
  have i3 : Integrable (fun ξ => (1 - acc ℓ (p 0) ξ) * (g (p 1) * u (p 0))) N := ((integrable_const 1).sub (integrable_acc (p 0))).mul_const _
  rw [integral_add (i2.mul_prod ig) (i3.comp_fst N), integral_prod_mul (fun ξ => acc ℓ (p 0) ξ * u (radius ℓ (p 0) ξ)) g, g0,
    integral_fun_fst (μ := N) (ν := N) (fun ξ => (1 - acc ℓ (p 0) ξ) * (g (p 1) * u (p 0))), integral_mul_const,
    integral_sub (integrable_const _) (integrable_acc _)]
  simp [rate]; ring

/-! ### Many steps -/

/-- The distribution `N(0, I₂)` is invariant. -/
theorem inv (ℓ : ℝ) : (limK (kap ℓ) (cos (√2 * (π / 2))) (cos (π / 2)) (sin (π / 2))).Invariant (stdGaussian R2) :=
  (limK_reversible (cos_sq_le_one _) (cos_sq_add_sin_sq _)).invariant

theorem mp_prod : MeasurePreserving (fun p : R2 => (p 0, p 1)) (stdGaussian R2) (Measure.prod N N) := by
  refine ⟨by fun_prop, ?_⟩
  rw [LargeLimitChain.std2, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

theorem mp_one : MeasurePreserving (fun p : R2 => p 1) (stdGaussian R2) N := measurePreserving_snd.comp mp_prod

/-- **Many steps** multiply a function of `y` with the mean zero by the power of the rejection rate. -/
theorem pow_op {g : ℝ → ℝ} (mg : Measurable g) (ig : Integrable g N) (g0 : ∫ y, g y ∂N = 0) {φ : Lp ℝ 2 (stdGaussian R2)}
    (hφ : φ =ᵐ[stdGaussian R2] fun p => g (p 1)) (n : ℕ) :
    (op (inv ℓ) ^ n) φ =ᵐ[stdGaussian R2] fun p => g (p 1) * (1 - rate ℓ (p 0)) ^ n := by
  induction n with
  | zero => simpa using hφ
  | succ n ih =>
    have e : (op (inv ℓ) ^ (n + 1)) φ = op (inv ℓ) ((op (inv ℓ) ^ n) φ) := by rw [pow_succ']; rfl
    rw [e]
    have b : ∀ᵐ x ∂stdGaussian R2, ∀ᵐ y ∂limK (kap ℓ) (cos (√2 * (π / 2))) (cos (π / 2)) (sin (π / 2)) x,
        ((op (inv ℓ) ^ n) φ) y = g (y 1) * (1 - rate ℓ (y 0)) ^ n :=
      ae_ae_of_ae_bind (Kernel.aemeasurable _) (by
        have h : (stdGaussian R2).bind (limK (kap ℓ) (cos (√2 * (π / 2))) (cos (π / 2)) (sin (π / 2))) = stdGaussian R2 := inv ℓ
        rw [h]; exact ih)
    filter_upwards [op_apply (inv ℓ) ((op (inv ℓ) ^ n) φ), b] with x h1 h2
    have mr := measurable_rate (ℓ := ℓ)
    have mu : Measurable fun r => (1 - rate ℓ r) ^ n := by fun_prop
    have mG : Measurable fun y : R2 => g (y 1) * (1 - rate ℓ (y 0)) ^ n := by fun_prop
    rw [h1, integral_congr_ae h2, ← limit_kernel, integral_map (measurable_limitStep_right _ _ _).aemeasurable mG.aestronglyMeasurable,
      step_mean mg ig g0 mu (fun r => ?_), ← pow_succ]
    rw [abs_of_nonneg (pow_nonneg (by linarith [rate_le (ℓ := ℓ) r]) _)]
    exact pow_le_one₀ (by linarith [rate_le (ℓ := ℓ) r]) (by linarith [rate_pos (ℓ := ℓ) r])

theorem mean_product {f : ℝ → ℝ} (mf : Measurable f) (ig : Integrable f N) (f0 : ∫ y, f y ∂N = 0) {φ : Lp ℝ 2 (stdGaussian R2)}
    (hφ : φ =ᵐ[stdGaussian R2] fun p => f (p 1)) (n : ℕ) :
    ⟪φ, (op (inv ℓ) ^ n) φ⟫ = (∫ r, (1 - rate ℓ r) ^ n ∂N) * ∫ y, f y ^ 2 ∂N := by
  have mr := measurable_rate (ℓ := ℓ)
  have mH : Measurable fun z : ℝ × ℝ => (1 - rate ℓ z.1) ^ n * f z.2 ^ 2 := by fun_prop
  refine Eq.trans ?_ (integral_prod_mul (μ := N) (ν := N) (fun r => (1 - rate ℓ r) ^ n) fun y => f y ^ 2)
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (integral_mp mp_prod mH.aestronglyMeasurable)
  filter_upwards [hφ, pow_op mf ig f0 hφ n (ℓ := ℓ)] with p h1 h2
  rw [h2, h1]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- **The autocorrelations for quarter turns.** In equilibrium the autocorrelation of `g(x₁)` at the lag `n` is `E (1 - a(r))^n` with
`r ~ N(0, 1)`, for every function `g` with a finite positive variance. -/
theorem autocorrelation_eq (ℓ : ℝ) {g : ℝ → ℝ} (mg : Measurable g) (L : MemLp g 2 N) (v : Var[g; N] ≠ 0) (n : ℕ) :
    autocorrelation (limitStep ℓ (π / 2)) 𝒟 (stdGaussian R2) (fun p => g (p 1)) n = ∫ r, (1 - rate ℓ r) ^ n ∂N := by
  have C := image_chain (p₀ := stdGaussian R2) (measurable_limitStep ℓ (π / 2)) measurable_id (limit_kernel ℓ (π / 2))
  simp only [Measure.map_id, id] at C
  have law := fun k => mp_one.comp (C.law (inv ℓ) k)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun y => g y - ∫ z, g z ∂N := ⟨_, rfl⟩
  have mf : Measurable f := by rw [hf]; fun_prop
  have Lf : MemLp f 2 N := by rw [hf]; exact L.sub (memLp_const _)
  have f0 : ∫ y, f y ∂N = 0 := by
    rw [hf, integral_sub (L.integrable one_le_two) (integrable_const _)]; simp
  have mean : ∀ k, ∫ q, g (path (limitStep ℓ (π / 2)) q.1 q.2 k 1) ∂runLaw (stdGaussian R2) 𝒟 = ∫ z, g z ∂N := fun k =>
    integral_mp (law k) mg.aestronglyMeasurable
  have var : ∀ k, Var[fun q => g (path (limitStep ℓ (π / 2)) q.1 q.2 k 1); runLaw (stdGaussian R2) 𝒟] = Var[g; N] := fun k =>
    (law k).variance_fun_comp mg.aemeasurable
  obtain ⟨φ, hφ⟩ : ∃ φ : Lp ℝ 2 (stdGaussian R2), φ =ᵐ[stdGaussian R2] fun p => f (p 1) :=
    ⟨_, (Lf.comp_measurePreserving mp_one).coeFn_toLp⟩
  have cv : cov[fun q => g (path (limitStep ℓ (π / 2)) q.1 q.2 0 1), fun q => g (path (limitStep ℓ (π / 2)) q.1 q.2 n 1);
      runLaw (stdGaussian R2) 𝒟] = Var[g; N] * ∫ r, (1 - rate ℓ r) ^ n ∂N := by
    rw [covariance, mean, mean]
    have vf : Var[g; N] = ∫ y, f y ^ 2 ∂N := by rw [variance_eq_integral mg.aemeasurable, hf]
    rw [vf, mul_comm, ← mean_product mf (Lf.integrable one_le_two) f0 hφ, ← C.cov (inv ℓ) φ 0 n φ]
    refine integral_congr_ae ?_
    filter_upwards [(C.law (inv ℓ) 0).quasiMeasurePreserving.ae hφ, (C.law (inv ℓ) (0 + n)).quasiMeasurePreserving.ae hφ] with q h1 h2
    rw [h1, h2, zero_add, hf]
  have v0 : 0 < Var[g; N] := lt_of_le_of_ne (variance_nonneg _ _) v.symm
  have h0 := var 0
  simp only [path] at h0 cv
  rw [autocorrelation, cv, h0, var n, sqrt_mul_self v0.le, mul_div_cancel_left₀ _ v]

/-- The sum of the mean powers of the rejection rate. -/
theorem hasSum_pow (ℓ : ℝ) : HasSum (fun n : ℕ => ∫ r, (1 - rate ℓ r) ^ n ∂N) (∫ r, (rate ℓ r)⁻¹ ∂N) := by
  have mr := measurable_rate (ℓ := ℓ)
  have s : ∀ r, HasSum (fun n : ℕ => (1 - rate ℓ r) ^ n) (rate ℓ r)⁻¹ := fun r => by
    have := hasSum_geometric_of_lt_one (r := 1 - rate ℓ r) (by linarith [rate_le (ℓ := ℓ) r]) (by linarith [rate_pos (ℓ := ℓ) r])
    rwa [sub_sub_cancel] at this
  refine hasSum_integral_of_dominated_convergence (fun n r => (1 - rate ℓ r) ^ n) (fun n => Measurable.aestronglyMeasurable (by fun_prop))
    (fun n => .of_forall fun r => ?_) (.of_forall fun r => (s r).summable) ?_ (.of_forall s)
  · rw [norm_of_nonneg (pow_nonneg (by linarith [rate_le (ℓ := ℓ) r]) _)]
  · simp only [fun r => (s r).tsum_eq]; exact integrable_inv

/-- **Autocorrelation times for quarter turns.** Let `g` be a function of `x₁` with a finite positive variance. In equilibrium the
autocorrelation of `g(x₁)` at the lag `n` is `E (1 - a(r))^n` with `r ~ N(0, 1)`. These numbers have a finite sum, `(2 - a(r))/a(r)` has a
finite mean, and the time of `g(x₁)`, counted in trajectories, is `1 + 2 Σ_{n ≥ 1} E (1 - a(r))^n = E (2 - a(r))/a(r)`. -/
theorem quarter_turn_times (ℓ : ℝ) {g : ℝ → ℝ} (mg : Measurable g) (L : MemLp g 2 N) (v : Var[g; N] ≠ 0) :
    (∀ n, autocorrelation (limitStep ℓ (π / 2)) 𝒟 (stdGaussian R2) (fun p => g (p 1)) n = ∫ r, (1 - rate ℓ r) ^ n ∂N) ∧
      Summable (fun n : ℕ => ∫ r, (1 - rate ℓ r) ^ n ∂N) ∧ Integrable (fun r => (2 - rate ℓ r) / rate ℓ r) N ∧
      autocorrelationTime 1 (limitStep ℓ (π / 2)) 𝒟 (stdGaussian R2) (fun p => g (p 1)) = 1 + 2 * ∑' n : ℕ, ∫ r, (1 - rate ℓ r) ^ (n + 1) ∂N ∧
      1 + 2 * ∑' n : ℕ, ∫ r, (1 - rate ℓ r) ^ (n + 1) ∂N = ∫ r, (2 - rate ℓ r) / rate ℓ r ∂N := by
  have e : (fun r => (2 - rate ℓ r) / rate ℓ r) = fun r => 2 * (rate ℓ r)⁻¹ - 1 := by
    funext r; have := (rate_pos (ℓ := ℓ) r).ne'; field_simp
  have i := (integrable_inv (ℓ := ℓ)).const_mul 2
  refine ⟨autocorrelation_eq ℓ mg L v, (hasSum_pow ℓ).summable, by rw [e]; exact i.sub (integrable_const _), ?_, ?_⟩
  · simp only [autocorrelationTime, autocorrelation_eq ℓ mg L v, one_mul]
  · have t := (hasSum_pow ℓ).summable.tsum_eq_zero_add
    rw [(hasSum_pow ℓ).tsum_eq] at t
    rw [e, integral_sub i (integrable_const _), integral_const_mul, t]
    simp; ring

/-- **The coordinate and its square.** For quarter turns `x₁` and `x₁²` have the same autocorrelations `E (1 - a(r))^n` and the same
autocorrelation time `E (2 - a(r))/a(r)`, counted in trajectories. -/
theorem quarter_turn_x1 (ℓ : ℝ) :
    (∀ n, autocorrelation (limitStep ℓ (π / 2)) 𝒟 (stdGaussian R2) (fun p => p 1) n = ∫ r, (1 - rate ℓ r) ^ n ∂N ∧
      autocorrelation (limitStep ℓ (π / 2)) 𝒟 (stdGaussian R2) (fun p => p 1 ^ 2) n = ∫ r, (1 - rate ℓ r) ^ n ∂N) ∧
      autocorrelationTime 1 (limitStep ℓ (π / 2)) 𝒟 (stdGaussian R2) (fun p => p 1) = ∫ r, (2 - rate ℓ r) / rate ℓ r ∂N ∧
      autocorrelationTime 1 (limitStep ℓ (π / 2)) 𝒟 (stdGaussian R2) (fun p => p 1 ^ 2) = ∫ r, (2 - rate ℓ r) / rate ℓ r ∂N := by
  have a := quarter_turn_times ℓ (g := fun y => y) measurable_id (memLp_id_gaussianReal' 2 (by simp)) (by simp)
  have l : HasLaw (fun y : ℝ => y) N N := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have b := quarter_turn_times ℓ (g := fun y => y ^ 2) (by fun_prop) (EnergyLaw.memLp_sq l) (by rw [EnergyLaw.var_sq l]; norm_num)
  exact ⟨fun n => ⟨a.1 n, b.1 n⟩, a.2.2.2.1.trans a.2.2.2.2, b.2.2.2.1.trans b.2.2.2.2⟩

end RTS.QuarterTurnTimes
