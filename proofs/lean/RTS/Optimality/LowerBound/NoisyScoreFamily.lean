import RTS.Cost.Subsampling.GaussianPriorBound

/-!
# Noisy scores of a one-parameter family of targets (paper: `thm:info`)

The target `π_ε ∝ exp (-L - ε ψ)` has the score `s - ε v` with `s = -∇L` and `v = ∇ψ`. `Family` contains `s`, `v` and the errors
of the score of one datum. `Method` is any method that estimates a number from batch means of such scores: it chooses points and
batch sizes from its start, which contains all auxiliary randomness, and from the earlier answers. It stops by asking only
batches of size zero, and its estimate is a function of the start and of all answers.

* `Family.informed`: the answer to the question `(x, b)` has the information `b |u(x)|²` about `ε`, where `A(x) u(x) = v(x)`.
* `Method.law`: the likelihood ratio of the first `n` answers.

The other modules in their order: `InfoScore` (second moments of the score of a run), `InfoTrees` (a van Trees inequality for the first
`n` answers), `InfoRun` (the inequality for whole runs), `InfoMinimax` (a prior on a short interval, many data), `InfoTilt` (means under
`π_ε`), `InfoDirection` (the bound for one `ψ`), `InfoMain` (the bound with a condition on means at every parameter near zero), `InfoStop` (a method
with an information budget), `InfoTypical` (the bound with a condition at the target itself), `InfoCutoff`, `InfoValue` and `InfoClass` (the
value of the bound), `InfoTheorem` (the bounds for targets of class (b)), `InfoGauss` (Gaussian targets), `InfoDesign` and `InfoSharp` (methods
that attain the bound), `InfoFree` (the bound for every method, and the line), `InfoLimit` (the statements of the main text, for sequences of
methods).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoOracle

open CostSequential CostOracle CostGaussian

/-- A one-parameter family of scores `s - ε v` with the errors of a single datum. The error at `x` is `A x ζ` with a standard
Gaussian vector `ζ`, so its covariance is `A x (A x)ᵀ`. The vector `u x` solves `A x (u x) = v x`. For an invertible `A x` it is
`(A x)⁻¹ (v x)`. -/
structure Family (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] where
  s : E → E
  v : E → E
  A : E → E →L[ℝ] E
  u : E → E
  ms : Measurable s
  mv : Measurable v
  mA : Measurable fun p : E × E => A p.1 p.2
  mu : Measurable u
  Au : ∀ x, A x (u x) = v x

/-- A method. The start `w : W` has the law `start` and contains all auxiliary randomness. The question with the number `k` is a
point and a batch size. It is a function of the start and of the first `k` answers, because `Method.hist` replaces the later ones by
zero. The estimate `est` is a function of the start and of all answers. The method stops by asking batches of size zero. -/
structure Method.{u, v} (E : Type u) [MeasurableSpace E] : Type (max u (v + 1)) where
  W : Type v
  [mW : MeasurableSpace W]
  start : Measure W
  [prob : IsProbabilityMeasure start]
  rule : ℕ → W × (ℕ → E) → E × ℝ≥0
  mr : ∀ k, Measurable (rule k)
  est : W × (ℕ → E) → ℝ
  me : Measurable est

attribute [instance] Method.mW Method.prob

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Family
variable (O : Family E)

/-- The answer to the question `q = (x, b)` at the parameter `ε`: the mean of the scores of a batch of `b` data at `x`. It is
Gaussian with mean `s x - ε v x` and covariance `A x (A x)ᵀ / b`. A batch of size zero gives no answer. -/
noncomputable def ans (ε : ℝ) (q : E × ℝ≥0) (z : E) : E :=
  if q.2 = 0 then 0 else O.s q.1 - ε • O.v q.1 + (√(q.2 : ℝ))⁻¹ • O.A q.1 z

/-- The information about `ε` in the answer to the question `(x, b)`. -/
noncomputable def gain (q : E × ℝ≥0) : ℝ := q.2 * ‖O.u q.1‖ ^ 2

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem gain_nonneg (q : E × ℝ≥0) : 0 ≤ O.gain q := by unfold gain; positivity

theorem measurable_gain : Measurable O.gain := by
  have := O.mu
  unfold gain; fun_prop

theorem measurable_ans : Measurable fun p : (ℝ × (E × ℝ≥0)) × E => O.ans p.1.1 p.1.2 p.2 := by
  have h1 := O.ms
  have h2 := O.mv
  have h3 : Measurable fun p : (ℝ × (E × ℝ≥0)) × E => O.A p.1.2.1 p.2 :=
    O.mA.comp (f := fun p : (ℝ × (E × ℝ≥0)) × E => (p.1.2.1, p.2)) (by fun_prop)
  unfold ans
  refine Measurable.ite ?_ measurable_const (by fun_prop)
  exact (by fun_prop : Measurable fun p : (ℝ × (E × ℝ≥0)) × E => p.1.2.2) (measurableSet_singleton 0)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A change of the parameter by `t` moves the draw. -/
theorem ans_shift (θ t : ℝ) (q : E × ℝ≥0) (z : E) : O.ans (θ + t) q z = O.ans θ q (z + -(t * √(q.2 : ℝ)) • O.u q.1) := by
  unfold ans
  split_ifs with h
  · rfl
  · have : √(q.2 : ℝ) ≠ 0 := by
      rw [sqrt_ne_zero']; exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h)
    rw [map_add, map_smul, O.Au, smul_add, smul_smul, show (√(q.2 : ℝ))⁻¹ * -(t * √(q.2 : ℝ)) = -t by field_simp, add_smul]
    module

/-- The shift of the draw that belongs to the parameter `t`. -/
noncomputable def shift (t : ℝ) (q : E × ℝ≥0) : E := -(t * √(q.2 : ℝ)) • O.u q.1

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem norm_shift (t : ℝ) (q : E × ℝ≥0) : ‖O.shift t q‖ ^ 2 = t ^ 2 * O.gain q := by
  rw [shift, gain, norm_smul, mul_pow, norm_neg, norm_mul, mul_pow, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs,
    sq_sqrt q.2.coe_nonneg]; ring

theorem measurable_shift : Measurable fun p : ℝ × (E × ℝ≥0) => O.shift p.1 p.2 := by
  have := O.mu
  unfold shift; fun_prop

/-- **The information of one answer.** The oracle of noisy scores has the information `b |u(x)|²` about `ε` in the answer to the
question `(x, b)`. -/
theorem informed : Informed (stdGaussian E) O.ans (1 : ℝ) (fun t _ q z => lik (O.shift t q) z) O.gain 1 where
  mG := O.measurable_ans
  mΛ t := by
    have h : Measurable fun p : (ℝ × (E × ℝ≥0)) × E => O.shift t p.1.2 :=
      O.measurable_shift.comp (f := fun p : (ℝ × (E × ℝ≥0)) × E => (t, p.1.2)) (by fun_prop)
    unfold lik; fun_prop
  nn t θ q z := (exp_pos _).le
  mb := O.measurable_gain
  b0 := O.gain_nonneg
  law t θ q F hF := by
    have m : Measurable fun z : E => F (O.ans θ q z) :=
      hF.comp (O.measurable_ans.comp (f := fun z : E => ((θ, q), z)) (by fun_prop))
    rw [← lik_shift (O.shift t q) m]
    refine lintegral_congr fun z => ?_
    rw [smul_eq_mul, mul_one, O.ans_shift]; rfl
  info := by
    refine ⟨fun t => t ^ 2, ?_, .of_forall fun t => ⟨sq_nonneg t, fun θ q => ?_⟩⟩
    · refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (div_self (pow_ne_zero 2 ht)).symm
    · rw [lik_sq, O.norm_shift]

end Family

namespace Method
variable (M : Method E) (O : Family E)

/-- The probability space of a run: the start and the independent standard Gaussian vectors in the answers. -/
noncomputable def P : Measure (M.W × (ℕ → E)) := M.start.prod (draws (stdGaussian E))

instance : IsProbabilityMeasure M.P := by unfold P; infer_instance

/-- The first `n` answers of the run at the parameter `ε`, followed by zeros. -/
noncomputable def hist (ε : ℝ) (n : ℕ) (ω : M.W × (ℕ → E)) : ℕ → E := run M.rule (O.ans ε) 0 ω.1 ω.2 n

/-- The question with the number `k` of the run at the parameter `ε`: a point and a batch size. -/
noncomputable def ask (ε : ℝ) (k : ℕ) (ω : M.W × (ℕ → E)) : E × ℝ≥0 := M.rule k (ω.1, M.hist O ε k ω)

/-- All answers of the run at the parameter `ε`. -/
noncomputable def answers (ε : ℝ) (ω : M.W × (ℕ → E)) : ℕ → E := fun k => O.ans ε (M.ask O ε k ω) (ω.2 k)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem hist_eq (ε : ℝ) (n : ℕ) (ω : M.W × (ℕ → E)) : M.hist O ε n ω = fun j => if j < n then M.answers O ε ω j else 0 := by
  induction n with
  | zero => ext j; simp [hist, run]
  | succ n ih =>
    ext j
    rw [hist, run_succ, ← hist, Function.update_apply]
    by_cases h : j = n
    · subst h; simp [answers, ask]
    · rw [if_neg h, ih]
      simp only [show j < n + 1 ↔ j < n by omega]

theorem measurable_hist (n : ℕ) : Measurable fun p : ℝ × (M.W × (ℕ → E)) => M.hist O p.1 n p.2 :=
  measurable_run (a₀ := (0 : E)) O.measurable_ans M.mr measurable_fst (by fun_prop) n fun j _ => by fun_prop

theorem measurable_ask (k : ℕ) : Measurable fun p : ℝ × (M.W × (ℕ → E)) => M.ask O p.1 k p.2 :=
  (M.mr k).comp ((by fun_prop : Measurable fun p : ℝ × (M.W × (ℕ → E)) => p.2.1).prodMk (M.measurable_hist O k))

theorem measurable_answers : Measurable fun p : ℝ × (M.W × (ℕ → E)) => M.answers O p.1 p.2 := by
  refine measurable_pi_iff.mpr fun k => ?_
  exact O.measurable_ans.comp ((measurable_fst.prodMk (M.measurable_ask O k)).prodMk
    (by fun_prop : Measurable fun p : ℝ × (M.W × (ℕ → E)) => p.2.2 k))

/-- The information of the first `n` answers of the run at the parameter `ε`. -/
noncomputable def gained (ε : ℝ) (n : ℕ) (ω : M.W × (ℕ → E)) : ℝ := ∑ k ∈ range n, O.gain (M.ask O ε k ω)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem gained_nonneg (ε : ℝ) (n : ℕ) (ω : M.W × (ℕ → E)) : 0 ≤ M.gained O ε n ω := sum_nonneg fun _ _ => O.gain_nonneg _

theorem measurable_gained (n : ℕ) : Measurable fun p : ℝ × (M.W × (ℕ → E)) => M.gained O p.1 n p.2 :=
  Finset.measurable_fun_sum _ fun k _ => O.measurable_gain.comp (M.measurable_ask O k)

/-- The derivative of the logarithm of the likelihood ratio at `ε = 0`, for the run at the parameter zero. -/
noncomputable def score (n : ℕ) (ω : M.W × (ℕ → E)) : ℝ := ∑ k ∈ range n, ⟪ω.2 k, O.shift 1 (M.ask O 0 k ω)⟫

theorem measurable_score (n : ℕ) : Measurable (M.score O n) := by
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  have h1 : Measurable fun ω : M.W × (ℕ → E) => M.ask O 0 k ω :=
    (M.measurable_ask O k).comp (f := fun ω : M.W × (ℕ → E) => ((0 : ℝ), ω)) (by fun_prop)
  have h2 : Measurable fun ω : M.W × (ℕ → E) => O.shift 1 (M.ask O 0 k ω) :=
    O.measurable_shift.comp (f := fun ω : M.W × (ℕ → E) => ((1 : ℝ), M.ask O 0 k ω)) (by fun_prop)
  fun_prop

/-- The likelihood ratio of the first `n` answers at `ε` with respect to those at zero. -/
noncomputable def ratio (ε : ℝ) (n : ℕ) (ω : M.W × (ℕ → E)) : ℝ :=
  exp (ε * M.score O n ω - ε ^ 2 / 2 * M.gained O 0 n ω)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem lr_eq (ε : ℝ) (n : ℕ) (ω : M.W × (ℕ → E)) :
    lr M.rule (O.ans 0) 0 (fun q z => lik (O.shift ε q) z) n ω.1 ω.2 = M.ratio O ε n ω := by
  have e : ∀ k, lik (O.shift ε (M.ask O 0 k ω)) (ω.2 k) =
      exp (ε * ⟪ω.2 k, O.shift 1 (M.ask O 0 k ω)⟫ - ε ^ 2 / 2 * O.gain (M.ask O 0 k ω)) := fun k => by
    rw [lik, O.norm_shift]
    congr 1
    have : O.shift ε (M.ask O 0 k ω) = ε • O.shift 1 (M.ask O 0 k ω) := by
      unfold Family.shift; module
    rw [this, real_inner_smul_right]; ring
  unfold lr ratio score gained
  rw [mul_sum, mul_sum, ← sum_sub_distrib, exp_sum]
  exact prod_congr rfl fun k _ => e k

/-- **The law of the first `n` answers.** The run at the parameter `ε` has the law of the run at zero, weighted by the likelihood
ratio `exp (ε S - ε² J / 2)`. -/
theorem law (ε : ℝ) (n : ℕ) {F : M.W × (ℕ → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (ω.1, M.hist O ε n ω) ∂M.P = ∫⁻ ω, F (ω.1, M.hist O 0 n ω) * ENNReal.ofReal (M.ratio O ε n ω) ∂M.P := by
  have h := change_joint O.informed (μ := M.start) (Θ := fun _ => (0 : ℝ)) measurable_const M.mr 0 n ε hF
  simp only [smul_eq_mul, mul_one, zero_add] at h
  simp only [← M.lr_eq O]
  exact h

end Method

end RTS.InfoOracle
