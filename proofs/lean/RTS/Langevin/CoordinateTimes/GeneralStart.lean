import RTS.Langevin.CoordinateTimes.CoordinateAutocorrelation

/-!
# The noisy chain from a general start (paper: `thm:chain-times`)

The start has any law `μ` with a bounded exponential moment, and `law^[i] μ` is the law after `i` steps.

* `drift_all`: the exponential moments stay bounded at all times.
* `far`: after a fixed number of steps `(|X|², X·u)` stays close to the fixed point `(R, 0)` of the limit map with high
  probability, at every later time.
* `lagG`: `E |(X_0·X_k, X_0·u_k) - M^k (R, 0)|` is small whenever the first states are close to `(R, 0)` in this sense.
* `inv_iter`, `mean_run`, `cov_run`: for a start that is invariant under rotations, the covariance of the coordinates `x_i·e` and
  `x_{i+k}·e` is the mean of `X·E[X_k | s]` under the law after `i` steps.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.IatStart

open Sampler NoisyStep StepNoise StepMoments StepDrift Existence TextNoiseSym CoordPath CoordExist LimitLinear
  CoordStep CoordMoment
  IatPath IatNear IatSpan IatDecay IatLag IatCorr

variable {h σ T R : ℝ}

/-- **Drift**, for every exponent and at all times. -/
theorem drift_all (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) {t : ℝ} (ht : 0 < t) : ∃ b D₀ : ℝ, 0 < b ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ),
    Par E h σ T d κ ν → D₀ ≤ d → ∀ (s : E × Dir E) (j : ℕ),
      ∫⁻ ω, ENNReal.ofReal (exp (t * ‖(run (Φ h σ d κ ν) s ω j).1‖)) ∂seqL (NL E) ≤ ENNReal.ofReal (b * exp (t * ‖s.1‖)) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / (20 * (T + 1)) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θT : (T + 1) * θ ≤ 1 / 20 := by rw [hθ]; field_simp; norm_num
  obtain ⟨rs, rs0, H⟩ := two_step_drift (T := T) h0 hσ θ
  obtain ⟨p, hp⟩ : ∃ p, p = exp (-(t * h / 10)) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; exact exp_pos _
  have th : 0 < t * h := by positivity
  have p1 : p < 1 := by rw [hp]; exact exp_lt_one_iff.mpr (by linarith)
  obtain ⟨K, hK⟩ : ∃ K, K = 24 * exp 4 * exp (2 * t * h) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + p) / 2 := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; linarith
  have q1 : q < 1 := by rw [hq]; linarith
  obtain ⟨b1, hb1⟩ : ∃ b1, b1 = exp (t * (rs + 2 * h)) := ⟨_, rfl⟩
  have b10 : 0 < b1 := by rw [hb1]; exact exp_pos _
  have q2 : 0 < 1 - q := by linarith
  refine ⟨exp (t * h) * (1 + b1 / (1 - q)), log (2 * K / (1 - p)) / θ, by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd s j
  have mW : Measurable fun s : E × Dir E => ENNReal.ofReal (exp (t * ‖s.1‖)) :=
    (measurable_exp.comp ((measurable_norm.comp measurable_fst).const_mul t)).ennreal_ofReal
  have small' : 24 * exp 4 * exp (2 * t * h - θ * d) ≤ (1 - p) / 2 := by
    have a : log (2 * K / (1 - p)) ≤ θ * d := by rw [div_le_iff₀ θ0] at hd; linarith
    have x0 : 0 < 2 * K / (1 - p) := div_pos (by positivity) (by linarith)
    have b : exp (-(θ * d)) ≤ (1 - p) / (2 * K) := by
      calc exp (-(θ * d)) ≤ exp (-log (2 * K / (1 - p))) := exp_le_exp.mpr (by linarith)
        _ = _ := by rw [exp_neg, exp_log x0, inv_div]
    calc _ = K * exp (-(θ * d)) := by rw [hK, sub_eq_add_neg, exp_add]; ring
      _ ≤ K * ((1 - p) / (2 * K)) := mul_le_mul_of_nonneg_left b K0.le
      _ = _ := by field_simp
  have one : ∀ s : E × Dir E, (Op (Φ h σ d κ ν) (NL E))^[2] (fun s => ENNReal.ofReal (exp (t * ‖s.1‖))) s ≤
      ENNReal.ofReal b1 + ENNReal.ofReal q * ENNReal.ofReal (exp (t * ‖s.1‖)) := fun s => by
    rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add b10.le (by positivity)]
    rcases le_total rs ‖s.1‖ with hs | hs
    · have D := H E d κ ν P θ0 θT t ht.le s hs
      have e : (Op (Φ h σ d κ ν) (NL E))^[2] (fun s => ENNReal.ofReal (exp (t * ‖s.1‖))) =
          PP h σ d κ ν (PP h σ d κ ν fun s => ENNReal.ofReal (exp (t * ‖s.1‖))) := by
        change Op (Φ h σ d κ ν) (NL E) (Op (Φ h σ d κ ν) (NL E) _) = _
        rw [Op_PP (measurable_Op measurable_Φ mW), Op_PP mW]
      rw [e]
      refine D.trans (ENNReal.ofReal_le_ofReal ?_)
      have k : exp (-(t * h / 10)) + 24 * exp 4 * exp (2 * t * h - θ * d) ≤ q := by rw [← hp, hq]; linarith
      have := mul_le_mul_of_nonneg_right k (exp_pos (t * ‖s.1‖)).le
      linarith
    · rw [← lint_run measurable_Φ s mW]
      have k : ∀ ω, ENNReal.ofReal (exp (t * ‖(run (Φ h σ d κ ν) s ω 2).1‖)) ≤ ENNReal.ofReal b1 := fun ω => by
        refine ENNReal.ofReal_le_ofReal ?_
        have := run_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s ω 2
        push_cast at this
        rw [hb1]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht.le)
      have c : ∫⁻ _ : ℕ → E × E, ENNReal.ofReal b1 ∂seqL (NL E) = ENNReal.ofReal b1 := by simp
      refine ((lintegral_mono k).trans_eq c).trans (ENNReal.ofReal_le_ofReal ?_)
      have : 0 ≤ q * exp (t * ‖s.1‖) := by positivity
      linarith
  have m1 : ∀ i, Measurable fun ω : ℕ → E × E => ENNReal.ofReal (exp (t * ‖(run (Φ h σ d κ ν) s ω i).1‖)) :=
    fun i => mW.comp (measurable_from measurable_Φ s i)
  have even : ∀ i : ℕ, ∫⁻ ω, ENNReal.ofReal (exp (t * ‖(run (Φ h σ d κ ν) s ω (2 * i)).1‖)) ∂seqL (NL E) ≤
      ENNReal.ofReal (q ^ i * exp (t * ‖s.1‖) + b1 / (1 - q)) := by
    intro i
    induction i with
    | zero =>
      have : ∀ ω, run (Φ h σ d κ ν) s ω (2 * 0) = s := fun _ => rfl
      simp only [this, lintegral_const, measure_univ, mul_one, pow_zero, one_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ b1 / (1 - q) := by positivity
      linarith
    | succ i ih =>
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, lint_add measurable_Φ s mW (2 * i) 2]
      refine (lintegral_mono fun ω => one _).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (m1 (2 * i))]
      refine (add_le_add_right (mul_le_mul_right ih _) _).trans ?_
      rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add b10.le (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      field_simp; ring
  have ev2 : ∀ i : ℕ, ∫⁻ ω, ENNReal.ofReal (exp (t * ‖(run (Φ h σ d κ ν) s ω (2 * i)).1‖)) ∂seqL (NL E) ≤
      ENNReal.ofReal ((1 + b1 / (1 - q)) * exp (t * ‖s.1‖)) := fun i => by
    refine (even i).trans (ENNReal.ofReal_le_ofReal ?_)
    have a : q ^ i ≤ 1 := pow_le_one₀ q0 q1.le
    have b : 1 ≤ exp (t * ‖s.1‖) := one_le_exp (by positivity)
    have c : 0 ≤ b1 / (1 - q) := by positivity
    nlinarith [exp_pos (t * ‖s.1‖)]
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · refine (ev2 i).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    exact le_mul_of_one_le_left (by positivity) (one_le_exp th.le)
  · have pt : ∀ ω, ENNReal.ofReal (exp (t * ‖(run (Φ h σ d κ ν) s ω (2 * i + 1)).1‖)) ≤
        ENNReal.ofReal (exp (t * h)) * ENNReal.ofReal (exp (t * ‖(run (Φ h σ d κ ν) s ω (2 * i)).1‖)) := fun ω => by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      have := (step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 (run (Φ h σ d κ ν) s ω (2 * i)) (ω (2 * i))).1
      have e : (run (Φ h σ d κ ν) s ω (2 * i + 1)).1 = (step h σ d κ ν (run (Φ h σ d κ ν) s ω (2 * i)) (ω (2 * i))).1 := rfl
      rw [e]
      nlinarith
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_const_mul _ (m1 (2 * i))]
    refine (mul_le_mul_right (ev2 i) _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_assoc]

section laws

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d κ ν : ℝ} {μ : Measure (E × Dir E)} [IsProbabilityMeasure μ]

theorem prob_law' (i : ℕ) : IsProbabilityMeasure ((law (Φ h σ d κ ν) (NL E))^[i] μ) := prob_iter measurable_Φ i

/-- The laws at all times are invariant under rotations if the start is. -/
theorem inv_iter (inv : Inv μ) (i : ℕ) : Inv ((law (Φ h σ d κ ν) (NL E))^[i] μ) := by
  induction i with
  | zero => exact inv
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    haveI := prob_law' (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν) (μ := μ) i
    exact Pm_inv (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν) ih

/-- Means under the law after `i` steps. -/
theorem lint_iter' {f : E × Dir E → ℝ≥0∞} (hf : Measurable f) (i : ℕ) :
    ∫⁻ s, f s ∂(law (Φ h σ d κ ν) (NL E))^[i] μ = ∫⁻ s, ∫⁻ ω, f (run (Φ h σ d κ ν) s ω i) ∂seqL (NL E) ∂μ := by
  rw [lint_iter measurable_Φ hf i]
  exact lintegral_congr fun s => (lint_run measurable_Φ s hf i).symm

/-- The state at time `i` and the later noise. -/
theorem law_shift (i : ℕ) : (μ.prod (seqL (NL E))).map (fun p => (run (Φ h σ d κ ν) p.1 p.2 i, shift i p.2)) =
    ((law (Φ h σ d κ ν) (NL E))^[i] μ).prod (seqL (NL E)) := by
  rw [← iter_law measurable_Φ i]
  congr 1
  funext p
  rw [adv_iter]
  rfl

theorem law_state (i : ℕ) : (μ.prod (seqL (NL E))).map (fun p => run (Φ h σ d κ ν) p.1 p.2 i) =
    (law (Φ h σ d κ ν) (NL E))^[i] μ := by
  haveI := prob_law' (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν) (μ := μ) i
  have := congrArg (Measure.map Prod.fst) (law_shift (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν) (μ := μ) i)
  rwa [Measure.map_map measurable_fst (measurable_pair measurable_Φ i), Measure.map_fst_prod, measure_univ, one_smul] at this

/-- A coordinate has mean zero at every time if the start is invariant under rotations. -/
theorem mean_run (inv : Inv μ) (e : E) (i : ℕ) : ∫ p, coord h σ d κ ν e i p ∂μ.prod (seqL (NL E)) = 0 := by
  haveI := prob_law' (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν) (μ := μ) i
  have mf : Measurable fun s : E × Dir E => d * ⟪e, s.1⟫ := (measurable_const.inner measurable_fst).const_mul d
  have a := integral_map (μ := μ.prod (seqL (NL E)))
    (measurable_run (measurable_Φ (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν)) i).aemeasurable
    mf.aestronglyMeasurable
  rw [law_state] at a
  have t := int_rot (inv_iter (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν) inv i)
    (LinearIsometryEquiv.neg ℝ) mf.aestronglyMeasurable
  have e1 : ∀ s : E × Dir E, d * ⟪e, (rotS (LinearIsometryEquiv.neg ℝ) s).1⟫ = -(d * ⟪e, s.1⟫) := fun s => by
    change d * ⟪e, -s.1⟫ = _
    rw [inner_neg_right]; ring
  simp only [e1, integral_neg] at t
  refine a.symm.trans ?_
  linarith

/-- **Covariances of a coordinate at two times**, from a start that is invariant under rotations. -/
theorem cov_run (h0 : 0 < h) (hD : d ^ 2 = Module.finrank ℝ E) (inv : Inv μ) (i k : ℕ)
    (ie : Integrable (fun s : E × Dir E => exp (2 * ‖s.1‖)) ((law (Φ h σ d κ ν) (NL E))^[i] μ)) {e : E} (he : ‖e‖ = 1) :
    cov[coord h σ d κ ν e i, coord h σ d κ ν e (i + k); μ.prod (seqL (NL E))] =
      ∫ s, ⟪s.1, cm h σ d κ ν k s⟫ ∂(law (Φ h σ d κ ν) (NL E))^[i] μ := by
  haveI := prob_law' (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν) (μ := μ) i
  rw [covariance, mean_run inv, mean_run inv, ← cov_id h0 hD (inv_iter inv i) ie he k, ← law_shift i]
  have mf : Measurable fun p : (E × Dir E) × (ℕ → E × E) => coord h σ d κ ν e 0 p * coord h σ d κ ν e k p :=
    (measurable_coord e 0).mul (measurable_coord e k)
  rw [integral_map (measurable_pair measurable_Φ i).aemeasurable mf.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change (coord h σ d κ ν e i p - 0) * (coord h σ d κ ν e (i + k) p - 0) = _
  rw [sub_zero, sub_zero]
  change _ = coord h σ d κ ν e i p * (d * ⟪e, (run (Φ h σ d κ ν) (run (Φ h σ d κ ν) p.1 p.2 i) (shift i p.2) k).1⟫)
  rw [coord, coord, run_add]
  rfl

theorem memLp_run (h0 : 0 < h) (ie : Integrable (fun s : E × Dir E => exp (2 * ‖s.1‖)) μ) (e : E) (i : ℕ) :
    MemLp (coord h σ d κ ν e i) 2 (μ.prod (seqL (NL E))) := by
  rw [memLp_two_iff_integrable_sq (measurable_coord e i).aestronglyMeasurable]
  have ih : 0 ≤ (i : ℝ) * h := by positivity
  obtain ⟨c, hc⟩ : ∃ c, c = (d * ‖e‖ * (1 + i * h)) ^ 2 := ⟨_, rfl⟩
  have i0 : Integrable (fun s : E × Dir E => c * (1 + ‖s.1‖) ^ 2) μ :=
    int_poly ie (by fun_prop) c (fun s => by rw [Real.norm_of_nonneg (by rw [hc]; positivity)]) (by rw [hc]; positivity)
  refine (i0.comp_fst (seqL (NL E))).mono' ((measurable_coord e i).pow_const 2).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity), hc, ← mul_pow, ← sq_abs (coord h σ d κ ν e i p)]
  have a := abs_real_inner_le_norm e (run (Φ h σ d κ ν) p.1 p.2 i).1
  have b := run_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 p.1 p.2 i
  have n0 := norm_nonneg p.1.1
  have c1 : |coord h σ d κ ν e i p| ≤ |d| * (‖e‖ * (‖p.1.1‖ + i * h)) := by
    rw [coord, abs_mul]
    exact mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))) (abs_nonneg _)
  have c2 : |d| * (‖e‖ * (‖p.1.1‖ + i * h)) ≤ |d * ‖e‖ * (1 + i * h) * (1 + ‖p.1.1‖)| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg e), abs_of_nonneg (by positivity : 0 ≤ 1 + (i : ℝ) * h),
      abs_of_nonneg (by positivity : 0 ≤ 1 + ‖p.1.1‖), mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (abs_nonneg _)
    nlinarith
  calc |coord h σ d κ ν e i p| ^ 2 ≤ |d * ‖e‖ * (1 + i * h) * (1 + ‖p.1.1‖)| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (c1.trans c2) 2
    _ = _ := sq_abs _

end laws

end RTS.IatStart
