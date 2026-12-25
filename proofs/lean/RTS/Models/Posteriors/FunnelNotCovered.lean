import RTS.Models.Posteriors.FunnelLaw
import RTS.Models.Posteriors.NormalPriorBlocks

/-!
# The centered funnel without observations is not covered (paper: `prop:funnel`)

* `grad_tendsto`: the gradient of the potential of every model tends to infinity.
* `not_model`: the gradient of the funnel stays bounded along a path to infinity. So no vector field makes the funnel a model.
* `no_poincare`: the law of the funnel has no Poincaré inequality, not even for smooth functions with compact support. The test functions are
  odd powers of one coordinate of the effects (`violation`), cut off far out (`cutoff`).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Module WithLp
open scoped RealInnerProductSpace ENNReal ContDiff NNReal

namespace RTS.MdlHierFunnel

open MdlDefs MdlNetPrior MdlHierFunnelLaw

section gradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The gradient of the potential of a model tends to infinity.** -/
theorem grad_tendsto {L : E → ℝ} {F : E → E} (h : Model L F) : Tendsto (fun x => ‖fderiv ℝ L x‖ ^ 2) (cocompact E) atTop := by
  obtain ⟨α, α0, hα⟩ := h.inw
  refine tendsto_atTop_mono (fun x => ?_) (hα.const_mul_atTop (show 0 < 4 * α by positivity))
  have h1 := (le_abs_self _).trans ((fderiv ℝ L x).le_opNorm (F x))
  nlinarith [sq_nonneg (‖fderiv ℝ L x‖ - 2 * α * ‖F x‖)]

/-- The derivative of the funnel. -/
theorem fderiv_pot {w : ℝ} {c : ℝ} (hd : Differentiable ℝ fun x : WithLp 2 (E × ℝ) => c + pot w x) (x v : WithLp 2 (E × ℝ)) :
    fderiv ℝ (fun x : WithLp 2 (E × ℝ) => c + pot w x) x v = ⟪x.fst, v.fst⟫ * exp (-2 * x.snd) +
      (finrank ℝ E + x.snd / w - ‖x.fst‖ ^ 2 * exp (-2 * x.snd)) * v.snd := by
  refine fderiv_of_line (hd x) (HasDerivAt.const_add c ?_)
  have h1 : HasDerivAt (fun t : ℝ => x.fst + t • v.fst) v.fst 0 := by
    simpa using! ((hasDerivAt_id (0 : ℝ)).smul_const v.fst).const_add x.fst
  have h2 : HasDerivAt (fun t : ℝ => x.snd + t * v.snd) v.snd 0 := by
    simpa using! ((hasDerivAt_id (0 : ℝ)).mul_const v.snd).const_add x.snd
  have h3 := (((h1.norm_sq.mul (h2.const_mul (-2)).exp).div_const 2).add (h2.const_mul (finrank ℝ E : ℝ))).add
    ((h2.pow 2).div_const (2 * w))
  refine h3.congr_deriv ?_
  simp only [zero_smul, zero_mul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [mul_assoc 2 x.snd, mul_div_mul_left _ _ two_ne_zero]
  ring

/-- **The funnel is not a model**, for any vector field. -/
theorem not_model [FiniteDimensional ℝ E] [Nontrivial E] {w : ℝ} (w0 : 0 < w) (c : ℝ) (F : WithLp 2 (E × ℝ) → WithLp 2 (E × ℝ)) :
    ¬ Model (fun x : WithLp 2 (E × ℝ) => c + pot w x) F := fun h => by
  haveI : ProperSpace (WithLp 2 (E × ℝ)) := FiniteDimensional.proper_real _
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hd : Differentiable ℝ fun x : WithLp 2 (E × ℝ) => c + pot w x := h.smooth.differentiable (by simp)
  have hp : Tendsto (fun T : ℝ => (toLp 2 ((√(finrank ℝ E + T / w) * exp T) • e, T) : WithLp 2 (E × ℝ))) atTop
      (cocompact (WithLp 2 (E × ℝ))) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 (tendsto_atTop_mono (fun T => ?_) tendsto_id)
    rw [dist_zero_right]
    have h1 := prod_norm_sq_eq_of_L2 (toLp 2 ((√(finrank ℝ E + T / w) * exp T) • e, T) : WithLp 2 (E × ℝ))
    have h2 : ‖T‖ ^ 2 ≤ ‖(toLp 2 ((√(finrank ℝ E + T / w) * exp T) • e, T) : WithLp 2 (E × ℝ))‖ ^ 2 := by
      rw [h1]; exact le_add_of_nonneg_left (sq_nonneg _)
    exact (le_abs_self T).trans (le_of_sq_le_sq h2 (norm_nonneg _))
  obtain ⟨T, hT, T0⟩ := (((grad_tendsto h).comp hp).eventually_gt_atTop (finrank ℝ E + 1 / w) |>.and
    (eventually_ge_atTop (0 : ℝ))).exists
  refine absurd hT (not_lt.2 ?_)
  have q0 : 0 ≤ finrank ℝ E + T / w := by positivity
  have n1 : ‖(√(finrank ℝ E + T / w) * exp T) • e‖ = √(finrank ℝ E + T / w) * exp T := by
    rw [norm_smul, he, mul_one, norm_eq_abs, abs_of_nonneg (by positivity)]
  have n2 : (√(finrank ℝ E + T / w) * exp T) ^ 2 * exp (-2 * T) = finrank ℝ E + T / w := by
    rw [mul_pow, sq_sqrt q0, ← exp_nat_mul, mul_assoc, ← exp_add]
    simp
  have b : ‖fderiv ℝ (fun x : WithLp 2 (E × ℝ) => c + pot w x) (toLp 2 ((√(finrank ℝ E + T / w) * exp T) • e, T))‖ ≤
      √(finrank ℝ E + T / w) * exp (-T) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderiv_pot hd]
    change |⟪(√(finrank ℝ E + T / w) * exp T) • e, v.fst⟫ * exp (-2 * T) +
      (finrank ℝ E + T / w - ‖(√(finrank ℝ E + T / w) * exp T) • e‖ ^ 2 * exp (-2 * T)) * v.snd| ≤ _
    rw [n1, n2, sub_self, zero_mul, add_zero, abs_mul, abs_exp]
    have h1 := (abs_real_inner_le_norm ((√(finrank ℝ E + T / w) * exp T) • e) v.fst)
    rw [n1] at h1
    have h2 : ‖v.fst‖ ≤ ‖v‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [prod_norm_sq_eq_of_L2 v]; exact le_add_of_nonneg_right (sq_nonneg _)
    calc _ ≤ √(finrank ℝ E + T / w) * exp T * ‖v.fst‖ * exp (-2 * T) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = √(finrank ℝ E + T / w) * (exp T * exp (-2 * T)) * ‖v.fst‖ := by ring
      _ = √(finrank ℝ E + T / w) * exp (-T) * ‖v.fst‖ := by rw [← exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) b 2).trans ?_
  rw [mul_pow, sq_sqrt q0, ← exp_nat_mul]
  have e1 : exp ((2 : ℕ) * -T) ≤ 1 := exp_le_one_iff.2 (by push_cast; linarith)
  have e2 : T * exp ((2 : ℕ) * -T) ≤ 1 := by
    have h1 := add_one_le_exp (2 * T)
    have h2 : exp ((2 : ℕ) * -T) * exp (2 * T) = 1 := by rw [← exp_add]; push_cast; ring_nf; simp
    nlinarith [exp_pos ((2 : ℕ) * -T)]
  have e3 : (finrank ℝ E + T / w) * exp ((2 : ℕ) * -T) = finrank ℝ E * exp ((2 : ℕ) * -T) + T * exp ((2 : ℕ) * -T) / w := by ring
  rw [e3]
  exact add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) e1) (div_le_div_of_nonneg_right e2 w0.le)

end gradient

section cut
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  {μ : Measure W} [IsProbabilityMeasure μ]

/-- **Cutoff.** If a smooth function with finite second moments violates the Poincaré inequality with the constant `C`, then so does a smooth
function with compact support. -/
theorem cutoff {f : W → ℝ} (hf : ContDiff ℝ ∞ f) (h2 : MemLp f 2 μ) (h3 : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ) {C : ℝ}
    (h : C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ < Var[f; μ]) : ∃ g : W → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ < Var[g; μ] := by
  let χ : ContDiffBump (0 : W) := ⟨1, 2, one_pos, one_lt_two⟩
  have sχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨M, hM⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous (sχ.continuous_fderiv (by simp))
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have c0 : ∀ n : ℕ, 0 < (1 : ℝ) / (n + 1) := fun n => by positivity
  have c1 : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let g : ℕ → W → ℝ := fun n x => χ (((1 : ℝ) / (n + 1)) • x) * f x
  have sg : ∀ n, ContDiff ℝ ∞ (g n) := fun n => (sχ.comp (contDiff_const_smul _)).mul hf
  have b1 : ∀ n x, |g n x| ≤ |f x| := fun n x => by
    rw [abs_mul, abs_of_nonneg χ.nonneg]; exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one
  have dg : ∀ n x, fderiv ℝ (g n) x = χ (((1 : ℝ) / (n + 1)) • x) • fderiv ℝ f x +
      f x • (((1 : ℝ) / (n + 1)) • fderiv ℝ χ (((1 : ℝ) / (n + 1)) • x)) := fun n x => by
    have h1 : HasFDerivAt (fun x : W => χ (((1 : ℝ) / (n + 1)) • x)) (((1 : ℝ) / (n + 1)) • fderiv ℝ χ (((1 : ℝ) / (n + 1)) • x)) x := by
      have h2 := ((sχ.differentiable (by simp) (((1 : ℝ) / (n + 1)) • x)).hasFDerivAt).comp x
        ((ContinuousLinearMap.id ℝ W).hasFDerivAt.const_smul ((1 : ℝ) / (n + 1)))
      refine h2.congr_fderiv ?_
      ext v; simp
    exact (h1.mul (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  have b2 : ∀ n x, ‖fderiv ℝ (g n) x‖ ^ 2 ≤ 2 * ‖fderiv ℝ f x‖ ^ 2 + 2 * M ^ 2 * f x ^ 2 := fun n x => by
    have h1 : ‖fderiv ℝ (g n) x‖ ≤ ‖fderiv ℝ f x‖ + |f x| * M := by
      rw [dg]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_eq_abs, abs_of_nonneg χ.nonneg]; exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
      · rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_pos (c0 n)]
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) (c1 n)).trans (hM _)) (abs_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg (‖fderiv ℝ f x‖ - |f x| * M), sq_abs (f x)]
  have ev : ∀ x, ∀ᶠ n : ℕ in atTop, g n =ᶠ[𝓝 x] f := fun x => by
    obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ + 1)
    filter_upwards [eventually_ge_atTop N] with n hn
    filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
    have h1 : ‖y‖ ≤ n + 1 := by
      have h2 := norm_le_norm_add_norm_sub' y x
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have h3 : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith
    have h4 : χ (((1 : ℝ) / (n + 1)) • y) = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_eq_abs, abs_of_pos (c0 n), div_mul_eq_mul_div, one_mul]
      exact (div_le_one (by positivity)).2 h1)
    change χ _ * f y = f y
    rw [h4, one_mul]
  have i1 : Integrable f μ := h2.integrable one_le_two
  have i2 : Integrable (fun x => f x ^ 2) μ := h2.integrable_sq
  have m1 : ∀ n, AEStronglyMeasurable (g n) μ := fun n => (sg n).continuous.aestronglyMeasurable
  have l1 : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => |f x|) m1 i1.abs (fun n => .of_forall fun x => b1 n x)
      (.of_forall fun x => tendsto_const_nhds.congr' ((ev x).mono fun n hn => hn.eq_of_nhds.symm))
  have l2 : Tendsto (fun n => ∫ x, g n x ^ 2 ∂μ) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => f x ^ 2) (fun n => ((sg n).continuous.pow 2).aestronglyMeasurable) i2
      (fun n => .of_forall fun x => by
        rw [norm_eq_abs, abs_pow, ← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (b1 n x) 2)
      (.of_forall fun x => tendsto_const_nhds.congr' ((ev x).mono fun n hn => by simp only [hn.eq_of_nhds]))
  have l3 : Tendsto (fun n => ∫ x, ‖fderiv ℝ (g n) x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => 2 * ‖fderiv ℝ f x‖ ^ 2 + 2 * M ^ 2 * f x ^ 2)
      (fun n => (((sg n).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable) ((h3.const_mul 2).add (i2.const_mul _))
      (fun n => .of_forall fun x => by rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact b2 n x)
      (.of_forall fun x => tendsto_const_nhds.congr' ((ev x).mono fun n hn => by simp only [hn.fderiv_eq]))
  have vg : ∀ n, Var[g n; μ] = ∫ x, g n x ^ 2 ∂μ - (∫ x, g n x ∂μ) ^ 2 := fun n =>
    variance_eq_sub (h2.mono (m1 n) (.of_forall fun x => b1 n x))
  have l4 : Tendsto (fun n => Var[g n; μ]) atTop (𝓝 Var[f; μ]) := by
    simp only [vg]
    rw [variance_eq_sub h2]
    exact l2.sub (l1.pow 2)
  obtain ⟨n, hn⟩ := ((l3.const_mul C).eventually_lt l4 h).exists
  refine ⟨g n, sg n, ?_, hn⟩
  exact HasCompactSupport.mul_right (χ.hasCompactSupport.comp_smul (c0 n).ne')

/-- **Powers of a linear function.** If the moments of `⟪a, x⟫` grow fast enough, a power of this function violates the Poincaré inequality with
the constant `C`. -/
theorem violation {a : W} (ha : ‖a‖ ≤ 1) {k : ℕ} (i0 : Integrable (fun x => ⟪a, x⟫ ^ (2 * k)) μ)
    (i2 : Integrable (fun x => ⟪a, x⟫ ^ (2 * k + 2)) μ) (m1 : ∫ x, ⟪a, x⟫ ^ (k + 1) ∂μ = 0) {C : ℝ}
    (h : |C| * ((k + 1) ^ 2 * ∫ x, ⟪a, x⟫ ^ (2 * k) ∂μ) < ∫ x, ⟪a, x⟫ ^ (2 * k + 2) ∂μ) :
    ∃ g : W → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ < Var[g; μ] := by
  have sf : ContDiff ℝ ∞ fun x : W => ⟪a, x⟫ ^ (k + 1) := (contDiff_const.inner ℝ contDiff_id).pow _
  have hD : ∀ x : W, HasFDerivAt (fun x : W => ⟪a, x⟫ ^ (k + 1)) (((k + 1 : ℕ) * ⟪a, x⟫ ^ k) • innerSL ℝ a) x := fun x => by
    have h2 : HasFDerivAt (fun x : W => ⟪a, x⟫) (innerSL ℝ a) x := (innerSL ℝ a).hasFDerivAt
    simpa using h2.pow (k + 1)
  have nD : ∀ x : W, ‖fderiv ℝ (fun x : W => ⟪a, x⟫ ^ (k + 1)) x‖ ^ 2 ≤ (k + 1) ^ 2 * ⟪a, x⟫ ^ (2 * k) := fun x => by
    rw [(hD x).fderiv, norm_smul, mul_pow, norm_eq_abs, sq_abs, innerSL_apply_norm]
    refine (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans (le_of_eq ?_)
    push_cast; ring
  have mf : MemLp (fun x : W => ⟪a, x⟫ ^ (k + 1)) 2 μ :=
    (memLp_two_iff_integrable_sq sf.continuous.aestronglyMeasurable).2 (i2.congr (.of_forall fun x => by simp only; ring))
  have iD : Integrable (fun x : W => ‖fderiv ℝ (fun x : W => ⟪a, x⟫ ^ (k + 1)) x‖ ^ 2) μ :=
    (i0.const_mul ((k + 1 : ℝ) ^ 2)).mono' ((sf.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable (.of_forall fun x => by
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact nD x)
  refine cutoff sf mf iD ?_
  have e1 : ∫ x, ((fun x : W => ⟪a, x⟫ ^ (k + 1)) ^ 2) x ∂μ = ∫ x, ⟪a, x⟫ ^ (2 * k + 2) ∂μ :=
    integral_congr_ae (.of_forall fun x => by simp only [Pi.pow_apply]; ring)
  have e2 : ∫ x, ‖fderiv ℝ (fun x : W => ⟪a, x⟫ ^ (k + 1)) x‖ ^ 2 ∂μ ≤ (k + 1) ^ 2 * ∫ x, ⟪a, x⟫ ^ (2 * k) ∂μ := by
    rw [← integral_const_mul]; exact integral_mono iD (i0.const_mul _) nD
  have e3 : 0 ≤ ∫ x, ‖fderiv ℝ (fun x : W => ⟪a, x⟫ ^ (k + 1)) x‖ ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [variance_eq_sub mf, e1, m1]
  have h1 := (mul_le_mul_of_nonneg_right (le_abs_self C) e3).trans (mul_le_mul_of_nonneg_left e2 (abs_nonneg C))
  linarith

end cut

section poincare
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The funnel has no Poincaré inequality.** For every constant `C` there is a smooth function `g` with compact support whose variance is larger
than `C` times the mean of the squared norm of its gradient. -/
theorem no_poincare [Nontrivial E] {w : ℝ} (w0 : 0 < w) (C : ℝ) : ∃ g : WithLp 2 (E × ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂law w < Var[g; law w] := by
  haveI : IsProbabilityMeasure (law w : Measure (WithLp 2 (E × ℝ))) := by
    rw [law_eq w0]; exact (isProbabilityMeasure_map_iff measurable_push.aemeasurable).2 inferInstance
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨i, hi⟩ := exists_nat_gt (|C| / (2 * w ^ 2))
  rw [div_lt_iff₀ (by positivity)] at hi
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have na : ‖(toLp 2 (e, (0 : ℝ)) : WithLp 2 (E × ℝ))‖ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [prod_norm_sq_eq_of_L2]
    simp [he]
  have ea : ∀ x : WithLp 2 (E × ℝ), ⟪(toLp 2 (e, (0 : ℝ)) : WithLp 2 (E × ℝ)), x⟫ = ⟪x.fst, e⟫ := fun x => by
    rw [prod_inner_apply]
    simp [real_inner_comm]
  refine violation (a := toLp 2 (e, (0 : ℝ))) (k := 2 * i) na ?_ ?_ ?_ ?_
  · simp only [ea]; exact (law_moment w0 e _).1
  · simp only [ea]; exact (law_moment w0 e _).1
  · simp only [ea]; rw [(law_moment w0 e _).2, moment_odd he, zero_mul]
  · simp only [ea]
    rw [(law_moment w0 e _).2, (law_moment w0 e _).2, moment_succ he]
    have m0 := moment_even he (2 * i)
    generalize ∫ ξ, ⟪ξ, e⟫ ^ (2 * (2 * i)) ∂stdGaussian E = m at m0 ⊢
    push_cast
    -- the exponential wins
    have e1 : 2 * w ^ 2 * (4 * i + 1) ^ 2 ≤ exp (2 * w * (4 * i + 1)) := by
      have := quadratic_le_exp_of_nonneg (show 0 ≤ 2 * w * (4 * i + 1) by positivity)
      nlinarith [mul_nonneg w0.le i0]
    have e2 : exp (w * (2 * (2 * i) + 2) ^ 2 / 2) = exp (w * (2 * (2 * i)) ^ 2 / 2) * exp (2 * w * (4 * i + 1)) := by
      rw [← exp_add]; congr 1; ring
    have k1 : |C| * (2 * i + 1) ^ 2 < (4 * i + 1) * exp (2 * w * (4 * i + 1)) := by
      have h1 : |C| * (2 * i + 1) ^ 2 ≤ i * (2 * w ^ 2) * (2 * i + 1) ^ 2 := mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)
      have h2 : i * (2 * w ^ 2) * (2 * i + 1) ^ 2 < (4 * i + 1) * (2 * w ^ 2 * (4 * i + 1) ^ 2) := by
        have h3 : 0 < 2 * w ^ 2 := by positivity
        have h4 : (i : ℝ) * (2 * i + 1) ^ 2 < (4 * i + 1) * (4 * i + 1) ^ 2 := by
          nlinarith [mul_nonneg i0 i0, mul_nonneg i0 (mul_nonneg i0 i0)]
        nlinarith [mul_lt_mul_of_pos_left h4 h3]
      have h5 := mul_le_mul_of_nonneg_left e1 (show (0 : ℝ) ≤ 4 * i + 1 by positivity)
      linarith
    have p0 : 0 < m * exp (w * (2 * (2 * i)) ^ 2 / 2) := by positivity
    rw [e2]
    calc |C| * ((2 * i + 1) ^ 2 * (m * exp (w * (2 * (2 * i)) ^ 2 / 2)))
        = |C| * (2 * i + 1) ^ 2 * (m * exp (w * (2 * (2 * i)) ^ 2 / 2)) := by ring
      _ < (4 * i + 1) * exp (2 * w * (4 * i + 1)) * (m * exp (w * (2 * (2 * i)) ^ 2 / 2)) := mul_lt_mul_of_pos_right k1 p0
      _ = _ := by ring

end poincare

end RTS.MdlHierFunnel
