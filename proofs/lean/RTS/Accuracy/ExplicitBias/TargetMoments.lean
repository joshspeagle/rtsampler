import RTS.Accuracy.ExplicitBias.NormalMixtureLipschitz
import RTS.Accuracy.Contraction.StronglyLogConcave
import RTS.Directional.MiniBatchBias.MiniBatchTorusSpace

/-!
# Moments of the target (paper: `thm:explicit-bias`)

For a target `π ∝ e^{-U}` with curvature between `m` and `M` and mode `x₀`, `lower` bounds `U` from below by a quadratic function, so every
function of polynomial growth is integrable (`int_poly`). Integration by parts gives `E |∇U|² ≤ M D` (`score_sq`). The section `pair` collects
the moments of a point of the target together with an independent normal velocity.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.NearMom

open RateTarget

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {m M : ℝ} {x₀ : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Quadratic growth of the potential.** -/
theorem lower [CompleteSpace E] (T : Tgt s m M) (hx : s x₀ = 0) (gr : ∀ x, HasGradientAt U (-(s x)) x) (x : E) :
    U x₀ + m / 2 * ‖x - x₀‖ ^ 2 ≤ U x := by
  obtain ⟨d, hd⟩ : ∃ d, d = x - x₀ := ⟨_, rfl⟩
  have der : ∀ t : ℝ, HasDerivAt (fun t : ℝ => U (x₀ + t • d) - m / 2 * ‖d‖ ^ 2 * t ^ 2) (-⟪s (x₀ + t • d), d⟫ - m * ‖d‖ ^ 2 * t) t := fun t => by
    have l : HasDerivAt (fun t : ℝ => x₀ + t • d) d t := by simpa using ((hasDerivAt_id t).smul_const d).const_add x₀
    have a := (gr (x₀ + t • d)).hasFDerivAt.comp_hasDerivAt t l
    simp only [InnerProductSpace.toDual_apply_apply, inner_neg_left, Function.comp_def] at a
    refine (a.sub ((hasDerivAt_pow 2 t).const_mul (m / 2 * ‖d‖ ^ 2))).congr_deriv ?_
    push_cast; ring
  have mo : MonotoneOn (fun t : ℝ => U (x₀ + t • d) - m / 2 * ‖d‖ ^ 2 * t ^ 2) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t _ => (der t).continuousAt.continuousWithinAt)
      (fun t _ => (der t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(der t).deriv]
    have h := T.mono (x₀ + t • d) x₀
    rw [hx, zero_sub, add_sub_cancel_left, norm_smul, inner_neg_left, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs] at h
    have : 0 ≤ t * (-⟪s (x₀ + t • d), d⟫ - m * ‖d‖ ^ 2 * t) := by nlinarith
    exact nonneg_of_mul_nonneg_right this ht.1
  have := mo (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [zero_smul, add_zero, one_smul] at this
  rw [hd, add_sub_cancel] at this
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
theorem U_cont (gr : ∀ x, HasGradientAt U (-(s x)) x) : Continuous U := continuous_iff_continuousAt.mpr fun x => (gr x).hasFDerivAt.continuousAt

/-- Polynomials times the density. -/
theorem int_dens (T : Tgt s m M) (hx : s x₀ = 0) (gr : ∀ x, HasGradientAt U (-(s x)) x) {f : E → ℝ} (mf : Measurable f) {B : ℝ} {k : ℕ}
    (hf : ∀ x, |f x| ≤ B * (1 + ‖x - x₀‖) ^ k) : Integrable (fun x => exp (-U x) * f x) (volume : Measure E) := by
  have m0 := T.m0
  have i := ((MinibatchInstances.gauss_int (E := E) (c := m / 4) (by positivity)).comp_sub_right x₀).const_mul
    (B * (k.factorial * exp (1 + 1 / m)) * exp (-U x₀))
  have cU := U_cont gr
  have B0 : 0 ≤ B := by have := (abs_nonneg _).trans (hf x₀); simpa using this
  refine i.mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  have h1 := lower T hx gr x
  have r0 := norm_nonneg (x - x₀)
  have h2 : (1 + ‖x - x₀‖) ^ k ≤ k.factorial * exp (1 + 1 / m) * exp (m / 4 * ‖x - x₀‖ ^ 2) := by
    refine (ChainSmooth.pow_le_exp r0 k).trans ?_
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    have : 0 ≤ (m * ‖x - x₀‖ / 2 - 1) ^ 2 / m := by positivity
    have e : (m * ‖x - x₀‖ / 2 - 1) ^ 2 / m = m / 4 * ‖x - x₀‖ ^ 2 - ‖x - x₀‖ + 1 / m := by field_simp; ring
    linarith
  calc exp (-U x) * |f x| ≤ exp (-U x₀ - m / 2 * ‖x - x₀‖ ^ 2) * (B * (k.factorial * exp (1 + 1 / m) * exp (m / 4 * ‖x - x₀‖ ^ 2))) :=
        mul_le_mul (exp_le_exp.mpr (by linarith)) ((hf x).trans (mul_le_mul_of_nonneg_left h2 B0)) (abs_nonneg _) (exp_pos _).le
    _ = B * (k.factorial * exp (1 + 1 / m)) * exp (-U x₀) * exp (-(m / 4) * ‖x - x₀‖ ^ 2) := by
        have : exp (-U x₀ - m / 2 * ‖x - x₀‖ ^ 2) * exp (m / 4 * ‖x - x₀‖ ^ 2) = exp (-U x₀) * exp (-(m / 4) * ‖x - x₀‖ ^ 2) := by
          rw [← exp_add, ← exp_add]; congr 1; ring
        calc _ = B * (k.factorial * exp (1 + 1 / m)) * (exp (-U x₀ - m / 2 * ‖x - x₀‖ ^ 2) * exp (m / 4 * ‖x - x₀‖ ^ 2)) := by ring
          _ = _ := by rw [this]; ring

theorem int_exp (T : Tgt s m M) (hx : s x₀ = 0) (gr : ∀ x, HasGradientAt U (-(s x)) x) : Integrable (fun x => exp (-U x)) (volume : Measure E) :=
  (int_dens T hx gr (f := fun _ => 1) measurable_const (B := 1) (k := 0) fun x => by simp).congr (.of_forall fun x => mul_one _)

variable {pr : Measure E}

/-- The target is a probability law. -/
theorem prob (T : Tgt s m M) (hx : s x₀ = 0) (gr : ∀ x, HasGradientAt U (-(s x)) x) (hp : pr = volume.tilted fun x => -U x) :
    IsProbabilityMeasure pr := by rw [hp]; exact isProbabilityMeasure_tilted (int_exp T hx gr)

theorem int_poly (T : Tgt s m M) (hx : s x₀ = 0) (gr : ∀ x, HasGradientAt U (-(s x)) x) (hp : pr = volume.tilted fun x => -U x) {f : E → ℝ}
    (mf : Measurable f) {B : ℝ} {k : ℕ} (hf : ∀ x, |f x| ≤ B * (1 + ‖x - x₀‖) ^ k) : Integrable f pr := by
  rw [hp, integrable_tilted_iff (int_exp T hx gr)]
  exact int_dens T hx gr mf hf

theorem mean (hp : pr = volume.tilted fun x => -U x) (f : E → ℝ) : ∫ x, f x ∂pr = (∫ x, exp (-U x))⁻¹ * ∫ x, exp (-U x) * f x := by
  rw [hp, integral_tilted, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by simp only [smul_eq_mul]; ring)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem s_le (T : Tgt s m M) (hx : s x₀ = 0) (x : E) : ‖s x‖ ≤ M * ‖x - x₀‖ := by
  have := T.lip x₀ x
  rwa [hx, sub_zero, norm_sub_rev] at this

/-- **The mean square of the gradient.** -/
theorem score_sq (T : Tgt s m M) (hx : s x₀ = 0) (gr : ∀ x, HasGradientAt U (-(s x)) x) (hp : pr = volume.tilted fun x => -U x)
    {Ds : E → E →L[ℝ] E} (hs : ∀ x, HasFDerivAt s (Ds x) x) (hM : ∀ x, ‖Ds x‖ ≤ M) :
    Integrable (fun x => ‖s x‖ ^ 2) pr ∧ ∫ x, ‖s x‖ ^ 2 ∂pr ≤ M * Module.finrank ℝ E := by
  have cs : Continuous s := continuous_iff_continuousAt.mpr fun x => (hs x).continuousAt
  have M0 : 0 ≤ M := T.m0.le.trans T.mM
  have cU := U_cont gr
  have P := prob T hx gr hp
  have in1 : ∀ e x, |⟪s x, e⟫| ≤ M * ‖e‖ * (1 + ‖x - x₀‖) ^ 1 := fun e x => by
    have a := (abs_real_inner_le_norm (s x) e).trans (mul_le_mul_of_nonneg_right (s_le T hx x) (norm_nonneg e))
    have := mul_nonneg M0 (norm_nonneg e)
    rw [pow_one]; nlinarith
  have in2 : ∀ e x, |⟪s x, e⟫ ^ 2| ≤ (M * ‖e‖) ^ 2 * (1 + ‖x - x₀‖) ^ 2 := fun e x => by
    rw [abs_pow, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((in1 e x).trans (le_of_eq (by ring))) 2
  have fd : ∀ e x, HasFDerivAt (fun x => ⟪s x, e⟫) ((innerSL ℝ e).comp (Ds x)) x := fun e x => by
    refine ((innerSL ℝ e).hasFDerivAt.comp x (hs x)).congr_of_eventuallyEq (.of_forall fun x => ?_)
    simp [real_inner_comm]
  have fg : ∀ x, HasFDerivAt (fun x => exp (-U x)) (exp (-U x) • -(InnerProductSpace.toDual ℝ E (-(s x)))) x := fun x =>
    (gr x).hasFDerivAt.neg.exp
  have bd : ∀ e x, |⟪Ds x e, e⟫| ≤ M * ‖e‖ ^ 2 := fun e x => (abs_real_inner_le_norm _ _).trans (by
    calc _ ≤ (M * ‖e‖) * ‖e‖ := by gcongr; exact ((Ds x).le_opNorm e).trans (by gcongr; exact hM x)
      _ = _ := by ring)
  have mDs : ∀ e, Measurable fun x => ⟪Ds x e, e⟫ := fun e => by
    have : (fun x => ⟪Ds x e, e⟫) = fun x => fderiv ℝ (fun x => ⟪s x, e⟫) x e := funext fun x => by
      rw [(fd e x).fderiv]; simp [real_inner_comm]
    rw [this]; exact measurable_fderiv_apply_const ℝ _ e
  have j1 : ∀ e, Integrable (fun x => ⟪s x, e⟫ ^ 2) pr := fun e => int_poly T hx gr hp (by fun_prop) (in2 e)
  have key : ∀ e, ∫ x, ⟪s x, e⟫ ^ 2 ∂pr ≤ M * ‖e‖ ^ 2 := fun e => by
    have f1 : ∀ x, fderiv ℝ (fun x => ⟪s x, e⟫) x e = ⟪Ds x e, e⟫ := fun x => by rw [(fd e x).fderiv]; simp [real_inner_comm]
    have f2 : ∀ x, fderiv ℝ (fun x => exp (-U x)) x e = exp (-U x) * ⟪s x, e⟫ := fun x => by rw [(fg x).fderiv]; simp
    have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E)) (𝕜 := ℝ) (f := fun x => ⟪s x, e⟫)
      (g := fun x => exp (-U x)) (v := e)
      ((int_dens T hx gr (mDs e) (B := M * ‖e‖ ^ 2) (k := 0) fun x => by rw [pow_zero, mul_one]; exact bd e x).congr
        (.of_forall fun x => by simp only [f1]; ring))
      ((int_dens T hx gr (by fun_prop) (in2 e)).congr (.of_forall fun x => by simp only [f2]; ring))
      ((int_dens T hx gr (by fun_prop) (in1 e)).congr (.of_forall fun x => mul_comm _ _))
      (fun x _ => (fd e x).differentiableAt) (fun x _ => (fg x).differentiableAt)
    have e1 : ∫ x, exp (-U x) * ⟪s x, e⟫ ^ 2 = -∫ x, exp (-U x) * ⟪Ds x e, e⟫ := by
      calc _ = ∫ x, ⟪s x, e⟫ * fderiv ℝ (fun x => exp (-U x)) x e := integral_congr_ae (.of_forall fun x => by simp only [f2]; ring)
        _ = _ := ibp
        _ = _ := by congr 1; exact integral_congr_ae (.of_forall fun x => by simp only [f1]; ring)
    have e2 : ∫ x, ⟪s x, e⟫ ^ 2 ∂pr = ∫ x, -⟪Ds x e, e⟫ ∂pr := by
      rw [mean hp, mean hp, e1]; simp only [mul_neg, integral_neg]
    rw [e2]
    have i2 : Integrable (fun x => -⟪Ds x e, e⟫) pr := int_poly T hx gr hp (mDs e).neg (B := M * ‖e‖ ^ 2) (k := 0) fun x => by
      rw [abs_neg, pow_zero, mul_one]; exact bd e x
    refine (integral_mono i2 (integrable_const (M * ‖e‖ ^ 2)) fun x => (neg_le_abs _).trans (bd e x)).trans (le_of_eq (by simp))
  have e : ∀ x, ‖s x‖ ^ 2 = ∑ i, ⟪s x, stdOrthonormalBasis ℝ E i⟫ ^ 2 := fun x => by
    rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right (s x)]
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => j1 _, ?_⟩
  rw [integral_finsetSum _ fun i _ => j1 _]
  refine (sum_le_sum fun i _ => key _).trans (le_of_eq ?_)
  simp [mul_comm]

section pair

variable [IsProbabilityMeasure pr]

/-- Integrals of products of a function of the position and a function of the velocity. -/
theorem prod_int {f g : E → ℝ} (hf : Integrable f pr) (hg : Integrable g (stdGaussian E)) :
    Integrable (fun p : E × E => f p.1 * g p.2) (pr.prod (stdGaussian E)) ∧
      ∫ p, f p.1 * g p.2 ∂pr.prod (stdGaussian E) = (∫ x, f x ∂pr) * ∫ v, g v ∂stdGaussian E := ⟨hf.mul_prod hg, integral_prod_mul f g⟩

theorem fst_int {f : E → ℝ} (hf : Integrable f pr) :
    Integrable (fun p : E × E => f p.1) (pr.prod (stdGaussian E)) ∧ ∫ p, f p.1 ∂pr.prod (stdGaussian E) = ∫ x, f x ∂pr := by
  obtain ⟨a, b⟩ := prod_int hf (integrable_const (μ := stdGaussian E) (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at a b
  exact ⟨a, b⟩

theorem snd_int {g : E → ℝ} (hg : Integrable g (stdGaussian E)) :
    Integrable (fun p : E × E => g p.2) (pr.prod (stdGaussian E)) ∧ ∫ p, g p.2 ∂pr.prod (stdGaussian E) = ∫ v, g v ∂stdGaussian E := by
  obtain ⟨a, b⟩ := prod_int (integrable_const (μ := pr) (1 : ℝ)) hg
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at a b
  exact ⟨a, b⟩

end pair

end RTS.NearMom
