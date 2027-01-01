import RTS.Directional.NoiseLimit.SecondMomentLimit
import RTS.Concentration.FixedStep.ConditionalStepMean

/-!
# The noise limit of the step rule (paper: `thm:noise-limit`)

The mini-batch chain on a Gaussian target with a damping computed from the batch. `second_moments`: for every start with finite
second moments, the second moments converge geometrically to one limit with explicit bounds. `noise_limit`: for the damping
`1 - Z_b / 2`, a bound `ζ` on the eigenvalues of the batch covariance bounds the error of every variance, in any dimension and
for noise of any rank and distribution.
-/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.NoiseLimit

open DampCov DampLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B]

/-- One step: half drift, damped kick with the score `-H (y - m) + n` at the midpoint, half drift, partial refresh. -/
noncomputable def stp (H : E →L[ℝ] E) (m : E) (h c s : ℝ) (k : E →L[ℝ] E) (n : E) (w : (E × E) × E) : E × E :=
  let y := w.1.1 + (h / 2) • w.1.2
  let v := k w.1.2 + h • (-H (y - m) + n)
  (y + (h / 2) • v, c • v + s • w.2)

/-- The law after one step, from the law `X`. The batch `b` has probability `p b`. -/
noncomputable def nxt (p : B → ℝ) (K : B → E →L[ℝ] E) (H : E →L[ℝ] E) (n : B → E) (m : E) (h c s : ℝ) (X : Measure (E × E)) :
    Measure (E × E) :=
  ∑ b, ENNReal.ofReal (p b) • (X.prod (stdGaussian E)).map (stp H m h c s (K b) (n b))

/-- The linear function of the centered state with coefficients `z`. -/
noncomputable def lin (m : E) (z w : E × E) : ℝ := ⟪z.1, w.1 - m⟫ + ⟪z.2, w.2⟫

variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {n : B → E} {m : E} {h c s q : ℝ}

theorem stp_meas (k : E →L[ℝ] E) (e : E) : Measurable (stp H m h c s k e) := by unfold stp; fun_prop

theorem lin_meas (z : E × E) : Measurable (lin m z) := by unfold lin; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A linear function of the state after a step. -/
theorem lin_stp (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (k : E →L[ℝ] E) (n : E) (z : E × E) (w : (E × E) × E) : lin m z (stp H m h c s k n w) =
    lin m (z.1 - h • H (ee h c z), (h / 2) • (z.1 - h • H (ee h c z))) w.1 + ⟪s • z.2, w.2⟫ + (⟪ee h c z, k w.1.2⟫ + h * ⟪ee h c z, n⟫) :=
        by
  obtain ⟨⟨x, u⟩, ξ⟩ := w
  obtain ⟨e, he⟩ : ∃ e, e = ee h c z := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = x + (h / 2) • u - m := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = k u + h • (-H d + n) := ⟨_, rfl⟩
  have e1 : x - m + (h / 2) • u = d := by rw [hd]; abel
  have e2 : x + (h / 2) • u + (h / 2) • g - m = d + (h / 2) • g := by rw [hd]; abel
  have l : lin m z (stp H m h c s k n ((x, u), ξ)) = ⟪z.1, d⟫ + ⟪e, g⟫ + s * ⟪z.2, ξ⟫ := by
    simp only [lin, stp]
    rw [← hd, ← hg, e2, he, ee]
    simp only [inner_add_right, inner_add_left, real_inner_smul_left, real_inner_smul_right]; ring
  have r : lin m (z.1 - h • H e, (h / 2) • (z.1 - h • H e)) (x, u) = ⟪z.1, d⟫ - h * ⟪e, H d⟫ := by
    simp only [lin]
    rw [real_inner_smul_left, ← real_inner_smul_right, ← inner_add_right, e1, inner_sub_left, real_inner_smul_left, sH]
  rw [l, ← he, r, hg]
  simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left, inner_neg_right]; ring

theorem lin_step (S : Step p K A H J V h c s q) (b : B) (z : E × E) (w : (E × E) × E) :
    lin m z (stp H m h c s (K b) (n b) w) = lin m (T H h c (K b) z) w.1 + h * ⟪ee h c z, n b⟫ + s * ⟪z.2, w.2⟫ := by
  rw [lin_stp S.sH]
  simp only [lin, T, ← S.sK, inner_sub_left, inner_add_left, real_inner_smul_left]; ring

/-- All second moments are finite. -/
def Fin2 (m : E) (X : Measure (E × E)) : Prop := IsProbabilityMeasure X ∧ ∀ z, MemLp (lin m z) 2 X

theorem gm (b : E) : MemLp (fun ξ : E => ⟪b, ξ⟫) 2 (stdGaussian E) ∧ ∫ ξ, ⟪b, ξ⟫ ∂stdGaussian E = 0 ∧
    ∫ ξ, ⟪b, ξ⟫ ^ 2 ∂stdGaussian E = ‖b‖ ^ 2 := by
  refine ⟨(innerSL ℝ b).comp_memLp' IsGaussian.memLp_two_id, integral_strongDual_stdGaussian (innerSL ℝ b), ?_⟩
  by_cases h : b = 0
  · simp [h]
  · have n0 := norm_pos_iff.mpr h
    have u : ‖‖b‖⁻¹ • b‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']
    have k := (MeanStep.inner_moments u).2.2.2
    have e : (fun ξ : E => ⟪b, ξ⟫ ^ 2) = fun ξ => ‖b‖ ^ 2 * ⟪ξ, ‖b‖⁻¹ • b⟫ ^ 2 := by
      funext ξ; rw [inner_smul_right, real_inner_comm]; field_simp
    rw [e, integral_const_mul, k, mul_one]

section step

variable {X : Measure (E × E)}

theorem joint (hX : Fin2 m X) (z : E × E) (α : ℝ) (b : E) :
    MemLp (fun w : (E × E) × E => lin m z w.1 + α + ⟪b, w.2⟫) 2 (X.prod (stdGaussian E)) ∧
    ∫ w, (lin m z w.1 + α + ⟪b, w.2⟫) ∂X.prod (stdGaussian E) = ∫ w, lin m z w ∂X + α ∧
    ∫ w, (lin m z w.1 + α + ⟪b, w.2⟫) ^ 2 ∂X.prod (stdGaussian E) = ∫ w, lin m z w ^ 2 ∂X + α ^ 2 + ‖b‖ ^ 2 + 2 * α * ∫ w, lin m z w ∂X := by
  have := hX.1
  obtain ⟨g1, g2, g3⟩ := gm b
  have l2 := hX.2 z
  have M1 : MemLp (fun w : (E × E) × E => lin m z w.1) 2 (X.prod (stdGaussian E)) := l2.comp_fst _
  have M2 : MemLp (fun w : (E × E) × E => ⟪b, w.2⟫) 2 (X.prod (stdGaussian E)) := g1.comp_snd _
  have i1 := M1.integrable one_le_two
  have i2 := M2.integrable one_le_two
  have s1 := M1.integrable_sq
  have s2 := M2.integrable_sq
  have I1 : ∫ w : (E × E) × E, lin m z w.1 ∂X.prod (stdGaussian E) = ∫ w, lin m z w ∂X := by
    rw [integral_fun_fst]; simp
  have I2 : ∫ w : (E × E) × E, ⟪b, w.2⟫ ∂X.prod (stdGaussian E) = 0 := by
    rw [integral_fun_snd (f := fun ξ => ⟪b, ξ⟫), g2]; simp
  have J1 : ∫ w : (E × E) × E, lin m z w.1 ^ 2 ∂X.prod (stdGaussian E) = ∫ w, lin m z w ^ 2 ∂X := by
    rw [integral_fun_fst (f := fun w => lin m z w ^ 2)]; simp
  have J2 : ∫ w : (E × E) × E, ⟪b, w.2⟫ ^ 2 ∂X.prod (stdGaussian E) = ‖b‖ ^ 2 := by
    rw [integral_fun_snd (f := fun ξ => ⟪b, ξ⟫ ^ 2), g3]; simp
  have c1 : Integrable (fun w : (E × E) × E => lin m z w.1 * ⟪b, w.2⟫) (X.prod (stdGaussian E)) := M1.integrable_mul M2
  have C1 : ∫ w : (E × E) × E, lin m z w.1 * ⟪b, w.2⟫ ∂X.prod (stdGaussian E) = 0 := by
    rw [integral_prod_mul (lin m z) fun ξ => ⟪b, ξ⟫, g2, mul_zero]
  refine ⟨(M1.add (memLp_const α)).add M2, ?_, ?_⟩
  · have e1 : ∫ w : (E × E) × E, (lin m z w.1 + α + ⟪b, w.2⟫) ∂X.prod (stdGaussian E) =
        ∫ w : (E × E) × E, (lin m z w.1 + α) ∂X.prod (stdGaussian E) + ∫ w : (E × E) × E, ⟪b, w.2⟫ ∂X.prod (stdGaussian E) :=
      integral_add (i1.add (integrable_const _)) i2
    have e2 : ∫ w : (E × E) × E, (lin m z w.1 + α) ∂X.prod (stdGaussian E) =
        ∫ w : (E × E) × E, lin m z w.1 ∂X.prod (stdGaussian E) + ∫ w : (E × E) × E, α ∂X.prod (stdGaussian E) :=
      integral_add i1 (integrable_const _)
    rw [e1, e2, I1, I2]; simp
  · have e : ∀ w : (E × E) × E, (lin m z w.1 + α + ⟪b, w.2⟫) ^ 2 =
        (lin m z w.1 ^ 2 + α ^ 2) + ⟪b, w.2⟫ ^ 2 + (2 * α * lin m z w.1 + (2 * α * ⟪b, w.2⟫ + 2 * (lin m z w.1 * ⟪b, w.2⟫))) := fun w => by ring
    simp only [e]
    have k1 : Integrable (fun w : (E × E) × E => lin m z w.1 ^ 2 + α ^ 2) (X.prod (stdGaussian E)) := s1.add (integrable_const _)
    have k2 : Integrable (fun w : (E × E) × E => 2 * α * ⟪b, w.2⟫ + 2 * (lin m z w.1 * ⟪b, w.2⟫)) (X.prod (stdGaussian E)) :=
      (i2.const_mul _).add (c1.const_mul _)
    have k3 : Integrable (fun w : (E × E) × E => (lin m z w.1 ^ 2 + α ^ 2) + ⟪b, w.2⟫ ^ 2) (X.prod (stdGaussian E)) := k1.add s2
    have k4 : Integrable (fun w : (E × E) × E => 2 * α * lin m z w.1 + (2 * α * ⟪b, w.2⟫ + 2 * (lin m z w.1 * ⟪b, w.2⟫)))
      (X.prod (stdGaussian E)) := (i1.const_mul _).add k2
    rw [integral_add k3 k4, integral_add k1 s2, integral_add s1 (integrable_const _), integral_add (i1.const_mul _) k2,
      integral_add (i2.const_mul _) (c1.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, I1, I2, J1, J2, C1]
    simp

theorem step_fun (S : Step p K A H J V h c s q) (b : B) (z : E × E) (w : (E × E) × E) :
    lin m z (stp H m h c s (K b) (n b) w) = lin m (T H h c (K b) z) w.1 + h * ⟪ee h c z, n b⟫ + ⟪s • z.2, w.2⟫ := by
  rw [lin_step S, inner_smul_left]; rfl

/-- **The second moments after one step.** -/
theorem moments (S : Step p K A H J V h c s q) (hn : ∑ b, p b • n b = 0) (hX : Fin2 m X) :
    Fin2 m (nxt p K H n m h c s X) ∧
    (∀ z, ∫ w, lin m z w ∂nxt p K H n m h c s X = ∑ b, p b * ∫ w, lin m (T H h c (K b) z) w ∂X) ∧
    ∀ z, ∫ w, lin m z w ^ 2 ∂nxt p K H n m h c s X = Op p K H h c (fun z => ∫ w, lin m z w ^ 2 ∂X) z +
      Nz (fun e => ∑ b, p b * (h * ⟪e, n b⟫) ^ 2) h c s z +
      2 * ∑ b, p b * ((∫ w, lin m (T H h c (K b) z) w ∂X) * (h * ⟪ee h c z, n b⟫)) := by
  have := hX.1
  have pm : ∀ b, Measurable (stp H m h c s (K b) (n b)) := fun b => stp_meas _ _
  have ja := fun b z => joint hX (T H h c (K b) z) (h * ⟪ee h c z, n b⟫) (s • z.2)
  have ml : ∀ b z, MemLp (lin m z) 2 ((X.prod (stdGaussian E)).map (stp H m h c s (K b) (n b))) := fun b z => by
    rw [memLp_map_measure_iff (lin_meas z).aestronglyMeasurable (pm b).aemeasurable]
    have := (ja b z).1
    simp only [← step_fun S] at this; exact this
  have fin : ∀ b, IsProbabilityMeasure ((X.prod (stdGaussian E)).map (stp H m h c s (K b) (n b))) := fun b =>
    (Measure.isProbabilityMeasure_map_iff (pm b).aemeasurable).mpr inferInstance
  have in1 : ∀ b z, Integrable (lin m z) (ENNReal.ofReal (p b) • (X.prod (stdGaussian E)).map (stp H m h c s (K b) (n b))) := fun b z =>
    ((ml b z).integrable one_le_two).smul_measure ENNReal.ofReal_ne_top
  have in2 : ∀ b z, Integrable (fun w => lin m z w ^ 2) (ENNReal.ofReal (p b) • (X.prod (stdGaussian E)).map (stp H m h c s (K b) (n b))) :=
    fun b z => (ml b z).integrable_sq.smul_measure ENNReal.ofReal_ne_top
  have k0 : ∑ b, p b * (h * ⟪(0 : E), n b⟫) = 0 := by simp
  have kn : ∀ e : E, ∑ b, p b * (h * ⟪e, n b⟫) = 0 := fun e => by
    have : ∑ b, p b * (h * ⟪e, n b⟫) = h * ⟪e, ∑ b, p b • n b⟫ := by
      rw [inner_sum, mul_sum]; exact sum_congr rfl fun b _ => by rw [inner_smul_right]; ring
    rw [this, hn, inner_zero_right, mul_zero]
  refine ⟨⟨⟨?_⟩, fun z => ?_⟩, fun z => ?_, fun z => ?_⟩
  · simp only [nxt, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => S.p0 b, S.p1, ENNReal.ofReal_one]
  · rw [memLp_two_iff_integrable_sq (lin_meas z).aestronglyMeasurable]
    exact integrable_finsetSum_measure.mpr fun b _ => in2 b z
  · rw [nxt, integral_finsetSum_measure fun b _ => in1 b z]
    have : ∀ b, ∫ w, lin m z w ∂(ENNReal.ofReal (p b) • (X.prod (stdGaussian E)).map (stp H m h c s (K b) (n b))) =
        p b * ∫ w, lin m (T H h c (K b) z) w ∂X + p b * (h * ⟪ee h c z, n b⟫) := fun b => by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (S.p0 b), integral_map (pm b).aemeasurable (lin_meas z).aestronglyMeasurable]
      simp only [step_fun S]
      rw [(ja b z).2.1, smul_eq_mul]; ring
    simp only [this]
    rw [sum_add_distrib, kn, add_zero]
  · rw [nxt, integral_finsetSum_measure fun b _ => in2 b z]
    have : ∀ b, ∫ w, lin m z w ^ 2 ∂(ENNReal.ofReal (p b) • (X.prod (stdGaussian E)).map (stp H m h c s (K b) (n b))) =
        p b * ∫ w, lin m (T H h c (K b) z) w ^ 2 ∂X + p b * (h * ⟪ee h c z, n b⟫) ^ 2 + p b * (s ^ 2 * ‖z.2‖ ^ 2) +
          2 * (p b * ((∫ w, lin m (T H h c (K b) z) w ∂X) * (h * ⟪ee h c z, n b⟫))) := fun b => by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (S.p0 b), integral_map (pm b).aemeasurable ((lin_meas z).pow_const 2).aestronglyMeasurable]
      simp only [step_fun S]
      have ns : ‖s • z.2‖ ^ 2 = s ^ 2 * ‖z.2‖ ^ 2 := by rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
      rw [(ja b z).2.2, smul_eq_mul, ns]; ring
    simp only [this]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, S.p1, ← mul_sum, Op, Nz]; ring

end step

/-- The laws of the chain from the start `X`. -/
noncomputable def law (p : B → ℝ) (K : B → E →L[ℝ] E) (H : E →L[ℝ] E) (n : B → E) (m : E) (h c s : ℝ) (X : Measure (E × E)) (k : ℕ) :
    Measure (E × E) := (nxt p K H n m h c s)^[k] X

omit [MeasurableSpace E] [BorelSpace E] in
theorem quad_bound (S : Step p K A H J V h c s q) {F : E × E → ℝ} (cF : Continuous F) (sF : ∀ (t : ℝ) z, F (t • z) = t ^ 2 * F z) :
    ∃ D, 0 ≤ D ∧ ∀ z, |F z| ≤ D * Gs J V z := by
  rcases (Metric.sphere (0 : E × E) 1).eq_empty_or_nonempty with e | e
  · refine ⟨0, le_rfl, fun z => ?_⟩
    have hz : z = 0 := by
      by_contra hz
      have nz := norm_pos_iff.mpr hz
      have : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : E × E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nz.ne']
      rw [e] at this; exact this
    have := sF 0 z
    rw [zero_smul, hz] at this
    rw [hz, this]; simp
  · have ne : ∀ z ∈ Metric.sphere (0 : E × E) 1, z ≠ 0 := fun z hz h0 => by
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hz; exact zero_ne_one hz
    obtain ⟨y, hy, hm⟩ := (isCompact_sphere (0 : E × E) 1).exists_isMaxOn e
      (cF.abs.continuousOn.div Gs_cont.continuousOn fun z hz => (S.Gs_pos (ne z hz)).ne')
    refine ⟨|F y| / Gs J V y, div_nonneg (abs_nonneg _) (S.Gs_nonneg y), fun z => ?_⟩
    by_cases hz : z = 0
    · have := sF 0 z
      rw [zero_smul] at this
      rw [hz, this, zero_pow two_ne_zero, zero_mul, abs_zero]
      exact mul_nonneg (div_nonneg (abs_nonneg _) (S.Gs_nonneg y)) (S.Gs_nonneg 0)
    · have nz := norm_pos_iff.mpr hz
      have mm : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : E × E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nz.ne']
      have a : |F (‖z‖⁻¹ • z)| / Gs J V (‖z‖⁻¹ • z) ≤ |F y| / Gs J V y := hm mm
      rw [sF, Gs_smul, abs_mul, abs_of_nonneg (sq_nonneg _), mul_div_mul_left _ _ (by positivity), div_le_iff₀ (S.Gs_pos hz)] at a
      exact a

theorem lin_smul (t : ℝ) (z w : E × E) : lin m (t • z) w = t * lin m z w := by
  simp only [lin, Prod.smul_fst, Prod.smul_snd, inner_smul_left, RCLike.conj_to_real]; ring

theorem lin_add (z z' w : E × E) : lin m (z + z') w = lin m z w + lin m z' w := by
  simp only [lin, Prod.fst_add, Prod.snd_add, inner_add_left]; ring

/-- Second moments are continuous in the coefficients. -/
theorem second_cont {X : Measure (E × E)} (hX : Fin2 m X) : Continuous fun z => ∫ w, lin m z w ^ 2 ∂X := by
  have := hX.1
  let b := Module.finBasis ℝ (E × E)
  have e : (fun z => ∫ w, lin m z w ^ 2 ∂X) = fun z => ∑ i, ∑ j, (b.repr z i * b.repr z j) * ∫ w, lin m (b i) w * lin m (b j) w ∂X := by
    funext z
    have f : ∀ w, lin m z w = ∑ i, b.repr z i * lin m (b i) w := fun w => by
      let l : (E × E) →ₗ[ℝ] ℝ := ⟨⟨fun z => lin m z w, fun a b => lin_add a b w⟩, fun t z => lin_smul t z w⟩
      have : l z = l (∑ i, b.repr z i • b i) := by rw [b.sum_repr]
      rw [map_sum] at this
      refine this.trans (sum_congr rfl fun i _ => ?_)
      rw [_root_.map_smul]; rfl
    have g : ∀ w, lin m z w ^ 2 = ∑ i, ∑ j, (b.repr z i * b.repr z j) * (lin m (b i) w * lin m (b j) w) := fun w => by
      rw [f, sq, sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have I : ∀ i j, Integrable (fun w => (b.repr z i * b.repr z j) * (lin m (b i) w * lin m (b j) w)) X := fun i j =>
      ((hX.2 (b i)).integrable_mul (hX.2 (b j))).const_mul _
    simp only [g]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => I i j]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => I i j]
    exact sum_congr rfl fun j _ => integral_const_mul _ _
  rw [e]
  have c : ∀ i, Continuous fun z => b.repr z i := fun i => (b.coord i).continuous_of_finiteDimensional
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ((c i).mul (c j)).mul continuous_const

theorem mean_sq_le {X : Measure (E × E)} (hX : Fin2 m X) (z : E × E) : (∫ w, lin m z w ∂X) ^ 2 ≤ ∫ w, lin m z w ^ 2 ∂X := by
  have := hX.1
  have v := variance_nonneg (lin m z) X
  rw [variance_eq_sub (hX.2 z)] at v
  have : ∫ w, (lin m z ^ 2) w ∂X = ∫ w, lin m z w ^ 2 ∂X := rfl
  linarith

/-- **Second moments of the damped mini-batch chain, for any symmetric damping.** The limit `Γ` is the same for all starts. -/
theorem second_moments (S : Step p K A H J V h c s q) (s0 : 0 < s) (hn : ∑ b, p b • n b = 0) {a a' : ℝ} (a1 : 1 ≤ a)
    (up : ∀ e, ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 + a * (chi p K A e / (1 - q / 4)) ≤ a * (2 * ⟪e - A e, e⟫)) (a0' : 0 ≤ a') (a1' : a' ≤ 1 - q / 4)
    (lo : ∀ e, a' * (2 * ⟪e - A e, e⟫ - chi p K A e) ≤ ∑ b, p b * (h * ⟪e, n b⟫) ^ 2) :
    ∃ Γ : E × E → ℝ, (∀ z, a' * Gs J V z ≤ Γ z ∧ Γ z ≤ a * Gs J V z) ∧ ∀ X : Measure (E × E), Fin2 m X →
      ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z, |∫ w, lin m z w ^ 2 ∂law p K H n m h c s X k - Γ z| ≤ C * γ ^ k * Gs J V z := by
  have ν0 : ∀ e : E, 0 ≤ ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 := fun e => sum_nonneg fun b _ => mul_nonneg (S.p0 b) (sq_nonneg _)
  obtain ⟨Γ, hΓ, hb⟩ := fixed S s0 ν0 a1 up a0' a1' lo
  refine ⟨Γ, hb, fun X hX => ?_⟩
  have G0 := S.Gs_nonneg
  obtain ⟨D, D0, hD⟩ := quad_bound S (second_cont hX) fun t z => by
    simp only [lin_smul, mul_pow]; exact integral_const_mul _ _
  have ls : ∀ k, law p K H n m h c s X (k + 1) = nxt p K H n m h c s (law p K H n m h c s X k) := fun k => Function.iterate_succ_apply' _ _ _
  have f2 : ∀ k, Fin2 m (law p K H n m h c s X k) := fun k => by
    induction k with
    | zero => exact hX
    | succ k ih => rw [ls]; exact (moments S hn ih).1
  refine converge S s0 ν0 a1 up hΓ (fun z => ?_) (u := fun k z => ∫ w, lin m z w ^ 2 ∂law p K H n m h c s X k)
    (l := fun k z => ∫ w, lin m z w ∂law p K H n m h c s X k) (r := fun b e => h * ⟪e, n b⟫) D0 (fun e => rfl) hD
    (fun z => (mean_sq_le hX z).trans ((le_abs_self _).trans (hD z))) (fun k z => ?_) fun k z => ?_
  · rw [abs_of_nonneg ((mul_nonneg a0' (G0 z)).trans (hb z).1)]; exact (hb z).2
  · simp only [ls]; exact (moments S hn (f2 k)).2.1 z
  · simp only [ls]; exact (moments S hn (f2 k)).2.2 z

/-! ### The damping of the paper -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- A form that is positive definite has an inverse. -/
theorem inverse (M : E →L[ℝ] E) (hM : ∀ x, x ≠ 0 → 0 < ⟪M x, x⟫) : ∃ N : E →L[ℝ] E, (∀ x, M (N x) = x) ∧ ∀ x, N (M x) = x := by
  have inj : Function.Injective M.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra h0
    have := hM x h0
    rw [show M x = 0 from hx, inner_zero_left] at this; exact lt_irrefl _ this
  let e := LinearEquiv.ofInjectiveEndo M.toLinearMap inj
  exact ⟨LinearMap.toContinuousLinearMap e.symm.toLinearMap, fun x => e.apply_symm_apply x, fun x => e.symm_apply_apply x⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A bound on the largest eigenvalue of every batch covariance gives the spread condition of `noise_limit`. -/
theorem spread_of_max {Zb : B → E →L[ℝ] E} {Z : E →L[ℝ] E} {ζ : ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (ζ0 : 0 < ζ)
    (hZ : ∀ e, ∑ b, p b • Zb b e = Z e) (sZ : ∀ b x y, ⟪Zb b x, y⟫ = ⟪x, Zb b y⟫) (Z0 : ∀ b x, 0 ≤ ⟪Zb b x, x⟫)
    (mx : ∀ b x, ⟪Zb b x, x⟫ ≤ ζ * ‖x‖ ^ 2) (e : E) : ∑ b, p b * ‖Zb b e - Z e‖ ^ 2 ≤ ζ * ⟪Z e, e⟫ := by
  have i : ∑ b, p b * ⟪Zb b e, Z e⟫ = ‖Z e‖ ^ 2 := by
    have : ⟪∑ b, p b • Zb b e, Z e⟫ = ∑ b, p b * ⟪Zb b e, Z e⟫ := by
      rw [sum_inner]; exact sum_congr rfl fun b _ => by rw [inner_smul_left]; rfl
    rw [← this, hZ, real_inner_self_eq_norm_sq]
  have i2 : ∑ b, p b * ⟪Zb b e, e⟫ = ⟪Z e, e⟫ := by
    rw [← hZ e, sum_inner]; exact sum_congr rfl fun b _ => by rw [inner_smul_left]; rfl
  have e1 : ∑ b, p b * ‖Zb b e - Z e‖ ^ 2 = ∑ b, p b * ‖Zb b e‖ ^ 2 - ‖Z e‖ ^ 2 := by
    have : ∀ b, p b * ‖Zb b e - Z e‖ ^ 2 = p b * ‖Zb b e‖ ^ 2 - 2 * (p b * ⟪Zb b e, Z e⟫) + p b * ‖Z e‖ ^ 2 := fun b => by
      rw [norm_sub_sq_real]; ring
    simp only [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, i, ← sum_mul, p1]; ring
  rw [e1, ← i2, mul_sum]
  have : ∑ b, p b * ‖Zb b e‖ ^ 2 ≤ ∑ b, ζ * (p b * ⟪Zb b e, e⟫) := sum_le_sum fun b _ => by
    have := mul_le_mul_of_nonneg_left (cs (sZ b) (Z0 b) (mx b) ζ0 e) (p0 b)
    linarith
  linarith [sq_nonneg ‖Z e‖]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The data of a step with the damping `1 - Z_b / 2`. -/
theorem mk {Zb : B → E →L[ℝ] E} {Z : E →L[ℝ] E} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (cs1 : c ^ 2 + s ^ 2 = 1)
    (hZ : ∀ e, ∑ b, p b • Zb b e = Z e) (sZ : ∀ b x y, ⟪Zb b x, y⟫ = ⟪x, Zb b y⟫) (Z0 : ∀ e, 0 ≤ ⟪Z e, e⟫)
    (q0 : 0 < q) (Qq : ∀ x, ⟪Z x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) (q4 : q < 4) :
    ∃ J V : E →L[ℝ] E, Step p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Z)
      H J V h c s q := by
  have H0 : ∀ e, 0 ≤ ⟪H e, e⟫ := fun e => by
    by_cases he : e = 0
    · simp [he]
    · exact (posH e he).le
  obtain ⟨J, HJ, JH⟩ := inverse H posH
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Z
  have Ae : ∀ e, A e = e - (1 / 2 : ℝ) • Z e := fun e => rfl
  have dA : ∀ e, 2 * ⟪e - A e, e⟫ = ⟪Z e, e⟫ := fun e => by
    rw [Ae, sub_sub_cancel, inner_smul_left]; simp
  let M : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (1 / 4 : ℝ) • ((2 : ℝ) • (ContinuousLinearMap.id ℝ E - A) + h ^ 2 • H)
  have Me : ∀ x, M x = x - (1 / 4 : ℝ) • ((2 : ℝ) • (x - A x) + h ^ 2 • H x) := fun x => rfl
  obtain ⟨V, hV, hV'⟩ := inverse M fun x hx => by
    have nz := norm_pos_iff.mpr hx
    have : ⟪M x, x⟫ = ‖x‖ ^ 2 - 1 / 4 * (2 * ⟪x - A x, x⟫ + h ^ 2 * ⟪H x, x⟫) := by
      rw [Me, inner_sub_left, inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
    rw [this, dA]
    nlinarith [Qq x, pow_pos nz 2]
  exact ⟨J, V,
    { p0 := p0, p1 := p1, sH := sH, HJ := HJ, JH := JH, posH := posH, h0 := h0, cs1 := cs1, q4 := q4, q0 := q0
      mean := fun e => by
        change ∑ b, p b • (e - (1 / 2 : ℝ) • Zb b e) = _
        simp only [smul_sub, sum_sub_distrib, ← sum_smul, p1, one_smul, smul_comm (_ : ℝ) (1 / 2 : ℝ)]
        rw [← smul_sum, hZ, Ae]
      sK := fun b x y => by
        change ⟪x - (1 / 2 : ℝ) • Zb b x, y⟫ = ⟪x, y - (1 / 2 : ℝ) • Zb b y⟫
        rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, sZ]; simp
      Q0 := fun x => by rw [dA]; have := Z0 x; have := H0 x; positivity
      Qq := fun x => by rw [dA]; exact Qq x
      hV := fun x => hV x
      hV' := fun x => hV' x }⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem dA (Z : E →L[ℝ] E) (e : E) : 2 * ⟪e - (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Z) e, e⟫ = ⟪Z e, e⟫ := by
  change 2 * ⟪e - (e - (1 / 2 : ℝ) • Z e), e⟫ = _
  rw [sub_sub_cancel, inner_smul_left]; simp

/-- **The noise limit.** Damping `1 - Z_b / 2` with an unbiased batch covariance `Z_b` of the kick noise. If `Z + h² H ≤ q` and the
spread of `Z_b` is at most `ζ`, with `q + ζ < 4`, the second moments converge from every start, and the limiting variance of every
linear function of the position is between `1 - q / 4` and `(1 - ζ / (4 - q))⁻¹` times its variance under the target. -/
theorem noise_limit {Zb : B → E →L[ℝ] E} {Z : E →L[ℝ] E} {ζ : ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s)
    (hZ : ∀ e, ∑ b, p b • Zb b e = Z e) (sZ : ∀ b x y, ⟪Zb b x, y⟫ = ⟪x, Zb b y⟫)
    (hn : ∑ b, p b • n b = 0) (cov : ∀ e, ⟪Z e, e⟫ = ∑ b, p b * (h * ⟪e, n b⟫) ^ 2)
    (q0 : 0 < q) (Qq : ∀ x, ⟪Z x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) (ζ0 : 0 ≤ ζ) (hq : q + ζ < 4)
    (sp : ∀ e, ∑ b, p b * ‖Zb b e - Z e‖ ^ 2 ≤ ζ * ⟪Z e, e⟫) :
    ∃ J : E →L[ℝ] E, (∀ x, H (J x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ u, (1 - q / 4) * ⟪u, J u⟫ ≤ Γ (u, 0) ∧ Γ (u, 0) ≤ (1 - ζ / (4 - q))⁻¹ * ⟪u, J u⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k u,
        |∫ w, ⟪u, w.1 - m⟫ ^ 2 ∂law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) H n m h c s X k - Γ (u, 0)| ≤
          C * γ ^ k * ⟪u, J u⟫ := by
  have q4 : q < 4 := by linarith
  have Z0 : ∀ e, 0 ≤ ⟪Z e, e⟫ := fun e => by rw [cov]; exact sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)
  obtain ⟨J, V, S⟩ := mk (s := s) (c := c) p0 p1 sH posH h0 cs1 hZ sZ Z0 q0 Qq q4
  have HJ := S.HJ
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Z
  have dA : ∀ e, 2 * ⟪e - A e, e⟫ = ⟪Z e, e⟫ := dA Z
  have r : 0 < 4 - q := by linarith
  have r1 : 0 < 1 - ζ / (4 - q) := by rw [sub_pos, div_lt_one r]; linarith
  have r2 : 1 - ζ / (4 - q) ≤ 1 := by have : 0 ≤ ζ / (4 - q) := by positivity
                                      linarith
  have ch : ∀ e, chi p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) A e ≤ ζ / 4 * ⟪Z e, e⟫ := fun e => by
    have : chi p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) A e = 1 / 4 * ∑ b, p b * ‖Zb b e - Z e‖ ^ 2 := by
      rw [chi, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      have : (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) e - A e = (-(1 / 2) : ℝ) • (Zb b e - Z e) := by
        change e - (1 / 2 : ℝ) • Zb b e - (e - (1 / 2 : ℝ) • Z e) = _
        module
      rw [this, norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
    rw [this]; linarith [sp e]
  obtain ⟨Γ, h1, h2⟩ := second_moments (m := m) (n := n) S s0 hn (a := (1 - ζ / (4 - q))⁻¹) (a' := 1 - q / 4) ((one_le_inv₀ r1).mpr r2)
    (fun e => by
      rw [← cov, dA]
      have k : chi p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) A e / (1 - q / 4) ≤ ζ / (4 - q) * ⟪Z e, e⟫ := by
        rw [div_le_iff₀ (by linarith)]
        refine (ch e).trans (le_of_eq ?_)
        field_simp
      have k2 := mul_le_mul_of_nonneg_left k (inv_pos.mpr r1).le
      have k3 : (1 - ζ / (4 - q))⁻¹ * (1 - ζ / (4 - q)) = 1 := inv_mul_cancel₀ r1.ne'
      have k4 : ⟪Z e, e⟫ = (1 - ζ / (4 - q))⁻¹ * (1 - ζ / (4 - q)) * ⟪Z e, e⟫ := by rw [k3, one_mul]
      calc _ ≤ ⟪Z e, e⟫ + (1 - ζ / (4 - q))⁻¹ * (ζ / (4 - q) * ⟪Z e, e⟫) := by linarith
        _ = (1 - ζ / (4 - q))⁻¹ * (1 - ζ / (4 - q)) * ⟪Z e, e⟫ + (1 - ζ / (4 - q))⁻¹ * (ζ / (4 - q) * ⟪Z e, e⟫) := by rw [← k4]
        _ = _ := by ring)
    (by linarith) le_rfl fun e => by
      rw [← cov, dA]
      have := S.chi_nonneg e
      have := Z0 e
      have : 0 ≤ 1 - q / 4 := by linarith
      nlinarith [mul_nonneg this (S.chi_nonneg e), mul_nonneg q0.le (Z0 e)]
  have g : ∀ u : E, Gs J V (u, 0) = ⟪u, J u⟫ := fun u => by simp [Gs]
  refine ⟨J, HJ, Γ, fun u => by rw [← g]; exact h1 (u, 0), fun X hX => ?_⟩
  obtain ⟨C, γ, C0, γ0, γ1, hC⟩ := h2 X hX
  refine ⟨C, γ, C0, γ0, γ1, fun k u => ?_⟩
  have := hC k (u, 0)
  rw [g] at this
  simpa only [lin, inner_zero_left, add_zero] using this

end RTS.NoiseLimit
