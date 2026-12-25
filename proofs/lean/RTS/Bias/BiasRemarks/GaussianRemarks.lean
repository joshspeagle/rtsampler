import RTS.Dynamics.GaussianPlane.SturmReducedFlow
import RTS.Bias.Shadow.ShadowGaussianFourthOrder
import RTS.Dynamics.ProductTargets.KickInProductScaling
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Claims about the Gaussian target in the running text (paper: Section 3.3, Appendix C)

`dist_line`, `bouguer`: `m` is the squared distance from the origin to the ray, and `√I_B` is the product of the radius, the refractive index
`e^{-cR/2}` and the sine of the angle between ray and radius.
`shadow_marginal`: `eq:shadow-marginal`, the second moment of `x` under the shadow density `ρ₀ e^{-h² φ}` of DKD.
`marginal_limit`, `limit_gap`: at fixed `h_⊥` this second moment tends to `1/(1 + h_⊥²/6)`, which is larger than the value `R_c = δ/sinh δ`
of the refreshed chain at every `h_⊥ > 0`.
`circular_fold`: near the circular orbit the end radius folds first at `π/√(2c) = √(3/2) S₁`.
`radial_fold`, `fold_root`: a ray through the origin folds before `1.02 S₁`, so the Sturm bound is sharp within two percent.
-/

open MeasureTheory Measure ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.TextCleanGauss

open RTS.Sampler RTS.FlowMap RTS.GaussianStart RTS.SturmFlow

section geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Appendix C: `m = |x|² - (x·u)²` is the squared distance from the origin to the line through `x` along `u`. -/
theorem dist_line (z : Phase E) : Metric.infDist (0 : E) (range fun t : ℝ => z.1 + t • (z.2 : E)) ^ 2 = mm z := by
  have h : ∀ t : ℝ, ‖z.1 + t • (z.2 : E)‖ ^ 2 = mm z + (qq z + t) ^ 2 := by
    intro t
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, sq_abs, mm, qq]; ring
  have m0 : 0 ≤ mm z := by
    have := h (-qq z)
    rw [add_neg_cancel] at this
    nlinarith [sq_nonneg ‖z.1 + (-qq z) • (z.2 : E)‖]
  have h' : ∀ t : ℝ, ‖z.1 + t • (z.2 : E)‖ = √(mm z + (qq z + t) ^ 2) := fun t => by rw [← h, sqrt_sq (norm_nonneg _)]
  have e : Metric.infDist (0 : E) (range fun t : ℝ => z.1 + t • (z.2 : E)) = √(mm z) := by
    refine le_antisymm ?_ ?_
    · refine (Metric.infDist_le_dist_of_mem (mem_range_self (-qq z))).trans ?_
      rw [dist_zero_left, h', add_neg_cancel]; simp
    · refine (Metric.le_infDist (range_nonempty _)).mpr ?_
      rintro _ ⟨t, rfl⟩
      rw [dist_zero_left, h']
      exact sqrt_le_sqrt (by nlinarith [sq_nonneg (qq z + t)])
  rw [e, sq_sqrt m0]

/-- Appendix C: the square root of `I_B = m e^{-cR}` is Bouguer's product of the radius, the refractive index `e^{-cR/2}` and the sine of the
angle between the ray and the radius. -/
theorem bouguer (c : ℝ) (z : Phase E) :
    √(mm z * exp (-(c * ‖z.1‖ ^ 2))) = ‖z.1‖ * exp (-(c * ‖z.1‖ ^ 2 / 2)) * sin (InnerProductGeometry.angle z.1 (z.2 : E)) := by
  have h := InnerProductGeometry.sin_angle_mul_norm_mul_norm z.1 (z.2 : E)
  rw [norm_dir, mul_one, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_dir] at h
  have hm : ‖z.1‖ ^ 2 * 1 ^ 2 - ⟪z.1, (z.2 : E)⟫ * ⟪z.1, (z.2 : E)⟫ = mm z := by rw [mm, qq]; ring
  rw [hm] at h
  have e : exp (-(c * ‖z.1‖ ^ 2)) = exp (-(c * ‖z.1‖ ^ 2 / 2)) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e, sqrt_mul' _ (sq_nonneg _), sqrt_sq (exp_pos _).le, ← h]; ring

end geometry

/-! ### The shadow marginal -/

section one
variable {l : ℝ}

theorem integrable_tilt (hl : 0 ≤ l) : Integrable (fun y : ℝ => exp (-(l * y ^ 2 / 2))) (gaussianReal 0 1) ∧
    Integrable (fun y : ℝ => y ^ 2 * exp (-(l * y ^ 2 / 2))) (gaussianReal 0 1) := by
  have b : ∀ y : ℝ, exp (-(l * y ^ 2 / 2)) ≤ 1 := fun y => by
    rw [exp_le_one_iff]; have := mul_nonneg hl (sq_nonneg y); linarith
  have i2 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  refine ⟨(integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun y => ?_), i2.mono' (by fun_prop) (.of_forall fun y => ?_)⟩
  · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact b y
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)]
    exact mul_le_of_le_one_right (sq_nonneg _) (b y)

/-- `(1 + l) E[y² e^{-l y²/2}] = E[e^{-l y²/2}]` for `y ~ N(0,1)`. -/
theorem tilt_second (hl : 0 ≤ l) :
    (1 + l) * ∫ y, y ^ 2 * exp (-(l * y ^ 2 / 2)) ∂gaussianReal 0 1 = ∫ y, exp (-(l * y ^ 2 / 2)) ∂gaussianReal 0 1 := by
  set b : ℝ := (1 + l) / 2 with hb
  have b0 : 0 < b := by rw [hb]; linarith
  have i0 : Integrable fun y : ℝ => exp (-b * y ^ 2) := integrable_exp_neg_mul_sq b0
  have i1 : Integrable fun y : ℝ => y * exp (-b * y ^ 2) := integrable_mul_exp_neg_mul_sq b0
  have i2 : Integrable fun y : ℝ => y ^ 2 * exp (-b * y ^ 2) := by
    have := integrable_rpow_mul_exp_neg_mul_sq b0 (s := 2) (by norm_num)
    simpa using this
  have d : ∀ y : ℝ, HasDerivAt (fun y => y * exp (-b * y ^ 2)) (exp (-b * y ^ 2) - (1 + l) * (y ^ 2 * exp (-b * y ^ 2))) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-b * (2 * y)) y := by simpa using (hasDerivAt_pow 2 y).const_mul (-b)
    refine ((hasDerivAt_id' y).mul h1.exp).congr_deriv ?_
    rw [hb]; ring
  have key := integral_eq_zero_of_hasDerivAt_of_integrable d (i0.sub (i2.const_mul _)) i1
  rw [integral_sub i0 (i2.const_mul _), integral_const_mul] at key
  have conv : ∀ f : ℝ → ℝ, ∫ y, f y * exp (-(l * y ^ 2 / 2)) ∂gaussianReal 0 1 =
      (√(2 * π * (1 : ℝ≥0)))⁻¹ * ∫ y, f y * exp (-b * y ^ 2) := by
    intro f
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have : exp (-b * y ^ 2) = exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) * exp (-(l * y ^ 2 / 2)) := by
      rw [← exp_add]; congr 1; rw [hb, NNReal.coe_one]; ring
    simp only [gaussianPDFReal, smul_eq_mul]
    rw [this]; ring
  have c0 := conv fun _ => 1
  have c2 := conv fun y => y ^ 2
  simp only [one_mul] at c0
  rw [c0, c2]
  linear_combination -(√(2 * π * (1 : ℝ≥0)))⁻¹ * key

end one

section many
variable {n : ℕ} {l : ℝ}

/-- The factor `1` for the coordinate along `u` and `e^{-l y²/2}` for the others. -/
noncomputable def wt (l : ℝ) (i : Fin (n + 1)) (y : ℝ) : ℝ := if i = 0 then 1 else exp (-(l * y ^ 2 / 2))

/-- The factor of the second moment of a coordinate. -/
noncomputable def rt (l : ℝ) (i : Fin (n + 1)) : ℝ := if i = 0 then 1 else (1 + l)⁻¹

theorem prod_wt (l : ℝ) (y : Fin (n + 1) → ℝ) : ∏ i, wt l i (y i) = exp (-(l * (∑ k : Fin n, y k.succ ^ 2) / 2)) := by
  rw [Fin.prod_univ_succ]
  have : ∀ k : Fin n, wt l k.succ (y k.succ) = exp (-(l * y k.succ ^ 2 / 2)) := fun k => by rw [wt, if_neg (Fin.succ_ne_zero k)]
  simp only [this]
  rw [wt, if_pos rfl, one_mul, ← exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]

theorem wt_facts (hl : 0 ≤ l) (i : Fin (n + 1)) : Integrable (wt l i) (gaussianReal 0 1) ∧
    Integrable (fun y => y ^ 2 * wt l i y) (gaussianReal 0 1) ∧
    ∫ y, y ^ 2 * wt l i y ∂gaussianReal 0 1 = rt l i * ∫ y, wt l i y ∂gaussianReal 0 1 ∧ 0 < ∫ y, wt l i y ∂gaussianReal 0 1 := by
  obtain ⟨i0, i2⟩ := integrable_tilt hl
  by_cases h : i = 0
  · have e : wt l i = fun _ => 1 := by funext y; rw [wt, if_pos h]
    have h2 := tilt_second (l := 0) le_rfl
    simp only [zero_mul, zero_div, neg_zero, exp_zero, mul_one, add_zero, one_mul] at h2
    have j2 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) := by simpa using (integrable_tilt (l := 0) le_rfl).2
    rw [e, rt, if_pos h]
    simp only [mul_one, one_mul]
    exact ⟨integrable_const _, j2, h2, by simp⟩
  · have e : wt l i = fun y => exp (-(l * y ^ 2 / 2)) := by funext y; rw [wt, if_neg h]
    rw [e, rt, if_neg h]
    refine ⟨i0, i2, ?_, integral_exp_pos i0⟩
    rw [← tilt_second hl, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]

/-- Second moments of the coordinates under the tilted product law. -/
theorem pi_second (hl : 0 ≤ l) (j : Fin (n + 1)) :
    Integrable (fun y : Fin (n + 1) → ℝ => y j ^ 2 * ∏ i, wt l i (y i)) (Measure.pi fun _ => gaussianReal 0 1) ∧
    ∫ y : Fin (n + 1) → ℝ, y j ^ 2 * ∏ i, wt l i (y i) ∂(Measure.pi fun _ => gaussianReal 0 1) =
      rt l j * ∏ i : Fin (n + 1), ∫ y, wt l i y ∂gaussianReal 0 1 := by
  let g : Fin (n + 1) → ℝ → ℝ := fun i t => (if i = j then t ^ 2 else 1) * wt l i t
  have eg : (fun y : Fin (n + 1) → ℝ => y j ^ 2 * ∏ i, wt l i (y i)) = fun y => ∏ i, g i (y i) := by
    funext y
    simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  have ig : ∀ i, Integrable (g i) (gaussianReal 0 1) := fun i => by
    by_cases h : i = j
    · simpa [g, h] using (wt_facts hl j).2.1
    · simpa [g, h] using (wt_facts hl i).1
  have mg : ∀ i, ∫ t, g i t ∂gaussianReal 0 1 = (if i = j then rt l i else 1) * ∫ t, wt l i t ∂gaussianReal 0 1 := fun i => by
    by_cases h : i = j
    · simpa [g, h] using (wt_facts hl j).2.2.1
    · simp [g, h]
  rw [eg]
  refine ⟨Integrable.fintype_prod ig, ?_⟩
  rw [integral_fintype_prod_eq_prod]
  simp only [mg, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

end many

section phase
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `prop:reduction`(ii) with the product law written out. -/
theorem law_pi [Nontrivial E] {n : ℕ} (hn : Module.finrank ℝ E = n + 1) :
    (rho (L0 : E → ℝ)).map (fun z => (qq z, mm z)) =
      (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1).map fun y => (y 0, ∑ k : Fin n, y k.succ ^ 2) := by
  rw [rho_L0]
  ext s hs
  rw [Measure.map_apply measurable_qm hs, Measure.prod_apply_symm (measurable_qm hs)]
  have : ∀ u : Dir E, stdGaussian E ((fun x => (x, u)) ⁻¹' ((fun z => (qq z, mm z)) ⁻¹' s)) =
      (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1).map (fun y => (y 0, ∑ k : Fin n, y k.succ ^ 2)) s := by
    intro u
    have mq : Measurable fun x : E => (qq (x, u), mm (x, u)) := measurable_qm.comp (measurable_id.prodMk measurable_const)
    rw [← law_fixed hn u, Measure.map_apply mq hs]
    rfl
  simp [this]

theorem transfer [Nontrivial E] {n : ℕ} (hn : Module.finrank ℝ E = n + 1) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    (Integrable (fun z : Phase E => f (qq z, mm z)) (rho L0) ↔
      Integrable (fun y : Fin (n + 1) → ℝ => f (y 0, ∑ k : Fin n, y k.succ ^ 2)) (Measure.pi fun _ => gaussianReal 0 1)) ∧
    ∫ z : Phase E, f (qq z, mm z) ∂rho L0 =
      ∫ y : Fin (n + 1) → ℝ, f (y 0, ∑ k : Fin n, y k.succ ^ 2) ∂(Measure.pi fun _ => gaussianReal 0 1) := by
  have my : Measurable fun y : Fin (n + 1) → ℝ => (y 0, ∑ k : Fin n, y k.succ ^ 2) := by fun_prop
  have mq : Measurable fun z : Phase E => (qq z, mm z) := measurable_qm
  constructor
  · rw [show (fun z : Phase E => f (qq z, mm z)) = f ∘ fun z => (qq z, mm z) from rfl,
      ← integrable_map_measure hf.aestronglyMeasurable mq.aemeasurable, law_pi hn,
      integrable_map_measure hf.aestronglyMeasurable my.aemeasurable]
    rfl
  · rw [← integral_map mq.aemeasurable (f := f) hf.aestronglyMeasurable, law_pi hn,
      integral_map my.aemeasurable hf.aestronglyMeasurable]

/-- `eq:shadow-marginal`: under the shadow density `ρ₀ e^{-h² φ}` of DKD on `N(0, I_D)`, `D = n + 1`, the second moment of the position is
`E|x|²/D = 1 - (h²/(6D)) (1 + h²/(6(D-1)))⁻¹`. -/
theorem shadow_marginal {n : ℕ} (hn : Module.finrank ℝ E = n + 1) (h0 : 0 < n) (h : ℝ) {w : Phase E → ℝ}
    (hw : w = fun z => exp (-(h ^ 2 * KdkGeneral.phiD (ShadowThm.Hess L0) (ShadowThm.scr L0) (cod E : ℝ)⁻¹ z.1 z.2))) :
    Integrable w (rho L0) ∧ Integrable (fun z => ‖z.1‖ ^ 2 * w z) (rho L0) ∧ 0 < ∫ z, w z ∂rho L0 ∧
      (∫ z, ‖z.1‖ ^ 2 * w z ∂rho L0) / (∫ z, w z ∂rho L0) / (n + 1) =
        1 - h ^ 2 / (6 * (n + 1)) * (1 + h ^ 2 / (6 * n))⁻¹ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have n0 : (0 : ℝ) < n := by exact_mod_cast h0
  have hc : (cod E : ℝ) = n := by unfold cod; rw [hn]; simp
  set l : ℝ := h ^ 2 / (6 * n) with hl
  have l0 : 0 ≤ l := by positivity
  let f0 : ℝ × ℝ → ℝ := fun p => exp (h ^ 2 / 24) * exp (-(l * p.2 / 2))
  let f2 : ℝ × ℝ → ℝ := fun p => (p.1 ^ 2 + p.2) * (exp (h ^ 2 / 24) * exp (-(l * p.2 / 2)))
  have m0 : Measurable f0 := by fun_prop
  have m2 : Measurable f2 := by fun_prop
  have e0 : w = fun z => f0 (qq z, mm z) := by
    rw [hw]; funext z
    change _ = exp (h ^ 2 / 24) * exp (-(l * mm z / 2))
    rw [ShadowGauss.phiD_L0, ← exp_add, hc, hl]
    congr 1; field_simp; ring
  have e2 : (fun z : Phase E => ‖z.1‖ ^ 2 * w z) = fun z => f2 (qq z, mm z) := by
    rw [e0]; funext z
    change ‖z.1‖ ^ 2 * f0 _ = (qq z ^ 2 + mm z) * f0 (qq z, mm z)
    rw [mm]; ring
  obtain ⟨i0, v0⟩ := transfer (E := E) hn m0
  obtain ⟨i2, v2⟩ := transfer (E := E) hn m2
  set P : ℝ := ∏ i : Fin (n + 1), ∫ y, wt l i y ∂gaussianReal 0 1 with hP
  have P0 : 0 < P := Finset.prod_pos fun i _ => (wt_facts l0 i).2.2.2
  have g0 : (fun y : Fin (n + 1) → ℝ => f0 (y 0, ∑ k : Fin n, y k.succ ^ 2)) =
      fun y => exp (h ^ 2 / 24) * ∏ i, wt l i (y i) := by funext y; rw [prod_wt]
  have g2 : (fun y : Fin (n + 1) → ℝ => f2 (y 0, ∑ k : Fin n, y k.succ ^ 2)) =
      fun y => exp (h ^ 2 / 24) * ∑ j, y j ^ 2 * ∏ i, wt l i (y i) := by
    funext y
    rw [← Finset.sum_mul, prod_wt, Fin.sum_univ_succ]
    change (y 0 ^ 2 + ∑ k : Fin n, y k.succ ^ 2) * (exp (h ^ 2 / 24) * _) = _
    ring
  have ip : Integrable (fun y : Fin (n + 1) → ℝ => ∏ i, wt l i (y i)) (Measure.pi fun _ => gaussianReal 0 1) :=
    Integrable.fintype_prod fun i => (wt_facts l0 i).1
  have w1 : ∫ z, w z ∂rho L0 = exp (h ^ 2 / 24) * P := by
    rw [e0, v0, g0, integral_const_mul, integral_fintype_prod_eq_prod]
  have w2 : ∫ z, ‖z.1‖ ^ 2 * w z ∂rho L0 = exp (h ^ 2 / 24) * ((1 + n * (1 + l)⁻¹) * P) := by
    rw [e2, v2, g2, integral_const_mul, integral_finsetSum _ fun j _ => (pi_second l0 j).1]
    simp only [(pi_second l0 _).2]
    rw [← Finset.sum_mul, Fin.sum_univ_succ]
    have : ∀ k : Fin n, rt l k.succ = (1 + l)⁻¹ := fun k => by rw [rt, if_neg (Fin.succ_ne_zero k)]
    simp only [this]
    rw [rt, if_pos rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0, i0, g0]; exact ip.const_mul _
  · rw [e2, i2, g2]; exact (integrable_finsetSum _ fun j _ => (pi_second l0 j).1).const_mul _
  · rw [w1]; positivity
  · rw [w1, w2]
    have x0 := exp_pos (h ^ 2 / 24)
    have hln : h ^ 2 = 6 * n * l := by rw [hl]; field_simp
    have l1 : 0 < 1 + l := by linarith
    rw [show h ^ 2 / (6 * ((n : ℝ) + 1)) = n * l / (n + 1) by rw [hln]; field_simp]
    field_simp
    ring

end phase

/-! ### The limit of large dimension at fixed `h_⊥` -/

/-- With `h² = D h_⊥²` the shadow marginal tends to `1/(1 + h_⊥²/6)`. -/
theorem marginal_limit (h : ℝ) :
    Tendsto (fun D : ℕ => 1 - D * h ^ 2 / (6 * D) * (1 + D * h ^ 2 / (6 * ((D : ℝ) - 1)))⁻¹) atTop (𝓝 (1 + h ^ 2 / 6)⁻¹) := by
  have h1 : Tendsto (fun D : ℕ => 1 - h ^ 2 / 6 * (1 + h ^ 2 / 6 * (1 + 1 / ((D : ℝ) - 1)))⁻¹) atTop
      (𝓝 (1 - h ^ 2 / 6 * (1 + h ^ 2 / 6 * (1 + 0))⁻¹)) := by
    have t : Tendsto (fun D : ℕ => 1 / ((D : ℝ) - 1)) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop)
    refine tendsto_const_nhds.sub (tendsto_const_nhds.mul (Tendsto.inv₀ (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_const_nhds.add t))) ?_))
    have := sq_nonneg h; positivity
  have e : (1 + h ^ 2 / 6)⁻¹ = 1 - h ^ 2 / 6 * (1 + h ^ 2 / 6 * (1 + 0))⁻¹ := by
    have := sq_nonneg h
    have : 1 + h ^ 2 / 6 ≠ 0 := by positivity
    rw [add_zero, mul_one]; field_simp; ring
  rw [e]
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with D hD
  have : (1 : ℝ) < D := by exact_mod_cast hD
  have h2 : (D : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (D : ℝ) ≠ 0 := by linarith
  have e1 : (D : ℝ) * h ^ 2 / (6 * D) = h ^ 2 / 6 := by field_simp
  have e2 : (D : ℝ) * h ^ 2 / (6 * ((D : ℝ) - 1)) = h ^ 2 / 6 * (1 + 1 / ((D : ℝ) - 1)) := by field_simp; ring
  rw [e1, e2]

theorem cubic_lt_sinh {x : ℝ} (hx : 0 < x) : x + x ^ 3 / 6 < sinh x := by
  have d : ∀ x : ℝ, HasDerivAt (fun x => sinh x - (x + x ^ 3 / 6)) (cosh x - (1 + x ^ 2 / 2)) x := fun x => by
    refine ((hasDerivAt_sinh x).sub ((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv ?_
    norm_num; ring
  have m : StrictMonoOn (fun x => sinh x - (x + x ^ 3 / 6)) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ => (d x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(d x).deriv]
    have h1 : x / 2 < sinh (x / 2) := self_lt_sinh_iff.mpr (half_pos hx)
    have h2 : cosh x = 1 + 2 * sinh (x / 2) ^ 2 := by
      have := cosh_two_mul (x / 2)
      rw [mul_div_cancel₀ _ two_ne_zero, cosh_sq] at this; linarith
    have hx' : 0 < x := hx
    nlinarith
  have := m (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  simp only [sinh_zero] at this
  linarith

/-- The refreshed chain has the limit variance `R_c = δ/sinh δ` with `2 δ tanh(δ/2) = h_⊥²`. It is smaller than the limit `1/(1 + h_⊥²/6)` of the
shadow marginal at every `h_⊥ > 0`, so the two laws differ at large `D`. -/
theorem limit_gap {δ h : ℝ} (hδ : 0 < δ) (e : 2 * δ * tanh (δ / 2) = h ^ 2) : δ / sinh δ < (1 + h ^ 2 / 6)⁻¹ := by
  have t := (KickStep.tanh_le (half_pos hδ).le).2
  have h2 : h ^ 2 ≤ δ ^ 2 := by rw [← e]; nlinarith
  have s := cubic_lt_sinh hδ
  have s0 : 0 < sinh δ := sinh_pos_iff.mpr hδ
  rw [← one_div, div_lt_div_iff₀ s0 (by positivity)]
  nlinarith [sq_nonneg h]

/-! ### Folds of the end radius -/

section folds
variable {c : ℝ}

/-- The derivative of the end radius in the initial radial velocity solves the variational equation along the orbit. -/
theorem variation {R₀ q₀ T : ℝ} (T0 : 0 ≤ T) {z w : ℝ → ℝ × ℝ} (z0 : z 0 = (R₀, q₀)) (hz : ∀ t, HasDerivAt z (field c (z t)) t)
    (w0 : w 0 = (0, 1)) (hw : ∀ t, HasDerivAt w (field' c (z t) (w t)) t) {Z : ℝ → ℝ → ℝ × ℝ}
    (hZ : ∀ᶠ q in 𝓝 q₀, Z q 0 = (R₀, q) ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt (Z q) (field c (Z q t)) (Icc 0 T) t) :
    HasDerivAt (fun q => (Z q T).1) (w T).1 q₀ := by
  have hz' : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (field c (z t)) (Icc 0 T) t := fun t _ => (hz t).hasDerivWithinAt
  obtain ⟨δ, δ0, ρ, near⟩ := FlowDiff.exists_near (field_contDiff c) T0 hz'
  have hN : ∀ᶠ q in 𝓝 q₀, |q - q₀| < δ ∧ Z q 0 = (R₀, q) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (Z q) (field c (Z q t)) (Icc 0 T) t := by
    refine Filter.Eventually.and ?_ hZ
    filter_upwards [Metric.ball_mem_nhds q₀ δ0] with q hq
    simpa [Real.dist_eq] using hq
  set N := {q | |q - q₀| < δ ∧ Z q 0 = (R₀, q) ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt (Z q) (field c (Z q t)) (Icc 0 T) t}
  have N0 : q₀ ∈ N := mem_of_mem_nhds hN
  have e0 : EqOn (Z q₀) z (Icc 0 T) := unique_on N0.2.2 hz' (by rw [N0.2.1, z0])
  have bd : ∀ q ∈ N, ∀ t ∈ Icc 0 T, ‖Z q t‖ ≤ ρ := fun q hq t ht => by
    obtain ⟨y, y0, hy, hb⟩ := near (R₀, q) (by rw [z0]; simpa [Prod.norm_def] using hq.1)
    rw [unique_on hq.2.2 hy (by rw [hq.2.1, y0]) ht]
    exact hb t ht
  have main := FlowDiff.hasDerivWithinAt_initial (field_deriv c) (field'_cont c) N0 bd (fun q hq => hq.2.2) (v := (0, 1))
    (by
      have : HasDerivAt (fun q : ℝ => (R₀, q)) ((0, 1) : ℝ × ℝ) q₀ := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      exact this.hasDerivWithinAt.congr (fun q hq => hq.2.1) N0.2.1) w0
    (fun t ht => by rw [e0 ht]; exact (hw t).hasDerivWithinAt) (t := T) ⟨T0, le_rfl⟩
  exact (hasFDerivAt_fst (𝕜 := ℝ) (p := Z q₀ T)).comp_hasDerivAt q₀ (main.hasDerivAt hN)

/-- Section 3.3, Appendix C: at the circular orbit `(R, q) = (1/c, 0)` the end radius after the arc `T` has the derivative
`(2/√(2c)) sin(√(2c) T)` in the initial radial velocity. -/
theorem circular_fold (hc : 0 < c) {T : ℝ} (T0 : 0 ≤ T) {Z : ℝ → ℝ → ℝ × ℝ}
    (hZ : ∀ᶠ q in 𝓝 0, Z q 0 = (1 / c, q) ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt (Z q) (field c (Z q t)) (Icc 0 T) t) :
    HasDerivAt (fun q => (Z q T).1) (2 / √(2 * c) * sin (√(2 * c) * T)) 0 := by
  set k := √(2 * c)
  have k2 : k ^ 2 = 2 * c := sq_sqrt (by linarith)
  have k0 : k ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  have lin : ∀ t, HasDerivAt (fun t => k * t) k t := fun t => by simpa using (hasDerivAt_id' t).const_mul k
  refine variation T0 (z := fun _ => (1 / c, 0)) (w := fun t => (2 / k * sin (k * t), cos (k * t))) rfl (fun t => ?_)
    (by simp) (fun t => ?_) hZ
  · refine (hasDerivAt_const t ((1 / c, 0) : ℝ × ℝ)).congr_deriv ?_
    unfold SturmFlow.field; ext
    · simp
    · simp [hc.ne']
  · rw [field'_apply]
    refine ((((hasDerivAt_sin _).comp t (lin t)).const_mul (2 / k)).prodMk ((hasDerivAt_cos _).comp t (lin t))).congr_deriv ?_
    ext
    · simp only; field_simp
    · simp only; field_simp; linear_combination (-sin (k * t)) * k2

/-- The derivative at the circular orbit is positive before `π/√(2c)` and vanishes there, and `π/√(2c) = √(3/2) S₁` with `S₁ = π/√(3c)`. -/
theorem circular_first (hc : 0 < c) : (∀ T ∈ Ioo 0 (π / √(2 * c)), 0 < 2 / √(2 * c) * sin (√(2 * c) * T)) ∧
    2 / √(2 * c) * sin (√(2 * c) * (π / √(2 * c))) = 0 ∧ π / √(2 * c) = √(3 / 2) * (π / √(3 * c)) := by
  have k0 : 0 < √(2 * c) := sqrt_pos.mpr (by linarith)
  refine ⟨fun T hT => ?_, ?_, ?_⟩
  · have h1 : 0 < √(2 * c) * T := mul_pos k0 hT.1
    have h2 : √(2 * c) * T < π := by have := (lt_div_iff₀ k0).mp hT.2; linarith
    have := sin_pos_of_pos_of_lt_pi h1 h2
    positivity
  · rw [mul_div_cancel₀ _ k0.ne', sin_pi, mul_zero]
  · have h3 : √(3 * c) = √(3 / 2) * √(2 * c) := by rw [← sqrt_mul (by norm_num)]; congr 1; ring
    have : √(3 / 2 : ℝ) ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
    rw [h3]; field_simp

/-- `G(q) = ∫₀^q e^{c s²} ds`. -/
noncomputable def G (c q : ℝ) : ℝ := ∫ s in (0 : ℝ)..q, exp (c * s ^ 2)

theorem hasDerivAt_G (c q : ℝ) : HasDerivAt (G c) (exp (c * q ^ 2)) q :=
  intervalIntegral.integral_hasDerivAt_right (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.stronglyMeasurableAtFilter (by fun_prop) _ _) (by fun_prop)

theorem G_neg (c q : ℝ) : G c (-q) = -G c q := by
  have := intervalIntegral.integral_comp_neg (a := 0) (b := q) fun s => exp (c * s ^ 2)
  simp only [neg_sq, neg_zero] at this
  rw [G, G, this, intervalIntegral.integral_symm]

theorem G_pos (c : ℝ) {q : ℝ} (hq : 0 < q) : 0 < G c q :=
  intervalIntegral.intervalIntegral_pos_of_pos (Continuous.intervalIntegrable (by fun_prop) _ _) (fun _ => exp_pos _) hq

/-- The even solution `e^{c q²} - 2 c q G(q)` of the variational equation along a ray through the origin. -/
noncomputable def y2 (c q : ℝ) : ℝ := exp (c * q ^ 2) - 2 * c * q * G c q

theorem hasDerivAt_y2 (c q : ℝ) : HasDerivAt (y2 c) (-(2 * c * G c q)) q := by
  have h1 : HasDerivAt (fun q : ℝ => c * q ^ 2) (c * (2 * q)) q := by simpa using (hasDerivAt_pow 2 q).const_mul c
  have h2 : HasDerivAt (fun q : ℝ => 2 * c * q) (2 * c) q := by simpa using (hasDerivAt_id' q).const_mul (2 * c)
  refine (h1.exp.sub (h2.mul (hasDerivAt_G c q))).congr_deriv ?_
  ring

/-- Appendix C: the ray that starts at `R₀ = a²`, `q₀ = -a` passes through the origin. If `e^{c a²} = 2 c a ∫₀^a e^{c s²} ds`, the end radius after the
arc `T` has the derivative `y₂(T - a)/(c G(a))` in the initial radial velocity. -/
theorem radial_fold (hc : 0 < c) {a : ℝ} (ha : 0 < a) (h : y2 c a = 0) {T : ℝ} (T0 : 0 ≤ T) {Z : ℝ → ℝ → ℝ × ℝ}
    (hZ : ∀ᶠ q in 𝓝 (-a), Z q 0 = (a ^ 2, q) ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt (Z q) (field c (Z q t)) (Icc 0 T) t) :
    HasDerivAt (fun q => (Z q T).1) (y2 c (T - a) / (c * G c a)) (-a) := by
  have G0 := G_pos c ha
  have sh : ∀ t, HasDerivAt (fun t => t - a) 1 t := fun t => (hasDerivAt_id' t).sub_const a
  refine variation T0 (z := fun t => ((t - a) ^ 2, t - a)) (w := fun t => (y2 c (t - a) / (c * G c a), -G c (t - a) / G c a)) (by simp)
    (fun t => ?_) ?_ (fun t => ?_) hZ
  · refine (((sh t).fun_pow 2).prodMk (sh t)).congr_deriv ?_
    unfold SturmFlow.field; ext <;> simp
  · have e1 : y2 c (0 - a) = 0 := by rw [zero_sub, y2, G_neg, neg_sq]; rw [y2] at h; linear_combination h
    have e2 : -G c (0 - a) / G c a = 1 := by rw [zero_sub, G_neg, neg_neg, div_self G0.ne']
    simp only [e1, e2, zero_div]
  · rw [field'_apply]
    have d1 := ((hasDerivAt_y2 c (t - a)).comp t (sh t)).div_const (c * G c a)
    have d2 := (((hasDerivAt_G c (t - a)).comp t (sh t)).neg).div_const (G c a)
    refine (d1.prodMk d2).congr_deriv ?_
    ext
    · simp only; field_simp
    · simp only [y2]; field_simp; ring

/-- The derivative of `radial_fold` vanishes at the arc `T = 2a` and is negative after it, so the end radius folds there. -/
theorem radial_fold_sign (hc : 0 < c) {a : ℝ} (ha : 0 < a) (h : y2 c a = 0) :
    y2 c (2 * a - a) / (c * G c a) = 0 ∧ ∀ T, 2 * a < T → y2 c (T - a) / (c * G c a) < 0 := by
  have G0 := G_pos c ha
  refine ⟨by rw [show 2 * a - a = a by ring, h, zero_div], fun T hT => div_neg_of_neg_of_pos ?_ (by positivity)⟩
  have m : StrictAntiOn (y2 c) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) (fun x _ => (hasDerivAt_y2 c x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hasDerivAt_y2 c x).deriv]
    have := G_pos c hx
    have : 0 < 2 * c * G c x := by positivity
    linarith
  have := m (mem_Ici.mpr ha.le) (mem_Ici.mpr (by linarith : (0 : ℝ) ≤ T - a)) (by linarith : a < T - a)
  linarith

theorem G_scale (hc : 0 < c) (τ : ℝ) : G c (τ / √c) = G 1 τ / √c := by
  have k0 : √c ≠ 0 := (sqrt_pos.mpr hc).ne'
  have := intervalIntegral.integral_comp_mul_left (a := 0) (b := τ / √c) (fun s => exp (1 * s ^ 2)) k0
  rw [mul_zero, mul_div_cancel₀ _ k0] at this
  have e : (fun s : ℝ => exp (1 * (√c * s) ^ 2)) = fun s => exp (c * s ^ 2) := by
    funext s; rw [mul_pow, sq_sqrt hc.le, one_mul]
  rw [e] at this
  rw [G, G, this, smul_eq_mul]; ring

/-- `e^{τ²} < 2 τ ∫₀^τ e^{s²} ds` at `τ = 0.925`. -/
theorem y2_neg : y2 1 (925 / 1000) < 0 := by
  let p : ℝ → ℝ := fun s => s + s ^ 3 / 3 + s ^ 5 / 10 + s ^ 7 / 42 + s ^ 9 / 216
  have dp : ∀ s, HasDerivAt p (1 + s ^ 2 + s ^ 4 / 2 + s ^ 6 / 6 + s ^ 8 / 24) s := fun s => by
    refine ((((hasDerivAt_id' s).add ((hasDerivAt_pow 3 s).div_const 3)).add ((hasDerivAt_pow 5 s).div_const 10)).add
      ((hasDerivAt_pow 7 s).div_const 42)).add ((hasDerivAt_pow 9 s).div_const 216) |>.congr_deriv ?_
    norm_num; ring
  have lower : p (925 / 1000) ≤ G 1 (925 / 1000) := by
    have m : MonotoneOn (fun s => G 1 s - p s) (Ici 0) := by
      have d : ∀ s, HasDerivAt (fun s => G 1 s - p s)
          (exp (1 * s ^ 2) - (1 + s ^ 2 + s ^ 4 / 2 + s ^ 6 / 6 + s ^ 8 / 24)) s := fun s => (hasDerivAt_G 1 s).sub (dp s)
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => (d s).continuousAt.continuousWithinAt)
        (fun s _ => (d s).differentiableAt.differentiableWithinAt) fun s _ => ?_
      rw [(d s).deriv, one_mul, sub_nonneg]
      have := sum_le_exp_of_nonneg (sq_nonneg s) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
      norm_num at this
      calc _ = 1 + s ^ 2 + (s ^ 2) ^ 2 / 2 + (s ^ 2) ^ 3 / 6 + (s ^ 2) ^ 4 / 24 := by ring
        _ ≤ _ := this
    have := m (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 925 / 1000)) (by norm_num)
    have g0 : G 1 0 = 0 := by rw [G, intervalIntegral.integral_same]
    simp only [g0, p] at this
    norm_num at this
    simp only [p]; norm_num; linarith
  have upper : exp (1 * (925 / 1000 : ℝ) ^ 2) ≤ 23530 / 10000 := by
    have := exp_bound' (x := (925 / 1000 : ℝ) ^ 2) (by positivity) (by norm_num) (n := 8) (by norm_num)
    rw [one_mul]
    refine this.trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have pv : (12726 / 10000 : ℝ) ≤ p (925 / 1000) := by simp only [p]; norm_num
  rw [y2]
  nlinarith

/-- There is a ray through the origin that folds after the arc `2a < 1.02 S₁`. -/
theorem fold_root (hc : 0 < c) : ∃ a, 0 < a ∧ y2 c a = 0 ∧ 2 * a < 102 / 100 * (π / √(3 * c)) := by
  have cy : ContinuousOn (y2 1) (Icc 0 (925 / 1000)) := fun x _ => (hasDerivAt_y2 1 x).continuousAt.continuousWithinAt
  have y0 : y2 1 0 = 1 := by simp [y2]
  obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 925 / 1000) cy
    (show (0 : ℝ) ∈ Icc (y2 1 (925 / 1000)) (y2 1 0) from ⟨y2_neg.le, by rw [y0]; norm_num⟩)
  have τ0 : 0 < τ := by
    rcases hτ.1.eq_or_lt with h | h
    · rw [← h, y0] at e; norm_num at e
    · exact h
  have k0 : 0 < √c := sqrt_pos.mpr hc
  have k2 : √c ^ 2 = c := sq_sqrt hc.le
  refine ⟨τ / √c, by positivity, ?_, ?_⟩
  · rw [y2, G_scale hc, div_pow, k2]
    rw [y2] at e
    have h1 : c * (τ ^ 2 / c) = 1 * τ ^ 2 := by field_simp
    rw [h1, show 2 * c * (τ / √c) * (G 1 τ / √c) = 2 * 1 * τ * G 1 τ * (c / √c ^ 2) by ring, k2, div_self hc.ne', mul_one]
    exact e
  · rw [sqrt_mul (by norm_num)]
    have s3 : √3 < 17320509 / 10000000 := by rw [sqrt_lt' (by norm_num)]; norm_num
    have s0 : 0 < √(3 : ℝ) := sqrt_pos.mpr (by norm_num)
    have hp := pi_gt_d4
    have h1 : 2 * τ ≤ 185 / 100 := by have := hτ.2; linarith
    have h2 : 185 / 100 * √3 < 102 / 100 * π := by nlinarith
    rw [show 102 / 100 * (π / (√3 * √c)) = 102 / 100 * π / √3 / √c by field_simp, show 2 * (τ / √c) = 2 * τ / √c by ring]
    refine div_lt_div_of_pos_right (h1.trans_lt ?_) k0
    rw [lt_div_iff₀ s0]; exact h2

end folds

end RTS.TextCleanGauss
