import RTS.Concentration.UniformStep.KickInvariantVariables
import RTS.HighDim.MeanField.ProductStationaryLaw
import RTS.Dynamics.PolarGaussian.ShiftedGaussianNoise

/-!
# A refresh that starts from a unit direction has a bounded density with respect to the Gaussian law
(finite-step unit-speed thermostat, `thm:unit-speed`)

Let `u` be uniform on the sphere, `ξ ~ N(0, I)` independent and `c² + s² = 1`. The law of `c √N u + s ξ` has a density with
respect to `N(0, I)` that is bounded by a constant that does not depend on the dimension `N`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.SphereDirectionalMehler

open Sampler ProductStart GaussianStart

section density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Density at `w` of `c a + s ξ` with respect to the standard Gaussian law. -/
noncomputable def mm (c s : ℝ) (a w : E) : ℝ :=
  (s ^ Module.finrank ℝ E)⁻¹ * exp (-(c ^ 2 * ‖a‖ ^ 2 - 2 * c * ⟪a, w⟫ + c ^ 2 * ‖w‖ ^ 2) / (2 * s ^ 2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mm_symm (c s : ℝ) (a w : E) : mm c s a w = mm c s w a := by
  unfold mm; rw [real_inner_comm]; congr 2; ring

theorem measurable_mm (c s : ℝ) : Measurable fun p : E × E => mm c s p.1 p.2 := by unfold mm; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mm_dir (c s r : ℝ) (u : Dir E) (w : E) : mm c s (r • (u : E)) w =
    (s ^ Module.finrank ℝ E)⁻¹ * exp (-(c ^ 2 * r ^ 2 - 2 * c * r * ⟪(u : E), w⟫ + c ^ 2 * ‖w‖ ^ 2) / (2 * s ^ 2)) := by
  have hu : ‖(u : E)‖ = 1 := by simpa using u.2
  rw [mm, norm_smul, hu, mul_one, norm_eq_abs, sq_abs, real_inner_smul_left]; congr 3; ring

variable {c s : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem dens_eq (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) (a w : E) :
    |(s ^ Module.finrank ℝ E)⁻¹| * exp (-L0 (s⁻¹ • (w - c • a))) = exp (-L0 w) * mm c s a w := by
  rw [abs_of_pos (by positivity), mm, mul_left_comm, ← exp_add]
  congr 2
  unfold L0
  rw [norm_smul, mul_pow, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_inv, norm_eq_abs, norm_eq_abs,
    inv_pow, sq_abs, sq_abs, real_inner_comm]
  field_simp
  linear_combination (‖w‖ ^ 2) * cs

attribute [irreducible] mm

/-- The density formula. -/
theorem mehler (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) (a : E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, f (c • a + s • ξ) ∂stdGaussian E = ∫⁻ w, ENNReal.ofReal (mm c s a w) * f w ∂stdGaussian E := by
  have mL := measurable_L0 (E := E)
  have m1 : Measurable fun w : E => mm c s a w := (measurable_mm c s).comp measurable_prodMk_left
  let g : E → ℝ≥0∞ := fun w => ENNReal.ofReal (exp (-L0 (s⁻¹ • (w - c • a)))) * f w
  have mg : Measurable g := by
    have : Measurable fun w : E => L0 (s⁻¹ • (w - c • a)) := mL.comp (by fun_prop)
    exact (ENNReal.measurable_ofReal.comp (measurable_exp.comp this.neg)).mul hf
  rw [← withDensity_L0, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have e1 : ∀ ξ : E, ((fun x : E => ENNReal.ofReal (exp (-L0 x))) * fun ξ => f (c • a + s • ξ)) ξ =
      g (c • a + s • ξ) := fun ξ => by
    simp only [Pi.mul_apply, g]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ s0.ne', one_smul]
  have e2 : ∫⁻ ξ : E, g (c • a + s • ξ) = ENNReal.ofReal |(s ^ Module.finrank ℝ E)⁻¹| * ∫⁻ y : E, g y := by
    have h := Measure.map_addHaar_smul (volume : Measure E) s0.ne'
    have mG : Measurable fun y : E => g (c • a + y) := by fun_prop
    have h2 := lintegral_map (μ := (volume : Measure E)) mG (measurable_const_smul s)
    rw [← h2, h, lintegral_smul_measure, smul_eq_mul, lintegral_add_left_eq_self g (c • a)]
  rw [lintegral_congr e1, e2, ← lintegral_const_mul _ mg]
  refine lintegral_congr fun w => ?_
  simp only [Pi.mul_apply, g]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (exp_pos _).le]
  rw [dens_eq s0 cs]

theorem total (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) (w : E) : ∫⁻ a, ENNReal.ofReal (mm c s a w) ∂stdGaussian E = 1 := by
  have h := mehler s0 cs w (f := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_one, measure_univ] at h
  rw [h]; exact lintegral_congr fun a => by rw [mm_symm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Along a ray, the density at `r₀` is controlled by its values at one point above and one point below. -/
theorem three (s0 : 0 < s) {K r₀ r₁ r₂ : ℝ} (h1 : r₀ ≤ r₁) (h1' : r₁ ≤ r₀ + K) (h2 : r₂ ≤ r₀) (h2' : r₀ - K ≤ r₂)
    (u : Dir E) (w : E) : mm c s (r₀ • (u : E)) w ≤
      exp (c ^ 2 * K ^ 2 / (2 * s ^ 2)) * (mm c s (r₁ • (u : E)) w + mm c s (r₂ • (u : E)) w) := by
  rw [mm_dir, mm_dir, mm_dir]
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪(u : E), w⟫ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (s ^ Module.finrank ℝ E)⁻¹ := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  rw [← ht, ← hB]
  have key : ∀ r : ℝ, |r - r₀| ≤ K → 0 ≤ (r - r₀) * (c * t - c ^ 2 * r₀) →
      B * exp (-(c ^ 2 * r₀ ^ 2 - 2 * c * r₀ * t + c ^ 2 * ‖w‖ ^ 2) / (2 * s ^ 2)) ≤ exp (c ^ 2 * K ^ 2 / (2 * s ^ 2)) *
        (B * exp (-(c ^ 2 * r ^ 2 - 2 * c * r * t + c ^ 2 * ‖w‖ ^ 2) / (2 * s ^ 2))) := fun r hr h => by
    rw [mul_left_comm, ← exp_add, ← add_div]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))) B0.le
    have q : (r - r₀) ^ 2 ≤ K ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    have := mul_le_mul_of_nonneg_left q (sq_nonneg c)
    nlinarith
  rcases le_total (c ^ 2 * r₀) (c * t) with k | k
  · refine (key r₁ (abs_le.mpr ⟨by linarith, by linarith⟩) (mul_nonneg (by linarith) (by linarith))).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (exp_pos _).le
  · refine (key r₂ (abs_le.mpr ⟨by linarith, by linarith⟩)
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (exp_pos _).le

/-- Density at `w` of `c r u + s ξ` with `u` uniform on the sphere. -/
noncomputable def fr (c s r : ℝ) (w : E) : ℝ≥0∞ := ∫⁻ u : Dir E, ENNReal.ofReal (mm c s (r • (u : E)) w) ∂unif E

theorem measurable_mmd (c s : ℝ) : Measurable fun p : (ℝ × E) × Dir E => ENNReal.ofReal (mm c s (p.1.1 • (p.2 : E)) p.1.2) :=
  ENNReal.measurable_ofReal.comp ((measurable_mm c s).comp
    ((measurable_fst.fst.smul (measurable_subtype_coe.comp measurable_snd)).prodMk measurable_fst.snd))

theorem measurable_fr [Nontrivial E] (c s : ℝ) : Measurable fun p : ℝ × E => fr c s p.1 p.2 :=
  (measurable_mmd c s).lintegral_prod_right'

/-- The norm and the direction of a Gaussian vector are independent. -/
theorem polarE [Nontrivial E] (e : Dir E) {φ : ℝ × Dir E → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x : E, φ (‖x‖, dir e x) ∂stdGaussian E = ∫⁻ x : E, ∫⁻ u, φ (‖x‖, u) ∂unif E ∂stdGaussian E := by
  have h := (MeanStart.indep_dir (E := E) e).symm.map_prod_eq_prod_map_map measurable_norm.aemeasurable
    (dir_meas e).aemeasurable
  have h1 := lintegral_map (μ := stdGaussian E) hφ (measurable_norm.prodMk (dir_meas e))
  rw [← h1, h, dir_law e]
  have : IsProbabilityMeasure ((stdGaussian E).map fun x : E => ‖x‖) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [lintegral_prod _ hφ.aemeasurable, lintegral_map hφ.lintegral_prod_right' measurable_norm]

theorem avg [Nontrivial E] (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) (w : E) : ∫⁻ x : E, fr c s ‖x‖ w ∂stdGaussian E = 1 := by
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  have mφ : Measurable fun p : ℝ × Dir E => ENNReal.ofReal (mm c s (p.1 • (p.2 : E)) w) :=
    (measurable_mmd c s).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have h := polarE e mφ
  unfold fr
  rw [← h, ← total s0 cs w]
  exact lintegral_congr fun x => by simp only [SphereMoments.norm_smul_dir]

end density

section window

/-- The norm of a Gaussian vector is within a bounded distance above `√N`, and below `√N`, with probabilities that have a lower
bound that does not depend on the dimension. -/
theorem window : ∃ K p : ℝ, 0 < K ∧ 0 < p ∧ p ≤ 1 ∧ ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d : ℝ), 0 ≤ d → d ^ 2 = Module.finrank ℝ E →
      16 ≤ Module.finrank ℝ E → p ≤ (stdGaussian E).real {x | d ≤ ‖x‖ ∧ ‖x‖ ≤ d + K} ∧
        p ≤ (stdGaussian E).real {x | ‖x‖ ≤ d ∧ d - K ≤ ‖x‖} := by
  obtain ⟨M, hM⟩ : ∃ M, M = DstarMoments.MM 2 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; exact DstarMoments.MM_nonneg 2
  obtain ⟨L, hL⟩ : ∃ L, L = M + 1 := ⟨_, rfl⟩
  have L1 : 1 ≤ L := by linarith
  have L0 : 0 < L := by linarith
  refine ⟨8 * L, 1 / (32 * L ^ 2), by positivity, by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; nlinarith
  intro E _ _ _ _ _ d d0 hd h16
  have d16 : (16 : ℝ) ≤ d ^ 2 := by rw [hd]; exact_mod_cast h16
  have d4 : 4 ≤ d := by nlinarith
  have dp : 0 < d := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y : E → ℝ, Y = StepNoise.Yn d := ⟨_, rfl⟩
  have eY : ∀ x : E, Y x = (‖x‖ ^ 2 - d ^ 2) / d := fun x => by rw [hY]; rfl
  have mY : Measurable Y := by rw [hY]; exact StepMoments.measurable_Yn d
  have mem : ∀ j, Integrable (fun x : E => Y x ^ (2 * j)) (stdGaussian E) ∧ ∫ x, Y x ^ (2 * j) ∂stdGaussian E ≤
      DstarMoments.MM j := by
    rw [hY]; exact DstarMoments.Yn_pow d0 hd h16
  obtain ⟨i4, b4⟩ := mem 2
  obtain ⟨i2, -⟩ := mem 1
  norm_num at i4 b4 i2
  rw [← hM] at b4
  have i1 : Integrable Y (stdGaussian E) := by
    refine ((integrable_const (1 : ℝ)).add i2).mono' mY.aestronglyMeasurable (.of_forall fun x => ?_)
    simp only [Pi.add_apply, norm_eq_abs]
    nlinarith [sq_abs (Y x), sq_nonneg (|Y x| - 1), abs_nonneg (Y x)]
  have n2 : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) := ChiMoments.integrable_norm 2
  have n4 : Integrable (fun x : E => ‖x‖ ^ 4) (stdGaussian E) := ChiMoments.integrable_norm 4
  obtain ⟨w2, w4⟩ := SphereMoments.norm_moments (E := E)
  rw [← hd] at w2 w4
  have E1 : ∫ x, Y x ∂stdGaussian E = 0 := by
    simp only [eY]
    rw [integral_div, integral_sub n2 (integrable_const _), w2]; simp
  have E2 : ∫ x, Y x ^ 2 ∂stdGaussian E = 2 := by
    have e : ∀ x : E, Y x ^ 2 = (‖x‖ ^ 4 - 2 * d ^ 2 * ‖x‖ ^ 2 + d ^ 4) / d ^ 2 := fun x => by rw [eY]; field_simp; ring
    simp only [e]
    have s1 : ∫ x : E, (‖x‖ ^ 4 - 2 * d ^ 2 * ‖x‖ ^ 2 + d ^ 4) ∂stdGaussian E =
        ∫ x : E, (‖x‖ ^ 4 - 2 * d ^ 2 * ‖x‖ ^ 2) ∂stdGaussian E + ∫ _ : E, d ^ 4 ∂stdGaussian E :=
      integral_add (n4.sub (n2.const_mul _)) (integrable_const _)
    have s2 : ∫ x : E, (‖x‖ ^ 4 - 2 * d ^ 2 * ‖x‖ ^ 2) ∂stdGaussian E =
        ∫ x : E, ‖x‖ ^ 4 ∂stdGaussian E - ∫ x : E, 2 * d ^ 2 * ‖x‖ ^ 2 ∂stdGaussian E := integral_sub n4 (n2.const_mul _)
    rw [integral_div, s1, s2, integral_const_mul, w2, w4]
    simp only [integral_const, probReal_univ, one_smul]
    field_simp; ring
  -- one inequality for both signs
  have main : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ A : Set E, MeasurableSet A → (∀ x, 0 ≤ σ * Y x → σ * Y x ≤ 8 * L → x ∈ A) →
      1 / (32 * L ^ 2) ≤ (stdGaussian E).real A := fun σ hσ A mA hA => by
    have pt : ∀ x, (Y x ^ 2 / L - Y x ^ 4 / L ^ 3 + σ * Y x) / 2 ≤ A.indicator (fun _ => 8 * L) x + Y x ^ 2 / (8 * L) :=
        fun x => by
      obtain ⟨y, hy⟩ : ∃ y, y = σ * Y x := ⟨_, rfl⟩
      have y2 : Y x ^ 2 = y ^ 2 := by rw [hy, mul_pow, hσ, one_mul]
      have y4 : Y x ^ 4 = y ^ 4 := by rw [show Y x ^ 4 = (Y x ^ 2) ^ 2 by ring, y2]; ring
      rw [y2, y4, ← hy]
      have a1 : y ^ 2 / L - y ^ 4 / L ^ 3 ≤ |y| := by
        obtain ⟨t, ht⟩ : ∃ t, t = |y| / L := ⟨_, rfl⟩
        have t0 : 0 ≤ t := by rw [ht]; positivity
        have e1 : |y| = t * L := by rw [ht]; field_simp
        have e2 : y ^ 2 = t ^ 2 * L ^ 2 := by rw [← sq_abs, e1]; ring
        have e3 : y ^ 4 = t ^ 4 * L ^ 4 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, e2]; ring
        rw [e2, e3, e1]
        have : t ^ 2 * L ^ 2 / L - t ^ 4 * L ^ 4 / L ^ 3 = (t ^ 2 - t ^ 4) * L := by field_simp
        rw [this]
        refine mul_le_mul_of_nonneg_right ?_ L0.le
        nlinarith [mul_nonneg t0 (sq_nonneg (t - 1)), mul_nonneg t0 (sq_nonneg t), sq_nonneg (t - 1)]
      have a2 : 0 ≤ y ^ 2 / (8 * L) := by positivity
      rcases le_total y 0 with k | k
      · have : (0 : ℝ) ≤ A.indicator (fun _ => 8 * L) x := Set.indicator_nonneg (fun _ _ => by positivity) x
        rw [abs_of_nonpos k] at a1; linarith
      rw [abs_of_nonneg k] at a1
      rcases le_total y (8 * L) with k2 | k2
      · have hm := hA x (by rw [← hy]; exact k) (by rw [← hy]; exact k2)
        rw [Set.indicator_of_mem hm]; linarith
      · have : (0 : ℝ) ≤ A.indicator (fun _ => 8 * L) x := Set.indicator_nonneg (fun _ _ => by positivity) x
        have : y ≤ y ^ 2 / (8 * L) := by rw [le_div_iff₀ (by positivity)]; nlinarith
        linarith
    have iA : Integrable (A.indicator fun _ : E => 8 * L) (stdGaussian E) := (integrable_const _).indicator mA
    have l1 : Integrable (fun x => Y x ^ 2 / L - Y x ^ 4 / L ^ 3) (stdGaussian E) := (i2.div_const _).sub (i4.div_const _)
    have l2 : Integrable (fun x => σ * Y x) (stdGaussian E) := i1.const_mul σ
    have I := integral_mono ((l1.add l2).div_const 2) (iA.add (i2.div_const (8 * L))) pt
    simp only [Pi.add_apply] at I
    rw [integral_div, integral_add l1 l2, integral_sub (i2.div_const _) (i4.div_const _), integral_div, integral_div,
      integral_const_mul, E1, E2, integral_add iA (i2.div_const _), integral_indicator_const _ mA, integral_div, E2,
      smul_eq_mul] at I
    have k1 : (∫ x, Y x ^ 4 ∂stdGaussian E) / L ^ 3 ≤ 1 / L := by
      rw [div_le_div_iff₀ (by positivity) L0]
      have : (∫ x, Y x ^ 4 ∂stdGaussian E) ≤ L ^ 2 := b4.trans (by nlinarith)
      nlinarith
    have k2 : 1 / (4 * L) ≤ (stdGaussian E).real A * (8 * L) := by
      have e1 : 2 / (8 * L) = 1 / (4 * L) := by field_simp; norm_num
      have e2 : 1 / L = 4 * (1 / (4 * L)) := by field_simp
      have e3 : 2 / L = 8 * (1 / (4 * L)) := by field_simp; norm_num
      rw [e1, e3] at I; rw [e2] at k1; linarith
    calc 1 / (32 * L ^ 2) = 1 / (4 * L) / (8 * L) := by field_simp; norm_num
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; exact k2
  constructor
  · refine main 1 (by norm_num) _ ((measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)) fun x h1 h2 => ?_
    rw [one_mul, eY] at h1 h2
    have g1 : d ^ 2 ≤ ‖x‖ ^ 2 := by
      have := mul_nonneg h1 d0; rw [div_mul_cancel₀ _ dp.ne'] at this; linarith
    rw [div_le_iff₀ dp] at h2
    exact ⟨(pow_le_pow_iff_left₀ d0 (norm_nonneg _) two_ne_zero).mp g1,
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (by nlinarith)⟩
  · refine main (-1) (by norm_num) _ ((measurableSet_le measurable_norm measurable_const).inter
      (measurableSet_le measurable_const measurable_norm)) fun x h1 h2 => ?_
    rw [eY, neg_one_mul, ← neg_div] at h1 h2
    have g1 : ‖x‖ ^ 2 ≤ d ^ 2 := by
      have := mul_nonneg h1 d0; rw [div_mul_cancel₀ _ dp.ne'] at this; linarith
    rw [div_le_iff₀ dp] at h2
    refine ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) d0 two_ne_zero).mp g1, ?_⟩
    rcases le_total d (8 * L) with k | k
    · linarith [norm_nonneg x]
    · have : (d - 8 * L) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero).mp this

end window

end RTS.SphereDirectionalMehler
