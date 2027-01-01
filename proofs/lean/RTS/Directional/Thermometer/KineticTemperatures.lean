import RTS.Dynamics.Step.RayTracer

/-!
# Kinetic temperatures: the average over the directions and the Nosé-Hoover thermostat (paper: Section 7, running text)

`average_one`: the directional temperatures of any law of a unit direction average to one.
`increment_mean`: a stationary sequence whose increments are bounded below has integrable increments of mean zero.
`energy_one`: every stationary law of SGNHT has `E ‖p‖² = D`, for every target and every gradient noise.
-/

open MeasureTheory Measure ProbabilityTheory Filter Topology Real Set
open scoped RealInnerProductSpace ENNReal

namespace RTS.TextDirTemp

open RTS.Sampler

section average

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- The directional temperature `T_i = D E (u · b_i)²` under a law `P` of the direction `u`. -/
noncomputable def temp (P : Measure (Dir E)) (b : OrthonormalBasis ι ℝ E) (i : ι) : ℝ :=
  Module.finrank ℝ E * ∫ u, ⟪(u : E), b i⟫ ^ 2 ∂P

/-- Unit speed fixes the average of the directional temperatures at one, for every law of the direction and every basis. -/
theorem average_one (hD : 0 < Module.finrank ℝ E) (P : Measure (Dir E)) [IsProbabilityMeasure P] (b : OrthonormalBasis ι ℝ E) :
    (Module.finrank ℝ E : ℝ)⁻¹ * ∑ i, temp P b i = 1 := by
  have hi : ∀ i, Integrable (fun u : Dir E => ⟪(u : E), b i⟫ ^ 2) P := fun i => by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_pow, sq_le_one_iff₀ (abs_nonneg _)]
    calc |⟪(u : E), b i⟫| ≤ ‖(u : E)‖ * ‖b i‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [norm_dir, b.norm_eq_one, one_mul]
  have e : ∑ i, ∫ u : Dir E, ⟪(u : E), b i⟫ ^ 2 ∂P = 1 := by
    rw [← integral_finsetSum _ fun i _ => hi i]
    have : ∀ u : Dir E, ∑ i, ⟪(u : E), b i⟫ ^ 2 = 1 := fun u => by
      have h := b.sum_sq_norm_inner_left (u : E)
      simp only [Real.norm_eq_abs, sq_abs] at h
      rw [h, norm_dir, one_pow]
    simp [this]
  have hD' : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [temp]
  rw [← Finset.mul_sum, e]; field_simp

end average

section increments

/-- A bounded increasing function that approaches the identity. -/
noncomputable def cut (n : ℕ) (x : ℝ) : ℝ := (n + 1) * arctan (x / (n + 1))

theorem arctan_lip (s t : ℝ) : |arctan s - arctan t| ≤ |s - t| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := arctan) (C := 1) (s := univ) (x := t) (y := s)
    (fun x _ => differentiable_arctan x) (fun x _ => ?_) convex_univ (mem_univ _) (mem_univ _)
  · simpa using h
  · rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity)

theorem cut_lip (n : ℕ) (a y : ℝ) : |cut n (a + y) - cut n a| ≤ |y| := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [cut, cut, ← mul_sub, abs_mul, abs_of_pos hn]
  calc (n + 1 : ℝ) * |arctan ((a + y) / (n + 1)) - arctan (a / (n + 1))|
      ≤ (n + 1) * |(a + y) / (n + 1) - a / (n + 1)| := mul_le_mul_of_nonneg_left (arctan_lip _ _) hn.le
    _ = |y| := by
        rw [← sub_div, add_sub_cancel_left, abs_div, abs_of_pos hn]; field_simp

theorem cut_mono (n : ℕ) : Monotone (cut n) := fun a b hab => by
  unfold cut
  have : (0 : ℝ) < n + 1 := by positivity
  gcongr

theorem cut_tendsto (x : ℝ) : Tendsto (fun n : ℕ => cut n x) atTop (𝓝 x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [cut]
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_arctan 0)
  have ht : Tendsto (fun n : ℕ => x / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n => ?_⟩
    · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    · exact div_ne_zero hx (by positivity)
  have h2 := (h.comp ht).const_mul x
  simp only [Function.comp_def, zero_add, arctan_zero, sub_zero, smul_eq_mul] at h2
  norm_num at h2
  refine h2.congr fun n => ?_
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [cut]; field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- If `X + Y` has the law of `X` and `Y` is bounded below, then `Y` is integrable with mean zero. No moment of `X` is needed. -/
theorem increment_mean {X Y : Ω → ℝ} (mX : Measurable X) (mY : Measurable Y) {c : ℝ} (hc : ∀ w, -c ≤ Y w)
    (hs : P.map (fun w => X w + Y w) = P.map X) : Integrable Y P ∧ ∫ w, Y w ∂P = 0 := by
  have mc : ∀ n, Measurable (cut n) := fun n => by unfold cut; fun_prop
  have ic : ∀ n (Z : Ω → ℝ), Measurable Z → Integrable (fun w => cut n (Z w)) P := fun n Z mZ => by
    refine (integrable_const ((n + 1 : ℝ) * (π / 2))).mono' ((mc n).comp mZ).aestronglyMeasurable (.of_forall fun w => ?_)
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [Real.norm_eq_abs, cut, abs_mul, abs_of_pos hn]
    gcongr
    exact abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩
  have i1 : ∀ n, Integrable (fun w => cut n (X w + Y w) - cut n (X w)) P := fun n =>
    (ic n (fun w => X w + Y w) (mX.add mY)).sub (ic n _ mX)
  have zero : ∀ n, ∫ w, (cut n (X w + Y w) - cut n (X w)) ∂P = 0 := fun n => by
    rw [integral_sub (ic n (fun w => X w + Y w) (mX.add mY)) (ic n _ mX), sub_eq_zero]
    have a := integral_map (μ := P) (φ := fun w => X w + Y w) (mX.add mY).aemeasurable (f := cut n) (mc n).aestronglyMeasurable
    have b := integral_map (μ := P) mX.aemeasurable (f := cut n) (mc n).aestronglyMeasurable
    rw [← a, ← b, hs]
  have low : ∀ n w, 0 ≤ cut n (X w + Y w) - cut n (X w) + |c| := fun n w => by
    rcases le_total 0 (Y w) with h | h
    · have := cut_mono n (by linarith : X w ≤ X w + Y w)
      linarith [abs_nonneg c]
    · have h1 := (abs_le.mp (cut_lip n (X w) (Y w))).1
      rw [abs_of_nonpos h] at h1
      linarith [hc w, le_abs_self c]
  have lim : ∀ w, Tendsto (fun n => cut n (X w + Y w) - cut n (X w)) atTop (𝓝 (Y w)) := fun w => by
    simpa using (cut_tendsto (X w + Y w)).sub (cut_tendsto (X w))
  have pos : ∀ w, 0 ≤ Y w + |c| := fun w => by linarith [hc w, le_abs_self c]
  have fat : ∫⁻ w, ENNReal.ofReal (Y w + |c|) ∂P ≤ ENNReal.ofReal |c| := by
    calc ∫⁻ w, ENNReal.ofReal (Y w + |c|) ∂P
        = ∫⁻ w, liminf (fun n => ENNReal.ofReal (cut n (X w + Y w) - cut n (X w) + |c|)) atTop ∂P :=
          lintegral_congr fun w => ((ENNReal.tendsto_ofReal ((lim w).add_const _)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ w, ENNReal.ofReal (cut n (X w + Y w) - cut n (X w) + |c|) ∂P) atTop :=
          lintegral_liminf_le fun n =>
            ((((mc n).comp (mX.add mY)).sub ((mc n).comp mX)).add_const _).ennreal_ofReal
      _ = ENNReal.ofReal |c| := by
          have : ∀ n, ∫⁻ w, ENNReal.ofReal (cut n (X w + Y w) - cut n (X w) + |c|) ∂P = ENNReal.ofReal |c| := fun n => by
            have i3 : Integrable (fun w => cut n (X w + Y w) - cut n (X w) + |c|) P := (i1 n).add (integrable_const _)
            rw [← ofReal_integral_eq_lintegral_ofReal i3 (.of_forall (low n))]
            congr 1
            exact (integral_add (i1 n) (integrable_const |c|)).trans (by rw [zero n]; simp)
          rw [show (fun n => ∫⁻ w, ENNReal.ofReal (cut n (X w + Y w) - cut n (X w) + |c|) ∂P) = fun _ => ENNReal.ofReal |c| from
            funext this]
          exact liminf_const _
  have iY' : Integrable (fun w => Y w + |c|) P := by
    refine ⟨(mY.add_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall pos)]
    exact fat.trans_lt ENNReal.ofReal_lt_top
  have iY : Integrable Y P := (iY'.sub (integrable_const |c|)).congr (.of_forall fun w => by simp)
  refine ⟨iY, ?_⟩
  have t := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n w => cut n (X w + Y w) - cut n (X w)) (f := Y)
    (fun w => |Y w|) (fun n => (i1 n).aestronglyMeasurable) iY.abs
    (fun n => .of_forall fun w => cut_lip n _ _) (.of_forall lim)
  simp only [zero] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

end increments

section thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : Type*} [MeasurableSpace W]

/-- One step of SGNHT on `(x, p, ξ)`: a drift, a kick with friction `ξ` by the random force `F x w`, which contains the
score, its noise and any added noise, and the update of `ξ` by `|p|²/D - 1`. -/
noncomputable def nht (h Q : ℝ) (F : E → W → E) (z : E × E × ℝ) (w : W) : E × E × ℝ :=
  (z.1 + h • z.2.1, (1 - z.2.2 * h) • z.2.1 + h • F (z.1 + h • z.2.1) w,
    z.2.2 + h / Q * (‖(1 - z.2.2 * h) • z.2.1 + h • F (z.1 + h • z.2.1) w‖ ^ 2 / Module.finrank ℝ E - 1))

theorem measurable_nht (h Q : ℝ) {F : E → W → E} (mF : Measurable fun q : E × W => F q.1 q.2) :
    Measurable fun q : (E × E × ℝ) × W => nht h Q F q.1 q.2 := by
  have mx : Measurable fun q : (E × E × ℝ) × W => q.1.1 + h • q.1.2.1 := by fun_prop
  have mf : Measurable fun q : (E × E × ℝ) × W => F (q.1.1 + h • q.1.2.1) q.2 := mF.comp (mx.prodMk measurable_snd)
  have mp : Measurable fun q : (E × E × ℝ) × W => (1 - q.1.2.2 * h) • q.1.2.1 + h • F (q.1.1 + h • q.1.2.1) q.2 := by fun_prop
  unfold nht
  exact mx.prodMk (mp.prodMk (by fun_prop))

/-- Every stationary law of SGNHT has mean kinetic energy `E |p|²/D = 1`. Target, noise, step and thermostat mass are
arbitrary. -/
theorem energy_one {h Q : ℝ} (h0 : 0 < h) (hQ : 0 < Q) (hD : 0 < Module.finrank ℝ E) {F : E → W → E}
    (mF : Measurable fun q : E × W => F q.1 q.2) (γ : Measure W) [IsProbabilityMeasure γ]
    (μ : Measure (E × E × ℝ)) [IsProbabilityMeasure μ] (hs : (μ.prod γ).map (fun q => nht h Q F q.1 q.2) = μ) :
    Integrable (fun z => ‖z.2.1‖ ^ 2) μ ∧ (∫ z, ‖z.2.1‖ ^ 2 ∂μ) / Module.finrank ℝ E = 1 := by
  have mN := measurable_nht h Q mF
  have hD' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hD
  have hhQ : 0 < h / Q := by positivity
  set D : ℝ := (Module.finrank ℝ E : ℝ) with hDdef
  let Y : (E × E × ℝ) × W → ℝ := fun q => h / Q * (‖(nht h Q F q.1 q.2).2.1‖ ^ 2 / D - 1)
  have mY : Measurable Y := by fun_prop
  have law : (μ.prod γ).map (fun q => q.1.2.2 + Y q) = (μ.prod γ).map (fun q => q.1.2.2) := by
    have a : (μ.prod γ).map (fun q => q.1.2.2 + Y q) = μ.map (fun z => z.2.2) := by
      conv_rhs => rw [← hs]
      rw [Measure.map_map (by fun_prop) mN]
      rfl
    have b : (μ.prod γ).map (fun q : (E × E × ℝ) × W => q.1.2.2) = μ.map (fun z => z.2.2) := by
      have := Measure.map_map (μ := μ.prod γ) (f := Prod.fst) (g := fun z : E × E × ℝ => z.2.2) (by fun_prop) measurable_fst
      rw [show (fun q : (E × E × ℝ) × W => q.1.2.2) = (fun z : E × E × ℝ => z.2.2) ∘ Prod.fst from rfl, ← this]
      congr 1
      exact (measurePreserving_fst (μ := μ) (ν := γ)).map_eq
    rw [a, b]
  obtain ⟨iY, eY⟩ := increment_mean (P := μ.prod γ) (X := fun q => q.1.2.2) (Y := Y) (by fun_prop) mY (c := h / Q)
    (fun q => by
      have : 0 ≤ ‖(nht h Q F q.1 q.2).2.1‖ ^ 2 / D := by positivity
      simp only [Y]; nlinarith) law
  have e : ∀ q, ‖(nht h Q F q.1 q.2).2.1‖ ^ 2 = D * (Q / h * Y q + 1) := fun q => by
    simp only [Y]; field_simp; ring
  have i1 : Integrable (fun q : (E × E × ℝ) × W => ‖(nht h Q F q.1 q.2).2.1‖ ^ 2) (μ.prod γ) := by
    simp only [e]; exact ((iY.const_mul _).add (integrable_const _)).const_mul _
  have mG : Measurable fun z : E × E × ℝ => ‖z.2.1‖ ^ 2 := by fun_prop
  have i2 : Integrable (fun z : E × E × ℝ => ‖z.2.1‖ ^ 2) μ := by
    rw [← hs, integrable_map_measure mG.aestronglyMeasurable mN.aemeasurable]
    exact i1
  refine ⟨i2, ?_⟩
  have e1 : ∫ z, ‖z.2.1‖ ^ 2 ∂μ = ∫ q, ‖(nht h Q F q.1 q.2).2.1‖ ^ 2 ∂μ.prod γ := by
    conv_lhs => rw [← hs]
    exact integral_map mN.aemeasurable mG.aestronglyMeasurable
  rw [e1]
  simp only [e]
  rw [integral_const_mul, integral_add (iY.const_mul _) (integrable_const _), integral_const_mul, eY]
  simp [hD'.ne']

end thermostat

end RTS.TextDirTemp
