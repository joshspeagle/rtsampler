import RTS.Bias.EveryLength.TwoTrajectoriesNearFlow

/-!
# Two trajectories with fresh directions have a common part (paper: `thm:every-length`, common part)

If the end of two trajectories of `φ` has full rank at `x₀`, then two steps of every chain whose random maps are close to `φ` with a fixed positive probability have a common part for
all starts near `x₀`: a multiple of the volume on a ball (`local_low`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace NNReal Pointwise

namespace RTS.ClasLocal

open Sampler NoisyStep BiasKernel GapNoiseDoeblin ZigRev ZigNoise ClasSlice ClasPair

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The law of the normalized vector `e + w` for `w` uniform in the ball of radius `1/2` is at most a multiple of the uniform law. -/
theorem cone_low : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ c ≠ 0 ∧ ∀ (e : Dir E) (f : Dir E → ℝ≥0∞), Measurable f →
    ∫⁻ w in ball (0 : E) (1 / 2), f (nrm e (e + w)) ≤ c * ∫⁻ u, f u ∂unif E := by
  obtain ⟨b, hb⟩ : ∃ b, b = volume (ball (0 : E) 1) := ⟨_, rfl⟩
  have b0 : b ≠ 0 := by rw [hb]; exact ball_ne
  have bt : b ≠ ∞ := by rw [hb]; exact ball_top
  refine ⟨b * ENNReal.ofReal (((1 + 1 / 2) / (1 / 2 : ℝ)) ^ Module.finrank ℝ E), ENNReal.mul_ne_top bt ENNReal.ofReal_ne_top,
    mul_ne_zero b0 (ENNReal.ofReal_pos.mpr (by positivity)).ne', fun e f hf => ?_⟩
  have m1 : Measurable fun w : E => nrm e ((e : E) + w) := by
    have := meas_pert e 1
    simpa only [one_smul] using this
  have le : ((volume : Measure E).restrict (ball 0 (1 / 2))).map (fun w => nrm e ((e : E) + w)) ≤
      (b * ENNReal.ofReal (((1 + 1 / 2) / (1 / 2 : ℝ)) ^ Module.finrank ℝ E)) • unif E := Measure.le_iff.mpr fun A hA => by
    have mb : MeasurableSet (ball (0 : E) 1) := isOpen_ball.measurableSet
    rw [Measure.map_apply m1 hA, Measure.restrict_apply (m1 hA), Measure.smul_apply, smul_eq_mul]
    have c := cone e (δ := 1 / 2) (by norm_num) (by norm_num) hA
    rw [bal, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' mb, ← hb] at c
    have sub : (fun w : E => nrm e ((e : E) + w)) ⁻¹' A ∩ ball 0 (1 / 2) ⊆
        (1 / 2 : ℝ) • ((fun v : E => nrm e ((e : E) + (1 / 2 : ℝ) • v)) ⁻¹' A ∩ ball 0 1) := fun w hw => by
      refine ⟨(2 : ℝ) • w, ⟨?_, ?_⟩, ?_⟩
      · change nrm e ((e : E) + (1 / 2 : ℝ) • (2 : ℝ) • w) ∈ A
        rw [smul_smul]; norm_num; exact hw.1
      · have := mem_ball_zero_iff.mp hw.2
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg zero_le_two]; linarith
      · change (1 / 2 : ℝ) • (2 : ℝ) • w = w
        rw [smul_smul]; norm_num
    calc _ ≤ _ := measure_mono sub
      _ ≤ volume ((fun v : E => nrm e ((e : E) + (1 / 2 : ℝ) • v)) ⁻¹' A ∩ ball 0 1) := by
          rw [Measure.addHaar_smul]
          refine mul_le_of_le_one_left (zero_le) ?_
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_of_nonneg (by positivity)]
          exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = b * (b⁻¹ * volume ((fun v : E => nrm e ((e : E) + (1 / 2 : ℝ) • v)) ⁻¹' A ∩ ball 0 1)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel b0 bt, one_mul]
      _ ≤ b * (ENNReal.ofReal (((1 + 1 / 2) / (1 / 2 : ℝ)) ^ Module.finrank ℝ E) * unif E A) := mul_le_mul' le_rfl c
      _ = _ := by ring
  calc ∫⁻ w in ball (0 : E) (1 / 2), f (nrm e (e + w)) = ∫⁻ u, f u ∂((volume : Measure E).restrict (ball 0 (1 / 2))).map (fun w => nrm e ((e : E) + w)) := (lintegral_map hf m1).symm
    _ ≤ ∫⁻ u, f u ∂((b * ENNReal.ofReal (((1 + 1 / 2) / (1 / 2 : ℝ)) ^ Module.finrank ℝ E)) • unif E) := lintegral_mono' le le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- **Shifts along a family.** The integral over a ball of the product space is at least the mean over the family of the integrals over a smaller ball. -/
theorem shift_low {f : E × E → ℝ≥0∞} (hf : Measurable f) (P₁ P₂ : E →L[ℝ] E) {δ r : ℝ} (δ1 : δ ≤ 1 / 4) (hP : ∀ a, ‖a‖ ≤ r → ‖P₁ a‖ ≤ 1 / 4 ∧ ‖P₂ a‖ ≤ 1 / 4) :
    ∫⁻ w in ball (0 : E) δ ×ˢ ball (0 : E) δ, ∫⁻ a in closedBall (0 : E) r, f (w.1 + P₁ a, w.2 + P₂ a) ∂(volume : Measure E) ∂((volume : Measure E).prod volume) ≤
      volume (closedBall (0 : E) r) * ∫⁻ w in ball (0 : E) (1 / 2) ×ˢ ball (0 : E) (1 / 2), f w ∂((volume : Measure E).prod volume) := by
  have mU : MeasurableSet (ball (0 : E) δ ×ˢ ball (0 : E) δ) := isOpen_ball.measurableSet.prod isOpen_ball.measurableSet
  have mV : MeasurableSet (ball (0 : E) (1 / 2) ×ˢ ball (0 : E) (1 / 2)) := isOpen_ball.measurableSet.prod isOpen_ball.measurableSet
  have mB : MeasurableSet (closedBall (0 : E) r) := isClosed_closedBall.measurableSet
  have mg : Measurable fun q : (E × E) × E => f (q.1.1 + P₁ q.2, q.1.2 + P₂ q.2) := hf.comp (by fun_prop)
  rw [lintegral_lintegral_swap mg.aemeasurable]
  have pt : ∀ a ∈ closedBall (0 : E) r, ∫⁻ w in ball (0 : E) δ ×ˢ ball (0 : E) δ, f (w.1 + P₁ a, w.2 + P₂ a) ∂((volume : Measure E).prod volume) ≤
      ∫⁻ w in ball (0 : E) (1 / 2) ×ˢ ball (0 : E) (1 / 2), f w ∂((volume : Measure E).prod volume) := fun a ha => by
    obtain ⟨h1, h2⟩ := hP a (mem_closedBall_zero_iff.mp ha)
    rw [← lintegral_indicator mU, ← lintegral_indicator mV,
      ← lintegral_add_right_eq_self (μ := (volume : Measure E).prod volume) ((ball (0 : E) (1 / 2) ×ˢ ball (0 : E) (1 / 2)).indicator f) (P₁ a, P₂ a)]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ ball (0 : E) δ ×ˢ ball (0 : E) δ
    · have w1 := mem_ball_zero_iff.mp hw.1
      have w2 := mem_ball_zero_iff.mp hw.2
      have hw' : w + (P₁ a, P₂ a) ∈ ball (0 : E) (1 / 2) ×ˢ ball (0 : E) (1 / 2) :=
        ⟨mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by linarith)), mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by linarith))⟩
      rw [indicator_of_mem hw, indicator_of_mem hw']; rfl
    · rw [indicator_of_notMem hw]; exact zero_le
  calc _ ≤ ∫⁻ _ in closedBall (0 : E) r, ∫⁻ w in ball (0 : E) (1 / 2) ×ˢ ball (0 : E) (1 / 2), f w ∂((volume : Measure E).prod volume) := setLIntegral_mono' mB pt
    _ = _ := by rw [setLIntegral_const, mul_comm]

/-- Two steps of a random map, as an iterated integral. -/
theorem sq_eq {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Phase E → Phase E} (mY : Measurable fun p : Phase E × Ω => Y p.2 p.1) (x : E)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(kn P (fs Y) ^ 2) x = ∫⁻ ω, ∫⁻ ω', ∫⁻ u, ∫⁻ v, f (Y ω' ((Y ω (x, u)).1, v)).1 ∂unif E ∂unif E ∂P ∂P := by
  have mX := meas_fs mY
  haveI : IsMarkovKernel (kn P (fs Y)) := markov_ker mX
  have m0 : Measurable fun p : (Ω × Dir E) × (Ω × Dir E) => f (Y p.2.1 ((Y p.1.1 (x, p.1.2)).1, p.2.2)).1 := by
    have m1 : Measurable fun p : (Ω × Dir E) × (Ω × Dir E) => (Y p.1.1 (x, p.1.2)).1 :=
      measurable_fst.comp (mY.comp (f := fun p : (Ω × Dir E) × (Ω × Dir E) => (((x, p.1.2) : Phase E), p.1.1)) (by fun_prop))
    exact hf.comp (measurable_fst.comp (mY.comp (f := fun p : (Ω × Dir E) × (Ω × Dir E) => (((Y p.1.1 (x, p.1.2)).1, p.2.2), p.2.1)) ((m1.prodMk (by fun_prop)).prodMk (by fun_prop))))
  have r : ∫⁻ y, f y ∂(kn P (fs Y) ^ 2) x = ∫⁻ ω, ∫⁻ u, ∫⁻ ω', ∫⁻ w, f (Y ω' ((Y ω (x, u)).1, w)).1 ∂unif E ∂P ∂unif E ∂P := by
    rw [pow_two]
    change ∫⁻ y, f y ∂(kn P (fs Y) ∘ₖ kn P (fs Y)) x = _
    rw [Kernel.lintegral_comp _ _ _ hf, kn_lint mX (by exact hf.lintegral_kernel)]
    simp only [kn_lint mX hf]; rfl
  rw [r]
  refine lintegral_congr fun ω => ?_
  have m1 : Measurable fun q : Dir E × Ω => ∫⁻ w, f (Y q.2 ((Y ω (x, q.1)).1, w)).1 ∂unif E :=
    (m0.comp (f := fun q : (Dir E × Ω) × Dir E => ((ω, q.1.1), (q.1.2, q.2))) (by fun_prop)).lintegral_prod_right'
  exact lintegral_lintegral_swap m1.aemeasurable

/-- **A common part of two steps** for all starts near a point of full rank. The maps are close to `φ` and have bounded second differences on an event of probability at least `g`. -/
theorem local_low {φ : Phase E → Phase E} {R C S : ℝ} (C0 : 0 ≤ C) (hφ : Reg φ R C) (S0 : 0 ≤ S) (path : ∀ z, ‖(φ z).1 - z.1‖ ≤ S) {x₀ : E}
    (hR : ‖x₀‖ + S + 2 ≤ R) {e₁ e₂ : Dir E} {P₁ P₂ : E →L[ℝ] E} {Λ : E ≃L[ℝ] E} {ρ κ : ℝ} (H : Full φ x₀ e₁ e₂ P₁ P₂ Λ ρ κ) :
    ∃ (δ r' : ℝ) (y₀ : E), 0 < δ ∧ 0 < r' ∧ ∀ g : ℝ, 0 < g → ∃ m : ℝ≥0∞, m ≠ 0 ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → Phase E → Phase E) (Gd : Set Ω),
      (Measurable fun p : Phase E × Ω => Y p.2 p.1) → MeasurableSet Gd → ENNReal.ofReal g ≤ P Gd →
        (∀ ω ∈ Gd, Reg (Y ω) R C ∧ ∀ z : Phase E, ‖z.1‖ ≤ R → ‖(Y ω z).1 - (φ z).1‖ ≤ δ) →
          ∀ x ∈ ball x₀ δ, ∀ A : Set E, MeasurableSet A → m * volume (A ∩ closedBall y₀ r') ≤ (kn P (fs Y) ^ 2) x A := by
  obtain ⟨C₁, c1, l1, s1⟩ := nrm_dd e₁
  obtain ⟨C₂, c2, l2, s2⟩ := nrm_dd e₂
  obtain ⟨r, δ, κ', r0, δ0, δ1, k0, k1, hP, near⟩ := near_pair C0 hφ S0 path hR ⟨c1, l1, s1⟩ ⟨c2, l2, s2⟩ H
  obtain ⟨c, ct, c0, hc⟩ := cone_low (E := E)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = Gm φ φ e₁ e₂ P₁ P₂ x₀ 0 0 0 := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = (‖(Λ.symm : E →L[ℝ] E)‖⁻¹ - κ') * r / 2 := ⟨_, rfl⟩
  have r'0 : 0 < r' := by rw [hr']; have : 0 < ‖(Λ.symm : E →L[ℝ] E)‖⁻¹ - κ' := by linarith
                          positivity
  obtain ⟨K, hK⟩ : ∃ K, K = ENNReal.ofReal ((‖(Λ : E →L[ℝ] E)‖ + κ') ^ Module.finrank ℝ E) := ⟨_, rfl⟩
  have Kt : K ≠ ∞ := by rw [hK]; exact ENNReal.ofReal_ne_top
  obtain ⟨U, hU⟩ : ∃ U : Set (E × E), U = ball (0 : E) δ ×ˢ ball (0 : E) δ := ⟨_, rfl⟩
  have mU : MeasurableSet U := by rw [hU]; exact isOpen_ball.measurableSet.prod isOpen_ball.measurableSet
  obtain ⟨vU, hvU⟩ : ∃ v, v = ((volume : Measure E).prod volume) U := ⟨_, rfl⟩
  have vU0 : vU ≠ 0 := by
    rw [hvU, hU, Measure.prod_prod]
    exact mul_ne_zero (measure_ball_pos _ _ δ0).ne' (measure_ball_pos _ _ δ0).ne'
  obtain ⟨vB, hvB⟩ : ∃ v, v = volume (closedBall (0 : E) r) := ⟨_, rfl⟩
  have vBt : vB ≠ ∞ := by rw [hvB]; exact measure_closedBall_lt_top.ne
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = K * vB * (c * c) := ⟨_, rfl⟩
  have Zt : Z ≠ ∞ := by rw [hZ]; exact ENNReal.mul_ne_top (ENNReal.mul_ne_top Kt vBt) (ENNReal.mul_ne_top ct ct)
  refine ⟨δ, r', y₀, δ0, r'0, fun g g0 => ?_⟩
  obtain ⟨gg, hgg⟩ : ∃ gg, gg = ENNReal.ofReal g := ⟨_, rfl⟩
  have gg0 : gg ≠ 0 := by rw [hgg]; exact (ENNReal.ofReal_pos.mpr g0).ne'
  refine ⟨gg * gg * (Z⁻¹ * vU), mul_ne_zero (mul_ne_zero gg0 gg0) (mul_ne_zero (ENNReal.inv_ne_zero.mpr Zt) vU0), fun Ω _ P _ Y Gd mY mG hPG hY x hx A mA => ?_⟩
  have hx' : ‖x - x₀‖ ≤ δ := by rw [mem_ball, dist_eq_norm] at hx; exact hx.le
  -- the lower bound for a pair of good maps
  have pair : ∀ ω ∈ Gd, ∀ ω' ∈ Gd, Z⁻¹ * vU * volume (A ∩ closedBall y₀ r') ≤ ∫⁻ u, ∫⁻ v, A.indicator 1 (Y ω' ((Y ω (x, u)).1, v)).1 ∂unif E ∂unif E := fun ω hω ω' hω' => by
    obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Dir E × Dir E → ℝ≥0∞, f₀ = fun q => A.indicator 1 (Y ω' ((Y ω (x, q.1)).1, q.2)).1 := ⟨_, rfl⟩
    have m1 : Measurable fun q : Dir E × Dir E => (Y ω (x, q.1)).1 := measurable_fst.comp (mY.comp (f := fun q : Dir E × Dir E => (((x, q.1) : Phase E), ω)) (by fun_prop))
    have mf₀ : Measurable f₀ := by
      rw [hf₀]
      exact (measurable_one.indicator mA).comp (measurable_fst.comp (mY.comp (f := fun q : Dir E × Dir E => (((Y ω (x, q.1)).1, q.2), ω')) ((m1.prodMk measurable_snd).prodMk measurable_const)))
    have n1 : ∀ e : Dir E, Measurable fun w : E => nrm e ((e : E) + w) := fun e => by
      have := meas_pert e 1
      simpa only [one_smul] using this
    obtain ⟨f, hf⟩ : ∃ f : E × E → ℝ≥0∞, f = fun w => f₀ (nrm e₁ (e₁ + w.1), nrm e₂ (e₂ + w.2)) := ⟨_, rfl⟩
    have mf : Measurable f := by rw [hf]; exact mf₀.comp (((n1 e₁).comp measurable_fst).prodMk ((n1 e₂).comp measurable_snd))
    -- from the directions to vectors near `e₁`, `e₂`
    have s1 : ∫⁻ w in ball (0 : E) (1 / 2) ×ˢ ball (0 : E) (1 / 2), f w ∂((volume : Measure E).prod volume) ≤ c * c * ∫⁻ u, ∫⁻ v, f₀ (u, v) ∂unif E ∂unif E := by
      rw [← Measure.prod_restrict, lintegral_prod _ mf.aemeasurable]
      have mi : Measurable fun u : Dir E => ∫⁻ v, f₀ (u, v) ∂unif E := mf₀.lintegral_prod_right'
      calc _ ≤ ∫⁻ w₁ in ball (0 : E) (1 / 2), c * ∫⁻ v, f₀ (nrm e₁ (e₁ + w₁), v) ∂unif E := lintegral_mono fun w₁ => by
            rw [hf]; exact hc e₂ (fun v => f₀ (nrm e₁ (e₁ + w₁), v)) (mf₀.comp measurable_prodMk_left)
        _ = c * ∫⁻ w₁ in ball (0 : E) (1 / 2), ∫⁻ v, f₀ (nrm e₁ (e₁ + w₁), v) ∂unif E := lintegral_const_mul _ (mi.comp (n1 e₁))
        _ ≤ c * (c * ∫⁻ u, ∫⁻ v, f₀ (u, v) ∂unif E ∂unif E) := mul_le_mul' le_rfl (hc e₁ (fun u => ∫⁻ v, f₀ (u, v) ∂unif E) mi)
        _ = _ := by ring
    -- the volume along the family
    have s2 : ∀ w ∈ U, volume (A ∩ closedBall y₀ r') ≤ K * ∫⁻ a in closedBall (0 : E) r, f (w.1 + P₁ a, w.2 + P₂ a) := fun w hw => by
      rw [hU] at hw
      obtain ⟨q1, q2⟩ := near (Y ω) (Y ω') (hY ω hω).1 (hY ω' hω').1 (hY ω hω).2 (hY ω' hω').2 x w.1 w.2 hx' (mem_ball_zero_iff.mp hw.1).le (mem_ball_zero_iff.mp hw.2).le
      have cv := cover Λ k0 r0.le q1 A
      have mS : MeasurableSet {a : E | ‖a‖ ≤ r ∧ Gm (Y ω) (Y ω') e₁ e₂ P₁ P₂ x w.1 w.2 a ∈ A} := by
        have mG : Measurable fun a : E => Gm (Y ω) (Y ω') e₁ e₂ P₁ P₂ x w.1 w.2 a := by
          have m3 : Measurable fun a : E => (Y ω (x, nrm e₁ (e₁ + (w.1 + P₁ a)))).1 :=
            measurable_fst.comp (mY.comp (f := fun a : E => (((x, nrm e₁ (e₁ + (w.1 + P₁ a))) : Phase E), ω))
              ((measurable_const.prodMk ((n1 e₁).comp (f := fun a : E => w.1 + P₁ a) (by fun_prop))).prodMk measurable_const))
          exact measurable_fst.comp (mY.comp (f := fun a : E => (((Y ω (x, nrm e₁ (e₁ + (w.1 + P₁ a)))).1, nrm e₂ (e₂ + (w.2 + P₂ a))), ω'))
            ((m3.prodMk ((n1 e₂).comp (f := fun a : E => w.2 + P₂ a) (by fun_prop))).prodMk measurable_const))
        exact (measurableSet_le measurable_norm measurable_const).inter (mG mA)
      have e : ∫⁻ a in closedBall (0 : E) r, f (w.1 + P₁ a, w.2 + P₂ a) = volume {a : E | ‖a‖ ≤ r ∧ Gm (Y ω) (Y ω') e₁ e₂ P₁ P₂ x w.1 w.2 a ∈ A} := by
        rw [← lintegral_indicator_one mS, ← lintegral_indicator isClosed_closedBall.measurableSet]
        refine lintegral_congr fun a => ?_
        by_cases ha : a ∈ closedBall (0 : E) r
        · rw [indicator_of_mem ha, hf, hf₀]
          by_cases hG : Gm (Y ω) (Y ω') e₁ e₂ P₁ P₂ x w.1 w.2 a ∈ A
          · rw [indicator_of_mem (show a ∈ {a : E | ‖a‖ ≤ r ∧ _ ∈ A} from ⟨mem_closedBall_zero_iff.mp ha, hG⟩)]
            exact indicator_of_mem hG 1
          · rw [indicator_of_notMem (show a ∉ {a : E | ‖a‖ ≤ r ∧ _ ∈ A} from fun h => hG h.2)]
            exact indicator_of_notMem hG 1
        · rw [indicator_of_notMem ha, indicator_of_notMem (show a ∉ {a : E | ‖a‖ ≤ r ∧ _ ∈ A} from fun h => ha (mem_closedBall_zero_iff.mpr h.1))]
      rw [e, hK]
      refine le_trans (measure_mono (inter_subset_inter_right _ (closedBall_subset_closedBall' ?_))) cv
      rw [dist_comm, dist_eq_norm, hy₀]
      rw [← hr'] at q2
      have : (‖(Λ.symm : E →L[ℝ] E)‖⁻¹ - κ') * r = r' + r' := by rw [hr']; ring
      linarith
    have s3 := shift_low mf P₁ P₂ δ1 hP
    rw [← hU, ← hvB] at s3
    have s4 : vU * volume (A ∩ closedBall y₀ r') ≤ K * ∫⁻ w in U, ∫⁻ a in closedBall (0 : E) r, f (w.1 + P₁ a, w.2 + P₂ a) ∂(volume : Measure E) ∂((volume : Measure E).prod volume) := by
      have mi : Measurable fun w : E × E => ∫⁻ a in closedBall (0 : E) r, f (w.1 + P₁ a, w.2 + P₂ a) :=
        (mf.comp (f := fun q : (E × E) × E => (q.1.1 + P₁ q.2, q.1.2 + P₂ q.2)) (by fun_prop)).lintegral_prod_right'
      rw [← lintegral_const_mul _ mi, mul_comm, hvU, ← setLIntegral_const]
      exact setLIntegral_mono' mU s2
    have s5 : vU * volume (A ∩ closedBall y₀ r') ≤ Z * ∫⁻ u, ∫⁻ v, f₀ (u, v) ∂unif E ∂unif E :=
      calc _ ≤ _ := s4
        _ ≤ K * (vB * (c * c * ∫⁻ u, ∫⁻ v, f₀ (u, v) ∂unif E ∂unif E)) := mul_le_mul' le_rfl (s3.trans (mul_le_mul' le_rfl s1))
        _ = _ := by rw [hZ]; ring
    rw [hf₀] at s5
    calc Z⁻¹ * vU * volume (A ∩ closedBall y₀ r') = Z⁻¹ * (vU * volume (A ∩ closedBall y₀ r')) := by ring
      _ ≤ Z⁻¹ * (Z * _) := mul_le_mul' le_rfl s5
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_of_le_one_left (zero_le) (ENNReal.inv_mul_le_one Z)
  -- the integral over the good event
  have e : (kn P (fs Y) ^ 2) x A = ∫⁻ ω, ∫⁻ ω', ∫⁻ u, ∫⁻ v, A.indicator 1 (Y ω' ((Y ω (x, u)).1, v)).1 ∂unif E ∂unif E ∂P ∂P := by
    rw [← lintegral_indicator_one mA]
    exact sq_eq mY x (measurable_one.indicator mA)
  rw [e]
  obtain ⟨v, hv⟩ : ∃ v, v = Z⁻¹ * vU * volume (A ∩ closedBall y₀ r') := ⟨_, rfl⟩
  calc gg * gg * (Z⁻¹ * vU) * volume (A ∩ closedBall y₀ r') = v * gg * gg := by rw [hv]; ring
    _ ≤ v * P Gd * P Gd := mul_le_mul' (mul_le_mul' le_rfl (by rw [hgg]; exact hPG)) (by rw [hgg]; exact hPG)
    _ = ∫⁻ _ in Gd, ∫⁻ _ in Gd, v ∂P ∂P := by rw [setLIntegral_const, setLIntegral_const]
    _ ≤ ∫⁻ ω in Gd, ∫⁻ ω', ∫⁻ u, ∫⁻ v, A.indicator 1 (Y ω' ((Y ω (x, u)).1, v)).1 ∂unif E ∂unif E ∂P ∂P :=
        setLIntegral_mono' mG fun ω hω => (setLIntegral_mono' mG fun ω' hω' => by rw [hv]; exact pair ω hω ω' hω').trans (setLIntegral_le_lintegral _ _)
    _ ≤ _ := setLIntegral_le_lintegral _ _

end RTS.ClasLocal
