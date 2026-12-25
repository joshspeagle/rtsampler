import RTS.Langevin.SquareTimes.KickedVelocityLaw
import RTS.Langevin.CoordinateTimes.FixedDirectionStep

/-!
# A common part of the laws after two steps (paper: `thm:observable-times`(i), minorization)

The position pair moves by `h/2` times the sum of the velocity pairs before and after a kick (`yy_ks`). So two kicks give a density on
`R⁴` that is bounded below on a ball (`two`). `law_two` writes the law after two steps as an image of two independent noises.
-/

open MeasureTheory Measure Real ProbabilityTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS.ObsMinor

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift LimitLinear RadiusKick RadiusOsc CoordPath IatPath IatNear ObsState
  ObsKick

/-- The unit ball of the plane. -/
noncomputable abbrev B1 : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict (closedBall 0 1)

/-- Translations and dilations of the plane. -/
theorem shift_low {b Λ : ℝ} (hb : b ≠ 0) {c : ℝ × ℝ} (hc : 1 + ‖c‖ ≤ |b| * Λ) {g : ℝ × ℝ → ℝ≥0∞} (mg : Measurable g) :
    ENNReal.ofReal |(b ^ 2)⁻¹| * ∫⁻ p, g p ∂B1 ≤ ∫⁻ z in closedBall (0 : ℝ × ℝ) Λ, g (c + b • z) := by
  have mB : MeasurableSet (closedBall (0 : ℝ × ℝ) 1) := measurableSet_closedBall
  have mi : Measurable ((closedBall (0 : ℝ × ℝ) 1).indicator g) := mg.indicator mB
  have e1 : ∫⁻ p, (closedBall (0 : ℝ × ℝ) 1).indicator g p ∂(volume : Measure (ℝ × ℝ)) =
      ∫⁻ p, (closedBall (0 : ℝ × ℝ) 1).indicator g (c + p) ∂(volume : Measure (ℝ × ℝ)) := (lintegral_add_left_eq_self _ c).symm
  have m2 : Measurable fun p : ℝ × ℝ => (closedBall (0 : ℝ × ℝ) 1).indicator g (c + p) := mi.comp (measurable_const_add c)
  have e2 := lintegral_map (μ := (volume : Measure (ℝ × ℝ))) m2 (measurable_const_smul b)
  rw [Measure.map_addHaar_smul _ hb, lintegral_smul_measure, smul_eq_mul, Module.finrank_prod, Module.finrank_self] at e2
  rw [← lintegral_indicator mB, e1, e2, ← lintegral_indicator measurableSet_closedBall]
  refine lintegral_mono fun z => ?_
  by_cases hz : c + b • z ∈ closedBall (0 : ℝ × ℝ) 1
  · have : z ∈ closedBall (0 : ℝ × ℝ) Λ := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      have t : |b| * ‖z‖ ≤ 1 + ‖c‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul]
        calc ‖b • z‖ = ‖(c + b • z) - c‖ := by rw [add_sub_cancel_left]
          _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
      exact le_of_mul_le_mul_left (t.trans hc) (abs_pos.mpr hb)
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem this]
  · rw [Set.indicator_of_notMem hz]; exact zero_le

/-- **Two kicks.** `Z` is the velocity of the first step, `U` that of the second. -/
theorem two {Ω : Type*} [MeasurableSpace Ω] {N : Measure Ω} [IsProbabilityMeasure N] {Z : Ω → ℝ × ℝ} {U : Ω × Ω → ℝ × ℝ} (mZ : Measurable Z)
    (mU : Measurable U) {G : Set Ω} (mG : MeasurableSet G) {m₁ m₂ Λ b b' : ℝ} (hb : b ≠ 0) {c : ℝ × ℝ}
    (hc : 1 + (‖c‖ + |b'|) ≤ |b| * Λ) (h1 : ENNReal.ofReal m₁ • (volume : Measure (ℝ × ℝ)).restrict (closedBall 0 Λ) ≤ (N.restrict G).map Z)
    (h2 : ∀ ω ∈ G, ENNReal.ofReal m₂ • B1 ≤ N.map fun ω' => U (ω, ω')) :
    (ENNReal.ofReal m₁ * ENNReal.ofReal m₂ * ENNReal.ofReal |(b ^ 2)⁻¹|) • B1.prod B1 ≤
      (N.prod N).map fun p => (U p, c + b • Z p.1 + b' • U p) := by
  have mF : Measurable fun p : Ω × Ω => (U p, c + b • Z p.1 + b' • U p) :=
    mU.prodMk (((mZ.comp measurable_fst).const_smul b |>.const_add c).add (mU.const_smul b'))
  refine Measure.le_iff.mpr fun A mA => ?_
  obtain ⟨f, hf⟩ : ∃ f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞, f = A.indicator 1 := ⟨_, rfl⟩
  have mf : Measurable f := by rw [hf]; exact measurable_one.indicator mA
  have mfF : Measurable fun p : Ω × Ω => f (U p, c + b • Z p.1 + b' • U p) := mf.comp mF
  rw [← lintegral_indicator_one mA, ← lintegral_indicator_one mA, ← hf, lintegral_smul_measure, smul_eq_mul, lintegral_map mf mF,
    lintegral_prod _ mfF.aemeasurable]
  have mq : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => f (q.2, c + b • q.1 + b' • q.2) :=
    mf.comp (measurable_snd.prodMk (((measurable_fst.const_smul b).const_add c).add (measurable_snd.const_smul b')))
  have mg : Measurable fun z : ℝ × ℝ => ∫⁻ v, f (v, c + b • z + b' • v) ∂B1 := mq.lintegral_prod_right'
  have s1 : ∀ ω ∈ G, ENNReal.ofReal m₂ * ∫⁻ v, f (v, c + b • Z ω + b' • v) ∂B1 ≤
      ∫⁻ ω', f (U (ω, ω'), c + b • Z ω + b' • U (ω, ω')) ∂N := fun ω hω => by
    have mv : Measurable fun v : ℝ × ℝ => f (v, c + b • Z ω + b' • v) := mq.comp measurable_prodMk_left
    have := lintegral_mono' (h2 ω hω) (le_refl fun v : ℝ × ℝ => f (v, c + b • Z ω + b' • v))
    have mu : Measurable fun ω' => U (ω, ω') := mU.comp measurable_prodMk_left
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map mv mu] at this
    exact this
  have s2 : ENNReal.ofReal m₁ * ∫⁻ z in closedBall (0 : ℝ × ℝ) Λ, ∫⁻ v, f (v, c + b • z + b' • v) ∂B1 ≤
      ∫⁻ ω in G, ∫⁻ v, f (v, c + b • Z ω + b' • v) ∂B1 ∂N := by
    have := lintegral_mono' h1 (le_refl fun z : ℝ × ℝ => ∫⁻ v, f (v, c + b • z + b' • v) ∂B1)
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map mg mZ] at this
    exact this
  have s3 : ENNReal.ofReal |(b ^ 2)⁻¹| * ∫⁻ q, f q ∂B1.prod B1 ≤
      ∫⁻ z in closedBall (0 : ℝ × ℝ) Λ, ∫⁻ v, f (v, c + b • z + b' • v) ∂B1 := by
    rw [lintegral_lintegral_swap mq.aemeasurable, lintegral_prod _ mf.aemeasurable, ← lintegral_const_mul _ mf.lintegral_prod_right']
    refine setLIntegral_mono' measurableSet_closedBall fun v hv => ?_
    have hv' : ‖c + b' • v‖ ≤ ‖c‖ + |b'| := by
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (mem_closedBall_zero_iff.mp hv)
    have := shift_low hb (c := c + b' • v) (Λ := Λ) (by linarith) (mf.comp (measurable_prodMk_left (x := v)))
    refine this.trans (le_of_eq (lintegral_congr fun z => ?_))
    simp only [Function.comp]
    rw [add_right_comm]
  calc _ = ENNReal.ofReal m₂ * (ENNReal.ofReal m₁ * (ENNReal.ofReal |(b ^ 2)⁻¹| * ∫⁻ q, f q ∂B1.prod B1)) := by ring
    _ ≤ ENNReal.ofReal m₂ * ∫⁻ ω in G, ∫⁻ v, f (v, c + b • Z ω + b' • v) ∂B1 ∂N := mul_le_mul_right ((mul_le_mul_right s3 _).trans s2) _
    _ = ∫⁻ ω in G, ENNReal.ofReal m₂ * ∫⁻ v, f (v, c + b • Z ω + b' • v) ∂B1 ∂N := (lintegral_const_mul _ (mg.comp mZ)).symm
    _ ≤ ∫⁻ ω in G, ∫⁻ ω', f (U (ω, ω'), c + b • Z ω + b' • U (ω, ω')) ∂N ∂N := setLIntegral_mono' mG s1
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The mass of the common part. -/
theorem mass {m₁ m₂ b : ℝ} (h1 : 0 < m₁) (h2 : 0 < m₂) (hb : b ≠ 0) : ∃ ε : ℝ, 0 < ε ∧
    ENNReal.ofReal ε = ((ENNReal.ofReal m₁ * ENNReal.ofReal m₂ * ENNReal.ofReal |(b ^ 2)⁻¹|) • B1.prod B1) Set.univ := by
  have v0 : 0 < volume (closedBall (0 : ℝ × ℝ) 1) := measure_closedBall_pos _ _ one_pos
  have v1 : volume (closedBall (0 : ℝ × ℝ) 1) ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have p : 0 < (volume (closedBall (0 : ℝ × ℝ) 1)).toReal := ENNReal.toReal_pos v0.ne' v1
  refine ⟨m₁ * m₂ * |(b ^ 2)⁻¹| * ((volume (closedBall (0 : ℝ × ℝ) 1)).toReal * (volume (closedBall (0 : ℝ × ℝ) 1)).toReal),
    by positivity, ?_⟩
  rw [Measure.smul_apply, smul_eq_mul, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h1.le, ENNReal.ofReal_mul p.le,
    ENNReal.ofReal_toReal v1]

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The position moves with the mean velocity.** -/
theorem yy_ks (h σ R d κ : ℝ) (e : E) (s : E × Dir E) (ζ : E) : yy d R e (ks h σ d κ s ζ) =
    (vv h σ R d κ e s ζ, (yy d R e s).2 + (h / 2) • ((yy d R e s).1 + vv h σ R d κ e s ζ)) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · have := kick_rad h σ d κ R s ζ
    change zR d R (ks h σ d κ s ζ) / 2 = zR d R s / 2 + h / 2 * (zQ d s + zQ d (ks h σ d κ s ζ))
    rw [this]; ring
  · change d * ⟪e, mid h s.1 s.2 + (h / 2) • (dirK h σ d κ s.1 s.2 ζ : E)⟫ =
      d * ⟪e, s.1⟫ + h / 2 * (d * ⟪e, (s.2 : E)⟫ + d * ⟪e, (dirK h σ d κ s.1 s.2 ζ : E)⟫)
    rw [mid, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]; ring

end one

/-- The law after two steps as an image of two noises. -/
theorem law_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {h σ d κ ν : ℝ} {Y : Type*} [MeasurableSpace Y] {a : E × Dir E → Y} (ma : Measurable a) (s : E × Dir E) :
    (seqL (NL E)).map (fun ω => a (run (Φ h σ d κ ν) s ω 2)) =
      ((NL E).prod (NL E)).map fun p => a (Φ h σ d κ ν (Φ h σ d κ ν (s, p.1), p.2)) := by
  have mΦ := measurable_Φ (E := E) (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν)
  have m2 : Measurable fun p : (E × E) × (E × E) => a (Φ h σ d κ ν (Φ h σ d κ ν (s, p.1), p.2)) :=
    ma.comp (mΦ.comp ((mΦ.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m3 : Measurable fun ω : ℕ → E × E => a (run (Φ h σ d κ ν) s ω 2) := ma.comp (measurable_from mΦ s 2)
  have m4 : Measurable fun p : (E × E) × (E × E) => f (a (Φ h σ d κ ν (Φ h σ d κ ν (s, p.1), p.2))) := hf.comp m2
  rw [lintegral_map hf m3, lintegral_map hf m2, lintegral_prod _ m4.aemeasurable]
  exact lint_run mΦ s (hf.comp ma) 2

end RTS.ObsMinor
