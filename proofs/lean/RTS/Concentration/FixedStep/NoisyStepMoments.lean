import RTS.Concentration.FixedStep.NoisyStepBounds
import RTS.Dynamics.PolarGaussian.GaussianNormMoments

/-!
# The chain on `N(0, I_D)` with Gaussian noise: moments of one step (paper: `lem:apx-drift`)
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.StepMoments

open Sampler NoisyStep StepNoise NoiseMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurable_Yn (d : ℝ) : Measurable (Yn d : E → ℝ) := by unfold Yn; fun_prop

theorem measurable_WW1 (d : ℝ) (u n : E) : Measurable (WW1 d u n) := by
  have := measurable_Yn (E := E) d
  unfold WW1; fun_prop

/-- `e^{|A|} + e^{|B|} + e^{|Y|}`. -/
noncomputable def J3 (d : ℝ) (u n ζ : E) : ℝ := exp |⟪u, ζ⟫| + exp |⟪n, ζ⟫| + exp |Yn d ζ|

theorem measurable_J3 (d : ℝ) (u n : E) : Measurable (J3 d u n) := by
  have := measurable_Yn (E := E) d
  unfold J3; fun_prop

theorem lintegral_J3 {d : ℝ} (hd : 0 ≤ d) (hD : d ^ 2 = Module.finrank ℝ E)
    (h16 : 16 ≤ Module.finrank ℝ E) {u n : E} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) :
    ∫⁻ ζ, ENNReal.ofReal (J3 d u n ζ) ∂stdGaussian E ≤ ENNReal.ofReal (6 * exp 4) := by
  have hY := exp_abs_sq h16
  have e : √(Module.finrank ℝ E) = d := by rw [← hD]; exact sqrt_sq hd
  rw [e, ← hD] at hY
  have hy := measurable_Yn (E := E) d
  have s : ∀ ζ : E, ENNReal.ofReal (J3 d u n ζ) = ENNReal.ofReal (exp |⟪u, ζ⟫|) +
      ENNReal.ofReal (exp |⟪n, ζ⟫|) + ENNReal.ofReal (exp |Yn d ζ|) := by
    intro ζ
    rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_add (by positivity)
      (exp_pos _).le, J3]
  simp only [s]
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop)]
  refine (add_le_add (add_le_add (exp_abs_inner hu) (exp_abs_inner hn)) hY).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  congr 1; ring

theorem pow_le_exp (x : ℝ) (p : ℕ) : |x| ^ p ≤ p ! * exp |x| := by
  have := pow_div_factorial_le_exp _ (abs_nonneg x) p
  rwa [div_le_iff₀' (by positivity)] at this

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem WW1_pow (d : ℝ) (u n ζ : E) (p : ℕ) :
    WW1 d u n ζ ^ p ≤ 5 ^ p * (p ! + (2 * p)!) * J3 d u n ζ := by
  have k : ∀ x : ℝ, 0 ≤ x → (|⟪u, ζ⟫| ≤ x → |⟪n, ζ⟫| ≤ x → |Yn d ζ| ≤ x → ⟪u, ζ⟫ ^ 2 ≤ x →
      ⟪n, ζ⟫ ^ 2 ≤ x → WW1 d u n ζ ^ p ≤ 5 ^ p * x ^ p) := by
    intro x hx h1 h2 h3 h4 h5
    rw [← mul_pow]
    exact pow_le_pow_left₀ (WW1_nonneg _ _ _ _) (by unfold WW1; linarith) p
  have P1 := pow_le_exp ⟪u, ζ⟫ p
  have P2 := pow_le_exp ⟪n, ζ⟫ p
  have P3 := pow_le_exp (Yn d ζ) p
  have P4 := pow_le_exp ⟪u, ζ⟫ (2 * p)
  have P5 := pow_le_exp ⟪n, ζ⟫ (2 * p)
  rw [pow_mul, sq_abs] at P4 P5
  have f1 : (0 : ℝ) < p ! := by positivity
  have f2 : (0 : ℝ) < (2 * p)! := by positivity
  have E1 := exp_pos |⟪u, ζ⟫|
  have E2 := exp_pos |⟪n, ζ⟫|
  have E3 := exp_pos |Yn d ζ|
  have fin : ∀ y : ℝ, y ≤ (p ! + (2 * p)!) * J3 d u n ζ → 5 ^ p * y ≤
      5 ^ p * (p ! + (2 * p)!) * J3 d u n ζ := fun y hy => by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy (by positivity)
  have ex : (p ! + (2 * p)! : ℝ) * J3 d u n ζ = p ! * exp |⟪u, ζ⟫| + p ! * exp |⟪n, ζ⟫| +
      p ! * exp |Yn d ζ| + (2 * p)! * exp |⟪u, ζ⟫| + (2 * p)! * exp |⟪n, ζ⟫| +
      (2 * p)! * exp |Yn d ζ| := by unfold J3; ring
  have q1 := mul_pos f1 E1; have q2 := mul_pos f1 E2; have q3 := mul_pos f1 E3
  have q4 := mul_pos f2 E1; have q5 := mul_pos f2 E2; have q6 := mul_pos f2 E3
  obtain ⟨x, hx⟩ : ∃ x, x = max |⟪u, ζ⟫| (max |⟪n, ζ⟫| (max |Yn d ζ| (max (⟪u, ζ⟫ ^ 2)
    (⟪n, ζ⟫ ^ 2)))) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; exact (abs_nonneg _).trans (le_max_left _ _)
  refine (k x x0 (by simp [hx]) (by simp [hx]) (by simp [hx]) (by simp [hx]) (by simp [hx])).trans
    (fin _ ?_)
  rw [ex]
  have c : x = |⟪u, ζ⟫| ∨ x = |⟪n, ζ⟫| ∨ x = |Yn d ζ| ∨ x = ⟪u, ζ⟫ ^ 2 ∨ x = ⟪n, ζ⟫ ^ 2 := by
    rw [hx]
    rcases max_choice |⟪u, ζ⟫| (max |⟪n, ζ⟫| (max |Yn d ζ| (max (⟪u, ζ⟫ ^ 2) (⟪n, ζ⟫ ^ 2)))) with h | h
    · exact .inl h
    rw [h]
    rcases max_choice |⟪n, ζ⟫| (max |Yn d ζ| (max (⟪u, ζ⟫ ^ 2) (⟪n, ζ⟫ ^ 2))) with h | h
    · exact .inr (.inl h)
    rw [h]
    rcases max_choice |Yn d ζ| (max (⟪u, ζ⟫ ^ 2) (⟪n, ζ⟫ ^ 2)) with h | h
    · exact .inr (.inr (.inl h))
    rw [h]
    rcases max_choice (⟪u, ζ⟫ ^ 2) (⟪n, ζ⟫ ^ 2) with h | h
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  rcases c with h | h | h | h | h <;> rw [h] <;> linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If the noise is not moderate, then `e^{-θd} J3 ≥ 1`. -/
theorem not_mod {θ d : ℝ} {u n ζ : E} (h : ¬ StepNoise.Mod θ d u n ζ) : 1 ≤ exp (-(θ * d)) * J3 d u n ζ := by
  have k : ∀ x, θ * d < x → 1 ≤ exp (-(θ * d)) * exp x := fun x hx => by
    rw [← exp_add]; exact one_le_exp (by linarith)
  have E1 := mul_pos (exp_pos (-(θ * d))) (exp_pos |⟪u, ζ⟫|)
  have E2 := mul_pos (exp_pos (-(θ * d))) (exp_pos |⟪n, ζ⟫|)
  have E3 := mul_pos (exp_pos (-(θ * d))) (exp_pos |Yn d ζ|)
  rw [J3, mul_add, mul_add]
  unfold StepNoise.Mod at h
  by_cases h1 : |⟪u, ζ⟫| ≤ θ * d
  · by_cases h2 : |⟪n, ζ⟫| ≤ θ * d
    · have := k _ (not_le.mp fun h3 => h ⟨h1, h2, h3⟩); linarith
    · have := k _ (not_le.mp h2); linarith
  · have := k _ (not_le.mp h1); linarith

/-! ### The step as a Markov kernel -/

theorem measurable_nrm : Measurable fun p : Dir E × E => nrm p.1 p.2 := by
  classical
  have hs : MeasurableSet {p : Dir E × E | p.2 = 0} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have h1 : Measurable fun p : Dir E × E => (p.1 : E) := measurable_subtypeVal.comp measurable_fst
  have h2 : Measurable fun p : Dir E × E => ‖p.2‖⁻¹ • p.2 := by fun_prop
  have h : Measurable fun p : Dir E × E => (nrm p.1 p.2 : E) := by
    have e : (fun p : Dir E × E => (nrm p.1 p.2 : E)) =
        fun p => if p.2 = 0 then (p.1 : E) else ‖p.2‖⁻¹ • p.2 := by
      funext p
      by_cases h : p.2 = 0 <;> simp [nrm, h]
    rw [e]; exact Measurable.ite hs h1 h2
  exact h.subtype_mk (h := fun p => (nrm p.1 p.2).2)

variable {h σ d κ ν : ℝ}

set_option maxHeartbeats 1000000 in
theorem measurable_dirK : Measurable fun p : (E × Dir E) × E => dirK h σ d κ p.1.1 p.1.2 p.2 := by
  have h2 : Measurable fun p : (E × Dir E) × E => p.1.2 := measurable_snd.comp measurable_fst
  have h1 : Measurable fun p : (E × Dir E) × E => p.1.1 := measurable_fst.comp measurable_fst
  have h3 : Measurable fun p : (E × Dir E) × E => (p.1.2 : E) := measurable_subtypeVal.comp h2
  have hm : Measurable fun p : (E × Dir E) × E => mid h p.1.1 p.1.2 := by
    simp only [mid]; exact h1.add (h3.const_smul (h / 2))
  have h5 : Measurable fun p : (E × Dir E) × E =>
      (κ * h) • (-mid h p.1.1 p.1.2 + (σ / d) • p.2) :=
    (hm.neg.add (measurable_snd.const_smul (σ / d))).const_smul (κ * h)
  have e : (fun p : (E × Dir E) × E => dirK h σ d κ p.1.1 p.1.2 p.2) = fun p =>
      KK ((κ * h) • (-mid h p.1.1 p.1.2 + (σ / d) • p.2)) p.1.2 := by
    funext p; rw [dirK]
  have c : ∀ f : E × Dir E → Dir E, Measurable f → Measurable fun p : (E × Dir E) × E =>
      f ((κ * h) • (-mid h p.1.1 p.1.2 + (σ / d) • p.2), p.1.2) :=
    fun f hf => hf.comp (h5.prodMk h2)
  rw [e]
  exact c (fun q => KK q.1 q.2) measurable_KK

set_option maxHeartbeats 1000000 in
theorem measurable_step :
    Measurable fun p : (E × Dir E) × (E × E) => step h σ d κ ν p.1 p.2 := by
  have h1 : Measurable fun p : (E × Dir E) × (E × E) => (p.1, p.2.1) := by fun_prop
  have k := (measurable_dirK (h := h) (σ := σ) (d := d) (κ := κ) (E := E)).comp h1
  have k' : Measurable fun p : (E × Dir E) × (E × E) =>
      (dirK h σ d κ p.1.1 p.1.2 p.2.1 : E) := measurable_subtypeVal.comp k
  have h3 : Measurable fun p : (E × Dir E) × (E × E) => (p.1.2 : E) :=
    measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)
  refine Measurable.prodMk ?_ ?_
  · unfold mid; fun_prop
  · exact measurable_nrm.comp (k.prodMk (by fun_prop))

/-- The law of the noise in one step. -/
noncomputable def NL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (E × E) :=
  (stdGaussian E).prod (stdGaussian E)

instance : IsProbabilityMeasure (NL E) := by unfold NL; infer_instance

/-- `μ` is stationary for the chain. -/
def Stationary (h σ d κ ν : ℝ) (μ : Measure (E × Dir E)) : Prop :=
  (μ.prod (NL E)).map (fun p => step h σ d κ ν p.1 p.2) = μ

theorem Stationary.lintegral {μ : Measure (E × Dir E)} [SFinite μ] (hμ : Stationary h σ d κ ν μ)
    {f : E × Dir E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂μ = ∫⁻ s, ∫⁻ ζ, ∫⁻ ζ', f (step h σ d κ ν s (ζ, ζ')) ∂stdGaussian E ∂stdGaussian E ∂μ := by
  have m : Measurable fun p : (E × Dir E) × (E × E) => f (step h σ d κ ν p.1 p.2) :=
    hf.comp measurable_step
  conv_lhs => rw [← hμ]
  rw [lintegral_map hf measurable_step, lintegral_prod _ m.aemeasurable]
  refine lintegral_congr fun s => ?_
  have m' : Measurable fun ω : E × E => f (step h σ d κ ν s ω) := m.comp measurable_prodMk_left
  exact lintegral_prod _ m'.aemeasurable

theorem measurable_obs : Measurable (obs : E × Dir E → ℝ × ℝ) := by
  have : Measurable fun s : E × Dir E => (s.2 : E) := measurable_subtypeVal.comp measurable_snd
  unfold obs; fun_prop

end RTS.StepMoments
