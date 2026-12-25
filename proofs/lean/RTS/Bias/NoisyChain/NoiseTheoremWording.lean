import RTS.Bias.NoisyChain.TemperingEveryRecord
import RTS.Bias.BiasRemarks.TemperingFirstOrder

/-!
# Links between the wording of the paper and the statements of the noise theorems (paper: `thm:gauss`, `res:tempering`(i))

* `erg_of_decay`: a chain with a drift condition whose means decay geometrically to those of a stationary law has the property `Erg`. In particular the
  stationary law is unique and has a bounded moment.
* `uerg_of_decay`: the paper calls the chains of a target uniformly ergodic if the means decay geometrically with constants that do not depend on the
  number of steps, on the noise level and on a factor of the scores between `1/2` and `2`. For the class `Tame` the drift condition always holds, so this
  gives `UErgN`.
* `tempered_mean`: the mean of `f` under the law proportional to `e^{-L/(1+η)}` has the derivative `Cov(f, L)` at `η = 0`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

set_option linter.unusedSectionVars false

namespace RTS.BiasNoise

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity ShadowGauss BiasHarris BiasAbstract BiasKernel BiasLimit BiasTame BiasOne BiasRun BiasPath
  BiasSource BiasMain BiasPot BiasErgodic BiasExp BiasGauss BiasDrift BiasRadial GaussianStart

section decay

variable {X : Type*} [MeasurableSpace X]

/-- The means of the functions bounded by `V` decay geometrically to the means under a stationary law. -/
structure Dec (T : Kernel X X) (V : X → ℝ) (C ρ : ℝ) (μ : Measure X) : Prop where
  prob : IsProbabilityMeasure μ
  stat : T ∘ₘ μ = μ
  C0 : 0 < C
  r0 : 0 < ρ
  r1 : ρ < 1
  dec : ∀ f : X → ℝ, Measurable f → (∀ z, |f z| ≤ V z) → ∀ n z, |∫ y, f y ∂(T ^ n) z - ∫ y, f y ∂μ| ≤ C * ρ ^ n * V z

theorem erg_of_decay {T : Kernel X X} [IsMarkovKernel T] {V : X → ℝ} {q K C ρ : ℝ} {μ : Measure X} (D : Drift T V q K) (h : Dec T V C ρ μ) :
    Erg T V C ρ (K / (1 - q)) μ := by
  haveI := h.prob
  have l1 : 0 < 1 - q := by linarith [D.lam1]
  have V0 : ∀ z, 0 ≤ V z := fun z => zero_le_one.trans (D.one z)
  have mV := D.moment h.stat
  have iV : Integrable V μ := ⟨D.meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall V0)).mpr (mV.trans_lt ENNReal.ofReal_lt_top)⟩
  have bV : ∫ y, V y ∂μ ≤ K / (1 - q) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall V0) D.meas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg D.K0.le l1.le) mV
  refine ⟨h.prob, h.stat, fun μ' pμ' st => ?_, iV, bV, h.C0, h.r0, h.r1, h.dec⟩
  haveI := pμ'
  refine Measure.ext fun A mA => ?_
  have hz : ∀ z, Tendsto (fun n : ℕ => (T ^ n) z A) atTop (𝓝 (μ A)) := fun z => by
    have mf : Measurable (A.indicator fun _ : X => (1 : ℝ)) := measurable_const.indicator mA
    have hf : ∀ y, |A.indicator (fun _ : X => (1 : ℝ)) y| ≤ V y := fun y => by
      refine le_trans ?_ (D.one y)
      by_cases hy : y ∈ A <;> simp [hy]
    have k : Tendsto (fun n : ℕ => C * ρ ^ n * V z) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h.r0.le h.r1).const_mul C).mul_const (V z)
      simpa using this
    have l : Tendsto (fun n : ℕ => ((T ^ n) z).real A) atTop (𝓝 (μ.real A)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) k)
      have := h.dec _ mf hf n z
      rwa [integral_indicator_const _ mA, integral_indicator_const _ mA, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at this
    have := (ENNReal.continuous_ofReal.tendsto _).comp l
    simpa [Function.comp_def, ofReal_measureReal] using this
  have e : ∀ n : ℕ, μ' A = ∫⁻ z, (T ^ n) z A ∂μ' := fun n => by
    conv_lhs => rw [← stat_pow st n]
    exact Measure.bind_apply mA (Kernel.aemeasurable _)
  have c : Tendsto (fun n : ℕ => ∫⁻ z, (T ^ n) z A ∂μ') atTop (𝓝 (∫⁻ _, μ A ∂μ')) :=
    tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => Kernel.measurable_coe _ mA) (fun n => .of_forall fun z => prob_le_one)
      (by simp) (.of_forall hz)
  simp only [← e, lintegral_const, measure_univ, mul_one] at c
  exact tendsto_nhds_unique tendsto_const_nhds c

end decay

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {L : E → ℝ} {g : E → ℝ} {m b M Γ γ sb Ls S lam : ℝ}

variable [Nontrivial E]

/-- **"Uniformly ergodic" as in the paper gives `UErgN`.** The drift condition holds for every target of the class. -/
theorem uerg_of_decay (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (sb0 : 0 ≤ sb) {G : (E → ℝ) → Prop}
    (hG : ∀ sg, G sg → Lev sg sb Ls) (hP : ∃ C ρ : ℝ, Dec (Pk L S) (wt lam) C ρ (pos L))
    (hN : ∃ C ρ : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ sg : E → ℝ, G sg → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 →
      ∃ μ, Dec (ker ((unif E).prod (noise E K)) (nF (scr L) sg a (DKD 1) S K)) (wt lam) C ρ μ) : UErgN L S lam G := by
  haveI := markov_Pk h S
  obtain ⟨C, ρ, dP⟩ := hP
  obtain ⟨C', ρ', K₀, dN⟩ := hN
  obtain ⟨q, K₁, -, -, -, D⟩ := drift_flow h hD S0 l0
  obtain ⟨q', K₁', -, -, -, K₀', D'⟩ := drift h pos_DKD DKD_sums.1 DKD_sums.2 hD S0 sb0 l0
  refine ⟨⟨q, K₁, C, ρ, _, D, erg_of_decay D dP⟩, q', K₁', C', ρ', K₁' / (1 - q'), max K₀ K₀', fun K hK sg hg a a1 a2 => ?_⟩
  have l := hG sg hg
  have d := D' K ((le_max_right _ _).trans hK) sg l.meas l.bd a a1 a2
  obtain ⟨μ, e⟩ := dN K ((le_max_left _ _).trans hK) sg hg a a1 a2
  haveI : IsMarkovKernel (ker ((unif E).prod (noise E K)) (nF (scr L) sg a (DKD 1) S K)) := markov_ker (meas_nF h.contScr.continuous.measurable l.meas a (DKD 1) S K)
  exact ⟨d, μ, erg_of_decay d e⟩

/-- An integral under the target as an integral with the density `e^{-L}`. -/
theorem pos_integral (mL : Measurable L) (f : E → ℝ) : ∫ x, f x ∂pos L = ∫ x, f x * exp (-L x) := by
  rw [pos, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]; ring

/-- **The mean under the tempered law to first order.** -/
theorem tempered_mean (h : Tame L m b M Γ γ) {f : E → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) :
    HasDerivAt (fun η : ℝ => (∫ x, f x * exp (-L x / (1 + η))) / ∫ x, exp (-L x / (1 + η))) (covL L f) 0 := by
  have mL : Measurable L := h.smooth.continuous.measurable
  have m0 := h.m0
  obtain ⟨A, hA⟩ := h.lower
  -- `|L|/2 - L` is at most a constant minus `m|x|²/8`
  have key : ∀ x, 1 / 2 * |L x| + -L x ≤ 3 / 2 * |A| - m / 8 * ‖x‖ ^ 2 := fun x => by
    have a1 := hA x
    have a2 := le_abs_self A
    have a3 := abs_nonneg A
    have a4 : 0 ≤ m / 4 * ‖x‖ ^ 2 := by positivity
    rcases abs_cases (L x) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have base : ∀ C : ℝ, Integrable fun x : E => exp (3 / 2 * |A|) * exp (C * ‖x‖ - m / 8 * ‖x‖ ^ 2) := fun C =>
    (expint_aux (E := E) (c := m / 8) (by positivity) C).const_mul _
  have dom : ∀ x, exp (1 / 2 * |log (exp (-L x))|) * exp (-L x) ≤ exp (3 / 2 * |A|) * exp (-(m / 8 * ‖x‖ ^ 2)) := fun x => by
    rw [log_exp, abs_neg, ← exp_add, ← exp_add]
    exact exp_le_exp.mpr (by linarith [key x])
  have i1 : Integrable fun x : E => exp (1 / 2 * |log (exp (-L x))|) * exp (-L x) := by
    refine (base 0).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (dom x).trans (le_of_eq ?_)
    rw [zero_mul, zero_sub]
  have i2 : Integrable fun x : E => f x * exp (1 / 2 * |log (exp (-L x))|) * exp (-L x) := by
    refine (base lam).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [mul_assoc, norm_mul, Real.norm_of_nonneg (show 0 ≤ exp (1 / 2 * |log (exp (-L x))|) * exp (-L x) by positivity), norm_eq_abs]
    refine (mul_le_mul (hf x) (dom x) (by positivity) (wt_pos lam x).le).trans (le_of_eq ?_)
    rw [wt, mul_left_comm, ← exp_add, sub_eq_add_neg]
  have one : ∫ x, exp (-L x) = 1 := by
    haveI := h.prob
    have := pos_integral mL fun _ => (1 : ℝ)
    simpa using this.symm
  have r := TextNoiseTemper.temper_deriv (m := (volume : Measure E)) (p := fun x => exp (-L x)) (fun x => exp_pos _) (by fun_prop) one mf
    (r := 1 / 2) (by norm_num) (by norm_num) i1 i2
  have e : ∀ (η : ℝ) (x : E), exp (-L x) ^ (1 / (1 + η)) = exp (-L x / (1 + η)) := fun η x => by
    rw [← exp_mul]; congr 1; ring
  simp only [e, log_exp, neg_neg] at r
  refine r.congr_deriv ?_
  rw [covL, pos_integral mL, pos_integral mL, pos_integral mL]

end RTS.BiasNoise
