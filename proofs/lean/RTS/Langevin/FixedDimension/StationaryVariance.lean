import RTS.Langevin.FixedDimension.TemperedDefect
import RTS.Langevin.FixedDimension.PairMinorization
import RTS.Langevin.FixedDimension.StationaryLawExists
import RTS.Concentration.FixedStep.ConcentrationSequences
/-!
# The stationary variance at fixed dimension (`res:finiteD`(i))

The chain without refreshment, with exact kicks and score noise, on `N(0, I_D)`, at friction `σ² h = 2γ_n`. For every `D ≥ 2`
there are `h₀ > 0` and `C` such that for `0 < h ≤ h₀` a stationary law exists and every stationary law has
`|E|x|²/D - (1 + η)| ≤ C h²` with `η = D/(D-1) · γ_n h/6` (`finiteD`). The pair `(|x|²/D, x·u/√D)` has exactly one stationary law
(`pair_unique`).
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDMain
open Sampler NoisyStep StepMoments Existence FinDBase FinDDrift FinDPair BiasHarris AvgKick TextNoiseSym

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

theorem map_comp {u n : Dir E} (hun : ⟪(u : E), (n : E)⟫ = 0) (h τ b : ℝ) (Λ : Measure (E × Dir E)) [SFinite Λ] :
    QK u n h τ b ∘ₘ (Λ.map obs) = (PK E h τ b ∘ₘ Λ).map obs := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have ho : Measurable fun s : E × Dir E => f (obs s) := hf.comp measurable_obs
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable, lintegral_map hf.lintegral_kernel measurable_obs,
    lintegral_map hf measurable_obs, Measure.lintegral_bind (Kernel.aemeasurable _) ho.aemeasurable]
  refine lintegral_congr fun s => ?_
  rw [← PK_obs hun h τ b s, lintegral_map hf measurable_obs]

/-- **The pair**: one stationary law, and its second radial moment. -/
theorem core (hE : 2 ≤ Module.finrank ℝ E) {g : ℝ} (g0 : 0 < g) : ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₀ →
    ∃ m : Measure (ℝ × ℝ), ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → PK E h √(g * h) ((nn + 1) / nn * h) ∘ₘ μ = μ →
      μ.map obs = m ∧ Integrable (fun s => ‖s.1‖ ^ 2) μ ∧ |∫ s, ‖s.1‖ ^ 2 ∂μ - (1 + nn * (g * h) / 12)| ≤ C * h ^ 2 := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u⟩ : Nonempty (Dir E) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨n', hn, hun, -⟩ := exists_normal hE (0 : E) u
  obtain ⟨n, rfl⟩ : ∃ n : Dir E, (n : E) = n' := ⟨⟨n', by simpa using hn⟩, rfl⟩
  have c1 := FinDTemper.cod_pos hE
  have κ0 : 0 < (nn + 1) / nn := by positivity
  obtain ⟨T, lam, h₁, q, K, S, T0, l0, h10, h11, q0, q1, K0, S0, HD⟩ := pair_drift hE hun g0 κ0
  obtain ⟨J, ε, h₂, J0, ε0, h20, HM⟩ := FinDMinor.minor hE hun g0 κ0.le l0 (4 * (K / (1 - q)) / (1 - q) + 1)
  obtain ⟨C₁, C10, HF⟩ := FinDErg.family (X := ℝ × ℝ) q0 q1 K0 ε0 T0 J0 S0 le_rfl
  obtain ⟨C₂, h₃, C20, h30, -, HT⟩ := FinDTemper.tempered hE g0 l0.le
  refine ⟨min h₁ (min h₂ h₃), 2 / lam ^ 2 * (C₁ * C₂) + C₂, by positivity, by positivity, fun h h0 hh => ?_⟩
  have a1 : h ≤ h₁ := hh.trans (min_le_left _ _)
  have a2 : h ≤ h₂ := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have a3 : h ≤ h₃ := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨D1, D2⟩ := HD h h0 a1
  obtain ⟨j, hj, ν, hν, Hm⟩ := HM h h0 a2
  obtain ⟨m, pm, -, Im, -, um, cm⟩ := HF (QK u n h √(g * h) ((nn + 1) / nn * h)) (VQ u n lam) h j
    ⟨h0, a1.trans h11, D1, D2, hj, ν, hν, Hm⟩
  obtain ⟨Λ, pΛ, ⟨IΛ, -⟩, bΛ, dΛ⟩ := HT h h0 a3
  have mV : Measurable (VQ u n lam) := measurable_VQ lam
  have Vo : (fun s : E × Dir E => VQ u n lam (obs s)) = fun s => exp (lam * ‖s.1‖) := by funext s; exact VQ_obs hun lam s
  -- the comparison function
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → ℝ, f = fun z => lam ^ 2 / 2 * ‖(sec u n z).1‖ ^ 2 := ⟨_, rfl⟩
  have mf : Measurable f := by rw [hf]; exact ((measurable_sec u n).fst.norm.pow_const 2).const_mul _
  have fV : ∀ z, |f z| ≤ VQ u n lam z := fun z => by
    rw [hf]; simp only
    rw [abs_of_nonneg (by positivity)]
    show _ ≤ exp (lam * ‖(sec u n z).1‖)
    have h0' : 0 ≤ lam * ‖(sec u n z).1‖ := by positivity
    have := quadratic_le_exp_of_nonneg h0'
    have e : (lam * ‖(sec u n z).1‖) ^ 2 / 2 = lam ^ 2 / 2 * ‖(sec u n z).1‖ ^ 2 := by ring
    linarith
  have fo : ∀ μ : Measure (E × Dir E), ∫ z, f z ∂(μ.map obs) = lam ^ 2 / 2 * ∫ s, ‖s.1‖ ^ 2 ∂μ := fun μ => by
    rw [integral_map measurable_obs.aemeasurable mf.aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    rw [hf]; simp only
    rw [norm_sec_obs hun s]
  have pL : IsProbabilityMeasure (Λ.map obs) :=
      (Measure.isProbabilityMeasure_map_iff measurable_obs.aemeasurable).mpr inferInstance
  have key := cm (Λ.map obs) (C₂ * h ^ 3) pL (by
    rw [integrable_map_measure mV.aestronglyMeasurable measurable_obs.aemeasurable]
    show Integrable (fun s => VQ u n lam (obs s)) Λ
    rw [Vo]; exact IΛ) (fun F mF hF => by
    rw [map_comp hun, integral_map measurable_obs.aemeasurable mF.aestronglyMeasurable,
        integral_map measurable_obs.aemeasurable mF.aestronglyMeasurable]
    have mFo : Measurable fun s : E × Dir E => F (obs s) := mF.comp measurable_obs
    exact dΛ (fun s => F (obs s)) mFo fun s => (hF _).trans (le_of_eq (VQ_obs hun lam s))) f mf fV
  refine ⟨m, fun μ pμ hμ => ?_⟩
  have pM : IsProbabilityMeasure (μ.map obs) :=
      (Measure.isProbabilityMeasure_map_iff measurable_obs.aemeasurable).mpr inferInstance
  have em : μ.map obs = m := um _ pM (obs_stationary hun h _ _ hμ)
  have If : Integrable f (μ.map obs) := by
    rw [em]; exact Im.mono' mf.aestronglyMeasurable (.of_forall fun z => fV z)
  have I2 : Integrable (fun s : E × Dir E => ‖s.1‖ ^ 2) μ := by
    rw [integrable_map_measure mf.aestronglyMeasurable measurable_obs.aemeasurable] at If
    have := If.const_mul (2 / lam ^ 2)
    refine this.congr (.of_forall fun s => ?_)
    simp only [Function.comp, hf]
    rw [norm_sec_obs hun s]; field_simp
  refine ⟨em, I2, ?_⟩
  rw [← em, fo, fo, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < lam ^ 2 / 2)] at key
  obtain ⟨A, hA⟩ : ∃ A, A = |∫ s, ‖s.1‖ ^ 2 ∂μ - ∫ s, ‖s.1‖ ^ 2 ∂Λ| := ⟨_, rfl⟩
  rw [← hA] at key
  have k2 : A ≤ 2 / lam ^ 2 * (C₁ * C₂) * h ^ 2 := by
    have e1 : A = 2 / lam ^ 2 * (lam ^ 2 / 2 * A) := by field_simp
    have e2 : 2 / lam ^ 2 * (C₁ * C₂) * h ^ 2 = 2 / lam ^ 2 * (C₁ / h * (C₂ * h ^ 3)) := by field_simp
    rw [e1, e2]; gcongr
  calc _ ≤ A + |∫ s, ‖s.1‖ ^ 2 ∂Λ - (1 + nn * (g * h) / 12)| := by rw [hA]; exact abs_sub_le _ _ _
    _ ≤ 2 / lam ^ 2 * (C₁ * C₂) * h ^ 2 + C₂ * h ^ 2 := add_le_add k2 bΛ
    _ = _ := by ring

/-- The parameters of the paper. -/
theorem params (hE : 2 ≤ Module.finrank ℝ E) {γn h σ : ℝ} (γ0 : 0 < γn) (h0 : 0 < h) (σ0 : 0 < σ) (hσ : σ ^ 2 * h = 2 * γn)
    (μ : Measure (E × Dir E))
    [SFinite μ] : (Stationary h σ √(Module.finrank ℝ E) ((Module.finrank ℝ E : ℝ) / (Module.finrank ℝ E - 1)) 0 μ ↔
      PK E h √(2 * γn * ((nn + 1) / nn) ^ 2 / (nn + 1) * h) ((nn + 1) / nn * h) ∘ₘ μ = μ) ∧
    1 + nn * (2 * γn * ((nn + 1) / nn) ^ 2 / (nn + 1) * h) / 12 =
      1 + (Module.finrank ℝ E : ℝ) / (Module.finrank ℝ E - 1) * (γn * h / 6) := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have c1 := FinDTemper.cod_pos hE
  have c0 : 0 < nn := by linarith
  rw [stationary_iff, AvgKickMean.dim_eq, add_sub_cancel_right]
  have s0 : 0 < √(nn + 1) := sqrt_pos.mpr (by positivity)
  have e : (nn + 1) / nn * h * (σ / √(nn + 1)) = √(2 * γn * ((nn + 1) / nn) ^ 2 / (nn + 1) * h) := by
    rw [eq_comm, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq, mul_pow, div_pow σ, sq_sqrt (by positivity), ← hσ]
    ring
  rw [e]
  refine ⟨Iff.rfl, ?_⟩
  field_simp; ring

/-- **`res:finiteD`(i).** The chain without refreshment at friction `σ² h = 2γ_n` in a fixed dimension `D ≥ 2`. -/
theorem finiteD (hE : 2 ≤ Module.finrank ℝ E) {γn : ℝ} (γ0 : 0 < γn) : ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧ ∀ h σ : ℝ, 0 < h → h ≤ h₀ →
    0 < σ →
    σ ^ 2 * h = 2 * γn →
    (∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧
      Stationary h σ √(Module.finrank ℝ E) ((Module.finrank ℝ E : ℝ) / (Module.finrank ℝ E - 1)) 0 μ ∧ Inv μ) ∧
    ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
      Stationary h σ √(Module.finrank ℝ E) ((Module.finrank ℝ E : ℝ) / (Module.finrank ℝ E - 1)) 0 μ →
      Integrable (fun s => ‖s.1‖ ^ 2) μ ∧
      |∫ s, ‖s.1‖ ^ 2 ∂μ - (1 + (Module.finrank ℝ E : ℝ) / (Module.finrank ℝ E - 1) * (γn * h / 6))| ≤ C * h ^ 2 ∧
      (Inv μ → ∀ e : E, ‖e‖ = 1 → |Var[fun s : E × Dir E => √(Module.finrank ℝ E : ℝ) * ⟪s.1, e⟫; μ] -
        (1 + (Module.finrank ℝ E : ℝ) / (Module.finrank ℝ E - 1) * (γn * h / 6))| ≤ C * h ^ 2) := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have c1 := FinDTemper.cod_pos hE
  have κ0 : 0 < (nn + 1) / nn := by positivity
  have g0 : 0 < 2 * γn * ((nn + 1) / nn) ^ 2 / (nn + 1) := by positivity
  obtain ⟨h₁, C, h10, C0, H⟩ := core hE g0
  obtain ⟨h₂, h20, H2⟩ := FinDExist.exist hE g0 κ0
  refine ⟨min h₁ h₂, C, by positivity, C0, fun h σ h0 hh σ0 hσ => ⟨?_, fun μ pμ hμ => ?_⟩⟩
  · obtain ⟨μ, pμ, sμ, iμ⟩ := H2 h h0 (hh.trans (min_le_right _ _))
    exact ⟨μ, pμ, (params hE γ0 h0 σ0 hσ μ).1.mpr sμ, iμ⟩
  · obtain ⟨m, Hm⟩ := H h h0 (hh.trans (min_le_left _ _))
    obtain ⟨p1, p2⟩ := params hE γ0 h0 σ0 hσ μ
    obtain ⟨-, I2, b⟩ := Hm μ pμ (p1.mp hμ)
    rw [p2] at b
    exact ⟨I2, b, fun iμ e he => by rw [NfxConc.var_coord iμ I2 he]; exact b⟩

end RTS.FinDMain
