import RTS.Models.PoissonModels.ModelDefs

/-!
# The bias of a stationary law for any Poisson equation (paper: `thm:models`)

`StepBias.bias` gives the mean of a function under the stationary law of a step with an expansion `1 + h L + h² M + h³ T`. It
solves the Poisson equation from bounds of the derivatives of the score. Here the solutions are a hypothesis (`sol`), so that the
result can be used for scores of any growth. The proof is the same.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunBias

open StepExpansion StepBias

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : E × E → ℝ} {Γ : Set E}

/-- **The bias to second order.** `L`, `M`, `T` are the coefficients of the step `Q h`, and `ρ` is a law under which the second
coefficient has mean zero and for which the equation `L φ = g - ∫ g dρ` has a solution for every test function `g`. Every
stationary law `μ` of `Q h` with a bounded exponential moment satisfies `∫ g dμ = ∫ g dρ - h² ∫ T φ dρ + O(h³)`. -/
theorem bias [FiniteDimensional ℝ E] {ρ : Measure (E × E)} [IsProbabilityMeasure ρ] (mV : Measurable V)
    (int : ∀ f : E × E → ℝ, SC V f → Integrable f ρ) {h₀ : ℝ} (hh : h₀ ≤ 1) {Q : ℝ → Kernel (E × E) (E × E)}
    [∀ h, IsMarkovKernel (Q h)] {L M T : (E × E → ℝ) → E × E → ℝ}
    (sol : ∀ g, Test V Γ g → ∃ φ, Test V Γ φ ∧ ∀ z, L φ z = g z - ∫ y, g y ∂ρ) (hQ : Expands V Γ h₀ Q L M T)
    (hM : ∀ φ, Test V Γ φ → ∫ z, M φ z ∂ρ = 0) {θ : ℝ} (h0 : 0 < θ) {B : ℝ} (hB : 0 ≤ B)
    {g φ : E × E → ℝ} (hg : Test V Γ g) (hφ : Test V Γ φ) (hφg : ∀ z, L φ z = g z - ∫ y, g y ∂ρ) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (Q h) μ →
      ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ ≤ ENNReal.ofReal B →
      |∫ z, g z ∂μ - (∫ z, g z ∂ρ - h ^ 2 * ∫ z, T φ z ∂ρ)| ≤ C * h ^ 3 := by
  have addT : ∀ {f g : E × E → ℝ}, Test V Γ f → Test V Γ g → Test V Γ fun z => f z + g z :=
    fun hf hg => ⟨hf.1.add hg.1, fun c hc z => by simp only [hf.2 c hc z, hg.2 c hc z]⟩
  have smulT : ∀ {f : E × E → ℝ} (c : ℝ), Test V Γ f → Test V Γ fun z => c • f z :=
    fun c hf => ⟨hf.1.smul c, fun a ha z => by simp only [hf.2 a ha z]⟩
  -- the correctors
  obtain ⟨φ₁, t1, e1⟩ := sol _ (smulT (-1) (hQ.test₂ φ hφ))
  have e1' : ∀ z, L φ₁ z = -M φ z := fun z => by
    rw [e1]; simp only [smul_eq_mul, integral_const_mul, hM φ hφ]; ring
  obtain ⟨φ₂, t2, e2⟩ := sol _ (addT (smulT (-1) (hQ.test₃ φ hφ)) (smulT (-1) (hQ.test₂ φ₁ t1)))
  obtain ⟨t, ht⟩ : ∃ t, t = ∫ z, T φ z ∂ρ := ⟨_, rfl⟩
  have e2' : ∀ z, L φ₂ z = -T φ z - M φ₁ z + t := fun z => by
    have k := integral_add ((int _ (hQ.test₃ φ hφ).1).const_mul (-1))
      ((int _ (hQ.test₂ φ₁ t1).1).const_mul (-1))
    rw [e2]
    simp only [smul_eq_mul]
    rw [k, integral_const_mul, integral_const_mul, hM φ₁ t1, ← ht]; ring
  -- the remainder
  have scale : ∀ {f : ℝ → E × E → ℝ} (j : ℕ), Rem4 V h₀ f → Rem4 V h₀ fun h z => h ^ j * f h z :=
    fun {f} j hf => hf.mono fun h h0 h1 z => by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0.le (h1.trans hh))
  have rem := ((((hQ.rem φ hφ).add (scale 1 (hQ.rem φ₁ t1))).add (scale 2 (hQ.rem φ₂ t2))).add
    (Rem4.of_slow ((hQ.test₃ φ₁ t1).1.slow'.add (hQ.test₂ φ₂ t2).1.slow') 4 le_rfl hh)).add
    (Rem4.of_slow (hQ.test₃ φ₂ t2).1.slow' 5 (by norm_num) hh)
  obtain ⟨A, A0, hA⟩ := rem θ h0
  refine ⟨A * B, by positivity, fun h hh0 hh1 μ hμ hs hm => ?_⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : E × E → ℝ, Φ = fun z => φ z + (h • φ₁ z + h ^ 2 • φ₂ z) := ⟨_, rfl⟩
  have tΦ : Test V Γ Φ := by rw [hΦ]; exact addT hφ (addT (smulT _ t1) (smulT _ t2))
  have iμ : ∀ {f : E × E → ℝ}, Test V Γ f → Integrable f μ := fun hf =>
    slow_int hf.1.1.continuous.measurable mV hf.1.slow' h0 ENNReal.ofReal_ne_top hm
  have iQ : ∀ {f : E × E → ℝ}, Test V Γ f → ∀ z, Integrable f (Q h z) := fun hf z =>
    slow_integrable hQ.tame hf.1.1.continuous.measurable mV hf.1.slow' hh0 hh1 z
  obtain ⟨i1, i2⟩ := stat_integral hs tΦ.1.1.continuous.measurable tΦ.2 (iμ tΦ)
  have eact : ∀ z, act (Q h) Φ z = act (Q h) φ z + (h * act (Q h) φ₁ z + h ^ 2 * act (Q h) φ₂ z) := by
    intro z
    simp only [act, hΦ, smul_eq_mul]
    have j1 := (iQ t1 z).const_mul h
    have j2 := (iQ t2 z).const_mul (h ^ 2)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2]
    exact integral_add (iQ hφ z) (j1.add j2)
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ z, g z ∂ρ := ⟨_, rfl⟩
  let R : E × E → ℝ := fun z => act (Q h) Φ z - Φ z - h * (g z - a) - h ^ 3 * t
  have hR : ∀ z, |R z| ≤ A * h ^ 4 * exp (θ * V z) := fun z => by
    refine le_trans (le_of_eq (congrArg _ ?_)) (hA h hh0 hh1 z)
    simp only [R, eact, hφg, e1', e2', ← ha]
    simp only [hΦ, smul_eq_mul]
    ring
  have ig := iμ hg
  have iR : Integrable R μ := ((i1.sub (iμ tΦ)).sub ((ig.sub (integrable_const a)).const_mul h)).sub
    (integrable_const _)
  have IR : ∫ z, R z ∂μ = -(h * (∫ z, g z ∂μ - a) + h ^ 3 * t) := by
    have j1 := i1.sub (iμ tΦ)
    have j2 := (ig.sub (integrable_const a)).const_mul h
    have k1 := integral_sub (j1.sub j2) (integrable_const (h ^ 3 * t))
    have k2 := integral_sub j1 j2
    have k3 := integral_sub i1 (iμ tΦ)
    have k4 := integral_sub ig (integrable_const a)
    simp only [Pi.sub_apply, integral_const_mul, integral_const, probReal_univ, one_smul] at k1 k2 k3 k4
    simp only [R]
    rw [k1, k2, k3, k4, i2]; ring
  have ie : Integrable (fun z => exp (θ * V z)) μ :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun o => (exp_pos _).le)).mpr
      (hm.trans_lt ENNReal.ofReal_lt_top)⟩
  have IE : ∫ z, exp (θ * V z) ∂μ ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun o => (exp_pos _).le) ie.1]
    exact ENNReal.toReal_le_of_le_ofReal hB hm
  have b : |∫ z, R z ∂μ| ≤ A * h ^ 4 * B := by
    refine (norm_integral_le_of_norm_le (μ := μ) (f := R) (ie.const_mul (A * h ^ 4))
      (.of_forall hR)).trans ?_
    rw [integral_const_mul]; gcongr
  rw [IR, abs_neg] at b
  rw [← ha, ← ht]
  have e : h * (∫ z, g z ∂μ - a) + h ^ 3 * t = h * (∫ z, g z ∂μ - (a - h ^ 2 * t)) := by ring
  rw [e, abs_mul, abs_of_pos hh0] at b
  refine le_of_mul_le_mul_left (b.trans (le_of_eq ?_)) hh0
  ring

end RTS.MdlRunBias
