import RTS.Accuracy.ErrorOfAverages.CorrectedPoisson

/-!
# The first two orders of the bias (paper: `thm:epochs`)

`StepBias.bias` assumes that the second-order coefficient `M` of the chain has mean zero under the reference law, and then the
bias is of order `h²`. Without this assumption the bias starts with `-h E (M φ)`, and `second` gives this term and the next one.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped ENNReal

namespace RTS.EpoFirst

open StepExpansion StepBias ChainPoisson ChainGenerator TavgExpand

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : E → E} {S : ℕ → ℝ} {V : E × E → ℝ} {γ κ K θ₀ Cv : ℝ} {n₀ : ℕ} {Γ : Set E}

/-- The equation for the first corrector has a solution. -/
theorem corr (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) {ρ : Measure (E × E)} (hρ : Ref V Γ s γ ρ) {g : E × E → ℝ} (hg : Test V Γ g) :
    ∃ w, Test V Γ w ∧ ∀ z, gen s γ w z = -(g z - ∫ y, g y ∂ρ) := by
  have tn : Test V Γ fun z => (-1 : ℝ) • g z := ⟨hg.1.smul (-1), fun a ha z => by simp only [hg.2 a ha z]⟩
  obtain ⟨w, tw, ew⟩ := solve H hρ tn
  refine ⟨w, tw, fun z => ?_⟩
  rw [ew]; simp only [smul_eq_mul, integral_const_mul]; ring

/-- **The first two orders of the bias.** Here `φ` solves `gen φ = g - E g` and `w` solves `gen w = -(M φ - E (M φ))`. -/
theorem second (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) {ρ : Measure (E × E)} (hρ : Ref V Γ s γ ρ)
    {h₀ : ℝ} (hh : h₀ ≤ 1) {Q : ℝ → Kernel (E × E) (E × E)} [∀ h, IsMarkovKernel (Q h)]
    {M T : (E × E → ℝ) → E × E → ℝ} (hQ : Expands V Γ h₀ Q (gen s γ) M T) {θ : ℝ} (h0 : 0 < θ) {B : ℝ} (hB : 0 ≤ B)
    {g φ w : E × E → ℝ} (hg : Test V Γ g) (hφ : Test V Γ φ) (hφg : ∀ z, gen s γ φ z = g z - ∫ y, g y ∂ρ) (tw : Test V Γ w)
    (ew : ∀ z, gen s γ w z = -(M φ z - ∫ y, M φ y ∂ρ)) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (Q h) μ →
      ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ ≤ ENNReal.ofReal B →
      |∫ z, g z ∂μ - (∫ z, g z ∂ρ + h * -∫ z, M φ z ∂ρ + h ^ 2 * -∫ z, (T φ z + M w z) ∂ρ)| ≤ C * h ^ 3 := by
  have mV := H.lyap.cont.measurable
  have := hρ.prob
  have tT : Test V Γ fun z => T φ z + M w z :=
    ⟨(hQ.test₃ φ hφ).1.add (hQ.test₂ w tw).1, fun a ha z => by simp only [(hQ.test₃ φ hφ).2 a ha z, (hQ.test₂ w tw).2 a ha z]⟩
  obtain ⟨u, tu, eu⟩ := corr H hρ tT
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ z, g z ∂ρ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ z, M φ z ∂ρ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ∫ z, (T φ z + M w z) ∂ρ := ⟨_, rfl⟩
  -- the corrected function
  have main : BO V h₀ 4 fun h z => act (Q h) (Phi φ w u h) z - Phi φ w u h z -
      (h * g z + (h ^ 2 * c + h ^ 3 * d - h * a)) :=
    (drift_expand hQ hh mV hφ tw tu).congr fun h _ _ z => by
      rw [hφg, ew, eu, ← ha, ← hc, ← hd]; ring
  obtain ⟨A, A0, hA⟩ := main θ h0
  refine ⟨A * B, by positivity, fun h hh0 hh1 μ hμ sμ bμ => ?_⟩
  obtain ⟨iW, lW⟩ := mean_bd (by fun_prop) (fun z => (exp_pos (θ * V z)).le) hB bμ
  have tP := Phi_test hφ tw tu h
  have iP : Integrable (Phi φ w u h) μ :=
    slow_int tP.1.1.continuous.measurable mV tP.1.slow' h0 ENNReal.ofReal_ne_top bμ
  have ig : Integrable g μ := slow_int hg.1.1.continuous.measurable mV hg.1.slow' h0 ENNReal.ofReal_ne_top bμ
  obtain ⟨i1, i2⟩ := stat_integral sμ tP.1.1.continuous.measurable tP.2 iP
  have m1 := mean_le (f := fun z => act (Q h) (Phi φ w u h) z - Phi φ w u h z -
    (h * g z + (h ^ 2 * c + h ^ 3 * d - h * a))) (by positivity : 0 ≤ A * h ^ 4) iW lW (hA h hh0 hh1)
  have j1 : Integrable (fun z => act (Q h) (Phi φ w u h) z - Phi φ w u h z) μ := i1.sub iP
  have j2 : Integrable (fun z => h * g z + (h ^ 2 * c + h ^ 3 * d - h * a)) μ := (ig.const_mul h).add (integrable_const _)
  rw [integral_sub j1 j2, integral_sub i1 iP, i2, sub_self, zero_sub, integral_add (ig.const_mul h) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, abs_neg] at m1
  rw [← ha, ← hc, ← hd]
  have e : h * ∫ z, g z ∂μ + (h ^ 2 * c + h ^ 3 * d - h * a) = h * (∫ z, g z ∂μ - (a + h * -c + h ^ 2 * -d)) := by ring
  rw [e, abs_mul, abs_of_pos hh0] at m1
  exact le_of_mul_le_mul_left (m1.trans (le_of_eq (by ring))) hh0

end RTS.EpoFirst
