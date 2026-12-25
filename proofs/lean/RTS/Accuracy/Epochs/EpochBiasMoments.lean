import RTS.Accuracy.Epochs.EpochBiasMean

/-!
# The bias of the chain of epochs, for a chain with moments (paper: `thm:epochs`)

`bias_with` puts the coefficients of `EpoMean` into `EpoFirst.second`. The step size of the lemma is the length `m h` of an
epoch, so that the first-order coefficient is the generator. The coefficients of the bias are `cool` and `hsq`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoBias

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep ChainStep BiasTerm BiasFormula MinibatchBias EpoStep EpoWord EpoExp EpoAlg EpoCoeff
  EpoLaw EpoMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : E × E → ℝ} {Γ : Set E} {Cv γ κ K θ₀ : ℝ} {n₀ : ℕ} {Sb : ℕ → ℝ}
  {β Ω : Type*} [Fintype β] [MeasurableSpace β] [Fintype Ω]
  {s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R : ℝ} {p : Ω → ℝ}
  {w : Ω → List β} {m : ℕ} {pr : Measure E}

/-- **The coefficient of `h`** in the bias of the chain of epochs of `m` steps. `φ` solves the Poisson equation. -/
noncomputable def cool (pr : Measure E) (m : ℕ) (p : Ω → ℝ) (w : Ω → List β) (n : β → E → E) (S : β → E → E →L[ℝ] E)
    (φ : E × E → ℝ) : ℝ :=
  -(1 / (2 * m)) * ∫ z, fderiv ℝ φ z (0, gap p w n S z.1 z.2) ∂pr.prod (stdGaussian E)

section second
variable [MeasurableSingletonClass β]

/-- The equation of the first corrector `v` of the solution `φ`. The second-order coefficient of an epoch acts on `φ`. -/
def Corr (pr : Measure E) (s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (γ : ℝ) (m : ℕ) (p : Ω → ℝ) (w : Ω → List β)
    (φ v : E × E → ℝ) : Prop :=
  ∀ z, gen s γ v z = -(((m : ℝ)⁻¹) ^ 2 * (EF s n S γ p w).2.1 φ z -
    ∫ y, ((m : ℝ)⁻¹) ^ 2 * (EF s n S γ p w).2.1 φ y ∂pr.prod (stdGaussian E))

/-- **The coefficient of `h²`** in the bias of the chain of epochs, from the second and the third coefficient of an epoch. `φ`
solves the Poisson equation and `v` is its first corrector. -/
noncomputable def hsq (pr : Measure E) (s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (γ : ℝ) (m : ℕ) (p : Ω → ℝ)
    (w : Ω → List β) (φ v : E × E → ℝ) : ℝ :=
  (m : ℝ) ^ 2 * -∫ z, (((m : ℝ)⁻¹) ^ 3 * (EF s n S γ p w).2.2 φ z + ((m : ℝ)⁻¹) ^ 2 * (EF s n S γ p w).2.1 v z)
    ∂pr.prod (stdGaussian E)

/-- **The expansion of an epoch** in the length `t = m h` of the epoch. -/
theorem scaled (Y : Sys s Sb γ V κ K θ₀ Cv n₀ Γ) (H : Reg V Γ s n S Kh h₀ R) (h00 : 0 < h₀) (hh : h₀ ≤ 1) (hp : Wt p)
    (m0 : 0 < m) (hm : ∀ ω, (w ω).length = m) (zero : ∀ x, ∑ ω, p ω • nS n (w ω) x = 0) :
    Expands V Γ h₀ (fun t => epochQ s n Kh γ p w ((m : ℝ)⁻¹ * t)) (gen s γ)
      (fun φ z => ((m : ℝ)⁻¹) ^ 2 * (EF s n S γ p w).2.1 φ z) (fun φ z => ((m : ℝ)⁻¹) ^ 3 * (EF s n S γ p w).2.2 φ z) := by
  have Q := quad_of_sys Y
  have mV := Q.cont.measurable
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have mp : (0 : ℝ) < m := by linarith
  have ex : Ex V Γ h₀ (epochQ s n Kh γ p w) (EF s n S γ p w) := mix_expands hp Q.nonneg mV fun ω =>
    word_expands hh Q.nonneg mV (fun h b => Qb_markov (γ := γ) H h b) (fun b => step_expands Q Y.fric hh H b) (w ω)
  have le : (m : ℝ)⁻¹ * h₀ ≤ h₀ := mul_le_of_le_one_left h00.le (inv_le_one_of_one_le₀ m1)
  refine expands_congr (rescale (inv_pos.mpr mp) le Q.nonneg ex) fun φ hφ => ?_
  funext z
  change (m : ℝ)⁻¹ * (EF s n S γ p w).1 φ z = gen s γ φ z
  rw [first_coef Q H hp hm zero hφ]
  field_simp

/-- **The bias of the chain of epochs with both coefficients.** `v` solves the equation of the first corrector. -/
theorem bias_with (Y : Sys s Sb γ V κ K θ₀ Cv n₀ Γ) (P : Prd V Γ s pr) (H : Reg V Γ s n S Kh h₀ R) (h00 : 0 < h₀)
    (hh : h₀ ≤ 1) (hp : Wt p) (m0 : 0 < m) (hm : ∀ ω, (w ω).length = m) (zero : ∀ x, ∑ ω, p ω • nS n (w ω) x = 0)
    {θ : ℝ} (hθ : 0 < θ) {B : ℝ} (hB : 0 ≤ B) {f : E → ℝ} (hf : Test V Γ fun z : E × E => f z.1) {φ v : E × E → ℝ}
    (t : Test V Γ φ) (e : ∀ z, gen s γ φ z = f z.1 - ∫ y : E × E, f y.1 ∂pr.prod (stdGaussian E)) (tv : Test V Γ v)
    (ev : Corr pr s n S γ m p w φ v) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → m * h ≤ h₀ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      Stat Γ (epochQ s n Kh γ p w h) μ → ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ ≤ ENNReal.ofReal B →
      |∫ z, f z.1 ∂μ - (∫ z : E × E, f z.1 ∂pr.prod (stdGaussian E) + h * cool pr m p w n S φ +
        h ^ 2 * hsq pr s n S γ m p w φ v)| ≤ C * h ^ 3 := by
  have Q := quad_of_sys Y
  have mp : (0 : ℝ) < m := by exact_mod_cast m0
  have mk : ∀ t, IsMarkovKernel (epochQ s n Kh γ p w ((m : ℝ)⁻¹ * t)) := fun t => epochQ_markov H hp _
  have hρ : Ref V Γ s γ (pr.prod (stdGaussian E)) :=
    ⟨by have := P.prob; infer_instance, P.int, fun φ hφ => by
      have := int_L0 Q P H γ ⟨φ, hφ⟩
      change ∫ z, (L0 Q H γ ⟨φ, hφ⟩).1 z ∂pr.prod (stdGaussian E) = 0 at this
      rwa [← rep_L0 Q H γ ⟨φ, hφ⟩] at this⟩
  obtain ⟨C, C0, hC⟩ := EpoFirst.second Y hρ hh (scaled Y H h00 hh hp m0 hm zero) hθ hB hf t e tv ev
  refine ⟨C * (m : ℝ) ^ 3, by positivity, fun h h0 h1 μ hμ sμ bμ => ?_⟩
  have eh : (m : ℝ)⁻¹ * (m * h) = h := by field_simp
  have := hC (m * h) (by positivity) h1 μ hμ (by rwa [eh]) bμ
  rw [integral_const_mul, half_gap Q H P hp hm zero t e] at this
  refine (le_of_eq (congrArg _ ?_)).trans (this.trans (le_of_eq (by ring)))
  rw [cool, hsq]; field_simp

/-- The corrector exists. -/
theorem corr_exists (Y : Sys s Sb γ V κ K θ₀ Cv n₀ Γ) (P : Prd V Γ s pr) (H : Reg V Γ s n S Kh h₀ R) (h00 : 0 < h₀)
    (hh : h₀ ≤ 1) (hp : Wt p) (m0 : 0 < m) (hm : ∀ ω, (w ω).length = m) (zero : ∀ x, ∑ ω, p ω • nS n (w ω) x = 0)
    {φ : E × E → ℝ} (t : Test V Γ φ) : ∃ v, Test V Γ v ∧ Corr pr s n S γ m p w φ v := by
  have Q := quad_of_sys Y
  have hρ : Ref V Γ s γ (pr.prod (stdGaussian E)) :=
    ⟨by have := P.prob; infer_instance, P.int, fun φ hφ => by
      have := int_L0 Q P H γ ⟨φ, hφ⟩
      change ∫ z, (L0 Q H γ ⟨φ, hφ⟩).1 z ∂pr.prod (stdGaussian E) = 0 at this
      rwa [← rep_L0 Q H γ ⟨φ, hφ⟩] at this⟩
  exact EpoFirst.corr Y hρ ((scaled Y H h00 hh hp m0 hm zero).test₂ φ t)

end second

end RTS.EpoBias
