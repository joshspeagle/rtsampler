import RTS.Optimality.StrongBatchNoise.StrongNoiseOneStep

/-!
# The third-order term of a step in the regime of strong noise (paper: `thm:strong-general`)

The chain has the batch noise `(c / e) n_b` and the step `e ^ 2`. `kick_one`: the kick has no term of first order in `e` on average.
`T3_eq`: the third-order term `T3`. The expansion of the whole step is `CovaStep.Sk_expands`.
`T3_symm`: the term `T3` vanishes if the third moments of the noise and its correlation with the estimated covariance vanish.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnStep

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep BiasTerm BiasFormula MinibatchBias StrnExpand

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E} {Cv : ℝ}
  {β : Type*} [Fintype β] [MeasurableSpace β] {s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {ν : Measure β}
  {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R c q γ : ℝ}

theorem dir_two (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) (a z : E × E) :
    dir a (dir a φ) z = fderiv ℝ (fderiv ℝ φ) z a a := by
  change along (fun _ => a) (along (fun _ => a) φ) z = _
  rw [along_two h (SC.const hV a)]; simp

theorem along_const_zero (Y : E × E → E × E) (z : E × E) : along Y (fun _ => (0 : ℝ)) z = 0 := by simp [along]

/-- The first-order term of the kick has mean zero. -/
theorem kick_one (H : Noise V Γ s n S ν Kh h₀ R) (φ : E × E → ℝ) (z : E × E) : q₁ ν (sA n c) φ z = 0 := by
  have m := mean_field H (fderiv ℝ φ z) z
  have : ∀ b, ν.real {b} • along (sA n c b) φ z = c * (ν.real {b} • fderiv ℝ φ z (nf n b z)) := fun b => by
    rw [sA_eq, along_smul]; simp only [along, smul_eq_mul]; ring
  simp only [q₁, this]
  rw [← mul_sum, m, mul_zero]

variable [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure ν]

/-- The kernel of the step is Markov. -/
theorem Sk_markov [MeasurableSingletonClass β] (H : Noise V Γ s n S ν Kh h₀ R) (c γ e : ℝ) : IsMarkovKernel (Sk s n ν Kh c γ e) :=
  GrowKernel.Pk_markov (Kh := fun _ => Kh (c * e)) (msr_noise H (c / e) (c * e)) γ

/-- **The third-order term** is `c³` times the noise term of `thm:minibatch` without its part from the force. -/
theorem T3_eq [MeasurableSingletonClass β] (hV : ∀ z, 0 ≤ V z) (H : Noise V Γ s n S ν Kh h₀ R)
    {φ : E × E → ℝ} (h : SC V φ) (z : E × E) : T3 s n S ν c φ z =
      c ^ 3 * (noiseTerm s n S ν φ z - ∑ b, ν.real {b} * (1 / 4 * fderiv ℝ φ z (0, S b z.1 (s z.1)))) := by
  let g : β → E × E → ℝ := fun b => along (nf n b) φ
  have sg : ∀ b, SC V (g b) := fun b => h.along (fld_nf hV H b).sc
  have e1 : ∀ b, along (sA n c b) φ = fun y => c * g b y := fun b => funext fun y => by rw [sA_eq, along_smul]
  have e2 : ∀ b, along (sA n c b) (along (sA n c b) φ) = fun y => c ^ 2 * along (nf n b) (g b) y := fun b => funext fun y => by
    rw [e1, along_mul _ _ (sg b).1, sA_eq, along_smul]; ring
  have e3 : ∀ b, along (sA n c b) (along (sA n c b) (along (sA n c b) φ)) z =
      c ^ 3 * along (nf n b) (along (nf n b) (g b)) z := fun b => by
    rw [e2, along_mul _ _ ((sg b).along (fld_nf hV H b).sc).1, sA_eq, along_smul]; ring
  have e4 : ∀ b, along (sB s S c b) (along (sA n c b) φ) z =
      c * fderiv ℝ (g b) z (kf s z) - c ^ 3 * (1 / 2 * fderiv ℝ (g b) z (0, S b z.1 z.2)) := fun b => by
    have k : kb S b z = (-(1 / 2 : ℝ)) • ((0 : E), S b z.1 z.2) := by simp [kb]
    rw [e1, along_mul _ _ (sg b).1]
    simp only [along, sB]
    rw [map_add, map_smul, k, map_smul]; simp only [smul_eq_mul]; ring
  -- the force acts on a function that vanishes
  have m : ∑ b, ν.real {b} * fderiv ℝ (g b) z (kf s z) = 0 := by
    have z0 : (fun y => ∑ b, ν.real {b} * g b y) = fun _ => 0 := funext fun y => mean_field H (fderiv ℝ φ y) y
    have d : ∀ b ∈ (univ : Finset β), DifferentiableAt ℝ (fun y => ν.real {b} * g b y) z := fun b _ =>
      ((sg b).1.differentiable (by simp)).differentiableAt.const_mul _
    have f := congrArg (fun F => fderiv ℝ F z (kf s z)) z0
    beta_reduce at f
    rw [fderiv_fun_sum d, _root_.sum_apply] at f
    refine Eq.trans (sum_congr rfl fun b _ => ?_) (f.trans (by simp))
    rw [fderiv_const_mul ((sg b).1.differentiable (by simp)).differentiableAt]; rfl
  have t : ∀ b, ν.real {b} • ((1 / 6 : ℝ) • along (sA n c b) (along (sA n c b) (along (sA n c b) φ)) z +
      along (sB s S c b) (along (sA n c b) φ) z) = c ^ 3 * (ν.real {b} * (1 / 6 * along (nf n b) (along (nf n b) (g b)) z -
        1 / 2 * fderiv ℝ (g b) z (0, S b z.1 z.2))) + c * (ν.real {b} * fderiv ℝ (g b) z (kf s z)) := fun b => by
    rw [e3, e4]; simp only [smul_eq_mul]; ring
  simp only [T3, q₃, t]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, m, mul_zero, add_zero, noiseTerm, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  simp only [g]; ring

/-- **The third-order term vanishes** if the third moments of the noise and the correlation of the noise with its estimated
covariance vanish. -/
theorem T3_symm [MeasurableSingletonClass β] (hV : ∀ z, 0 ≤ V z) (H : Noise V Γ s n S ν Kh h₀ R)
    {φ : E × E → ℝ} (h : SC V φ)
    (z : E × E) (h3 : ∀ a b d : E, ∑ i, ν.real {i} * (⟪n i z.1, a⟫ * ⟪n i z.1, b⟫ * ⟪n i z.1, d⟫) = 0)
    (h2 : ∀ a b w : E, ∑ i, ν.real {i} * (⟪S i z.1 w, a⟫ * ⟪n i z.1, b⟫) = 0) : T3 s n S ν c φ z = 0 := by
  have k := noiseTerm_symm H hV h z h3 h2
  have l : 1 / 4 * fderiv ℝ φ z (0, ∑ i, ν.real {i} • S i z.1 (s z.1)) =
      ∑ b, ν.real {b} * (1 / 4 * fderiv ℝ φ z (0, S b z.1 (s z.1))) := by
    have : ((0 : E), ∑ i, ν.real {i} • S i z.1 (s z.1)) = ∑ i, ν.real {i} • ((0 : E), S i z.1 (s z.1)) := by
      have := _root_.map_sum (ContinuousLinearMap.inr ℝ E E) (fun b => ν.real {b} • S b z.1 (s z.1)) univ
      simp only [map_smul] at this
      exact this
    rw [this, _root_.map_sum, mul_sum]
    exact sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]; ring
  rw [T3_eq hV H h, k, l, sub_self, mul_zero]

end RTS.StrnStep
