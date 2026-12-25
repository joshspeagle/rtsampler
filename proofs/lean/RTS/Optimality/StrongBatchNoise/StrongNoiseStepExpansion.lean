import RTS.Optimality.StrongBatchNoise.StrongNoiseOneStep

/-!
# The expansion of the whole step in the regime of strong noise (paper: `thm:strong-general`)

`Sk_expands`: if the covariance of the batch noise `n_b` is `q I`, one step of the chain with the noise `(c / e) n_b` and the step
`e ^ 2` acts on test functions as `1 + e² gen s (γ + c² q / 2) + e³ T3 + O(e⁴)`. The refresh friction `γ` may be zero.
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

omit [MeasurableSpace β] in
/-- A quadratic form averaged over isotropic vectors is a multiple of its trace. -/
theorem iso_sum [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) {w : β → ℝ} {a : β → E}
    (iso : ∀ u, ∑ b, w b • ⟪a b, u⟫ • a b = q • u) :
    ∑ b, w b * B (a b) (a b) = q * ∑ i, B (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) := by
  let e := stdOrthonormalBasis ℝ E
  have x : ∀ b, B (a b) (a b) = ∑ i, ⟪a b, e i⟫ * B (e i) (a b) := fun b => by
    conv_lhs => rw [show B (a b) = B (∑ i, ⟪e i, a b⟫ • e i) by rw [e.sum_repr']]
    rw [_root_.map_sum, _root_.sum_apply]
    exact sum_congr rfl fun i _ => by rw [map_smul, _root_.smul_apply, smul_eq_mul, real_inner_comm]
  have y : ∀ i, ∑ b, w b * (⟪a b, e i⟫ * B (e i) (a b)) = q * B (e i) (e i) := fun i => by
    have := congrArg (B (e i)) (iso (e i))
    rw [_root_.map_sum] at this
    simpa only [map_smul, smul_eq_mul] using this
  simp only [x, mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => y i

/-- The first-order term of the kick has mean zero. -/
theorem kick_one (H : Noise V Γ s n S ν Kh h₀ R) (φ : E × E → ℝ) (z : E × E) : q₁ ν (sA n c) φ z = 0 := by
  have m := mean_field H (fderiv ℝ φ z) z
  have : ∀ b, ν.real {b} • along (sA n c b) φ z = c * (ν.real {b} • fderiv ℝ φ z (nf n b z)) := fun b => by
    rw [sA_eq, along_smul]; simp only [along, smul_eq_mul]; ring
  simp only [q₁, this]
  rw [← mul_sum, m, mul_zero]

variable [FiniteDimensional ℝ E]

/-- **The second-order term of the kick** is the force and a friction `c² q / 2`: the noise heats the velocity and its damping
cools it. -/
theorem kick_two [IsProbabilityMeasure ν] [MeasurableSingletonClass β] (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R)
    (iso : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = q • w) {φ : E × E → ℝ} (h : SC V φ) (z : E × E) :
    q₂ ν (sA n c) (sB s S c) φ z = along (kf s) φ z + gO (c ^ 2 * q / 2) φ z := by
  have hV := Q.nonneg
  obtain ⟨B, hB⟩ : ∃ B : E →L[ℝ] E →L[ℝ] ℝ, ∀ u w, B u w = fderiv ℝ (fderiv ℝ φ) z (0, u) (0, w) :=
    ⟨(fderiv ℝ (fderiv ℝ φ) z).bilinearComp (ContinuousLinearMap.inr ℝ E E) (ContinuousLinearMap.inr ℝ E E), fun u w => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] ℝ, ∀ u, L u = fderiv ℝ φ z (0, u) :=
    ⟨(fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ E E), fun u => rfl⟩
  have t1 : ∀ b, along (sA n c b) (along (sA n c b) φ) z = c ^ 2 * B (n b z.1) (n b z.1) := fun b => by
    rw [← (frozen (fields_s Q H c) h b z).2.2.1, dir_two hV h, hB]
    simp only [sA, map_smul, _root_.smul_apply, smul_eq_mul, nf]; ring
  have t2 : ∀ b, along (sB s S c b) φ z = along (kf s) φ z - c ^ 2 / 2 * L (S b z.1 z.2) := fun b => by
    have k : kb S b z = (-(1 / 2 : ℝ)) • ((0 : E), S b z.1 z.2) := by simp [kb]
    simp only [along, sB]
    rw [map_add, map_smul, k, map_smul, hL]; simp only [smul_eq_mul]; ring
  have l : lap φ z = ∑ i, B (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) :=
    sum_congr rfl fun i _ => by rw [dir_two hV h, hB]
  have v : along velF φ z = L z.2 := by rw [hL]; rfl
  have c1 : ∑ b, ν.real {b} * L (S b z.1 z.2) = q * L z.2 := by
    have := congrArg L (H.cov z.1 z.2)
    rw [iso, map_smul, _root_.map_sum] at this
    simpa only [map_smul, smul_eq_mul] using this
  have m := w_sum (ν := ν)
  have T : ∀ b, ν.real {b} • ((1 / 2 : ℝ) • along (sA n c b) (along (sA n c b) φ) z + along (sB s S c b) φ z) =
      c ^ 2 / 2 * (ν.real {b} * B (n b z.1) (n b z.1)) + ν.real {b} * along (kf s) φ z -
        c ^ 2 / 2 * (ν.real {b} * L (S b z.1 z.2)) := fun b => by rw [t1, t2]; simp only [smul_eq_mul]; ring
  simp only [q₂, T]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, m, iso_sum B (iso z.1), c1, gO, l, v]
  simp only [smul_eq_mul]; ring

variable [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure ν]

/-- The kernel of the step is Markov. -/
theorem Sk_markov [MeasurableSingletonClass β] (H : Noise V Γ s n S ν Kh h₀ R) (c γ e : ℝ) : IsMarkovKernel (Sk s n ν Kh c γ e) :=
  GrowKernel.Pk_markov (Kh := fun _ => Kh (c * e)) (msr_noise H (c / e) (c * e)) γ

/-- **The whole step in powers of `e`.** -/
theorem Sk_expands [MeasurableSingletonClass β] (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R)
    (iso : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = q • w) (g : 0 ≤ γ) (c0 : 0 < c) {e₀ : ℝ} (e1 : e₀ ≤ 1)
    (ce : c * e₀ ≤ h₀) :
    Expands V Γ e₀ (Sk s n ν Kh c γ) (fun _ _ => 0) (gen s (γ + c ^ 2 * q / 2)) (T3 s n S ν c) := by
  have mV := Q.cont.measurable
  have hV := Q.nonneg
  have i1 : ∀ e : ℝ, IsMarkovKernel (drK E (e ^ 2)) := fun e => rk_markov (drF_meas _)
  have i2 : ∀ e : ℝ, IsMarkovKernel (kK s (fun b y => (c / e) • n b y) ν (fun _ => Kh (c * e)) (e ^ 2)) := fun e =>
    rk_markov (GrowKernel.kF_meas (Kh := fun _ => Kh (c * e)) (msr_noise H (c / e) (c * e)))
  have K := congr3 (p₁' := fun _ _ => 0) (p₂' := fun φ z => along (kf s) φ z + gO (c ^ 2 * q / 2) φ z) (p₃' := T3 s n S ν c)
    (kick_expands Q H c0 e1 ce) (fun φ _ => funext fun z => (kick_one H φ z).symm)
    (fun φ h => funext fun z => (kick_two Q H iso h.1 z).symm) fun φ _ => rfl
  have D := half_expands (Γ := Γ) Q e1
  have O := ref_expands (Γ := Γ) Q g e1
  have c1 := D.comp e1 mV K
  have c2 := c1.comp e1 mV D
  have c3 := c2.comp e1 mV O
  have z1 := along_const_zero (E := E)
  have z2 : ∀ γ' (z : E × E), gO γ' (fun _ => (0 : ℝ)) z = 0 := fun γ' z => by
    have d : ∀ a : E × E, dir a (fun _ : E × E => (0 : ℝ)) = fun _ => 0 := fun a => funext fun z => by simp [dir]
    simp only [gO, lap, d, z1]; simp
  refine congr3 c3 (fun φ _ => funext fun z => ?_) (fun φ h => funext fun z => ?_) fun φ _ => funext fun z => ?_
  · simp
  · rw [gen_split hV h.1]
    simp only [gO, smul_eq_mul]; ring
  · simp only [z1, z2, add_zero, zero_add]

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
