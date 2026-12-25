import RTS.Directional.MiniBatchStep.StepExpansions

/-!
# The bias of a stationary law from the expansion of one step (paper: `thm:minibatch`)

`bias`: if a family of kernels expands as `1 + h L + h² M + h³ T` with `L` the generator of the kinetic
diffusion, and `L` and `M` have mean zero under `ρ`, then every stationary law `μ` with bounded
exponential moments satisfies `∫ g dμ = ∫ g dρ - h² ∫ T φ dρ + O(h³)`, where `L φ = g - ∫ g dρ`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StepBias

open DerivNorm ChainPoisson ChainGenerator ChainLimit StepExpansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : E → E} {S : ℕ → ℝ} {γ : ℝ} {V : E × E → ℝ}
  {κ K θ₀ Cv : ℝ} {n₀ : ℕ} {Γ : Set E}

/-- `μ` is stationary for `k` on functions invariant under the translations `Γ`. For `Γ = {0}` this
is ordinary stationarity, and for a lattice it is stationarity on the torus. -/
def Stat (Γ : Set E) (k : Kernel (E × E) (E × E)) (μ : Measure (E × E)) : Prop :=
  ∀ f : E × E → ℝ≥0∞, Measurable f → (∀ g ∈ Γ, ∀ z : E × E, f (z + (g, 0)) = f z) →
    ∫⁻ z, ∫⁻ y, f y ∂k z ∂μ = ∫⁻ z, f z ∂μ

theorem slow_int {μ : Measure (E × E)} {f : E × E → ℝ} (mf : Measurable f) (mV : Measurable V)
    (hf : Slow V f) {θ : ℝ} (h0 : 0 < θ) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hμ : ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ ≤ B) : Integrable f μ := by
  obtain ⟨A, A0, hA⟩ := hf θ h0
  have i : Integrable (fun y => exp (θ * V y)) μ :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun o => (exp_pos _).le)).mpr
      (hμ.trans_lt hB.lt_top)⟩
  exact (i.const_mul A).mono' mf.aestronglyMeasurable (.of_forall hA)

theorem stat_lint {k : Kernel (E × E) (E × E)} {μ : Measure (E × E)} (hs : Stat Γ k μ)
    {f : E × E → ℝ≥0∞} (mf : Measurable f) (fΓ : ∀ g ∈ Γ, ∀ z : E × E, f (z + (g, 0)) = f z) :
    ∫⁻ z, f z ∂(k ∘ₘ μ) = ∫⁻ z, f z ∂μ := by
  rw [Measure.lintegral_bind k.aemeasurable mf.aemeasurable]
  exact hs f mf fΓ

theorem stat_int {k : Kernel (E × E) (E × E)} {μ : Measure (E × E)} (hs : Stat Γ k μ) {f : E × E → ℝ}
    (mf : Measurable f) (fΓ : ChainDecay.Inv Γ f) (hf : Integrable f μ) :
    Integrable f (k ∘ₘ μ) ∧ ∫ z, f z ∂(k ∘ₘ μ) = ∫ z, f z ∂μ := by
  have hb : Integrable f (k ∘ₘ μ) := by
    refine ⟨mf.aestronglyMeasurable, ?_⟩
    have := stat_lint hs (f := fun z => ‖f z‖ₑ) mf.enorm fun g hg z => by rw [fΓ g hg z]
    rw [HasFiniteIntegral, this]
    exact hf.2
  have p1 := stat_lint hs (f := fun z => ENNReal.ofReal (f z)) mf.ennreal_ofReal
    fun g hg z => by rw [fΓ g hg z]
  have p2 := stat_lint hs (f := fun z => ENNReal.ofReal (-f z)) mf.neg.ennreal_ofReal
    fun g hg z => by rw [fΓ g hg z]
  refine ⟨hb, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hb,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, p1, p2]

theorem comp_int {α : Type*} [MeasurableSpace α] {k : Kernel α α} [IsMarkovKernel k] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hb : Integrable f (k ∘ₘ μ)) :
    Integrable (fun z => ∫ y, f y ∂k z) μ ∧ ∫ z, f z ∂(k ∘ₘ μ) = ∫ z, ∫ y, f y ∂k z ∂μ := by
  have e : (k ∘ₖ Kernel.const Unit μ) () = k ∘ₘ μ := by rw [Kernel.comp_apply, Kernel.const_apply]
  rw [← e] at hb ⊢
  have h1 := hb.integral_comp
  have h2 := Kernel.integral_comp hb
  rw [Kernel.const_apply] at h1 h2
  exact ⟨h1, h2⟩

/-- Stationarity on integrable functions. -/
theorem stat_integral {k : Kernel (E × E) (E × E)} [IsMarkovKernel k] {μ : Measure (E × E)}
    [IsProbabilityMeasure μ] (hs : Stat Γ k μ) {f : E × E → ℝ} (mf : Measurable f)
    (fΓ : ChainDecay.Inv Γ f) (hf : Integrable f μ) :
    Integrable (act k f) μ ∧ ∫ z, act k f z ∂μ = ∫ z, f z ∂μ := by
  obtain ⟨hb, e⟩ := stat_int hs mf fΓ hf
  obtain ⟨h1, h2⟩ := comp_int hb
  exact ⟨h1, h2.symm.trans e⟩

/-- A reference law under which the generator has mean zero. -/
structure Ref (V : E × E → ℝ) (Γ : Set E) (s : E → E) (γ : ℝ) (ρ : Measure (E × E)) : Prop where
  prob : IsProbabilityMeasure ρ
  int : ∀ f : E × E → ℝ, SC V f → Integrable f ρ
  mean : ∀ φ, Test V Γ φ → ∫ z, gen s γ φ z ∂ρ = 0

/-- The Poisson equation with the constant identified as the mean. -/
theorem solve (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) {ρ : Measure (E × E)} (hρ : Ref V Γ s γ ρ)
    {g : E × E → ℝ} (hg : Test V Γ g) :
    ∃ φ, Test V Γ φ ∧ ∀ z, gen s γ φ z = g z - ∫ y, g y ∂ρ := by
  obtain ⟨φ, a, h1, h2, h3⟩ := poisson H hg.1.cls hg.2
  have := hρ.prob
  have t : Test V Γ φ := ⟨Cls.sc h1, h2⟩
  have m := hρ.mean φ t
  simp only [h3] at m
  rw [integral_sub (hρ.int g hg.1) (integrable_const a)] at m
  simp only [integral_const, probReal_univ, one_smul] at m
  exact ⟨φ, t, fun z => by rw [h3]; linarith⟩

/-- **The bias to second order.** -/
theorem bias (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) {ρ : Measure (E × E)} (hρ : Ref V Γ s γ ρ)
    {h₀ : ℝ} (hh : h₀ ≤ 1) {Q : ℝ → Kernel (E × E) (E × E)} [∀ h, IsMarkovKernel (Q h)]
    {M T : (E × E → ℝ) → E × E → ℝ} (hQ : Expands V Γ h₀ Q (gen s γ) M T)
    (hM : ∀ φ, Test V Γ φ → ∫ z, M φ z ∂ρ = 0) {θ : ℝ} (h0 : 0 < θ) {B : ℝ} (hB : 0 ≤ B)
    {g φ : E × E → ℝ} (hg : Test V Γ g) (hφ : Test V Γ φ)
    (hφg : ∀ z, gen s γ φ z = g z - ∫ y, g y ∂ρ) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (Q h) μ →
      ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ ≤ ENNReal.ofReal B →
      |∫ z, g z ∂μ - (∫ z, g z ∂ρ - h ^ 2 * ∫ z, T φ z ∂ρ)| ≤ C * h ^ 3 := by
  have mV := H.lyap.cont.measurable
  have V0 := H.lyap.nonneg
  have := hρ.prob
  have addT : ∀ {f g : E × E → ℝ}, Test V Γ f → Test V Γ g → Test V Γ fun z => f z + g z :=
    fun hf hg => ⟨hf.1.add hg.1, fun c hc z => by simp only [hf.2 c hc z, hg.2 c hc z]⟩
  have smulT : ∀ {f : E × E → ℝ} (c : ℝ), Test V Γ f → Test V Γ fun z => c • f z :=
    fun c hf => ⟨hf.1.smul c, fun a ha z => by simp only [hf.2 a ha z]⟩
  -- the correctors
  obtain ⟨φ₁, t1, e1⟩ := solve H hρ (smulT (-1) (hQ.test₂ φ hφ))
  have e1' : ∀ z, gen s γ φ₁ z = -M φ z := fun z => by
    rw [e1]; simp only [smul_eq_mul, integral_const_mul, hM φ hφ]; ring
  obtain ⟨φ₂, t2, e2⟩ := solve H hρ (addT (smulT (-1) (hQ.test₃ φ hφ)) (smulT (-1) (hQ.test₂ φ₁ t1)))
  obtain ⟨t, ht⟩ : ∃ t, t = ∫ z, T φ z ∂ρ := ⟨_, rfl⟩
  have e2' : ∀ z, gen s γ φ₂ z = -T φ z - M φ₁ z + t := fun z => by
    have k := integral_add ((hρ.int _ (hQ.test₃ φ hφ).1).const_mul (-1))
      ((hρ.int _ (hQ.test₂ φ₁ t1).1).const_mul (-1))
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

end RTS.StepBias
