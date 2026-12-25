import RTS.Directional.PoissonEquation.KineticPoisson

/-!
# Expansions of a step in the step size (paper: `thm:minibatch`)

`Slow` functions grow more slowly than `exp (θ V)` for every `θ > 0`. A family of Markov kernels has
the expansion `(p₁, p₂, p₃)` when its action on smooth slow functions agrees with
`1 + h p₁ + h² p₂ + h³ p₃` up to `h⁴` times a slow function. Expansions compose.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.StepExpansion

open DerivNorm ChainPoisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {V : E × E → ℝ}

/-- Growth below every exponential of `V`. -/
def Slow (V : E × E → ℝ) (f : E × E → ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ A, 0 ≤ A ∧ ∀ z, |f z| ≤ A * exp (θ * V z)

theorem Slow.mono {f g : E × E → ℝ} (hg : Slow V g) (h : ∀ z, |f z| ≤ |g z|) : Slow V f := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hg θ hθ
  exact ⟨A, A0, fun z => (h z).trans (hA z)⟩

theorem Slow.add {f g : E × E → ℝ} (hf : Slow V f) (hg : Slow V g) : Slow V fun z => f z + g z :=
  fun θ hθ => by
    obtain ⟨A, A0, hA⟩ := hf θ hθ
    obtain ⟨B, B0, hB⟩ := hg θ hθ
    exact ⟨A + B, by positivity, fun z => (abs_add_le _ _).trans (by linarith [hA z, hB z])⟩

theorem Slow.mul {f g : E × E → ℝ} (hf : Slow V f) (hg : Slow V g) : Slow V fun z => f z * g z :=
  fun θ hθ => by
    obtain ⟨A, A0, hA⟩ := hf (θ / 2) (by linarith)
    obtain ⟨B, B0, hB⟩ := hg (θ / 2) (by linarith)
    refine ⟨A * B, by positivity, fun z => ?_⟩
    rw [abs_mul]
    calc _ ≤ A * exp (θ / 2 * V z) * (B * exp (θ / 2 * V z)) := by
          gcongr
          · exact hA z
          · exact hB z
      _ = A * B * (exp (θ / 2 * V z) * exp (θ / 2 * V z)) := by ring
      _ = _ := by rw [← exp_add]; congr 2; ring

theorem Slow.const (hV : ∀ z, 0 ≤ V z) (c : ℝ) : Slow V fun _ => c := fun θ hθ =>
  ⟨|c|, abs_nonneg c, fun z =>
    le_mul_of_one_le_right (abs_nonneg c) (one_le_exp (mul_nonneg hθ.le (hV z)))⟩

theorem Slow.const_mul {f : E × E → ℝ} (hf : Slow V f) (c : ℝ) : Slow V fun z => c * f z := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hf θ hθ
  exact ⟨|c| * A, by positivity, fun z => by rw [abs_mul, mul_assoc]; gcongr; exact hA z⟩

theorem Slow.sum {ι : Type*} (u : Finset ι) (hV : ∀ z, 0 ≤ V z) {f : ι → E × E → ℝ}
    (hf : ∀ i ∈ u, Slow V (f i)) : Slow V fun z => ∑ i ∈ u, f i z := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using Slow.const hV 0
  | insert a u ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a u)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem Slow.pow {f : E × E → ℝ} (hV : ∀ z, 0 ≤ V z) (hf : Slow V f) (k : ℕ) :
    Slow V fun z => f z ^ k := by
  induction k with
  | zero => simpa using Slow.const hV 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

/-- Smooth functions all of whose derivatives are slow. -/
def SC (V : E × E → ℝ) (f : E × E → G) : Prop := ContDiff ℝ ∞ f ∧ ∀ k, Slow V (dn k f)

theorem SC.cls {f : E × E → ℝ} (hf : SC V f) : Cls V f :=
  ⟨hf.1, fun k θ hθ => by
    obtain ⟨A, A0, hA⟩ := hf.2 k θ hθ
    exact ⟨A, A0, fun z => (le_abs_self _).trans (hA z)⟩⟩

theorem Cls.sc {f : E × E → ℝ} (hf : Cls V f) : SC V f :=
  ⟨hf.1, fun k θ hθ => by
    obtain ⟨A, A0, hA⟩ := hf.2 k θ hθ
    exact ⟨A, A0, fun z => by rw [abs_of_nonneg (dn_nonneg _ _ _)]; exact hA z⟩⟩

theorem SC.slow {f : E × E → G} (hf : SC V f) : Slow V fun z => ‖f z‖ :=
  (hf.2 0).mono fun z => by
    rw [abs_norm, abs_of_nonneg (dn_nonneg _ _ _)]; exact norm_le_dn 0 f z

theorem SC.slow' {f : E × E → ℝ} (hf : SC V f) : Slow V f := hf.slow.mono fun z => by simp

theorem SC.add {f g : E × E → G} (hf : SC V f) (hg : SC V g) : SC V fun z => f z + g z :=
  ⟨hf.1.add hg.1, fun k => ((hf.2 k).add (hg.2 k)).mono fun z => by
    have a := dn_nonneg k f z
    have b := dn_nonneg k g z
    rw [abs_of_nonneg (dn_nonneg _ _ _), abs_of_nonneg (by linarith)]
    exact dn_add hf.1 hg.1 k z⟩

theorem SC.smul {f : E × E → G} (hf : SC V f) (c : ℝ) : SC V fun z => c • f z :=
  ⟨hf.1.const_smul c, fun k => ((hf.2 k).const_mul |c|).mono fun z => by rw [dn_smul hf.1]⟩

theorem SC.const (hV : ∀ z, 0 ≤ V z) (c : G) : SC V fun _ => c :=
  ⟨contDiff_const, fun k => (Slow.const hV ‖c‖).mono fun z => by
    rw [abs_norm, abs_of_nonneg (dn_nonneg _ _ _), dn, sum_range_succ']
    have : ∀ j, ‖iteratedFDeriv ℝ (j + 1) (fun _ : E × E => c) z‖ = 0 := fun j => by
      rw [iteratedFDeriv_succ_const]; simp
    simp [this]⟩

theorem SC.sum {ι : Type*} (u : Finset ι) (hV : ∀ z, 0 ≤ V z) {f : ι → E × E → G}
    (hf : ∀ i ∈ u, SC V (f i)) : SC V fun z => ∑ i ∈ u, f i z := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using SC.const hV (0 : G)
  | insert a u ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a u)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem SC.fderiv {f : E × E → G} (hf : SC V f) : SC V (fderiv ℝ f) :=
  ⟨hf.1.fderiv_right (by simp), fun k => (hf.2 (k + 1)).mono fun z => by
    rw [abs_of_nonneg (dn_nonneg _ _ _), abs_of_nonneg (dn_nonneg _ _ _), dn, dn, sum_range_succ' _ (k + 1)]
    simp only [norm_iteratedFDeriv_fderiv]
    exact le_add_of_nonneg_right (norm_nonneg _)⟩

theorem dn_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : F → F →L[ℝ] ℝ} {X : F → F}
    (hL : ContDiff ℝ ∞ L) (hX : ContDiff ℝ ∞ X) (k : ℕ) (z : F) :
    dn k (fun y => L y (X y)) z ≤ (k + 1) * 2 ^ k * (dn k L z * dn k X z) :=
  dn_bilinear (ContinuousLinearMap.id ℝ (F →L[ℝ] ℝ)) ContinuousLinearMap.norm_id_le hL hX k z

/-- The derivative of `φ` along the vector field `X`. -/
noncomputable def along (X : E × E → E × E) (φ : E × E → ℝ) (z : E × E) : ℝ := _root_.fderiv ℝ φ z (X z)

theorem SC.along {φ : E × E → ℝ} {X : E × E → E × E} (hφ : SC V φ) (hX : SC V X) : SC V (along X φ) := by
  have hf := hφ.fderiv
  refine ⟨hf.1.clm_apply hX.1, fun k => (((hf.2 k).mul (hX.2 k)).const_mul ((k + 1) * 2 ^ k)).mono
    fun z => ?_⟩
  have a := dn_nonneg k (_root_.fderiv ℝ φ) z
  have b := dn_nonneg k X z
  rw [abs_of_nonneg (dn_nonneg _ _ _), abs_of_nonneg (by positivity)]
  exact dn_apply hf.1 hX.1 k z

section kernels
variable [MeasurableSpace E]

/-- The action of a kernel on a function. -/
noncomputable def act (k : Kernel (E × E) (E × E)) (f : E × E → ℝ) (z : E × E) : ℝ := ∫ y, f y ∂k z

/-- Smooth slow functions invariant under the translations `Γ`. -/
def Test (V : E × E → ℝ) (Γ : Set E) (f : E × E → ℝ) : Prop := SC V f ∧ ChainDecay.Inv Γ f

/-- `f h` is `O(h⁴)` with slow growth. -/
def Rem4 (V : E × E → ℝ) (h₀ : ℝ) (f : ℝ → E × E → ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ z, |f h z| ≤ A * h ^ 4 * exp (θ * V z)

/-- Slow growth is preserved by the kernels, uniformly in the step. -/
def Tame (V : E × E → ℝ) (h₀ : ℝ) (k : ℝ → Kernel (E × E) (E × E)) : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ η A, 0 < η ∧ 0 ≤ A ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ z,
    ∫⁻ y, ENNReal.ofReal (exp (η * V y)) ∂k h z ≤ ENNReal.ofReal (A * exp (θ * V z))

/-- The expansion of a family of kernels to third order. -/
structure Expands (V : E × E → ℝ) (Γ : Set E) (h₀ : ℝ) (k : ℝ → Kernel (E × E) (E × E))
    (p₁ p₂ p₃ : (E × E → ℝ) → E × E → ℝ) : Prop where
  tame : Tame V h₀ k
  test₁ : ∀ φ, Test V Γ φ → Test V Γ (p₁ φ)
  test₂ : ∀ φ, Test V Γ φ → Test V Γ (p₂ φ)
  test₃ : ∀ φ, Test V Γ φ → Test V Γ (p₃ φ)
  rem : ∀ φ, Test V Γ φ → Rem4 V h₀ fun h z =>
    act (k h) φ z - (φ z + h * p₁ φ z + h ^ 2 * p₂ φ z + h ^ 3 * p₃ φ z)

theorem Rem4.add {h₀ : ℝ} {f g : ℝ → E × E → ℝ} (hf : Rem4 V h₀ f) (hg : Rem4 V h₀ g) :
    Rem4 V h₀ fun h z => f h z + g h z := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hf θ hθ
  obtain ⟨B, B0, hB⟩ := hg θ hθ
  exact ⟨A + B, by positivity, fun h h0 h1 z => (abs_add_le _ _).trans (by
    linarith [hA h h0 h1 z, hB h h0 h1 z])⟩

theorem Rem4.mono {h₀ : ℝ} {f g : ℝ → E × E → ℝ} (hg : Rem4 V h₀ g)
    (h : ∀ h, 0 < h → h ≤ h₀ → ∀ z, |f h z| ≤ |g h z|) : Rem4 V h₀ f := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hg θ hθ
  exact ⟨A, A0, fun h' h0 h1 z => (h h' h0 h1 z).trans (hA h' h0 h1 z)⟩

/-- A higher power times a slow function. -/
theorem Rem4.of_slow {h₀ : ℝ} {f : E × E → ℝ} (hf : Slow V f) (j : ℕ) (hj : 4 ≤ j) (h1 : h₀ ≤ 1) :
    Rem4 V h₀ fun h z => h ^ j * f z := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hf θ hθ
  refine ⟨A, A0, fun h h0 hh z => ?_⟩
  rw [abs_mul, abs_of_pos (by positivity)]
  have : h ^ j ≤ h ^ 4 := pow_le_pow_of_le_one h0.le (hh.trans h1) hj
  calc _ ≤ h ^ 4 * (A * exp (θ * V z)) := by gcongr; exact hA z
    _ = _ := by ring

variable [BorelSpace E] [FiniteDimensional ℝ E]

theorem slow_integrable {h₀ : ℝ} {k : ℝ → Kernel (E × E) (E × E)} (ht : Tame V h₀ k)
    {f : E × E → ℝ} (mf : Measurable f) (mV : Measurable V) (hf : Slow V f) {h : ℝ} (h0 : 0 < h)
    (h1 : h ≤ h₀) (z : E × E) : Integrable f (k h z) := by
  obtain ⟨η, A, η0, A0, hA⟩ := ht 1 one_pos
  obtain ⟨B, B0, hB⟩ := hf η η0
  have i : Integrable (fun y => exp (η * V y)) (k h z) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun o => (exp_pos _).le)).mpr
      ((hA h h0 h1 z).trans_lt ENNReal.ofReal_lt_top)⟩
  exact (i.const_mul B).mono' mf.aestronglyMeasurable (.of_forall hB)

/-- Kernels preserve remainders. -/
theorem Rem4.act {h₀ : ℝ} {k : ℝ → Kernel (E × E) (E × E)} (ht : Tame V h₀ k) (mV : Measurable V)
    {f : ℝ → E × E → ℝ} (hf : Rem4 V h₀ f) : Rem4 V h₀ fun h => act (k h) (f h) := fun θ hθ => by
  obtain ⟨η, A, η0, A0, hA⟩ := ht θ hθ
  obtain ⟨B, B0, hB⟩ := hf η η0
  refine ⟨B * A, by positivity, fun h h0 h1 z => ?_⟩
  have h4 : 0 ≤ B * h ^ 4 := by positivity
  refine (norm_integral_le_lintegral_norm (μ := k h z) (f h)).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (B * h ^ 4) * ENNReal.ofReal (exp (η * V y)) ∂k h z := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul h4]; exact ENNReal.ofReal_le_ofReal (hB h h0 h1 y)
    _ ≤ ENNReal.ofReal (B * h ^ 4) * ENNReal.ofReal (A * exp (θ * V z)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr; exact hA h h0 h1 z
    _ = _ := by rw [← ENNReal.ofReal_mul h4]; congr 1; ring

theorem Tame.comp {h₀ : ℝ} {a b : ℝ → Kernel (E × E) (E × E)} (ha : Tame V h₀ a) (hb : Tame V h₀ b)
    (mV : Measurable V) : Tame V h₀ fun h => b h ∘ₖ a h := fun θ hθ => by
  obtain ⟨η, A, η0, A0, hA⟩ := ha θ hθ
  obtain ⟨η', B, η'0, B0, hB⟩ := hb η η0
  refine ⟨η', B * A, η'0, by positivity, fun h h0 h1 z => ?_⟩
  rw [Kernel.lintegral_comp _ _ _ (by fun_prop)]
  calc _ ≤ ∫⁻ y, ENNReal.ofReal B * ENNReal.ofReal (exp (η * V y)) ∂a h z := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul B0]; exact hB h h0 h1 y
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (A * exp (θ * V z)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr; exact hA h h0 h1 z
    _ = _ := by rw [← ENNReal.ofReal_mul B0]; congr 1; ring

/-- **Expansions compose**: first `a`, then `b`. -/
theorem Expands.comp {Γ : Set E} {h₀ : ℝ} (hh : h₀ ≤ 1) {a b : ℝ → Kernel (E × E) (E × E)}
    [∀ h, IsMarkovKernel (a h)] [∀ h, IsMarkovKernel (b h)]
    {a₁ a₂ a₃ b₁ b₂ b₃ : (E × E → ℝ) → E × E → ℝ} (mV : Measurable V)
    (ha : Expands V Γ h₀ a a₁ a₂ a₃) (hb : Expands V Γ h₀ b b₁ b₂ b₃) :
    Expands V Γ h₀ (fun h => b h ∘ₖ a h) (fun φ z => a₁ φ z + b₁ φ z)
      (fun φ z => a₂ φ z + a₁ (b₁ φ) z + b₂ φ z)
      (fun φ z => a₃ φ z + a₂ (b₁ φ) z + a₁ (b₂ φ) z + b₃ φ z) := by
  have addT : ∀ {f g : E × E → ℝ}, Test V Γ f → Test V Γ g → Test V Γ fun z => f z + g z :=
    fun hf hg => ⟨hf.1.add hg.1, fun c hc z => by simp only [hf.2 c hc z, hg.2 c hc z]⟩
  refine ⟨ha.tame.comp hb.tame mV, fun φ hφ => addT (ha.test₁ φ hφ) (hb.test₁ φ hφ),
    fun φ hφ => addT (addT (ha.test₂ φ hφ) (ha.test₁ _ (hb.test₁ φ hφ))) (hb.test₂ φ hφ),
    fun φ hφ => addT (addT (addT (ha.test₃ φ hφ) (ha.test₂ _ (hb.test₁ φ hφ)))
      (ha.test₁ _ (hb.test₂ φ hφ))) (hb.test₃ φ hφ), fun φ hφ => ?_⟩
  have t1 := hb.test₁ φ hφ
  have t2 := hb.test₂ φ hφ
  have t3 := hb.test₃ φ hφ
  let R : ℝ → E × E → ℝ := fun h z =>
    act (b h) φ z - (φ z + h * b₁ φ z + h ^ 2 * b₂ φ z + h ^ 3 * b₃ φ z)
  have r0 := (hb.rem φ hφ).act ha.tame mV
  have r1 := ha.rem φ hφ
  have r2 := ha.rem _ t1
  have r3 := ha.rem _ t2
  have r4 := ha.rem _ t3
  have scale : ∀ {f : ℝ → E × E → ℝ} (j : ℕ), Rem4 V h₀ f → Rem4 V h₀ fun h z => h ^ j * f h z :=
    fun {f} j hf => hf.mono fun h h0 h1 z => by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0.le (h1.trans hh))
  have s := fun {f : E × E → ℝ} (hf : Test V Γ f) => hf.1.slow'
  have tail := ((((((Rem4.of_slow (s (ha.test₃ _ t1)) 4 le_rfl hh).add
    (Rem4.of_slow (s (ha.test₂ _ t2)) 4 le_rfl hh)).add
    (Rem4.of_slow (s (ha.test₃ _ t2)) 5 (by norm_num) hh)).add
    (Rem4.of_slow (s (ha.test₁ _ t3)) 4 le_rfl hh)).add
    (Rem4.of_slow (s (ha.test₂ _ t3)) 5 (by norm_num) hh)).add
    (Rem4.of_slow (s (ha.test₃ _ t3)) 6 (by norm_num) hh))
  refine ((((r0.add r1).add (scale 1 r2)).add (scale 2 r3)).add (scale 3 r4)).add tail |>.mono
    fun h h0 h1 z => le_of_eq (congrArg _ ?_)
  have int : ∀ {f : E × E → ℝ}, Test V Γ f → ∀ z, Integrable f (a h z) := fun hf z =>
    slow_integrable ha.tame hf.1.1.continuous.measurable mV (s hf) h0 h1 z
  have mact : Measurable (act (b h) φ) :=
    (hφ.1.1.continuous.stronglyMeasurable.integral_kernel (κ := b h)).measurable
  have iR : Integrable (R h) (a h z) := by
    obtain ⟨η, A, η0, A0, hA⟩ := ha.tame 1 one_pos
    obtain ⟨B, B0, hB⟩ := hb.rem φ hφ η η0
    have i : Integrable (fun y => exp (η * V y)) (a h z) :=
      ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun o => (exp_pos _).le)).mpr
        ((hA h h0 h1 z).trans_lt ENNReal.ofReal_lt_top)⟩
    refine (i.const_mul (B * h ^ 4)).mono' ?_ (.of_forall fun y => hB h h0 h1 y)
    exact (mact.sub (((hφ.1.1.continuous.measurable.add (t1.1.1.continuous.measurable.const_mul _)).add
      (t2.1.1.continuous.measurable.const_mul _)).add
        (t3.1.1.continuous.measurable.const_mul _))).aestronglyMeasurable
  have iφ : Integrable φ ((b h ∘ₖ a h) z) := slow_integrable (ha.tame.comp hb.tame mV)
    hφ.1.1.continuous.measurable mV (s hφ) h0 h1 z
  have e1 : act (b h ∘ₖ a h) φ z = act (a h) (act (b h) φ) z := Kernel.integral_comp iφ
  have e2 : act (a h) (act (b h) φ) z = act (a h) (R h) z + (act (a h) φ z + h * act (a h) (b₁ φ) z +
      h ^ 2 * act (a h) (b₂ φ) z + h ^ 3 * act (a h) (b₃ φ) z) := by
    have i1 := (int hφ z).add ((int t1 z).const_mul h)
    have i2 := i1.add ((int t2 z).const_mul (h ^ 2))
    have i3 := i2.add ((int t3 z).const_mul (h ^ 3))
    have e : act (b h) φ = fun y => R h y + (φ y + h * b₁ φ y + h ^ 2 * b₂ φ y + h ^ 3 * b₃ φ y) := by
      funext y; simp only [R]; ring
    have e' : act (a h) (act (b h) φ) z = ∫ y, act (b h) φ y ∂a h z := rfl
    rw [e', e]
    simp only [act]
    refine (integral_add iR i3).trans (congrArg _ ?_)
    refine (integral_add i2 ((int t3 z).const_mul (h ^ 3))).trans ?_
    rw [integral_const_mul]
    refine congrArg (· + _) ?_
    refine (integral_add i1 ((int t2 z).const_mul (h ^ 2))).trans ?_
    rw [integral_const_mul]
    refine congrArg (· + _) ?_
    refine (integral_add (int hφ z) ((int t1 z).const_mul h)).trans ?_
    rw [integral_const_mul]
  simp only [e1, e2, R]
  ring

end kernels

end RTS.StepExpansion
