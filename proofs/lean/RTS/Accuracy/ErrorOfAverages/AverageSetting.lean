import RTS.Accuracy.ErrorOfAverages.AverageErrorMoments

/-!
# The setting of the mini-batch theorem along a chain (paper: `thm:averages`)

* `expands_mono`: an expansion of a step for `h ≤ h₀` holds for every smaller bound of the step.
* `stat_chain`: along a chain with a stationary start, means of functions with the symmetry of the target do not change.
* `drift_chain`: along a chain with any start, the exponential moment stays bounded.
* `degenerate`: if `∇_v φ` vanishes, then `L φ` vanishes at velocity zero.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.TavgPack

open StepLyap ChainLyap ChainStep StepSplitting SplitStep KineticRefresh StepExpansion StepBias ChainDecay ChainBounds
  ChainPoisson ChainGenerator Schedules StationaryLaw TargetLaw BiasFormula MinibatchBias DerivNorm MinibatchTheorem
  ExplGrad TavgExpand TavgChain RandomStep CurveTaylor
open CutSharp (BatchP small small_eq small_pK noiseP)
open NfxBias (One Order2 everyS)
open ReversibleChain (Chain)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section general

variable {V : E × E → ℝ} {Γ : Set E} {h₀ h₁ : ℝ} {k : ℝ → Kernel (E × E) (E × E)} {L A₂ A₃ : (E × E → ℝ) → E × E → ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem expands_mono (X : Expands V Γ h₀ k L A₂ A₃) (hh : h₁ ≤ h₀) : Expands V Γ h₁ k L A₂ A₃ where
  tame θ hθ := by
    obtain ⟨η, A, a, b, c⟩ := X.tame θ hθ
    exact ⟨η, A, a, b, fun h h0 h1 z => c h h0 (h1.trans hh) z⟩
  test₁ := X.test₁
  test₂ := X.test₂
  test₃ := X.test₃
  rem φ hφ θ hθ := by
    obtain ⟨A, a, b⟩ := X.rem φ hφ θ hθ
    exact ⟨A, a, fun h h0 h1 z => b h h0 (h1.trans hh) z⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dir_zero {c : E × E} {ψ : E × E → ℝ} (h : ∀ z, ψ z = 0) (z : E × E) : dir c ψ z = 0 := by
  have : ψ = fun _ => 0 := funext h
  subst this
  change fderiv ℝ (fun _ => (0 : ℝ)) z c = 0
  simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- If the velocity gradient of `φ` vanishes, then the generator gives nothing at velocity zero. -/
theorem degenerate {s : E → E} {γ : ℝ} (V0 : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) (h0 : ∀ z, ‖gv φ z‖ ^ 2 = 0) (x : E) :
    gen s γ φ (x, 0) = 0 := by
  have g0 : ∀ z, gv φ z = 0 := fun z => by simpa using h0 z
  have d0 : ∀ z (u : E), fderiv ℝ φ z (0, u) = 0 := fun z u => by rw [← gv_inner, g0, inner_zero_left]
  rw [gen_eq V0 h]
  have a : along (Yg s γ) φ (x, 0) = 0 := by
    change fderiv ℝ φ (x, 0) ((0 : E), s x - γ • (0 : E)) = 0
    exact d0 _ _
  have b : lap φ (x, 0) = 0 := sum_eq_zero fun i _ => dir_zero (fun z => d0 z _) _
  rw [a, b, mul_zero, add_zero]

end general

section along

variable {P : Kernel (E × E) (E × E)} {Γ : Set E} {μ : Measure (E × E)} {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω}
  {ℱ : Filtration ℕ m0} {x : ℕ → Ω → E × E}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **A stationary start**: means of functions with the symmetry do not change along the chain. -/
theorem stat_chain (hP : ∀ f : E × E → ℝ≥0∞, Measurable f → InvE Γ f → InvE Γ fun z => ∫⁻ y, f y ∂P z) (S : Stat Γ P μ)
    (C : Chain Q ℱ P μ x) (j : ℕ) {f : E × E → ℝ≥0∞} (mf : Measurable f) (hf : InvE Γ f) :
    ∫⁻ o, f (x j o) ∂Q = ∫⁻ z, f z ∂μ := by
  induction j generalizing f with
  | zero => rw [← lintegral_map mf (meas C 0), C.start]
  | succ j ih => rw [lint_next C j mf, ih mf.lintegral_kernel (hP f mf hf), S f mf hf]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem stat_int_chain (hP : ∀ f : E × E → ℝ≥0∞, Measurable f → InvE Γ f → InvE Γ fun z => ∫⁻ y, f y ∂P z) (S : Stat Γ P μ)
    (C : Chain Q ℱ P μ x) (j : ℕ) {f : E × E → ℝ} (mf : Measurable f) (hf : Inv Γ f) (i1 : Integrable f μ)
    (i2 : Integrable (fun o => f (x j o)) Q) : ∫ o, f (x j o) ∂Q = ∫ z, f z ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part i1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part i2]
  rw [stat_chain hP S C j (f := fun z => ENNReal.ofReal (f z)) (by fun_prop) fun g hg z => by simp only [hf g hg z],
    stat_chain hP S C j (f := fun z => ENNReal.ofReal (-f z)) (by fun_prop) fun g hg z => by simp only [hf g hg z]]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Any start**: a drift of a nonnegative function bounds its mean along the chain. -/
theorem drift_chain {W : E × E → ℝ} (mW : Measurable W) (W0 : ∀ z, 0 ≤ W z) {c D h : ℝ} (c0 : 0 < c) (D0 : 0 ≤ D) (h0 : 0 < h)
    (ch : c * h ≤ 1) (d : ∀ z, ∫⁻ y, ENNReal.ofReal (W y) ∂P z ≤ ENNReal.ofReal ((1 - c * h) * W z + D * h))
    (C : Chain Q ℱ P μ x) [IsProbabilityMeasure Q] {B : ℝ} (B0 : 0 ≤ B)
    (hB : ∫⁻ z, ENNReal.ofReal (W z) ∂μ ≤ ENNReal.ofReal B) (j : ℕ) :
    ∫⁻ o, ENNReal.ofReal (W (x j o)) ∂Q ≤ ENNReal.ofReal (B + D / c) := by
  have q0 : 0 ≤ 1 - c * h := by linarith
  have mf : Measurable fun z => ENNReal.ofReal (W z) := by fun_prop
  induction j with
  | zero =>
    rw [← lintegral_map mf (meas C 0), C.start]
    exact hB.trans (ENNReal.ofReal_le_ofReal (by linarith [div_nonneg D0 c0.le]))
  | succ j ih =>
    rw [lint_next C j mf]
    refine (lintegral_mono fun o => d (x j o)).trans ?_
    have e : ∀ o, ENNReal.ofReal ((1 - c * h) * W (x j o) + D * h) =
        ENNReal.ofReal (1 - c * h) * ENNReal.ofReal (W (x j o)) + ENNReal.ofReal (D * h) := fun o => by
      rw [ENNReal.ofReal_add (mul_nonneg q0 (W0 _)) (by positivity), ENNReal.ofReal_mul q0]
    have mj : Measurable fun o => ENNReal.ofReal (W (x j o)) := mf.comp (meas C j)
    simp only [e]
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ mj, lintegral_const, measure_univ, mul_one]
    refine (add_le_add (mul_le_mul_right ih _) le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add (mul_nonneg q0 (by positivity)) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (1 - c * h) * (B + D / c) + D * h = B + D / c - c * h * B := by field_simp; ring
    rw [e]
    have : 0 ≤ c * h * B := by positivity
    linarith

end along

end RTS.TavgPack
