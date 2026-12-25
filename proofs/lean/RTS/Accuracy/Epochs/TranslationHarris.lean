import RTS.Accuracy.Epochs.WordsOfKernels
import RTS.Directional.MiniBatchBias.MiniBatchOnePoisson

/-!
# One stationary law for a kernel with the translations of the target (paper: `thm:epochs`)

`one_law` is the part of `StationaryLaw.law` that does not depend on the chain: a kernel that respects the translations, that
contracts `exp (θ V)` up to a constant and that has a common part on balls after two steps has exactly one stationary law.
`pal_form` compares the kernel "first `A`, then `O`" with "first `O`, then `A`". `word_drift` and `mix_drift` pass the
contraction from single steps to random words.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoHarris

open StepExpansion StepBias HarrisKernel HarrisLaw ChainDecay StationaryLaw EpoWord
open NfxBias (One)

section drift
variable {X β Ω : Type*} [MeasurableSpace X] {w : X → ℝ}

theorem aff {P : Kernel X X} [IsMarkovKernel P] (mw : Measurable w) (w0 : ∀ z, 0 ≤ w z) {a b A : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (A0 : 0 ≤ A) {z : X} (h : ∫⁻ y, ENNReal.ofReal (w y) ∂P z ≤ ENNReal.ofReal A) :
    ∫⁻ y, ENNReal.ofReal (a * w y + b) ∂P z ≤ ENNReal.ofReal (a * A + b) := by
  have e : ∀ y, ENNReal.ofReal (a * w y + b) = ENNReal.ofReal a * ENNReal.ofReal (w y) + ENNReal.ofReal b := fun y => by
    rw [ENNReal.ofReal_add (mul_nonneg a0 (w0 y)) b0, ENNReal.ofReal_mul a0]
  simp only [e]
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop), lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add (mul_nonneg a0 A0) b0, ENNReal.ofReal_mul a0]
  gcongr

variable {c D : ℝ}

/-- The drift of a word. The contraction of one step is kept, the constants add up. -/
theorem word_drift {P : β → Kernel X X} (mk : ∀ b, IsMarkovKernel (P b)) (mw : Measurable w) (w0 : ∀ z, 0 ≤ w z)
    (c0 : 0 ≤ c) (c1 : c ≤ 1) (D0 : 0 ≤ D)
    (d : ∀ b z, ∫⁻ y, ENNReal.ofReal (w y) ∂P b z ≤ ENNReal.ofReal ((1 - c) * w z + D)) (u : List β) :
    (∀ z, ∫⁻ y, ENNReal.ofReal (w y) ∂wk P u z ≤ ENNReal.ofReal (w z + u.length * D)) ∧
    (u ≠ [] → ∀ z, ∫⁻ y, ENNReal.ofReal (w y) ∂wk P u z ≤ ENNReal.ofReal ((1 - c) * w z + u.length * D)) := by
  have m : Measurable fun y => ENNReal.ofReal (w y) := by fun_prop
  induction u with
  | nil =>
    refine ⟨fun z => ?_, fun h => (h rfl).elim⟩
    rw [wk, Kernel.id_apply, lintegral_dirac' _ m]; simp
  | cons b u ih =>
    have two : ∀ z, ∫⁻ y, ENNReal.ofReal (w y) ∂wk P (b :: u) z ≤
        ENNReal.ofReal ((1 - c) * w z + ((b :: u).length : ℝ) * D) := fun z => by
      have := mk b
      have p : 0 ≤ (1 - c) * w z + D := add_nonneg (mul_nonneg (by linarith) (w0 z)) D0
      rw [lint_cons b u m]
      refine (lintegral_mono ih.1).trans ?_
      have := aff mw w0 zero_le_one (by positivity : 0 ≤ (u.length : ℝ) * D) p (d b z)
      simp only [one_mul] at this
      refine this.trans (le_of_eq (congrArg _ ?_))
      rw [List.length_cons]; push_cast; ring
    refine ⟨fun z => (two z).trans (ENNReal.ofReal_le_ofReal ?_), fun _ => two⟩
    have := mul_nonneg c0 (w0 z)
    linarith

theorem mix_drift [Fintype Ω] {p : Ω → ℝ} (hp : Wt p) {k : Ω → Kernel X X} {A : ℝ} {f : X → ℝ≥0∞} {z : X}
    (h : ∀ ω, ∫⁻ y, f y ∂k ω z ≤ ENNReal.ofReal A) : ∫⁻ y, f y ∂mx p k z ≤ ENNReal.ofReal A := by
  rw [lint_mx]
  calc _ ≤ ∑ ω, ENNReal.ofReal (p ω) * ENNReal.ofReal A := by gcongr with ω _; exact h ω
    _ = _ := by rw [← sum_mul, hp.en, one_mul]

end drift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Γ : Set E} {r : E → E} {V : E × E → ℝ}

/-- The kernel maps functions without the translations to such functions. -/
def Keep (Γ : Set E) (P : Kernel (E × E) (E × E)) : Prop :=
  ∀ f : E × E → ℝ≥0∞, Measurable f → InvE Γ f → InvE Γ fun z => ∫⁻ y, f y ∂P z

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Keep.comp [InnerProductSpace ℝ E] {P Q : Kernel (E × E) (E × E)} (hP : Keep Γ P) (hQ : Keep Γ Q) : Keep Γ (Q ∘ₖ P) :=
  fun f mf hf => by
    simp only [Kernel.lintegral_comp _ _ _ mf]
    exact hP _ mf.lintegral_kernel (hQ f mf hf)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Keep.word [InnerProductSpace ℝ E] {β : Type*} {P : β → Kernel (E × E) (E × E)} (hP : ∀ b, Keep Γ (P b)) (u : List β) :
    Keep Γ (wk P u) := fun _ mf hf => wk_keep (I := InvE Γ) (fun b f mf hf => hP b f mf hf) u mf hf

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Keep.mix [InnerProductSpace ℝ E] {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {k : Ω → Kernel (E × E) (E × E)}
    (hk : ∀ ω, Keep Γ (k ω)) : Keep Γ (mx p k) := fun f mf hf g hg z => by
  simp only [lint_mx]
  exact Finset.sum_congr rfl fun ω _ => congrArg _ (hk ω f mf hf g hg z)

set_option maxHeartbeats 1000000 in
/-- **Exactly one stationary law**, with a bound for its exponential moment. -/
theorem one_law {P : Kernel (E × E) (E × E)} [mk : IsMarkovKernel P] (hr : Red Γ r) (mV : Measurable V) (V0 : ∀ z, 0 ≤ V z)
    (pV : Inv Γ V) (inv : Keep Γ P) {θ c D ρ : ℝ} (θ0 : 0 < θ) (c0 : 0 < c) (c1 : c ≤ 1) (D0 : 0 < D)
    (d1 : ∀ z, ∫⁻ y, ENNReal.ofReal (exp (θ * V y)) ∂P z ≤ ENNReal.ofReal ((1 - c) * exp (θ * V z) + D))
    (ball : ∀ z, exp (θ * V z) ≤ 8 * (D / c) + 1 → ∃ g ∈ Γ, ‖z + (g, 0)‖ ≤ ρ)
    {η : Measure (E × E)} (η0 : η ≠ 0) (sm : ∀ z, ‖z‖ ≤ ρ → η ≤ (P ∘ₖ P) z) :
    One Γ P ∧ ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ P μ →
      ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ ≤ ENNReal.ofReal (D / c) := by
  let w : E × E → ℝ := fun z => exp (θ * V z)
  have mw : Measurable w := by fun_prop
  have w0 : ∀ z, 0 ≤ w z := fun z => (exp_pos _).le
  have q0 : 0 ≤ 1 - c := by linarith
  have iw : InvE Γ fun z => ENNReal.ofReal (w z) := fun g hg z => by simp only [w, pV g hg z]
  have d2 : ∀ z, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (w y) ∂P x ∂P z ≤ ENNReal.ofReal ((1 - c) * w z + 2 * D) := fun z => by
    refine (lintegral_mono d1).trans ((aff mw w0 q0 D0.le (add_nonneg (mul_nonneg q0 (w0 z)) D0.le) (d1 z)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have : (1 - c) * ((1 - c) * w z + D) ≤ (1 - c) * w z + D :=
      mul_le_of_le_one_left (add_nonneg (mul_nonneg q0 (w0 z)) D0.le) (by linarith)
    linarith
  -- the reduced kernel
  have mr := rr_meas hr
  let P' : Kernel (E × E) (E × E) := P.map (rr r)
  have mk' : IsMarkovKernel P' := Kernel.IsMarkovKernel.map _ mr
  have L1 : ∀ {f : E × E → ℝ≥0∞}, Measurable f → ∀ z, ∫⁻ y, f y ∂P' z = ∫⁻ y, f (rr r y) ∂P z := fun {f} mf z => by
    simp only [P']; rw [Kernel.map_apply _ mr, lintegral_map mf mr]
  have L2 : ∀ {f : E × E → ℝ≥0∞}, Measurable f → ∀ z, ∫⁻ y, f y ∂(P' ∘ₖ P') z =
      ∫⁻ x, ∫⁻ y, f (rr r y) ∂P x ∂P z := fun {f} mf z => by
    rw [Kernel.lintegral_comp _ _ _ mf, L1 mf.lintegral_kernel]
    refine lintegral_congr fun x => ?_
    rw [L1 mf]
    exact rr_inv hr (inv _ (mf.comp mr) (inv_rr hr f)) x
  have har : Har (P' ∘ₖ P') w (1 - c) (2 * D) (8 * (D / c) + 1) (η.map (rr r)) := by
    refine ⟨mw, fun z => one_le_exp (mul_nonneg θ0.le (V0 z)), q0, by linarith, by positivity, fun z => ?_, ?_,
      fun z hz => ?_, ?_⟩
    · rw [L2 (by fun_prop)]
      simp only [fun y => rr_inv hr iw y]
      exact d2 z
    · refine le_of_eq ?_
      have : 1 - (1 - c) = c := by ring
      rw [this]; ring
    · obtain ⟨g, hg, hn⟩ := ball z hz
      refine Measure.le_iff.mpr fun B hB => ?_
      rw [Measure.map_apply mr hB]
      refine (sm _ hn _).trans (le_of_eq ?_)
      let f : E × E → ℝ≥0∞ := B.indicator fun _ => 1
      have mf : Measurable f := measurable_const.indicator hB
      have e1 : ((P' ∘ₖ P') z) B = ∫⁻ y, f y ∂(P' ∘ₖ P') z := by
        simp only [f]; rw [lintegral_indicator_const hB, one_mul]
      have e2 : ((P ∘ₖ P) (z + (g, 0))) (rr r ⁻¹' B) = ∫⁻ x, ∫⁻ y, f (rr r y) ∂P x ∂P (z + (g, 0)) := by
        rw [← Kernel.lintegral_comp P P _ (show Measurable fun y => f (rr r y) from mf.comp mr)]
        have : (fun y => f (rr r y)) = (rr r ⁻¹' B).indicator fun _ => 1 := rfl
        rw [this, lintegral_indicator_const (mr hB), one_mul]
      rw [e1, L2 mf]
      refine e2.trans ?_
      have mm : Measurable fun x => ∫⁻ y, f (rr r y) ∂P x := (mf.comp mr).lintegral_kernel
      exact inv _ mm (inv _ (mf.comp mr) (inv_rr hr f)) g hg z
    · intro h
      exact η0 ((Measure.map_eq_zero_iff mr.aemeasurable).mp h)
  obtain ⟨μ₀, p0, s0, u0⟩ := stationary_two har
  -- every stationary law reduces to the same law
  have red : ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ P μ → μ.map (rr r) = μ₀ := fun μ _ hμ => by
    refine u0 _ ⟨by rw [Measure.map_apply mr .univ]; simp⟩ (Measure.ext_of_lintegral _ fun f mf => ?_)
    rw [Measure.lintegral_bind P'.aemeasurable mf.aemeasurable, lintegral_map mf.lintegral_kernel mr, lintegral_map mf mr]
    rw [← hμ (fun y => f (rr r y)) (mf.comp mr) (inv_rr hr f)]
    refine lintegral_congr fun x => ?_
    rw [L1 mf]
    exact rr_inv hr (inv _ (mf.comp mr) (inv_rr hr f)) x
  refine ⟨⟨⟨μ₀, p0, fun f mf hf => ?_⟩, fun μ μ' hμ hμ' sμ sμ' f mf hf => ?_⟩, fun μ hμ sμ => ?_⟩
  · conv_rhs => rw [← s0, Measure.lintegral_bind P'.aemeasurable mf.aemeasurable]
    refine lintegral_congr fun z => ?_
    rw [L1 mf]; exact lintegral_congr fun y => (rr_inv hr hf y).symm
  · have : ∀ μ : Measure (E × E), ∫⁻ z, f z ∂μ = ∫⁻ z, f z ∂μ.map (rr r) := fun μ => by
      rw [lintegral_map mf mr]; exact lintegral_congr fun y => (rr_inv hr hf y).symm
    rw [this μ, this μ', red μ hμ sμ, red μ' hμ' sμ']
  · have := StepDrift.drift_stationary (μ := μ) (G := fun z => ENNReal.ofReal (w z)) (by fun_prop)
      (fun _ => ENNReal.ofReal_ne_top) (q := ENNReal.ofReal (1 - c)) (b := ENNReal.ofReal D)
      (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith))
      ENNReal.ofReal_ne_top fun M => ?_
    · refine this.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ q0, ← ENNReal.ofReal_div_of_pos (by linarith)]
      congr 2; ring
    · rw [← sμ (fun z => min (ENNReal.ofReal (w z)) M) (by fun_prop) fun g hg z => by simp only [iw g hg z]]
      refine lintegral_mono fun z => le_min ?_ ?_
      · refine (lintegral_mono fun y => min_le_left _ _).trans ((d1 z).trans (le_of_eq ?_))
        rw [ENNReal.ofReal_add (mul_nonneg q0 (exp_pos _).le) (by positivity), ENNReal.ofReal_mul q0]
      · refine (lintegral_mono fun y => min_le_right _ _).trans ?_
        rw [lintegral_const, measure_univ, mul_one]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **The palindromic form.** If `μ` is stationary for "first `A`, then `O`", then `A μ` is stationary for "first `O`, then
`A`", and `O` maps it back to `μ`. -/
theorem pal_form {A O : Kernel (E × E) (E × E)} [IsMarkovKernel A] [IsMarkovKernel O] (iA : Keep Γ A)
    {μ : Measure (E × E)} (hμ : Stat Γ (O ∘ₖ A) μ) :
    Stat Γ (A ∘ₖ O) (A ∘ₘ μ) ∧ ∀ f : E × E → ℝ≥0∞, Measurable f → InvE Γ f →
      ∫⁻ z, ∫⁻ y, f y ∂O z ∂(A ∘ₘ μ) = ∫⁻ z, f z ∂μ := by
  have I : ∀ {f : E × E → ℝ≥0∞}, Measurable f → ∫⁻ z, f z ∂(A ∘ₘ μ) = ∫⁻ z, ∫⁻ y, f y ∂A z ∂μ := fun {f} mf =>
    Measure.lintegral_bind A.aemeasurable mf.aemeasurable
  have back : ∀ f : E × E → ℝ≥0∞, Measurable f → InvE Γ f → ∫⁻ z, ∫⁻ y, f y ∂O z ∂(A ∘ₘ μ) = ∫⁻ z, f z ∂μ :=
    fun f mf hf => by
      rw [I mf.lintegral_kernel, ← hμ f mf hf]
      exact lintegral_congr fun z => (Kernel.lintegral_comp _ _ _ mf).symm
  refine ⟨fun f mf hf => ?_, back⟩
  simp only [Kernel.lintegral_comp _ _ _ mf]
  rw [back _ mf.lintegral_kernel (iA f mf hf), I mf]

end RTS.EpoHarris
