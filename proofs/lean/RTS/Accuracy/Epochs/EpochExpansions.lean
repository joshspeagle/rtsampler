import RTS.Accuracy.Epochs.FixedBatchStep
import RTS.Accuracy.Epochs.WordsOfKernels

/-!
# Expansions of an epoch in the step size (paper: `thm:epochs`)

The step with a given batch has an expansion to third order (`step_expands`). Expansions of words are the products of the
expansions of the letters (`word_expands`), those of a random word are the means (`mix_expands`). `rescale` passes from the
step size to the length of an epoch.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoExp

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep ChainStep StationaryLaw GrowKernel EpoStep EpoWord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E} {β Ω : Type*} {Cv : ℝ}
  {s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R γ : ℝ}

/-- The coefficients of the identity. -/
def zF : Tri E := (fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)

/-- The coefficients of a word. -/
def wF (T : β → Tri E) : List β → Tri E
  | [] => zF
  | b :: w => trF (T b) (wF T w)

/-- The means of coefficients. -/
noncomputable def sF [Fintype Ω] (p : Ω → ℝ) (T : Ω → Tri E) : Tri E :=
  (fun φ z => ∑ ω, p ω * (T ω).1 φ z, fun φ z => ∑ ω, p ω * (T ω).2.1 φ z, fun φ z => ∑ ω, p ω * (T ω).2.2 φ z)

section kernels
variable [MeasurableSpace E]

/-- The kernels `k` have the expansion with the coefficients `T`. -/
def Ex (V : E × E → ℝ) (Γ : Set E) (h₀ : ℝ) (k : ℝ → Kernel (E × E) (E × E)) (T : Tri E) : Prop :=
  Expands V Γ h₀ k T.1 T.2.1 T.2.2

variable [BorelSpace E] [FiniteDimensional ℝ E]

section step
variable [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- The coefficients of the step with the batch `b`. -/
noncomputable def TF (s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (γ : ℝ) (b : β) : Tri E :=
  palF (tO γ) tA (tK s n S (dirac b))

theorem kick_expands (Q : Quad V Cv) (hh : h₀ ≤ 1) (H : Reg V Γ s n S Kh h₀ R) (b : β) :
    Ex V Γ h₀ (kK s n (dirac b) Kh) (tK s n S (dirac b)) :=
  curve_expands Q.nonneg Q.cont.measurable Q.C0 Q.slow (H.fields Q) (fun h => GrowKernel.kF_meas (H.msr h)) hh
    fun h h0 h1 z b => by
    have e := kF_err s n S Kh h z b
    have R0 := H.R0
    have C0 := Q.C0
    have v := Q.nonneg z
    rw [e, norm_up]
    calc _ ≤ (R * h ^ 4 * ‖z.2‖) ^ 2 := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact H.damp h h0 h1 b z.1)
      _ = (h ^ 4) ^ 2 * (R ^ 2 * ‖z.2‖ ^ 2) := by ring
      _ ≤ (h ^ 4) ^ 2 * (R ^ 2 * (Cv * (1 + V z))) := by gcongr; exact Q.vel z
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * R + 2 * R ^ 2) (by linarith : 0 ≤ 1 + V z)]

/-- **The step with the batch `b`.** -/
theorem step_expands (Q : Quad V Cv) (g : 0 < γ) (hh : h₀ ≤ 1) (H : Reg V Γ s n S Kh h₀ R) (b : β) :
    Ex V Γ h₀ (fun h => Qk s n (dirac b) Kh γ h) (TF s n S γ b) := by
  have mV := Q.cont.measurable
  have i1 : ∀ h, IsMarkovKernel (drK E h) := fun h => rk_markov (drF_meas h)
  have i2 : ∀ h, IsMarkovKernel (kK s n (dirac b) Kh h) := fun h => rk_markov (GrowKernel.kF_meas (H.msr h))
  have eO := refresh_expands Q (half_pos g) Γ (h₀ := h₀)
  have eA := dr_expands (Γ := Γ) Q hh
  have eK := kick_expands Q hh H b
  exact (((eO.comp hh mV eA).comp hh mV eK).comp hh mV eA).comp hh mV eO

/-- The step without the first half refresh keeps slow growth. -/
theorem start_tame (Q : Quad V Cv) (g : 0 < γ) (hh : h₀ ≤ 1) (H : Reg V Γ s n S Kh h₀ R) (b : β) :
    Tame V h₀ fun h => refresh E (γ / 2) h ∘ₖ Mk s n (dirac b) Kh h := by
  have mV := Q.cont.measurable
  have eO := refresh_expands Q (half_pos g) Γ (h₀ := h₀)
  have eA := dr_expands (Γ := Γ) Q hh
  exact ((eA.tame.comp (kick_expands Q hh H b).tame mV).comp eA.tame mV).comp eO.tame mV

end step

theorem id_expands (V0 : ∀ z, 0 ≤ V z) (mV : Measurable V) : Ex V Γ h₀ (fun _ => Kernel.id) zF := by
  have t : ∀ φ, Test V Γ φ → Test V Γ fun _ => (0 : ℝ) := fun _ _ => ⟨SC.const V0 0, fun _ _ _ => rfl⟩
  refine ⟨fun θ hθ => ⟨θ, 1, hθ, zero_le_one, fun h _ _ z => ?_⟩, t, t, t, fun φ hφ θ _ => ⟨0, le_rfl, fun h _ _ z => ?_⟩⟩
  · rw [Kernel.id_apply, lintegral_dirac' _ (by fun_prop), one_mul]
  · simp only [act, Kernel.id_apply, zF]
    rw [integral_dirac' _ _ hφ.1.1.continuous.stronglyMeasurable]; simp

/-- **Words.** -/
theorem word_expands (hh : h₀ ≤ 1) (V0 : ∀ z, 0 ≤ V z) (mV : Measurable V) {k : ℝ → β → Kernel (E × E) (E × E)}
    (mk : ∀ h b, IsMarkovKernel (k h b)) {T : β → Tri E} (he : ∀ b, Ex V Γ h₀ (fun h => k h b) (T b)) (w : List β) :
    Ex V Γ h₀ (fun h => wk (k h) w) (wF T w) := by
  induction w with
  | nil => exact id_expands V0 mV
  | cons b w ih =>
    have := fun h => mk h b
    have := fun h => wk_markov (mk h) w
    exact Expands.comp hh mV (he b) ih

section mixture
variable [Fintype Ω] {p : Ω → ℝ}

theorem mix_tame (hp : Wt p) (V0 : ∀ z, 0 ≤ V z) {k : ℝ → Ω → Kernel (E × E) (E × E)}
    (ht : ∀ ω, Tame V h₀ fun h => k h ω) : Tame V h₀ fun h => mx p (k h) := fun θ hθ => by
  obtain ⟨ω₀, -⟩ := hp.pos
  have : Nonempty Ω := ⟨ω₀⟩
  choose η A η0 A0 hA using fun ω => ht ω θ hθ
  obtain ⟨ω₁, h₁⟩ := Finite.exists_min η
  refine ⟨η ω₁, ∑ ω, p ω * A ω, η0 ω₁, sum_nonneg fun ω _ => mul_nonneg (hp.nn ω) (A0 ω), fun h h0 hh z => ?_⟩
  rw [lint_mx, sum_mul, ENNReal.ofReal_sum_of_nonneg fun ω _ => mul_nonneg (mul_nonneg (hp.nn ω) (A0 ω)) (exp_pos _).le]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_assoc, ENNReal.ofReal_mul (hp.nn ω)]
  gcongr
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)).trans (hA ω h h0 hh z)
  exact mul_le_mul_of_nonneg_right (h₁ ω) (V0 y)

theorem int_mx (hp : Wt p) {k : Ω → Kernel (E × E) (E × E)} {f : E × E → ℝ} {z : E × E} (hf : ∀ ω, Integrable f (k ω z)) :
    act (mx p k) f z = ∑ ω, p ω * act (k ω) f z := by
  rw [act, mx_apply, integral_finsetSum_measure fun ω _ => (hf ω).smul_measure ENNReal.ofReal_ne_top]
  exact sum_congr rfl fun ω _ => by rw [integral_smul_measure, ENNReal.toReal_ofReal (hp.nn ω)]; rfl

/-- **Random words.** -/
theorem mix_expands (hp : Wt p) (V0 : ∀ z, 0 ≤ V z) (mV : Measurable V) {k : ℝ → Ω → Kernel (E × E) (E × E)}
    {T : Ω → Tri E} (he : ∀ ω, Ex V Γ h₀ (fun h => k h ω) (T ω)) : Ex V Γ h₀ (fun h => mx p (k h)) (sF p T) := by
  have t : ∀ f : Ω → E × E → ℝ, (∀ ω, Test V Γ (f ω)) → Test V Γ fun z => ∑ ω, p ω * f ω z := fun f hf =>
    ⟨SC.sum _ V0 fun ω _ => (hf ω).1.smul (p ω), fun g hg z => by simp only [(hf _).2 g hg z]⟩
  refine ⟨mix_tame hp V0 fun ω => (he ω).tame, fun φ hφ => t _ fun ω => (he ω).test₁ φ hφ,
    fun φ hφ => t _ fun ω => (he ω).test₂ φ hφ, fun φ hφ => t _ fun ω => (he ω).test₃ φ hφ, fun φ hφ θ hθ => ?_⟩
  choose A A0 hA using fun ω => (he ω).rem φ hφ θ hθ
  refine ⟨∑ ω, p ω * A ω, sum_nonneg fun ω _ => mul_nonneg (hp.nn ω) (A0 ω), fun h h0 hh z => ?_⟩
  have i : ∀ ω, Integrable φ (k h ω z) := fun ω =>
    slow_integrable (he ω).tame hφ.1.1.continuous.measurable mV hφ.1.slow' h0 hh z
  have e : act (mx p (k h)) φ z - (φ z + h * (sF p T).1 φ z + h ^ 2 * (sF p T).2.1 φ z + h ^ 3 * (sF p T).2.2 φ z) =
      ∑ ω, p ω * (act (k h ω) φ z - (φ z + h * (T ω).1 φ z + h ^ 2 * (T ω).2.1 φ z + h ^ 3 * (T ω).2.2 φ z)) := by
    have o : φ z = ∑ ω, p ω * φ z := by rw [← sum_mul, hp.one, one_mul]
    rw [int_mx hp i]
    conv_lhs => rw [o]
    simp only [sF, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  beta_reduce
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun ω _ => ?_
  rw [abs_mul, abs_of_nonneg (hp.nn ω)]
  calc _ ≤ p ω * (A ω * h ^ 4 * exp (θ * V z)) := mul_le_mul_of_nonneg_left (hA ω h h0 hh z) (hp.nn ω)
    _ = _ := by ring

end mixture

/-- The expansion in another unit for the step size. -/
theorem rescale {c h₁ : ℝ} (c0 : 0 < c) (hc : c * h₁ ≤ h₀) {k : ℝ → Kernel (E × E) (E × E)} {T : Tri E}
    (V0 : ∀ z, 0 ≤ V z) (he : Ex V Γ h₀ k T) :
    Ex V Γ h₁ (fun h => k (c * h)) (fun φ z => c * T.1 φ z, fun φ z => c ^ 2 * T.2.1 φ z, fun φ z => c ^ 3 * T.2.2 φ z) := by
  have t : ∀ (a : ℝ) {f : E × E → ℝ}, Test V Γ f → Test V Γ fun z => a * f z := fun a f hf =>
    ⟨hf.1.smul a, fun g hg z => by simp only [hf.2 g hg z]⟩
  have le : ∀ h, 0 < h → h ≤ h₁ → c * h ≤ h₀ := fun h _ hh => (mul_le_mul_of_nonneg_left hh c0.le).trans hc
  refine ⟨fun θ hθ => ?_, fun φ hφ => t _ (he.test₁ φ hφ), fun φ hφ => t _ (he.test₂ φ hφ),
    fun φ hφ => t _ (he.test₃ φ hφ), fun φ hφ θ hθ => ?_⟩
  · obtain ⟨η, A, η0, A0, hA⟩ := he.tame θ hθ
    exact ⟨η, A, η0, A0, fun h h0 hh z => hA _ (by positivity) (le h h0 hh) z⟩
  · obtain ⟨A, A0, hA⟩ := he.rem φ hφ θ hθ
    refine ⟨A * c ^ 4, by positivity, fun h h0 hh z => ?_⟩
    have := hA (c * h) (by positivity) (le h h0 hh) z
    refine (le_of_eq (congrArg _ ?_)).trans (this.trans (le_of_eq ?_)) <;> ring

end kernels

end RTS.EpoExp
