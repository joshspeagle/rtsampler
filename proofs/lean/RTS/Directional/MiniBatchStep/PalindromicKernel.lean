import RTS.Directional.MiniBatchStep.PalindromicStepExpansion

/-!
# The palindromic step as a kernel (paper: `thm:minibatch`)
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.SplitStep

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {β : Type*} {Cv : ℝ}

theorem kF_err (s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (Kh : ℝ → β → E → E →L[ℝ] E)
    (h : ℝ) (z : E × E) (b : β) : kF s n Kh h (z, b) - (z + (h • ka s n b z + h ^ 2 • kb S b z)) =
      (0, (Kh h b z.1 - ((1 : E →L[ℝ] E) - (h ^ 2 / 2) • S b z.1)) z.2) := by
  obtain ⟨x, v⟩ := z
  simp only [kF, ka, kb, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_zero, add_zero, sub_self,
    _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  congr 1
  module

section kernels
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype β] [MeasurableSpace β]
  [MeasurableSingletonClass β] {s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E}
  {ν : Measure β} {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R γ : ℝ}

theorem drF_meas (h : ℝ) : Measurable (drF h : (E × E) × Unit → E × E) := by unfold drF; fun_prop

theorem kF_meas (H : Noise V Γ s n S ν Kh h₀ R) (h : ℝ) : Measurable (kF s n Kh h) := by
  have : Measurable fun q : β × (E × E) => kF s n Kh h (q.2, q.1) := by
    refine measurable_from_prod_countable_right fun b => ?_
    have c1 : Continuous fun z : E × E => s z.1 := H.scs.1.continuous
    have c2 : Continuous fun z : E × E => n b z.1 := (H.scn b).1.continuous
    have c3 := H.mK h b
    have : Continuous fun z : E × E => ((z.1, Kh h b z.1 z.2 + h • (s z.1 + n b z.1)) : E × E) :=
      continuous_fst.prodMk (((c3.comp continuous_fst).clm_apply continuous_snd).add ((c1.add c2).const_smul h))
    exact this.measurable
  exact this.comp measurable_swap

/-- Half a drift, and the kick, as kernels. -/
noncomputable def drK (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (h : ℝ) : Kernel (E × E) (E × E) := rk (dirac ()) (drF h)
noncomputable def kK (s : E → E) (n : β → E → E) (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (h : ℝ) :
    Kernel (E × E) (E × E) := rk ν (kF s n Kh h)

/-- The palindromic step. -/
noncomputable def Qk (s : E → E) (n : β → E → E) (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (γ h : ℝ) :
    Kernel (E × E) (E × E) :=
  refresh E (γ / 2) h ∘ₖ (drK E h ∘ₖ (kK s n ν Kh h ∘ₖ (drK E h ∘ₖ refresh E (γ / 2) h)))

/-- The coefficients of the three substeps. -/
noncomputable def tO (γ : ℝ) : Tri E := (gO (γ / 2), fun φ z => (1 / 2 : ℝ) • gO (γ / 2) (gO (γ / 2) φ) z,
  fun φ z => (1 / 6 : ℝ) • gO (γ / 2) (gO (γ / 2) (gO (γ / 2) φ)) z)
noncomputable def tA : Tri E := (q₁ (dirac ()) fun _ : Unit => dr, q₂ (dirac ()) (fun _ : Unit => dr) fun _ _ => 0,
  q₃ (dirac ()) (fun _ : Unit => dr) fun _ _ => 0)
noncomputable def tK (s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (ν : Measure β) : Tri E :=
  (q₁ ν (ka s n), q₂ ν (ka s n) (kb S), q₃ ν (ka s n) (kb S))

theorem dr_expands (Q : Quad V Cv) (hh : h₀ ≤ 1) :
    Expands V Γ h₀ (drK E) (tA (E := E)).1 (tA (E := E)).2.1 (tA (E := E)).2.2 :=
  curve_expands Q.nonneg Q.cont.measurable Q.C0 Q.slow (fields_drift Q) drF_meas hh fun h h0 h1 z b => by
    have : drF h (z, b) - (z + (h • dr z + h ^ 2 • (0 : E × E))) = 0 := by
      refine Prod.ext ?_ ?_
      · change z.1 + (h / 2) • z.2 - (z.1 + (h • (1 / 2 : ℝ) • z.2 + h ^ 2 • (0 : E))) = 0
        module
      · change z.2 - (z.2 + (h • (0 : E) + h ^ 2 • (0 : E))) = 0
        module
    have v := Q.nonneg z
    have w := mul_nonneg Q.C0 (by linarith : 0 ≤ 1 + V z)
    rw [this]
    exact (by simp : ‖(0 : E × E)‖ ^ 2 = 0).le.trans (mul_nonneg (by positivity) w)

theorem kk_expands (Q : Quad V Cv) (hh : h₀ ≤ 1) [IsProbabilityMeasure ν]
    (H : Noise V Γ s n S ν Kh h₀ R) :
    Expands V Γ h₀ (kK s n ν Kh) (tK s n S ν).1 (tK s n S ν).2.1 (tK s n S ν).2.2 :=
  curve_expands Q.nonneg Q.cont.measurable Q.C0 Q.slow (fields_kick Q H) (kF_meas H) hh fun h h0 h1 z b => by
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

theorem Qk_expands (Q : Quad V Cv) (g : 0 < γ) (hh : h₀ ≤ 1) [IsProbabilityMeasure ν]
    (H : Noise V Γ s n S ν Kh h₀ R) :
    (∀ h, IsMarkovKernel (Qk s n ν Kh γ h)) ∧
    Expands V Γ h₀ (Qk s n ν Kh γ) (palF (tO γ) tA (tK s n S ν)).1 (palF (tO γ) tA (tK s n S ν)).2.1
      (palF (tO γ) tA (tK s n S ν)).2.2 := by
  have mV := Q.cont.measurable
  have i1 : ∀ h, IsMarkovKernel (drK E h) := fun h => rk_markov (drF_meas h)
  have i2 : ∀ h, IsMarkovKernel (kK s n ν Kh h) := fun h => rk_markov (kF_meas H h)
  have eO := refresh_expands Q (half_pos g) Γ (h₀ := h₀)
  have eA := dr_expands (Γ := Γ) Q hh
  have eK := kk_expands Q hh H
  refine ⟨fun h => by unfold Qk; infer_instance, ?_⟩
  have c1 := eO.comp hh mV eA
  have c2 := c1.comp hh mV eK
  have c3 := c2.comp hh mV eA
  exact c3.comp hh mV eO

end kernels

end RTS.SplitStep
