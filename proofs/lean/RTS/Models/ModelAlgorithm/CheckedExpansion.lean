import RTS.Models.ModelAlgorithm.CheckedChain
import RTS.Directional.MiniBatchBias.MiniBatchSecondOrder

/-!
# The expansion of the second chain (paper: `thm:models`)

`dr_expands` and `kk_expands` apply `MdlRunReset.reset_expands` to the drift and to the kick. Their composition gives `Qr_expands` and
`Pr_expands`: the palindromic version of the second chain has the coefficients of the palindromic step of the algorithm, the
second chain itself has the generator as its first coefficient, and the remainders are `O(h⁴)` on the whole space.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunExpand

open MdlDefs StepExpansion GaussIBP CurveTaylor RandomStep KineticRefresh RefreshExpansion StepSplitting SplitStep ChainStep StepBias
  StationaryLaw MdlRunVel MdlRunAlg MdlRunLevel MdlRunReset MdlRunRegion MdlRunChain
open ChainGenerator ChainPoisson
open GrowTerm (Alg fld_ka)
open GrowKernel (Msr)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {β : Type*} [Fintype β] [MeasurableSpace β]
  {L M : E → ℝ} {F s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {ν : Measure β} {Kh : ℝ → β → E → E →L[ℝ] E}
  {A : E → ℝ} {κ : ℝ} {l l' : ℝ → ℝ} {z₀ : E × E} {h₀ γ : ℝ}

theorem vel (D : Data L M F s n S ν Kh A κ) : Vel (Nm L) 2 := vel_Nm D.model.smooth.continuous D.model.one

theorem crv_dr (z : E × E) (h : ℝ) (b : Unit) : drF h (z, b) = crv z (dr z) 0 h := by
  refine Prod.ext ?_ ?_
  · simp only [crv, dr, drF, Prod.fst_add, Prod.smul_fst, Prod.fst_zero]; module
  · simp only [crv, dr, drF, Prod.snd_add, Prod.smul_snd, Prod.snd_zero]; module

theorem far_loc (D : Data L M F s n S ν Kh A κ) {ε : ℝ} (X : Lev L M F s n S Kh A l z₀ ε h₀) (a : ∀ h, l h ≤ l' h) (θ : ℝ)
    (hθ : 0 < θ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ z, l' h < Nm M z → 1 ≤ C * h ^ 4 * exp (θ * Nm L z) := by
  obtain ⟨C, C0, hC⟩ := out D X.top 4 hθ
  exact ⟨C, C0, fun h h0 h1 z hz => hC h h0 (h1.trans X.h1) z ((a h).trans_lt hz)⟩

theorem dr_loc (D : Data L M F s n S ν Kh A κ) (X : Lev L M F s n S Kh A l z₀ (1 / 100) h₀) (a : ∀ h, l h ≤ l' h)
    (b : ∀ h, l' h ≤ l h + 2) : Local (Nm L) (Nm M) (fun _ : Unit => dr) (fun _ _ => 0) drF l' z₀ (fun _ => 0) h₀ := by
  refine ⟨far_loc D X a, fun h h0 h1 => (X.start h h0 h1).trans (a h), fun h h0 h1 z _ hz u hu => ?_,
    fun h h0 h1 z _ hz t _ => ?_, fun h h0 h1 z _ hz => ?_⟩
  · exact (drift_loc (X.good h h0 h1) D.model.smooth D.sM (hz.trans (b h)) hu).2
  · rw [crv_dr, sub_self, smul_zero, add_zero]
    exact (drift_loc (X.good h h0 h1) D.model.smooth D.sM (hz.trans (b h)) ⟨h0.le, le_rfl⟩).2
  · rw [crv_dr, sub_self, norm_zero, mul_zero]

theorem kk_loc (D : Data L M F s n S ν Kh A κ) (X : Lev L M F s n S Kh A l z₀ (1 / 100) h₀) (a : ∀ h, l h ≤ l' h)
    (b : ∀ h, l' h ≤ l h + 2) :
    Local (Nm L) (Nm M) (ka s n) (kb S) (kF s n Kh) l' z₀ (fun z => A z.1 ^ 2 * ‖z.2‖) h₀ := by
  have e : ∀ h z b, kF s n Kh h (z, b) - crv z (ka s n b z) (kb S b z) h =
      (0, (Kh h b z.1 - ((1 : E →L[ℝ] E) - (h ^ 2 / 2) • S b z.1)) z.2) := fun h z b => kF_err s n S Kh h z b
  refine ⟨far_loc D X a, fun h h0 h1 => (X.start h h0 h1).trans (a h), fun h h0 h1 z c hz u hu => ?_,
    fun h h0 h1 z c hz t ht => ?_, fun h h0 h1 z c hz => ?_⟩
  · have := kick_loc (X.good h h0 h1) D.A0 (hz.trans (b h)) c hu (t := 0) ⟨le_rfl, zero_le_one⟩ L
    rwa [zero_smul, add_zero] at this
  · rw [e]; exact kick_loc (X.good h h0 h1) D.A0 (hz.trans (b h)) c ⟨h0.le, le_rfl⟩ ht L
  · rw [e, norm_up]; exact kick_err (X.good h h0 h1) (hz.trans (b h)) c

theorem dr_expands (D : Data L M F s n S ν Kh A κ) (X : Lev L M F s n S Kh A l z₀ (1 / 100) h₀) (a : ∀ h, l h ≤ l' h)
    (b : ∀ h, l' h ≤ l h + 2) :
    Expands (Nm L) {0} h₀ (dK M l' z₀) (tA (E := E)).1 (tA (E := E)).2.1 (tA (E := E)).2.2 := by
  have Q := vel D
  refine reset_expands (vel_Nm' D.sM.continuous).measurable (W := posN E) (G := fun _ => 0) Q.nonneg Q.cont.measurable ?_ drF_meas X.h1 (Slow.const Q.nonneg 0)
    (dr_loc D X a b)
  exact ⟨fun _ => (fld_dr (Γ := {0}) Q).sc, fun _ => SC.const Q.nonneg _, fun _ => (fld_dr Q).inv, fun _ _ _ _ => rfl,
    fun _ z => rfl, fun _ z => rfl, fun _ z w hw => by have : w.2 = 0 := hw; simp [dr, this]⟩

variable [MeasurableSingletonClass β] [IsProbabilityMeasure ν]

theorem kk_expands (D : Data L M F s n S ν Kh A κ) (X : Lev L M F s n S Kh A l z₀ (1 / 100) h₀) (a : ∀ h, l h ≤ l' h)
    (b : ∀ h, l' h ≤ l h + 2) :
    Expands (Nm L) {0} h₀ (kR M s n ν Kh l' z₀) (tK s n S ν).1 (tK s n S ν).2.1 (tK s n S ν).2.2 := by
  have Q := vel D
  refine reset_expands (vel_Nm' D.sM.continuous).measurable (W := velN E) Q.nonneg Q.cont.measurable ?_ (fun h => GrowKernel.kF_meas (D.msr h)) X.h1
    ((D.sA.pow Q.nonneg 2).mul (SC_snd Q).slow) (kk_loc D X a b)
  exact ⟨fun b => (fld_ka Q.nonneg D.alg b).sc, fun b => (fld_kb Q D.alg b).sc, fun b => (fld_ka Q.nonneg D.alg b).inv,
    fun b => (fld_kb Q D.alg b).inv, fun _ z => rfl, fun _ z => rfl,
    fun _ z w hw => by have : w.1 = 0 := hw; simp [ka, this]⟩

/-- **Expansion of the palindromic version of the second chain.** -/
theorem Qr_expands (D : Data L M F s n S ν Kh A κ) (X : Lev L M F s n S Kh A l z₀ (1 / 100) h₀) (g : 0 < γ) :
    Expands (Nm L) {0} h₀ (Qr s n ν Kh D.sM.continuous l z₀ γ) (gen s γ) (palF (tO γ) tA (tK s n S ν)).2.1
      (palF (tO γ) tA (tK s n S ν)).2.2 := by
  have Q := vel D
  have cM := D.sM.continuous
  have mV := Q.cont.measurable
  have hh := X.h1
  have i1 : ∀ (l' : ℝ → ℝ) h, IsMarkovKernel (dK M l' z₀ h) := fun l' h => rk_markov (dK_meas cM h (l' h))
  have i2 : ∀ (l' : ℝ → ℝ) h, IsMarkovKernel (kR M s n ν Kh l' z₀ h) := fun l' h => rk_markov (kR_meas D.msr cM h (l' h))
  have eO := refresh_expands Q (half_pos g) {0} (h₀ := h₀)
  have e1 := dr_expands D X (l' := l) (fun _ => le_rfl) fun h => by linarith
  have e2 := kk_expands D X (l' := fun h => l h + 1) (fun h => by linarith) fun h => by linarith
  have e3 := dr_expands D X (l' := fun h => l h + 2) (fun h => by linarith) fun h => le_rfl
  have c := (((eO.comp hh mV e1).comp hh mV e2).comp hh mV e3).comp hh mV eO
  refine expands_ker (MinibatchBias.expands_congr c fun φ hφ => (step_coeffs (γ := γ) Q D.alg ⟨φ, hφ⟩).1) fun h h0 h1 => ?_
  rw [Qr, ← three_eq D X h0 h1]
  simp only [Kernel.comp_assoc]

/-- **Expansion of the second chain.** -/
theorem Pr_expands (D : Data L M F s n S ν Kh A κ) (X : Lev L M F s n S Kh A l z₀ (1 / 100) h₀) (g : 0 < γ) :
    ∃ A₂ A₃, Expands (Nm L) {0} h₀ (Pr s n ν Kh D.sM.continuous l z₀ γ) (gen s γ) A₂ A₃ := by
  have Q := vel D
  have cM := D.sM.continuous
  have mV := Q.cont.measurable
  have hh := X.h1
  have i1 : ∀ (l' : ℝ → ℝ) h, IsMarkovKernel (dK M l' z₀ h) := fun l' h => rk_markov (dK_meas cM h (l' h))
  have i2 : ∀ (l' : ℝ → ℝ) h, IsMarkovKernel (kR M s n ν Kh l' z₀ h) := fun l' h => rk_markov (kR_meas D.msr cM h (l' h))
  have eO := refresh_expands Q g {0} (h₀ := h₀)
  have e1 := dr_expands D X (l' := l) (fun _ => le_rfl) fun h => by linarith
  have e2 := kk_expands D X (l' := fun h => l h + 1) (fun h => by linarith) fun h => by linarith
  have e3 := dr_expands D X (l' := fun h => l h + 2) (fun h => by linarith) fun h => le_rfl
  refine ⟨_, _, expands_ker (MinibatchBias.expands_congr (((e1.comp hh mV e2).comp hh mV e3).comp hh mV eO) fun φ hφ => ?_)
    fun h h0 h1 => ?_⟩
  · rw [← (step_coeffs (γ := γ) Q D.alg ⟨φ, hφ⟩).1]
    funext z
    simp only [palF, trF, tO, gO, smul_eq_mul]
    ring
  · rw [Pr, ← three_eq D X h0 h1]

/-- Slow growth is preserved by half a refresh followed by the restart and the step, and by half a refresh after these. -/
theorem tame (D : Data L M F s n S ν Kh A κ) (X : Lev L M F s n S Kh A l z₀ (1 / 100) h₀) (g : 0 < γ) :
    Tame (Nm L) h₀ fun h => refresh E γ h ∘ₖ Mr s n ν Kh D.sM.continuous l z₀ h := by
  obtain ⟨_, _, X⟩ := Pr_expands (γ := γ) D X g
  exact X.tame

end RTS.MdlRunExpand
