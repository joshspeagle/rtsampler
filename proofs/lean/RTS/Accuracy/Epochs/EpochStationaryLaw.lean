import RTS.Accuracy.Epochs.EpochExpansions
import RTS.Accuracy.Epochs.EpochEnergy
import RTS.Accuracy.Epochs.FixedBatchMinorization
import RTS.Accuracy.Epochs.TranslationHarris

/-!
# The stationary law of the chain of epochs (paper: `thm:epochs`)

An epoch is a random word of batches. The words of different epochs are independent, so the states at the ends of the epochs
are a Markov chain with the kernel `epoch`. `law` gives for every small step size exactly one stationary law, for any law of
the words. The errors of the batches need no mean zero for this. The palindromic form `epochQ` has half a refresh at both ends
of a step. Its stationary law becomes that of `epoch` by half a refresh, so both have the same positions.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoLaw

open StepLyap ChainLyap StepExpansion StepBias KineticRefresh RefreshExpansion StepSplitting SplitStep ChainStep
  ChainDecay StationaryLaw EpoStep EpoWord EpoExp EpoHarris
open NfxBias (One)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {β Ω : Type*} [Fintype β] [MeasurableSpace β] [Fintype Ω]

/-- **An epoch.** The word `w ω` of batches is drawn with the weight `p ω`, then the steps of the algorithm use its batches
in order. -/
noncomputable def epoch (s : E → E) (n : β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E) (γ : ℝ) (p : Ω → ℝ) (w : Ω → List β)
    (h : ℝ) : Kernel (E × E) (E × E) := mx p fun ω => wk (fun b => Pk s n (dirac b) Kh γ h) (w ω)

/-- The same epoch with half a refresh at both ends of every step. -/
noncomputable def epochQ (s : E → E) (n : β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E) (γ : ℝ) (p : Ω → ℝ) (w : Ω → List β)
    (h : ℝ) : Kernel (E × E) (E × E) := mx p fun ω => wk (fun b => Qk s n (dirac b) Kh γ h) (w ω)

/-- A word without its first half refresh. -/
noncomputable def cut (s : E → E) (n : β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E) (γ h : ℝ) : List β → Kernel (E × E) (E × E)
  | [] => Kernel.id
  | b :: u => wk (fun b => Qk s n (dirac b) Kh γ h) u ∘ₖ (refresh E (γ / 2) h ∘ₖ Mk s n (dirac b) Kh h)

variable [MeasurableSingletonClass β] {V : E × E → ℝ} {Γ : Set E} {s g : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E}
  {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R γ Cv : ℝ} {p : Ω → ℝ} {w : Ω → List β}

omit [Fintype β] [MeasurableSingletonClass β] in
theorem word_P (hγ : 0 < γ) {h : ℝ} (hh : 0 < h) {u : List β} (hu : u ≠ []) :
    wk (fun b => Pk s n (dirac b) Kh γ h) u = refresh E (γ / 2) h ∘ₖ cut s n Kh γ h u := by
  obtain ⟨b, u, rfl⟩ := List.exists_cons_of_ne_nil hu
  have e : Pk s n (dirac b) Kh γ h = refresh E (γ / 2) h ∘ₖ (refresh E (γ / 2) h ∘ₖ Mk s n (dirac b) Kh h) := by
    rw [← Kernel.comp_assoc, half hγ hh]; rfl
  have sw := wk_swap (P := fun b => Pk s n (dirac b) Kh γ h) (Q := fun b => Qk s n (dirac b) Kh γ h)
    (O := refresh E (γ / 2) h) (fun b => swap hγ hh b) u
  rw [wk, cut, e, ← Kernel.comp_assoc, sw, Kernel.comp_assoc]

omit [Fintype β] [MeasurableSingletonClass β] in
theorem word_Q (h : ℝ) {u : List β} (hu : u ≠ []) :
    wk (fun b => Qk s n (dirac b) Kh γ h) u = cut s n Kh γ h u ∘ₖ refresh E (γ / 2) h := by
  obtain ⟨b, u, rfl⟩ := List.exists_cons_of_ne_nil hu
  rw [wk, cut, Qk_eq]
  exact (Kernel.comp_assoc _ _ _).symm

section markov
variable (N : Reg V Γ s n S Kh h₀ R)
include N

theorem Pb_markov (h : ℝ) (b : β) : IsMarkovKernel (Pk s n (dirac b) Kh γ h) := GrowKernel.Pk_markov (N.msr h) γ
theorem Qb_markov (h : ℝ) (b : β) : IsMarkovKernel (Qk s n (dirac b) Kh γ h) := GrowKernel.Qk_markov (N.msr h) γ

theorem cut_markov (h : ℝ) (u : List β) : IsMarkovKernel (cut s n Kh γ h u) := by
  cases u with
  | nil => unfold cut; infer_instance
  | cons b u =>
    have := wk_markov (Qb_markov (γ := γ) N h) u
    have : IsMarkovKernel (Mk s n (dirac b) Kh h) := GrowKernel.Mk_markov (N.msr h)
    unfold cut; infer_instance

theorem epoch_markov (hp : Wt p) (h : ℝ) : IsMarkovKernel (epoch s n Kh γ p w h) :=
  mx_markov hp fun ω => wk_markov (Pb_markov N h) (w ω)

theorem epochQ_markov (hp : Wt p) (h : ℝ) : IsMarkovKernel (epochQ s n Kh γ p w h) :=
  mx_markov hp fun ω => wk_markov (Qb_markov N h) (w ω)

theorem cut_keep {h : ℝ} (pK : ∀ b, ∀ g ∈ Γ, ∀ x, Kh h b (x + g) = Kh h b x) (u : List β) :
    Keep Γ (cut s n Kh γ h u) := by
  have kO : Keep Γ (refresh E (γ / 2) h) := fun f mf hf => inv_O (γ / 2) h mf hf
  have kM : ∀ b, Keep Γ (Mk s n (dirac b) Kh h) := fun b f mf hf => inv_Mb N pK b mf hf
  have kQ : ∀ b, Keep Γ (Qk s n (dirac b) Kh γ h) := fun b => by rw [Qk_eq]; exact kO.comp ((kM b).comp kO)
  cases u with
  | nil => exact Keep.word kQ []
  | cons b u => exact ((kM b).comp kO).comp (Keep.word kQ u)

theorem cut_tame (Q : Quad V Cv) (hγ : 0 < γ) (hh : h₀ ≤ 1) (u : List β) : Tame V h₀ fun h => cut s n Kh γ h u := by
  have mV := Q.cont.measurable
  cases u with
  | nil => exact (id_expands (Γ := Γ) Q.nonneg mV).tame
  | cons b u =>
    exact (start_tame Q hγ hh N b).comp
      (word_expands hh Q.nonneg mV (fun h b => Qb_markov (γ := γ) N h b) (fun b => step_expands Q hγ hh N b) u).tame mV

end markov

/-- **Two epochs have a common part** over all starts in a ball. -/
theorem small_set (N : Reg V Γ s n S Kh h₀ R) {l : ℝ} (Li : Lip s n Kh h₀ R l) (h00 : 0 < h₀) (hγ : 0 < γ) (hp : Wt p)
    (hw : ∀ ω, w ω ≠ []) (ρ : ℝ) (ρ0 : 0 ≤ ρ) : ∃ h₁, 0 < h₁ ∧ h₁ ≤ h₀ ∧ ∀ h, 0 < h → h ≤ h₁ → ∃ η : Measure (E × E), η ≠ 0 ∧
      ∀ z : E × E, ‖z‖ ≤ ρ → η ≤ (epoch s n Kh γ p w h ∘ₖ epoch s n Kh γ p w h) z := by
  obtain ⟨ω, pω⟩ := hp.pos
  obtain ⟨b, u, hu⟩ := List.exists_cons_of_ne_nil (hw ω)
  obtain ⟨c, v, hv⟩ : ∃ c v, u ++ b :: u = c :: v := List.exists_cons_of_ne_nil (by simp)
  obtain ⟨h₁, h10, h11, F⟩ := EpoMinor.minor N Li h00 hγ b c ρ ρ0
  refine ⟨h₁, h10, h11, fun h h0 hh => ?_⟩
  obtain ⟨η, η0, hη⟩ := F h h0 hh
  let P : β → Kernel (E × E) (E × E) := fun b => Pk s n (dirac b) Kh γ h
  have mk : IsMarkovKernel (wk P v) := wk_markov (Pb_markov N h) v
  have q0 : ENNReal.ofReal (p ω) ≠ 0 := by simpa using pω
  refine ⟨(ENNReal.ofReal (p ω) * ENNReal.ofReal (p ω)) • (wk P v ∘ₘ η), fun hz => ?_, fun z hz => ?_⟩
  · have := congrArg (fun μ : Measure (E × E) => μ Set.univ) hz
    beta_reduce at this
    rw [Measure.smul_apply, smul_eq_mul, Measure.bind_apply .univ (wk P v).aemeasurable, Measure.coe_zero, Pi.zero_apply] at this
    simp only [measure_univ, lintegral_one] at this
    exact mul_ne_zero (mul_ne_zero q0 q0) (fun h => η0 (Measure.measure_univ_eq_zero.mp h)) this
  · refine le_trans ?_ (two_le (p := p) (k := fun ω => wk P (w ω)) ω z)
    have e : wk P (w ω) ∘ₖ wk P (w ω) = wk P v ∘ₖ (P c ∘ₖ P b) := by
      rw [← wk_append, hu, List.cons_append, hv, wk, wk, Kernel.comp_assoc]
    rw [e]
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, Measure.bind_apply hA (wk P v).aemeasurable,
      Kernel.comp_apply' _ _ _ hA]
    gcongr
    exact hη z hz

variable {W : E → ℝ} {a κ K L C : ℝ} {r : E → E}

set_option maxHeartbeats 1000000 in
/-- **The stationary law of the chain of epochs**: existence, uniqueness, moments and the palindromic form, for any law of the
words of batches. -/
theorem law (H : Conf s g W γ a κ K L C) (N : Reg (Vq a W) Γ s n S Kh h₀ R) (h00 : 0 < h₀) (h01 : h₀ ≤ 1) {l : ℝ}
    (Li : Lip s n Kh h₀ R l) (hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖)
    (pK : ∀ h b, ∀ g ∈ Γ, ∀ x, Kh h b (x + g) = Kh h b x) (pV : Inv Γ (Vq a W)) (rec : Rec Γ (Vq a W))
    (hr : Red Γ r) (hp : Wt p) (hw : ∀ ω, w ω ≠ []) :
    ∃ h₁ θ B : ℝ, 0 < h₁ ∧ h₁ ≤ h₀ ∧ 0 < θ ∧ 0 ≤ B ∧ ∀ h, 0 < h → h ≤ h₁ →
      One Γ (epoch s n Kh γ p w h) ∧
      ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (epoch s n Kh γ p w h) μ →
        ∃ μ' : Measure (E × E), IsProbabilityMeasure μ' ∧ Stat Γ (epochQ s n Kh γ p w h) μ' ∧
          ∫⁻ z, ENNReal.ofReal (exp (θ * Vq a W z)) ∂μ ≤ ENNReal.ofReal B ∧
          ∫⁻ z, ENNReal.ofReal (exp (θ * Vq a W z)) ∂μ' ≤ ENNReal.ofReal B ∧
          ∀ f : E × E → ℝ≥0∞, Measurable f → InvE Γ f →
            ∫⁻ z, ∫⁻ y, f y ∂refresh E (γ / 2) h z ∂μ' = ∫⁻ z, f z ∂μ := by
  have hγ := H.γ0
  have V0 := Vq_nonneg H
  have mV := (Vq_cont H).measurable
  obtain ⟨Cv, Q⟩ := quad H
  obtain ⟨κ', K', θ₀, h₁, κ0, κ1, K0, θ0, h10, h11, h12, F⟩ := EpoDrift.lyap H N h00 Li.l0 hl
  obtain ⟨c, D, c0, c1, D0, ed⟩ := exp_drift κ0 K0 θ0
  -- the constants of an epoch
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ ω, ((w ω).length : ℝ) := ⟨_, rfl⟩
  have lM : ∀ ω, ((w ω).length : ℝ) ≤ M := fun ω => by
    rw [hM]; exact Finset.single_le_sum (f := fun ω => ((w ω).length : ℝ)) (fun _ _ => by positivity) (mem_univ ω)
  have M0 : 0 < M := by
    obtain ⟨ω, -⟩ := hp.pos
    have : 0 < (w ω).length := List.length_pos_iff.mpr (hw ω)
    exact (by exact_mod_cast this : (0 : ℝ) < (w ω).length).trans_le (lM ω)
  -- the exponent for the palindromic form
  obtain ⟨θ', A, θ'0, A0, hA⟩ := mix_tame hp V0 (fun ω => cut_tame N Q hγ h01 (w ω)) θ₀ θ0
  -- the small set
  obtain ⟨Rw, hRw⟩ : ∃ Rw, Rw = 8 * (M * D / c) + 1 := ⟨_, rfl⟩
  have Rw0 : 0 < Rw := by rw [hRw]; positivity
  obtain ⟨ρ, hρ⟩ := rec (max (log Rw / θ₀) (Vq a W (0 : E × E)))
  obtain ⟨h₂, h20, h21, mi⟩ := small_set N Li h00 hγ hp hw (max ρ 0) (le_max_right _ _)
  refine ⟨min h₁ h₂, min θ₀ θ', max (M * D / c) (A * (M * D / c)), by positivity, (min_le_right _ _).trans h21,
    by positivity, by positivity, fun h h0 hh => ?_⟩
  have hh1 := hh.trans (min_le_left _ _)
  have hh2 := hh.trans (min_le_right _ _)
  have h1 := hh1.trans h11
  have mkP := epoch_markov (γ := γ) (w := w) N hp h
  have kP : Keep Γ (epoch s n Kh γ p w h) := Keep.mix fun ω => Keep.word (fun b f mf hf => inv_Pb N (pK h) b mf hf) (w ω)
  have ch : 0 < c * h := by positivity
  have ch1 : c * h ≤ 1 := by nlinarith
  have mw : Measurable fun z : E × E => exp (θ₀ * Vq a W z) := by fun_prop
  have w0 : ∀ z : E × E, 0 ≤ exp (θ₀ * Vq a W z) := fun z => (exp_pos _).le
  have eMD : M * (D * h) / (c * h) = M * D / c := by field_simp
  have dr : ∀ z, ∫⁻ y, ENNReal.ofReal (exp (θ₀ * Vq a W y)) ∂epoch s n Kh γ p w h z ≤
      ENNReal.ofReal ((1 - c * h) * exp (θ₀ * Vq a W z) + M * (D * h)) := fun z => mix_drift hp fun ω => by
    refine ((word_drift (Pb_markov N h) mw w0 ch.le ch1 (by positivity) (fun b z =>
      (F h h0 hh1 θ₀ θ0.le le_rfl b z).trans (ENNReal.ofReal_le_ofReal (ed h h0 h1 _ (V0 z)))) (w ω)).2 (hw ω) z).trans
        (ENNReal.ofReal_le_ofReal ?_)
    gcongr; exact lM ω
  obtain ⟨η, η0, hη⟩ := mi h h0 hh2
  obtain ⟨one, mom⟩ := one_law hr mV V0 pV kP θ0 ch ch1 (by positivity : 0 < M * (D * h)) dr (ρ := max ρ 0) (fun z hz => by
    rw [eMD, ← hRw] at hz
    have Vz : Vq a W z ≤ log Rw / θ₀ := by
      rw [le_div_iff₀ θ0, mul_comm]; exact (le_log_iff_exp_le Rw0).mpr hz
    obtain ⟨g, hg, hn⟩ := hρ 0 z (le_max_right _ _) (Vz.trans (le_max_left _ _))
    rw [sub_zero] at hn
    exact ⟨g, hg, hn.trans (le_max_left _ _)⟩) η0 hη
  rw [eMD] at mom
  refine ⟨one, fun μ hμ sμ => ?_⟩
  -- the palindromic form
  let A' := mx p fun ω => cut s n Kh γ h (w ω)
  have mkA : IsMarkovKernel A' := mx_markov hp fun ω => cut_markov N h (w ω)
  have kA : Keep Γ A' := Keep.mix fun ω => cut_keep N (pK h) (w ω)
  have eP : epoch s n Kh γ p w h = refresh E (γ / 2) h ∘ₖ A' := by
    rw [mx_comp, epoch]; congr 1; funext ω; exact word_P hγ h0 (hw ω)
  have eQ : epochQ s n Kh γ p w h = A' ∘ₖ refresh E (γ / 2) h := by
    rw [comp_mx, epochQ]; congr 1; funext ω; exact word_Q h (hw ω)
  have mo := mom μ hμ sμ
  rw [eP] at sμ
  obtain ⟨sQ, back⟩ := pal_form kA sμ
  refine ⟨A' ∘ₘ μ, inferInstance, by rwa [eQ], ?_, ?_, back⟩
  · refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (V0 z)))).trans (mo.trans ?_)
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · rw [Measure.lintegral_bind A'.aemeasurable (by fun_prop)]
    have t : ∀ z, ∫⁻ y, ENNReal.ofReal (exp (min θ₀ θ' * Vq a W y)) ∂A' z ≤
        ENNReal.ofReal A * ENNReal.ofReal (exp (θ₀ * Vq a W z)) := fun z => by
      rw [← ENNReal.ofReal_mul A0]
      refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)) (hA h h0 (hh1.trans h12) z)
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (V0 y)
    refine (lintegral_mono t).trans ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    refine (mul_le_mul_right mo _).trans ?_
    rw [← ENNReal.ofReal_mul A0]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

end RTS.EpoLaw
