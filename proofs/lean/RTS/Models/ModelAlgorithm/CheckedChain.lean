import RTS.Models.ModelAlgorithm.ResetExpansion
import RTS.Models.ModelAlgorithm.ModelRegion

/-!
# The second chain and its expansion (paper: `thm:models`)

The second chain is the algorithm with a check: it makes the step of the algorithm from every state of the region
`M(x) + |v|² ≤ l h`, and from a fixed state `z₀` otherwise. `Mr` is the kernel of its step without the refresh, `Pr` the kernel of the chain, and `Qr` the palindromic version with
half a refresh before and after the step. `Qr_expands` and `Pr_expands` give their expansions: the coefficients are those of the
algorithm, and the remainder is `O(h⁴)` on the whole space.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunChain

open MdlDefs StepExpansion GaussIBP CurveTaylor RandomStep KineticRefresh RefreshExpansion StepSplitting SplitStep ChainStep
  StationaryLaw MdlRunVel MdlRunAlg MdlRunLevel MdlRunReset MdlRunRegion
open GrowTerm (Alg)
open GrowKernel (Msr)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {β : Type*} [Fintype β] [MeasurableSpace β]
  {L M : E → ℝ} {F s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {ν : Measure β} {Kh : ℝ → β → E → E →L[ℝ] E}
  {A : E → ℝ} {κ : ℝ}

/-- A level for which every step is small on the region, for all steps up to `h₀`. The state `z₀` lies in the region, and the weight
of every state outside is at least eight times that of `z₀`. -/
structure Lev (L M : E → ℝ) (F s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (Kh : ℝ → β → E → E →L[ℝ] E) (A : E → ℝ)
    (l : ℝ → ℝ) (z₀ : E × E) (ε h₀ : ℝ) : Prop where
  h0 : 0 < h₀
  h1 : h₀ ≤ 1
  top : Tendsto (fun h => l h / log (1 / h)) (𝓝[>] 0) atTop
  good : ∀ h, 0 < h → h ≤ h₀ → Good L M F s n S Kh A h (l h) (h ^ (-(1 / 16 : ℝ))) ε
  start : ∀ h, 0 < h → h ≤ h₀ → Nm M z₀ ≤ l h
  big : ∀ h, 0 < h → h ≤ h₀ → ∀ z, l h < Nm M z → 8 * Nm L z₀ ≤ Nm L z

/-- The condition on the level gives `Lev` for every state `z₀` and every `ε > 0`. -/
theorem lev (D : Data L M F s n S ν Kh A κ) {l : ℝ → ℝ} (T : Check L M F s n S A l) (z₀ : E × E) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ h₀, Lev L M F s n S Kh A l z₀ ε h₀ := by
  obtain ⟨c, c1, hc⟩ := D.le_Nm
  obtain ⟨h₀, a, b, k⟩ := interval ((good D T ε0).and (((level_top T.top).eventually_ge_atTop (Nm M z₀)).and
    ((level_top T.top).eventually_ge_atTop (c * (1 + 8 * Nm L z₀)))))
  refine ⟨h₀, a, b, T.top, fun h h0 h1 => (k h h0 h1).1, fun h h0 h1 => (k h h0 h1).2.1, fun h h0 h1 z hz => ?_⟩
  have := le_of_mul_le_mul_left (((k h h0 h1).2.2.trans hz.le).trans (hc z)) (by linarith)
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Lev.mono {l : ℝ → ℝ} {z₀ : E × E} {ε h₀ h₁ : ℝ} (X : Lev L M F s n S Kh A l z₀ ε h₀) (h : 0 < h₁) (hh : h₁ ≤ h₀) :
    Lev L M F s n S Kh A l z₀ ε h₁ :=
  ⟨h, hh.trans X.h1, X.top, fun h h0 h1 => X.good h h0 (h1.trans hh), fun h h0 h1 => X.start h h0 (h1.trans hh),
    fun h h0 h1 => X.big h h0 (h1.trans hh)⟩

omit [FiniteDimensional ℝ E] in
theorem vel_Nm' {L : E → ℝ} (cL : Continuous L) : Continuous (Nm L) := by unfold Nm; fun_prop

/-- Expansions depend on the kernels for small steps only. -/
theorem expands_ker {V : E × E → ℝ} {Γ : Set E} {h₀ : ℝ} {k k' : ℝ → Kernel (E × E) (E × E)}
    {p₁ p₂ p₃ : (E × E → ℝ) → E × E → ℝ} (X : Expands V Γ h₀ k p₁ p₂ p₃) (e : ∀ h, 0 < h → h ≤ h₀ → k h = k' h) :
    Expands V Γ h₀ k' p₁ p₂ p₃ := by
  refine ⟨fun θ hθ => ?_, X.test₁, X.test₂, X.test₃, fun φ hφ θ hθ => ?_⟩
  · obtain ⟨η, A, a, b, c⟩ := X.tame θ hθ
    exact ⟨η, A, a, b, fun h h0 h1 z => by rw [← e h h0 h1]; exact c h h0 h1 z⟩
  · obtain ⟨A, a, b⟩ := X.rem φ hφ θ hθ
    exact ⟨A, a, fun h h0 h1 z => by have := b h h0 h1 z; beta_reduce at this ⊢; rwa [e h h0 h1] at this⟩

section local_steps

variable {h l H : ℝ} (R : Good L M F s n S Kh A h l H (1 / 100))
include R

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype β] [MeasurableSpace β] in
/-- A short drift raises `M(x) + |v|²` and `L(x) + |v|²` by at most one. -/
theorem drift_loc (cL : ContDiff ℝ ∞ L) (cM : ContDiff ℝ ∞ M) {z : E × E} (hz : Nm M z ≤ l + 2) {u : ℝ} (hu : u ∈ Set.Icc 0 h) :
    Nm M (crv z (dr z) 0 u) ≤ Nm M z + 1 ∧ Nm L (crv z (dr z) 0 u) ≤ Nm L z + 1 := by
  have e : crv z (dr z) 0 u = (z.1 + (1 : ℝ) • ((u / 2) • z.2), z.2) := by
    refine Prod.ext ?_ ?_
    · simp only [crv, dr, Prod.fst_add, Prod.smul_fst, Prod.fst_zero]; module
    · simp only [crv, dr, Prod.snd_add, Prod.smul_snd, Prod.snd_zero]; module
  have x2 : M z.1 ≤ l + 2 := le_trans (le_add_of_nonneg_right (sq_nonneg _)) hz
  have H0 : 0 ≤ H := zero_le_one.trans R.H1
  have v := R.bv z (by linarith)
  have p := R.pow (k := 2) (by norm_num)
  obtain ⟨q1, q2⟩ := R.pos cL cM x2 (w := (u / 2) • z.2) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1])]
    calc H * (u / 2 * ‖z.2‖) ≤ H * (h / 2 * H) := by gcongr; exacts [by linarith [R.h0], hu.2]
      _ = h * H ^ 2 / 2 := by ring
      _ < 1 := by linarith) 1 ⟨zero_le_one, le_rfl⟩
  rw [e]
  unfold Nm at hz ⊢
  constructor <;> linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype β] [MeasurableSpace β] in
/-- A small change of the velocity raises `|v|²` by at most one. -/
theorem vel_loc {v w : E} (hv : ‖v‖ ≤ H) (hw : ‖w‖ ≤ 3 * (h * H ^ 2)) : ‖v + w‖ ^ 2 ≤ ‖v‖ ^ 2 + 1 := by
  have H0 : 0 ≤ H := zero_le_one.trans R.H1
  have h0 := R.h0
  have p2 := R.pow (k := 2) (by norm_num)
  have p3 := R.pow (k := 3) (by norm_num)
  have p20 : 0 ≤ h * H ^ 2 := by positivity
  calc _ ≤ (‖v‖ + ‖w‖) ^ 2 := by gcongr; exact norm_add_le _ _
    _ = ‖v‖ ^ 2 + (2 * ‖v‖ * ‖w‖ + ‖w‖ ^ 2) := by ring
    _ ≤ ‖v‖ ^ 2 + (2 * H * (3 * (h * H ^ 2)) + (3 * (h * H ^ 2)) ^ 2) := by gcongr
    _ = ‖v‖ ^ 2 + (6 * (h * H ^ 3) + 9 * (h * H ^ 2) ^ 2) := by ring
    _ ≤ _ := by nlinarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype β] [MeasurableSpace β] in
theorem kick_err {z : E × E} (hz : Nm M z ≤ l + 2) (b : β) :
    ‖(Kh h b z.1 - ((1 : E →L[ℝ] E) - (h ^ 2 / 2) • S b z.1)) z.2‖ ≤ h ^ 4 * (A z.1 ^ 2 * ‖z.2‖) := by
  have x2 : M z.1 ≤ l + 2 := le_trans (le_add_of_nonneg_right (sq_nonneg _)) hz
  calc _ ≤ ‖Kh h b z.1 - ((1 : E →L[ℝ] E) - (h ^ 2 / 2) • S b z.1)‖ * ‖z.2‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ h ^ 4 * A z.1 ^ 2 * ‖z.2‖ := by gcongr; exact R.bK b _ (by linarith)
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype β] [MeasurableSpace β] in
/-- A kick, up to a part of the damping error, raises `|v|²` by at most one and leaves the position unchanged. -/
theorem kick_loc (A0 : ∀ x, 0 ≤ A x) {z : E × E} (hz : Nm M z ≤ l + 2) (b : β) {u : ℝ} (hu : u ∈ Set.Icc 0 h) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (U : E → ℝ) : Nm U (crv z (ka s n b z) (kb S b z) u +
      t • ((0 : E), (Kh h b z.1 - ((1 : E →L[ℝ] E) - (h ^ 2 / 2) • S b z.1)) z.2)) ≤ Nm U z + 1 := by
  obtain ⟨e, he⟩ : ∃ e, e = (Kh h b z.1 - ((1 : E →L[ℝ] E) - (h ^ 2 / 2) • S b z.1)) z.2 := ⟨_, rfl⟩
  have ee := kick_err R hz b
  rw [← he] at ee ⊢
  have eq : crv z (ka s n b z) (kb S b z) u + t • ((0 : E), e) =
      (z.1, z.2 + (u • (s z.1 + n b z.1) - (u ^ 2 / 2) • S b z.1 z.2 + t • e)) := by
    refine Prod.ext ?_ ?_
    · simp only [crv, ka, kb, Prod.fst_add, Prod.smul_fst]; module
    · simp only [crv, ka, kb, Prod.snd_add, Prod.smul_snd]; module
  have x2 : M z.1 ≤ l + 2 := le_trans (le_add_of_nonneg_right (sq_nonneg _)) hz
  have H0 : 0 ≤ H := zero_le_one.trans R.H1
  have h0 := R.h0
  have v := R.bv z (by linarith)
  have w : ‖u • (s z.1 + n b z.1) - (u ^ 2 / 2) • S b z.1 z.2 + t • e‖ ≤ 3 * (h * H ^ 2) := by
    have a1 : ‖u • (s z.1 + n b z.1)‖ ≤ h * (H + H) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact mul_le_mul hu.2 ((norm_add_le _ _).trans (add_le_add (R.bs _ (by linarith)) (R.bn b _ (by linarith))))
        (norm_nonneg _) h0.le
    have a2 : ‖(u ^ 2 / 2) • S b z.1 z.2‖ ≤ h ^ 2 / 2 * (H * H) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul (by have := pow_le_pow_left₀ hu.1 hu.2 2; linarith) ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
        (norm_nonneg _) (by positivity)
      gcongr
      exact R.bS b _ (by linarith)
    have a3 : ‖t • e‖ ≤ h ^ 4 * (H ^ 2 * H) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (ee.trans ?_)
      have := A0 z.1
      gcongr
      exact R.bA _ (by linarith)
    have p := R.pow (k := 1) (by norm_num)
    have h1 := R.h1
    have q0 : 0 ≤ h * H ^ 2 := by positivity
    have q1 : h * H ≤ h * H ^ 2 := by gcongr; exact le_self_pow₀ R.H1 (by norm_num)
    have q2 : h ^ 2 * (H * H) ≤ h * H ^ 2 := by
      calc _ = h * (h * H ^ 2) := by ring
        _ ≤ 1 * (h * H ^ 2) := by gcongr
        _ = _ := one_mul _
    have q3 : h ^ 4 * (H ^ 2 * H) ≤ h * H ^ 2 / 100 := by
      calc _ = h ^ 2 * (h * H ^ 2) * (h * H ^ 1) := by ring
        _ ≤ 1 * (h * H ^ 2) * (1 / 100) := by gcongr; exact pow_le_one₀ h0.le h1
        _ = _ := by ring
    have := norm_add_le (u • (s z.1 + n b z.1) - (u ^ 2 / 2) • S b z.1 z.2) (t • e)
    have := norm_sub_le (u • (s z.1 + n b z.1)) ((u ^ 2 / 2) • S b z.1 z.2)
    linarith
  have := vel_loc R v w
  rw [eq]
  unfold Nm
  linarith

end local_steps

section kernels

variable [MeasurableSingletonClass β]

/-- One step of the algorithm without the refresh, after a restart. -/
noncomputable def Mr (s : E → E) (n : β → E → E) (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (cM : Continuous M) (l : ℝ → ℝ)
    (z₀ : E × E) (h : ℝ) : Kernel (E × E) (E × E) :=
  (Mk s n ν Kh h).comap (restart (Nm M) (l h) z₀) (restart_meas (vel_Nm' cM).measurable (l h) z₀)

/-- **The second chain**: a restart, one step of the algorithm, a refresh of the velocity. -/
noncomputable def Pr (s : E → E) (n : β → E → E) (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (cM : Continuous M) (l : ℝ → ℝ)
    (z₀ : E × E) (γ h : ℝ) : Kernel (E × E) (E × E) := refresh E γ h ∘ₖ Mr s n ν Kh cM l z₀ h

/-- The palindromic version, with half a refresh before and after. -/
noncomputable def Qr (s : E → E) (n : β → E → E) (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (cM : Continuous M) (l : ℝ → ℝ)
    (z₀ : E × E) (γ h : ℝ) : Kernel (E × E) (E × E) := refresh E (γ / 2) h ∘ₖ (Mr s n ν Kh cM l z₀ h ∘ₖ refresh E (γ / 2) h)

variable {l : ℝ → ℝ} {z₀ : E × E} {h₀ γ : ℝ}

omit [Fintype β] in
theorem Mr_apply (cM : Continuous M) (h : ℝ) (z : E × E) :
    Mr s n ν Kh cM l z₀ h z = Mk s n ν Kh h (restart (Nm M) (l h) z₀ z) := by rw [Mr, Kernel.comap_apply]

variable [IsProbabilityMeasure ν]

theorem Mr_markov (H : ∀ h, Msr s n (Kh h)) (cM : Continuous M) (h : ℝ) : IsMarkovKernel (Mr s n ν Kh cM l z₀ h) := by
  have := GrowKernel.Mk_markov (ν := ν) (H h)
  unfold Mr; infer_instance

theorem Pr_markov (H : ∀ h, Msr s n (Kh h)) (cM : Continuous M) (γ h : ℝ) : IsMarkovKernel (Pr s n ν Kh cM l z₀ γ h) := by
  have := Mr_markov (ν := ν) (l := l) (z₀ := z₀) H cM h
  unfold Pr; infer_instance

theorem Qr_markov (H : ∀ h, Msr s n (Kh h)) (cM : Continuous M) (γ h : ℝ) : IsMarkovKernel (Qr s n ν Kh cM l z₀ γ h) := by
  have := Mr_markov (ν := ν) (l := l) (z₀ := z₀) H cM h
  unfold Qr; infer_instance

/-- The step of the second chain on functions. -/
theorem lint_Mr (H : ∀ h, Msr s n (Kh h)) (cM : Continuous M) (h : ℝ) {f : E × E → ℝ≥0∞} (mf : Measurable f) (z : E × E) :
    ∫⁻ y, f y ∂Mr s n ν Kh cM l z₀ h z = ∑ b, f (GG s n Kh h b (restart (Nm M) (l h) z₀ z)) * ν {b} := by
  rw [Mr_apply, GrowKernel.lint_M (H h) mf]

theorem lint_Pr (H : ∀ h, Msr s n (Kh h)) (cM : Continuous M) (γ h : ℝ) {f : E × E → ℝ≥0∞} (mf : Measurable f) (z : E × E) :
    ∫⁻ y, f y ∂Pr s n ν Kh cM l z₀ γ h z =
      ∑ b, (∫⁻ ξ, f (mv (GG s n Kh h b (restart (Nm M) (l h) z₀ z)) (ca γ h) (cs γ h) ξ) ∂stdGaussian E) * ν {b} := by
  rw [Pr, Kernel.lintegral_comp _ _ _ mf, lint_Mr H cM h mf.lintegral_kernel]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lint_O γ h mf]

/-- The three substeps, each after a restart. -/
noncomputable def dK (M : E → ℝ) (l : ℝ → ℝ) (z₀ : E × E) (h : ℝ) : Kernel (E × E) (E × E) :=
  rk (dirac ()) fun p => drF h (restart (Nm M) (l h) z₀ p.1, p.2)
noncomputable def kR (M : E → ℝ) (s : E → E) (n : β → E → E) (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (l : ℝ → ℝ)
    (z₀ : E × E) (h : ℝ) : Kernel (E × E) (E × E) := rk ν fun p => kF s n Kh h (restart (Nm M) (l h) z₀ p.1, p.2)

omit [FiniteDimensional ℝ E] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem dK_meas [FiniteDimensional ℝ E] (cM : Continuous M) (h r : ℝ) :
    Measurable fun p : (E × E) × Unit => drF h (restart (Nm M) r z₀ p.1, p.2) :=
  (drF_meas h).comp (((restart_meas (vel_Nm' cM).measurable r z₀).comp measurable_fst).prodMk measurable_snd)

omit [IsProbabilityMeasure ν] in
theorem kR_meas (H : ∀ h, Msr s n (Kh h)) (cM : Continuous M) (h r : ℝ) :
    Measurable fun p : (E × E) × β => kF s n Kh h (restart (Nm M) r z₀ p.1, p.2) :=
  (GrowKernel.kF_meas (H h)).comp (((restart_meas (vel_Nm' cM).measurable r z₀).comp measurable_fst).prodMk measurable_snd)

/-- For small steps the later restarts do nothing. -/
theorem three_eq (D : Data L M F s n S ν Kh A κ) (X : Lev L M F s n S Kh A l z₀ (1 / 100) h₀) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ h₀) :
    dK M (fun h => l h + 2) z₀ h ∘ₖ (kR M s n ν Kh (fun h => l h + 1) z₀ h ∘ₖ dK M l z₀ h) =
      Mr s n ν Kh D.sM.continuous l z₀ h := by
  have cM := D.sM.continuous
  have R := X.good h h0 h1
  refine Kernel.ext_fun fun z f mf => ?_
  have m1 : Measurable fun y => ∫⁻ x, f x ∂dK M (fun h => l h + 2) z₀ h y := mf.lintegral_kernel
  have m2 : Measurable fun y => ∫⁻ y', ∫⁻ x, f x ∂dK M (fun h => l h + 2) z₀ h y' ∂kR M s n ν Kh (fun h => l h + 1) z₀ h y :=
    m1.lintegral_kernel
  obtain ⟨z', hz'⟩ : ∃ z', z' = restart (Nm M) (l h) z₀ z := ⟨_, rfl⟩
  have b0 : Nm M z' ≤ l h := by rw [hz']; exact restart_le (X.start h h0 h1) z
  have dl : ∀ y, Nm M y ≤ l h + 2 → Nm M (drF h (y, ())) ≤ Nm M y + 1 := fun y hy => by
    have := (drift_loc R D.model.smooth D.sM hy (u := h) ⟨h0.le, le_rfl⟩).1
    have e : crv y (dr y) 0 h = drF h (y, ()) := by
      refine Prod.ext ?_ ?_
      · simp only [crv, dr, drF, Prod.fst_add, Prod.smul_fst, Prod.fst_zero]; module
      · simp only [crv, dr, drF, Prod.snd_add, Prod.smul_snd, Prod.snd_zero]; module
    rwa [e] at this
  rw [Kernel.lintegral_comp _ _ _ mf, Kernel.lintegral_comp _ _ _ m1, lint_Mr D.msr cM h mf, ← hz', dK,
    lint_rk (dK_meas cM h (l h)) m2, lintegral_dirac, ← hz', kR, lint_rk (kR_meas D.msr cM h (l h + 1)) m1, lintegral_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  have b1 := dl z' (by linarith)
  rw [restart_in (by linarith : Nm M (drF h (z', ())) ≤ l h + 1), dK, lint_rk (dK_meas cM h (l h + 2)) mf, lintegral_dirac]
  have b2 := kick_loc R D.A0 (z := drF h (z', ())) (by linarith) b (u := h) ⟨h0.le, le_rfl⟩ (t := 1) ⟨zero_le_one, le_rfl⟩ M
  have e := kF_err s n S Kh h (drF h (z', ())) b
  rw [← e, one_smul] at b2
  change Nm M (_ + (_ - crv _ _ _ h)) ≤ _ at b2
  rw [add_sub_cancel] at b2
  rw [restart_in (by linarith : Nm M (kF s n Kh h (drF h (z', ()), b)) ≤ l h + 2)]
  rfl

end kernels

end RTS.MdlRunChain
