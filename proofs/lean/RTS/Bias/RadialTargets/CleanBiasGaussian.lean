import RTS.Bias.RadialTargets.CleanBiasRadial
import RTS.Bias.RadialTargets.KdkStepEnergy
import RTS.Bias.Shadow.ShadowGaussianFourthOrder

/-!
# The bias of the discrete chain without noise for radial targets and the Gaussian (paper: `thm:gauss-clean`)

* `radial_clean`: for a rotation-invariant target of the class `Tame` in dimension `D ≥ 3`, every trajectory length `S > 0`, every weight
  `e^{λ|x|}` and both splittings, the chain with `K` steps of size `h = S/K` has for all large `K` a unique stationary law `μ_h`, the convergence to it
  is geometric with constants that do not depend on `K`, the law is invariant under rotations, and `μ_h f = π f + h² ∫ a f dπ + o(h²)` uniformly over the
  measurable `f` with `|f| ≤ e^{λ|x|}`.
* `tame_L0`, `gauss_clean`: the Gaussian satisfies the hypotheses.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.BiasGauss

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity ShadowGauss BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasSource BiasErgodic
  BiasPot BiasClean BiasRun BiasDrift BiasPath BiasRadial GaussianStart

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- Larger constants. -/
theorem weaken {X : Type*} [MeasurableSpace X] {T : Kernel X X} {V : X → ℝ} {C ρ N C' ρ' N' : ℝ} {μ : Measure X} (V1 : ∀ z, 1 ≤ V z) (E : Erg T V C ρ N μ)
    (hC : C ≤ C') (hρ : ρ ≤ ρ') (h1 : ρ' < 1) (hN : N ≤ N') : Erg T V C' ρ' N' μ := by
  have r0 := E.r0
  have C0 := E.C0
  refine ⟨E.prob, E.stat, E.uniq, E.int, E.mom.trans hN, C0.trans_le hC, r0.trans_le hρ, h1, fun f mf hf n z => (E.dec f mf hf n z).trans ?_⟩
  have := V1 z
  have C1 : 0 ≤ C' := C0.le.trans hC
  gcongr

/-- The kernel of the discrete chain without noise. -/
noncomputable def Tk (L : E → ℝ) (l : List Sub) (S : ℝ) (K : ℕ) : Kernel E E := ker (unif E) (cF L l S K)

section
variable [Nontrivial E]

theorem meas_cF (h : Tame L m b M Γ γ) (l : List Sub) (S : ℝ) (K : ℕ) : Measurable (cF L l S K) := (meas_wend h l S K).1.fst

theorem markov_Tk (h : Tame L m b M Γ γ) (l : List Sub) (S : ℝ) (K : ℕ) : IsMarkovKernel (Tk L l S K) := markov_ker (meas_cF h l S K)

/-- The noisy family without noise is the clean chain. -/
theorem ker_clean (h : Tame L m b M Γ γ) (l : List Sub) (S : ℝ) (K : ℕ) :
    ker ((unif E).prod (noise E K)) (nF (scr L) (fun _ => 0) 1 l S K) = Tk L l S K := by
  have m1 : Measurable (nF (scr L) (fun _ => 0) 1 l S K) := meas_nF h.contScr.continuous.measurable measurable_const 1 l S K
  ext1 x
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_ker m1 hf, Tk, lintegral_ker (meas_cF h l S K) hf]
  simp only [nF_clean]
  exact lint_fst (f := fun u : Dir E => f (cF L l S K (x, u))) (hf.comp ((meas_cF h l S K).comp measurable_prodMk_left))

theorem lev_zero : Lev (fun _ : E => (0 : ℝ)) 0 0 := ⟨measurable_const, fun _ => by simp, fun _ _ => by simp⟩

/-- A scheme that is palindromic, consistent, and has positive steps. -/
structure Scheme (L : E → ℝ) (l : List Sub) : Prop where
  pos : Pos l
  pal : l.reverse = l
  ds : dsum l = 1
  ks : ksum l = 1
  bd : StepBound L l

theorem scheme_DKD (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) : Scheme L (DKD 1) := ⟨pos_DKD, rfl, DKD_sums.1, DKD_sums.2, h.step_DKD hD⟩

theorem scheme_KDK (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) : Scheme L (KDK 1) := ⟨pos_KDK, rfl, KDK_sums.1, KDK_sums.2, h.step_KDK hD⟩

/-- `thm:gauss-clean` for radial targets. -/
theorem radial_clean (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Scheme L l)
    {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Tk L l S K) (wt lam) C ρ M' (μ K) ∧ ∀ g : E ≃ₗᵢ[ℝ] E, (μ K).map g = μ K) ∧ Erg (Pk L S) (wt lam) C ρ M' (pos L) ∧
      Continuous a ∧ (∃ A, ∀ x, |a x| ≤ A * wt lam x) ∧ (∀ x, a x - ∫ y, a y ∂Pk L S x = src L l S x) ∧ ∫ x, a x ∂pos L = 0 ∧
      (∀ x, HasSum (fun n => ∫ y, src L l S y ∂(Pk L S ^ n) x) (a x)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  obtain ⟨q, K₁, C, ρ, M₁, K₀, H⟩ := erg_radial hrot h hD hl.pos hl.pal hl.ds hl.ks S0 le_rfl le_rfl l0 (sb := 0) (Ls := 0)
  obtain ⟨q', K₁', C', ρ', M₂, D, Er⟩ := erg_flow hrot h hD S0 l0
  have H' : ∀ K ≥ K₀, Drift (Tk L l S K) (wt lam) q K₁ ∧ ∃ μ, Erg (Tk L l S K) (wt lam) C ρ M₁ μ ∧ ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ := fun K hK => by
    have := H K hK (fun _ => 0) lev_zero (fun _ _ => rfl) 1 (by norm_num) (by norm_num)
    rwa [ker_clean h l S K] at this
  choose! μ hμ using fun K hK => (H' K hK).2
  obtain ⟨a, a1, a2, a3, a4, a5, a6⟩ := clean_bias h hD2 hl.bd hl.pal hl.ds hl.ks S0 l0 D Er (μ := μ)
    (eventually_atTop.mpr ⟨K₀, fun K hK => (H' K hK).1⟩) (eventually_atTop.mpr ⟨K₀, fun K hK => (hμ K hK).1⟩)
  refine ⟨max C C', max ρ ρ', max M₁ M₂, K₀, μ, a, fun K hK => ⟨weaken (one_le_wt l0.le) (hμ K hK).1 (le_max_left _ _) (le_max_left _ _) (max_lt (hμ K hK).1.r1 Er.r1) (le_max_left _ _),
    (hμ K hK).2⟩, weaken (one_le_wt l0.le) Er (le_max_right _ _) (le_max_right _ _) (max_lt (hμ K₀ le_rfl).1.r1 Er.r1) (le_max_right _ _), a1, a2, a3, a4, a5, a6⟩

end

/-! ### The Gaussian -/

theorem tame_L0 : Tame (L0 : E → ℝ) 1 0 1 0 0 := by
  have hg : ∀ x : E, gradient (L0 : E → ℝ) x = x := fun x => by
    have := congrFun (scr_L0 (E := E)) x
    rwa [scr, neg_inj] at this
  refine ⟨contDiff_L0, one_pos, le_rfl, one_pos, le_rfl, le_rfl, fun x => ?_, fun x => ?_, fun x y _ => ?_, ?_⟩
  · rw [hg, real_inner_self_eq_norm_sq]; linarith
  · rw [Hess_L0]; exact ContinuousLinearMap.norm_id_le
  · rw [Hess_L0, Hess_L0, sub_self, norm_zero]; simp
  · have h1 : ((volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L0 x))) univ = 1 := by rw [withDensity_L0]; exact measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1

theorem pos_L0 : pos (L0 : E → ℝ) = stdGaussian E := withDensity_L0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rot_L0 (g : E ≃ₗᵢ[ℝ] E) (x : E) : L0 (g x) = L0 x := by unfold L0; rw [g.norm_map]

/-- `thm:gauss-clean`: every `S > 0`, both splittings. -/
theorem gauss_clean [Nontrivial E] (hD : 3 ≤ Module.finrank ℝ E) {l : List Sub} (hl : l = DKD 1 ∨ l = KDK 1) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Tk L0 l S K) (wt lam) C ρ M' (μ K) ∧ ∀ g : E ≃ₗᵢ[ℝ] E, (μ K).map g = μ K) ∧ Erg (Pk L0 S) (wt lam) C ρ M' (stdGaussian E) ∧
      Continuous a ∧ (∃ A, ∀ x, |a x| ≤ A * wt lam x) ∧ (∀ x, a x - ∫ y, a y ∂Pk L0 S x = src L0 l S x) ∧ ∫ x, a x ∂stdGaussian E = 0 ∧
      (∀ x, HasSum (fun n => ∫ y, src L0 l S y ∂(Pk L0 S ^ n) x) (a x)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E| ≤ ε * (S / K) ^ 2 := by
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  have hs : Scheme (L0 : E → ℝ) l := by
    rcases hl with rfl | rfl
    · exact scheme_DKD tame_L0 hD2
    · exact scheme_KDK tame_L0 hD2
  have := radial_clean (L := (L0 : E → ℝ)) rot_L0 tame_L0 hD hs S0 l0
  rwa [pos_L0] at this

end RTS.BiasGauss
