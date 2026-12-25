import RTS.Accuracy.ExplicitBias.NormalMixture
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# The mixture lemma for Lipschitz test functions (paper: `thm:explicit-bias`)

`mol` smooths a bounded test function without increasing its local Lipschitz constant by more than its variation over a small ball. `mix_env`
is the mixture lemma of `NearMix` for a test function with a local Lipschitz constant `W` that has the envelope `V`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff Convolution

namespace RTS.NearMol

open NearGauss NearMix
open RateCut (hs hs_nonneg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {φ : E → ℝ} {B : ℝ} {W V : E → ℝ}

/-- The derivative of a convolution with a smooth kernel of compact support is bounded. -/
theorem conv_bd {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F}
    (hf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) (L : F →L[ℝ] ℝ →L[ℝ] G) (cφ : Continuous φ) (hB : ∀ x, |φ x| ≤ B) :
    (∀ x, HasFDerivAt (f ⋆[L, volume] φ) ((fderiv ℝ f ⋆[L.precompL E, volume] φ) x) x) ∧
      ∃ C, ∀ x, ‖(fderiv ℝ f ⋆[L.precompL E, volume] φ) x‖ ≤ C := by
  have b : ∀ (A : E →L[ℝ] F) (c : ℝ), ‖L.precompL E A c‖ ≤ ‖L‖ * ‖A‖ * |c| := fun A c => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => by
    rw [ContinuousLinearMap.precompL_apply]
    refine (L.le_opNorm₂ _ _).trans ?_
    rw [Real.norm_eq_abs]
    calc _ ≤ ‖L‖ * (‖A‖ * ‖e‖) * |c| := by gcongr; exact A.le_opNorm e
      _ = _ := by ring
  refine ⟨fun x => sf.hasFDerivAt_convolution_left L hf cφ.locallyIntegrable x, ∫ t, ‖L‖ * ‖fderiv ℝ f t‖ * B, fun x => ?_⟩
  have i : Integrable (fun t => ‖fderiv ℝ f t‖) (volume : Measure E) :=
    ((hf.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport (sf.fderiv ℝ)).norm
  rw [convolution_def]
  refine norm_integral_le_of_norm_le ((i.const_mul _).mul_const _) (.of_forall fun t => ?_)
  refine (b _ _).trans ?_
  gcongr
  exact hB _

/-- **Smoothing.** -/
theorem mol (cφ : Continuous φ) (hB : ∀ x, |φ x| ≤ B) (hW : ∀ y z, |φ y - φ z| ≤ ‖y - z‖ * W z) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ ψ : E → ℝ, (∃ Λ₀ Λ₁, Tst ψ Λ₀ Λ₁) ∧ (∀ x, |ψ x| ≤ B) ∧
      (∀ x δ, (∀ y, ‖y - x‖ < ε → |φ y - φ x| ≤ δ) → |ψ x - φ x| ≤ δ) ∧
      ∀ x w, 0 ≤ w → (∀ t : E, ‖t‖ < ε → W (x - t) ≤ w) → ‖fderiv ℝ ψ x‖ ≤ w := by
  let b : ContDiffBump (0 : E) := ⟨ε / 2, ε, by linarith, by linarith⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : E → ℝ, ρ = b.normed volume := ⟨_, rfl⟩
  have r0 : ∀ t, 0 ≤ ρ t := fun t => by rw [hρ]; exact b.nonneg_normed t
  have r1 : ∫ t, ρ t = 1 := by rw [hρ]; exact b.integral_normed
  have rs : HasCompactSupport ρ := by rw [hρ]; exact b.hasCompactSupport_normed
  have rc : ContDiff ℝ 3 ρ := by rw [hρ]; exact b.contDiff_normed (n := 3)
  have rz : ∀ t, ¬ ‖t‖ < ε → ρ t = 0 := fun t ht => by
    have : t ∉ Function.support (b.normed volume) := by
      rw [b.support_normed_eq]; simpa [b] using ht
    rw [hρ]; exact Function.notMem_support.mp this
  have ir : Integrable ρ (volume : Measure E) := rc.continuous.integrable_of_hasCompactSupport rs
  obtain ⟨ψ, hψ⟩ : ∃ ψ : E → ℝ, ψ = ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ := ⟨_, rfl⟩
  have ev : ∀ x, ψ x = ∫ t, ρ t * φ (x - t) := fun x => by rw [hψ, convolution_def]; rfl
  have ii : ∀ x, Integrable (fun t => ρ t * φ (x - t)) (volume : Measure E) := fun x =>
    (ir.mul_const B).mono' (by have := rc.continuous; fun_prop) (.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (r0 t)]; exact mul_le_mul_of_nonneg_left (hB _) (r0 t))
  have cmp : ∀ (g : E → ℝ) (c : ℝ), (∀ t, ‖t‖ < ε → |g t| ≤ c) → Continuous g → |∫ t, ρ t * g t| ≤ c := fun g c hg cg => by
    have h := norm_integral_le_of_norm_le (μ := (volume : Measure E)) (f := fun t => ρ t * g t) (ir.mul_const c) (.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (r0 t)]
      by_cases ht : ‖t‖ < ε
      · exact mul_le_mul_of_nonneg_left (hg t ht) (r0 t)
      · rw [rz t ht, zero_mul, zero_mul])
    rwa [integral_mul_const, r1, one_mul, Real.norm_eq_abs] at h
  obtain ⟨d1, C1, h1⟩ := conv_bd (rc.of_le (by norm_num)) rs (ContinuousLinearMap.lsmul ℝ ℝ) cφ hB
  obtain ⟨d2, C2, h2⟩ := conv_bd ((rc.fderiv_right (m := 2) (by norm_num)).of_le (by norm_num)) (rs.fderiv ℝ)
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL E) cφ hB
  rw [← hψ] at d1
  have f1 : fderiv ℝ ψ = fderiv ℝ ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL E, volume] φ := funext fun x => (d1 x).fderiv
  refine ⟨ψ, ⟨C1, C2, ?_, fun x => by rw [f1]; exact h1 x, fun x => by rw [f1, (d2 x).fderiv]; exact h2 x⟩, fun x => ?_, fun x δ h => ?_,
    fun x w w0 h => ?_⟩
  · rw [hψ]
    exact rs.contDiff_convolution_left _ (rc.of_le (by norm_num)) cφ.locallyIntegrable
  · rw [ev]; exact cmp (fun t => φ (x - t)) B (fun t _ => hB _) (by fun_prop)
  · have e : ψ x - φ x = ∫ t, ρ t * (φ (x - t) - φ x) := by
      have : ∫ t, ρ t * (φ (x - t) - φ x) = (∫ t, ρ t * φ (x - t)) - ∫ t, ρ t * φ x := by
        rw [← integral_sub (ii x) (ir.mul_const _)]; exact integral_congr_ae (.of_forall fun t => by ring)
      rw [this, integral_mul_const, r1, one_mul, ev]
    rw [e]
    exact cmp (fun t => φ (x - t) - φ x) δ (fun t ht => h _ (by simpa using ht)) (by fun_prop)
  · refine HasFDerivAt.le_of_lip' (by rw [f1]; exact d1 x) w0 (.of_forall fun y => ?_)
    have e : ψ y - ψ x = ∫ t, ρ t * (φ (y - t) - φ (x - t)) := by
      rw [ev, ev, ← integral_sub (ii y) (ii x)]; exact integral_congr_ae (.of_forall fun t => by ring)
    rw [e, Real.norm_eq_abs]
    refine cmp (fun t => φ (y - t) - φ (x - t)) _ (fun t ht => (hW _ _).trans ?_) (by fun_prop)
    rw [sub_sub_sub_cancel_right, mul_comm]
    exact mul_le_mul_of_nonneg_right (h t ht) (norm_nonneg _)

variable {β : Type*} [Fintype β] {p : β → ℝ} {Kb Rb : β → E →L[ℝ] E} {a : β → E} {N : E →L[ℝ] E}

/-- **The mixture lemma with an envelope.** `W` is a local Lipschitz constant of `φ` and `V` bounds `W` on small balls. The remainder of
every batch is bounded by `e b` for all smooth functions with a gradient of at most `V`. -/
theorem mix_env (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (P : ∀ b, Rt (Kb b) (Rb b)) (mean : ∑ b, p b • a b = 0)
    (hN : ∀ u, N u = ∑ b, p b • (⟪a b, u⟫ • a b - Rb b (Rb b u))) (cφ : Continuous φ) (hB : ∀ x, |φ x| ≤ B)
    (hW : ∀ y z, |φ y - φ z| ≤ ‖y - z‖ * W z) {ε₀ : ℝ} (e0 : 0 < ε₀) (V0 : ∀ x, 0 ≤ V x) (hV : ∀ x t : E, ‖t‖ ≤ ε₀ → W (x - t) ≤ V x)
    {Gs : ℝ} (Gs0 : 0 ≤ Gs) (iVs : Integrable (fun u => V u ^ 2) (stdGaussian E)) (hGs : ∫ u, V u ^ 2 ∂stdGaussian E ≤ Gs ^ 2) {e : β → ℝ}
    (he : ∀ ψ : E → ℝ, (∃ Λ₀ Λ₁, Tst ψ Λ₀ Λ₁) → (∀ x, ‖fderiv ℝ ψ x‖ ≤ V x) → ∀ b, |Rem ψ (Kb b) (Rb b) (a b)| ≤ e b) :
    |∑ b, p b * ∫ u, φ (Kb b u + a b) ∂stdGaussian E - ∫ u, φ u ∂stdGaussian E| ≤ 1 / 2 * (Gs * √(hs N)) + ∑ b, p b * e b := by
  have ep : ∀ n : ℕ, 0 < ε₀ / (n + 1) := fun n => by positivity
  choose ψ hT hψB hψc hψg using fun n : ℕ => mol cφ hB hW (ep n)
  have g : ∀ n x, ‖fderiv ℝ (ψ n) x‖ ≤ V x := fun n x => hψg n x (V x) (V0 x) fun t ht => hV x t (ht.le.trans (div_le_self e0.le (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)))
  have key : ∀ n, |∑ b, p b * ∫ u, ψ n (Kb b u + a b) ∂stdGaussian E - ∫ u, ψ n u ∂stdGaussian E| ≤
      1 / 2 * (Gs * √(hs N)) + ∑ b, p b * e b := fun n => by
    obtain ⟨Λ₀, Λ₁, T⟩ := hT n
    have c := T.c1.continuous
    exact mix p0 p1 P mean hN T Gs0 (le_trans (integral_mono_of_nonneg
      (.of_forall fun u => sq_nonneg _) iVs (.of_forall fun u => pow_le_pow_left₀ (norm_nonneg _) (g n _) 2)) hGs) (he _ (hT n) (g n))
  have lim : ∀ x, Tendsto (fun n => ψ n x) atTop (𝓝 (φ x)) := fun x => by
    rw [Metric.tendsto_atTop]
    intro δ δ0
    obtain ⟨r, r0, hr⟩ := Metric.continuousAt_iff.mp (cφ.continuousAt (x := x)) (δ / 2) (by linarith)
    obtain ⟨n₀, hn⟩ := exists_nat_gt (ε₀ / r)
    refine ⟨n₀, fun n hn' => ?_⟩
    have small : ε₀ / (n + 1) < r := by
      have h1 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn'
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ r0] at hn
      nlinarith
    rw [Real.dist_eq]
    refine (hψc n x (δ / 2) fun y hy => ?_).trans_lt (by linarith)
    have := hr (x := y) (by rw [dist_eq_norm]; linarith)
    rw [Real.dist_eq] at this; exact this.le
  have li : ∀ (A : E →L[ℝ] E) (x : E), Tendsto (fun n => ∫ u, ψ n (A u + x) ∂stdGaussian E) atTop (𝓝 (∫ u, φ (A u + x) ∂stdGaussian E)) :=
    fun A x => by
      refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun n => ?_) (integrable_const B) (fun n => .of_forall fun u => ?_)
        (.of_forall fun u => lim _)
      · obtain ⟨Λ₀, Λ₁, T⟩ := hT n
        have := T.c2.continuous
        exact (by fun_prop : Continuous fun u => ψ n (A u + x)).aestronglyMeasurable
      · rw [Real.norm_eq_abs]; exact hψB n _
  have l2 : Tendsto (fun n => ∫ u, ψ n u ∂stdGaussian E) atTop (𝓝 (∫ u, φ u ∂stdGaussian E)) := by
    simpa using li (ContinuousLinearMap.id ℝ E) 0
  have l1 : Tendsto (fun n => ∑ b, p b * ∫ u, ψ n (Kb b u + a b) ∂stdGaussian E) atTop (𝓝 (∑ b, p b * ∫ u, φ (Kb b u + a b) ∂stdGaussian E)) :=
    tendsto_finsetSum _ fun b _ => (li (Kb b) (a b)).const_mul (p b)
  exact le_of_tendsto (l1.sub l2).abs (.of_forall key)

end RTS.NearMol
