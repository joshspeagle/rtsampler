import RTS.Bias.NoisyChain.TemperingEveryRecord
import RTS.Collapse.LimitProcess.LimitInvariantLaws
import RTS.Collapse.IsotropicNoise.IsotropicGenerator
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# Isotropic score noise whose level depends on the position: one step, and the friction limit (paper: `res:state-noise`(i))

The scores are `s(x) + g(x) ζ` with standard Gaussian `ζ`.

* `step_law`: one DKD step maps `ρ₀ = e^{-L} dx ⊗ Unif` to `ρ₀` times the density `den`.
* `den_local`: `den = 1 + h³ (F₃ - (c/12) g(x)² s(x)·u) + O(h⁴)` on bounded sets, and the difference to the step with the exact score is
  `-(c h³/12) g(x)² s(x)·u + O(h⁴)`. No derivative of `g²` enters.
* `friction_limit`: with the noise level `τ h^{-1/2} g(x)` the chain converges weakly to the diffusion with the generator
  `u·∇_x + c P_u s·∇_u + (c² τ²/2) g(x)² Δ_S`, which keeps `ρ₀`. Under `ρ₀` the direction is uniform at every position.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

set_option linter.unusedSectionVars false

namespace RTS.BiasNoise

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity ShadowGauss BiasHarris BiasAbstract BiasKernel BiasLimit BiasTame BiasOne BiasRun BiasPath
  BiasSource BiasMain BiasPot BiasErgodic BiasExp BiasGauss BiasDrift GaussianStart

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {g : E → ℝ} {m b M Γ γ sb Ls a t : ℝ}

/-! ### One step -/

theorem F3_flip (L : E → ℝ) (z : Phase E) : ShadowThird.F3 L (Sampler.flip z) = -ShadowThird.F3 L z := by
  have e1 : ((Sampler.flip z).2 : E) = -(z.2 : E) := rfl
  have e2 : (Sampler.flip z).1 = z.1 := rfl
  have e3 : ShadowThird.D3 L z.1 (-(z.2 : E)) = -ShadowThird.D3 L z.1 z.2 := by
    have h := iteratedDeriv_comp_neg 3 (fun t : ℝ => L (z.1 + t • (z.2 : E))) 0
    simp only [neg_smul, neg_zero] at h
    rw [ShadowThird.D3, ShadowThird.D3]
    simp only [smul_neg]
    rw [h]; norm_num
  have e4 : KdkGeneral.perp (-(z.2 : E)) (scr L z.1) = KdkGeneral.perp (z.2 : E) (scr L z.1) := by
    have h := ShadowMain.perp_eq (-z.2) (scr L z.1)
    have h' := ShadowMain.perp_eq z.2 (scr L z.1)
    have e : ((-z.2 : Dir E) : E) = -(z.2 : E) := rfl
    rw [e] at h
    rw [h, h', inner_neg_right, neg_sq]
  have e5 : scr L z.1 - ⟪-(z.2 : E), scr L z.1⟫ • -(z.2 : E) = scr L z.1 - ⟪(z.2 : E), scr L z.1⟫ • (z.2 : E) := by
    rw [inner_neg_left]; module
  rw [ShadowThird.F3, ShadowThird.F3, e1, e2, e3, e4, e5, inner_neg_left, inner_neg_left]
  ring

theorem exp_int (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (p : Par (E := E) g a t sb Ls) (sb0 : 0 ≤ sb) (z : Phase E) :
    Integrable (fun ζ => exp (-wp L g a t ζ z)) (stdGaussian E) := by
  obtain ⟨C, C0, hC⟩ := wp_bd h hD sb0 Ls
  have m1 := (meas_step2 (a := a) (t := t) h.smooth.continuous.measurable h.contScr.continuous.measurable p.lev.meas).2
  have m2 : Measurable fun ζ : E => exp (-wp L g a t ζ z) := (m1.comp (measurable_const.prodMk measurable_id)).neg.exp
  refine ((int_expn (E := E) (t * (2 * sb))).const_mul (exp (t * (C * (1 + ‖z.1‖))))).mono' m2.aestronglyMeasurable (.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add]
  refine exp_le_exp.mpr ?_
  have := (abs_le.mp (hC g a t p ζ z)).1
  nlinarith [this]

/-- The density of the law of one noisy DKD step from `ρ₀`, relative to `ρ₀`: the mean of `e^{-w}` at the reversed velocity. -/
noncomputable def den (L g : E → ℝ) (a t : ℝ) (z : Phase E) : ℝ := mE L t (a - 1) (g (z.1 - (t / 2) • (z.2 : E))) (Sampler.flip z)

theorem den_eq (z : Phase E) : den L g a t z = ∫ ζ, exp (-wp L g a t ζ (Sampler.flip z)) ∂stdGaussian E := by
  have h := Q_one (L := L) (sg := g) (a := a) (t := t) (Sampler.flip z)
  have e : (Sampler.flip z).1 + (t / 2) • ((Sampler.flip z).2 : E) = z.1 - (t / 2) • (z.2 : E) := by
    change z.1 + (t / 2) • (-(z.2 : E)) = _
    module
  rw [e] at h
  rw [den, ← h, Q]
  simp only [mul_one]

theorem meas_flip2 : Measurable fun q : Phase E × E => ((Sampler.flip q.1, q.2) : Phase E × E) :=
  (measurable_flip.comp measurable_fst).prodMk measurable_snd

theorem meas_wp_flip (mL : Measurable L) (ms : Measurable (scr L)) (mg : Measurable g) (a t : ℝ) :
    Measurable fun q : Phase E × E => wp L g a t q.2 (Sampler.flip q.1) := by
  have h : Measurable ((fun p : Phase E × E => wp L g a t p.2 p.1) ∘ fun q : Phase E × E => ((Sampler.flip q.1, q.2) : Phase E × E)) :=
    (meas_step2 (L := L) (sg := g) (a := a) (t := t) mL ms mg).2.comp meas_flip2
  simpa only [Function.comp_def] using h

theorem meas_sp1 (mL : Measurable L) (ms : Measurable (scr L)) (mg : Measurable g) (a t : ℝ) (ζ : E) : Measurable fun z => sp L g a t ζ z := by
  have h : Measurable ((fun p : Phase E × E => sp L g a t p.2 p.1) ∘ fun z : Phase E => ((z, ζ) : Phase E × E)) :=
    (meas_step2 (L := L) (sg := g) (a := a) (t := t) mL ms mg).1.comp (measurable_id.prodMk measurable_const)
  simpa only [Function.comp_def] using h

theorem meas_wp1 (mL : Measurable L) (ms : Measurable (scr L)) (mg : Measurable g) (a t : ℝ) (ζ : E) :
    Measurable fun z => wp L g a t ζ (Sampler.flip z) := by
  have h : Measurable ((fun q : Phase E × E => wp L g a t q.2 (Sampler.flip q.1)) ∘ fun z : Phase E => ((z, ζ) : Phase E × E)) :=
    (meas_wp_flip mL ms mg a t).comp (measurable_id.prodMk measurable_const)
  simpa only [Function.comp_def] using h

/-- The change of variables for one noise vector. -/
theorem step_swap (mL : Measurable L) (ms : Measurable (scr L)) (mg : Measurable g) (a t : ℝ) {F : Phase E → ℝ≥0∞} (mF : Measurable F) (ζ : E) :
    ∫⁻ z, F (sp L g a t ζ z) ∂rho L = ∫⁻ z, F z * ENNReal.ofReal (exp (-wp L g a t ζ (Sampler.flip z))) ∂rho L := by
  have mg' := meas_gn (E := E) ms mg a
  obtain ⟨l, hl⟩ : ∃ l : List (Sub × E), l = (DKD t).map fun m => (m, ζ) := ⟨_, rfl⟩
  have r1 : ∀ z, sp L g a t ζ z = run (gn (scr L) g a) l z := fun z => by rw [hl]; rfl
  have r2 : l.reverse = l := by rw [hl, ← List.map_reverse]; rfl
  have r3 : ∀ z, wp L g a t ζ z = energy L (gn (scr L) g a) l z := fun z => by rw [hl, wp, ← e1_st]; rfl
  have mr := meas_sp1 mL ms mg a t ζ
  have mf : Measurable fun z => F (sp L g a t ζ (Sampler.flip z)) := mF.comp (mr.comp measurable_flip)
  have e2 := lintegral_energy mg' mL l (f := fun z => F (sp L g a t ζ (Sampler.flip z))) mf
  have e3 : ∫⁻ z, F (sp L g a t ζ (Sampler.flip z)) ∂rho L = ∫⁻ z, F (sp L g a t ζ z) ∂rho L :=
    (flip_rho (L := L)).lintegral_comp (mF.comp mr)
  have mw : Measurable fun z => F z * ENNReal.ofReal (exp (-wp L g a t ζ (Sampler.flip z))) :=
    mF.mul (meas_wp1 mL ms mg a t ζ).neg.exp.ennreal_ofReal
  have e4 : ∫⁻ z, F (Sampler.flip z) * ENNReal.ofReal (exp (-wp L g a t ζ (Sampler.flip (Sampler.flip z)))) ∂rho L =
      ∫⁻ z, F z * ENNReal.ofReal (exp (-wp L g a t ζ (Sampler.flip z))) ∂rho L := (flip_rho (L := L)).lintegral_comp mw
  rw [← e3, ← e2, ← e4]
  refine lintegral_congr fun z => ?_
  have e5 : sp L g a t ζ (Sampler.flip (run (gn (scr L) g a) l z)) = Sampler.flip z := by
    have := run_reverse (g := gn (scr L) g a) l z
    rw [r2] at this
    rw [r1, this]
  have e6 : Sampler.flip (Sampler.flip z) = z := flip_flip z
  rw [e5, e6, r3]

theorem meas_den (mL : Measurable L) (ms : Measurable (scr L)) (mg : Measurable g) (a t : ℝ) :
    Measurable (fun q : Phase E × E => exp (-wp L g a t q.2 (Sampler.flip q.1))) ∧ Measurable (den L g a t) := by
  have m4 := (meas_wp_flip mL ms mg a t).neg.exp
  refine ⟨m4, ?_⟩
  have e : den L g a t = fun z => ∫ ζ, exp (-wp L g a t ζ (Sampler.flip z)) ∂stdGaussian E := funext den_eq
  rw [e]
  exact (m4.stronglyMeasurable.integral_prod_right').measurable

theorem meas_step1 (mL : Measurable L) (ms : Measurable (scr L)) (mg : Measurable g) (a t : ℝ) (z : Phase E) :
    (Measurable fun ζ : E => sp L g a t ζ z) ∧ Measurable fun ζ : E => wp L g a t ζ z := by
  obtain ⟨m1, m2⟩ := meas_step2 (L := L) (sg := g) (a := a) (t := t) mL ms mg
  have h1 : Measurable ((fun p : Phase E × E => sp L g a t p.2 p.1) ∘ fun ζ : E => ((z, ζ) : Phase E × E)) :=
    m1.comp (measurable_const.prodMk measurable_id)
  have h2 : Measurable ((fun p : Phase E × E => wp L g a t p.2 p.1) ∘ fun ζ : E => ((z, ζ) : Phase E × E)) :=
    m2.comp (measurable_const.prodMk measurable_id)
  exact ⟨by simpa only [Function.comp_def] using h1, by simpa only [Function.comp_def] using h2⟩

/-- One DKD step of size `t` with the scores `a (s(x) + g(x) ζ)` as a Markov kernel on the phase space. -/
noncomputable def N1 (L g : E → ℝ) (a t : ℝ) : Kernel (Phase E) (Phase E) := ker (stdGaussian E) fun q : Phase E × E => sp L g a t q.2 q.1

/-- **The law of one noisy step** from `ρ₀`. -/
theorem step_law (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (p : Par (E := E) g a t sb Ls) (sb0 : 0 ≤ sb) :
    N1 L g a t ∘ₘ rho L = (rho L).withDensity fun z => ENNReal.ofReal (den L g a t z) := by
  have mL := h.smooth.continuous.measurable
  have ms := h.contScr.continuous.measurable
  have m1 := (meas_step2 (a := a) (t := t) mL ms p.lev.meas).1
  obtain ⟨m3, md⟩ := meas_den mL ms p.lev.meas a t
  haveI := h.prob
  haveI : SFinite (rho L) := by rw [rho_eq]; infer_instance
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m4 : Measurable fun q : Phase E × E => F (sp L g a t q.2 q.1) := mF.comp m1
  have m5 : Measurable fun q : Phase E × E => F q.1 * ENNReal.ofReal (exp (-wp L g a t q.2 (Sampler.flip q.1))) :=
    (mF.comp measurable_fst).mul m3.ennreal_ofReal
  have e1 : ∀ z : Phase E, ∫⁻ y, F y ∂N1 L g a t z = ∫⁻ ζ, F (sp L g a t ζ z) ∂stdGaussian E := fun z => by
    have m7 : Measurable fun ζ : E => sp L g a t ζ z := (meas_step1 mL ms p.lev.meas a t z).1
    rw [N1, ker_apply m1]
    exact lintegral_map mF m7
  have e2 : ∀ z : Phase E, ∫⁻ ζ, F z * ENNReal.ofReal (exp (-wp L g a t ζ (Sampler.flip z))) ∂stdGaussian E = ENNReal.ofReal (den L g a t z) * F z := fun z => by
    have i := ofReal_integral_eq_lintegral_ofReal (exp_int h hD p sb0 (Sampler.flip z)) (.of_forall fun _ => (exp_pos _).le)
    have m6 : Measurable fun ζ : E => ENNReal.ofReal (exp (-wp L g a t ζ (Sampler.flip z))) :=
      (meas_step1 mL ms p.lev.meas a t (Sampler.flip z)).2.neg.exp.ennreal_ofReal
    rw [lintegral_const_mul _ m6, mul_comm, den_eq, i]
  calc ∫⁻ y, F y ∂(N1 L g a t ∘ₘ rho L) = ∫⁻ z, ∫⁻ y, F y ∂N1 L g a t z ∂rho L := Measure.lintegral_bind (Kernel.aemeasurable _) mF.aemeasurable
    _ = ∫⁻ z, ∫⁻ ζ, F (sp L g a t ζ z) ∂stdGaussian E ∂rho L := lintegral_congr e1
    _ = ∫⁻ ζ, ∫⁻ z, F (sp L g a t ζ z) ∂rho L ∂stdGaussian E := lintegral_lintegral_swap m4.aemeasurable
    _ = ∫⁻ ζ, ∫⁻ z, F z * ENNReal.ofReal (exp (-wp L g a t ζ (Sampler.flip z))) ∂rho L ∂stdGaussian E :=
      lintegral_congr fun ζ => step_swap mL ms p.lev.meas a t mF ζ
    _ = ∫⁻ z, ∫⁻ ζ, F z * ENNReal.ofReal (exp (-wp L g a t ζ (Sampler.flip z))) ∂stdGaussian E ∂rho L := (lintegral_lintegral_swap m5.aemeasurable).symm
    _ = ∫⁻ z, ENNReal.ofReal (den L g a t z) * F z ∂rho L := lintegral_congr e2
    _ = _ := (lintegral_withDensity_eq_lintegral_mul _ md.ennreal_ofReal mF).symm

/-- **`res:state-noise`(i), one step.** The density after one step from `ρ₀`, and its difference to the step with the exact score. The noise enters through
the value `g(x)²` at the end point only. -/
theorem den_local (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (R : ℝ) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) : ∃ C, 0 ≤ C ∧
    ∀ g : E → ℝ, Lev g sb Ls → ∀ (z : Phase E) (t : ℝ), ‖z.1‖ ≤ R → 0 ≤ t → t ≤ 1 →
      |den L g 1 t z - (1 + t ^ 3 * (ShadowThird.F3 L z - nn⁻¹ / 12 * g z.1 ^ 2 * ⟪scr L z.1, (z.2 : E)⟫))| ≤ C * t ^ 4 ∧
      |den L g 1 t z - den L (fun _ => 0) 1 t z + nn⁻¹ * t ^ 3 / 12 * g z.1 ^ 2 * ⟪scr L z.1, (z.2 : E)⟫| ≤ C * t ^ 4 := by
  obtain ⟨C, C0, hC⟩ := state_local h hD R sb0 Ls0 (X := 0) le_rfl
  have main : ∀ g : E → ℝ, Lev g sb Ls → ∀ (z : Phase E) (t : ℝ), ‖z.1‖ ≤ R → 0 ≤ t → t ≤ 1 →
      |den L g 1 t z - (1 + t ^ 3 * (ShadowThird.F3 L z - nn⁻¹ / 12 * g z.1 ^ 2 * ⟪scr L z.1, (z.2 : E)⟫))| ≤ C * t ^ 4 := fun g hg z t hz t0 t1 => by
    have k := hC g hg 0 (by simp) (Sampler.flip z) t hz t0 t1 (by simp)
    have e : (Sampler.flip z).1 + (t / 2) • ((Sampler.flip z).2 : E) = z.1 - (t / 2) • (z.2 : E) := by
      change z.1 + (t / 2) • (-(z.2 : E)) = _
      module
    have e2 : ⟪scr L (Sampler.flip z).1, ((Sampler.flip z).2 : E)⟫ = -⟪scr L z.1, (z.2 : E)⟫ := by
      change ⟪scr L z.1, -(z.2 : E)⟫ = _
      rw [inner_neg_right]
    have e3 : (Sampler.flip z).1 = z.1 := rfl
    rw [e, rate, F3_flip, e2, e3, zero_mul] at k
    rw [den, sub_self]
    refine le_trans (le_of_eq ?_) k
    congr 1; ring
  refine ⟨C + C, by positivity, fun g hg z t hz t0 t1 => ?_⟩
  have h1 := main g hg z t hz t0 t1
  have h2 := main (fun _ => 0) ⟨measurable_const, fun _ => by simpa using sb0, fun x y => by simpa using mul_nonneg Ls0 (norm_nonneg (x - y))⟩ z t hz t0 t1
  have t4 : 0 ≤ C * t ^ 4 := by positivity
  refine ⟨h1.trans (by linarith), ?_⟩
  have e : den L g 1 t z - den L (fun _ => 0) 1 t z + nn⁻¹ * t ^ 3 / 12 * g z.1 ^ 2 * ⟪scr L z.1, (z.2 : E)⟫ =
      (den L g 1 t z - (1 + t ^ 3 * (ShadowThird.F3 L z - nn⁻¹ / 12 * g z.1 ^ 2 * ⟪scr L z.1, (z.2 : E)⟫))) -
        (den L (fun _ => 0) 1 t z - (1 + t ^ 3 * (ShadowThird.F3 L z - nn⁻¹ / 12 * (0 : ℝ) ^ 2 * ⟪scr L z.1, (z.2 : E)⟫))) := by ring
  rw [e]
  have h2' : |den L (fun _ => 0) 1 t z - (1 + t ^ 3 * (ShadowThird.F3 L z - nn⁻¹ / 12 * (0 : ℝ) ^ 2 * ⟪scr L z.1, (z.2 : E)⟫))| ≤ C * t ^ 4 := h2
  refine (abs_sub _ _).trans ?_
  linarith

/-! ### The friction limit -/

/-- Means after `n` noisy steps are iterates of the averaged step. -/
theorem run_iter {Φ : Phase E → E → Phase E} {w : E → E → E} (hw : Measurable fun p : E × E => w p.2 p.1) {h : ℝ} (e : ∀ z ζ, Φ z ζ = st (w ζ) (DKD h) z)
    {f : Phase E → ℝ} {B₀ : ℝ} (hf : AnisoCompare.Bd f B₀) : ∀ (n : ℕ) (z : Phase E),
    ∫ ω, f (run w (moves (DKD h) ω) z) ∂noise E n = (AnisoCompare.Op (stdGaussian E) Φ)^[n] f z
  | 0, z => by
    have e1 : ∀ ω : Fin 0 → E, f (run w (moves (DKD h) ω) z) = f z := fun ω => by rw [moves_zero]; rfl
    simp only [e1, integral_const, probReal_univ, one_smul, Function.iterate_zero, id]
  | n + 1, z => by
    have m1 : Measurable fun ω : Fin (n + 1) → E => f (run w (moves (DKD h) ω) z) :=
      hf.meas.comp ((measurable_moves hw (DKD h) (n + 1)).1.comp (measurable_const.prodMk measurable_id))
    have i1 : Integrable (fun ω : Fin (n + 1) → E => f (run w (moves (DKD h) ω) z)) (noise E (n + 1)) :=
      Integrable.of_bound m1.aestronglyMeasurable B₀ (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hf.bd _)
    rw [noise_first i1, Function.iterate_succ_apply', AnisoCompare.Op]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    simp only []
    rw [e, ← run_iter hw e hf n]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only []
    rw [(run_succ (DKD h) (Fin.cons ζ ω : Fin (n + 1) → E) z).1]
    simp only [Fin.cons_zero, Fin.cons_succ]

theorem ll_smul_id (hg : LocallyLipschitz g) : LocallyLipschitz fun x : E => g x • ContinuousLinearMap.id ℝ E := by
  have h1 : LocallyLipschitz fun r : ℝ => r • ContinuousLinearMap.id ℝ E :=
    (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ E)).lipschitz.locallyLipschitz
  exact h1.comp hg

open AnisoGenerator AnisoKick AnisoCompare AnisoScheme AnisoSemigroup AnisoKernel AnisoPlain AnisoProcess AnisoInvariance AnisoIso AnisoLimitLaw FlowInvariance in
/-- **`res:state-noise`(i), the friction limit.** The noise level is `τ h^{-1/2} g(x)`, so the friction `σ² h` stays fixed at every position. The chain
converges weakly to a diffusion with the transition kernels `P t`. These keep `ρ₀`, and `P t f - f` is the time integral of the generator. -/
theorem friction_limit [Nontrivial E] {s : E → E} (hs : Score L s) [IsFiniteMeasure (rho L)] (hD : 2 ≤ Module.finrank ℝ E) (hg : LocallyLipschitz g) (τ : ℝ) :
    ∃ P : ℝ≥0 → Kernel (Phase E) (Phase E), (∀ t, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧ (∀ r t, P (r + t) = P t ∘ₖ P r) ∧
      (∀ (t : ℝ≥0) (h : ℕ → ℝ) (n : ℕ → ℕ), (∀ i, 0 < h i) → (∀ i, h i ≤ 1) → Tendsto h atTop (𝓝 0) → Tendsto (fun i => n i * h i) atTop (𝓝 t) →
        ∀ (z : Phase E) (f : Phase E → ℝ), Continuous f → (∃ B, ∀ y, |f y| ≤ B) →
          Tendsto (fun i => ∫ ω, f (run (fun ζ x => nn⁻¹ • (s x + (τ / √(h i) * g x) • ζ)) (moves (DKD (h i)) ω) z) ∂noise E (n i)) atTop
            (𝓝 (∫ y, f y ∂P t z))) ∧
      (∀ t, (P t).Invariant (rho L)) ∧
      ∀ f : E × E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f → ∀ (t : ℝ≥0) (z : Phase E),
        ∫ x, f (up x) ∂P t z - f (up z) = ∫ r in (0 : ℝ)..t, ∫ x, (fderiv ℝ f (up x) ((x.2 : E), 0) +
          nn⁻¹ * fderiv ℝ f (up x) (0, proj (x.2 : E) (s x.1)) + (nn⁻¹ * τ) ^ 2 / 2 * g x.1 ^ 2 * lap (fun v => f (x.1, v)) (x.2 : E)) ∂P r.toNNReal z := by
  obtain ⟨c0, cp, c1, cc⟩ := cod_facts (E := E) hD
  obtain ⟨K, hKd⟩ : ∃ K : E → E →L[ℝ] E, K = fun x => g x • ContinuousLinearMap.id ℝ E := ⟨_, rfl⟩
  have hK : LocallyLipschitz K := by rw [hKd]; exact ll_smul_id hg
  have hcov : ∀ x, cov (K x) = g x ^ 2 • ContinuousLinearMap.id ℝ E := fun x => by rw [hKd]; exact cov_smul_id (g x)
  have H := plain_reg (measurable_KK (E := E)) shear_KK nn⁻¹ τ (hs.lip.comp lfst) (hK.comp lfst)
  have eL : (fun x => nn⁻¹ * nn * L x) = L := funext fun x => by rw [mul_comm nn⁻¹, cc, one_mul]
  haveI : IsFiniteMeasure (rho fun x => nn⁻¹ * nn * L x) := by rw [eL]; infer_instance
  refine ⟨P measurable_KK shear_KK nn⁻¹ τ (hs.lip.comp lfst) (hK.comp lfst), fun t => inferInstance, ker_zero H,
    fun r t => ker_add H r t, ?_, fun t => ?_, ?_⟩
  · intro t h n h0 h1 hh hn z f cf ⟨B₀, hB⟩
    have w := weak_conv H H t h0 h1 hh hn z
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at w
    have bf : Bd f B₀ := ⟨cf.measurable, hB⟩
    have w' := w (BoundedContinuousFunction.ofNormedAddCommGroup f cf B₀ fun y => by rw [Real.norm_eq_abs]; exact hB y)
    refine Tendsto.congr (fun i => ?_) w'
    have mw : Measurable fun p : E × E => nn⁻¹ • (s p.1 + (τ / √(h i) * g p.1) • p.2) :=
      ((hs.lip.continuous.measurable.comp measurable_fst).add
        (((hg.continuous.measurable.comp measurable_fst).const_mul _).smul measurable_snd)).const_smul nn⁻¹
    have e1 : ∀ (z : Phase E) (ζ : E), stepG KK (fun p => s p.1) (fun p => K p.1) nn⁻¹ τ (h i) z ζ =
        st (fun x => nn⁻¹ • (s x + (τ / √(h i) * g x) • ζ)) (DKD (h i)) z := fun z ζ => by
      have h2 := step_eq_run s K nn⁻¹ τ (h := h i) z ζ
      have h3 : (fun (ζ : E) (y : E) => nn⁻¹ • (s y + (τ / √(h i)) • K y ζ)) = fun ζ y => nn⁻¹ • (s y + (τ / √(h i) * g y) • ζ) := by
        funext ζ y
        have h4 : K y ζ = g y • ζ := by rw [hKd]; rfl
        rw [h4, smul_smul]
      rw [h3, (run_const (DKD (h i)) ζ z).1] at h2
      exact h2
    have k := run_iter (h := h i) (w := fun ζ x => nn⁻¹ • (s x + (τ / √(h i) * g x) • ζ)) mw e1 bf (n i) z
    rw [k]
    exact law_int (H.sch.meas _ (h0 i) (h1 i)) bf z (n i)
  · have k := keeps (measurable_KK (E := E)) shear_KK nn⁻¹ τ hs hK (.inr fun x => ⟨_, hcov x⟩) t
    rwa [eL] at k
  · intro f hf cf t z
    have k := forward (measurable_KK (E := E)) shear_KK nn⁻¹ τ (hs.lip.comp lfst) (hK.comp lfst) hf cf t z
    rw [k]
    refine intervalIntegral.integral_congr fun r _ => ?_
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact iso_gen (1 / 2) nn⁻¹ τ s (hcov x.1) (hf.of_le (by norm_num))

/-- The hypotheses on the target hold for every target of the class, in particular for the standard Gaussian (`tame_L0`). -/
theorem Tame.friction [Nontrivial E] (h : Tame L m b M Γ γ) : FlowInvariance.Score L (scr L) ∧ IsProbabilityMeasure (rho L) := by
  haveI := h.prob
  exact ⟨h.score, by rw [rho_eq]; infer_instance⟩

/-- **Unit kinetic temperature at every position.** Under `ρ₀` the direction is uniform and independent of the position, and `D E (u·e)² = 1` for every unit
vector `e`. -/
theorem unit_temperature [Nontrivial E] (L : E → ℝ) : rho L = (pos L).prod (unif E) ∧
    ∀ e : E, ‖e‖ = 1 → Module.finrank ℝ E * ∫ u : Dir E, ⟪(u : E), e⟫ ^ 2 ∂unif E = 1 := by
  refine ⟨rho_eq L, fun e he => ?_⟩
  have h : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  rw [SphereMoments.second, he]
  field_simp

end RTS.BiasNoise
