import RTS.Bias.NoisyChain.RescaledWeight

/-!
# The source of the bias of a noisy chain (paper: `thm:gauss`, `res:tempering`, `res:state-noise`)

* `along_F3`: the integral of `-F₃` along the flow is the increment of the modifier `φ` of the DKD scheme.
* `along_one`: the integral of `s(x_r)·u_r` along the flow is the decrease of `L`.
* `nsrc L S g x = E_u ∫₀^S g(x_r) s(x_r)·u_r dr`: this function is continuous, grows slower than every exponential weight, and has the mean zero under the
  target (`nsrc_mean`). For `g = 1` it is `L - P L` (`nsrc_one`).
* `dn_eq`, `adj_eq`: the density and the adjoint of the chain with noise are means of `BiasExp.EW` over the direction.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

set_option linter.unusedSectionVars false

namespace RTS.BiasExp

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasTame BiasOne BiasRun BiasPath AvgGauss BiasSource BiasMain BiasPot BiasErgodic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {sg : E → ℝ} {a t : ℝ} {m b M Γ γ sb Ls : ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem run_tot_same {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*} {g : B → E → E} {F : E → E} (hg : ∀ ζ, g ζ = F)
    (T : List Sub) (K : ℕ) (ω : Fin K → B) (z : Phase E) :
    run g (moves T ω) z = run (fun _ : Unit => F) (moves T fun _ : Fin K => ()) z ∧
      tot g (moves T ω) z = tot (fun _ : Unit => F) (moves T fun _ : Fin K => ()) z := by
  induction K generalizing z with
  | zero => rw [moves_zero, moves_zero]; exact ⟨rfl, rfl⟩
  | succ K ih =>
    obtain ⟨h1, h2⟩ := run_succ (g := g) T ω z
    obtain ⟨h3, h4⟩ := run_succ (g := fun _ : Unit => F) T (fun _ : Fin (K + 1) => ()) z
    rw [h1, h2, h3, h4, hg]
    obtain ⟨i1, i2⟩ := ih (fun i => ω i.succ) (st F T z)
    exact ⟨i1, by rw [i2]⟩

/-- Without noise the mean weight is the weight of the clean trajectory. -/
theorem EW_clean {sg : E → ℝ} (h0 : ∀ x, sg x = 0) (S : ℝ) (K : ℕ) (z : Phase E) :
    EW L sg 1 (S / K) K (fun _ => 1) z = exp (-werr L (DKD 1) S K z) := by
  have hg : ∀ ζ : E, gn (scr L) sg 1 ζ = fld (scr L) := fun ζ => by
    funext x; unfold gn fld; rw [h0, zero_smul, add_zero, one_mul]
  have e : ∀ ω : Fin K → E, we L sg 1 (S / K) K ω z = werr L (DKD 1) S K z := fun ω => by
    obtain ⟨h1, h2⟩ := run_tot_same hg (DKD (S / K)) K ω z
    rw [we, energy, h1, h2, werr, energy, ← DKD_scale]
  rw [EW]
  simp only [e, mul_one, integral_const, probReal_univ, one_smul]

theorem along_F3 (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S : ℝ} (S0' : 0 ≤ S) (z : Phase E) :
    -along L S (ShadowThird.F3 L) z = ph L (DKD 1) (fl L S z) - ph L (DKD 1) z := by
  rcases S0'.eq_or_lt with rfl | S0
  · have e0 : fl L 0 z = z := flow_zero (fld_lip h) z
    rw [along, intervalIntegral.integral_same, e0]; ring
  have lev : Lev (fun _ : E => (0 : ℝ)) 0 0 := ⟨measurable_const, fun _ => by simp, fun _ _ => by simp⟩
  have t1 : Tendsto (fun K : ℕ => (exp (-werr L (DKD 1) S K z) - 1) / (S / K) ^ 2) atTop (𝓝 (-along L S (ShadowThird.F3 L) z)) := by
    rw [Metric.tendsto_atTop]
    intro ε ε0
    obtain ⟨K₀, -, -, H⟩ := weight_conv h hD S0 zero_le_one zero_le_one (norm_nonneg z.1) le_rfl le_rfl lev (ε := ε / 2) (by positivity)
    refine ⟨K₀ + 1, fun K hK => ?_⟩
    have K0' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have k := H K (by omega) 0 0 (by simp) (by simp) K le_rfl z le_rfl
    rw [show (1 : ℝ) + 0 * (S / K) ^ 2 = 1 by ring, EW_clean (fun x => by simp), show (K : ℝ) * (S / K) = S by field_simp] at k
    rw [Real.dist_eq]
    have e : wlim L S (fun _ => 0) (nn⁻¹ / 12 * 0 ^ 2) 0 z = -along L S (ShadowThird.F3 L) z := by rw [wlim]; ring
    rw [e] at k
    linarith
  have t2 := exp_quot (x := fun K : ℕ => -werr L (DKD 1) S K z) (κ := fun K : ℕ => (S / K) ^ 2)
    (by simpa using (werr_zero h (h.step_DKD hD) S0 z).neg) (werr_tendsto h hD rfl DKD_sums.1 DKD_sums.2 S0 z)
  exact tendsto_nhds_unique t1 t2

theorem along_one (h : Tame L m b M Γ γ) (S : ℝ) (z : Phase E) : along L S (pw L fun _ => 1) z = L z.1 - L (fl L S z).1 := by
  have hd : ∀ r : ℝ, HasDerivAt (fun r => -L (fl L r z).1) (pw L (fun _ => 1) (fl L r z)) r := fun r => by
    have h1 := (isRay_flow (fld_lip h) z).comp_deriv (V := L) (fun x => (h.score.grad x).hasFDerivAt) r
    have e : -(InnerProductSpace.toDual ℝ E (-(scr L (fl L r z).1)) ((fl L r z).2 : E)) = pw L (fun _ => 1) (fl L r z) := by
      rw [InnerProductSpace.toDual_apply_apply, inner_neg_left, neg_neg, pw, one_mul]
    have h2 := h1.neg
    rw [← e]; exact h2
  have c : Continuous fun r : ℝ => pw L (fun _ => 1) (fl L r z) :=
    (pw_cont h continuous_const).comp ((continuous_flow (fld_lip h)).comp (by fun_prop : Continuous fun r : ℝ => (r, z)))
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (c.intervalIntegrable 0 S)
  rw [along, k]
  have e0 : fl L 0 z = z := flow_zero (fld_lip h) z
  rw [e0]; ring

/-- The mean over the direction of the integral of `g(x) s(x)·u` along the trajectory. -/
noncomputable def nsrc (L : E → ℝ) (S : ℝ) (g : E → ℝ) (x : E) : ℝ := ∫ u, along L S (pw L g) (x, u) ∂unif E

theorem pw_bound (h : Tame L m b M Γ γ) {g : E → ℝ} {G : ℝ} (hg : ∀ x, |g x| ≤ G) (z : Phase E) : |pw L g z| ≤ G * (‖scr L 0‖ + M * ‖z.1‖) := by
  have G0 := (abs_nonneg _).trans (hg 0)
  rw [pw, abs_mul]
  refine mul_le_mul (hg _) ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _) G0
  rw [norm_dir, mul_one]; exact h.growth _

theorem along_bound (h : Tame L m b M Γ γ) {S : ℝ} (S0 : 0 ≤ S) {g : E → ℝ} {G : ℝ} (hg : ∀ x, |g x| ≤ G) (z : Phase E) :
    |along L S (pw L g) z| ≤ S * (G * (‖scr L 0‖ + M * (‖z.1‖ + S))) := by
  have G0 := (abs_nonneg _).trans (hg 0)
  have M0 := h.M0
  have k := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := S) (C := G * (‖scr L 0‖ + M * (‖z.1‖ + S)))
    (f := fun r => pw L g (fl L r z)) fun r hr => by
      rw [uIoc_of_le S0] at hr
      have b1 := norm_flow_le (fld_lip h) r z
      rw [abs_of_nonneg hr.1.le] at b1
      rw [Real.norm_eq_abs]
      refine (pw_bound h hg _).trans ?_
      have : ‖(fl L r z).1‖ ≤ ‖z.1‖ + S := b1.trans (by linarith [hr.2])
      gcongr
  rw [sub_zero, abs_of_nonneg S0, Real.norm_eq_abs] at k
  rw [along]; linarith

variable [Nontrivial E]

theorem nsrc_cont (h : Tame L m b M Γ γ) (S : ℝ) {g : E → ℝ} (cg : Continuous g) : Continuous (nsrc L S g) := cont_mean (along_cont h S (pw_cont h cg))

theorem nsrc_growth (h : Tame L m b M Γ γ) {S : ℝ} (S0 : 0 ≤ S) {lam : ℝ} (l0 : 0 < lam) {g : E → ℝ} (cg : Continuous g) {G : ℝ} (hg : ∀ x, |g x| ≤ G) :
    ∃ A, 0 < A ∧ ∀ x, |nsrc L S g x| ≤ A * wt lam x := by
  have G0 := (abs_nonneg _).trans (hg 0)
  have M0 := h.M0
  have s0 := norm_nonneg (scr L 0)
  obtain ⟨A', A0', hA'⟩ := quad_wt (E := E) l0
  refine ⟨(S * (G * (‖scr L 0‖ + M * (1 + S))) + 1) * A', by positivity, fun x => ?_⟩
  have nx := norm_nonneg x
  have mm : Measurable fun u : Dir E => along L S (pw L g) (x, u) := (along_cont h S (pw_cont h cg)).measurable.comp measurable_prodMk_left
  refine (int_dir mm (A := S * (G * (‖scr L 0‖ + M * (‖x‖ + S)))) fun u => along_bound h S0 hg (x, u)).2.trans ?_
  have e1 : ‖scr L 0‖ + M * (‖x‖ + S) ≤ (‖scr L 0‖ + M * (1 + S)) * (1 + ‖x‖) := by nlinarith [mul_nonneg s0 nx, mul_nonneg (mul_nonneg M0.le S0) nx]
  have e2 : 1 + ‖x‖ ≤ (1 + ‖x‖) ^ 2 := by nlinarith
  calc S * (G * (‖scr L 0‖ + M * (‖x‖ + S))) ≤ S * (G * ((‖scr L 0‖ + M * (1 + S)) * (1 + ‖x‖))) := by gcongr
    _ = S * (G * (‖scr L 0‖ + M * (1 + S))) * (1 + ‖x‖) := by ring
    _ ≤ (S * (G * (‖scr L 0‖ + M * (1 + S))) + 1) * (1 + ‖x‖) ^ 2 := by
        refine mul_le_mul (by linarith) e2 (by positivity) (by positivity)
    _ ≤ (S * (G * (‖scr L 0‖ + M * (1 + S))) + 1) * (A' * wt lam x) := by gcongr; exact hA' x
    _ = _ := by ring

/-- The mean of `g(x) s(x)·u` under the target and the uniform direction vanishes. -/
theorem pw_mean (h : Tame L m b M Γ γ) {g : E → ℝ} (cg : Continuous g) : ∫ z, pw L g z ∂rho L = 0 := by
  have mp := flip_rho (L := L)
  have e : ∫ z, pw L g (flip z) ∂rho L = ∫ z, pw L g z ∂rho L := by
    conv_rhs => rw [← mp.map_eq]
    rw [integral_map mp.measurable.aemeasurable (pw_cont h cg).aestronglyMeasurable]
  have e2 : ∀ z : Phase E, pw L g (flip z) = -pw L g z := fun z => by
    change g z.1 * ⟪scr L z.1, -(z.2 : E)⟫ = _
    rw [inner_neg_right, pw]; ring
  simp only [e2, MeasureTheory.integral_neg] at e
  linarith

theorem nsrc_mean (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S : ℝ} (S0 : 0 ≤ S) {g : E → ℝ} (cg : Continuous g) {G : ℝ} (hg : ∀ x, |g x| ≤ G) :
    ∫ x, nsrc L S g x ∂pos L = 0 := by
  haveI := h.prob
  haveI : IsProbabilityMeasure (rho L) := by rw [rho_eq]; infer_instance
  have G0 := (abs_nonneg _).trans (hg 0)
  have M0 := h.M0
  have s0 := norm_nonneg (scr L 0)
  have ce : ∀ x : E, ‖x‖ ≤ exp (1 * ‖x‖) := fun x => by rw [one_mul]; linarith [add_one_le_exp ‖x‖]
  have ce1 : ∀ x : E, 1 ≤ exp (1 * ‖x‖) := fun x => one_le_exp (by positivity)
  have cj : Continuous (Function.uncurry fun (z : Phase E) (r : ℝ) => pw L g (fl L r z)) :=
    (pw_cont h cg).comp ((continuous_flow (fld_lip h)).comp (continuous_snd.prodMk continuous_fst))
  have iB : Integrable (fun z : Phase E => (G * (‖scr L 0‖ + M * (1 + S))) * exp (1 * ‖z.1‖)) (rho L) := by
    rw [rho_eq]; exact ((h.expint 1).const_mul _).comp_fst (unif E)
  have bd : ∀ z : Phase E, ‖z.1‖ * M + (‖scr L 0‖ + M * S) ≤ (‖scr L 0‖ + M * (1 + S)) * exp (1 * ‖z.1‖) := fun z => by
    have h1 := ce z.1
    have h2 := ce1 z.1
    have h3 : 0 ≤ ‖scr L 0‖ + M * S := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 M0.le, mul_le_mul_of_nonneg_left h2 h3]
  have i1 : Integrable (along L S (pw L g)) (rho L) := by
    refine (iB.const_mul S).mono' (along_cont h S (pw_cont h cg)).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    refine (along_bound h S0 hg z).trans (mul_le_mul_of_nonneg_left ?_ S0)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (bd z)) G0
    ring
  have i2 : Integrable (Function.uncurry fun (z : Phase E) (r : ℝ) => pw L g (fl L r z)) ((rho L).prod (volume.restrict (Ioc 0 S))) := by
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) S)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have i3 := iB.comp_fst (volume.restrict (Ioc (0 : ℝ) S))
    refine i3.mono' cj.aestronglyMeasurable ?_
    have hr : ∀ᵐ p : Phase E × ℝ ∂(rho L).prod (volume.restrict (Ioc 0 S)), p.2 ∈ Ioc (0 : ℝ) S := by
      have h1 : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) S), r ∈ Ioc (0 : ℝ) S := ae_restrict_mem measurableSet_Ioc
      exact Measure.quasiMeasurePreserving_snd.ae h1
    filter_upwards [hr] with p hp
    have b1 := norm_flow_le (fld_lip h) p.2 p.1
    rw [abs_of_nonneg hp.1.le] at b1
    change ‖pw L g (fl L p.2 p.1)‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (pw_bound h hg _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (bd p.1)) G0
    have : ‖(fl L p.2 p.1).1‖ ≤ ‖p.1.1‖ + S := b1.trans (by linarith [hp.2])
    nlinarith [mul_le_mul_of_nonneg_left this M0.le]
  have e1 : ∫ x, nsrc L S g x ∂pos L = ∫ z, along L S (pw L g) z ∂rho L := by
    rw [rho_eq] at i1 ⊢
    exact (integral_prod _ i1).symm
  rw [e1]
  simp only [along, intervalIntegral.integral_of_le S0]
  rw [integral_integral_swap i2]
  have e3 : ∀ r : ℝ, ∫ z, pw L g (fl L r z) ∂rho L = 0 := fun r => by
    have mp := FlowInvariance.flow_target h.score hD r
    rw [← pw_mean h cg]
    conv_rhs => rw [← mp.map_eq]
    rw [integral_map mp.measurable.aemeasurable (pw_cont h cg).aestronglyMeasurable]
    rfl
  simp only [e3, integral_zero]

theorem nsrc_one (h : Tame L m b M Γ γ) (S : ℝ) (x : E) : nsrc L S (fun _ => 1) x = L x - ∫ y, L y ∂Pk L S x := by
  have cL := h.smooth.continuous
  have cE : Continuous fun z : Phase E => L (fl L S z).1 := cL.comp (continuous_fst.comp (cont_fl h S))
  obtain ⟨B, B0, hB⟩ := phase_bdd cE ‖x‖
  have mm : Measurable fun u : Dir E => L (fl L S (x, u)).1 := cE.measurable.comp measurable_prodMk_left
  have i1 := (int_dir mm fun u => hB (x, u) le_rfl).1
  rw [nsrc, int_Pk h S cL.measurable]
  simp only [along_one h S]
  rw [integral_sub (integrable_const _) i1, integral_const, probReal_univ, one_smul]

/-- The weight times a function of the end is integrable over the direction and the noise. -/
theorem int_prod (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (p : Par (E := E) sg a t sb Ls) (sb0 : 0 ≤ sb) (k : ℕ) {f : Phase E → ℝ}
    (hf : Gr f) (x : E) : Integrable (fun θ : Dir E × (Fin k → E) => exp (-we L sg a t k θ.2 (x, θ.1)) * f (rn L sg a t k θ.2 (x, θ.1)))
      ((unif E).prod (noise E k)) := by
  obtain ⟨mf, A, B, A0, B0, hb⟩ := hf
  obtain ⟨A₁, B₁, A10, B10, H⟩ := mom h hD sb0 Ls (S := k * t) (mul_nonneg (by positivity) p.t0) (p := 1) zero_le_one
  obtain ⟨m1, m2⟩ := meas_run2 (a := a) (t := t) h.smooth.continuous.measurable h.contScr.continuous.measurable p.lev.meas k
  have me : Measurable fun θ : Dir E × (Fin k → E) => (((x, θ.1) : Phase E), θ.2) := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have m3 : Measurable fun θ : Dir E × (Fin k → E) => exp (-we L sg a t k θ.2 (x, θ.1)) * f (rn L sg a t k θ.2 (x, θ.1)) := by
    have h1 := (m2.comp me).neg.exp
    have h2 := mf.comp (m1.comp me)
    exact h1.mul h2
  obtain ⟨A', hA'⟩ : ∃ A', A' = A * exp (B * (‖x‖ + k * t)) := ⟨_, rfl⟩
  have A0' : 0 ≤ A' := by rw [hA']; positivity
  have pt : ∀ θ : Dir E × (Fin k → E), ‖exp (-we L sg a t k θ.2 (x, θ.1)) * f (rn L sg a t k θ.2 (x, θ.1))‖ ≤ A' * exp (1 * |we L sg a t k θ.2 (x, θ.1)|) := fun θ => by
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, one_mul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul ((hb _).trans ?_) (exp_abs _) (exp_pos _).le A0'
    have := disp_run (L := L) (sg := sg) (a := a) p.t0 k θ.2 (x, θ.1)
    rw [hA']; gcongr
  have m4 : Measurable fun θ : Dir E × (Fin k → E) => A' * exp (1 * |we L sg a t k θ.2 (x, θ.1)|) := by
    have h1 : Measurable fun θ : Dir E × (Fin k → E) => we L sg a t k θ.2 (x, θ.1) := m2.comp me
    exact ((h1.abs.const_mul 1).exp).const_mul A'
  have i4 : Integrable (fun θ : Dir E × (Fin k → E) => A' * exp (1 * |we L sg a t k θ.2 (x, θ.1)|)) ((unif E).prod (noise E k)) := by
    rw [integrable_prod_iff m4.aestronglyMeasurable]
    refine ⟨.of_forall fun u => ((H sg a t p k le_rfl (x, u)).1).const_mul A', ?_⟩
    refine Integrable.of_bound (m4.norm.stronglyMeasurable.integral_prod_right' (ν := noise E k)).aestronglyMeasurable (A' * (A₁ * exp (B₁ * ‖x‖)))
      (.of_forall fun u => ?_)
    have e : ∫ ω, ‖A' * exp (1 * |we L sg a t k ω (x, u)|)‖ ∂noise E k = A' * ∫ ω, exp (1 * |we L sg a t k ω (x, u)|) ∂noise E k := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω => Real.norm_of_nonneg (by positivity))
    simp only []
    rw [e, Real.norm_of_nonneg (mul_nonneg A0' (integral_nonneg fun ω => (exp_pos _).le))]
    exact mul_le_mul_of_nonneg_left (H sg a t p k le_rfl (x, u)).2 A0'
  exact i4.mono' m3.aestronglyMeasurable (.of_forall pt)

/-- The adjoint of the kernel of `k` noisy steps. -/
theorem adj_eq (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (p : Par (E := E) sg a t sb Ls) (sb0 : 0 ≤ sb) (k : ℕ) {f : E → ℝ}
    (hf : Gr fun z : Phase E => f z.1) (x : E) :
    adj ((unif E).prod (noise E k)) (endp (gn (scr L) sg a) (DKD t) k) (eerr L (gn (scr L) sg a) (DKD t) k) f x =
      ∫ u, EW L sg a t k (fun z => f z.1) (x, u) ∂unif E := by
  have i := int_prod h hD p sb0 k hf x
  have e := integral_prod _ i
  rw [adj]
  simp only [mul_comm (f _)]
  exact e

/-- The mean of `e^{-W}` over the direction and the noise of `k` steps. -/
theorem dn_eq (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (p : Par (E := E) sg a t sb Ls) (sb0 : 0 ≤ sb) (k : ℕ) (x : E) :
    dn ((unif E).prod (noise E k)) (eerr L (gn (scr L) sg a) (DKD t) k) x = ∫ u, EW L sg a t k (fun _ => 1) (x, u) ∂unif E := by
  have i := int_prod h hD p sb0 k gr_one x
  simp only [mul_one] at i
  have e := integral_prod _ i
  rw [dn]
  simp only [EW, mul_one]
  exact e

end RTS.BiasExp
