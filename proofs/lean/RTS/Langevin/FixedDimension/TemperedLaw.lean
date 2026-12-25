import RTS.Langevin.FixedDimension.TemperedDefectOneKick
import RTS.Bias.NoisyChain.NoRefreshChain
import RTS.Dynamics.PolarGaussian.GaussianPolarStart
/-!
# The tempered law and its defect (tool for `res:finiteD`(i))

`tl c` is the law of `(c G, u)` with `G` standard Gaussian and `u` uniform. `step_law`: one step of the chain from `tl c` gives
the law with density `∫ Ψ θ a (τ ζ) (-u) dγ(ζ)`, `a = -b (x - (h/2) u)`, when `(D-1) (1-θ) b c² = h`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDLaw
open Sampler AvgKick AvgExpand AvgKickMean FinDCoef FinDDefect FinDBase GaussianStart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "nn" => (cod E : ℝ)

/-- A palindromic trajectory from `ρ` gives the law with density `e^{-W ∘ flip}`. -/
theorem rev_law {B : Type*} [MeasurableSpace B] {L : E → ℝ} (hL : Measurable L) {g : B → E → E}
    (hg : Measurable fun p : E × B => g p.2 p.1) {l : List (Sub × B)} (hl : l.reverse = l) {f : Phase E → ℝ≥0∞}
        (hf : Measurable f) :
    ∫⁻ z, f (run g l z) ∂rho L = ∫⁻ z, f z * ENNReal.ofReal (exp (-energy L g l (Sampler.flip z))) ∂rho L := by
  have mr := measurable_run' hg l
  have me : Measurable (energy L g l) := by
    unfold energy
    exact ((hL.comp (measurable_fst.comp mr.1)).sub (hL.comp measurable_fst)).add (mr.2.const_mul _)
  have mf : Measurable fun z => f z * ENNReal.ofReal (exp (-energy L g l (Sampler.flip z))) :=
    hf.mul (ENNReal.measurable_ofReal.comp (measurable_exp.comp (me.comp measurable_flip).neg))
  rw [← lintegral_energy hg hL l mf]
  refine lintegral_congr fun z => ?_
  have e : energy L g l (Sampler.flip (run g l z)) = -energy L g l z := by
    have r1 := run_reverse g l z
    have r2 := tot_reverse g l z
    rw [hl] at r1 r2
    rw [energy, r1, r2, energy]; simp only [Sampler.flip]; ring
  simp only [e]
  rw [neg_neg, mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_neg_cancel, exp_zero, ENNReal.ofReal_one, mul_one]

/-- The kick field in the scaled variable `x/c`. -/
noncomputable def fl (c h τ b : ℝ) (ζ y : E) : E := (c / h) • (-((b * c) • y) + τ • ζ)
/-- Scaling of the position. -/
def sc (c : ℝ) (z : Phase E) : Phase E := (c • z.1, z.2)
/-- The step as a list of moves. -/
noncomputable def ls (c h : ℝ) (ζ : E) : List (Sub × E) := (DKD (h / c)).map fun m => (m, ζ)

theorem field_eq {c h : ℝ} (c0 : c ≠ 0) (h0 : h ≠ 0) (τ b : ℝ) (G ζ : E) (u : Dir E) :
    (h / c) • fl c h τ b ζ (G + (h / c / 2) • (u : E)) = -(b • md h (sc c (G, u))) + τ • ζ := by
  have e : h / c * (c / h) = 1 := by field_simp
  rw [fl, smul_smul, e, one_smul, md, sc]
  congr 2
  simp only [smul_add, smul_smul]
  congr 2
  · field_simp

theorem run_ls {c h : ℝ} (c0 : c ≠ 0) (h0 : h ≠ 0) (τ b : ℝ) (z : Phase E) (ζ : E) :
    sc c (run (fl c h τ b) (ls c h ζ) z) = stp h τ b (sc c z) ζ := by
  obtain ⟨G, u⟩ := z
  simp only [ls, DKD, List.map_cons, List.map_nil, run, act]
  rw [field_eq c0 h0, stp, nd, sc]
  refine Prod.ext ?_ rfl
  simp only [md, sc, smul_add, smul_smul]
  have e : c * (h / c / 2) = h / 2 := by field_simp
  rw [e]

theorem energy_ls {c h : ℝ} (c0 : c ≠ 0) (h0 : h ≠ 0) {τ b θ : ℝ} (H : nn * (1 - θ) * b * c ^ 2 = h) (z : Phase E) (ζ : E) :
    exp (-energy (L0 : E → ℝ) (fl c h τ b) (ls c h ζ) z) = Psi θ (-(b • md h (sc c z))) (τ • ζ) z.2 := by
  obtain ⟨G, u⟩ := z
  set Y : E := G + (h / c / 2) • (u : E) with hY
  set v : Dir E := KK (-(b • md h (sc c (G, u))) + τ • ζ) u with hv
  have hm : md h (sc c (G, u)) = c • Y := by
    simp only [md, sc, hY, smul_add, smul_smul]
    congr 2; field_simp
  have en : energy (L0 : E → ℝ) (fl c h τ b) (ls c h ζ) (G, u) = L0 (Y + (h / c / 2) • (v : E)) - L0 G +
      nn * log (ZK (-(b • md h (sc c (G, u))) + τ • ζ) u) := by
    simp only [energy, ls, DKD, List.map_cons, List.map_nil, run, act, tot, lz]
    rw [field_eq c0 h0]; simp only [hY, hv]; ring
  have hG : G = Y - (h / c / 2) • (u : E) := by rw [hY]; abel
  have hL : L0 (Y + (h / c / 2) • (v : E)) - L0 G = h / c / 2 * ⟪Y, (u : E) + v⟫ := by
    rw [L0, L0]
    have e1 : ‖Y + (h / c / 2) • (v : E)‖ ^ 2 = ‖Y‖ ^ 2 + 2 * (h / c / 2 * ⟪Y, (v : E)⟫) + (h / c / 2) ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, norm_dir, mul_one, norm_eq_abs, sq_abs]
    have e2 : ‖G‖ ^ 2 = ‖Y‖ ^ 2 - 2 * (h / c / 2 * ⟪Y, (u : E)⟫) + (h / c / 2) ^ 2 := by
      rw [hG, norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_dir, mul_one, norm_eq_abs, sq_abs]
    rw [e1, e2, inner_add_right]; ring
  have hU : Ut (-(b • md h (sc c (G, u))) + τ • ζ) u = v := Ut_dir _ u
  change _ = Psi θ (-(b • md h (sc c (G, u)))) (τ • ζ) u
  rw [Psi, Jt_dir, jac, hU, ← exp_add, en, hL, hm, inner_neg_left, real_inner_smul_left, real_inner_smul_left]
  congr 1
  have : nn / 2 * (1 - θ) * (b * (c * ⟪Y, (u : E) + v⟫)) = h / c / 2 * ⟪Y, (u : E) + v⟫ := by
    rw [← H]; field_simp
  linear_combination this

/-- The tempered law. -/
noncomputable def tl (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (c : ℝ) : Measure (Phase E) := (rho (L0 : E → ℝ)).map (sc c)

theorem measurable_sc (c : ℝ) : Measurable (sc c : Phase E → Phase E) := by unfold sc; fun_prop

theorem measurable_fl (c h τ b : ℝ) : Measurable fun p : E × E => fl c h τ b p.2 p.1 := by unfold fl; fun_prop

theorem sc_flip (c : ℝ) (z : Phase E) : sc c (Sampler.flip z) = Sampler.flip (sc c z) := rfl

/-- The density of the law after one step. -/
noncomputable def Dn (h τ b θ : ℝ) (z : Phase E) : ℝ := ∫ ζ, Psi θ (-(b • md h (Sampler.flip z))) (τ • ζ)
    (Sampler.flip z).2 ∂stdGaussian E

theorem continuous_Psi3 (θ : ℝ) : Continuous fun q : E × (E × E) => Psi θ q.1 q.2.1 q.2.2 := by
  have c1 : ContDiff ℝ 0 fun q : E × (E × E) => q.1 + q.2.1 := by fun_prop
  have c2 : ContDiff ℝ 0 fun q : E × (E × E) => q.2.2 := by fun_prop
  have c3 : Continuous fun q : E × (E × E) => Jt (q.1 + q.2.1) q.2.2 := (cd_Jt c1 c2).continuous
  have c4 : Continuous fun q : E × (E × E) => Ut (q.1 + q.2.1) q.2.2 := (cd_Ut c1 c2).continuous
  have c5 : Continuous fun q : E × (E × E) => ⟪q.1, q.2.2 + Ut (q.1 + q.2.1) q.2.2⟫ :=
    continuous_fst.inner (c2.continuous.add c4)
  exact c3.mul (continuous_exp.comp (continuous_const.mul c5))

theorem measurable_Psi2 (h τ b θ : ℝ) :
    Measurable fun p : Phase E × E => Psi θ (-(b • md h (Sampler.flip p.1))) (τ • p.2) (Sampler.flip p.1).2 := by
  have m1 : Measurable fun p : Phase E × E => (Sampler.flip p.1 : Phase E) :=
    Measurable.comp (g := (Sampler.flip : Phase E → Phase E)) measurable_flip measurable_fst
  have m2 : Measurable fun p : Phase E × E => md h (Sampler.flip p.1) :=
    Measurable.comp (g := fun s : Phase E => md h s) (continuous_md h).measurable m1
  have m4 : Measurable fun p : Phase E × E => (Sampler.flip p.1 : Phase E).2 := measurable_snd.comp m1
  have m3 : Measurable fun p : Phase E × E => ((Sampler.flip p.1 : Phase E).2 : E) :=
    Measurable.comp (g := fun u : Dir E => (u : E)) measurable_subtype_coe m4
  have h2 : Measurable fun p : Phase E × E =>
      (-(b • md h (Sampler.flip p.1)), (τ • p.2, ((Sampler.flip p.1 : Phase E).2 : E))) :=
    (m2.const_smul b).neg.prodMk ((measurable_snd.const_smul τ).prodMk m3)
  have h4 := (continuous_Psi3 (E := E) θ).measurable.comp h2
  exact h4

/-- Composition with a function of two variables. -/
theorem cm2 {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W] {F : Y → Z → W}
    (hF : Measurable fun q : Y × Z => F q.1 q.2) {a : X → Y} {b : X → Z} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => F (a x) (b x) := hF.comp (ha.prodMk hb)

theorem cm1 {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W] {F : Y → W}
    (hF : Measurable F) {a : X → Y} (ha : Measurable a) : Measurable fun x => F (a x) := hF.comp ha

/-- The weight in `Dn`. -/
noncomputable def We (h τ b θ : ℝ) (z : Phase E) (ζ : E) : ℝ :=
  Psi θ (-(b • md h (Sampler.flip z))) (τ • ζ) (Sampler.flip z).2

theorem measurable_We (h τ b θ : ℝ) : Measurable fun p : Phase E × E => We h τ b θ p.1 p.2 := measurable_Psi2 h τ b θ

theorem ofReal_Dn {τ θ : ℝ} (t0 : 0 ≤ τ) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (h b : ℝ) (z : Phase E) :
    ENNReal.ofReal (Dn h τ b θ z) = ∫⁻ ζ, ENNReal.ofReal (We h τ b θ z ζ) ∂stdGaussian E :=
  ofReal_integral_eq_lintegral_ofReal (int_Psi t0 θ0 θ1 _ (Sampler.flip z).2) (.of_forall fun ζ => (Psi_pos _ _ _ _).le)

theorem step_fixed {c h : ℝ} (c0 : c ≠ 0) (h0 : h ≠ 0) {τ b θ : ℝ} (H : nn * (1 - θ) * b * c ^ 2 = h) {f : Phase E → ℝ≥0∞}
    (hf : Measurable f) (ζ : E) : ∫⁻ z, f (stp h τ b (sc c z) ζ) ∂rho L0 =
      ∫⁻ z, f (sc c z) * ENNReal.ofReal (We h τ b θ (sc c z) ζ) ∂rho L0 := by
  have hl : (ls c h ζ).reverse = ls c h ζ := by simp [ls, DKD]
  have := rev_law (measurable_L0 (E := E)) (measurable_fl (E := E) c h τ b) hl (cm1 hf (measurable_sc c))
  simp only [run_ls c0 h0] at this
  rw [this]
  refine lintegral_congr fun z => ?_
  rw [energy_ls c0 h0 H, sc_flip, We]
  rfl

instance : SFinite (rho (L0 : E → ℝ)) := by rw [rho_L0]; infer_instance

/-- **One step from the tempered law.** -/
theorem step_law {c h : ℝ} (c0 : c ≠ 0) (h0 : h ≠ 0) {τ b θ : ℝ} (t0 : 0 ≤ τ) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1)
    (H : nn * (1 - θ) * b * c ^ 2 = h) :
    PK E h τ b ∘ₘ tl E c = (tl E c).withDensity fun z => ENNReal.ofReal (Dn h τ b θ z) := by
  have mP' : Measurable fun p : Phase E × E => ENNReal.ofReal (We h τ b θ p.1 p.2) :=
    cm1 ENNReal.measurable_ofReal (measurable_We h τ b θ)
  have eD := ofReal_Dn (E := E) t0 θ0 θ1 h b
  have mD : Measurable fun z : Phase E => ENNReal.ofReal (Dn h τ b θ z) := by
    simp only [eD]; exact mP'.lintegral_prod_right'
  have ms := measurable_stp (E := E) h τ b
  have mc : Measurable fun p : Phase E × E => sc c p.1 := cm1 (measurable_sc c) measurable_fst
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ mD hf, tl,
    lintegral_map hf.lintegral_kernel (measurable_sc c), lintegral_map (mD.mul hf) (measurable_sc c)]
  simp only [lint_PK _ _ _ hf, Pi.mul_apply]
  have m1 : Measurable fun p : Phase E × E => f (stp h τ b (sc c p.1) p.2) := cm1 hf (cm2 ms mc measurable_snd)
  have m2 : Measurable fun p : Phase E × E => f (sc c p.1) * ENNReal.ofReal (We h τ b θ (sc c p.1) p.2) :=
    (cm1 hf mc).mul (cm2 (F := fun z ζ => ENNReal.ofReal (We h τ b θ z ζ)) mP' mc measurable_snd)
  rw [lintegral_lintegral_swap m1.aemeasurable]
  simp only [step_fixed c0 h0 H hf]
  rw [← lintegral_lintegral_swap m2.aemeasurable]
  refine lintegral_congr fun z => ?_
  have m3 : Measurable fun ζ : E => ENNReal.ofReal (We h τ b θ (sc c z) ζ) :=
    cm2 (F := fun z ζ => ENNReal.ofReal (We h τ b θ z ζ)) mP' measurable_const measurable_id
  rw [eD, mul_comm, ← lintegral_const_mul _ m3]

section moments
variable [Nontrivial E]

instance : IsProbabilityMeasure (rho (L0 : E → ℝ)) := by rw [rho_L0]; infer_instance

instance (c : ℝ) : IsProbabilityMeasure (tl E c) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_sc c).aemeasurable).mpr inferInstance

theorem tl_fst (c : ℝ) : (tl E c).map Prod.fst = (stdGaussian E).map fun G : E => c • G := by
  have h1 : (rho (L0 : E → ℝ)).map Prod.fst = stdGaussian E := by
    rw [rho_L0, Measure.map_fst_prod, measure_univ, one_smul]
  rw [tl, Measure.map_map measurable_fst (measurable_sc c), ← h1, Measure.map_map (measurable_const_smul c) measurable_fst]
  rfl

/-- Integrals of functions of the position. -/
theorem int_tl (c : ℝ) {f : E → ℝ} (cf : Continuous f) : (Integrable (fun z : Phase E => f z.1) (tl E c) ↔
    Integrable (fun G => f (c • G)) (stdGaussian E)) ∧ ∫ z, f z.1 ∂tl E c = ∫ G, f (c • G) ∂stdGaussian E := by
  have ms : Measurable fun G : E => c • G := measurable_const_smul c
  constructor
  · have h1 := integrable_map_measure (μ := tl E c) (f := Prod.fst) (g := f) cf.aestronglyMeasurable measurable_fst.aemeasurable
    have h2 := integrable_map_measure (μ := stdGaussian E) (f := fun G : E => c • G) (g := f) cf.aestronglyMeasurable
      ms.aemeasurable
    rw [tl_fst] at h1
    exact h1.symm.trans h2
  · have h1 := integral_map (μ := tl E c) (φ := Prod.fst) (f := f) measurable_fst.aemeasurable cf.aestronglyMeasurable
    have h2 := integral_map (μ := stdGaussian E) (φ := fun G : E => c • G) (f := f) ms.aemeasurable cf.aestronglyMeasurable
    rw [tl_fst] at h1
    exact h1.symm.trans h2

theorem Dn_nonneg (h τ b θ : ℝ) (z : Phase E) : 0 ≤ Dn h τ b θ z := integral_nonneg fun ζ => (Psi_pos _ _ _ _).le

theorem measurable_Dn {τ θ : ℝ} (h b : ℝ) : Measurable fun z : Phase E => Dn h τ b θ z := by
  have := (measurable_We (E := E) h τ b θ).stronglyMeasurable.integral_prod_right' (ν := stdGaussian E)
  exact this.measurable

end moments

end RTS.FinDLaw
