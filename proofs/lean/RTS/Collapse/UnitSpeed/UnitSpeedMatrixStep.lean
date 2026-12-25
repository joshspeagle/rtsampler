import RTS.Collapse.UnitSpeed.RefreshDomination
import RTS.Collapse.UnitSpeed.EntropyAverageBound
import RTS.Directional.Midpoint.NoiseAsRefresh

/-!
# The unit-speed step with a matrix damping, and the size of its speed (finite step, `thm:unit-speed`)

Target `N(0, I)` in dimension `N = D`. One step rescales the velocity to its typical length `τ √D`, refreshes it, and applies the
step of `thm:midpoint` with the noise `n = R(y) g`, `g ~ N(0, I)`. Here `τ² = (1 - h²/4)⁻¹`.
`speed`: under every stationary law with a density, `E(|v| - τ √D)²` is bounded by a constant that depends only on the refresh.
The noise covariance may depend on the midpoint `y`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.SphereDirectionalStep

open Sampler ProductStart GaussOp MidpointLaw CoordPath SphereDirectionalDom SphereDirectionalEntropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Assumptions on the step size `h`, the refresh `(c, s)`, and the damping `P(y)` for the noise covariance `Z(y)/h² = R(y)²`. -/
structure Par (h c s : ℝ) (Z P R : E → E →L[ℝ] E) : Prop where
  h0 : 0 < h
  h2 : h < 2
  c0 : 0 ≤ c
  s0 : 0 < s
  cs : c ^ 2 + s ^ 2 = 1
  D : ∀ y, Damp (Z y) (P y)
  symR : ∀ y a b, ⟪R y a, b⟫ = ⟪a, R y b⟫
  sqR : ∀ y a, h ^ 2 • R y (R y a) = Z y a
  mP : Measurable fun p : E × E => P p.1 p.2
  mR : Measurable fun p : E × E => R p.1 p.2

/-- Typical speed of one coordinate, `(1 - h²/4)^{-1/2}`. -/
noncomputable def ta (h : ℝ) : ℝ := (√(1 - h ^ 2 / 4))⁻¹

theorem ta_facts {h : ℝ} (h0 : 0 < h) (h2 : h < 2) : 0 < ta h ∧ ta h ^ 2 * (1 - h ^ 2 / 4) = 1 ∧ 0 < 1 - h ^ 2 / 4 := by
  have m0 : 0 < 1 - h ^ 2 / 4 := by nlinarith
  refine ⟨by unfold ta; positivity, ?_, m0⟩
  rw [ta, inv_pow, sq_sqrt m0.le, inv_mul_cancel₀ m0.ne']

variable (E) in
/-- `√D`. -/
noncomputable def rd : ℝ := √(Module.finrank ℝ E)

theorem rd_facts [Nontrivial E] : 0 < rd E ∧ rd E ^ 2 = Module.finrank ℝ E := by
  have : 0 < Module.finrank ℝ E := Module.finrank_pos
  have h : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast this
  exact ⟨sqrt_pos.mpr h, sq_sqrt h.le⟩

/-- Rescaling to the typical speed and refresh. -/
noncomputable def refr (h c s : ℝ) (e : Dir E) (v ξ : E) : E := ta h • (c • (rd E • (dir e v : E)) + s • ξ)

/-- The step after the refresh. The noise is `R(y) g`. -/
noncomputable def kstep (h : ℝ) (P R : E → E →L[ℝ] E) (z : E × E) (g : E) : E × E :=
  next h (fun y => -y) P (z, R (z.1 + (h / 2) • z.2) g)

/-- One step of the chain. The first noise variable drives the refresh and the second one the score noise. -/
noncomputable def Ph (h c s : ℝ) (P R : E → E →L[ℝ] E) (e : Dir E) (p : (E × E) × (E × E)) : E × E :=
  kstep h P R (p.1.1, refr h c s e p.1.2 p.2.1) p.2.2

variable (E) in
/-- The law of the noise of one step. -/
noncomputable def NN : Measure (E × E) := (stdGaussian E).prod (stdGaussian E)

variable (E) in
/-- The law that the step without rescaling leaves invariant. -/
noncomputable def Pi0 (h : ℝ) : Measure (E × E) := (stdGaussian E).prod ((stdGaussian E).map fun x => ta h • x)

instance : IsProbabilityMeasure (NN E) := by unfold NN; infer_instance
instance (h : ℝ) : IsProbabilityMeasure ((stdGaussian E).map fun x => ta h • x) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
instance (h : ℝ) : IsProbabilityMeasure (Pi0 E h) := by unfold Pi0; infer_instance

variable {h c s : ℝ} {Z P R : E → E →L[ℝ] E}

theorem kstep_meas (A : Par h c s Z P R) : Measurable fun p : (E × E) × E => kstep h P R p.1 p.2 := by
  have m1 : Measurable fun p : (E × E) × E => R (p.1.1 + (h / 2) • p.1.2) p.2 :=
    A.mR.comp ((by fun_prop : Measurable fun p : (E × E) × E => p.1.1 + (h / 2) • p.1.2).prodMk measurable_snd)
  exact (measurable_next measurable_neg A.mP).comp (measurable_fst.prodMk m1)

theorem refr_meas (h c s : ℝ) (e : Dir E) : Measurable fun p : E × E => refr h c s e p.1 p.2 := by
  have m1 : Measurable fun p : E × E => (dir e p.1 : E) := measurable_subtype_coe.comp ((dir_meas e).comp measurable_fst)
  unfold refr; fun_prop

theorem Ph_meas (A : Par h c s Z P R) (e : Dir E) : Measurable (Ph h c s P R e) := by
  have m1 : Measurable fun p : (E × E) × (E × E) => refr h c s e p.1.2 p.2.1 :=
    (refr_meas h c s e).comp (measurable_fst.snd.prodMk measurable_snd.fst)
  exact (kstep_meas A).comp ((measurable_fst.fst.prodMk m1).prodMk measurable_snd.snd)

/-- The law of the scaled velocity. -/
theorem isN_scaled (h : ℝ) : IsN ((stdGaussian E).map fun x => ta h • x) 0
    fun t => ⟪(ta h ^ 2 • ContinuousLinearMap.id ℝ E) t, t⟫ := by
  have a := isN_std.affine (ta h • ContinuousLinearMap.id ℝ E) (fun t => ta h • t) (fun x t => by
    change ⟪ta h • x, t⟫ = _; rw [real_inner_smul_left, real_inner_smul_right]) 0
  have e : (fun x : E => (ta h • ContinuousLinearMap.id ℝ E) x + 0) = fun x => ta h • x := by funext x; simp
  rw [e] at a
  refine a.congr (by simp) fun t => ?_
  change ‖ta h • t‖ ^ 2 = ⟪ta h ^ 2 • t, t⟫
  rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- `thm:midpoint`(i) for the step after the refresh. -/
theorem kstep_inv (A : Par h c s Z P R) {f : E × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, ∫⁻ g, f (kstep h P R z g) ∂stdGaussian E ∂Pi0 E h = ∫⁻ z, f z ∂Pi0 E h := by
  obtain ⟨t0, t2, m0⟩ := ta_facts A.h0 A.h2
  let κ : Kernel E E := (Kernel.id ×ₖ Kernel.const E (stdGaussian E)).map fun p : E × E => R p.1 p.2
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ A.mR
  have κa : ∀ y, κ y = (stdGaussian E).map (R y) := fun y => by
    rw [Kernel.map_apply _ A.mR, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
      Measure.map_map A.mR (by fun_prop)]
    rfl
  have hκ : ∀ y, IsN (κ y) 0 fun t => ⟪Z y t, t⟫ / h ^ 2 := fun y => by
    have a := isN_std.affine (R y) (R y) (A.symR y) 0
    simp only [add_zero, map_zero] at a
    rw [κa]
    refine a.congr rfl fun t => ?_
    rw [← A.sqR y t, real_inner_smul_left, A.symR, real_inner_self_eq_norm_sq, mul_div_cancel_left₀ _
        (by have := A.h0; positivity)]
  let I : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  have inv := invariant (s := fun y : E => -y) (H := I) (K := I) (M := ta h ^ 2 • I) (m := 0) (μ := stdGaussian E)
    (ν := (stdGaussian E).map fun x => ta h • x)
    (η := (stdGaussian E).map fun x => ta h • x) A.h0.ne' (fun y => by simp [I]) A.mP A.D hκ
    (fun x y => rfl) (fun x y => rfl) (fun x y => by
      change ⟪ta h ^ 2 • x, y⟫ = ⟪x, ta h ^ 2 • y⟫
      rw [real_inner_smul_left, real_inner_smul_right])
    (fun x => rfl) (fun x => rfl) (fun x => by
      change ta h ^ 2 • x = x + (h ^ 2 / 4) • (ta h ^ 2 • x)
      rw [smul_smul]; nth_rewrite 2 [← one_smul ℝ x]; rw [← add_smul]; congr 1; linarith) (fun x => rfl)
    (isN_std.congr rfl fun t => by change _ = ⟪t, t⟫; rw [real_inner_self_eq_norm_sq]) (isN_scaled h) (isN_scaled h)
  have ap : ∀ z : E × E, ∫⁻ z', f z' ∂stepK h (fun y : E => -y) P κ z = ∫⁻ g, f (kstep h P R z g) ∂stdGaussian E := fun z => by
    have mn := measurable_next (h := h) (s := fun y : E => -y) (P := P) measurable_neg A.mP
    have m1 : Measurable fun n : E => next h (fun y => -y) P (z, n) := mn.comp measurable_prodMk_left
    have m2 : Measurable (R (z.1 + (h / 2) • z.2)) := (R _).continuous.measurable
    rw [stepK_apply measurable_neg A.mP, κa, Measure.map_map m1 m2, lintegral_map hf (m1.comp m2)]
    rfl
  change (Pi0 E h).bind _ = Pi0 E h at inv
  conv_rhs => rw [← inv]
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  exact lintegral_congr fun z => (ap z).symm

theorem dir_scale (e : Dir E) {t : ℝ} (t0 : 0 < t) (x : E) : dir e (t • x) = dir e x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero]
  · ext
    rw [dir_of e hx, dir_of e (smul_ne_zero t0.ne' hx), norm_smul, norm_of_nonneg t0.le, smul_smul]
    congr 1; field_simp

/-- One step applied to a function, as two integrals. -/
theorem Op_two (A : Par h c s Z P R) (e : Dir E) {f : E × E → ℝ≥0∞} (hf : Measurable f) (z : E × E) :
    Op (Ph h c s P R e) (NN E) f z = ∫⁻ ξ, ∫⁻ g, f (kstep h P R (z.1, refr h c s e z.2 ξ) g) ∂stdGaussian E ∂stdGaussian E := by
  have m : Measurable fun w : E × E => f (Ph h c s P R e (z, w)) := (hf.comp (Ph_meas A e)).comp measurable_prodMk_left
  exact lintegral_prod (μ := stdGaussian E) (ν := stdGaussian E) (fun w : E × E => f (Ph h c s P R e (z, w))) m.aemeasurable

/-- The exponent: squared distance of the scaled speed from `√D`. -/
noncomputable def ps (h : ℝ) (z : E × E) : ℝ := (‖z.2‖ / ta h - rd E) ^ 2 / 8

/-- One step against the exponential weight. `C` is the constant of `dominated`. -/
theorem weight [Nontrivial E] (A : Par h c s Z P R) (e : Dir E) {C : ℝ} (C1 : 1 ≤ C)
    (hC : ∀ f : E → ℝ≥0∞, Measurable f → ∫⁻ u : Dir E, ∫⁻ ξ, f (c • (rd E • (u : E)) + s • ξ) ∂stdGaussian E ∂unif E ≤
      ENNReal.ofReal C * ∫⁻ w, f w ∂stdGaussian E) {f : E × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, ENNReal.ofReal (exp (ps h z)) * Op (Ph h c s P R e) (NN E) f z ∂Pi0 E h ≤
      ENNReal.ofReal (exp (log (3 * C))) * ∫⁻ z, f z ∂Pi0 E h := by
  obtain ⟨t0, t2, m0⟩ := ta_facts A.h0 A.h2
  obtain ⟨d0, d2⟩ := rd_facts (E := E)
  let g : E × E → ℝ≥0∞ := fun z => ∫⁻ g, f (kstep h P R z g) ∂stdGaussian E
  have mg : Measurable g := (hf.comp (kstep_meas A)).lintegral_prod_right'
  have mps : Measurable (ps h : E × E → ℝ) := by unfold ps; fun_prop
  have mw : Measurable fun z : E × E => ENNReal.ofReal (exp (ps h z)) * Op (Ph h c s P R e) (NN E) f z :=
    (ENNReal.measurable_ofReal.comp (measurable_exp.comp mps)).mul (measurable_Op (Ph_meas A e) hf)
  have ms : Measurable fun x : E => ta h • x := by fun_prop
  -- the inner integral at a fixed position
  have one : ∀ x : E, ∫⁻ ζ, ENNReal.ofReal (exp (ps h (x, ta h • ζ))) *
      Op (Ph h c s P R e) (NN E) f (x, ta h • ζ) ∂stdGaussian E ≤
      ENNReal.ofReal (3 * C) * ∫⁻ w, g (x, ta h • w) ∂stdGaussian E := fun x => by
    let F : Dir E → ℝ≥0∞ := fun u => ∫⁻ ξ, g (x, ta h • (c • (rd E • (u : E)) + s • ξ)) ∂stdGaussian E
    have mF : Measurable F := by
      have : Measurable fun p : Dir E × E => g (x, ta h • (c • (rd E • (p.1 : E)) + s • p.2)) := mg.comp (by fun_prop)
      exact this.lintegral_prod_right'
    have e1 : ∀ ζ : E, ENNReal.ofReal (exp (ps h (x, ta h • ζ))) * Op (Ph h c s P R e) (NN E) f (x, ta h • ζ) =
        F (dir e ζ) * ENNReal.ofReal (exp ((‖ζ‖ - rd E) ^ 2 / 8)) := fun ζ => by
      rw [Op_two A e hf, mul_comm]
      have a : ps h (x, ta h • ζ) = (‖ζ‖ - rd E) ^ 2 / 8 := by
        simp only [ps]; rw [norm_smul, norm_of_nonneg t0.le, mul_div_cancel_left₀ _ t0.ne']
      rw [a]
      congr 1
      simp only [refr]
      rw [dir_scale e t0]
    have P1 := SphereMoments.polar e mF (g := fun r => ENNReal.ofReal (exp ((r - rd E) ^ 2 / 8))) (by fun_prop)
    simp only [e1]
    rw [P1]
    calc _ ≤ (ENNReal.ofReal C * ∫⁻ w, g (x, ta h • w) ∂stdGaussian E) * ENNReal.ofReal 3 :=
          mul_le_mul' (hC (fun w => g (x, ta h • w)) (mg.comp (by fun_prop))) (speed_exp d0 d2)
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; ring
  have C0 : 0 < 3 * C := by linarith
  rw [exp_log C0]
  have mA : Measurable fun p : E × E => ENNReal.ofReal (exp (ps h (p.1, ta h • p.2))) *
      Op (Ph h c s P R e) (NN E) f (p.1, ta h • p.2) :=
    mw.comp (by fun_prop : Measurable fun p : E × E => (p.1, ta h • p.2))
  have mB : Measurable fun p : E × E => g (p.1, ta h • p.2) := mg.comp (by fun_prop)
  calc _ = ∫⁻ x : E, ∫⁻ ζ, ENNReal.ofReal (exp (ps h (x, ta h • ζ))) * Op (Ph h c s P R e) (NN E) f (x, ta h • ζ) ∂stdGaussian E
        ∂stdGaussian E := by
        rw [Pi0, lintegral_prod _ mw.aemeasurable]
        exact lintegral_congr fun x => lintegral_map (mw.comp measurable_prodMk_left) ms
    _ ≤ ∫⁻ x : E, ENNReal.ofReal (3 * C) * ∫⁻ w, g (x, ta h • w) ∂stdGaussian E ∂stdGaussian E := lintegral_mono one
    _ = ENNReal.ofReal (3 * C) * ∫⁻ x : E, ∫⁻ w, g (x, ta h • w) ∂stdGaussian E ∂stdGaussian E :=
        lintegral_const_mul _ mB.lintegral_prod_right'
    _ = ENNReal.ofReal (3 * C) * ∫⁻ z, g z ∂Pi0 E h := by
        rw [Pi0, lintegral_prod _ mg.aemeasurable]
        congr 1
        exact lintegral_congr fun x => (lintegral_map (mg.comp measurable_prodMk_left) ms).symm
    _ = _ := by rw [kstep_inv A hf]

/-- **The speed under every stationary law with a density.** The constant depends only on the refresh. It does not depend on the
dimension, on the step or on the noise, whose covariance may change with the midpoint. -/
theorem speed {c s : ℝ} (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) : ∃ C : ℝ, 0 < C ∧ ∀ (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (h : ℝ)
    (Z P R : E → E →L[ℝ] E) (e : Dir E) (μ : Measure (E × E)) [IsProbabilityMeasure μ], Par h c s Z P R →
      Stat (Ph h c s P R e) (NN E) μ → μ ≪ Pi0 E h →
        ∫⁻ z, ENNReal.ofReal ((‖z.2‖ / ta h - rd E) ^ 2) ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨C, C1, hC⟩ := dominated s0 cs
  have L0 : 0 < log (3 * C) := log_pos (by linarith)
  refine ⟨8 * log (3 * C), by positivity, ?_⟩
  intro E _ _ _ _ _ _ h Z P R e μ _ A st ac
  obtain ⟨d0, d2⟩ := rd_facts (E := E)
  have mps : Measurable (ps h : E × E → ℝ) := by unfold ps; fun_prop
  have H := entropy (Q := Pi0 E h) (Ph_meas A e) st ac mps (fun z => by unfold ps; positivity) (L := log (3 * C))
    fun f hf => weight A e C1 (hC E (rd E) d0.le d2) hf
  have e1 : ∀ z : E × E, ENNReal.ofReal ((‖z.2‖ / ta h - rd E) ^ 2) = ENNReal.ofReal 8 * ENNReal.ofReal (ps h z) := fun z => by
    rw [← ENNReal.ofReal_mul (by norm_num), ps]; congr 1; ring
  have e2 := lintegral_const_mul (μ := μ) (ENNReal.ofReal 8)
      (f := fun z => ENNReal.ofReal (ps h z)) (ENNReal.measurable_ofReal.comp mps)
  simp only [e1]
  rw [e2, ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul_right H _

end RTS.SphereDirectionalStep
