import RTS.Concentration.UTurn.SquaredCoordinateFlow
import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Dynamics.GaussianPlane.RadiusCosineChain

/-!
# Rotation-invariant laws and the refreshed chain (paper: `hyp:L`, `thm:limit-chain`)

A rotation-invariant law on `E` is the law of `|x| u` with a uniform direction `u` independent of `x` (`rot_spin`). When the
trajectory map commutes with rotations, replacing the direction of a stationary state by a fresh one gives a stationary law
that is rotation-invariant (`spin_invariant`).
-/

open MeasureTheory Measure Real ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusPolar

open Sampler Existence LargeSquare RadialChain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Rotation invariance of a law on `E`. -/
def Rot (μ : Measure E) : Prop := ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ

/-- The law of `|x| u` with `x ∼ μ` and an independent uniform direction `u`. -/
noncomputable def spin (μ : Measure E) : Measure E := (μ.prod (unif E)).map fun p => ‖p.1‖ • (p.2 : E)

theorem spin_meas : Measurable fun p : E × Dir E => ‖p.1‖ • (p.2 : E) := by fun_prop

theorem rotD_meas (g : E ≃ₗᵢ[ℝ] E) : Measurable (rotD g) :=
  (g.continuous.comp continuous_subtype_val).measurable.subtype_mk

theorem lint_rotD [Nontrivial E] (g : E ≃ₗᵢ[ℝ] E) {f : Dir E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f (rotD g u) ∂unif E = ∫⁻ u, f u ∂unif E := by
  conv_rhs => rw [← unif_rot g, lintegral_map hf (rotD_meas g)]

theorem lint_spin [Nontrivial E] {μ : Measure E} [SFinite μ] {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂spin μ = ∫⁻ x, ∫⁻ u : Dir E, f (‖x‖ • (u : E)) ∂unif E ∂μ := by
  rw [spin, lintegral_map hf spin_meas]
  exact lintegral_prod (fun p : E × Dir E => f (‖p.1‖ • (p.2 : E))) (hf.comp spin_meas).aemeasurable

instance spin_prob [Nontrivial E] {μ : Measure E} [IsProbabilityMeasure μ] : IsProbabilityMeasure (spin μ) :=
  (Measure.isProbabilityMeasure_map_iff spin_meas.aemeasurable).mpr inferInstance

theorem spin_rot [Nontrivial E] (μ : Measure E) [IsProbabilityMeasure μ] : Rot (spin μ) := by
  intro g
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have mg : Measurable (g : E → E) := g.continuous.measurable
  have hfg : Measurable fun x => f (g x) := hf.comp mg
  rw [lintegral_map hf mg, lint_spin hfg, lint_spin hf]
  refine lintegral_congr fun x => ?_
  have m : Measurable fun u : Dir E => f (‖x‖ • (u : E)) := hf.comp (by fun_prop)
  rw [← lint_rotD g m]
  refine lintegral_congr fun u => ?_
  simp only [map_smul]; rfl

/-- The characteristic function of the uniform direction depends on the norm only. -/
theorem dir_cf [Nontrivial E] {a b : E} (h : ‖a‖ = ‖b‖) :
    ∫ u : Dir E, Complex.exp (⟪(u : E), a⟫ * Complex.I) ∂unif E = ∫ u : Dir E,
        Complex.exp (⟪(u : E), b⟫ * Complex.I) ∂unif E := by
  obtain ⟨g, hg⟩ := exists_rot h
  have c : Continuous fun u : Dir E => Complex.exp (⟪(u : E), b⟫ * Complex.I) := by fun_prop
  conv_rhs => rw [← unif_rot g, integral_map (rotD_meas g).aemeasurable c.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  congr 3
  rw [← hg]; exact (g.inner_map_map _ _).symm

theorem cf_rot {μ : Measure E} (h : Rot μ) {a b : E} (hab : ‖a‖ = ‖b‖) : charFun μ a = charFun μ b := by
  obtain ⟨g, hg⟩ := exists_rot hab
  have mg : Measurable (g : E → E) := g.continuous.measurable
  have c : Continuous fun x : E => Complex.exp (⟪x, b⟫ * Complex.I) := by fun_prop
  rw [charFun_apply, charFun_apply]
  conv_rhs => rw [← h g, integral_map mg.aemeasurable c.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  congr 3
  rw [← hg]; exact (g.inner_map_map _ _).symm

/-- **Polar form of a rotation-invariant law**: `x` has the law of `|x| u` with an independent uniform direction. -/
theorem rot_spin [Nontrivial E] {μ : Measure E} [IsProbabilityMeasure μ] (h : Rot μ) : spin μ = μ := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have bd : ∀ r : ℝ, ‖Complex.exp (r * Complex.I)‖ ≤ 1 := fun r => (Complex.norm_exp_ofReal_mul_I r).le
  have c1 : Continuous fun x : E => Complex.exp (⟪x, t⟫ * Complex.I) := by fun_prop
  have c2 : Continuous fun p : E × Dir E => Complex.exp (⟪‖p.1‖ • (p.2 : E), t⟫ * Complex.I) := by fun_prop
  have c3 : Continuous fun p : Dir E × E => Complex.exp (⟪p.2, ‖t‖ • (p.1 : E)⟫ * Complex.I) := by fun_prop
  have L : charFun (spin μ) t = ∫ x, ∫ u : Dir E, Complex.exp (⟪(u : E), ‖x‖ • t⟫ * Complex.I) ∂unif E ∂μ := by
    rw [charFun_apply, spin, integral_map spin_meas.aemeasurable c1.aestronglyMeasurable,
      integral_prod _ (Integrable.of_bound c2.aestronglyMeasurable 1 (ae_of_all _ fun p => bd _))]
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun u => ?_))
    simp only
    rw [real_inner_smul_left, real_inner_smul_right]
  have Rr : charFun μ t = ∫ x, ∫ u : Dir E, Complex.exp (⟪(u : E), ‖t‖ • x⟫ * Complex.I) ∂unif E ∂μ := by
    have e : ∀ u : Dir E, charFun μ t = ∫ x, Complex.exp (⟪x, ‖t‖ • (u : E)⟫ * Complex.I) ∂μ := fun u => by
      rw [← charFun_apply]; exact cf_rot h (by rw [norm_smul, norm_norm, norm_dir, mul_one])
    calc charFun μ t = ∫ _ : Dir E, charFun μ t ∂unif E := by simp
      _ = ∫ u : Dir E, ∫ x, Complex.exp (⟪x, ‖t‖ • (u : E)⟫ * Complex.I) ∂μ ∂unif E :=
          integral_congr_ae (ae_of_all _ fun u => e u)
      _ = ∫ x, ∫ u : Dir E, Complex.exp (⟪x, ‖t‖ • (u : E)⟫ * Complex.I) ∂unif E ∂μ :=
          integral_integral_swap (f := fun (u : Dir E) (x : E) => Complex.exp (⟪x, ‖t‖ • (u : E)⟫ * Complex.I))
            (Integrable.of_bound c3.aestronglyMeasurable 1 (ae_of_all _ fun p => bd _))
      _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun u => ?_))
          simp only
          rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  rw [L, Rr]
  refine integral_congr_ae (ae_of_all _ fun x => dir_cf ?_)
  rw [norm_smul, norm_smul, norm_norm, norm_norm, mul_comm]

/-- A trajectory map that commutes with rotations. -/
def Equiv (Ψ : Phase E → Phase E) : Prop := ∀ (g : E ≃ₗᵢ[ℝ] E) z, Ψ (rotS g z) = rotS g (Ψ z)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Drifts and kicks with a radial field commute with rotations. -/
theorem run_rot {B : Type*} (c : ℝ) (l : List (Sub × B)) (g : E ≃ₗᵢ[ℝ] E) (z : Phase E) :
    run (fun _ : B => pull c) l (rotS g z) = rotS g (run (fun _ : B => pull c) l z) := by
  induction l generalizing z with
  | nil => rfl
  | cons m l ih =>
    obtain ⟨m, b⟩ := m
    change run _ l (act _ (m, b) (rotS g z)) = rotS g (run _ l (act _ (m, b) z))
    rw [← ih]
    congr 1
    cases m with
    | drift a =>
      change (g z.1 + a • g (z.2 : E), rotD g z.2) = (g (z.1 + a • (z.2 : E)), rotD g z.2)
      rw [map_add, map_smul]
    | kick a =>
      change (g z.1, KK (a • pull c (g z.1)) (rotD g z.2)) = (g z.1, rotD g (KK (a • pull c z.1) z.2))
      rw [← KK_rot, pull, pull, map_smul, map_smul]

variable {Ψ : Phase E → Phase E}

theorem lint_ends (hΨ : Measurable Ψ) {f : E → ℝ≥0∞} (hf : Measurable f) (x : E) :
    ∫⁻ y, f y ∂ends Ψ x = ∫⁻ u, f (Ψ (x, u)).1 ∂unif E := by
  have m : Measurable fun u : Dir E => (Ψ (x, u)).1 := measurable_fst.comp (hΨ.comp measurable_prodMk_left)
  rw [ends_apply hΨ, lintegral_map hf m]

theorem ends_rot [Nontrivial E] (hΨ : Measurable Ψ) (he : Equiv Ψ) (g : E ≃ₗᵢ[ℝ] E) {f : E → ℝ≥0∞} (hf : Measurable f) (x : E) :
    ∫⁻ y, f y ∂ends Ψ (g x) = ∫⁻ y, f (g y) ∂ends Ψ x := by
  have mg : Measurable (g : E → E) := g.continuous.measurable
  have m : Measurable fun u : Dir E => f (Ψ (g x, u)).1 := hf.comp (measurable_fst.comp (hΨ.comp measurable_prodMk_left))
  rw [lint_ends hΨ hf, lint_ends hΨ (f := fun y => f (g y)) (hf.comp mg), ← lint_rotD g m]
  refine lintegral_congr fun u => ?_
  have := congrArg Prod.fst (he g (x, u))
  exact congrArg f this

/-- **A stationary law can be made rotation-invariant**, with the same law of the radius. -/
theorem spin_invariant [Nontrivial E] (hΨ : Measurable Ψ) (he : Equiv Ψ) {μ : Measure E} [IsProbabilityMeasure μ]
    (inv : (ends Ψ).Invariant μ) : (ends Ψ).Invariant (spin μ) := by
  have mk := ends_markov hΨ
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (spin μ).bind (ends Ψ) := ⟨_, rfl⟩
  have pν : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have B : ∀ (ρ : Measure E) {f : E → ℝ≥0∞}, Measurable f → ∫⁻ y, f y ∂ρ.bind (ends Ψ) = ∫⁻ x, ∫⁻ y, f y ∂ends Ψ x ∂ρ :=
    fun ρ f hf => lintegral_bind (ends Ψ).aemeasurable hf.aemeasurable
  -- the law after one trajectory is rotation-invariant
  have rν : Rot ν := fun g => by
    have mg : Measurable (g : E → E) := g.continuous.measurable
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have mP : Measurable fun x => ∫⁻ y, f y ∂ends Ψ x := hf.lintegral_kernel
    have hfg : Measurable fun x => f (g x) := hf.comp mg
    rw [lintegral_map hf mg, hν, B _ hfg, B _ hf]
    conv_rhs => rw [← spin_rot μ g, lintegral_map mP mg]
    exact lintegral_congr fun x => (ends_rot hΨ he g hf x).symm
  -- radial functions have the same mean under `ν` and `μ`
  have rad : ∀ H : E → ℝ≥0∞, Measurable H → (∀ x y, ‖x‖ = ‖y‖ → H x = H y) → ∫⁻ x, H x ∂ν = ∫⁻ x, H x ∂μ := fun H mH hH => by
    have mP : Measurable fun x => ∫⁻ y, H y ∂ends Ψ x := mH.lintegral_kernel
    have rP : ∀ x y, ‖x‖ = ‖y‖ → ∫⁻ z, H z ∂ends Ψ x = ∫⁻ z, H z ∂ends Ψ y := fun x y hxy => by
      obtain ⟨g, hg⟩ := exists_rot hxy
      rw [← hg, ends_rot hΨ he g mH]
      exact lintegral_congr fun z => hH _ _ (g.norm_map z).symm
    calc ∫⁻ x, H x ∂ν = ∫⁻ x, ∫⁻ u : Dir E, ∫⁻ y, H y ∂ends Ψ (‖x‖ • (u : E)) ∂unif E ∂μ := by rw [hν, B _ mH, lint_spin mP]
      _ = ∫⁻ x, ∫⁻ y, H y ∂ends Ψ x ∂μ := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_congr fun u : Dir E => rP (‖x‖ • (u : E)) x (by rw [norm_smul, norm_norm, norm_dir, mul_one])]
          simp
      _ = ∫⁻ x, H x ∂μ := by
          rw [← B _ mH]
          have e : μ.bind (ends Ψ) = μ := inv
          rw [e]
  change (spin μ).bind (ends Ψ) = spin μ
  rw [← hν, ← rot_spin rν]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lint_spin hf, lint_spin hf]
  have mf : Measurable fun p : E × Dir E => f (‖p.1‖ • (p.2 : E)) := hf.comp spin_meas
  refine rad _ mf.lintegral_prod_right' fun x y hxy => ?_
  rw [hxy]

end RTS.RadiusPolar
