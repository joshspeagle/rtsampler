import RTS.Concentration.FixedStep.RotationalSymmetry
import RTS.Bias.RadialTargets.RefreshedChainKernel
import RTS.Bias.AveragedStep.KickRapidityExpansion
/-!
# The chain without partial refreshment (tool for `res:finiteD`(i))

For `ν = 0` the step of `NoisyStep` is `stp h τ b`: a drift of length `h/2`, a kick with the field `-b Y + τ ζ`, a drift of
length `h/2`, with `b = κ h` and `τ = κ h σ / √D` (`step_eq`). `PK` is its kernel and `QK` the kernel of the pair `(|x|², x·u)`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDBase
open Sampler NoisyStep StepMoments Existence AvgKick BiasKernel TextNoiseSym

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The midpoint of the step. -/
noncomputable def md (h : ℝ) (s : E × Dir E) : E := s.1 + (h / 2) • (s.2 : E)
/-- The new direction. -/
noncomputable def nd (h τ b : ℝ) (s : E × Dir E) (ζ : E) : Dir E := KK (-(b • md h s) + τ • ζ) s.2
/-- One step of the chain without refreshment. -/
noncomputable def stp (h τ b : ℝ) (s : E × Dir E) (ζ : E) : E × Dir E :=
  (md h s + (h / 2) • (nd h τ b s ζ : E), nd h τ b s ζ)

theorem nrm_self (u : Dir E) : nrm u (u : E) = u := by
  have hu : (u : E) ≠ 0 := by rw [← norm_ne_zero_iff, norm_dir]; exact one_ne_zero
  apply Subtype.ext
  rw [nrm_coe hu, norm_dir, inv_one, one_smul]

theorem step_eq (h σ d κ : ℝ) (s : E × Dir E) (ω : E × E) :
    step h σ d κ 0 s ω = stp h (κ * h * (σ / d)) (κ * h) s ω.1 := by
  have e : dirK h σ d κ s.1 s.2 ω.1 = nd h (κ * h * (σ / d)) (κ * h) s ω.1 := by
    rw [dirK, nd, smul_add, smul_neg, smul_smul, mid, md]
  rw [step, stp, e, zero_smul, add_zero, nrm_self, mid, md]

theorem md_rot (g : E ≃ₗᵢ[ℝ] E) (h : ℝ) (s : E × Dir E) : md h (rotS g s) = g (md h s) := by
  simp [md, rotS, rotD]

theorem nd_rot (g : E ≃ₗᵢ[ℝ] E) (h τ b : ℝ) (s : E × Dir E) (ζ : E) :
    nd h τ b (rotS g s) (g ζ) = rotD g (nd h τ b s ζ) := by
  rw [nd, md_rot, nd, ← KK_rot]
  congr 1
  simp

theorem stp_rot (g : E ≃ₗᵢ[ℝ] E) (h τ b : ℝ) (s : E × Dir E) (ζ : E) :
    stp h τ b (rotS g s) (g ζ) = rotS g (stp h τ b s ζ) := by
  rw [stp, md_rot, nd_rot, stp, rotS]
  simp [rotD]

theorem norm_stp {h : ℝ} (h0 : 0 ≤ h) (τ b : ℝ) (s : E × Dir E) (ζ : E) : |‖(stp h τ b s ζ).1‖ - ‖s.1‖| ≤ h := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have : (stp h τ b s ζ).1 - s.1 = (h / 2) • (s.2 : E) + (h / 2) • (nd h τ b s ζ : E) := by rw [stp, md]; simp only; abel
  rw [this]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, norm_dir, norm_dir, norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h / 2)]; ring

variable [FiniteDimensional ℝ E]

theorem continuous_KK : Continuous fun p : E × Dir E => KK p.1 p.2 := by
  have h0 : Continuous fun p : E × E => Ut p.1 p.2 := (contDiff_Ut (n := 0)).continuous
  have h1 : Continuous fun p : E × Dir E => (p.1, (p.2 : E)) := by fun_prop
  have h : Continuous fun p : E × Dir E => Ut p.1 (p.2 : E) :=
    Continuous.comp (g := fun p : E × E => Ut p.1 p.2) (f := fun p : E × Dir E => (p.1, (p.2 : E))) h0 h1
  have h2 : Continuous fun p : E × Dir E => (KK p.1 p.2 : E) := h.congr fun p => Ut_dir p.1 p.2
  exact continuous_induced_rng.mpr h2

theorem continuous_md (h : ℝ) : Continuous fun s : E × Dir E => md h s := by unfold md; fun_prop

theorem continuous_nd (h τ b : ℝ) : Continuous fun p : (E × Dir E) × E => nd h τ b p.1 p.2 := by
  have h1 : Continuous fun p : (E × Dir E) × E => md h p.1 := (continuous_md h).comp continuous_fst
  have h2 : Continuous fun p : (E × Dir E) × E => -(b • md h p.1) + τ • p.2 := by
    exact ((h1.const_smul b).neg).add (continuous_snd.const_smul τ)
  have h3 : Continuous fun p : (E × Dir E) × E => p.1.2 := continuous_snd.comp continuous_fst
  simp only [nd]
  exact Continuous.comp (g := fun p : E × Dir E => KK p.1 p.2)
    (f := fun p : (E × Dir E) × E => (-(b • md h p.1) + τ • p.2, p.1.2)) continuous_KK (h2.prodMk h3)

theorem continuous_stp (h τ b : ℝ) : Continuous fun p : (E × Dir E) × E => stp h τ b p.1 p.2 := by
  have h1 : Continuous fun p : (E × Dir E) × E => md h p.1 := (continuous_md h).comp continuous_fst
  have h2 := continuous_nd (E := E) h τ b
  have h3 : Continuous fun p : (E × Dir E) × E => (nd h τ b p.1 p.2 : E) := continuous_subtype_val.comp h2
  simp only [stp]
  exact (h1.add (h3.const_smul (h / 2))).prodMk h2

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_stp (h τ b : ℝ) : Measurable fun p : (E × Dir E) × E => stp h τ b p.1 p.2 :=
  (continuous_stp h τ b).measurable

/-- The kernel of the chain. -/
noncomputable def PK (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (h τ b : ℝ) : Kernel (E × Dir E) (E × Dir E) := ker (stdGaussian E) fun p => stp h τ b p.1 p.2

instance (h τ b : ℝ) : IsMarkovKernel (PK E h τ b) := markov_ker (measurable_stp h τ b)

theorem lint_PK (h τ b : ℝ) {f : E × Dir E → ℝ≥0∞} (hf : Measurable f) (s : E × Dir E) :
    ∫⁻ y, f y ∂PK E h τ b s = ∫⁻ ζ, f (stp h τ b s ζ) ∂stdGaussian E := lintegral_ker (measurable_stp h τ b) hf s

theorem int_PK (h τ b : ℝ) {f : E × Dir E → ℝ} (hf : Measurable f) (s : E × Dir E) :
    ∫ y, f y ∂PK E h τ b s = ∫ ζ, f (stp h τ b s ζ) ∂stdGaussian E := integral_ker (measurable_stp h τ b) hf s

/-- Stationary laws of the chain are the stationary laws of the kernel. -/
theorem stationary_iff (h σ d κ : ℝ) (μ : Measure (E × Dir E)) [SFinite μ] :
    Stationary h σ d κ 0 μ ↔ PK E h (κ * h * (σ / d)) (κ * h) ∘ₘ μ = μ := by
  have key : (μ.prod (NL E)).map (fun p => step h σ d κ 0 p.1 p.2) = PK E h (κ * h * (σ / d)) (κ * h) ∘ₘ μ := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have m0 : Measurable fun p : (E × Dir E) × (E × E) => f (step h σ d κ 0 p.1 p.2) := hf.comp measurable_step
    rw [lintegral_map hf measurable_step, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
      lintegral_prod _ m0.aemeasurable]
    refine lintegral_congr fun s => ?_
    rw [lint_PK _ _ _ hf, NL]
    have m : Measurable fun ζ => f (stp h (κ * h * (σ / d)) (κ * h) s ζ) :=
      hf.comp ((measurable_stp _ _ _).comp measurable_prodMk_left)
    calc ∫⁻ ω, f (step h σ d κ 0 s ω) ∂(stdGaussian E).prod (stdGaussian E) =
          ∫⁻ ω : E × E, f (stp h (κ * h * (σ / d)) (κ * h) s ω.1) ∂(stdGaussian E).prod (stdGaussian E) :=
          lintegral_congr fun ω => by rw [step_eq]
      _ = _ := by
        have m1 : Measurable fun ω : E × E => f (stp h (κ * h * (σ / d)) (κ * h) s ω.1) := m.comp measurable_fst
        rw [lintegral_prod _ m1.aemeasurable]; simp
  rw [Stationary, key]

theorem PK_inv (g : E ≃ₗᵢ[ℝ] E) (h τ b : ℝ) (s : E × Dir E) : PK E h τ b (rotS g s) = (PK E h τ b s).map (rotS g) := by
  have mg := (continuous_rotS g).measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hg : Measurable fun s => f (rotS g s) := hf.comp mg
  rw [lintegral_map hf mg, lint_PK _ _ _ hf, lint_PK _ _ _ hg]
  have m : Measurable fun ζ => f (stp h τ b (rotS g s) ζ) := hf.comp ((measurable_stp _ _ _).comp measurable_prodMk_left)
  rw [← AvgExpand.mean_map g m]
  simp only [stp_rot]

/-- The kernel of the pair `(|x|², x·u)`. -/
noncomputable def QK (u n : Dir E) (h τ b : ℝ) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  ker (stdGaussian E) fun p => obs (stp h τ b (sec u n p.1) p.2)

theorem measurable_pair (u n : Dir E) (h τ b : ℝ) :
    Measurable fun p : (ℝ × ℝ) × E => obs (stp h τ b (sec u n p.1) p.2) :=
  measurable_obs.comp ((measurable_stp h τ b).comp (((measurable_sec u n).comp measurable_fst).prodMk measurable_snd))

instance (u n : Dir E) (h τ b : ℝ) : IsMarkovKernel (QK u n h τ b) := markov_ker (measurable_pair u n h τ b)

theorem lint_QK (u n : Dir E) (h τ b : ℝ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (z : ℝ × ℝ) :
    ∫⁻ y, f y ∂QK u n h τ b z = ∫⁻ ζ, f (obs (stp h τ b (sec u n z) ζ)) ∂stdGaussian E :=
  lintegral_ker (measurable_pair u n h τ b) hf z

theorem obs_valid (s : E × Dir E) : (obs s).2 ^ 2 ≤ (obs s).1 := obs_le s

variable {u n : Dir E}

/-- The pair is a Markov chain. -/
theorem PK_obs (hun : ⟪(u : E), (n : E)⟫ = 0) (h τ b : ℝ) (s : E × Dir E) :
    (PK E h τ b s).map obs = QK u n h τ b (obs s) := by
  obtain ⟨g, hg⟩ := exists_rot (obs_sec hun (obs_valid s))
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have ho : Measurable fun s : E × Dir E => f (obs s) := hf.comp measurable_obs
  rw [lintegral_map hf measurable_obs, ← hg, PK_inv, lintegral_map ho (continuous_rotS g).measurable]
  simp only [obs_rot]
  rw [lint_PK _ _ _ ho, lint_QK _ _ _ _ _ hf, obs_sec hun (obs_valid s)]

theorem PK_pow_obs (hun : ⟪(u : E), (n : E)⟫ = 0) (h τ b : ℝ) (N : ℕ) (s : E × Dir E) :
    ((PK E h τ b ^ N) s).map obs = (QK u n h τ b ^ N) (obs s) := by
  induction N with
  | zero =>
    change (Kernel.id s).map obs = Kernel.id (obs s)
    rw [Kernel.id_apply, Kernel.id_apply, Measure.map_dirac' measurable_obs]
  | succ N ih =>
    rw [BiasHarris.pow_apply', BiasHarris.pow_apply', ← ih]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have ho : Measurable fun s : E × Dir E => f (obs s) := hf.comp measurable_obs
    rw [lintegral_map hf measurable_obs, Measure.lintegral_bind (Kernel.aemeasurable _) ho.aemeasurable,
      Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable, lintegral_map hf.lintegral_kernel measurable_obs]
    refine lintegral_congr fun s' => ?_
    rw [← PK_obs hun, lintegral_map hf measurable_obs]

/-- The pair of a stationary state is stationary. -/
theorem obs_stationary (hun : ⟪(u : E), (n : E)⟫ = 0) (h τ b : ℝ) {μ : Measure (E × Dir E)}
    (hμ : PK E h τ b ∘ₘ μ = μ) : QK u n h τ b ∘ₘ (μ.map obs) = μ.map obs := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have ho : Measurable fun s : E × Dir E => f (obs s) := hf.comp measurable_obs
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable, lintegral_map hf.lintegral_kernel measurable_obs,
    lintegral_map hf measurable_obs]
  conv_rhs => rw [← hμ]
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) ho.aemeasurable]
  refine lintegral_congr fun s' => ?_
  rw [← PK_obs hun, lintegral_map hf measurable_obs]

end RTS.FinDBase
