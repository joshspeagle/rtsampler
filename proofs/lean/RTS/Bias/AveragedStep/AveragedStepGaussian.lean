import RTS.Bias.AveragedStep.SphericalLaplacian
import RTS.Bias.AveragedStep.AveragedStepExamples
import RTS.Bias.AveragedStep.CoinScheme
import RTS.Bias.Shadow.ShadowGaussianFourthOrder

/-!
# The averaged step on the standard Gaussian (paper: `thm:averaged`, `lem:g4`, `lem:onestep-noise`, `res:schemes`,
`prop:friction`)

Every theorem on the averaged step is applied to `L0 x = ‖x‖²/2 + const`, whose score is `-x` and whose Hessian is the
identity. All hypotheses hold, and all coefficients are explicit.

* `friction_limit`: the generator per unit arc under friction scaling, for every target of `prop:friction`.
* `friction_gauss`: the noise damps the velocity component `a·u` at the rate `σ² c h / 2` per unit arc.
* `averaged_gauss`, `g4_gauss`, `noise_gauss`: `thm:averaged`, `lem:g4` and `lem:onestep-noise`.
* `schemes_gauss`, `coin_gauss`: `res:schemes` for KDK, for the fourth-order composition and for the random scheme.
-/

open Real MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgInst

open Sampler AvgStep AvgSource AvgOneStep AvgTemper AvgFriction AvgAdjoint AvgG4 AvgFourth ShadowThm GaussianStart FlowSteps
open FlowMap AvgSchemes AvgWord AvgLapQ AvgExample AvgShadowNoise AvgCoin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

/-- **Generator under friction scaling.** If `σ(h)² h = Γ` for all steps, then `(𝓕_σ - I) f / h` converges to
`(𝒜 + ℬ + ½ Γ c² Δ_S) f` as `h → 0`. -/
theorem friction_limit {c : ℝ} (c0 : 0 ≤ c) {s : E → E} (hs : ContDiff ℝ 2 s) {f : E × E → ℝ} (hf : ContDiff ℝ 4 f)
    {Γ : ℝ} (Γ0 : 0 ≤ Γ) {σ : ℝ → ℝ} (σ0 : ∀ h, 0 ≤ σ h) (hσ : ∀ h, 0 < h → σ h ^ 2 * h = Γ) (z : Phase E) :
    Tendsto (fun h => h⁻¹ * (Fn c s (σ h) h f z - f (emb z))) (𝓝[>] 0)
      (𝓝 (opA f (emb z) + opB c s f (emb z) + 1 / 2 * Γ * c ^ 2 * lapS f z)) := by
  obtain ⟨C, C0, H⟩ := friction_ii c0 hs hf ‖z.1‖ Γ0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have k : Tendsto (fun h : ℝ => C * h) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => C * h) (𝓝 0) (𝓝 (C * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun h => norm_nonneg _) ?_ k
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with h hh
  have hp : 0 < h := hh.1
  have b := H z h (σ h) le_rfl hp.le hh.2 (σ0 h) (hσ h hp).le
  have e : h⁻¹ * (Fn c s (σ h) h f z - f (emb z)) - (opA f (emb z) + opB c s f (emb z) + 1 / 2 * Γ * c ^ 2 * lapS f z) =
      h⁻¹ * (Fn c s (σ h) h f z - f (emb z) - h * (opA f (emb z) + opB c s f (emb z)) -
        1 / 2 * σ h ^ 2 * c ^ 2 * h ^ 2 * lapS f z) := by
    rw [← hσ h hp]; field_simp; ring
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  calc h⁻¹ * _ ≤ h⁻¹ * (C * h ^ 2) := by gcongr
    _ = C * h := by field_simp

/-- The velocity component `a·u` as a function of position and velocity. -/
noncomputable def coor (a : E) (p : E × E) : ℝ := ⟪a, p.2⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cd_coor (a : E) {n : WithTop ℕ∞} : ContDiff ℝ n (coor a) := contDiff_const.inner ℝ contDiff_snd

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fd_coor (a : E) (p v : E × E) : fderiv ℝ (coor a) p v = ⟪a, v.2⟫ := by
  have h : HasFDerivAt (coor a) ((innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ E E)) p :=
    ((innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt
  rw [h.fderiv]; rfl

theorem inv_mul_cod (hD : 2 ≤ Module.finrank ℝ E) : nn⁻¹ * nn = 1 := inv_mul_cancel₀ (cod_ne hD)

/-- **`prop:friction` on the standard Gaussian.** One averaged step changes `a·u` by the clean part and by
`-½ σ² c h² (a·u)`, uniformly for `σ² h ≤ Γ`. -/
theorem friction_gauss (hD : 2 ≤ Module.finrank ℝ E) (a : E) (R : ℝ) {Γ : ℝ} (Γ0 : 0 ≤ Γ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ^ 2 * h ≤ Γ →
      |Fn nn⁻¹ (scr L0) σ h (coor a) z - ⟪a, (z.2 : E)⟫ - h * (nn⁻¹ * (⟪(z.2 : E), z.1⟫ * ⟪a, (z.2 : E)⟫ - ⟪a, z.1⟫)) +
        1 / 2 * σ ^ 2 * nn⁻¹ * h ^ 2 * ⟪a, (z.2 : E)⟫| ≤ C * h ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hs : ContDiff ℝ 2 (scr (L0 : E → ℝ)) := by rw [ShadowGauss.scr_L0]; exact contDiff_neg
  obtain ⟨C, C0, H⟩ := friction_ii (c := nn⁻¹) (by positivity) hs (cd_coor a) R Γ0
  refine ⟨C, C0, fun z h σ hz h0 h1 s0 hΓ => ?_⟩
  have b := H z h σ hz h0 h1 s0 hΓ
  have e1 : opA (coor a) (emb z) = 0 := by rw [opA, fd_coor]; simp
  have e2 : opB nn⁻¹ (scr L0) (coor a) (emb z) = nn⁻¹ * (⟪(z.2 : E), z.1⟫ * ⟪a, (z.2 : E)⟫ - ⟪a, z.1⟫) := by
    rw [opB, fd_coor, ShadowGauss.scr_L0]
    simp only [emb, inner_smul_right, inner_sub_right, inner_neg_right]
    ring
  have e3 : lapS (coor a) z = -(nn * ⟪a, (z.2 : E)⟫) := lapS_lin a z
  rw [e1, e2, e3, zero_add] at b
  refine le_trans (le_of_eq ?_) b
  congr 1
  have : coor a (emb z) = ⟪a, (z.2 : E)⟫ := rfl
  rw [this]
  linear_combination (-(1 / 2 * σ ^ 2 * nn⁻¹ * h ^ 2 * ⟪a, (z.2 : E)⟫)) * inv_mul_cod hD

/-- **`thm:averaged` on the standard Gaussian**, with the function `a·u` in part (i). -/
theorem averaged_gauss (hD : 2 ≤ Module.finrank ℝ E) (a : E) (m R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h : ℝ),
    ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 →
      (∀ σ, 0 ≤ σ → σ * h ≤ T → |Fn nn⁻¹ (scr L0) σ h (coor a) z - Fn nn⁻¹ (scr L0) 0 h (coor a) z +
        1 / 2 * σ ^ 2 * nn⁻¹ * h ^ 2 * ⟪a, (z.2 : E)⟫| ≤ C * ((σ * h) ^ 4 + σ ^ 2 * h ^ 3)) ∧
      |L1s nn⁻¹ (scr L0) h (r0 L0) z - nn⁻¹ * h ^ 3 / 12 * (⟪z.1, (z.2 : E)⟫ * exp (-L0 z.1))| ≤ C * h ^ 4 ∧
      |L1s nn⁻¹ (scr L0) h (r0 L0) z - nn⁻¹ * h ^ 2 / 12 *
        ((L0 z.1 - m) * rho0 L0 z - pf L0 h (fun z => (L0 z.1 - m) * rho0 L0 z) z)| ≤ C * h ^ 4 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hs : Continuous (scr (L0 : E → ℝ)) := by rw [ShadowGauss.scr_L0]; exact continuous_neg
  have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
  obtain ⟨C₁, C10, h1⟩ := averaged_i cN hs (cd_coor a) R T
  obtain ⟨C₂, C20, h2⟩ := L1_leading cN hs (cd_coor a) R
  obtain ⟨C₃, C30, h3⟩ := averaged_ii (E := E) cd_L0 hD R
  obtain ⟨C₄, C40, h4⟩ := averaged_iii (E := E) cd_L0 hD m R
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, fun z h hz h0 hh => ⟨fun σ s0 sT => ?_, ?_, ?_⟩⟩
  · have b1 := h1 z h σ hz h0 hh s0 sT
    have b2 := h2 z h hz h0 hh
    have e3 : lapS (coor a) z = -(nn * ⟪a, (z.2 : E)⟫) := lapS_lin a z
    rw [e3] at b2
    set A := Fn nn⁻¹ (scr L0) σ h (coor a) z - Fn nn⁻¹ (scr L0) 0 h (coor a) z
    set B := L1 nn⁻¹ (scr L0) h (coor a) z
    have e : A + 1 / 2 * σ ^ 2 * nn⁻¹ * h ^ 2 * ⟪a, (z.2 : E)⟫ =
        (A - σ ^ 2 * B) + σ ^ 2 * (B - 1 / 2 * nn⁻¹ ^ 2 * h ^ 2 * -(nn * ⟪a, (z.2 : E)⟫)) := by
      linear_combination (-(1 / 2 * σ ^ 2 * nn⁻¹ * h ^ 2 * ⟪a, (z.2 : E)⟫)) * inv_mul_cod hD
    rw [e]
    have p1 : 0 ≤ (σ * h) ^ 4 := by positivity
    have p2 : 0 ≤ σ ^ 2 * h ^ 3 := by positivity
    calc _ ≤ |A - σ ^ 2 * B| + |σ ^ 2 * (B - 1 / 2 * nn⁻¹ ^ 2 * h ^ 2 * -(nn * ⟪a, (z.2 : E)⟫))| := abs_add_le _ _
      _ ≤ C₁ * (σ * h) ^ 4 + σ ^ 2 * (C₂ * h ^ 3) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]; gcongr
      _ ≤ _ := by nlinarith [mul_nonneg C10 p2, mul_nonneg C20 p1, mul_nonneg C30 p1, mul_nonneg C30 p2, mul_nonneg C40 p1,
          mul_nonneg C40 p2]
  · have b := h3 z h hz h0 hh
    rw [show ⟪scr L0 z.1, (z.2 : E)⟫ = -⟪z.1, (z.2 : E)⟫ by rw [ShadowGauss.scr_L0]; exact inner_neg_left _ _] at b
    have p : 0 ≤ h ^ 4 := by positivity
    refine (le_of_eq ?_).trans (b.trans (mul_le_mul_of_nonneg_right (by linarith) p))
    congr 1; ring
  · exact (h4 z h hz h0 hh).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

omit [MeasurableSpace E] [BorelSpace E] in
theorem hu_L0 (x : E) (u : Dir E) : hu L0 x u = 1 := by
  rw [hu, ShadowGauss.Hess_L0]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
theorem th_L0 (x : E) : th (L0 : E → ℝ) x = Module.finrank ℝ E := by
  rw [th, ShadowGauss.Hess_L0]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- `g₄ = c³/12 (D (u·x)² - |x|²)` for the standard Gaussian. -/
theorem g4_L0 (x : E) (u : Dir E) :
    g4 L0 x u = nn⁻¹ ^ 3 / 12 * ((Module.finrank ℝ E : ℝ) * ⟪x, (u : E)⟫ ^ 2 - ‖x‖ ^ 2) := by
  rw [g4, hu_L0, th_L0, ShadowGauss.scr_L0]
  simp only [inner_neg_left, norm_neg, neg_sq]
  ring

/-- **`lem:g4` on the standard Gaussian.** -/
theorem g4_gauss (hD : 2 ≤ Module.finrank ℝ E) (m R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h : ℝ),
    ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 →
    |L1s nn⁻¹ (scr L0) h (r0 L0) z - nn⁻¹ * h ^ 2 / 12 *
      ((L0 z.1 - m) * rho0 L0 z - pf L0 h (fun z => (L0 z.1 - m) * rho0 L0 z) z) -
        h ^ 4 * (nn⁻¹ ^ 3 / 12 * ((Module.finrank ℝ E : ℝ) * ⟪z.1, (z.2 : E)⟫ ^ 2 - ‖z.1‖ ^ 2)) * exp (-L0 z.1)| ≤ C * h ^ 5 := by
  obtain ⟨C, C0, H⟩ := lem_g4 (E := E) cd_L0 hD m R
  refine ⟨C, C0, fun z h hz h0 h1 => ?_⟩
  have := H z h hz h0 h1
  rwa [g4_L0] at this

/-- **`lem:onestep-noise` on the standard Gaussian.** The term of order `σ² h⁴` that is left is `e₄ = 0`. -/
theorem noise_gauss (hD : 2 ≤ Module.finrank ℝ E) (m : ℝ) {R : ℝ} (R0 : 0 ≤ R) {Sg : ℝ} (S0 : 0 ≤ Sg) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg →
      |dens nn⁻¹ σ (scr L0) (dkd h) (fun z => rh L0 h (emb z)) z - dens nn⁻¹ 0 (scr L0) (dkd h) (fun z => rh L0 h (emb z)) z +
        nn⁻¹ * σ ^ 2 * h ^ 2 / 12 * (exp (-L0 z.1) * (-(h * ⟪z.1, (z.2 : E)⟫) +
          h ^ 2 / 2 * (1 - nn⁻¹ * (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2))))| ≤ C * (σ ^ 2 * h ^ 5) ∧
      |dens nn⁻¹ σ (scr L0) (dkd h) (fun z => rh L0 h (emb z) * (L0 z.1 - m)) z -
        dens nn⁻¹ 0 (scr L0) (dkd h) (fun z => rh L0 h (emb z) * (L0 z.1 - m)) z| ≤ C * σ ^ 2 * h ^ 3 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C₁, C10, h1⟩ := noise_rh (E := E) cd_L0 hD R0 S0
  obtain ⟨C₂, C20, h2⟩ := noise_rhL (E := E) cd_L0 hD m R S0
  refine ⟨C₁ + C₂, by positivity, fun z h σ hz h0 hh s0 s1 => ⟨?_, ?_⟩⟩
  · have b := h1 z h σ hz h0 hh s0 s1
    rw [e4_gauss hD, qf, hu_L0, ShadowGauss.scr_L0] at b
    simp only [inner_neg_left, norm_neg, neg_sq] at b
    refine (le_of_eq ?_).trans (b.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    rw [ShadowGauss.scr_L0]
    congr 1; ring
  · refine (h2 z h σ hz h0 hh s0 s1).trans ?_
    gcongr; linarith

/-- **`res:schemes`(i) on the standard Gaussian.** For KDK with independent half-kicks the noise source is a quarter of that of
DKD, and for the fourth-order composition it vanishes at this order. -/
theorem schemes_gauss (hD : 2 ≤ Module.finrank ℝ E) {θ g : ℝ} (hg : g ^ 3 = 2) (hθ : θ * (2 - g) = 1) (R Sg : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg →
      |dens nn⁻¹ σ (scr L0) (sw h kdk) (rho0 L0) z - dens nn⁻¹ 0 (scr L0) (sw h kdk) (rho0 L0) z -
        nn⁻¹ * σ ^ 2 * h ^ 3 / 48 * (⟪z.1, (z.2 : E)⟫ * exp (-L0 z.1))| ≤ C * σ ^ 2 * h ^ 4 ∧
      |dens nn⁻¹ σ (scr L0) (sw h (yoshida θ)) (rho0 L0) z - dens nn⁻¹ 0 (scr L0) (sw h (yoshida θ)) (rho0 L0) z| ≤
        C * σ ^ 2 * h ^ 4 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C₁, C10, h1⟩ := word_noise (E := E) cd_L0 hD kdk R Sg
  obtain ⟨C₂, C20, h2⟩ := word_noise (E := E) cd_L0 hD (yoshida θ) R Sg
  refine ⟨C₁ + C₂, by positivity, fun z h σ hz h0 hh s0 s1 => ⟨?_, ?_⟩⟩
  · have b := h1 z h 0 σ hz h0 hh (by simp) s0 s1
    rw [const_kdk.1, src, ShadowGauss.scr_L0] at b
    simp only [add_zero, mul_one, abs_zero, inner_neg_left] at b
    rw [ShadowGauss.scr_L0]
    refine (le_of_eq ?_).trans (b.trans ?_)
    · congr 1; ring
    · calc C₁ * σ ^ 2 * h ^ 3 * h = C₁ * σ ^ 2 * h ^ 4 := by ring
        _ ≤ _ := by gcongr; linarith
  · have b := h2 z h 0 σ hz h0 hh (by simp) s0 s1
    rw [(const_yoshida hg hθ).1] at b
    simp only [add_zero, mul_one, abs_zero, zero_div, mul_zero, zero_mul] at b
    refine b.trans ?_
    calc C₂ * σ ^ 2 * h ^ 3 * h = C₂ * σ ^ 2 * h ^ 4 := by ring
      _ ≤ _ := by gcongr; linarith

/-- **`res:schemes`(iv) for one step of the random scheme on the standard Gaussian**, where the mean of `κ` is `5/8`. -/
theorem coin_gauss (hD : 2 ≤ Module.finrank ℝ E) (m₀ R Sg : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ η : ℝ),
    ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg → η = nn⁻¹ * (5 / 8) * σ ^ 2 * h ^ 2 / 12 →
      |(coin (fun l => dens nn⁻¹ σ (scr L0) (sw h (rword false l)) (fun z => rho0 L0 z * (1 + η * (L0 z.1 - m₀))) z) 1 -
          rho0 L0 z * (1 + η * (L0 z.1 - m₀))) -
        (coin (fun l => dens nn⁻¹ 0 (scr L0) (sw h (rword false l)) (rho0 L0) z) 1 - rho0 L0 z)| ≤ C * (σ ^ 2 * h ^ 4) := by
  obtain ⟨C, C0, H⟩ := coin_temper (E := E) cd_L0 hD 0 m₀ R Sg
  refine ⟨C, C0, fun z h σ η hz h0 h1 s0 s1 he => ?_⟩
  exact H z h σ η hz h0 h1 s0 s1 (by rw [he]; norm_num)

end RTS.AvgInst
